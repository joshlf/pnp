/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasDalmauWidthDuality
import PNP.SubResolutionHierarchyCore
import PNP.ResolutionBlackboardSpaceCore

/-!
# Variable Space, Regular Spoiler–Duplicator, and Davis–Putnam Game Dualities (`GTT18/20 §2–3`)

This module formalizes the general-CNF Spoiler–Duplicator game characterizations of Resolution
complexity measures from Galesi–Talebanfard–Torán (*SAT 2018* / *ACM ToCT 2020*, Sections 2–3),
strictly within `[propext, Quot.sound]` (`100%` `Classical.choice`-free):

1. **Regular Spoiler–Duplicator Width Game (`RegSpoilerWin`, `rsd`, Theorem 2):**
   - Formalizes the regular `(k + 1)`-pebble game `(ρ, dropped)` where forgotten variables move
     permanently into `dropped` and Spoiler cannot re-query any variable in `Dom(ρ) ∪ dropped`.
   - Proves exact bidirectional equivalence (`hasNarrowRegularWidth_iff_regSpoilerWins`, repairing
     Urquhart 2011) between narrow width-`≤ k` `RegularResProof F` and `RegSpoilerWins F (k + 1)`
     without initial-width hypotheses, together with standard-width specialization under
     `cnfWidth F ≤ k`.

2. **Davis–Putnam / Ordered Spoiler–Duplicator Game (`DPSDSpoilerWin`, `dpsd`, Theorem 3, `[GTT18-P2-E6]`):**
   - Pins Spoiler to ONE fixed global variable ordering `σ : VarOrder n` across all branches
     (`DPSDSpoilerWin F (k + 1) σ`, resolving the unpinned-suborder flaw).
   - Proves exact equivalence between fixed-order `DPSDSpoilerWinsOn F (k + 1) σ`, narrow
     `dpMinLitElimSteps σ.reverse` refutations, and narrow `OrderedResProof σ.reverse F`.

3. **Non-Interactive Spoiler–Duplicator Game & Variable Space (`NISDSpoilerWins`, `nisd`, Theorems 4–5):**
   - Connects `NISDSpoilerWins F k` directly to
     `PNP.ResolutionBlackboardSpaceCore.ResConfigProof.varSpace`:
     `(∃ π : ResConfigProof F, π.varSpace ≤ k) ↔ NISDSpoilerWins F k`, using blackboard trace
     variable sets forward and weakening-free Davis–Putnam projection + non-tautological axiom
     downloads backward.

4. **Forget-Once `NISD` & Davis–Putnam Variable Space (`Lemma 6`, `[GTT18-E5]`):**
   - Defines ordered Davis–Putnam variable-space refutations (`DPVarSpaceProof F σ`, compiling into
     `OrderedResProof σ F`) and proves that every forget-once winning NISD sequence of width `≤ k`
     compiles into a `DPVarSpaceProof F σ` with `varSpace ≤ k` (`dpVarSpace_le_of_forgetOnceNISD`),
     explicitly eliminating any trailing variables `L_t = S_t` at the end of `σ`.

## Prior-Art Context

Extends `PNP.AtseriasDalmauWidthDuality`, `PNP.RegularResAndROBP`, `PNP.SubResolutionHierarchyCore`,
and `PNP.ResolutionBlackboardSpaceCore`. Complements `cslib-frontier`
(`Logics/Propositional/Resolution/`), which notes variable space is not yet formalized.

## References

- Nicola Galesi, Navid Talebanfard, and Jacobo Torán (2018/2020), *Cops-Robber games and the
  resolution of Tseitin formulas*, *SAT 2018* `doi:10.1007/978-3-319-94144-8_19` /
  *ACM Trans. Comput. Theory* 12(2), Art. 9 `doi:10.1145/3378667` / *ECCC TR18-170*.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  *J. Comput. System Sci.* 74(3), 323–334.
- Alasdair Urquhart (2011), *A note on regular resolution*, *Comput. Complex.* 20(1), 43–49.
-/

namespace PNP.GTT18VarSpaceAndDPSDGameCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.RegularResAndROBP
open PNP.SubResolutionHierarchyCore
open PNP.ResolutionBlackboardSpaceCore

/-! ## Section 1: List, Clause, and Shifting Helpers -/

private theorem getD_eq_getElem_local {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (d : α) : xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_append_left_local {α : Type} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) (d : α) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right_local {α : Type} (xs ys : List α) {i : Nat}
    (hi : xs.length ≤ i) (d : α) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_append_self_local {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  rw [getD_append_right_local xs [x] (Nat.le_refl _) d, Nat.sub_self]
  rfl

private theorem memBool_eq_true_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_eq_false_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact Iff.intro
        (fun _ h => by have ht := memBool_eq_true_local.mpr h; rw [hm] at ht; cases ht)
        (fun _ => rfl)
  | true =>
      exact Iff.intro
        (fun h => by cases h)
        (fun h => False.elim (h (memBool_eq_true_local.mp hm)))

private theorem exactResolvent_eq {n : Nat} (cL cR : Clause n) (v : Fin n) :
    ResolutionBlackboardSpaceCore.exactResolvent cL cR v =
      SubResolutionHierarchyCore.exactResolvent cL cR v := rfl

private theorem falsifiedBy_weaken_local {n : Nat} {ρ : PartialAssign n} {c₀ c : Clause n}
    (hsub : ∀ lt ∈ c₀, lt ∈ c) (hf : c.falsifiedBy ρ = true) : c₀.falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  exact fun lt hlt => hf lt (hsub lt hlt)

private theorem falsifiedBy_resolve_children {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {cL cR c : Clause n} (hnone : ρ v = none)
    (hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c)
    (hf : c.falsifiedBy ρ = true) :
    cL.falsifiedBy (assignSet ρ v false) = true ∧
    cR.falsifiedBy (assignSet ρ v true) = true := by
  have hfF : c.falsifiedBy (assignSet ρ v false) = true :=
    Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hnone false) hf
  have hfT : c.falsifiedBy (assignSet ρ v true) = true :=
    Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hnone true) hf
  rw [Clause.falsifiedBy_iff] at hfF hfT
  refine ⟨(Clause.falsifiedBy_iff _ cL).mpr fun lt hlt => ?_,
    (Clause.falsifiedBy_iff _ cR).mpr fun lt hlt => ?_⟩
  · rcases hsubL lt hlt with rfl | hmem
    · simp [assignSet_self]
    · exact hfF lt hmem
  · rcases hsubR lt hlt with rfl | hmem
    · simp [assignSet_self]
    · exact hfT lt hmem

private theorem falsifiedBy_assignSet_elim {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {b : Bool} {c : Clause n} (hmiss : ⟨v, !b⟩ ∉ c)
    (hf : c.falsifiedBy (assignSet ρ v b) = true) : c.falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  intro lt hlt
  have hfb := hf lt hlt
  by_cases hv : lt.var = v
  · exfalso
    cases lt with
    | mk lv ls =>
        dsimp only at hv hfb
        subst hv
        rw [assignSet_self] at hfb
        have hnot : (!ls) = b := Option.some.inj hfb.symm
        have hls : ls = !b := by cases ls <;> cases b <;> first | rfl | cases hnot
        subst hls
        exact hmiss hlt
  · rwa [assignSet_ne ρ hv] at hfb

private theorem falsifiedBy_exactResolvent {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {cF cT : Clause n} (hfF : cF.falsifiedBy (assignSet ρ v false) = true)
    (hfT : cT.falsifiedBy (assignSet ρ v true) = true) :
    (SubResolutionHierarchyCore.exactResolvent cF cT v).falsifiedBy ρ = true := by
  rw [Clause.falsifiedBy_iff] at hfF hfT ⊢
  intro lt hlt
  rcases (SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mp hlt with
    ⟨hne, hmem⟩ | ⟨hne, hmem⟩
  · have hfv := hfF lt hmem
    by_cases hv : lt.var = v
    · exfalso
      cases lt with
      | mk lv ls =>
          dsimp only at hv hfv
          subst hv
          rw [assignSet_self] at hfv
          cases ls
          · cases hfv
          · exact hne rfl
    · rwa [assignSet_ne ρ hv] at hfv
  · have hfv := hfT lt hmem
    by_cases hv : lt.var = v
    · exfalso
      cases lt with
      | mk lv ls =>
          dsimp only at hv hfv
          subst hv
          rw [assignSet_self] at hfv
          cases ls
          · exact hne rfl
          · cases hfv
    · rwa [assignSet_ne ρ hv] at hfv

private theorem lit_var_ne_of_falsifiedBy_assignSet {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    {cF cT : Clause n} (hfF : cF.falsifiedBy (assignSet ρ v false) = true)
    (hfT : cT.falsifiedBy (assignSet ρ v true) = true) {lt : Lit n}
    (hlt : lt ∈ SubResolutionHierarchyCore.exactResolvent cF cT v) : lt.var ≠ v := by
  intro hv
  rcases (SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mp hlt with
    ⟨hne, hmem⟩ | ⟨hne, hmem⟩
  · have hfv := (Clause.falsifiedBy_iff _ cF).mp hfF lt hmem
    cases lt with
    | mk lv ls =>
        dsimp only at hv hfv
        subst hv
        rw [assignSet_self] at hfv
        cases ls
        · cases hfv
        · exact hne rfl
  · have hfv := (Clause.falsifiedBy_iff _ cT).mp hfT lt hmem
    cases lt with
    | mk lv ls =>
        dsimp only at hv hfv
        subst hv
        rw [assignSet_self] at hfv
        cases ls
        · exact hne rfl
        · cases hfv

private theorem dagStepsValid_append_local {n : Nat} {F : CNF n} {s₁ s₂ : List (DAGResStep n)} :
    ∀ {prev : List (Clause n)},
      dagStepsValid F prev (s₁ ++ s₂) =
        (dagStepsValid F prev s₁ && dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil =>
      intro prev
      simp only [List.nil_append, dagStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
        Bool.and_assoc]
      rfl

private theorem shiftDAGStep_valid_local {n : Nat} {F : CNF n} {pref prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid F prev = true) :
    (shiftDAGStep pref.length s).isValid F (pref ++ prev) = true := by
  let p := pref ++ prev
  cases s with
  | axiomClause c => exact hv
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          have hget' : p[pref.length + idx]? = some c₀ := by
            dsimp only [p]
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hget
          dsimp only [shiftDAGStep, DAGResStep.isValid, p]
          rw [hget']
          exact hv
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      cases hL : prev[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              have hL' : p[pref.length + iL]? = some cL := by
                dsimp only [p]
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hL
              have hR' : p[pref.length + iR]? = some cR := by
                dsimp only [p]
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                exact hR
              dsimp only [shiftDAGStep, DAGResStep.isValid, p]
              rw [hL', hR']
              exact hv

private theorem dagStepsValid_shift_local {n : Nat} {F : CNF n} (pref : List (Clause n))
    (ss : List (DAGResStep n)) :
    ∀ {prev : List (Clause n)}, dagStepsValid F prev ss = true →
      dagStepsValid F (pref ++ prev) (ss.map (shiftDAGStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨shiftDAGStep_valid_local hv.1, ?_⟩
      have h := ih hv.2
      rwa [← List.append_assoc, ← shiftDAGStep_clause] at h

private theorem shiftDAGStep_resolvedVars {n : Nat} (pref prev : List (List (Fin n)))
    (s : DAGResStep n) :
    dagStepResolvedVars (pref ++ prev) (shiftDAGStep pref.length s) = dagStepResolvedVars prev s := by
  cases s with
  | axiomClause _ => rfl
  | weaken idx _ =>
      dsimp only [shiftDAGStep, dagStepResolvedVars]
      rw [getD_append_right_local pref prev (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  | resolve v iL iR _ =>
      dsimp only [shiftDAGStep, dagStepResolvedVars]
      rw [getD_append_right_local pref prev (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        getD_append_right_local pref prev (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem dagResolvedVarsRun_shift_local {n : Nat} (pref : List (List (Fin n)))
    (ss : List (DAGResStep n)) :
    ∀ (prev : List (List (Fin n))),
      dagResolvedVarsRun (pref ++ prev) (ss.map (shiftDAGStep pref.length)) =
        pref ++ dagResolvedVarsRun prev ss := by
  induction ss with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro prev
      simp only [List.map_cons, dagResolvedVarsRun, shiftDAGStep_resolvedVars, List.append_assoc]
      exact ih (prev ++ [dagStepResolvedVars prev s])

private theorem dagStepsRegular_shift_local {n : Nat} (pref : List (List (Fin n)))
    (ss : List (DAGResStep n)) :
    ∀ {prev : List (List (Fin n))}, dagStepsRegular prev ss = true →
      dagStepsRegular (pref ++ prev) (ss.map (shiftDAGStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hr
      simp only [dagStepsRegular, Bool.and_eq_true] at hr
      have hs : dagStepRegular (pref ++ prev) (shiftDAGStep pref.length s) = true := by
        cases s with
        | axiomClause _ => rfl
        | weaken idx _ =>
            dsimp only [dagStepRegular] at hr
            dsimp only [shiftDAGStep, dagStepRegular]
            have hlt : idx < prev.length := of_decide_eq_true hr.1
            rw [List.length_append]
            exact decide_eq_true (Nat.add_lt_add_left hlt pref.length)
        | resolve v iL iR _ =>
            dsimp only [dagStepRegular] at hr
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
            dsimp only [shiftDAGStep, dagStepRegular]
            rw [getD_append_right_local pref prev (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              getD_append_right_local pref prev (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              List.length_append]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
            exact ⟨⟨⟨Nat.add_lt_add_left hr.1.1.1.1 _, Nat.add_lt_add_left hr.1.1.1.2 _⟩,
              hr.1.1.2⟩, hr.1.2⟩
      simp only [List.map_cons, dagStepsRegular, Bool.and_eq_true, shiftDAGStep_resolvedVars,
        List.append_assoc]
      exact ⟨hs, ih hr.2⟩

private theorem dpMinLitElimSteps_append {n : Nat} (π : VarOrder n)
    (s₁ s₂ : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)),
      dpMinLitElimSteps π prevC (s₁ ++ s₂) =
        (dpMinLitElimSteps π prevC s₁ && dpMinLitElimSteps π (prevC ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ with
  | nil =>
      intro prevC
      simp only [List.nil_append, dpMinLitElimSteps, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prevC
      simp only [List.cons_append, dpMinLitElimSteps, List.map_cons, ih, List.append_assoc,
        Bool.and_assoc]
      rfl

private theorem dpMinLitElimSteps_shift_local {n : Nat} (π : VarOrder n) (pref : List (Clause n))
    (ss : List (DAGResStep n)) :
    ∀ {prevC : List (Clause n)},
      dpMinLitElimSteps π prevC ss = true →
      dpMinLitElimSteps π (pref ++ prevC) (ss.map (shiftDAGStep pref.length)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prevC hdp
      simp only [dpMinLitElimSteps, Bool.and_eq_true] at hdp
      let pC := pref ++ prevC
      have hs : dpMinLitElimStep π pC (shiftDAGStep pref.length s) = true := by
        cases s with
        | axiomClause _ => exact hdp.1
        | weaken idx c =>
            dsimp only [dpMinLitElimStep] at hdp
            cases hget : prevC[idx]? with
            | none => rw [hget] at hdp; cases hdp.1
            | some c₀ =>
                rw [hget] at hdp
                have hget' : pC[pref.length + idx]? = some c₀ := by
                  dsimp only [pC]
                  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                  exact hget
                dsimp only [shiftDAGStep, dpMinLitElimStep]
                rw [hget']
                exact hdp.1
        | resolve v iL iR c =>
            dsimp only [dpMinLitElimStep] at hdp
            cases hL : prevC[iL]? with
            | none => rw [hL] at hdp; cases hdp.1
            | some cL =>
                cases hR : prevC[iR]? with
                | none => rw [hL, hR] at hdp; cases hdp.1
                | some cR =>
                    rw [hL, hR] at hdp
                    have hL' : pC[pref.length + iL]? = some cL := by
                      dsimp only [pC]
                      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                      exact hL
                    have hR' : pC[pref.length + iR]? = some cR := by
                      dsimp only [pC]
                      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                      exact hR
                    dsimp only [shiftDAGStep, dpMinLitElimStep]
                    rw [hL', hR']
                    exact hdp.1
      simp only [List.map_cons, dpMinLitElimSteps, Bool.and_eq_true]
      refine ⟨hs, ?_⟩
      have h := ih hdp.2
      rwa [← List.append_assoc, ← shiftDAGStep_clause] at h

private theorem dpMinLitElimSteps_congr_order {n : Nat} {o1 o2 : VarOrder n}
    (heq : ∀ v : Fin n, o1.toFun v = o2.toFun v) (ss : List (DAGResStep n)) :
    ∀ (prevC : List (Clause n)),
      dpMinLitElimSteps o1 prevC ss = dpMinLitElimSteps o2 prevC ss := by
  induction ss with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro prevC
      have hs : dpMinLitElimStep o1 prevC s = dpMinLitElimStep o2 prevC s := by
        cases s with
        | axiomClause _ => rfl
        | weaken _ _ => rfl
        | resolve v _ _ c =>
            dsimp only [dpMinLitElimStep]
            simp only [heq]
      simp only [dpMinLitElimSteps, hs, ih (prevC ++ [s.clause])]

/-! ## Section 2: Regular Spoiler–Duplicator Game (`rsd`) & Theorem 2 -/

/-- Narrow width-`≤ k` regular `DAGRes` refutation (`HasNarrowRegularWidth F k`): existence of a
`RegularResProof F` whose derived steps all have `clauseWidth ≤ k`. -/
def HasNarrowRegularWidth {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  ∃ π : RegularResProof F, narrowWidth π.toDAGResProof ≤ k

/-- Bridge from narrow regular width to standard `RegularResProof` width when `cnfWidth F ≤ k`. -/
theorem hasNarrowRegularWidth_iff_width_le_of_cnfWidth_le {n k : Nat} {F : CNF n}
    (hk : cnfWidth F ≤ k) :
    HasNarrowRegularWidth F k ↔ ∃ π : RegularResProof F, π.toDAGResProof.width ≤ k := by
  constructor
  · rintro ⟨π, hn⟩
    exact ⟨π, Nat.le_trans (width_le_max_narrowWidth_cnfWidth π.toDAGResProof)
      (Nat.max_le.mpr ⟨hn, hk⟩)⟩
  · rintro ⟨π, hw⟩
    exact ⟨π, Nat.le_trans (narrowWidth_le_width π.toDAGResProof) hw⟩

/-- Operational winning predicate `RegSpoilerWin F m ρ dropped` for Spoiler in the regular
existential `m`-pebble game starting at partial assignment `ρ` with permanently forgotten variable
set `dropped`:
- Spoiler wins immediately if `ρ` already falsifies some clause of `F`.
- Otherwise Spoiler restricts `ρ` to a sub-assignment `ρ' ⊆ ρ` of cardinality `< m`, moves all
  lifted variables of `Dom(ρ) \ Dom(ρ')` permanently into `dropped'`, and queries a fresh
  variable `v ∉ Dom(ρ') ∪ dropped'` such that Spoiler wins against both responses `false, true`. -/
inductive RegSpoilerWin {n : Nat} (F : CNF n) (m : Nat) :
    PartialAssign n → Finset (Fin n) → Prop where
  | win_falsified {ρ : PartialAssign n} {dropped : Finset (Fin n)} :
      CNF.hasFalsifiedClause ρ F = true → RegSpoilerWin F m ρ dropped
  | win_query {ρ ρ' : PartialAssign n} {dropped dropped' : Finset (Fin n)} (v : Fin n) :
      SubAssign ρ' ρ →
      dropped ⊆ dropped' →
      (∀ u : Fin n, (ρ u).isSome = true → (ρ' u).isNone = true → u ∈ dropped') →
      assignCard ρ' + 1 ≤ m →
      v ∉ assignDom ρ' →
      v ∉ dropped' →
      RegSpoilerWin F m (assignSet ρ' v false) dropped' →
      RegSpoilerWin F m (assignSet ρ' v true) dropped' →
      RegSpoilerWin F m ρ dropped

/-- Spoiler has a winning strategy in the regular `m`-pebble game on `F` from `emptyAssign n` and
empty forgotten set `∅`. -/
def RegSpoilerWins {n : Nat} (F : CNF n) (m : Nat) : Prop :=
  RegSpoilerWin F m (emptyAssign n) ∅

private theorem step_resolvedVars_inv {n : Nat} (F : CNF n) (steps : List (DAGResStep n)) :
    dagStepsValid F [] steps = true →
    dagStepsRegular [] steps = true →
    ∀ i (hi : i < steps.length),
      let r := (dagResolvedVarsRun [] steps).getD i []
      match steps[i]'hi with
      | .axiomClause c => c ∈ F ∧ r = []
      | .weaken idx c =>
          idx < i ∧
          (∀ lt ∈ (steps.getD idx (.axiomClause [])).clause, lt ∈ c) ∧
          r = (dagResolvedVarsRun [] steps).getD idx []
      | .resolve v iL iR c =>
          iL < i ∧ iR < i ∧
          ⟨v, true⟩ ∈ (steps.getD iL (.axiomClause [])).clause ∧
          ⟨v, false⟩ ∈ (steps.getD iR (.axiomClause [])).clause ∧
          (∀ lt ∈ (steps.getD iL (.axiomClause [])).clause, lt = ⟨v, true⟩ ∨ lt ∈ c) ∧
          (∀ lt ∈ (steps.getD iR (.axiomClause [])).clause, lt = ⟨v, false⟩ ∨ lt ∈ c) ∧
          v ∉ (dagResolvedVarsRun [] steps).getD iL [] ∧
          v ∉ (dagResolvedVarsRun [] steps).getD iR [] ∧
          r = v :: ((dagResolvedVarsRun [] steps).getD iL [] ++
            (dagResolvedVarsRun [] steps).getD iR []) := by
  intro hv hr i hi
  have hsplit : steps = steps.take i ++ [steps[i]'hi] ++ steps.drop (i + 1) := by
    have hdrop : steps.drop i = (steps[i]'hi) :: steps.drop (i + 1) := List.drop_eq_getElem_cons hi
    calc steps = steps.take i ++ steps.drop i := (List.take_append_drop i steps).symm
      _ = steps.take i ++ ((steps[i]'hi) :: steps.drop (i + 1)) := by rw [hdrop]
      _ = steps.take i ++ [steps[i]'hi] ++ steps.drop (i + 1) := by
          rw [List.append_assoc, List.singleton_append]
  have hv' := hv
  rw [hsplit, dagStepsValid_append_local, dagStepsValid_append_local, Bool.and_eq_true,
    Bool.and_eq_true] at hv'
  have hr' := hr
  rw [hsplit, dagStepsRegular_append, dagStepsRegular_append, Bool.and_eq_true,
    Bool.and_eq_true] at hr'
  let prefC := (steps.take i).map DAGResStep.clause
  let prefV := dagResolvedVarsRun [] (steps.take i)
  have hlenC : prefC.length = i := by simp [prefC, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlenV : prefV.length = i := by
    dsimp only [prefV]
    rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add, List.length_take]
    omega
  have hstepV : (steps[i]'hi).isValid F prefC = true := by
    have h := hv'.1.2
    simp only [dagStepsValid, List.nil_append, Bool.and_true] at h
    exact h
  have hstepR : dagStepRegular prefV (steps[i]'hi) = true := by
    have h := hr'.1.2
    simp only [dagStepsRegular, Bool.and_true] at h
    exact h
  have hprefC_eq : ∀ j (hj : j < i), prefC[j]? = some (steps[j]'(Nat.lt_trans hj hi)).clause := by
    intro j hj
    dsimp only [prefC]
    rw [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (Nat.lt_trans hj hi)]
    rfl
  have hprefV_eq : ∀ j (hj : j < i),
      (dagResolvedVarsRun [] steps).getD j [] = prefV.getD j [] := by
    intro j hj
    conv_lhs => rw [hsplit]
    rw [dagResolvedVarsRun_append, dagResolvedVarsRun_append,
      dagResolvedVarsRun_getD_prefix _ _ j (by rw [dagResolvedVarsRun_length, hlenV, List.length_singleton]; omega),
      dagResolvedVarsRun_getD_prefix _ _ j (by rw [hlenV]; exact hj)]
  have hrSelf : (dagResolvedVarsRun [] steps).getD i [] = dagStepResolvedVars prefV (steps[i]'hi) := by
    conv_lhs => rw [hsplit]
    rw [dagResolvedVarsRun_append, dagResolvedVarsRun_append,
      dagResolvedVarsRun_getD_prefix _ _ i (by rw [dagResolvedVarsRun_length, hlenV, List.length_singleton]; omega)]
    dsimp only [dagResolvedVarsRun]
    have hge := getD_append_self_local prefV (dagStepResolvedVars prefV (steps[i]'hi)) []
    rwa [hlenV] at hge
  cases hs : steps[i]'hi with
  | axiomClause c =>
      rw [hs] at hstepV hrSelf
      exact ⟨of_decide_eq_true hstepV, by rw [hrSelf]; rfl⟩
  | weaken idx c =>
      rw [hs] at hstepV hstepR hrSelf
      have hidx : idx < i := by
        dsimp only [dagStepRegular] at hstepR
        rw [← hlenV]; exact of_decide_eq_true hstepR
      have hc0 : prefC[idx]? = some (steps[idx]'(Nat.lt_trans hidx hi)).clause := hprefC_eq idx hidx
      dsimp only [DAGResStep.isValid] at hstepV
      rw [hc0, List.all_eq_true] at hstepV
      refine ⟨hidx, fun lt hlt => ?_, ?_⟩
      · rw [getD_eq_getElem_local steps (Nat.lt_trans hidx hi) _] at hlt
        exact of_decide_eq_true (hstepV lt hlt)
      · rw [hrSelf, hprefV_eq idx hidx]; rfl
  | resolve v iL iR c =>
      rw [hs] at hstepV hstepR hrSelf
      dsimp only [dagStepRegular] at hstepR
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hstepR
      have hiL : iL < i := hlenV ▸ hstepR.1.1.1
      have hiR : iR < i := hlenV ▸ hstepR.1.1.2
      dsimp only [DAGResStep.isValid] at hstepV
      rw [hprefC_eq iL hiL, hprefC_eq iR hiR] at hstepV
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hstepV
      refine ⟨hiL, hiR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [getD_eq_getElem_local steps (Nat.lt_trans hiL hi) _]; exact hstepV.1.1.1
      · rw [getD_eq_getElem_local steps (Nat.lt_trans hiR hi) _]; exact hstepV.1.1.2
      · intro lt hlt
        rw [getD_eq_getElem_local steps (Nat.lt_trans hiL hi) _] at hlt
        exact hstepV.1.2 lt hlt
      · intro lt hlt
        rw [getD_eq_getElem_local steps (Nat.lt_trans hiR hi) _] at hlt
        exact hstepV.2 lt hlt
      · rw [hprefV_eq iL hiL]; exact memBool_eq_false_local.mp hstepR.1.2
      · rw [hprefV_eq iR hiR]; exact memBool_eq_false_local.mp hstepR.2
      · rw [hrSelf, hprefV_eq iL hiL, hprefV_eq iR hiR]
        rfl

private theorem regularProof_implies_regSpoilerWin_aux {n k : Nat} {F : CNF n}
    (π : RegularResProof F) (hn : narrowWidth π.toDAGResProof ≤ k) :
    ∀ (i : Nat) (hi : i < π.steps.length) (ρ : PartialAssign n) (dropped : Finset (Fin n)),
      (π.steps[i]'hi).clause.falsifiedBy ρ = true →
      (∀ u ∈ (dagResolvedVarsRun [] π.steps).getD i [], u ∉ assignDom ρ ∧ u ∉ dropped) →
      RegSpoilerWin F (k + 1) ρ dropped := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi ρ dropped hf hdisj
      have hspec := step_resolvedVars_inv F π.steps π.valid π.regular i hi
      have hall_narrow := List.all_eq_true.mp ((narrowWidth_le_iff_all_isNarrowStep π.toDAGResProof).mp hn)
      have hnarrow := (isNarrowStep_iff_derivedWidth_le (π.steps[i]'hi)).mp
        (hall_narrow _ (List.getElem_mem hi))
      cases hs : π.steps[i]'hi with
      | axiomClause c =>
          rw [hs] at hspec hf
          have hmem : c ∈ F := hspec.1
          have hfc : CNF.hasFalsifiedClause ρ F = true :=
            List.any_eq_true.mpr ⟨c, hmem, hf⟩
          exact RegSpoilerWin.win_falsified hfc
      | weaken idx c =>
          rw [hs] at hspec hf
          obtain ⟨hidx, hsub, hrEq⟩ := hspec
          rw [getD_eq_getElem_local π.steps (Nat.lt_trans hidx hi) (.axiomClause [])] at hsub
          rw [hrEq] at hdisj
          exact ih idx hidx (Nat.lt_trans hidx hi) ρ dropped (falsifiedBy_weaken_local hsub hf) hdisj
      | resolve v iL iR c =>
          rw [hs] at hspec hf hnarrow
          obtain ⟨hiL, hiR, hpivL, hpivR, hsubL, hsubR, hninL, hninR, hrEq⟩ := hspec
          rw [getD_eq_getElem_local π.steps (Nat.lt_trans hiL hi) (.axiomClause [])] at hsubL
          rw [getD_eq_getElem_local π.steps (Nat.lt_trans hiR hi) (.axiomClause [])] at hsubR
          rw [hrEq] at hdisj
          have hv_disj : v ∉ assignDom ρ ∧ v ∉ dropped := hdisj v List.mem_cons_self
          have hv_none : ρ v = none := by
            cases hrv : ρ v with
            | none => rfl
            | some _ =>
                exfalso
                exact hv_disj.1 ((mem_assignDom_iff ρ v).mpr (by rw [hrv]; rfl))
          let ρ' := assignRestrict ρ (clauseVars c)
          let dropped' : Finset (Fin n) :=
            dropped ∪ ((assignDom ρ).toFinset \ (assignDom ρ').toFinset)
          have hsub_ρ : SubAssign ρ' ρ := assignRestrict_subAssign ρ (clauseVars c)
          have hcard' : assignCard ρ' + 1 ≤ k + 1 := by
            have h1 : assignCard ρ' ≤ clauseVarWidth c := by
              simpa [clauseVarWidth] using assignCard_assignRestrict_le ρ (clauseVars c)
            have h2 := clauseVarWidth_le_clauseWidth c
            dsimp only [stepDerivedWidth] at hnarrow
            omega
          have hdrop_sub : dropped ⊆ dropped' := Finset.subset_union_left
          have hdrop_mem : ∀ u : Fin n, (ρ u).isSome = true → (ρ' u).isNone = true → u ∈ dropped' := by
            intro u hu hu'
            refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
            · exact List.mem_toFinset.mpr ((mem_assignDom_iff ρ u).mpr hu)
            · intro hmem
              have hsome := (mem_assignDom_iff ρ' u).mp (List.mem_toFinset.mp hmem)
              rw [Option.isNone_iff_eq_none.mp hu'] at hsome
              cases hsome
          have hdisj' : ∀ u, u ∈ assignDom ρ' ∨ u ∈ dropped' → u ∈ assignDom ρ ∨ u ∈ dropped := by
            intro u hu
            rcases hu with hu1 | hu2
            · exact Or.inl (assignDom_subset_of_subAssign hsub_ρ u hu1)
            · rcases Finset.mem_union.mp hu2 with hd | hsdiff
              · exact Or.inr hd
              · exact Or.inl (List.mem_toFinset.mp (Finset.mem_sdiff.mp hsdiff).1)
          have hv_nin_dom' : v ∉ assignDom ρ' := fun hm => hv_disj.1 (assignDom_subset_of_subAssign hsub_ρ v hm)
          have hv_nin_drop' : v ∉ dropped' := fun hm => by
            rcases hdisj' v (Or.inr hm) with h1 | h2
            · exact hv_disj.1 h1
            · exact hv_disj.2 h2
          have hv_none' : ρ' v = none := by
            cases hrv : ρ' v with
            | none => rfl
            | some b => exact False.elim (hv_disj.1 ((mem_assignDom_iff ρ v).mpr (by rw [hsub_ρ v b hrv]; rfl)))
          have hfc' : c.falsifiedBy ρ' = true :=
            falsifiedBy_assignRestrict_of_vars_sub (fun _ hlt => var_mem_clauseVars_of_mem hlt) hf
          have hch := falsifiedBy_resolve_children hv_none' hsubL hsubR hfc'
          refine RegSpoilerWin.win_query v hsub_ρ hdrop_sub hdrop_mem hcard' hv_nin_dom' hv_nin_drop' ?_ ?_
          · refine ih iL hiL (Nat.lt_trans hiL hi) (assignSet ρ' v false) dropped' hch.1 ?_
            intro u hu
            have hu_d : u ∈ (dagResolvedVarsRun [] π.steps).getD iL [] ++
                (dagResolvedVarsRun [] π.steps).getD iR [] := List.mem_append_left _ hu
            have hnd := hdisj u (List.mem_cons_of_mem v hu_d)
            have huv : u ≠ v := fun heq => hninL (heq ▸ hu)
            refine ⟨?_, ?_⟩
            · intro hmem
              rw [mem_assignDom_iff, assignSet_ne ρ' huv] at hmem
              have := hdisj' u (Or.inl ((mem_assignDom_iff ρ' u).mpr hmem))
              exact this.elim hnd.1 hnd.2
            · intro hmem
              have := hdisj' u (Or.inr hmem)
              exact this.elim hnd.1 hnd.2
          · refine ih iR hiR (Nat.lt_trans hiR hi) (assignSet ρ' v true) dropped' hch.2 ?_
            intro u hu
            have hu_d : u ∈ (dagResolvedVarsRun [] π.steps).getD iL [] ++
                (dagResolvedVarsRun [] π.steps).getD iR [] := List.mem_append_right _ hu
            have hnd := hdisj u (List.mem_cons_of_mem v hu_d)
            have huv : u ≠ v := fun heq => hninR (heq ▸ hu)
            refine ⟨?_, ?_⟩
            · intro hmem
              rw [mem_assignDom_iff, assignSet_ne ρ' huv] at hmem
              have := hdisj' u (Or.inl ((mem_assignDom_iff ρ' u).mpr hmem))
              exact this.elim hnd.1 hnd.2
            · intro hmem
              have := hdisj' u (Or.inr hmem)
              exact this.elim hnd.1 hnd.2

/-- **GTT18 Theorem 2 (Soundness):** Any narrow width-`≤ k` `RegularResProof F` induces a winning
strategy for Spoiler in the regular `(k + 1)`-pebble game. -/
theorem hasNarrowRegularWidth_implies_regSpoilerWins {n k : Nat} {F : CNF n}
    (h : HasNarrowRegularWidth F k) : RegSpoilerWins F (k + 1) := by
  obtain ⟨π, hn⟩ := h
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hi : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast : (π.steps[π.steps.length - 1]'hi).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.last_nil
  have hf : (π.steps[π.steps.length - 1]'hi).clause.falsifiedBy (emptyAssign n) = true := by
    rw [hlast]; rfl
  refine regularProof_implies_regSpoilerWin_aux π hn (π.steps.length - 1) hi (emptyAssign n) ∅ hf ?_
  intro u _
  simp only [assignDom_emptyAssign, List.not_mem_nil, Finset.notMem_empty, not_false_eq_true, and_self]

private theorem regSpoilerWin_implies_regularSteps {n k : Nat} {F : CNF n}
    {ρ : PartialAssign n} {dropped : Finset (Fin n)}
    (hwin : RegSpoilerWin F (k + 1) ρ dropped) :
    ∃ (steps : List (DAGResStep n)) (hne : steps ≠ []),
      dagStepsValid F [] steps = true ∧
      dagStepsRegular [] steps = true ∧
      steps.all (isNarrowStep k) = true ∧
      (steps.getLast hne).clause.falsifiedBy ρ = true ∧
      ∀ u ∈ (dagResolvedVarsRun [] steps).getD (steps.length - 1) [],
        u ∉ assignDom ρ ∧ u ∉ dropped := by
  induction hwin with
  | @win_falsified ρ dropped hf =>
      unfold CNF.hasFalsifiedClause at hf
      obtain ⟨c, hcF, hcf⟩ := List.any_eq_true.mp hf
      refine ⟨[.axiomClause c], List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
      · simp [dagStepsValid, DAGResStep.isValid, hcF]
      · simp [dagStepsRegular, dagStepRegular]
      · simp [isNarrowStep]
      · simpa [DAGResStep.clause] using hcf
      · intro u hu
        simp [dagResolvedVarsRun, dagStepResolvedVars] at hu
  | @win_query ρ ρ' dropped dropped' v hsub hdrop_sub hdrop_mem hcard hnin_dom' hnin_drop'
      _ _ ihF ihT =>
      obtain ⟨sF, hneF, hvF, hrF, hnF, hfF, hdisjF⟩ := ihF
      obtain ⟨sT, hneT, hvT, hrT, hnT, hfT, hdisjT⟩ := ihT
      have hdisj_lift : ∀ u, (u ∉ assignDom (assignSet ρ' v false) ∧ u ∉ dropped') →
          u ∉ assignDom ρ ∧ u ∉ dropped := by
        intro u ⟨hnd, hndp⟩
        refine ⟨fun hu => ?_, fun hu => hndp (hdrop_sub hu)⟩
        by_cases hu' : (ρ' u).isSome = true
        · have huv : u ≠ v := fun heq => hnin_dom' (heq ▸ (mem_assignDom_iff ρ' u).mpr hu')
          apply hnd
          rw [mem_assignDom_iff, assignSet_ne ρ' huv]
          exact hu'
        · have hnone : (ρ' u).isNone = true := by
            cases hru : ρ' u with
            | none => rfl
            | some _ => exact False.elim (hu' (by rw [hru]; rfl))
          exact hndp (hdrop_mem u ((mem_assignDom_iff ρ u).mp hu) hnone)
      have hdisj_liftT : ∀ u, (u ∉ assignDom (assignSet ρ' v true) ∧ u ∉ dropped') →
          u ∉ assignDom ρ ∧ u ∉ dropped := by
        intro u ⟨hnd, hndp⟩
        refine ⟨fun hu => ?_, fun hu => hndp (hdrop_sub hu)⟩
        by_cases hu' : (ρ' u).isSome = true
        · have huv : u ≠ v := fun heq => hnin_dom' (heq ▸ (mem_assignDom_iff ρ' u).mpr hu')
          apply hnd
          rw [mem_assignDom_iff, assignSet_ne ρ' huv]
          exact hu'
        · have hnone : (ρ' u).isNone = true := by
            cases hru : ρ' u with
            | none => rfl
            | some _ => exact False.elim (hu' (by rw [hru]; rfl))
          exact hndp (hdrop_mem u ((mem_assignDom_iff ρ u).mp hu) hnone)
      let cF := (sF.getLast hneF).clause
      let cT := (sT.getLast hneT).clause
      by_cases hmemF : (⟨v, true⟩ : Lit n) ∈ cF
      · by_cases hmemT : (⟨v, false⟩ : Lit n) ∈ cT
        · let c := SubResolutionHierarchyCore.exactResolvent cF cT v
          let iL := sF.length - 1
          let iR := sF.length + (sT.length - 1)
          let sT_sh := sT.map (shiftDAGStep sF.length)
          let stepRes : DAGResStep n := .resolve v iL iR c
          let steps := sF ++ sT_sh ++ [stepRes]
          have hne : steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hposF : 0 < sF.length := List.length_pos_of_ne_nil hneF
          have hposT : 0 < sT.length := List.length_pos_of_ne_nil hneT
          have hiL_lt : iL < sF.length := Nat.sub_lt hposF Nat.one_pos
          have hiR_sub : sT.length - 1 < sT.length := Nat.sub_lt hposT Nat.one_pos
          let prefC := (sF ++ sT_sh).map DAGResStep.clause
          have hgetCL : prefC[iL]? = some cF := by
            dsimp only [prefC]
            rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hiL_lt),
              List.getElem?_map, List.getElem?_eq_getElem hiL_lt, Option.map_some,
              ← List.getLast_eq_getElem hneF]
          have hgetCR : prefC[iR]? = some cT := by
            dsimp only [prefC, iR, sT_sh]
            rw [List.map_append,
              List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
              List.length_map, Nat.add_sub_cancel_left, List.map_map, List.getElem?_map,
              List.getElem?_eq_getElem hiR_sub, Option.map_some, Function.comp_apply,
              shiftDAGStep_clause, ← List.getLast_eq_getElem hneT]
          have hfc_ρ' : c.falsifiedBy ρ' = true := falsifiedBy_exactResolvent hfF hfT
          have hfc_ρ : c.falsifiedBy ρ = true := Clause.falsifiedBy_of_sub hsub hfc_ρ'
          have hcw : clauseWidth c ≤ k := by
            have := clauseWidth_le_assignCard_of_falsifiedBy hfc_ρ'
            omega
          let prefV := dagResolvedVarsRun [] (sF ++ sT_sh)
          have hprefV_eq : prefV = dagResolvedVarsRun [] sF ++ dagResolvedVarsRun [] sT := by
            dsimp only [prefV, sT_sh]
            rw [dagResolvedVarsRun_append]
            have hsh := dagResolvedVarsRun_shift_local (dagResolvedVarsRun [] sF) sT []
            have hlen : (dagResolvedVarsRun [] sF).length = sF.length := by
              rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add]
            simpa [hlen] using hsh
          have hlen_sF : (dagResolvedVarsRun [] sF).length = sF.length := by
            rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add]
          have hlen_sT : (dagResolvedVarsRun [] sT).length = sT.length := by
            rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add]
          have hgetVL : prefV.getD iL [] = (dagResolvedVarsRun [] sF).getD iL [] := by
            rw [hprefV_eq, getD_append_left_local _ _ (by rw [hlen_sF]; exact hiL_lt)]
          have hgetVR : prefV.getD iR [] = (dagResolvedVarsRun [] sT).getD (sT.length - 1) [] := by
            rw [hprefV_eq, getD_append_right_local _ _ (by rw [hlen_sF]; exact Nat.le_add_right _ _),
              hlen_sF]
            have heq : iR - sF.length = sT.length - 1 := by omega
            rw [heq]
          have hv_nin_L : v ∉ prefV.getD iL [] := by
            rw [hgetVL]
            intro hm
            exact (hdisjF v hm).1 ((mem_assignDom_iff _ v).mpr (by rw [assignSet_self]; rfl))
          have hv_nin_R : v ∉ prefV.getD iR [] := by
            rw [hgetVR]
            intro hm
            exact (hdisjT v hm).1 ((mem_assignDom_iff _ v).mpr (by rw [assignSet_self]; rfl))
          have hvRes : dagStepsValid F [] steps = true := by
            dsimp only [steps]
            rw [dagStepsValid_append_local, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [dagStepsValid_append_local, Bool.and_eq_true, List.nil_append]
              refine ⟨hvF, ?_⟩
              have hsh := dagStepsValid_shift_local (sF.map DAGResStep.clause) sT (prev := []) hvT
              rwa [List.append_nil, List.length_map] at hsh
            · simp only [dagStepsValid, List.nil_append, Bool.and_true]
              change stepRes.isValid F prefC = true
              dsimp only [stepRes, DAGResStep.isValid]
              rw [hgetCL, hgetCR]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨hmemF, hmemT⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
              · by_cases heq : lt = ⟨v, true⟩
                · exact Or.inl heq
                · exact Or.inr ((SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mpr
                    (Or.inl ⟨heq, hlt⟩))
              · by_cases heq : lt = ⟨v, false⟩
                · exact Or.inl heq
                · exact Or.inr ((SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mpr
                    (Or.inr ⟨heq, hlt⟩))
          have hrRes : dagStepsRegular [] steps = true := by
            dsimp only [steps]
            rw [dagStepsRegular_append, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [dagStepsRegular_append, Bool.and_eq_true]
              refine ⟨hrF, ?_⟩
              have hsh := dagStepsRegular_shift_local (dagResolvedVarsRun [] sF) sT hrT
              simpa [hlen_sF] using hsh
            · simp only [dagStepsRegular, Bool.and_true]
              change dagStepRegular prefV stepRes = true
              dsimp only [stepRes, dagStepRegular]
              have hlen_pV : prefV.length = sF.length + sT.length := by
                rw [hprefV_eq, List.length_append, hlen_sF, hlen_sT]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
              exact ⟨⟨⟨by omega, by omega⟩, memBool_eq_false_local.mpr hv_nin_L⟩,
                memBool_eq_false_local.mpr hv_nin_R⟩
          have hnRes : steps.all (isNarrowStep k) = true := by
            dsimp only [steps]
            rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨hnF, ?_⟩, ?_⟩
            · rw [List.all_map]
              exact List.all_eq_true.mpr fun s hs => by
                rw [Function.comp_apply, shiftDAGStep_isNarrowStep]
                exact List.all_eq_true.mp hnT s hs
            · simp [stepRes, isNarrowStep, hcw]
          refine ⟨steps, hne, hvRes, hrRes, hnRes, ?_, ?_⟩
          · dsimp only [steps]
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
            exact hfc_ρ
          · have hlen_steps : steps.length - 1 = prefV.length := by
              have h1 : steps.length = sF.length + sT.length + 1 := by
                simp only [steps, sT_sh, List.length_append, List.length_map, List.length_singleton]
              have h2 : prefV.length = sF.length + sT.length := by
                rw [hprefV_eq, List.length_append, hlen_sF, hlen_sT]
              omega
            rw [hlen_steps]
            dsimp only [steps]
            rw [dagResolvedVarsRun_append]
            change ∀ u ∈ (dagResolvedVarsRun prefV [stepRes]).getD prefV.length [],
              u ∉ assignDom ρ ∧ u ∉ dropped
            dsimp only [dagResolvedVarsRun]
            rw [getD_append_self_local]
            dsimp only [stepRes, dagStepResolvedVars]
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hmemLR
            · refine ⟨fun hm => ?_, fun hm => hnin_drop' (hdrop_sub hm)⟩
              by_cases hu' : (ρ' u).isSome = true
              · exact hnin_dom' ((mem_assignDom_iff ρ' u).mpr hu')
              · have hnone : (ρ' u).isNone = true := by
                  cases hru : ρ' u with
                  | none => rfl
                  | some _ => exact False.elim (hu' (by rw [hru]; rfl))
                exact hnin_drop' (hdrop_mem u ((mem_assignDom_iff ρ u).mp hm) hnone)
            · rcases List.mem_append.mp hmemLR with hL | hR
              · rw [hgetVL] at hL; exact hdisj_lift u (hdisjF u hL)
              · rw [hgetVR] at hR; exact hdisj_liftT u (hdisjT u hR)
        · have hfT_ρ' : cT.falsifiedBy ρ' = true :=
            falsifiedBy_assignSet_elim (by simpa using hmemT) hfT
          exact ⟨sT, hneT, hvT, hrT, hnT, Clause.falsifiedBy_of_sub hsub hfT_ρ',
            fun u hu => hdisj_liftT u (hdisjT u hu)⟩
      · have hfF_ρ' : cF.falsifiedBy ρ' = true :=
          falsifiedBy_assignSet_elim (by simpa using hmemF) hfF
        exact ⟨sF, hneF, hvF, hrF, hnF, Clause.falsifiedBy_of_sub hsub hfF_ρ',
          fun u hu => hdisj_lift u (hdisjF u hu)⟩

/-- **GTT18 Theorem 2 (Completeness):** If Spoiler wins the regular `(k + 1)`-pebble game on `F`,
then `F` admits a `RegularResProof` of narrow width `≤ k`. -/
theorem regSpoilerWins_implies_hasNarrowRegularWidth {n k : Nat} {F : CNF n}
    (h : RegSpoilerWins F (k + 1)) : HasNarrowRegularWidth F k := by
  obtain ⟨steps, hne, hv, hr, hn, hf, _⟩ := regSpoilerWin_implies_regularSteps h
  have hnil : (steps.getLast hne).clause = [] := (Clause.falsifiedBy_emptyAssign_iff _).mp hf
  let π : RegularResProof F :=
    { steps := steps
      valid := hv
      nonempty := hne
      last_nil := hnil
      regular := hr }
  exact ⟨π, (narrowWidth_le_iff_all_isNarrowStep π.toDAGResProof).mpr hn⟩

/-- **GTT18 Theorem 2 (`hasNarrowRegularWidth_iff_regSpoilerWins`):** Exact equivalence between
narrow width-`≤ k` Regular Resolution refutability and Spoiler victory in the regular
`(k + 1)`-pebble game (repairing Urquhart 2011). -/
theorem hasNarrowRegularWidth_iff_regSpoilerWins {n k : Nat} (F : CNF n) :
    HasNarrowRegularWidth F k ↔ RegSpoilerWins F (k + 1) :=
  ⟨hasNarrowRegularWidth_implies_regSpoilerWins, regSpoilerWins_implies_hasNarrowRegularWidth⟩

/-- Standard-width specialization of **GTT18 Theorem 2** whenever `cnfWidth F ≤ k`. -/
theorem regularWidth_iff_regSpoilerWins_of_cnfWidth_le {n k : Nat} {F : CNF n}
    (hk : cnfWidth F ≤ k) :
    (∃ π : RegularResProof F, π.toDAGResProof.width ≤ k) ↔ RegSpoilerWins F (k + 1) :=
  (hasNarrowRegularWidth_iff_width_le_of_cnfWidth_le hk).symm.trans
    (hasNarrowRegularWidth_iff_regSpoilerWins F)

/-! ## Section 3: Davis–Putnam Spoiler–Duplicator Game (`dpsd`) & Theorem 3 (`[GTT18-P2-E6]`) -/

/-- Narrow width-`≤ k` Davis–Putnam minimal-literal refutation along elimination order `π`. -/
def HasNarrowDPMinLitWidth {n : Nat} (F : CNF n) (π : VarOrder n) (k : Nat) : Prop :=
  ∃ δ : DAGResProof F, narrowWidth δ ≤ k ∧ dpMinLitElimSteps π [] δ.steps = true

/-- Narrow width-`≤ k` Ordered Resolution refutation along elimination order `π`. -/
def HasNarrowOrderedWidth {n : Nat} (F : CNF n) (π : VarOrder n) (k : Nat) : Prop :=
  ∃ p : OrderedResProof π F, narrowWidth p.toDAGResProof ≤ k

/-- Every narrow `dpMinLitElimSteps` refutation yields a narrow `OrderedResProof` along `π`. -/
theorem hasNarrowOrderedWidth_of_dpMinLit {n k : Nat} {F : CNF n} {π : VarOrder n}
    (h : HasNarrowDPMinLitWidth F π k) : HasNarrowOrderedWidth F π k := by
  obtain ⟨δ, hn, hdp⟩ := h
  exact ⟨dpMinLit_to_orderedRes δ hdp, hn⟩

/-- Operational winning predicate `DPSDSpoilerWin F m σ ρ nextRank` for Spoiler in the Davis–Putnam
Spoiler–Duplicator game pinned to ONE fixed global variable query ordering `σ : VarOrder n`
(`[GTT18-P2-E6]`):
- Invariant maintained along every path: `∀ u ∈ Dom(ρ), (σ.toFun u).val < nextRank`.
- At each move, Spoiler lifts pebbles to `ρ' ⊆ ρ` with `assignCard ρ' + 1 ≤ m`, chooses `v` with
  `nextRank ≤ (σ.toFun v).val`, and descends to `(assignSet ρ' v b, (σ.toFun v).val + 1)` under
  the SAME global order `σ`. -/
inductive DPSDSpoilerWin {n : Nat} (F : CNF n) (m : Nat) (σ : VarOrder n) :
    PartialAssign n → Nat → Prop where
  | win_falsified {ρ : PartialAssign n} {nextRank : Nat} :
      CNF.hasFalsifiedClause ρ F = true → DPSDSpoilerWin F m σ ρ nextRank
  | win_query {ρ ρ' : PartialAssign n} {nextRank : Nat} (v : Fin n) :
      SubAssign ρ' ρ →
      assignCard ρ' + 1 ≤ m →
      nextRank ≤ (σ.toFun v).val →
      DPSDSpoilerWin F m σ (assignSet ρ' v false) ((σ.toFun v).val + 1) →
      DPSDSpoilerWin F m σ (assignSet ρ' v true) ((σ.toFun v).val + 1) →
      DPSDSpoilerWin F m σ ρ nextRank

/-- Spoiler wins the fixed-order `m`-pebble DPSD game on `F` along `σ` from `(emptyAssign n, 0)`. -/
def DPSDSpoilerWinsOn {n : Nat} (F : CNF n) (m : Nat) (σ : VarOrder n) : Prop :=
  DPSDSpoilerWin F m σ (emptyAssign n) 0

/-- Existential DPSD game: there exists a fixed global variable ordering `σ : VarOrder n` along
which Spoiler wins the `m`-pebble DPSD game (`[GTT18-P2-E6]`). -/
def DPSDSpoilerWins {n : Nat} (F : CNF n) (m : Nat) : Prop :=
  ∃ σ : VarOrder n, DPSDSpoilerWinsOn F m σ

private theorem step_ordered_inv {n : Nat} (F : CNF n) (π : VarOrder n)
    (steps : List (DAGResStep n)) :
    dagStepsValid F [] steps = true →
    dagStepsOrdered π [] steps = true →
    ∀ i (hi : i < steps.length),
      let r := (dagResolvedVarsRun [] steps).getD i []
      match steps[i]'hi with
      | .axiomClause c => c ∈ F ∧ r = []
      | .weaken idx c =>
          idx < i ∧
          (∀ lt ∈ (steps.getD idx (.axiomClause [])).clause, lt ∈ c) ∧
          r = (dagResolvedVarsRun [] steps).getD idx []
      | .resolve v iL iR c =>
          iL < i ∧ iR < i ∧
          ⟨v, true⟩ ∈ (steps.getD iL (.axiomClause [])).clause ∧
          ⟨v, false⟩ ∈ (steps.getD iR (.axiomClause [])).clause ∧
          (∀ lt ∈ (steps.getD iL (.axiomClause [])).clause, lt = ⟨v, true⟩ ∨ lt ∈ c) ∧
          (∀ lt ∈ (steps.getD iR (.axiomClause [])).clause, lt = ⟨v, false⟩ ∨ lt ∈ c) ∧
          (∀ u ∈ (dagResolvedVarsRun [] steps).getD iL [], (π.toFun u).val < (π.toFun v).val) ∧
          (∀ u ∈ (dagResolvedVarsRun [] steps).getD iR [], (π.toFun u).val < (π.toFun v).val) ∧
          r = v :: ((dagResolvedVarsRun [] steps).getD iL [] ++
            (dagResolvedVarsRun [] steps).getD iR []) := by
  intro hv ho i hi
  have hsplit : steps = steps.take i ++ [steps[i]'hi] ++ steps.drop (i + 1) := by
    have hdrop : steps.drop i = (steps[i]'hi) :: steps.drop (i + 1) := List.drop_eq_getElem_cons hi
    calc steps = steps.take i ++ steps.drop i := (List.take_append_drop i steps).symm
      _ = steps.take i ++ ((steps[i]'hi) :: steps.drop (i + 1)) := by rw [hdrop]
      _ = steps.take i ++ [steps[i]'hi] ++ steps.drop (i + 1) := by
          rw [List.append_assoc, List.singleton_append]
  have hr : dagStepsRegular [] steps = true :=
    dagStepsOrdered_implies_regular π F [] [] steps rfl hv ho
  have hbase := step_resolvedVars_inv F steps hv hr i hi
  have ho' := ho
  rw [hsplit, dagStepsOrdered_append, dagStepsOrdered_append, Bool.and_eq_true,
    Bool.and_eq_true] at ho'
  let prefV := dagResolvedVarsRun [] (steps.take i)
  have hlenV : prefV.length = i := by
    dsimp only [prefV]
    rw [dagResolvedVarsRun_length, List.length_nil, Nat.zero_add, List.length_take]
    omega
  have hstepO : dagStepOrdered π prefV (steps[i]'hi) = true := by
    have h := ho'.1.2
    simp only [dagStepsOrdered, Bool.and_true] at h
    exact h
  have hprefV_eq : ∀ j (hj : j < i),
      (dagResolvedVarsRun [] steps).getD j [] = prefV.getD j [] := by
    intro j hj
    conv_lhs => rw [hsplit]
    rw [dagResolvedVarsRun_append, dagResolvedVarsRun_append,
      dagResolvedVarsRun_getD_prefix _ _ j (by rw [dagResolvedVarsRun_length, hlenV, List.length_singleton]; omega),
      dagResolvedVarsRun_getD_prefix _ _ j (by rw [hlenV]; exact hj)]
  cases hs : steps[i]'hi with
  | axiomClause c => rw [hs] at hbase; exact hbase
  | weaken idx c => rw [hs] at hbase; exact hbase
  | resolve v iL iR c =>
      rw [hs] at hbase hstepO
      obtain ⟨hiL, hiR, hpL, hpR, hsubL, hsubR, _, _, hrEq⟩ := hbase
      dsimp only [dagStepOrdered] at hstepO
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hstepO
      refine ⟨hiL, hiR, hpL, hpR, hsubL, hsubR, ?_, ?_, hrEq⟩
      · intro u hu; rw [hprefV_eq iL hiL] at hu; exact hstepO.1 u hu
      · intro u hu; rw [hprefV_eq iR hiR] at hu; exact hstepO.2 u hu

private theorem orderedProof_implies_dpsdSpoilerWin_aux {n k : Nat} {F : CNF n} {π : VarOrder n}
    (p : OrderedResProof π F) (hn : narrowWidth p.toDAGResProof ≤ k) :
    ∀ (i : Nat) (hi : i < p.steps.length) (ρ : PartialAssign n) (nextRank : Nat),
      (p.steps[i]'hi).clause.falsifiedBy ρ = true →
      (∀ u ∈ assignDom ρ, (π.reverse.toFun u).val < nextRank) →
      (∀ u ∈ (dagResolvedVarsRun [] p.steps).getD i [], nextRank ≤ (π.reverse.toFun u).val) →
      DPSDSpoilerWin F (k + 1) π.reverse ρ nextRank := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi ρ nextRank hf hdom_lt hr_ge
      have hspec := step_ordered_inv F π p.steps p.valid p.ordered i hi
      have hall_narrow := List.all_eq_true.mp ((narrowWidth_le_iff_all_isNarrowStep p.toDAGResProof).mp hn)
      have hnarrow := (isNarrowStep_iff_derivedWidth_le (p.steps[i]'hi)).mp
        (hall_narrow _ (List.getElem_mem hi))
      cases hs : p.steps[i]'hi with
      | axiomClause c =>
          rw [hs] at hspec hf
          exact DPSDSpoilerWin.win_falsified (List.any_eq_true.mpr ⟨c, hspec.1, hf⟩)
      | weaken idx c =>
          rw [hs] at hspec hf
          obtain ⟨hidx, hsub, hrEq⟩ := hspec
          rw [getD_eq_getElem_local p.steps (Nat.lt_trans hidx hi) (.axiomClause [])] at hsub
          rw [hrEq] at hr_ge
          exact ih idx hidx (Nat.lt_trans hidx hi) ρ nextRank
            (falsifiedBy_weaken_local hsub hf) hdom_lt hr_ge
      | resolve v iL iR c =>
          rw [hs] at hspec hf hnarrow
          obtain ⟨hiL, hiR, hpivL, hpivR, hsubL, hsubR, hordL, hordR, hrEq⟩ := hspec
          rw [getD_eq_getElem_local p.steps (Nat.lt_trans hiL hi) (.axiomClause [])] at hsubL
          rw [getD_eq_getElem_local p.steps (Nat.lt_trans hiR hi) (.axiomClause [])] at hsubR
          rw [hrEq] at hr_ge
          have hv_rank : nextRank ≤ (π.reverse.toFun v).val := hr_ge v List.mem_cons_self
          have hv_none : ρ v = none := by
            cases hrv : ρ v with
            | none => rfl
            | some _ =>
                exfalso
                have hlt := hdom_lt v ((mem_assignDom_iff ρ v).mpr (by rw [hrv]; rfl))
                omega
          let ρ' := assignRestrict ρ (clauseVars c)
          have hsub_ρ : SubAssign ρ' ρ := assignRestrict_subAssign ρ (clauseVars c)
          have hcard' : assignCard ρ' + 1 ≤ k + 1 := by
            have h1 : assignCard ρ' ≤ clauseVarWidth c := by
              simpa [clauseVarWidth] using assignCard_assignRestrict_le ρ (clauseVars c)
            have h2 := clauseVarWidth_le_clauseWidth c
            dsimp only [stepDerivedWidth] at hnarrow
            omega
          have hv_none' : ρ' v = none := by
            cases hrv : ρ' v with
            | none => rfl
            | some b =>
                exfalso
                have := hsub_ρ v b hrv
                rw [hv_none] at this
                cases this
          have hfc' : c.falsifiedBy ρ' = true :=
            falsifiedBy_assignRestrict_of_vars_sub (fun _ hlt => var_mem_clauseVars_of_mem hlt) hf
          have hch := falsifiedBy_resolve_children hv_none' hsubL hsubR hfc'
          have hdom_child : ∀ b : Bool, ∀ u ∈ assignDom (assignSet ρ' v b),
              (π.reverse.toFun u).val < (π.reverse.toFun v).val + 1 := by
            intro b u hu
            by_cases huv : u = v
            · subst huv; omega
            · rw [mem_assignDom_iff, assignSet_ne ρ' huv] at hu
              have hu_ρ := assignDom_subset_of_subAssign hsub_ρ u ((mem_assignDom_iff ρ' u).mpr hu)
              exact Nat.lt_of_lt_of_le (hdom_lt u hu_ρ) (Nat.le_succ_of_le hv_rank)
          refine DPSDSpoilerWin.win_query v hsub_ρ hcard' hv_rank ?_ ?_
          · refine ih iL hiL (Nat.lt_trans hiL hi) (assignSet ρ' v false)
              ((π.reverse.toFun v).val + 1) hch.1 (hdom_child false) ?_
            intro u hu
            exact (VarOrder.reverse_lt_iff π v u).mpr (hordL u hu)
          · refine ih iR hiR (Nat.lt_trans hiR hi) (assignSet ρ' v true)
              ((π.reverse.toFun v).val + 1) hch.2 (hdom_child true) ?_
            intro u hu
            exact (VarOrder.reverse_lt_iff π v u).mpr (hordR u hu)

/-- **GTT18 Theorem 3 (`[GTT18-P2-E6]`, Soundness):** Any narrow width-`≤ k` `OrderedResProof π F`
induces a fixed-order winning strategy for Spoiler in the `(k + 1)`-pebble DPSD game along
`σ := π.reverse`. -/
theorem hasNarrowOrderedWidth_implies_dpsdSpoilerWinsOn {n k : Nat} {F : CNF n}
    {π : VarOrder n} (h : HasNarrowOrderedWidth F π k) :
    DPSDSpoilerWinsOn F (k + 1) π.reverse := by
  obtain ⟨p, hn⟩ := h
  have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
  have hi : p.steps.length - 1 < p.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hlast : (p.steps[p.steps.length - 1]'hi).clause = [] := by
    rw [← List.getLast_eq_getElem p.nonempty]
    exact p.last_nil
  have hf : (p.steps[p.steps.length - 1]'hi).clause.falsifiedBy (emptyAssign n) = true := by
    rw [hlast]; rfl
  refine orderedProof_implies_dpsdSpoilerWin_aux p hn (p.steps.length - 1) hi (emptyAssign n) 0 hf ?_ ?_
  · intro u hu; simp at hu
  · intro u _; exact Nat.zero_le _

private theorem dpsdSpoilerWin_implies_dpMinLitSteps {n k : Nat} {F : CNF n} {σ : VarOrder n}
    {ρ : PartialAssign n} {nextRank : Nat}
    (hwin : DPSDSpoilerWin F (k + 1) σ ρ nextRank)
    (hdom : ∀ u ∈ assignDom ρ, (σ.toFun u).val < nextRank) :
    ∃ (steps : List (DAGResStep n)) (hne : steps ≠ []),
      dagStepsValid F [] steps = true ∧
      dpMinLitElimSteps σ.reverse [] steps = true ∧
      steps.all (isNarrowStep k) = true ∧
      (steps.getLast hne).clause.falsifiedBy ρ = true := by
  induction hwin with
  | @win_falsified ρ nextRank hf =>
      unfold CNF.hasFalsifiedClause at hf
      obtain ⟨c, hcF, hcf⟩ := List.any_eq_true.mp hf
      refine ⟨[.axiomClause c], List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
      · simp [dagStepsValid, DAGResStep.isValid, hcF]
      · simp [dpMinLitElimSteps, dpMinLitElimStep]
      · simp [isNarrowStep]
      · simpa [DAGResStep.clause] using hcf
  | @win_query ρ ρ' nextRank v hsub hcard hvRank _ _ ihF ihT =>
      have hdom' : ∀ u ∈ assignDom ρ', (σ.toFun u).val < nextRank :=
        fun u hu => hdom u (assignDom_subset_of_subAssign hsub u hu)
      have hdom_child : ∀ b : Bool, ∀ u ∈ assignDom (assignSet ρ' v b),
          (σ.toFun u).val < (σ.toFun v).val + 1 := by
        intro b u hu
        by_cases huv : u = v
        · subst huv; omega
        · rw [mem_assignDom_iff, assignSet_ne ρ' huv] at hu
          exact Nat.lt_of_lt_of_le (hdom' u ((mem_assignDom_iff ρ' u).mpr hu))
            (Nat.le_succ_of_le hvRank)
      obtain ⟨sF, hneF, hvF, hdpF, hnF, hfF⟩ := ihF (hdom_child false)
      obtain ⟨sT, hneT, hvT, hdpT, hnT, hfT⟩ := ihT (hdom_child true)
      let cF := (sF.getLast hneF).clause
      let cT := (sT.getLast hneT).clause
      by_cases hmemF : (⟨v, true⟩ : Lit n) ∈ cF
      · by_cases hmemT : (⟨v, false⟩ : Lit n) ∈ cT
        · let c := SubResolutionHierarchyCore.exactResolvent cF cT v
          let iL := sF.length - 1
          let iR := sF.length + (sT.length - 1)
          let sT_sh := sT.map (shiftDAGStep sF.length)
          let stepRes : DAGResStep n := .resolve v iL iR c
          let steps := sF ++ sT_sh ++ [stepRes]
          have hne : steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hposF : 0 < sF.length := List.length_pos_of_ne_nil hneF
          have hposT : 0 < sT.length := List.length_pos_of_ne_nil hneT
          have hiL_lt : iL < sF.length := Nat.sub_lt hposF Nat.one_pos
          have hiR_sub : sT.length - 1 < sT.length := Nat.sub_lt hposT Nat.one_pos
          let prefC := (sF ++ sT_sh).map DAGResStep.clause
          have hgetCL : prefC[iL]? = some cF := by
            dsimp only [prefC]
            rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hiL_lt),
              List.getElem?_map, List.getElem?_eq_getElem hiL_lt, Option.map_some,
              ← List.getLast_eq_getElem hneF]
          have hgetCR : prefC[iR]? = some cT := by
            dsimp only [prefC, iR, sT_sh]
            rw [List.map_append,
              List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
              List.length_map, Nat.add_sub_cancel_left, List.map_map, List.getElem?_map,
              List.getElem?_eq_getElem hiR_sub, Option.map_some, Function.comp_apply,
              shiftDAGStep_clause, ← List.getLast_eq_getElem hneT]
          have hfc_ρ' : c.falsifiedBy ρ' = true := falsifiedBy_exactResolvent hfF hfT
          have hfc_ρ : c.falsifiedBy ρ = true := Clause.falsifiedBy_of_sub hsub hfc_ρ'
          have hcw : clauseWidth c ≤ k := Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy hfc_ρ') (by omega)
          have hdpRes : dpMinLitElimSteps σ.reverse [] steps = true := by
            dsimp only [steps]
            rw [dpMinLitElimSteps_append, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [dpMinLitElimSteps_append, Bool.and_eq_true, List.nil_append]
              refine ⟨hdpF, ?_⟩
              have hsh := dpMinLitElimSteps_shift_local σ.reverse (sF.map DAGResStep.clause) sT (prevC := []) hdpT
              rwa [List.append_nil, List.length_map] at hsh
            · simp only [dpMinLitElimSteps, List.nil_append, Bool.and_true]
              change dpMinLitElimStep σ.reverse prefC stepRes = true
              dsimp only [stepRes, dpMinLitElimStep]
              rw [hgetCL, hgetCR]
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
              refine ⟨⟨⟨exactResValid_exactResolvent hmemF hmemT, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩,
                  fun lt hlt => ?_⟩
              · have hfb := (Clause.falsifiedBy_iff _ cF).mp hfF lt hlt
                by_cases hv : lt.var = v
                · rw [hv]
                · have hdom_u : lt.var ∈ assignDom ρ' := by
                    rw [mem_assignDom_iff]
                    rw [← assignSet_ne ρ' hv, hfb]; rfl
                  have hlt_σ : (σ.toFun lt.var).val < (σ.toFun v).val :=
                    Nat.lt_of_lt_of_le (hdom' lt.var hdom_u) hvRank
                  exact Nat.le_of_lt ((VarOrder.reverse_lt_iff σ v lt.var).mpr hlt_σ)
              · have hfb := (Clause.falsifiedBy_iff _ cT).mp hfT lt hlt
                by_cases hv : lt.var = v
                · rw [hv]
                · have hdom_u : lt.var ∈ assignDom ρ' := by
                    rw [mem_assignDom_iff]
                    rw [← assignSet_ne ρ' hv, hfb]; rfl
                  have hlt_σ : (σ.toFun lt.var).val < (σ.toFun v).val :=
                    Nat.lt_of_lt_of_le (hdom' lt.var hdom_u) hvRank
                  exact Nat.le_of_lt ((VarOrder.reverse_lt_iff σ v lt.var).mpr hlt_σ)
              · have hne_v := lit_var_ne_of_falsifiedBy_assignSet hfF hfT hlt
                have hdom_u : lt.var ∈ assignDom ρ' := by
                  rw [mem_assignDom_iff, (Clause.falsifiedBy_iff _ c).mp hfc_ρ' lt hlt]; rfl
                have hlt_σ : (σ.toFun lt.var).val < (σ.toFun v).val :=
                  Nat.lt_of_lt_of_le (hdom' lt.var hdom_u) hvRank
                exact (VarOrder.reverse_lt_iff σ v lt.var).mpr hlt_σ
          have hvRes : dagStepsValid F [] steps = true := by
            dsimp only [steps]
            rw [dagStepsValid_append_local, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [dagStepsValid_append_local, Bool.and_eq_true, List.nil_append]
              refine ⟨hvF, ?_⟩
              have hsh := dagStepsValid_shift_local (sF.map DAGResStep.clause) sT (prev := []) hvT
              rwa [List.append_nil, List.length_map] at hsh
            · simp only [dagStepsValid, List.nil_append, Bool.and_true]
              change stepRes.isValid F prefC = true
              dsimp only [stepRes, DAGResStep.isValid]
              rw [hgetCL, hgetCR]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨hmemF, hmemT⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
              · by_cases heq : lt = ⟨v, true⟩
                · exact Or.inl heq
                · exact Or.inr ((SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mpr
                    (Or.inl ⟨heq, hlt⟩))
              · by_cases heq : lt = ⟨v, false⟩
                · exact Or.inl heq
                · exact Or.inr ((SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mpr
                    (Or.inr ⟨heq, hlt⟩))
          have hnRes : steps.all (isNarrowStep k) = true := by
            dsimp only [steps]
            rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨hnF, ?_⟩, ?_⟩
            · rw [List.all_map]
              exact List.all_eq_true.mpr fun s hs => by
                rw [Function.comp_apply, shiftDAGStep_isNarrowStep]
                exact List.all_eq_true.mp hnT s hs
            · simp [stepRes, isNarrowStep, hcw]
          refine ⟨steps, hne, hvRes, hdpRes, hnRes, ?_⟩
          dsimp only [steps]
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
          exact hfc_ρ
        · have hfT_ρ' : cT.falsifiedBy ρ' = true :=
            falsifiedBy_assignSet_elim (by simpa using hmemT) hfT
          exact ⟨sT, hneT, hvT, hdpT, hnT, Clause.falsifiedBy_of_sub hsub hfT_ρ'⟩
      · have hfF_ρ' : cF.falsifiedBy ρ' = true :=
          falsifiedBy_assignSet_elim (by simpa using hmemF) hfF
        exact ⟨sF, hneF, hvF, hdpF, hnF, Clause.falsifiedBy_of_sub hsub hfF_ρ'⟩

/-- **GTT18 Theorem 3 (`[GTT18-P2-E6]`, Completeness):** Fixed-order `DPSDSpoilerWinsOn F (k + 1) σ`
compiles into a narrow width-`≤ k` `dpMinLitElimSteps σ.reverse` refutation of `F`. -/
theorem dpsdSpoilerWinsOn_implies_hasNarrowDPMinLitWidth {n k : Nat} {F : CNF n}
    {σ : VarOrder n} (h : DPSDSpoilerWinsOn F (k + 1) σ) :
    HasNarrowDPMinLitWidth F σ.reverse k := by
  obtain ⟨steps, hne, hv, hdp, hn, hf⟩ :=
    dpsdSpoilerWin_implies_dpMinLitSteps h (fun u hu => by simp at hu)
  have hnil : (steps.getLast hne).clause = [] := (Clause.falsifiedBy_emptyAssign_iff _).mp hf
  let δ : DAGResProof F := ⟨steps, hv, hne, hnil⟩
  exact ⟨δ, (narrowWidth_le_iff_all_isNarrowStep δ).mpr hn, hdp⟩

/-- **GTT18 Theorem 3 (`[GTT18-P2-E6]`, Fixed-Order Equivalence):** For every fixed global order
`σ : VarOrder n`, DPSD game victory with `k + 1` pebbles equals narrow width-`≤ k` `σ.reverse`-ordered
Resolution and narrow `σ.reverse`-DP minimal-literal Resolution. -/
theorem dpsdSpoilerWinsOn_iff_ordered {n k : Nat} (F : CNF n) (σ : VarOrder n) :
    (DPSDSpoilerWinsOn F (k + 1) σ ↔ HasNarrowDPMinLitWidth F σ.reverse k) ∧
    (DPSDSpoilerWinsOn F (k + 1) σ ↔ HasNarrowOrderedWidth F σ.reverse k) := by
  have h1 : DPSDSpoilerWinsOn F (k + 1) σ → HasNarrowDPMinLitWidth F σ.reverse k :=
    dpsdSpoilerWinsOn_implies_hasNarrowDPMinLitWidth
  have h2 : HasNarrowDPMinLitWidth F σ.reverse k → HasNarrowOrderedWidth F σ.reverse k :=
    hasNarrowOrderedWidth_of_dpMinLit
  have h3 : HasNarrowOrderedWidth F σ.reverse k → DPSDSpoilerWinsOn F (k + 1) σ := by
    rintro ⟨p, hn⟩
    have hpos : 0 < p.steps.length := List.length_pos_of_ne_nil p.nonempty
    have hi : p.steps.length - 1 < p.steps.length := Nat.sub_lt hpos Nat.one_pos
    have hlast : (p.steps[p.steps.length - 1]'hi).clause = [] := by
      rw [← List.getLast_eq_getElem p.nonempty]; exact p.last_nil
    have hf : (p.steps[p.steps.length - 1]'hi).clause.falsifiedBy (emptyAssign n) = true := by
      rw [hlast]; rfl
    have hwin_rr := orderedProof_implies_dpsdSpoilerWin_aux p hn (p.steps.length - 1) hi
      (emptyAssign n) 0 hf (fun u hu => by simp at hu) (fun u _ => Nat.zero_le _)
    have hcongr : ∀ {ρ nextRank},
        DPSDSpoilerWin F (k + 1) σ.reverse.reverse ρ nextRank →
        DPSDSpoilerWin F (k + 1) σ ρ nextRank := by
      intro ρ nextRank hw0
      induction hw0 with
      | win_falsified h0 => exact DPSDSpoilerWin.win_falsified h0
      | win_query v hsub hc hrank _ _ ihF ihT =>
          rw [VarOrder.reverse_reverse_toFun σ v] at hrank ihF ihT
          exact DPSDSpoilerWin.win_query v hsub hc hrank ihF ihT
    exact hcongr hwin_rr
  exact ⟨⟨h1, fun hd => h3 (h2 hd)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

/-- Existential **GTT18 Theorem 3 (`[GTT18-P2-E6]`):** Spoiler wins the DPSD `(k + 1)`-pebble game
along some global order `σ` iff `F` admits a narrow width-`≤ k` `OrderedResProof` (equivalently
`dpMinLitElimSteps` refutation). -/
theorem dpsdSpoilerWins_iff_exists_ordered {n k : Nat} (F : CNF n) :
    (DPSDSpoilerWins F (k + 1) ↔ ∃ π : VarOrder n, HasNarrowOrderedWidth F π k) ∧
    (DPSDSpoilerWins F (k + 1) ↔ ∃ π : VarOrder n, HasNarrowDPMinLitWidth F π k) := by
  constructor
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.reverse, (dpsdSpoilerWinsOn_iff_ordered F σ).2.mp hσ⟩
    · rintro ⟨π, hπ⟩
      exact ⟨π.reverse, hasNarrowOrderedWidth_implies_dpsdSpoilerWinsOn hπ⟩
  · constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ.reverse, (dpsdSpoilerWinsOn_iff_ordered F σ).1.mp hσ⟩
    · rintro ⟨π, hπ⟩
      exact ⟨π.reverse, hasNarrowOrderedWidth_implies_dpsdSpoilerWinsOn
        (hasNarrowOrderedWidth_of_dpMinLit hπ)⟩

/-- Standard-width specialization of **GTT18 Theorem 3** under `cnfWidth F ≤ k`. -/
theorem dpsdSpoilerWins_iff_orderedWidth_of_cnfWidth_le {n k : Nat} {F : CNF n}
    (hk : cnfWidth F ≤ k) :
    DPSDSpoilerWins F (k + 1) ↔
      ∃ π : VarOrder n, ∃ p : OrderedResProof π F, p.toDAGResProof.width ≤ k := by
  rw [(dpsdSpoilerWins_iff_exists_ordered F).1]
  constructor
  · rintro ⟨π, p, hn⟩
    exact ⟨π, p, Nat.le_trans (width_le_max_narrowWidth_cnfWidth p.toDAGResProof)
      (Nat.max_le.mpr ⟨hn, hk⟩)⟩
  · rintro ⟨π, p, hw⟩
    exact ⟨π, p, Nat.le_trans (narrowWidth_le_width p.toDAGResProof) hw⟩

/-! ## Section 4: Non-Interactive Spoiler–Duplicator Game (`nisd`) & Theorems 4–5 (`Vs = nisd`) -/

/-- Check whether `ρ : PartialAssign n` has exact variable domain `S : Finset (Fin n)`. -/
def HasExactDom {n : Nat} (ρ : PartialAssign n) (S : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, (ρ v).isSome = true ↔ v ∈ S

/-- Two partial assignments agree on every variable in `S₁ ∩ S₂`. -/
def AgreeOnInter {n : Nat} (S₁ S₂ : Finset (Fin n)) (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ v : Fin n, v ∈ S₁ → v ∈ S₂ → ρ₁ v = ρ₂ v

/-- Duplicator survival along a non-empty variable-set sequence `seq : List (Finset (Fin n))`:
there exists a matching sequence of partial assignments `ρ_i` with `Dom(ρ_i) = S_i`, each
locally consistent with `F`, and agreeing on `S_i ∩ S_{i+1}`. -/
def NISDDuplicatorSurvivesFrom {n : Nat} (F : CNF n) :
    (S₀ : Finset (Fin n)) → (ρ₀ : PartialAssign n) → List (Finset (Fin n)) → Prop
  | _, _, [] => True
  | S₀, ρ₀, S₁ :: rest =>
      ∃ ρ₁ : PartialAssign n,
        HasExactDom ρ₁ S₁ ∧
        LocallyConsistent F ρ₁ ∧
        AgreeOnInter S₀ S₁ ρ₀ ρ₁ ∧
        NISDDuplicatorSurvivesFrom F S₁ ρ₁ rest

/-- Duplicator survives a non-interactive Spoiler sequence `seq` if `seq` admits a valid consistent
chain of partial assignments. For `seq = []`, Duplicator survives vacuously. -/
def NISDDuplicatorSurvivesSeq {n : Nat} (F : CNF n) : List (Finset (Fin n)) → Prop
  | [] => True
  | S₀ :: rest =>
      ∃ ρ₀ : PartialAssign n,
        HasExactDom ρ₀ S₀ ∧
        LocallyConsistent F ρ₀ ∧
        NISDDuplicatorSurvivesFrom F S₀ ρ₀ rest

/-- A valid NISD Spoiler strategy of width `≤ k`: a non-empty sequence `seq` of variable sets
of cardinality `≤ k` for which no consistent Duplicator chain exists. -/
def NISDWinSeq {n : Nat} (F : CNF n) (k : Nat) (seq : List (Finset (Fin n))) : Prop :=
  seq ≠ [] ∧ (∀ S ∈ seq, S.card ≤ k) ∧ ¬ NISDDuplicatorSurvivesSeq F seq

/-- Spoiler wins the `k`-variable non-interactive Spoiler–Duplicator game `nisd(F) ≤ k`. -/
def NISDSpoilerWins {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin n)), NISDWinSeq F k seq

private theorem assignRestrict_finset_dom {n : Nat} (a : Assignment n) (S : Finset (Fin n)) :
    HasExactDom (fun v => if v ∈ S then some (a v) else none) S := by
  intro v
  by_cases hv : v ∈ S <;> simp [hv]

private theorem resConfigTrace_nonempty {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) : resConfigTrace cfg ss ≠ [] := by
  cases ss <;> simp [resConfigTrace]

private theorem resConfigStep_sound_local_ext {n : Nat} (F : CNF n) (cfg : List (Clause n))
    (s : ResConfigStep n) (hs : s.isValid F cfg = true) (a : Assignment n)
    (hF : ∀ c ∈ F, (∀ lt ∈ c, lt.var ∈ cfgVarSet (s.next cfg)) → c.eval a = true)
    (hcfg : ∀ c ∈ cfg, c.eval a = true) :
    ∀ c ∈ s.next cfg, c.eval a = true := by
  intro c hc
  cases s with
  | download c₀ =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · obtain rfl := List.mem_singleton.mp h2
        apply hF c (of_decide_eq_true hs)
        intro lt hlt
        exact mem_cfgVarSet_iff.mpr ⟨c, List.mem_append_right _ List.mem_cons_self, lt, hlt, rfl⟩
  | resolve v iL iR =>
      rcases List.mem_append.mp hc with h1 | h2
      · exact hcfg c h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [ResConfigStep.isValid] at hs
        cases hL : cfg[iL]? with
        | none => rw [hL] at hs; cases hs
        | some cL =>
            cases hR : cfg[iR]? with
            | none => rw [hL, hR] at hs; cases hs
            | some cR =>
                have hiL : iL < cfg.length := (List.getElem?_eq_some_iff.mp hL).1
                have hiR : iR < cfg.length := (List.getElem?_eq_some_iff.mp hR).1
                have hcL : cfg.getD iL [] ∈ cfg := by
                  rw [getD_eq_getElem_local cfg hiL []]; exact List.getElem_mem hiL
                have hcR : cfg.getD iR [] ∈ cfg := by
                  rw [getD_eq_getElem_local cfg hiR []]; exact List.getElem_mem hiR
                exact ResolutionBlackboardSpaceCore.exactResolvent_eval_true (hcfg _ hcL) (hcfg _ hcR)
  | erase keep =>
      simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      dsimp only [ResConfigStep.next] at hc
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hc
      have hilt : idx < cfg.length := hs.2 idx hidx
      rw [getD_eq_getElem_local cfg hilt []]
      exact hcfg _ (List.getElem_mem hilt)

private theorem clause_eval_of_locallyConsistent {n : Nat} {F : CNF n} {ρ : PartialAssign n}
    {S : Finset (Fin n)} (hlc : LocallyConsistent F ρ)
    (a : Assignment n) (hagree : ∀ v ∈ S, ρ v = some (a v)) :
    ∀ c ∈ F, (∀ lt ∈ c, lt.var ∈ S) → c.eval a = true := by
  intro c hc hvars
  have hnf := (locallyConsistent_iff F ρ).mp hlc c hc
  cases hev : c.eval a with
  | true => rfl
  | false =>
      exfalso
      have hf : c.falsifiedBy ρ = true := by
        rw [Clause.falsifiedBy_iff]
        intro lt hlt
        have hlt_f : lt.eval a = false := by
          cases hle : lt.eval a with
          | false => rfl
          | true =>
              have hct := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, hle⟩
              rw [hct] at hev; cases hev
        have hrv := hagree lt.var (hvars lt hlt)
        rw [hrv]
        cases hs : lt.sign <;> simp [Lit.eval, hs] at hlt_f ⊢ <;> exact hlt_f
      rw [hnf] at hf
      cases hf

private theorem resConfigTrace_head_tail {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) :
    ∃ tl, resConfigTrace cfg ss = cfg :: tl := by
  cases ss <;> exact ⟨_, rfl⟩

private theorem resConfigTrace_survives_blocks_nil {n : Nat} (F : CNF n) :
    ∀ (cfg : List (Clause n)) (ss : List (ResConfigStep n)),
      resConfigValid F cfg ss = true →
      ∀ (a₀ : Assignment n),
        (∀ c ∈ cfg, c.eval a₀ = true) →
        ∀ (ρ₀ : PartialAssign n),
          HasExactDom ρ₀ (cfgVarSet cfg) →
          (∀ v ∈ cfgVarSet cfg, ρ₀ v = some (a₀ v)) →
          NISDDuplicatorSurvivesFrom F (cfgVarSet cfg) ρ₀
            ((resConfigTrace cfg ss).tail.map cfgVarSet) →
          [] ∉ resConfigRun cfg ss := by
  intro cfg ss
  induction ss generalizing cfg with
  | nil =>
      intro _ a₀ hcfg _ _ _ _ hnil
      simp only [resConfigRun] at hnil
      have hev := hcfg [] hnil
      cases hev
  | cons s ss ih =>
      intro hv a₀ hcfg ρ₀ hdom₀ hagr₀ hsurv hnil
      simp only [resConfigValid, Bool.and_eq_true] at hv
      obtain ⟨tl, htl⟩ := resConfigTrace_head_tail (s.next cfg) ss
      have htr : (resConfigTrace cfg (s :: ss)).tail.map cfgVarSet =
          cfgVarSet (s.next cfg) :: tl.map cfgVarSet := by
        simp only [resConfigTrace, List.tail_cons, htl, List.map_cons]
      rw [htr] at hsurv
      dsimp only [NISDDuplicatorSurvivesFrom] at hsurv
      obtain ⟨ρ₁, hdom₁, hlc₁, hagr₁, hrest⟩ := hsurv
      let a₁ : Assignment n := fun v =>
        match ρ₁ v with
        | some b => b
        | none => a₀ v
      have hagr_a₁ : ∀ v ∈ cfgVarSet (s.next cfg), ρ₁ v = some (a₁ v) := by
        intro v hv_mem
        have hsome := (hdom₁ v).mpr hv_mem
        cases hrv : ρ₁ v with
        | none => rw [hrv] at hsome; cases hsome
        | some b => simp [a₁, hrv]
      have hagree_cfg : ∀ c ∈ cfg, c.eval a₁ = c.eval a₀ := by
        intro c hc
        have hall_eq : ∀ lt ∈ c, lt.eval a₁ = lt.eval a₀ := by
          intro lt hlt
          have hmem₀ : lt.var ∈ cfgVarSet cfg :=
            mem_cfgVarSet_iff.mpr ⟨c, hc, lt, hlt, rfl⟩
          by_cases hmem₁ : lt.var ∈ cfgVarSet (s.next cfg)
          · have heq := hagr₁ lt.var hmem₀ hmem₁
            rw [hagr₀ lt.var hmem₀, hagr_a₁ lt.var hmem₁, Option.some.injEq] at heq
            dsimp only [Lit.eval]
            rw [heq]
          · have hnone : ρ₁ lt.var = none := by
              cases hrv : ρ₁ lt.var with
              | none => rfl
              | some _ => exact False.elim (hmem₁ ((hdom₁ lt.var).mp (by rw [hrv]; rfl)))
            have ha1 : a₁ lt.var = a₀ lt.var := by simp [a₁, hnone]
            dsimp only [Lit.eval]
            rw [ha1]
        have h1 : ∀ c' : Clause n, (∀ lt ∈ c', lt.eval a₁ = lt.eval a₀) → c'.eval a₁ = c'.eval a₀ := by
          intro c' hc'
          induction c' with
          | nil => rfl
          | cons l ls ihl =>
              change (l.eval a₁ || Clause.eval ls a₁) = (l.eval a₀ || Clause.eval ls a₀)
              rw [hc' l List.mem_cons_self, ihl (fun x hx => hc' x (List.mem_cons_of_mem _ hx))]
        exact h1 c hall_eq
      have hcfg₁ : ∀ c ∈ s.next cfg, c.eval a₁ = true := by
        refine resConfigStep_sound_local_ext F cfg s hv.1 a₁ ?_ fun c hc => ?_
        · exact clause_eval_of_locallyConsistent hlc₁ a₁ hagr_a₁
        · rw [hagree_cfg c hc]; exact hcfg c hc
      exact ih (s.next cfg) hv.2 a₁ hcfg₁ ρ₁ hdom₁ hagr_a₁
        (by simpa only [htl, List.tail_cons] using hrest) hnil

/-- **GTT18 Theorem 4:** Any weakening-free `ResConfigProof F` of variable space `≤ k` induces a
winning non-interactive Spoiler strategy of cardinality `≤ k` (`nisd(F) ≤ k`). -/
theorem resConfig_varSpace_le_implies_nisdSpoilerWins {n k : Nat} {F : CNF n}
    (π : ResConfigProof F) (hvs : π.varSpace ≤ k) : NISDSpoilerWins F k := by
  let seq := (resConfigTrace [] π.steps).map cfgVarSet
  refine ⟨seq, ?_, ?_, ?_⟩
  · dsimp only [seq]
    cases htr : resConfigTrace [] π.steps with
    | nil => exact absurd htr (resConfigTrace_nonempty [] π.steps)
    | cons m ms => simp
  · intro S hS
    dsimp only [seq] at hS
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hS
    exact Nat.le_trans (cfgResVarSpace_le_resConfig_varSpace π hm) hvs
  · intro hsurv
    cases hst : π.steps with
    | nil =>
        have hnil := π.derives_nil
        rw [hst, resConfigRun] at hnil
        cases hnil
    | cons s ss =>
        have hseq_eq : seq = ∅ :: ((resConfigTrace [] π.steps).tail.map cfgVarSet) := by
          dsimp only [seq]
          rw [hst]
          simp [resConfigTrace, cfgVarSet]
        rw [hseq_eq] at hsurv
        dsimp only [NISDDuplicatorSurvivesSeq] at hsurv
        obtain ⟨ρ₀, hdom₀, _, hrest⟩ := hsurv
        have hdom_nil : HasExactDom ρ₀ (cfgVarSet []) := by
          simpa [cfgVarSet] using hdom₀
        exact resConfigTrace_survives_blocks_nil F [] π.steps π.valid (fun _ => false)
          (fun _ hc => nomatch hc) ρ₀ hdom_nil (fun _ hv => by simp [cfgVarSet] at hv)
          (by simpa [hst, resConfigTrace, cfgVarSet] using hrest) π.derives_nil

/-! ### Constructive NISD-to-`ResConfigProof` Compiler (`buildNISDProof` — Theorem 5 & Lemma 6) -/

/-- Check whether clause `c` is non-tautological (`∀ lt ∈ c, ⟨lt.var, !lt.sign⟩ ∉ c`). -/
private def nonTaut {n : Nat} (c : Clause n) : Bool :=
  c.all fun lt => decide (⟨lt.var, !lt.sign⟩ ∉ c)

private theorem nonTaut_eq_true_iff {n : Nat} {c : Clause n} :
    nonTaut c = true ↔ ∀ lt ∈ c, ⟨lt.var, !lt.sign⟩ ∉ c := by
  simp only [nonTaut, List.all_eq_true, decide_eq_true_eq]

private theorem nonTaut_of_eval_false {n : Nat} {c : Clause n} {a : Assignment n}
    (hf : Clause.eval c a = false) : nonTaut c = true := by
  rw [nonTaut_eq_true_iff]
  intro lt hlt hneg
  have h1 : lt.eval a = false := by
    cases hl : lt.eval a with
    | false => rfl
    | true =>
        have hct := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, hl⟩
        rw [hct] at hf; cases hf
  have h2 : (⟨lt.var, !lt.sign⟩ : Lit n).eval a = false := by
    cases hl : (⟨lt.var, !lt.sign⟩ : Lit n).eval a with
    | false => rfl
    | true =>
        have hct := (Clause.eval_eq_true_iff c a).mpr ⟨⟨lt.var, !lt.sign⟩, hneg, hl⟩
        rw [hct] at hf; cases hf
  cases hls : lt.sign <;> simp [Lit.eval, hls] at h1 h2 <;> simp_all

private theorem exactResolvent_var_ne_of_nonTaut {n : Nat} {cL cR : Clause n} {v : Fin n}
    (hntL : nonTaut cL = true) (hntR : nonTaut cR = true)
    (hL : ⟨v, true⟩ ∈ cL) (hR : ⟨v, false⟩ ∈ cR)
    {lt : Lit n} (hlt : lt ∈ ResolutionBlackboardSpaceCore.exactResolvent cL cR v) :
    lt.var ≠ v := by
  intro hv
  rw [exactResolvent_eq] at hlt
  rcases (SubResolutionHierarchyCore.mem_exactResolvent cL cR v lt).mp hlt with
    ⟨hne, hmem⟩ | ⟨hne, hmem⟩
  · have hn := (nonTaut_eq_true_iff.mp hntL) ⟨v, true⟩ hL
    cases lt with
    | mk lv ls =>
        dsimp only at hv
        subst hv
        cases ls
        · exact hn hmem
        · exact hne rfl
  · have hn := (nonTaut_eq_true_iff.mp hntR) ⟨v, false⟩ hR
    cases lt with
    | mk lv ls =>
        dsimp only at hv
        subst hv
        cases ls
        · exact hne rfl
        · exact hn hmem

/-- Single-variable Davis–Putnam elimination step in `ResConfigStep`: resolves all positive
occurrences of `v` against all negative occurrences of `v` using original indices `< cfg.length`,
then erases all tautologies and all clauses mentioning `v`. -/
private def dpElimVarSteps {n : Nat} (v : Fin n) (cfg : List (Clause n)) :
    List (ResConfigStep n) :=
  let posIdxs := (List.range cfg.length).filter fun i => decide (⟨v, true⟩ ∈ cfg.getD i [])
  let negIdxs := (List.range cfg.length).filter fun j => decide (⟨v, false⟩ ∈ cfg.getD j [])
  let pairs := (posIdxs.flatMap fun i => negIdxs.map fun j => (i, j)).filter fun p =>
    nonTaut (ResolutionBlackboardSpaceCore.exactResolvent (cfg.getD p.1 []) (cfg.getD p.2 []) v)
  let resSteps := pairs.map fun p => ResConfigStep.resolve v p.1 p.2
  let midCfg := resConfigRun cfg resSteps
  let keepIdxs := (List.range midCfg.length).filter fun k =>
    let c := midCfg.getD k []
    nonTaut c && c.all fun lt => decide (lt.var ≠ v)
  resSteps ++ [.erase keepIdxs]

private def listFlatMapResPairs (posIdxs negIdxs : List Nat) : List (Nat × Nat) :=
  posIdxs.flatMap fun i => negIdxs.map fun j => (i, j)

private theorem resSteps_eq_map_pairs {n : Nat} (v : Fin n) (posIdxs negIdxs : List Nat) :
    (posIdxs.flatMap fun i => negIdxs.map fun j => ResConfigStep.resolve v i j) =
      (listFlatMapResPairs posIdxs negIdxs).map (fun p => ResConfigStep.resolve v p.1 p.2) := by
  dsimp only [listFlatMapResPairs]
  induction posIdxs with
  | nil => rfl
  | cons i is ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, ih]

private theorem resSteps_prefix_inv {n : Nat} (F : CNF n) (v : Fin n) (origCfg : List (Clause n))
    (hntOrig : ∀ c ∈ origCfg, nonTaut c = true) :
    ∀ (pairs : List (Nat × Nat)),
      (∀ p ∈ pairs, p.1 < origCfg.length ∧ ⟨v, true⟩ ∈ origCfg.getD p.1 [] ∧
        p.2 < origCfg.length ∧ ⟨v, false⟩ ∈ origCfg.getD p.2 [] ∧
        nonTaut (ResolutionBlackboardSpaceCore.exactResolvent
          (origCfg.getD p.1 []) (origCfg.getD p.2 []) v) = true) →
      ∀ (ext : List (Clause n)),
        (∀ c ∈ ext, (c.map Lit.var).toFinset ⊆ cfgVarSet origCfg ∧ nonTaut c = true) →
        let ss := pairs.map (fun p => ResConfigStep.resolve v p.1 p.2)
        resConfigValid F (origCfg ++ ext) ss = true ∧
        (∀ m ∈ resConfigTrace (origCfg ++ ext) ss, cfgVarSet m ⊆ cfgVarSet origCfg ∧
          ∀ c ∈ m, nonTaut c = true) ∧
        (∀ p ∈ pairs, ResolutionBlackboardSpaceCore.exactResolvent
          (origCfg.getD p.1 []) (origCfg.getD p.2 []) v ∈ resConfigRun (origCfg ++ ext) ss) := by
  intro pairs hpairs ext hext
  induction pairs generalizing ext with
  | nil =>
      refine ⟨rfl, fun m hm => ?_, fun _ h => nomatch h⟩
      simp only [List.map_nil, resConfigTrace, List.mem_singleton] at hm
      subst hm
      refine ⟨fun u hu => ?_, fun c hc => ?_⟩
      · obtain ⟨c, hc, l, hl, rfl⟩ := mem_cfgVarSet_iff.mp hu
        rcases List.mem_append.mp hc with h1 | h2
        · exact mem_cfgVarSet_iff.mpr ⟨c, h1, l, hl, rfl⟩
        · exact (hext c h2).1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
      · rcases List.mem_append.mp hc with h1 | h2
        · exact hntOrig c h1
        · exact (hext c h2).2
  | cons p ps ih =>
      obtain ⟨hi_lt, hpi, hj_lt, hpj, hr_nt⟩ := hpairs p List.mem_cons_self
      let cur := origCfg ++ ext
      have hget1 : cur[p.1]? = some (origCfg.getD p.1 []) := by
        dsimp only [cur]
        rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt,
          getD_eq_getElem_local origCfg hi_lt []]
      have hget2 : cur[p.2]? = some (origCfg.getD p.2 []) := by
        dsimp only [cur]
        rw [List.getElem?_append_left hj_lt, List.getElem?_eq_getElem hj_lt,
          getD_eq_getElem_local origCfg hj_lt []]
      have hs_val : (ResConfigStep.resolve v p.1 p.2).isValid F cur = true := by
        dsimp only [ResConfigStep.isValid]
        rw [hget1, hget2]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hpi, hpj⟩
      let r := ResolutionBlackboardSpaceCore.exactResolvent (origCfg.getD p.1 [])
        (origCfg.getD p.2 []) v
      have hr_eq : (ResConfigStep.resolve v p.1 p.2).next cur = origCfg ++ (ext ++ [r]) := by
        dsimp only [ResConfigStep.next, cur, r]
        rw [getD_append_left_local origCfg ext hi_lt [],
          getD_append_left_local origCfg ext hj_lt [], List.append_assoc]
      have hr_vars : (r.map Lit.var).toFinset ⊆ cfgVarSet origCfg := by
        intro u hu
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        dsimp only [r] at hlt
        rw [exactResolvent_eq] at hlt
        rcases (SubResolutionHierarchyCore.mem_exactResolvent _ _ v lt).mp hlt with
          ⟨_, hm⟩ | ⟨_, hm⟩
        · exact mem_cfgVarSet_iff.mpr ⟨origCfg.getD p.1 [],
            by rw [getD_eq_getElem_local origCfg hi_lt []]; exact List.getElem_mem hi_lt,
            lt, hm, rfl⟩
        · exact mem_cfgVarSet_iff.mpr ⟨origCfg.getD p.2 [],
            by rw [getD_eq_getElem_local origCfg hj_lt []]; exact List.getElem_mem hj_lt,
            lt, hm, rfl⟩
      have hext' : ∀ c ∈ ext ++ [r], (c.map Lit.var).toFinset ⊆ cfgVarSet origCfg ∧ nonTaut c = true := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hext c h1
        · obtain rfl := List.mem_singleton.mp h2; exact ⟨hr_vars, hr_nt⟩
      obtain ⟨ihv, ihtr, ihin⟩ :=
        ih (fun q hq => hpairs q (List.mem_cons_of_mem _ hq)) (ext ++ [r]) hext'
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [cur] at hs_val hr_eq
        simp only [List.map_cons, resConfigValid, Bool.and_eq_true]
        refine ⟨hs_val, ?_⟩
        rwa [hr_eq]
      · intro m hm
        simp only [List.map_cons, resConfigTrace] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · refine ⟨fun u hu => ?_, fun c hc => ?_⟩
          · obtain ⟨c, hc, l, hl, rfl⟩ := mem_cfgVarSet_iff.mp hu
            rcases List.mem_append.mp hc with h1 | h2
            · exact mem_cfgVarSet_iff.mpr ⟨c, h1, l, hl, rfl⟩
            · exact (hext c h2).1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
          · rcases List.mem_append.mp hc with h1 | h2
            · exact hntOrig c h1
            · exact (hext c h2).2
        · dsimp only [cur] at hr_eq
          rw [hr_eq] at hrest
          exact ihtr m hrest
      · intro q hq
        rw [List.map_cons, resConfigRun]
        dsimp only [cur] at hr_eq
        rw [hr_eq]
        rcases List.mem_cons.mp hq with hqp | hrest
        · rw [hqp]
          have hstay : ∀ (ps' : List (Nat × Nat)) (base : List (Clause n)) (c : Clause n),
              c ∈ base → c ∈ resConfigRun base (ps'.map fun q => ResConfigStep.resolve v q.1 q.2) := by
            intro ps' base c hc
            induction ps' generalizing base with
            | nil => exact hc
            | cons _ _ ihs => exact ihs _ (List.mem_append_left _ hc)
          exact hstay ps (origCfg ++ (ext ++ [r])) r
            (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
        · exact ihin q hrest

private theorem resConfigTrace_append_singleton {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (s : ResConfigStep n) :
    resConfigTrace cfg (ss ++ [s]) =
      resConfigTrace cfg ss ++ [s.next (resConfigRun cfg ss)] := by
  induction ss generalizing cfg with
  | nil => simp [resConfigTrace, resConfigRun]
  | cons r rs ihr => simp only [List.cons_append, resConfigTrace, resConfigRun, ihr]

private theorem dpElimVarSteps_spec {n : Nat} (F : CNF n) (S : Finset (Fin n)) (v : Fin n)
    (cfg : List (Clause n)) (hvars : cfgVarSet cfg ⊆ S) (hnt : ∀ c ∈ cfg, nonTaut c = true) :
    let ss := dpElimVarSteps v cfg
    let nextCfg := resConfigRun cfg ss
    resConfigValid F cfg ss = true ∧
    (∀ m ∈ resConfigTrace cfg ss, cfgVarSet m ⊆ S ∧ ∀ c ∈ m, nonTaut c = true) ∧
    cfgVarSet nextCfg ⊆ S.erase v ∧
    (∀ c ∈ nextCfg, nonTaut c = true) ∧
    (∀ a : Assignment n, (∀ c ∈ nextCfg, c.eval a = true) →
      ∃ b : Bool, ∀ c ∈ cfg, c.eval (fun u => if u = v then b else a u) = true) := by
  dsimp only [dpElimVarSteps]
  let posIdxs := (List.range cfg.length).filter fun i => decide (⟨v, true⟩ ∈ cfg.getD i [])
  let negIdxs := (List.range cfg.length).filter fun j => decide (⟨v, false⟩ ∈ cfg.getD j [])
  let rawPairs := posIdxs.flatMap fun i => negIdxs.map fun j => (i, j)
  let pairs := rawPairs.filter fun p =>
    nonTaut (ResolutionBlackboardSpaceCore.exactResolvent (cfg.getD p.1 []) (cfg.getD p.2 []) v)
  have hpos_spec : ∀ i ∈ posIdxs, i < cfg.length ∧ ⟨v, true⟩ ∈ cfg.getD i [] := by
    intro i hi
    have hf := List.mem_filter.mp hi
    exact ⟨List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩
  have hneg_spec : ∀ j ∈ negIdxs, j < cfg.length ∧ ⟨v, false⟩ ∈ cfg.getD j [] := by
    intro j hj
    have hf := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩
  have hpairs_spec : ∀ p ∈ pairs, p.1 < cfg.length ∧ ⟨v, true⟩ ∈ cfg.getD p.1 [] ∧
      p.2 < cfg.length ∧ ⟨v, false⟩ ∈ cfg.getD p.2 [] ∧
      nonTaut (ResolutionBlackboardSpaceCore.exactResolvent
        (cfg.getD p.1 []) (cfg.getD p.2 []) v) = true := by
    intro p hp
    have hpf := List.mem_filter.mp hp
    dsimp only [rawPairs] at hpf
    rw [List.mem_flatMap] at hpf
    obtain ⟨i, hi, hj_mem⟩ := hpf.1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj_mem
    have h1 := hpos_spec i hi
    have h2 := hneg_spec j hj
    exact ⟨h1.1, h1.2, h2.1, h2.2, hpf.2⟩
  have hres := resSteps_prefix_inv F v cfg hnt pairs hpairs_spec [] (fun _ h => nomatch h)
  simp only [List.append_nil] at hres
  let resSteps := pairs.map fun p => ResConfigStep.resolve v p.1 p.2
  let midCfg := resConfigRun cfg resSteps
  let keepIdxs := (List.range midCfg.length).filter fun k =>
    let c := midCfg.getD k []
    nonTaut c && c.all fun lt => decide (lt.var ≠ v)
  have hkeep_nd : keepIdxs.Nodup := List.nodup_range.filter _
  have hkeep_lt : ∀ k ∈ keepIdxs, k < midCfg.length := fun k hk =>
    List.mem_range.mp (List.mem_filter.mp hk).1
  have herase_val : (ResConfigStep.erase keepIdxs).isValid F midCfg = true := by
    simp only [ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hkeep_nd, hkeep_lt⟩
  let nextCfg := resConfigRun cfg (resSteps ++ [.erase keepIdxs])
  have hnext_eq : nextCfg = keepIdxs.map fun k => midCfg.getD k [] := by
    dsimp only [nextCfg]
    rw [resConfigRun_append]
    rfl
  have hnext_mem_iff : ∀ c : Clause n, c ∈ nextCfg ↔
      c ∈ midCfg ∧ nonTaut c = true ∧ c.all (fun lt => decide (lt.var ≠ v)) = true := by
    intro c
    rw [hnext_eq, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk_lt : k < midCfg.length := hkeep_lt k hk
      have hf := (List.mem_filter.mp hk).2
      dsimp only at hf
      simp only [Bool.and_eq_true] at hf
      exact ⟨by rw [getD_eq_getElem_local midCfg hk_lt []]; exact List.getElem_mem hk_lt, hf.1, hf.2⟩
    · rintro ⟨hc, h1, h2⟩
      obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hc
      refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk_lt, ?_⟩, ?_⟩
      · dsimp only; rw [getD_eq_getElem_local midCfg hk_lt [], h1, h2]; rfl
      · exact getD_eq_getElem_local midCfg hk_lt []
  have hmid_spec := hres.2.1 midCfg (resConfigRun_mem_trace cfg resSteps)
  have hmid_vars : cfgVarSet midCfg ⊆ S := Finset.Subset.trans hmid_spec.1 hvars
  have hnext_vars : cfgVarSet nextCfg ⊆ S.erase v := by
    intro u hu
    obtain ⟨c, hc, lt, hlt, rfl⟩ := mem_cfgVarSet_iff.mp hu
    have hcm := (hnext_mem_iff c).mp hc
    have huS : lt.var ∈ S := hmid_vars (mem_cfgVarSet_iff.mpr ⟨c, hcm.1, lt, hlt, rfl⟩)
    have hne : lt.var ≠ v := of_decide_eq_true (List.all_eq_true.mp hcm.2.2 lt hlt)
    exact Finset.mem_erase.mpr ⟨hne, huS⟩
  refine ⟨?_, ?_, hnext_vars, fun c hc => ((hnext_mem_iff c).mp hc).2.1, fun a ha => ?_⟩
  · change resConfigValid F cfg (resSteps ++ [ResConfigStep.erase keepIdxs]) = true
    rw [resConfigValid_append, Bool.and_eq_true]
    exact ⟨hres.1, by simp [resConfigValid]; exact herase_val⟩
  · intro m hm
    change m ∈ resConfigTrace cfg (resSteps ++ [ResConfigStep.erase keepIdxs]) at hm
    rw [resConfigTrace_append_singleton] at hm
    have hnext_def : ResConfigStep.next (resConfigRun cfg resSteps) (ResConfigStep.erase keepIdxs) =
        nextCfg := (resConfigRun_append cfg resSteps [.erase keepIdxs]).symm
    rw [hnext_def] at hm
    rcases List.mem_append.mp hm with hL | hR
    · have hml := hres.2.1 m hL
      exact ⟨Finset.Subset.trans hml.1 hvars, hml.2⟩
    · obtain rfl := List.mem_singleton.mp hR
      exact ⟨Finset.Subset.trans hnext_vars (Finset.erase_subset _ _),
        fun c hc => ((hnext_mem_iff c).mp hc).2.1⟩
  · let aF : Assignment n := fun u => if u = v then false else a u
    let aT : Assignment n := fun u => if u = v then true else a u
    cases hcF : cfg.all (fun c => c.eval aF) with
    | true => exact ⟨false, List.all_eq_true.mp hcF⟩
    | false =>
        obtain ⟨cF, hcF_mem, hcF_f⟩ := List.all_eq_false.mp hcF
        have hcF_eval : cF.eval aF = false := Bool.eq_false_iff.mpr hcF_f
        cases hcT : cfg.all (fun c => c.eval aT) with
        | true => exact ⟨true, List.all_eq_true.mp hcT⟩
        | false =>
            exfalso
            obtain ⟨cT, hcT_mem, hcT_f⟩ := List.all_eq_false.mp hcT
            have hcT_eval : cT.eval aT = false := Bool.eq_false_iff.mpr hcT_f
            have hmid_stay : ∀ c ∈ cfg, c ∈ midCfg := by
              intro c hc
              have hstay : ∀ (ss' : List (ResConfigStep n)) (base : List (Clause n)) (c₀ : Clause n),
                  (∀ s ∈ ss', ∃ v' iL iR, s = .resolve v' iL iR) →
                  c₀ ∈ base → c₀ ∈ resConfigRun base ss' := by
                intro ss' base c₀ hres_only hc₀
                induction ss' generalizing base with
                | nil => exact hc₀
                | cons s' ss' ihs =>
                    obtain ⟨v', iL, iR, rfl⟩ := hres_only s' List.mem_cons_self
                    exact ihs _ (fun x hx => hres_only x (List.mem_cons_of_mem _ hx))
                      (List.mem_append_left _ hc₀)
              apply hstay resSteps cfg c _ hc
              intro s hs
              obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
              exact ⟨v, p.1, p.2, rfl⟩
            by_cases hmemF : (⟨v, true⟩ : Lit n) ∈ cF
            · by_cases hmemT : (⟨v, false⟩ : Lit n) ∈ cT
              · obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hcF_mem
                obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hcT_mem
                have hi_pos : i ∈ posIdxs := by
                  refine List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, decide_eq_true ?_⟩
                  rw [getD_eq_getElem_local cfg hi_lt [], hi_eq]; exact hmemF
                have hj_neg : j ∈ negIdxs := by
                  refine List.mem_filter.mpr ⟨List.mem_range.mpr hj_lt, decide_eq_true ?_⟩
                  rw [getD_eq_getElem_local cfg hj_lt [], hj_eq]; exact hmemT
                let r := ResolutionBlackboardSpaceCore.exactResolvent cF cT v
                have hr_eq : r = ResolutionBlackboardSpaceCore.exactResolvent
                    (cfg.getD i []) (cfg.getD j []) v := by
                  rw [getD_eq_getElem_local cfg hi_lt [], getD_eq_getElem_local cfg hj_lt [], hi_eq, hj_eq]
                have hne_v : r.all (fun lt => decide (lt.var ≠ v)) = true := by
                  rw [List.all_eq_true]
                  intro lt hlt
                  exact decide_eq_true (exactResolvent_var_ne_of_nonTaut (hnt cF hcF_mem)
                    (hnt cT hcT_mem) hmemF hmemT hlt)
                have hr_eval : r.eval a = false := by
                  cases hr_ev : r.eval a with
                  | false => rfl
                  | true =>
                      exfalso
                      obtain ⟨lt, hlt, hev_lt⟩ := (Clause.eval_eq_true_iff r a).mp hr_ev
                      have hne_var := of_decide_eq_true (List.all_eq_true.mp hne_v lt hlt)
                      dsimp only [r] at hlt
                      rw [exactResolvent_eq] at hlt
                      rcases (SubResolutionHierarchyCore.mem_exactResolvent cF cT v lt).mp hlt with
                        ⟨_, hm⟩ | ⟨_, hm⟩
                      · have heq_f : lt.eval aF = lt.eval a := by
                          dsimp only [Lit.eval, aF]
                          simp only [hne_var, ↓reduceIte]
                        have hct := (Clause.eval_eq_true_iff cF aF).mpr ⟨lt, hm, heq_f.trans hev_lt⟩
                        rw [hct] at hcF_eval; cases hcF_eval
                      · have heq_t : lt.eval aT = lt.eval a := by
                          dsimp only [Lit.eval, aT]
                          simp only [hne_var, ↓reduceIte]
                        have hct := (Clause.eval_eq_true_iff cT aT).mpr ⟨lt, hm, heq_t.trans hev_lt⟩
                        rw [hct] at hcT_eval; cases hcT_eval
                have hr_nt : nonTaut r = true := nonTaut_of_eval_false hr_eval
                have hij_pairs : (i, j) ∈ pairs := by
                  refine List.mem_filter.mpr ⟨?_, ?_⟩
                  · dsimp only [rawPairs]
                    exact List.mem_flatMap.mpr ⟨i, hi_pos, List.mem_map.mpr ⟨j, hj_neg, rfl⟩⟩
                  · rwa [← hr_eq]
                have hr_mid : r ∈ midCfg := by
                  rw [hr_eq]; exact hres.2.2 (i, j) hij_pairs
                have hr_next : r ∈ nextCfg := (hnext_mem_iff r).mpr ⟨hr_mid, hr_nt, hne_v⟩
                rw [ha r hr_next] at hr_eval
                cases hr_eval
              · have hne_v : cT.all (fun lt => decide (lt.var ≠ v)) = true := by
                  rw [List.all_eq_true]
                  intro lt hlt
                  refine decide_eq_true fun hv => ?_
                  cases hs : lt.sign with
                  | false =>
                      have hl : lt = ⟨v, false⟩ := by cases lt; simp_all
                      exact hmemT (hl ▸ hlt)
                  | true =>
                      have hl : lt = ⟨v, true⟩ := by cases lt; simp_all
                      have hev : (⟨v, true⟩ : Lit n).eval aT = true := by simp [Lit.eval, aT]
                      have hct := (Clause.eval_eq_true_iff cT aT).mpr ⟨⟨v, true⟩, hl ▸ hlt, hev⟩
                      rw [hct] at hcT_eval; cases hcT_eval
                have hcT_next : cT ∈ nextCfg :=
                  (hnext_mem_iff cT).mpr ⟨hmid_stay cT hcT_mem, hnt cT hcT_mem, hne_v⟩
                have hcT_a : cT.eval a = true := ha cT hcT_next
                have hdiff : cT.eval aT = cT.eval a := by
                  have h1 : ∀ c' : Clause n, (∀ lt ∈ c', lt.var ≠ v) → c'.eval aT = c'.eval a := by
                    intro c' hc'
                    induction c' with
                    | nil => rfl
                    | cons l ls ihl =>
                        have hne' := hc' l List.mem_cons_self
                        have hle : l.eval aT = l.eval a := by
                          dsimp only [Lit.eval, aT]; simp only [hne', ↓reduceIte]
                        change (l.eval aT || Clause.eval ls aT) = (l.eval a || Clause.eval ls a)
                        rw [hle, ihl (fun x hx => hc' x (List.mem_cons_of_mem _ hx))]
                  exact h1 cT fun lt hlt => of_decide_eq_true (List.all_eq_true.mp hne_v lt hlt)
                rw [hdiff, hcT_a] at hcT_eval; cases hcT_eval
            · have hne_v : cF.all (fun lt => decide (lt.var ≠ v)) = true := by
                rw [List.all_eq_true]
                intro lt hlt
                refine decide_eq_true fun hv => ?_
                cases hs : lt.sign with
                | false =>
                    have hl : lt = ⟨v, false⟩ := by cases lt; simp_all
                    have hev : (⟨v, false⟩ : Lit n).eval aF = true := by simp [Lit.eval, aF]
                    have hct := (Clause.eval_eq_true_iff cF aF).mpr ⟨⟨v, false⟩, hl ▸ hlt, hev⟩
                    rw [hct] at hcF_eval; cases hcF_eval
                | true =>
                    have hl : lt = ⟨v, true⟩ := by cases lt; simp_all
                    exact hmemF (hl ▸ hlt)
              have hcF_next : cF ∈ nextCfg :=
                (hnext_mem_iff cF).mpr ⟨hmid_stay cF hcF_mem, hnt cF hcF_mem, hne_v⟩
              have hcF_a : cF.eval a = true := ha cF hcF_next
              have hdiff : cF.eval aF = cF.eval a := by
                have h1 : ∀ c' : Clause n, (∀ lt ∈ c', lt.var ≠ v) → c'.eval aF = c'.eval a := by
                  intro c' hc'
                  induction c' with
                  | nil => rfl
                  | cons l ls ihl =>
                      have hne' := hc' l List.mem_cons_self
                      have hle : l.eval aF = l.eval a := by
                        dsimp only [Lit.eval, aF]; simp only [hne', ↓reduceIte]
                      change (l.eval aF || Clause.eval ls aF) = (l.eval a || Clause.eval ls a)
                      rw [hle, ihl (fun x hx => hc' x (List.mem_cons_of_mem _ hx))]
                exact h1 cF fun lt hlt => of_decide_eq_true (List.all_eq_true.mp hne_v lt hlt)
              rw [hdiff, hcF_a] at hcF_eval; cases hcF_eval

private def dpElimListSteps {n : Nat} :
    List (Fin n) → List (Clause n) → List (ResConfigStep n)
  | [], _ => []
  | v :: vs, cfg =>
      let s1 := dpElimVarSteps v cfg
      s1 ++ dpElimListSteps vs (resConfigRun cfg s1)

private theorem dpElimListSteps_spec {n : Nat} (F : CNF n) :
    ∀ (vs : List (Fin n)) (S : Finset (Fin n)) (cfg : List (Clause n)),
      cfgVarSet cfg ⊆ S →
      (∀ c ∈ cfg, nonTaut c = true) →
      let ss := dpElimListSteps vs cfg
      let nextCfg := resConfigRun cfg ss
      resConfigValid F cfg ss = true ∧
      (∀ m ∈ resConfigTrace cfg ss, cfgVarSet m ⊆ S) ∧
      cfgVarSet nextCfg ⊆ S \ vs.toFinset ∧
      (∀ c ∈ nextCfg, nonTaut c = true) ∧
      (∀ a : Assignment n, (∀ c ∈ nextCfg, c.eval a = true) →
        ∃ a' : Assignment n, (∀ u, u ∉ vs → a' u = a u) ∧ ∀ c ∈ cfg, c.eval a' = true) := by
  intro vs
  induction vs with
  | nil =>
      intro S cfg hvars hnt
      refine ⟨rfl, fun m hm => ?_, ?_, hnt, fun a ha => ⟨a, fun _ _ => rfl, ha⟩⟩
      · simp only [dpElimListSteps, resConfigTrace, List.mem_singleton] at hm
        subst hm; exact hvars
      · simpa [dpElimListSteps, resConfigRun] using hvars
  | cons v vs ih =>
      intro S cfg hvars hnt
      have hv := dpElimVarSteps_spec F S v cfg hvars hnt
      let s1 := dpElimVarSteps v cfg
      let mid := resConfigRun cfg s1
      have hrec := ih (S.erase v) mid hv.2.2.1 hv.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [dpElimListSteps]
        rw [resConfigValid_append, Bool.and_eq_true]
        exact ⟨hv.1, hrec.1⟩
      · intro m hm
        dsimp only [dpElimListSteps] at hm
        rcases mem_resConfigTrace_append cfg s1 (dpElimListSteps vs mid) hm with h1 | h2
        · exact (hv.2.1 m h1).1
        · exact Finset.Subset.trans (hrec.2.1 m h2) (Finset.erase_subset _ _)
      · intro u hu
        dsimp only [dpElimListSteps] at hu
        rw [resConfigRun_append] at hu
        have hmem := hrec.2.2.1 hu
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset] at hmem ⊢
        simp only [List.mem_cons, not_or]
        exact ⟨hmem.1.2, hmem.1.1, hmem.2⟩
      · simpa only [dpElimListSteps, resConfigRun_append] using hrec.2.2.2.1
      · intro a ha
        have ha' : ∀ c ∈ resConfigRun mid (dpElimListSteps vs mid), c.eval a = true := by
          simpa only [dpElimListSteps, resConfigRun_append] using ha
        obtain ⟨a₁, ha₁_out, ha₁_mid⟩ := hrec.2.2.2.2 a ha'
        obtain ⟨b, ha_cfg⟩ := hv.2.2.2.2 a₁ ha₁_mid
        refine ⟨fun u => if u = v then b else a₁ u, fun u hu => ?_, ha_cfg⟩
        simp only [List.mem_cons, not_or] at hu
        simp only [hu.1, ↓reduceIte]
        exact ha₁_out u hu.2

private def downloadMatchingSteps {n : Nat} (F : CNF n) (S : Finset (Fin n)) :
    List (ResConfigStep n) :=
  (F.filter fun c => nonTaut c && c.all fun lt => decide (lt.var ∈ S)).map .download

private theorem downloadMatchingSteps_spec {n : Nat} (F : CNF n) (S : Finset (Fin n))
    (cfg : List (Clause n)) (hvars : cfgVarSet cfg ⊆ S) (hnt : ∀ c ∈ cfg, nonTaut c = true) :
    let ss := downloadMatchingSteps F S
    let nextCfg := resConfigRun cfg ss
    resConfigValid F cfg ss = true ∧
    (∀ m ∈ resConfigTrace cfg ss, cfgVarSet m ⊆ S) ∧
    cfgVarSet nextCfg ⊆ S ∧
    (∀ c ∈ nextCfg, nonTaut c = true) ∧
    (∀ a : Assignment n, (∀ c ∈ nextCfg, c.eval a = true) →
      (∀ c ∈ cfg, c.eval a = true) ∧
      (∀ c ∈ F, (∀ lt ∈ c, lt.var ∈ S) → c.eval a = true)) := by
  let cs := F.filter fun c => nonTaut c && c.all fun lt => decide (lt.var ∈ S)
  have hcs_spec : ∀ c ∈ cs, c ∈ F ∧ nonTaut c = true ∧ ∀ lt ∈ c, lt.var ∈ S := by
    intro c hc
    have hm := List.mem_filter.mp hc
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  suffices hgen : ∀ (ds : List (Clause n)) (base : List (Clause n)),
      (∀ c ∈ ds, c ∈ F ∧ nonTaut c = true ∧ ∀ lt ∈ c, lt.var ∈ S) →
      cfgVarSet base ⊆ S →
      (∀ c ∈ base, nonTaut c = true) →
      let ss := ds.map ResConfigStep.download
      resConfigValid F base ss = true ∧
      (∀ m ∈ resConfigTrace base ss, cfgVarSet m ⊆ S) ∧
      cfgVarSet (resConfigRun base ss) ⊆ S ∧
      (∀ c ∈ resConfigRun base ss, nonTaut c = true) ∧
      (∀ c ∈ base, c ∈ resConfigRun base ss) ∧
      (∀ c ∈ ds, c ∈ resConfigRun base ss) by
    have h := hgen cs cfg hcs_spec hvars hnt
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a ha => ⟨fun c hc => ha c (h.2.2.2.2.1 c hc),
      fun c hc hsub => ?_⟩⟩
    cases hev : c.eval a with
    | true => rfl
    | false =>
        exfalso
        have hnt_c := nonTaut_of_eval_false hev
        have hmem_cs : c ∈ cs := List.mem_filter.mpr ⟨hc, by
          simp only [Bool.and_eq_true, hnt_c, List.all_eq_true, decide_eq_true_eq, true_and]
          exact hsub⟩
        rw [ha c (h.2.2.2.2.2 c hmem_cs)] at hev
        cases hev
  intro ds
  induction ds with
  | nil =>
      intro base _ hb hntb
      refine ⟨rfl, fun m hm => ?_, hb, hntb, fun _ hc => hc, fun _ h => nomatch h⟩
      simp only [List.map_nil, resConfigTrace, List.mem_singleton] at hm
      subst hm; exact hb
  | cons d ds ih =>
      intro base hds hb hntb
      obtain ⟨hdF, hdnt, hdS⟩ := hds d List.mem_cons_self
      have hnext_vars : cfgVarSet (base ++ [d]) ⊆ S := by
        intro u hu
        obtain ⟨c, hc, lt, hlt, rfl⟩ := mem_cfgVarSet_iff.mp hu
        rcases List.mem_append.mp hc with h1 | h2
        · exact hb (mem_cfgVarSet_iff.mpr ⟨c, h1, lt, hlt, rfl⟩)
        · obtain rfl := List.mem_singleton.mp h2; exact hdS lt hlt
      have hnext_nt : ∀ c ∈ base ++ [d], nonTaut c = true := by
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hntb c h1
        · obtain rfl := List.mem_singleton.mp h2; exact hdnt
      have ih_res := ih (base ++ [d]) (fun x hx => hds x (List.mem_cons_of_mem _ hx))
        hnext_vars hnext_nt
      refine ⟨?_, ?_, ih_res.2.2.1, ih_res.2.2.2.1, ?_, ?_⟩
      · simp only [List.map_cons, resConfigValid, ResConfigStep.isValid, decide_eq_true hdF,
          Bool.true_and]
        exact ih_res.1
      · intro m hm
        simp only [List.map_cons, resConfigTrace] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact hb
        · exact ih_res.2.1 m hrest
      · intro c hc
        exact ih_res.2.2.2.2.1 c (List.mem_append_left _ hc)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact ih_res.2.2.2.2.1 c (List.mem_append_right _ List.mem_cons_self)
        · exact ih_res.2.2.2.2.2 c hrest

private def buildNISDTailWithOrder {n : Nat} (F : CNF n) (vOrder : List (Fin n)) :
    Finset (Fin n) → List (Finset (Fin n)) → List (Clause n) → List (ResConfigStep n)
  | S_curr, [], cfg =>
      let elimVars := vOrder.filter fun v => decide (v ∈ S_curr)
      dpElimListSteps elimVars cfg
  | S_curr, S_next :: rest, cfg =>
      let elimVars := vOrder.filter fun v => decide (v ∈ S_curr ∧ v ∉ S_next)
      let s1 := dpElimListSteps elimVars cfg
      let cfg1 := resConfigRun cfg s1
      let s2 := downloadMatchingSteps F S_next
      let cfg2 := resConfigRun cfg1 s2
      s1 ++ s2 ++ buildNISDTailWithOrder F vOrder S_next rest cfg2

private def buildNISDProofWithOrder {n : Nat} (F : CNF n) (vOrder : List (Fin n))
    (seq : List (Finset (Fin n))) : List (ResConfigStep n) :=
  match seq with
  | [] => []
  | S₀ :: rest =>
      let s0 := downloadMatchingSteps F S₀
      let cfg0 := resConfigRun [] s0
      s0 ++ buildNISDTailWithOrder F vOrder S₀ rest cfg0

private theorem locallyConsistent_finsetAssign_of_eval {n : Nat} {F : CNF n} {S : Finset (Fin n)}
    {a : Assignment n} (hF : ∀ c ∈ F, (∀ lt ∈ c, lt.var ∈ S) → c.eval a = true) :
    LocallyConsistent F (fun v => if v ∈ S then some (a v) else none) := by
  rw [locallyConsistent_iff]
  intro c hc
  cases hf : c.falsifiedBy (fun v => if v ∈ S then some (a v) else none) with
  | false => rfl
  | true =>
      exfalso
      have hall := (Clause.falsifiedBy_iff _ c).mp hf
      have hvars : ∀ lt ∈ c, lt.var ∈ S := by
        intro lt hlt
        have hsome := hall lt hlt
        by_cases hm : lt.var ∈ S
        · exact hm
        · simp only [hm, ↓reduceIte] at hsome; cases hsome
      have hev := hF c hc hvars
      obtain ⟨lt, hlt, hl⟩ := (Clause.eval_eq_true_iff c a).mp hev
      have hsome := hall lt hlt
      simp only [hvars lt hlt, ↓reduceIte] at hsome
      have hsign : a lt.var = !lt.sign := Option.some.inj hsome
      cases hs : lt.sign <;> simp [Lit.eval, hs, hsign] at hl

private theorem buildNISDTailWithOrder_spec {n : Nat} (F : CNF n) (k : Nat)
    (vOrder : List (Fin n)) (hv_all : ∀ v : Fin n, v ∈ vOrder) :
    ∀ (rest : List (Finset (Fin n))) (S_curr : Finset (Fin n)) (cfg : List (Clause n)),
      S_curr.card ≤ k →
      (∀ S ∈ rest, S.card ≤ k) →
      cfgVarSet cfg ⊆ S_curr →
      (∀ c ∈ cfg, nonTaut c = true) →
      (∀ a : Assignment n, (∀ c ∈ cfg, c.eval a = true) →
        ∀ c ∈ F, (∀ lt ∈ c, lt.var ∈ S_curr) → c.eval a = true) →
      let ss := buildNISDTailWithOrder F vOrder S_curr rest cfg
      let finCfg := resConfigRun cfg ss
      resConfigValid F cfg ss = true ∧
      (∀ m ∈ resConfigTrace cfg ss, cfgResVarSpace m ≤ k) ∧
      cfgVarSet finCfg = ∅ ∧
      (∀ a : Assignment n, (∀ c ∈ finCfg, c.eval a = true) →
        ∃ a₀ : Assignment n, (∀ c ∈ cfg, c.eval a₀ = true) ∧
          ∃ ρ : PartialAssign n, HasExactDom ρ S_curr ∧ LocallyConsistent F ρ ∧
            (∀ v ∈ S_curr, ρ v = some (a₀ v)) ∧
            NISDDuplicatorSurvivesFrom F S_curr ρ rest) := by
  intro rest
  induction rest with
  | nil =>
      intro S_curr cfg hSk _ hvars hnt hallF
      dsimp only [buildNISDTailWithOrder]
      let elimVars := vOrder.filter fun v => decide (v ∈ S_curr)
      have helim := dpElimListSteps_spec F elimVars S_curr cfg hvars hnt
      have hfin_empty : cfgVarSet (resConfigRun cfg (dpElimListSteps elimVars cfg)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
        have hmem := Finset.mem_sdiff.mp (helim.2.2.1 hu)
        apply hmem.2
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hv_all u, decide_eq_true hmem.1⟩
      refine ⟨helim.1, fun m hm => ?_, hfin_empty, fun a ha => ?_⟩
      · exact Nat.le_trans (Finset.card_le_card (helim.2.1 m hm)) hSk
      · obtain ⟨a₀, _, ha₀_cfg⟩ := helim.2.2.2.2 a ha
        let ρ₀ : PartialAssign n := fun v => if v ∈ S_curr then some (a₀ v) else none
        refine ⟨a₀, ha₀_cfg, ρ₀, assignRestrict_finset_dom a₀ S_curr,
          locallyConsistent_finsetAssign_of_eval (hallF a₀ ha₀_cfg), ?_, trivial⟩
        intro v hv
        simp [ρ₀, hv]
  | cons S_next rest ih =>
      intro S_curr cfg hSk hrest hvars hnt hallF
      dsimp only [buildNISDTailWithOrder]
      have hSn_le : S_next.card ≤ k := hrest S_next List.mem_cons_self
      have hrest_le : ∀ S ∈ rest, S.card ≤ k := fun S hS => hrest S (List.mem_cons_of_mem _ hS)
      let elimVars := vOrder.filter fun v => decide (v ∈ S_curr ∧ v ∉ S_next)
      let s1 := dpElimListSteps elimVars cfg
      let cfg1 := resConfigRun cfg s1
      let s2 := downloadMatchingSteps F S_next
      let cfg2 := resConfigRun cfg1 s2
      have hs1 := dpElimListSteps_spec F elimVars S_curr cfg hvars hnt
      have hvars1 : cfgVarSet cfg1 ⊆ S_next := by
        intro u hu
        have hmem := Finset.mem_sdiff.mp (hs1.2.2.1 hu)
        by_cases hm : u ∈ S_next
        · exact hm
        · exfalso
          apply hmem.2
          rw [List.mem_toFinset]
          exact List.mem_filter.mpr ⟨hv_all u, decide_eq_true ⟨hmem.1, hm⟩⟩
      have hs2 := downloadMatchingSteps_spec F S_next cfg1 hvars1 hs1.2.2.2.1
      have hrec := ih S_next cfg2 hSn_le hrest_le hs2.2.2.1 hs2.2.2.2.1
        (fun a ha => (hs2.2.2.2.2 a ha).2)
      refine ⟨?_, ?_, ?_, fun a ha => ?_⟩
      · change resConfigValid F cfg (s1 ++ s2 ++ buildNISDTailWithOrder F vOrder S_next rest cfg2) = true
        rw [resConfigValid_append, resConfigValid_append, Bool.and_eq_true, Bool.and_eq_true]
        have hcfg2 : resConfigRun cfg (s1 ++ s2) = cfg2 := resConfigRun_append cfg s1 s2
        rw [hcfg2]
        exact ⟨⟨hs1.1, hs2.1⟩, hrec.1⟩
      · intro m hm
        rw [List.append_assoc] at hm
        rcases mem_resConfigTrace_append cfg s1 (s2 ++ buildNISDTailWithOrder F vOrder S_next rest cfg2) hm
          with h1 | h2
        · exact Nat.le_trans (Finset.card_le_card (hs1.2.1 m h1)) hSk
        · rcases mem_resConfigTrace_append cfg1 s2 (buildNISDTailWithOrder F vOrder S_next rest cfg2) h2
            with h2a | h2b
          · exact Nat.le_trans (Finset.card_le_card (hs2.2.1 m h2a)) hSn_le
          · exact hrec.2.1 m h2b
      · rw [resConfigRun_append, resConfigRun_append]
        exact hrec.2.2.1
      · rw [resConfigRun_append, resConfigRun_append] at ha
        obtain ⟨a₂, ha₂_cfg2, ρ₁, hdom₁, hlc₁, hagr₁, hsurv₁⟩ := hrec.2.2.2 a ha
        have ha₂_cfg1 : ∀ c ∈ cfg1, c.eval a₂ = true := (hs2.2.2.2.2 a₂ ha₂_cfg2).1
        obtain ⟨a₁, ha₁_out, ha₁_cfg⟩ := hs1.2.2.2.2 a₂ ha₂_cfg1
        let ρ₀ : PartialAssign n := fun v => if v ∈ S_curr then some (a₁ v) else none
        refine ⟨a₁, ha₁_cfg, ρ₀, assignRestrict_finset_dom a₁ S_curr,
          locallyConsistent_finsetAssign_of_eval (hallF a₁ ha₁_cfg),
          (fun v hv => by simp [ρ₀, hv]), ?_⟩
        refine ⟨ρ₁, hdom₁, hlc₁, ?_, hsurv₁⟩
        intro v hv_curr hv_next
        have hnin : v ∉ elimVars := by
          intro hm
          have hf := (List.mem_filter.mp hm).2
          simp only [decide_eq_true_eq] at hf
          exact hf.2 hv_next
        have ha_eq : a₁ v = a₂ v := ha₁_out v hnin
        rw [show ρ₀ v = some (a₁ v) by simp [ρ₀, hv_curr], hagr₁ v hv_next, ha_eq]

private theorem buildNISDProofWithOrder_spec {n : Nat} (F : CNF n) (k : Nat)
    (vOrder : List (Fin n)) (hv_all : ∀ v : Fin n, v ∈ vOrder)
    (seq : List (Finset (Fin n))) (hwin : NISDWinSeq F k seq) :
    let steps := buildNISDProofWithOrder F vOrder seq
    resConfigValid F [] steps = true ∧
    [] ∈ resConfigRun [] steps ∧
    resConfigTraceVarSpace [] steps ≤ k := by
  obtain ⟨hne, hcard, hnot_surv⟩ := hwin
  cases seq with
  | nil => exact absurd rfl hne
  | cons S₀ rest =>
      dsimp only [buildNISDProofWithOrder]
      have hS0 : S₀.card ≤ k := hcard S₀ List.mem_cons_self
      have hrest : ∀ S ∈ rest, S.card ≤ k := fun S hS => hcard S (List.mem_cons_of_mem _ hS)
      let s0 := downloadMatchingSteps F S₀
      let cfg0 := resConfigRun [] s0
      have hs0 := downloadMatchingSteps_spec F S₀ [] (by simp [cfgVarSet]) (fun _ h => nomatch h)
      have htail := buildNISDTailWithOrder_spec F k vOrder hv_all rest S₀ cfg0 hS0 hrest
        hs0.2.2.1 hs0.2.2.2.1 (fun a ha => (hs0.2.2.2.2 a ha).2)
      let steps := s0 ++ buildNISDTailWithOrder F vOrder S₀ rest cfg0
      have hval : resConfigValid F [] steps = true := by
        dsimp only [steps]
        rw [resConfigValid_append, Bool.and_eq_true]
        exact ⟨hs0.1, htail.1⟩
      have hvs : resConfigTraceVarSpace [] steps ≤ k := by
        apply resConfigTraceVarSpace_le
        intro m hm
        rcases mem_resConfigTrace_append [] s0 (buildNISDTailWithOrder F vOrder S₀ rest cfg0) hm
          with h1 | h2
        · exact Nat.le_trans (Finset.card_le_card (hs0.2.1 m h1)) hS0
        · exact htail.2.1 m h2
      have hnil : [] ∈ resConfigRun [] steps := by
        dsimp only [steps]
        rw [resConfigRun_append]
        let finCfg := resConfigRun cfg0 (buildNISDTailWithOrder F vOrder S₀ rest cfg0)
        cases hdec : decide ([] ∈ finCfg) with
        | true => exact of_decide_eq_true hdec
        | false =>
            exfalso
            have hnin : [] ∉ finCfg := fun h => by rw [decide_eq_true h] at hdec; cases hdec
            have hall_true : ∀ c ∈ finCfg, c.eval (fun _ => false) = true := by
              intro c hc
              cases c with
              | nil => exact False.elim (hnin hc)
              | cons lt _ =>
                  exfalso
                  have hin : lt.var ∈ cfgVarSet finCfg :=
                    mem_cfgVarSet_iff.mpr ⟨_, hc, lt, List.mem_cons_self, rfl⟩
                  rw [htail.2.2.1] at hin
                  exact Finset.notMem_empty lt.var hin
            obtain ⟨_, _, ρ₀, hdom₀, hlc₀, _, hsurv₀⟩ := htail.2.2.2 (fun _ => false) hall_true
            exact hnot_surv ⟨ρ₀, hdom₀, hlc₀, hsurv₀⟩
      exact ⟨hval, hnil, hvs⟩

/-- **GTT18 Theorem 5:** Every winning non-interactive Spoiler strategy of width `≤ k` (`nisd(F) ≤ k`)
compiles constructively into a weakening-free `ResConfigProof F` with `varSpace ≤ k`. -/
theorem nisdSpoilerWins_implies_resConfig_varSpace_le {n k : Nat} {F : CNF n}
    (h : NISDSpoilerWins F k) : ∃ π : ResConfigProof F, π.varSpace ≤ k := by
  obtain ⟨seq, hwin⟩ := h
  have hspec := buildNISDProofWithOrder_spec F k (List.finRange n) List.mem_finRange seq hwin
  refine ⟨⟨buildNISDProofWithOrder F (List.finRange n) seq, hspec.1, hspec.2.1⟩, hspec.2.2⟩

/-- **GTT18 Theorems 4–5 (`resConfig_varSpace_iff_nisdSpoilerWins`):** Exact characterization of
blackboard Resolution variable space `Vs(F ⊢)` via the Non-Interactive Spoiler–Duplicator game
`nisd(F)`. -/
theorem resConfig_varSpace_iff_nisdSpoilerWins {n k : Nat} (F : CNF n) :
    (∃ π : ResConfigProof F, π.varSpace ≤ k) ↔ NISDSpoilerWins F k :=
  ⟨fun ⟨π, hvs⟩ => resConfig_varSpace_le_implies_nisdSpoilerWins π hvs,
   nisdSpoilerWins_implies_resConfig_varSpace_le⟩

/-! ## Section 5: Forget-Once `NISD` & Davis–Putnam Variable Space (`Lemma 6`, `[GTT18-E5]`) -/

/-- Variable `v` never appears in any set of the remaining suffix of an NISD sequence. -/
def NotInLaterSets {n : Nat} (v : Fin n) : List (Finset (Fin n)) → Prop
  | [] => True
  | S :: rest => v ∉ S ∧ NotInLaterSets v rest

/-- Forget-once discipline for an NISD variable-set sequence `seq`: once a variable `v ∈ S_i`
is omitted from `S_{i+1}`, it never reappears in any subsequent set `S_j` (`j > i`). -/
def IsForgetOnceSeq {n : Nat} : List (Finset (Fin n)) → Prop
  | [] => True
  | [_] => True
  | S₀ :: S₁ :: rest =>
      (∀ v : Fin n, v ∈ S₀ → v ∉ S₁ → NotInLaterSets v rest) ∧
      IsForgetOnceSeq (S₁ :: rest)

/-- Spoiler wins the forget-once NISD game on `F` with variable budget `k`. -/
def ForgetOnceNISDSpoilerWins {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  ∃ seq : List (Finset (Fin n)), NISDWinSeq F k seq ∧ IsForgetOnceSeq seq

/-- Davis–Putnam minimal-literal variable-elimination discipline along `σ : VarOrder n` checked
directly on a weakening-free `ResConfigStep` sequence: every `.resolve v iL iR` resolves on a
pivot `v` whose `σ`-rank is at most the `σ`-rank of every literal in either premise and strictly
smaller than the `σ`-rank of every literal in `exactResolvent`. -/
def resConfigDPOrdered {n : Nat} (σ : VarOrder n) :
    List (Clause n) → List (ResConfigStep n) → Bool
  | _, [] => true
  | cfg, s :: ss =>
      let ok : Bool := match s with
        | .download _ => true
        | .erase _ => true
        | .resolve v iL iR =>
            match cfg[iL]?, cfg[iR]? with
            | some cL, some cR =>
                let r := ResolutionBlackboardSpaceCore.exactResolvent cL cR v
                cL.all (fun lt => decide ((σ.toFun v).val ≤ (σ.toFun lt.var).val)) &&
                cR.all (fun lt => decide ((σ.toFun v).val ≤ (σ.toFun lt.var).val)) &&
                r.all (fun lt => decide ((σ.toFun v).val < (σ.toFun lt.var).val))
            | _, _ => false
      ok && resConfigDPOrdered σ (s.next cfg) ss

private theorem resConfigDPOrdered_append {n : Nat} (σ : VarOrder n) (cfg : List (Clause n))
    (s₁ s₂ : List (ResConfigStep n)) :
    resConfigDPOrdered σ cfg (s₁ ++ s₂) =
      (resConfigDPOrdered σ cfg s₁ && resConfigDPOrdered σ (resConfigRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, resConfigDPOrdered, resConfigRun, ih, Bool.and_assoc]

/-- Weakening-free **Davis–Putnam Variable-Space Proof (`DPVarSpaceProof F σ`)**: a valid
`ResConfigProof F` whose resolution steps follow the global elimination order `σ : VarOrder n`. -/
structure DPVarSpaceProof {n : Nat} (F : CNF n) (σ : VarOrder n) extends ResConfigProof F where
  dp_ordered : resConfigDPOrdered σ [] steps = true

private structure DPToDAGOut {n : Nat} (σ : VarOrder n) (F : CNF n) (dagPrev : List (Clause n))
    (cfg : List (Clause n)) (ss : List (ResConfigStep n)) where
  extra : List (DAGResStep n)
  valid : dagStepsValid F dagPrev extra = true
  dpOrd : dpMinLitElimSteps σ dagPrev extra = true
  outMap : List Nat
  finalInv : outMap.length = (resConfigRun cfg ss).length ∧
    ∀ k (_ : k < (resConfigRun cfg ss).length),
      outMap.getD k 0 < (dagPrev ++ extra.map DAGResStep.clause).length ∧
      (dagPrev ++ extra.map DAGResStep.clause).getD (outMap.getD k 0) [] =
        (resConfigRun cfg ss).getD k []
  widthLe : ∀ s ∈ extra, clauseWidth s.clause ≤ resConfigTraceMaxWidth cfg ss

private theorem mem_le_foldl_max_dp {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  have hgen : ∀ (ys : List α) (a : Nat),
      (∀ z ∈ ys, f z ≤ ys.foldl (fun acc y => max acc (f y)) a) ∧
      a ≤ ys.foldl (fun acc y => max acc (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact ⟨(fun _ h => nomatch h), Nat.le_refl a⟩
    | cons y ys ih =>
        intro a
        obtain ⟨ih1, ih2⟩ := ih (max a (f y))
        refine ⟨fun z hz => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) ih2
        · exact ih1 z hmem
  exact (hgen xs init).1 x hx

private theorem resConfigTrace_mem_head {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) : cfg ∈ resConfigTrace cfg ss := by
  cases ss <;> exact List.mem_cons_self

private def dpResConfigToDAGAux {n : Nat} (σ : VarOrder n) (F : CNF n)
    (ss : List (ResConfigStep n))
    (cfg dagPrev : List (Clause n)) (idxMap : List Nat)
    (hinv : idxMap.length = cfg.length ∧
      ∀ i (_ : i < cfg.length),
        idxMap.getD i 0 < dagPrev.length ∧ dagPrev.getD (idxMap.getD i 0) [] = cfg.getD i [])
    (hv : resConfigValid F cfg ss = true)
    (hdo : resConfigDPOrdered σ cfg ss = true) :
    DPToDAGOut σ F dagPrev cfg ss :=
  match ss with
  | [] =>
      { extra := []
        valid := rfl
        dpOrd := rfl
        outMap := idxMap
        finalInv := by simpa [resConfigRun] using hinv
        widthLe := fun _ hs => nomatch hs }
  | s :: ss =>
      have hv' : s.isValid F cfg = true ∧ resConfigValid F (s.next cfg) ss = true :=
        (Bool.and_eq_true _ _).mp hv
      have hdo' := (Bool.and_eq_true _ _).mp hdo
      match s with
      | .download c =>
          let sDAG : DAGResStep n := .axiomClause c
          have hsDAG : sDAG.isValid F dagPrev = true := hv'.1
          let nextCfg := cfg ++ [c]
          let nextDag := dagPrev ++ [c]
          let nextMap := idxMap ++ [dagPrev.length]
          have hinv' : nextMap.length = nextCfg.length ∧
              ∀ i (_ : i < nextCfg.length),
                nextMap.getD i 0 < nextDag.length ∧ nextDag.getD (nextMap.getD i 0) [] = nextCfg.getD i [] := by
            refine ⟨by simp [nextMap, nextCfg, hinv.1], fun i hi => ?_⟩
            simp only [nextCfg, List.length_append, List.length_singleton] at hi
            by_cases hilt : i < cfg.length
            · rw [getD_append_left_local idxMap [dagPrev.length] (by rw [hinv.1]; exact hilt) 0,
                getD_append_left_local cfg [c] hilt []]
              have h0 := hinv.2 i hilt
              rw [getD_append_left_local dagPrev [c] h0.1 []]
              exact ⟨Nat.lt_trans h0.1 (by simp [nextDag]), h0.2⟩
            · have hieq : i = cfg.length := by omega
              subst hieq
              have h1 : nextMap.getD cfg.length 0 = dagPrev.length := by
                dsimp only [nextMap]
                conv_lhs => arg 2; rw [← hinv.1]
                exact getD_append_self_local _ _ _
              have h2 : nextCfg.getD cfg.length [] = c := getD_append_self_local cfg c []
              have h3 : nextDag.getD dagPrev.length [] = c := getD_append_self_local dagPrev c []
              rw [h1, h2, h3]
              exact ⟨by simp [nextDag], rfl⟩
          let tail := dpResConfigToDAGAux σ F ss nextCfg nextDag nextMap hinv' hv'.2 hdo'.2
          { extra := sDAG :: tail.extra
            valid := (Bool.and_eq_true _ _).mpr ⟨hsDAG, tail.valid⟩
            dpOrd := (Bool.and_eq_true _ _).mpr ⟨rfl, tail.dpOrd⟩
            outMap := tail.outMap
            finalInv := by
              have hrun : resConfigRun cfg (ResConfigStep.download c :: ss) = resConfigRun nextCfg ss := rfl
              rw [hrun]
              simpa [nextDag, List.map_cons, List.append_assoc, DAGResStep.clause, sDAG] using
                tail.finalInv
            widthLe := fun st hst => by
              rcases List.mem_cons.mp hst with rfl | htail
              · have hcMem : c ∈ nextCfg := by simp [nextCfg]
                have htrMem : nextCfg ∈ resConfigTrace cfg (ResConfigStep.download c :: ss) :=
                  List.mem_cons_of_mem _ (resConfigTrace_mem_head nextCfg ss)
                exact Nat.le_trans (clauseWidth_le_cfgMaxWidth hcMem)
                  (mem_le_foldl_max_dp cfgMaxWidth htrMem 0)
              · apply Nat.le_trans (tail.widthLe st htail)
                apply resConfigTraceMaxWidth_le
                intro m hm
                exact mem_le_foldl_max_dp cfgMaxWidth (List.mem_cons_of_mem _ hm) 0 }
      | .resolve v iL iR =>
          let cL := cfg.getD iL []
          let cR := cfg.getD iR []
          let cOut := SubResolutionHierarchyCore.exactResolvent cL cR v
          have hkOpt : ∃ (hiL : iL < cfg.length) (hiR : iR < cfg.length),
              ⟨v, true⟩ ∈ cfg[iL]'hiL ∧ ⟨v, false⟩ ∈ cfg[iR]'hiR := by
            have hs0 := hv'.1
            dsimp only [ResConfigStep.isValid] at hs0
            cases hL : cfg[iL]? with
            | none => rw [hL] at hs0; cases hs0
            | some aL =>
                cases hR : cfg[iR]? with
                | none => rw [hL, hR] at hs0; cases hs0
                | some aR =>
                    rw [hL, hR] at hs0
                    have hiL : iL < cfg.length := (List.getElem?_eq_some_iff.mp hL).1
                    have hiR : iR < cfg.length := (List.getElem?_eq_some_iff.mp hR).1
                    have hcL' : cfg[iL]'hiL = aL :=
                      Option.some.inj ((List.getElem?_eq_getElem hiL).symm.trans hL)
                    have hcR' : cfg[iR]'hiR = aR :=
                      Option.some.inj ((List.getElem?_eq_getElem hiR).symm.trans hR)
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs0
                    exact ⟨hiL, hiR, hcL'.symm ▸ hs0.1, hcR'.symm ▸ hs0.2⟩
          let pL := hinv.2 iL hkOpt.1
          let pR := hinv.2 iR hkOpt.2.1
          let sDAG : DAGResStep n := .resolve v (idxMap.getD iL 0) (idxMap.getD iR 0) cOut
          have hsDAG : sDAG.isValid F dagPrev = true := by
            dsimp only [sDAG, DAGResStep.isValid]
            rw [List.getElem?_eq_getElem pL.1, List.getElem?_eq_getElem pR.1]
            have h1 : dagPrev[idxMap.getD iL 0]'pL.1 = cL := by
              rw [← getD_eq_getElem_local dagPrev pL.1 []]; exact pL.2
            have h2 : dagPrev[idxMap.getD iR 0]'pR.1 = cR := by
              rw [← getD_eq_getElem_local dagPrev pR.1 []]; exact pR.2
            have hLpos : ⟨v, true⟩ ∈ cL := by
              dsimp only [cL]; rw [getD_eq_getElem_local cfg hkOpt.1 []]; exact hkOpt.2.2.1
            have hRneg : ⟨v, false⟩ ∈ cR := by
              dsimp only [cR]; rw [getD_eq_getElem_local cfg hkOpt.2.1 []]; exact hkOpt.2.2.2
            rw [h1, h2]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            refine ⟨⟨⟨hLpos, hRneg⟩, ?_⟩, ?_⟩
            · intro lt hlt
              by_cases heq : lt = ⟨v, true⟩
              · exact Or.inl heq
              · exact Or.inr ((SubResolutionHierarchyCore.mem_exactResolvent cL cR v lt).mpr (Or.inl ⟨heq, hlt⟩))
            · intro lt hlt
              by_cases heq : lt = ⟨v, false⟩
              · exact Or.inl heq
              · exact Or.inr ((SubResolutionHierarchyCore.mem_exactResolvent cL cR v lt).mpr (Or.inr ⟨heq, hlt⟩))
          have hdpDAG : dpMinLitElimStep σ dagPrev sDAG = true := by
            have hord1 := hdo'.1
            dsimp only [resConfigDPOrdered] at hord1
            rw [List.getElem?_eq_getElem hkOpt.1, List.getElem?_eq_getElem hkOpt.2.1] at hord1
            simp only [Bool.and_eq_true] at hord1
            have hcL_eq : cfg[iL]'hkOpt.1 = cL := (getD_eq_getElem_local cfg hkOpt.1 []).symm
            have hcR_eq : cfg[iR]'hkOpt.2.1 = cR := (getD_eq_getElem_local cfg hkOpt.2.1 []).symm
            have hLpos : ⟨v, true⟩ ∈ cL := by
              dsimp only [cL]; rw [getD_eq_getElem_local cfg hkOpt.1 []]; exact hkOpt.2.2.1
            have hRneg : ⟨v, false⟩ ∈ cR := by
              dsimp only [cR]; rw [getD_eq_getElem_local cfg hkOpt.2.1 []]; exact hkOpt.2.2.2
            dsimp only [sDAG, dpMinLitElimStep]
            rw [List.getElem?_eq_getElem pL.1, List.getElem?_eq_getElem pR.1]
            have h1 : dagPrev[idxMap.getD iL 0]'pL.1 = cL := by
              rw [← getD_eq_getElem_local dagPrev pL.1 []]; exact pL.2
            have h2 : dagPrev[idxMap.getD iR 0]'pR.1 = cR := by
              rw [← getD_eq_getElem_local dagPrev pR.1 []]; exact pR.2
            rw [h1, h2]
            simp only [Bool.and_eq_true]
            refine ⟨⟨⟨exactResValid_exactResolvent hLpos hRneg, ?_⟩, ?_⟩, ?_⟩
            · simpa [hcL_eq] using hord1.1.1
            · simpa [hcR_eq] using hord1.1.2
            · simpa [hcL_eq, hcR_eq, exactResolvent_eq] using hord1.2
          let nextCfg := cfg ++ [cOut]
          let nextDag := dagPrev ++ [cOut]
          let nextMap := idxMap ++ [dagPrev.length]
          have hinv' : nextMap.length = nextCfg.length ∧
              ∀ i (_ : i < nextCfg.length),
                nextMap.getD i 0 < nextDag.length ∧ nextDag.getD (nextMap.getD i 0) [] = nextCfg.getD i [] := by
            refine ⟨by simp [nextMap, nextCfg, hinv.1], fun i hi => ?_⟩
            simp only [nextCfg, List.length_append, List.length_singleton] at hi
            by_cases hilt : i < cfg.length
            · rw [getD_append_left_local idxMap [dagPrev.length] (by rw [hinv.1]; exact hilt) 0,
                getD_append_left_local cfg [cOut] hilt []]
              have h0 := hinv.2 i hilt
              rw [getD_append_left_local dagPrev [cOut] h0.1 []]
              exact ⟨Nat.lt_trans h0.1 (by simp [nextDag]), h0.2⟩
            · have hieq : i = cfg.length := by omega
              subst hieq
              have h1 : nextMap.getD cfg.length 0 = dagPrev.length := by
                dsimp only [nextMap]
                conv_lhs => arg 2; rw [← hinv.1]
                exact getD_append_self_local _ _ _
              have h2 : nextCfg.getD cfg.length [] = cOut := getD_append_self_local cfg cOut []
              have h3 : nextDag.getD dagPrev.length [] = cOut := getD_append_self_local dagPrev cOut []
              rw [h1, h2, h3]
              exact ⟨by simp [nextDag], rfl⟩
          let tail := dpResConfigToDAGAux σ F ss nextCfg nextDag nextMap hinv' hv'.2 hdo'.2
          { extra := sDAG :: tail.extra
            valid := (Bool.and_eq_true _ _).mpr ⟨hsDAG, tail.valid⟩
            dpOrd := (Bool.and_eq_true _ _).mpr ⟨hdpDAG, tail.dpOrd⟩
            outMap := tail.outMap
            finalInv := by
              have hrun : resConfigRun cfg (ResConfigStep.resolve v iL iR :: ss) = resConfigRun nextCfg ss := rfl
              rw [hrun]
              simpa [nextDag, List.map_cons, List.append_assoc, DAGResStep.clause, sDAG] using
                tail.finalInv
            widthLe := fun st hst => by
              rcases List.mem_cons.mp hst with rfl | htail
              · have hcMem : cOut ∈ nextCfg := by simp [nextCfg, cOut, cL, cR]
                have htrMem : nextCfg ∈ resConfigTrace cfg (ResConfigStep.resolve v iL iR :: ss) :=
                  List.mem_cons_of_mem _ (resConfigTrace_mem_head nextCfg ss)
                exact Nat.le_trans (clauseWidth_le_cfgMaxWidth hcMem)
                  (mem_le_foldl_max_dp cfgMaxWidth htrMem 0)
              · apply Nat.le_trans (tail.widthLe st htail)
                apply resConfigTraceMaxWidth_le
                intro m hm
                exact mem_le_foldl_max_dp cfgMaxWidth (List.mem_cons_of_mem _ hm) 0 }
      | .erase keep =>
          have hkeep : ∀ i ∈ keep, i < cfg.length := by
            have hs0 := hv'.1
            simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs0
            exact hs0.2
          let nextCfg := keep.map fun i => cfg.getD i []
          let nextMap := keep.map fun i => idxMap.getD i 0
          have hinv' : nextMap.length = nextCfg.length ∧
              ∀ k (_ : k < nextCfg.length),
                nextMap.getD k 0 < dagPrev.length ∧ dagPrev.getD (nextMap.getD k 0) [] = nextCfg.getD k [] := by
            refine ⟨by simp [nextMap, nextCfg], fun k hk => ?_⟩
            have hkKeep : k < keep.length := by simpa [nextCfg] using hk
            have hiLt : keep[k]'hkKeep < cfg.length := hkeep _ (List.getElem_mem hkKeep)
            have h0 := hinv.2 (keep[k]'hkKeep) hiLt
            have hm1 : nextMap.getD k 0 = idxMap.getD (keep[k]'hkKeep) 0 := by
              rw [getD_eq_getElem_local nextMap (by simp [nextMap]; exact hkKeep) 0]
              simp [nextMap]
            have hm2 : nextCfg.getD k [] = cfg.getD (keep[k]'hkKeep) [] := by
              rw [getD_eq_getElem_local nextCfg hk []]
              simp [nextCfg]
            rw [hm1, hm2]
            exact h0
          let tail := dpResConfigToDAGAux σ F ss nextCfg dagPrev nextMap hinv' hv'.2 hdo'.2
          { extra := tail.extra
            valid := tail.valid
            dpOrd := tail.dpOrd
            outMap := tail.outMap
            finalInv := tail.finalInv
            widthLe := fun st hst => by
              apply Nat.le_trans (tail.widthLe st hst)
              apply resConfigTraceMaxWidth_le
              intro m hm
              exact mem_le_foldl_max_dp cfgMaxWidth (List.mem_cons_of_mem _ hm) 0 }
termination_by ss.length

/-- Compile any `DPVarSpaceProof F σ` into a `DAGResProof F` satisfying `dpMinLitElimSteps σ`
(hence also an `OrderedResProof σ F`) of width `≤ π.maxWidth`. -/
theorem dpVarSpaceProof_to_orderedRes {n : Nat} {F : CNF n} {σ : VarOrder n}
    (π : DPVarSpaceProof F σ) :
    ∃ δ : DAGResProof F, dpMinLitElimSteps σ [] δ.steps = true ∧
      δ.width ≤ π.maxWidth ∧ Nonempty (OrderedResProof σ F) := by
  let res := dpResConfigToDAGAux σ F π.steps [] [] [] ⟨rfl, fun _ hk => by simp at hk⟩
    π.valid π.dp_ordered
  let finCfg := resConfigRun [] π.steps
  obtain ⟨k, hkLt, hkNil⟩ := List.getElem_of_mem π.derives_nil
  have hpk := res.finalInv.2 k hkLt
  let finalIdx := res.outMap.getD k 0
  let finalStep : DAGResStep n := .weaken finalIdx []
  let steps := res.extra ++ [finalStep]
  let extraClauses := res.extra.map DAGResStep.clause
  have hfinLt : finalIdx < extraClauses.length := by
    simpa [extraClauses, finalIdx] using hpk.1
  have hfinEq : extraClauses[finalIdx]'hfinLt = [] := by
    rw [← getD_eq_getElem_local extraClauses hfinLt []]
    have hpk2 : extraClauses.getD finalIdx [] = finCfg.getD k [] := by
      simpa [extraClauses, finalIdx] using hpk.2
    rw [hpk2, getD_eq_getElem_local finCfg hkLt [], hkNil]
  have hgetFin : extraClauses[finalIdx]? = some [] := by
    rw [List.getElem?_eq_getElem hfinLt, hfinEq]
  have hval : dagStepsValid F [] steps = true := by
    dsimp only [steps]
    rw [dagStepsValid_append_local, Bool.and_eq_true]
    refine ⟨res.valid, ?_⟩
    change dagStepsValid F extraClauses [finalStep] = true
    simp only [dagStepsValid, Bool.and_true]
    dsimp only [finalStep, DAGResStep.isValid]
    rw [hgetFin]
    rfl
  have hdp : dpMinLitElimSteps σ [] steps = true := by
    dsimp only [steps]
    rw [dpMinLitElimSteps_append, Bool.and_eq_true]
    refine ⟨res.dpOrd, ?_⟩
    change dpMinLitElimSteps σ extraClauses [finalStep] = true
    simp only [dpMinLitElimSteps, Bool.and_true]
    dsimp only [finalStep, dpMinLitElimStep]
    rw [hgetFin]
    rfl
  let δ : DAGResProof F :=
    { steps := steps
      valid := hval
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_nil := by simp [steps, finalStep, DAGResStep.clause] }
  have hw : δ.width ≤ π.maxWidth := by
    apply dagStepsWidth_le_of_all
    intro st hst
    rcases List.mem_append.mp hst with h1 | h2
    · exact res.widthLe st h1
    · obtain rfl := List.mem_singleton.mp h2
      simp [finalStep, DAGResStep.clause]
  exact ⟨δ, hdp, hw, ⟨dpMinLit_to_orderedRes δ hdp⟩⟩

private def forgetOncePrefix {n : Nat} : List (Finset (Fin n)) → List (Fin n)
  | [] => []
  | [S] => (List.finRange n).filter (fun v => decide (v ∈ S))
  | S₀ :: S₁ :: rest =>
      (List.finRange n).filter (fun v => decide (v ∈ S₀ ∧ v ∉ S₁)) ++
        forgetOncePrefix (S₁ :: rest)

private def forgetOnceFullOrder {n : Nat} (seq : List (Finset (Fin n))) : List (Fin n) :=
  let pref := forgetOncePrefix seq
  pref ++ (List.finRange n).filter (fun v => decide (v ∉ pref))

private theorem mem_forgetOncePrefix_notInLater {n : Nat} :
    ∀ (seq : List (Finset (Fin n))) (v : Fin n),
      v ∉ (match seq with | [] => ∅ | S :: _ => S) →
      NotInLaterSets v (seq.tail) →
      v ∉ forgetOncePrefix seq
  | [], _, _, _ => by simp [forgetOncePrefix]
  | [S], v, hv, _ => by
      dsimp only [forgetOncePrefix]
      rw [List.mem_filter]
      intro h; exact hv (of_decide_eq_true h.2)
  | S₀ :: S₁ :: rest, v, hv0, hlat => by
      dsimp only [forgetOncePrefix]
      rw [List.mem_append, not_or]
      constructor
      · rw [List.mem_filter]; intro h; exact hv0 (of_decide_eq_true h.2).1
      · dsimp only [List.tail_cons, NotInLaterSets] at hlat
        exact mem_forgetOncePrefix_notInLater (S₁ :: rest) v hlat.1 hlat.2

private theorem forgetOncePrefix_nodup {n : Nat} :
    ∀ (seq : List (Finset (Fin n))), IsForgetOnceSeq seq → (forgetOncePrefix seq).Nodup
  | [], _ => List.nodup_nil
  | [S], _ => (List.nodup_finRange n).filter _
  | S₀ :: S₁ :: rest, ⟨hfo, hrest⟩ => by
      dsimp only [forgetOncePrefix]
      refine List.nodup_append.mpr ⟨(List.nodup_finRange n).filter _,
        forgetOncePrefix_nodup (S₁ :: rest) hrest, fun x hx y hy heq => ?_⟩
      subst heq
      have hxf := of_decide_eq_true (List.mem_filter.mp hx).2
      exact mem_forgetOncePrefix_notInLater (S₁ :: rest) x hxf.2 (hfo x hxf.1 hxf.2) hy

private theorem forgetOnceFullOrder_nodup {n : Nat} (seq : List (Finset (Fin n)))
    (hfo : IsForgetOnceSeq seq) : (forgetOnceFullOrder seq).Nodup := by
  dsimp only [forgetOnceFullOrder]
  refine List.nodup_append.mpr ⟨forgetOncePrefix_nodup seq hfo,
    (List.nodup_finRange n).filter _, fun x hx y hy heq => ?_⟩
  subst heq
  exact of_decide_eq_true (List.mem_filter.mp hy).2 hx

private theorem mem_forgetOnceFullOrder {n : Nat} (seq : List (Finset (Fin n))) (v : Fin n) :
    v ∈ forgetOnceFullOrder seq := by
  dsimp only [forgetOnceFullOrder]
  by_cases hv : v ∈ forgetOncePrefix seq
  · exact List.mem_append_left _ hv
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

private theorem mem_forgetOncePrefix_of_head {n : Nat} :
    ∀ (S : Finset (Fin n)) (rest : List (Finset (Fin n))) (v : Fin n),
      v ∈ S → v ∈ forgetOncePrefix (S :: rest)
  | S, [], v, hv => by
      dsimp only [forgetOncePrefix]
      exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  | S, S₁ :: rest, v, hv => by
      dsimp only [forgetOncePrefix]
      by_cases hv1 : v ∈ S₁
      · exact List.mem_append_right _ (mem_forgetOncePrefix_of_head S₁ rest v hv1)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨hv, hv1⟩⟩)

private theorem sublist_getElem_lt_full {α : Type} :
    ∀ {xs ys : List α}, List.Sublist ys xs →
      ∀ {i j : Nat} (hi : i < ys.length) (hj : j < ys.length), i < j →
        ∃ (i' j' : Nat) (hi' : i' < xs.length) (hj' : j' < xs.length),
          i' < j' ∧ xs[i']'hi' = ys[i]'hi ∧ xs[j']'hj' = ys[j]'hj
  | _, _, .slnil, _, _, hi, _, _ => by cases hi
  | _ :: xs, ys, .cons _ hsub, i, j, hi, hj, hij => by
      obtain ⟨i', j', hi', hj', hij', heqi, heqj⟩ := sublist_getElem_lt_full hsub hi hj hij
      exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
        Nat.succ_lt_succ hij', heqi, heqj⟩
  | a :: xs, _ :: ys, .cons_cons _ hsub, 0, j + 1, _, hj, _ => by
      have hj' : j < ys.length := Nat.lt_of_succ_lt_succ hj
      -- Wait: look up `ys[j]` inside `xs`:
      have hsub_mem : ys[j]'hj' ∈ xs := hsub.subset (List.getElem_mem hj')
      obtain ⟨j', hj'_lt, hj'_eq⟩ := List.getElem_of_mem hsub_mem
      exact ⟨0, j' + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj'_lt, Nat.zero_lt_succ _, rfl, hj'_eq⟩
  | a :: xs, _ :: ys, .cons_cons _ hsub, i + 1, j + 1, hi, hj, hij => by
      obtain ⟨i', j', hi', hj', hij', heqi, heqj⟩ := sublist_getElem_lt_full hsub
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)
      exact ⟨i' + 1, j' + 1, Nat.succ_lt_succ hi', Nat.succ_lt_succ hj',
        Nat.succ_lt_succ hij', heqi, heqj⟩
  | _, _, .cons_cons _ _, _, 0, _, _, hij => by omega

private theorem varOrder_sublist_lt {n : Nat} {full ys : List (Fin n)}
    (hnd : full.Nodup) (hsub : List.Sublist ys full) :
    ∀ (i j : Nat) (hi : i < ys.length) (hj : j < ys.length), i < j →
      ((varOrderOfNodupList full hnd).toFun (ys[i]'hi)).val <
        ((varOrderOfNodupList full hnd).toFun (ys[j]'hj)).val := by
  intro i j hi hj hij
  obtain ⟨i', j', hi', hj', hij', heqi, heqj⟩ := sublist_getElem_lt_full hsub hi hj hij
  rw [← heqi, ← heqj]
  exact varOrderOfNodupList_lt_iff full hnd hi' hj' hij'

private theorem varOrder_split_lt {n : Nat} (full : List (Fin n)) (hnd : full.Nodup)
    {P A B : List (Fin n)} (hsplit : full = P ++ A ++ B) {x y : Fin n} (hx : x ∈ A) (hy : y ∈ B) :
    ((varOrderOfNodupList full hnd).toFun x).val <
      ((varOrderOfNodupList full hnd).toFun y).val := by
  subst hsplit
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  let xs := P ++ A ++ B
  have hi' : P.length + i < xs.length := by simp [xs]; omega
  have hj' : P.length + A.length + j < xs.length := by simp [xs]; omega
  have h1 : xs[P.length + i]'hi' = A[i]'hi := by
    dsimp only [xs]
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1
    omega
  have h2 : xs[P.length + A.length + j]'hj' = B[j]'hj := by
    dsimp only [xs]
    rw [List.getElem_append_right (by simp [List.length_append])]
    congr 1
    simp [List.length_append]
  rw [← h1, ← h2]
  exact varOrderOfNodupList_lt_iff xs hnd hi' hj' (by omega)

private theorem dpElimVarSteps_dpOrdered {n : Nat} (σ : VarOrder n) (v : Fin n)
    (cfg : List (Clause n)) (hnt : ∀ c ∈ cfg, nonTaut c = true)
    (hle : ∀ c ∈ cfg, ∀ lt ∈ c, (σ.toFun v).val ≤ (σ.toFun lt.var).val) :
    resConfigDPOrdered σ cfg (dpElimVarSteps v cfg) = true := by
  dsimp only [dpElimVarSteps]
  let posIdxs := (List.range cfg.length).filter fun i => decide (⟨v, true⟩ ∈ cfg.getD i [])
  let negIdxs := (List.range cfg.length).filter fun j => decide (⟨v, false⟩ ∈ cfg.getD j [])
  let pairs := (posIdxs.flatMap fun i => negIdxs.map fun j => (i, j)).filter fun p =>
    nonTaut (ResolutionBlackboardSpaceCore.exactResolvent (cfg.getD p.1 []) (cfg.getD p.2 []) v)
  have hpos_spec : ∀ i ∈ posIdxs, i < cfg.length ∧ ⟨v, true⟩ ∈ cfg.getD i [] := by
    intro i hi; have hf := List.mem_filter.mp hi
    exact ⟨List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩
  have hneg_spec : ∀ j ∈ negIdxs, j < cfg.length ∧ ⟨v, false⟩ ∈ cfg.getD j [] := by
    intro j hj; have hf := List.mem_filter.mp hj
    exact ⟨List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩
  have hpairs_spec : ∀ p ∈ pairs, p.1 < cfg.length ∧ ⟨v, true⟩ ∈ cfg.getD p.1 [] ∧
      p.2 < cfg.length ∧ ⟨v, false⟩ ∈ cfg.getD p.2 [] := by
    intro p hp
    have hpf := List.mem_filter.mp hp
    obtain ⟨i, hi, hj_mem⟩ := List.mem_flatMap.mp hpf.1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj_mem
    have h1 := hpos_spec i hi; have h2 := hneg_spec j hj
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hgen : ∀ (ps : List (Nat × Nat)) (ext : List (Clause n)),
      (∀ p ∈ ps, p.1 < cfg.length ∧ ⟨v, true⟩ ∈ cfg.getD p.1 [] ∧
        p.2 < cfg.length ∧ ⟨v, false⟩ ∈ cfg.getD p.2 []) →
      resConfigDPOrdered σ (cfg ++ ext) (ps.map fun p => ResConfigStep.resolve v p.1 p.2) = true := by
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons p ps' ih =>
        intro ext hps
        obtain ⟨hi_lt, hpi, hj_lt, hpj⟩ := hps p List.mem_cons_self
        let cur := cfg ++ ext
        have hget1 : cur[p.1]? = some (cfg.getD p.1 []) := by
          dsimp only [cur]
          rw [List.getElem?_append_left hi_lt, List.getElem?_eq_getElem hi_lt,
            getD_eq_getElem_local cfg hi_lt []]
        have hget2 : cur[p.2]? = some (cfg.getD p.2 []) := by
          dsimp only [cur]
          rw [List.getElem?_append_left hj_lt, List.getElem?_eq_getElem hj_lt,
            getD_eq_getElem_local cfg hj_lt []]
        have hL_le : (cfg.getD p.1 []).all (fun lt => decide ((σ.toFun v).val ≤ (σ.toFun lt.var).val)) = true := by
          rw [List.all_eq_true]
          intro lt hlt
          exact decide_eq_true (hle _ (by rw [getD_eq_getElem_local cfg hi_lt []]; exact List.getElem_mem hi_lt) lt hlt)
        have hR_le : (cfg.getD p.2 []).all (fun lt => decide ((σ.toFun v).val ≤ (σ.toFun lt.var).val)) = true := by
          rw [List.all_eq_true]
          intro lt hlt
          exact decide_eq_true (hle _ (by rw [getD_eq_getElem_local cfg hj_lt []]; exact List.getElem_mem hj_lt) lt hlt)
        have hr_lt : (ResolutionBlackboardSpaceCore.exactResolvent (cfg.getD p.1 []) (cfg.getD p.2 []) v).all
            (fun lt => decide ((σ.toFun v).val < (σ.toFun lt.var).val)) = true := by
          rw [List.all_eq_true]
          intro lt hlt
          have hnt1 : nonTaut (cfg.getD p.1 []) = true := by
            rw [getD_eq_getElem_local cfg hi_lt []]; exact hnt _ (List.getElem_mem hi_lt)
          have hnt2 : nonTaut (cfg.getD p.2 []) = true := by
            rw [getD_eq_getElem_local cfg hj_lt []]; exact hnt _ (List.getElem_mem hj_lt)
          have hne := exactResolvent_var_ne_of_nonTaut hnt1 hnt2 hpi hpj hlt
          have hle_lt : (σ.toFun v).val ≤ (σ.toFun lt.var).val := by
            rw [exactResolvent_eq] at hlt
            rcases (SubResolutionHierarchyCore.mem_exactResolvent _ _ v lt).mp hlt with ⟨_, hm⟩ | ⟨_, hm⟩
            · exact hle _ (by rw [getD_eq_getElem_local cfg hi_lt []]; exact List.getElem_mem hi_lt) lt hm
            · exact hle _ (by rw [getD_eq_getElem_local cfg hj_lt []]; exact List.getElem_mem hj_lt) lt hm
          have hneq_rank : (σ.toFun v).val ≠ (σ.toFun lt.var).val := fun heq => by
            apply hne
            have hfin : σ.toFun v = σ.toFun lt.var := Fin.ext heq
            have := congrArg σ.invFun hfin
            rw [σ.left_inv, σ.left_inv] at this
            exact this.symm
          exact decide_eq_true (Nat.lt_of_le_of_ne hle_lt hneq_rank)
        have hs_ok : (match ResConfigStep.resolve v p.1 p.2 with
            | .download _ => true
            | .erase _ => true
            | .resolve v' iL' iR' =>
                match cur[iL']?, cur[iR']? with
                | some cL, some cR =>
                    let r := ResolutionBlackboardSpaceCore.exactResolvent cL cR v'
                    cL.all (fun lt => decide ((σ.toFun v').val ≤ (σ.toFun lt.var).val)) &&
                    cR.all (fun lt => decide ((σ.toFun v').val ≤ (σ.toFun lt.var).val)) &&
                    r.all (fun lt => decide ((σ.toFun v').val < (σ.toFun lt.var).val))
                | _, _ => false) = true := by
          dsimp only
          rw [hget1, hget2]
          simp only [Bool.and_eq_true]
          exact ⟨⟨hL_le, hR_le⟩, hr_lt⟩
        let r := ResolutionBlackboardSpaceCore.exactResolvent (cfg.getD p.1 []) (cfg.getD p.2 []) v
        have hnext_eq : (ResConfigStep.resolve v p.1 p.2).next cur = cfg ++ (ext ++ [r]) := by
          dsimp only [ResConfigStep.next, cur, r]
          rw [getD_append_left_local cfg ext hi_lt [],
            getD_append_left_local cfg ext hj_lt [], List.append_assoc]
        simp only [List.map_cons, resConfigDPOrdered, Bool.and_eq_true]
        refine ⟨hs_ok, ?_⟩
        rw [hnext_eq]
        exact ih (ext ++ [r]) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  rw [resConfigDPOrdered_append, Bool.and_eq_true]
  refine ⟨?_, by simp [resConfigDPOrdered]⟩
  have h0 := hgen pairs [] hpairs_spec
  rwa [List.append_nil] at h0

private theorem dpElimListSteps_dpOrdered {n : Nat} (F : CNF n) (σ : VarOrder n) :
    ∀ (vs : List (Fin n)) (S : Finset (Fin n)) (cfg : List (Clause n)),
      cfgVarSet cfg ⊆ S →
      (∀ c ∈ cfg, nonTaut c = true) →
      (∀ (i j : Nat) (hi : i < vs.length) (hj : j < vs.length), i < j →
        (σ.toFun (vs[i]'hi)).val < (σ.toFun (vs[j]'hj)).val) →
      (∀ u ∈ S, u ∈ vs ∨ ∀ v ∈ vs, (σ.toFun v).val < (σ.toFun u).val) →
      resConfigDPOrdered σ cfg (dpElimListSteps vs cfg) = true := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ _ _; rfl
  | cons v vs ih =>
      intro S cfg hvars hnt hvs_ord hS_ord
      have hle : ∀ c ∈ cfg, ∀ lt ∈ c, (σ.toFun v).val ≤ (σ.toFun lt.var).val := by
        intro c hc lt hlt
        have huS : lt.var ∈ S := hvars (mem_cfgVarSet_iff.mpr ⟨c, hc, lt, hlt, rfl⟩)
        rcases hS_ord lt.var huS with hmem | hall
        · rcases List.mem_cons.mp hmem with rfl | hm_vs
          · exact Nat.le_refl _
          · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm_vs
            rw [← hj_eq]
            exact Nat.le_of_lt (hvs_ord 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
              (Nat.zero_lt_succ _))
        · exact Nat.le_of_lt (hall v List.mem_cons_self)
      have hstep := dpElimVarSteps_dpOrdered σ v cfg hnt hle
      have hv_spec := dpElimVarSteps_spec F S v cfg hvars hnt
      dsimp only [dpElimListSteps]
      rw [resConfigDPOrdered_append, Bool.and_eq_true]
      refine ⟨hstep, ih (S.erase v) (resConfigRun cfg (dpElimVarSteps v cfg))
        hv_spec.2.2.1 hv_spec.2.2.2.1 ?_ ?_⟩
      · intro i j hi hj hij
        exact hvs_ord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          (Nat.succ_lt_succ hij)
      · intro u hu
        have hmem := Finset.mem_erase.mp hu
        rcases hS_ord u hmem.2 with hm | hall
        · rcases List.mem_cons.mp hm with rfl | hm_vs
          · exact absurd rfl hmem.1
          · exact Or.inl hm_vs
        · exact Or.inr fun w hw => hall w (List.mem_cons_of_mem _ hw)

private theorem downloadSteps_dpOrdered {n : Nat} (σ : VarOrder n) (ds : List (Clause n))
    (cfg : List (Clause n)) :
    resConfigDPOrdered σ cfg (ds.map .download) = true := by
  induction ds generalizing cfg with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons, resConfigDPOrdered, Bool.true_and]
      exact ih (cfg ++ [d])

private theorem downloadMatchingSteps_dpOrdered {n : Nat} (σ : VarOrder n) (F : CNF n)
    (S : Finset (Fin n)) (cfg : List (Clause n)) :
    resConfigDPOrdered σ cfg (downloadMatchingSteps F S) = true :=
  downloadSteps_dpOrdered σ _ cfg

private theorem clauseWidth_le_varCard_of_nonTaut {n : Nat} {c : Clause n}
    (hnt : nonTaut c = true) : clauseWidth c ≤ (c.map Lit.var).toFinset.card := by
  have hnt' := nonTaut_eq_true_iff.mp hnt
  have hinj : ∀ x ∈ dedupLits c, ∀ y ∈ dedupLits c, Lit.var x = Lit.var y → x = y := by
    intro x hx y hy hvar
    have hxm := mem_dedupLits.mp hx
    have hym := mem_dedupLits.mp hy
    cases x with
    | mk vx sx =>
        cases y with
        | mk vy sy =>
            dsimp only at hvar
            subst hvar
            by_cases hsign : sx = sy
            · subst hsign; rfl
            · exfalso
              have hopp : (⟨vx, !sx⟩ : Lit n) = ⟨vx, sy⟩ := by
                cases sx <;> cases sy <;> first | rfl | exact absurd rfl hsign
              exact hnt' ⟨vx, sx⟩ hxm (hopp ▸ hym)
  have hnd : ((dedupLits c).map Lit.var).Nodup :=
    (List.nodup_map_iff_inj_on (nodup_dedupLits c)).mpr hinj
  have hsub : ∀ v ∈ (dedupLits c).map Lit.var, v ∈ ((c.map Lit.var).toFinset).toList := by
    intro v hv
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hv
    exact Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨lt, mem_dedupLits.mp hlt, rfl⟩))
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simpa [clauseWidth, List.length_map, Finset.length_toList] using hle

private theorem dpElimListSteps_trace_nonTaut {n : Nat} (F : CNF n) :
    ∀ (vs : List (Fin n)) (S : Finset (Fin n)) (cfg : List (Clause n)),
      cfgVarSet cfg ⊆ S → (∀ c ∈ cfg, nonTaut c = true) →
      ∀ m ∈ resConfigTrace cfg (dpElimListSteps vs cfg), ∀ c ∈ m, nonTaut c = true := by
  intro vs
  induction vs with
  | nil =>
      intro S cfg _ hnt m hm c hc
      simp only [dpElimListSteps, resConfigTrace, List.mem_singleton] at hm
      subst hm; exact hnt c hc
  | cons v vs ih =>
      intro S cfg hvars hnt m hm c hc
      have hv := dpElimVarSteps_spec F S v cfg hvars hnt
      rcases mem_resConfigTrace_append cfg (dpElimVarSteps v cfg) _ hm with h1 | h2
      · exact (hv.2.1 m h1).2 c hc
      · exact ih (S.erase v) _ hv.2.2.1 hv.2.2.2.1 m h2 c hc

private theorem downloadMatchingSteps_trace_nonTaut {n : Nat} (F : CNF n) (S : Finset (Fin n))
    (cfg : List (Clause n)) (_hvars : cfgVarSet cfg ⊆ S) (hnt : ∀ c ∈ cfg, nonTaut c = true) :
    ∀ m ∈ resConfigTrace cfg (downloadMatchingSteps F S), ∀ c ∈ m, nonTaut c = true := by
  let cs := F.filter fun c => nonTaut c && c.all fun lt => decide (lt.var ∈ S)
  have hcs_nt : ∀ c ∈ cs, nonTaut c = true := fun c hc =>
    (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hc).2).1
  suffices hgen : ∀ (ds base : List (Clause n)),
      (∀ c ∈ ds, nonTaut c = true) → (∀ c ∈ base, nonTaut c = true) →
      ∀ m ∈ resConfigTrace base (ds.map ResConfigStep.download), ∀ c ∈ m, nonTaut c = true from
    hgen cs cfg hcs_nt hnt
  intro ds
  induction ds with
  | nil =>
      intro base _ hntb m hm c hc
      simp only [List.map_nil, resConfigTrace, List.mem_singleton] at hm
      subst hm; exact hntb c hc
  | cons d ds ih =>
      intro base hds hntb m hm c hc
      simp only [List.map_cons, resConfigTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact hntb c hc
      · refine ih (base ++ [d]) (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (fun x hx => ?_) m hrest c hc
        rcases List.mem_append.mp hx with h1 | h2
        · exact hntb x h1
        · obtain rfl := List.mem_singleton.mp h2; exact hds x List.mem_cons_self

private theorem buildNISDTail_trace_nonTaut {n : Nat} (F : CNF n) (vOrder : List (Fin n))
    (hv_all : ∀ v : Fin n, v ∈ vOrder) :
    ∀ (rest : List (Finset (Fin n))) (S_curr : Finset (Fin n)) (cfg : List (Clause n)),
      cfgVarSet cfg ⊆ S_curr → (∀ c ∈ cfg, nonTaut c = true) →
      ∀ m ∈ resConfigTrace cfg (buildNISDTailWithOrder F vOrder S_curr rest cfg),
        ∀ c ∈ m, nonTaut c = true := by
  intro rest
  induction rest with
  | nil =>
      intro S_curr cfg hvars hnt m hm c hc
      exact dpElimListSteps_trace_nonTaut F _ S_curr cfg hvars hnt m hm c hc
  | cons S_next rest ih =>
      intro S_curr cfg hvars hnt m hm c hc
      dsimp only [buildNISDTailWithOrder] at hm
      let elimVars := vOrder.filter fun v => decide (v ∈ S_curr ∧ v ∉ S_next)
      let s1 := dpElimListSteps elimVars cfg
      let cfg1 := resConfigRun cfg s1
      let s2 := downloadMatchingSteps F S_next
      let cfg2 := resConfigRun cfg1 s2
      have hs1 := dpElimListSteps_spec F elimVars S_curr cfg hvars hnt
      have hvars1 : cfgVarSet cfg1 ⊆ S_next := by
        intro u hu
        have hmem := Finset.mem_sdiff.mp (hs1.2.2.1 hu)
        by_cases hm' : u ∈ S_next
        · exact hm'
        · exfalso
          apply hmem.2
          rw [List.mem_toFinset]
          exact List.mem_filter.mpr ⟨hv_all u, decide_eq_true ⟨hmem.1, hm'⟩⟩
      have hs2 := downloadMatchingSteps_spec F S_next cfg1 hvars1 hs1.2.2.2.1
      rw [List.append_assoc] at hm
      rcases mem_resConfigTrace_append cfg s1 _ hm with h1 | h2
      · exact dpElimListSteps_trace_nonTaut F elimVars S_curr cfg hvars hnt m h1 c hc
      · rcases mem_resConfigTrace_append cfg1 s2 _ h2 with h2a | h2b
        · exact downloadMatchingSteps_trace_nonTaut F S_next cfg1 hvars1 hs1.2.2.2.1 m h2a c hc
        · exact ih S_next cfg2 hs2.2.2.1 hs2.2.2.2.1 m h2b c hc

private theorem buildNISDProof_trace_nonTaut {n : Nat} (F : CNF n) (vOrder : List (Fin n))
    (hv_all : ∀ v : Fin n, v ∈ vOrder) (seq : List (Finset (Fin n))) :
    ∀ m ∈ resConfigTrace [] (buildNISDProofWithOrder F vOrder seq), ∀ c ∈ m, nonTaut c = true := by
  cases seq with
  | nil =>
      intro m hm c hc
      simp only [buildNISDProofWithOrder, resConfigTrace, List.mem_singleton] at hm
      subst hm; cases hc
  | cons S₀ rest =>
      intro m hm c hc
      dsimp only [buildNISDProofWithOrder] at hm
      let s0 := downloadMatchingSteps F S₀
      let cfg0 := resConfigRun [] s0
      have hs0 := downloadMatchingSteps_spec F S₀ [] (by simp [cfgVarSet]) (fun _ h => nomatch h)
      rcases mem_resConfigTrace_append [] s0 _ hm with h1 | h2
      · exact downloadMatchingSteps_trace_nonTaut F S₀ [] (by simp [cfgVarSet])
          (fun _ h => nomatch h) m h1 c hc
      · exact buildNISDTail_trace_nonTaut F vOrder hv_all rest S₀ cfg0 hs0.2.2.1 hs0.2.2.2.1 m h2 c hc

private theorem cfgMaxWidth_le_varSpace_of_nonTaut {n : Nat} {m : List (Clause n)}
    (hnt : ∀ c ∈ m, nonTaut c = true) : cfgMaxWidth m ≤ cfgResVarSpace m := by
  suffices hgen : ∀ (cs : List (Clause n)) (init : Nat),
      init ≤ cfgResVarSpace m → (∀ c ∈ cs, c ∈ m) →
      cs.foldl (fun acc d => max acc (clauseWidth d)) init ≤ cfgResVarSpace m from
    hgen m 0 (Nat.zero_le _) fun _ h => h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons d ds ih =>
      intro init hi hsub
      have hd_m : d ∈ m := hsub d List.mem_cons_self
      have hd_vars : (d.map Lit.var).toFinset ⊆ cfgVarSet m := by
        intro u hu
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact mem_cfgVarSet_iff.mpr ⟨d, hd_m, lt, hlt, rfl⟩
      have hd_w : clauseWidth d ≤ cfgResVarSpace m :=
        Nat.le_trans (clauseWidth_le_varCard_of_nonTaut (hnt d hd_m)) (Finset.card_le_card hd_vars)
      exact ih (max init (clauseWidth d)) (Nat.max_le.mpr ⟨hi, hd_w⟩)
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)

private theorem buildNISDTail_dpOrdered_aux {n : Nat} (F : CNF n) (full : List (Fin n))
    (hnd : full.Nodup) (hv_all : ∀ v : Fin n, v ∈ full) :
    ∀ (rest : List (Finset (Fin n))) (S_curr : Finset (Fin n)) (P Q : List (Fin n))
      (cfg : List (Clause n)),
      full = P ++ forgetOncePrefix (S_curr :: rest) ++ Q →
      cfgVarSet cfg ⊆ S_curr →
      (∀ c ∈ cfg, nonTaut c = true) →
      resConfigDPOrdered (varOrderOfNodupList full hnd) cfg
        (buildNISDTailWithOrder F full S_curr rest cfg) = true := by
  intro rest
  induction rest with
  | nil =>
      intro S_curr P Q cfg hfull hvars hnt
      dsimp only [buildNISDTailWithOrder]
      let elimVars := full.filter fun v => decide (v ∈ S_curr)
      have hsub : List.Sublist elimVars full := List.filter_sublist
      refine dpElimListSteps_dpOrdered F (varOrderOfNodupList full hnd) elimVars S_curr cfg
        hvars hnt (varOrder_sublist_lt hnd hsub) ?_
      intro u hu
      exact Or.inl (List.mem_filter.mpr ⟨hv_all u, decide_eq_true hu⟩)
  | cons S_next rest ih =>
      intro S_curr P Q cfg hfull hvars hnt
      dsimp only [buildNISDTailWithOrder]
      let elimVars := full.filter fun v => decide (v ∈ S_curr ∧ v ∉ S_next)
      let block := (List.finRange n).filter fun v => decide (v ∈ S_curr ∧ v ∉ S_next)
      let s1 := dpElimListSteps elimVars cfg
      let cfg1 := resConfigRun cfg s1
      let s2 := downloadMatchingSteps F S_next
      let cfg2 := resConfigRun cfg1 s2
      have hprefix_split : forgetOncePrefix (S_curr :: S_next :: rest) =
          block ++ forgetOncePrefix (S_next :: rest) := rfl
      have hfull_split : full = (P ++ block) ++ forgetOncePrefix (S_next :: rest) ++ Q := by
        rw [hfull, hprefix_split]
        simp only [List.append_assoc]
      have hblock_split : full = P ++ block ++ (forgetOncePrefix (S_next :: rest) ++ Q) := by
        rw [hfull, hprefix_split]
        simp only [List.append_assoc]
      have hsub_elim : List.Sublist elimVars full := List.filter_sublist
      have hs1_ord : resConfigDPOrdered (varOrderOfNodupList full hnd) cfg s1 = true := by
        refine dpElimListSteps_dpOrdered F (varOrderOfNodupList full hnd) elimVars S_curr cfg
          hvars hnt (varOrder_sublist_lt hnd hsub_elim) ?_
        intro u hu
        by_cases hu1 : u ∈ S_next
        · refine Or.inr fun v hv => ?_
          have hv_mem : v ∈ block := by
            have hf := of_decide_eq_true (List.mem_filter.mp hv).2
            exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hf⟩
          have hu_mem : u ∈ forgetOncePrefix (S_next :: rest) ++ Q :=
            List.mem_append_left Q (mem_forgetOncePrefix_of_head S_next rest u hu1)
          exact varOrder_split_lt full hnd hblock_split hv_mem hu_mem
        · exact Or.inl (List.mem_filter.mpr ⟨hv_all u, decide_eq_true ⟨hu, hu1⟩⟩)
      have hs1_spec := dpElimListSteps_spec F elimVars S_curr cfg hvars hnt
      have hvars1 : cfgVarSet cfg1 ⊆ S_next := by
        intro u hu
        have hmem := Finset.mem_sdiff.mp (hs1_spec.2.2.1 hu)
        by_cases hm : u ∈ S_next
        · exact hm
        · exfalso
          apply hmem.2
          rw [List.mem_toFinset]
          exact List.mem_filter.mpr ⟨hv_all u, decide_eq_true ⟨hmem.1, hm⟩⟩
      have hs2_spec := downloadMatchingSteps_spec F S_next cfg1 hvars1 hs1_spec.2.2.2.1
      have hs2_ord : resConfigDPOrdered (varOrderOfNodupList full hnd) cfg1 s2 = true :=
        downloadMatchingSteps_dpOrdered _ F S_next cfg1
      have hrec := ih S_next (P ++ block) Q cfg2 hfull_split hs2_spec.2.2.1 hs2_spec.2.2.2.1
      change resConfigDPOrdered (varOrderOfNodupList full hnd) cfg
        (s1 ++ s2 ++ buildNISDTailWithOrder F full S_next rest cfg2) = true
      rw [resConfigDPOrdered_append, resConfigDPOrdered_append, Bool.and_eq_true, Bool.and_eq_true]
      have hcfg2 : resConfigRun cfg (s1 ++ s2) = cfg2 := resConfigRun_append cfg s1 s2
      rw [hcfg2]
      exact ⟨⟨hs1_ord, hs2_ord⟩, hrec⟩

/-- **GTT18 Lemma 6 (`[GTT18-E5]`, `dpVarSpace_le_of_forgetOnceNISD`):** Every winning forget-once
NISD strategy of variable width `≤ k` compiles constructively into a weakening-free ordered
Davis–Putnam variable-space refutation `DPVarSpaceProof F σ` with `varSpace ≤ k` (explicitly
completing DP elimination across any non-empty trailing variable set `L_t = S_t` at the end of
`σ`). Moreover, its underlying `DAGResProof` satisfies `dpMinLitElimSteps σ`, `OrderedResProof σ F`,
and `narrowWidth ≤ k`. -/
theorem dpVarSpace_le_of_forgetOnceNISD {n k : Nat} {F : CNF n}
    (h : ForgetOnceNISDSpoilerWins F k) :
    ∃ σ : VarOrder n, ∃ π : DPVarSpaceProof F σ,
      π.varSpace ≤ k ∧
      ∃ δ : DAGResProof F, dpMinLitElimSteps σ [] δ.steps = true ∧
        narrowWidth δ ≤ k ∧ Nonempty (OrderedResProof σ F) := by
  obtain ⟨seq, hwin, hfo⟩ := h
  let full := forgetOnceFullOrder seq
  have hnd : full.Nodup := forgetOnceFullOrder_nodup seq hfo
  have hv_all : ∀ v : Fin n, v ∈ full := mem_forgetOnceFullOrder seq
  let σ := varOrderOfNodupList full hnd
  have hspec := buildNISDProofWithOrder_spec F k full hv_all seq hwin
  obtain ⟨hne, _, _⟩ := hwin
  cases hseq : seq with
  | nil => exact absurd hseq hne
  | cons S₀ rest =>
      have hfull_eq : full = [] ++ forgetOncePrefix (S₀ :: rest) ++
          (List.finRange n).filter (fun v => decide (v ∉ forgetOncePrefix (S₀ :: rest))) := by
        simp [full, forgetOnceFullOrder, hseq]
      let s0 := downloadMatchingSteps F S₀
      let cfg0 := resConfigRun [] s0
      have hs0 := downloadMatchingSteps_spec F S₀ [] (by simp [cfgVarSet]) (fun _ hm => nomatch hm)
      have hord_tail := buildNISDTail_dpOrdered_aux F full hnd hv_all rest S₀ []
        ((List.finRange n).filter (fun v => decide (v ∉ forgetOncePrefix (S₀ :: rest))))
        cfg0 hfull_eq hs0.2.2.1 hs0.2.2.2.1
      have hord_all : resConfigDPOrdered σ [] (buildNISDProofWithOrder F full seq) = true := by
        rw [hseq]
        dsimp only [buildNISDProofWithOrder]
        rw [resConfigDPOrdered_append, Bool.and_eq_true]
        exact ⟨downloadMatchingSteps_dpOrdered σ F S₀ [], hord_tail⟩
      let π : DPVarSpaceProof F σ :=
        { steps := buildNISDProofWithOrder F full seq
          valid := hspec.1
          derives_nil := hspec.2.1
          dp_ordered := hord_all }
      have hvs : π.varSpace ≤ k := by simpa [π, ResConfigProof.varSpace] using hspec.2.2
      obtain ⟨δ, hdp, hdw, hord⟩ := dpVarSpaceProof_to_orderedRes π
      have hmaxW : π.maxWidth ≤ k := by
        apply resConfigTraceMaxWidth_le
        intro m hm
        have hnt_m := buildNISDProof_trace_nonTaut F full hv_all seq m (by simpa [π] using hm)
        exact Nat.le_trans (cfgMaxWidth_le_varSpace_of_nonTaut hnt_m)
          (Nat.le_trans (cfgResVarSpace_le_resConfig_varSpace π.toResConfigProof hm) hvs)
      have hnW : narrowWidth δ ≤ k := Nat.le_trans (narrowWidth_le_width δ) (Nat.le_trans hdw hmaxW)
      exact ⟨σ, π, hvs, δ, hdp, hnW, hord⟩

