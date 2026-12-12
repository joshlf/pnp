/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFLatticeCompleteSeparations

/-!
# `LQU+-Res` Soundness, 7-System QBF Lattice, & Definition 2.1 Subsumption (`BCMS '17`)

This module builds the proof-theoretic and subsumption foundation for Beyersdorff, Chew, Mahajan,
and Shukla, *Feasible Interpolation for QBF Resolution Calculi* (*LMCS* 13(2:7), 2017,
https://doi.org/10.23638/LMCS-13(2:7)2017 ; *ICALP 2015*,
https://doi.org/10.1007/978-3-662-47672-7_15 ; ECCC TR15-059):

1. **`LQU+-Res` Calculus & `p`-Simulations (`Section 1`):**
   - Formalizes Balabanov–Widl–Jiang's `LQU+-Res` (`lquPlusStepValid`, `LQUPlusProof`) extending
     `LD-Q-Res` (`PNP.LongDistanceQResCore`) with long-distance resolution on non-star universal
     pivots (`L∀R`).
   - Proves exact size-preserving `p`-simulations `LD-Q-Res ≤_p LQU+-Res`, `QU-Res ≤_p LQU+-Res`,
     and `Q-Res ≤_p LQU+-Res`.

2. **Inline Soundness & Causal Strategy Extraction for `LQU+-Res` (`Section 2`):**
   - Extends `LongDistanceQResCore.stepRestrictLDState` and round-by-round active-core restriction
     to universal pivots (`L∀R`, where both `b = false` and `b = true` preserve `core = some []`
     on a non-star universal pivot), proving `lquPlus_extracts_winning_strategy` and unconditional
     soundness `lquPlus_sound` with zero external assumptions.

3. **Upgraded 7-System QBF Resolution–Expansion Lattice (`Section 3`):**
   - Upgrades `PNP.QBFLatticeCompleteSeparations.qbf_resolution_expansion_complete_lattice_atlas`
     from 6 to 7 systems (`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU+-Res`, `∀Exp+Res`, `IR-calc`,
     `IR(M)-calc`) with strict dominations `LD-Q-Res ⊊_p LQU+-Res`, `QU-Res ⊊_p LQU+-Res`,
     `Q-Res ⊊_p LQU+-Res`, and `LQU+-Res ⊈_p {∀Exp+Res, IR-calc}`.

4. **Definition 2.1 Subsumption (`≼`), `AMerge`, Pivot Decomposition, & Concrete Witnesses (`Section 4`):**
   - Proves `LDClause` subsumption (`ldClauseApprox`), compatibility transfer, and `IR(M)-calc`
     injective clause subsumption (`irmClauseSub`, BCMS17 Definition 2.1), `AMerge`
     (`irmMergeAnnot`) monotonicity, Booleanization (`irmBoolify`), and pivot-annotation
     decomposition (`irmPivot_decomp`), together with concrete `decide` witnesses for Definition 2.1
     injectivity, `{pos, neg, star}` `AMerge` monotonicity, and the monotone ternary connective
     `(x ∨ g_v) ∧ g_w`.
-/

set_option autoImplicit false

namespace PNP.BCMS17LQUPlusAndSubsumptionCore

open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFKBKFLqCore
open PNP.QBFKBKFLqLowerBound
open PNP.QBFIRCalcKBKFLowerBound
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFLatticeCompleteSeparations

/-! ## Section 1: `LQU+-Res` Proof System & Exact `p`-Simulations -/

/-- Local step validity predicate for Balabanov–Widl–Jiang's `LQU+-Res`: identical to
`LDStep.isValid` except that `.ldResolve` allows any non-star variable bound in `Φ.qprefix`
(existential `L∃R` or universal `L∀R`) as pivot. -/
def lquPlusStepValid (Φ : PCNF) (prev : List LDClause) : LDStep → Bool
  | .axiomClause c =>
      decide (c ∈ Φ.matrix) && isNonTaut c
  | .univRed u idx c =>
      match prev[idx]? with
      | none => false
      | some c₀ =>
          isUnivVar Φ.qprefix u &&
          c₀.all (fun l =>
            !isExistVar Φ.qprefix l.var ||
            decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) &&
          decide (c = c₀.filter (fun l => l.var != u))
  | .ldResolve piv iL iR c =>
      match prev[iL]?, prev[iR]? with
      | some cL, some cR =>
          decide (piv ∈ prefixVars Φ.qprefix) &&
          decide (⟨piv, .pos⟩ ∈ cL) &&
          decide (⟨piv, .neg⟩ ∈ cR) &&
          cL.all (fun l => l.var != piv || l.pol == .pos) &&
          cR.all (fun l => l.var != piv || l.pol == .neg) &&
          ldResolveCompat Φ.qprefix piv cL cR &&
          decide (c = ldMergeClauses cL cR piv)
      | _, _ => false

/-- Validate a sequence of `LDStep`s sequentially under `LQU+-Res` starting from `prev`. -/
def lquPlusStepsValid (Φ : PCNF) : List LDClause → List LDStep → Bool
  | _, [] => true
  | prev, s :: rest => lquPlusStepValid Φ prev s && lquPlusStepsValid Φ (prev ++ [s.clause]) rest

/-- A Balabanov–Widl–Jiang `LQU+-Res` refutation of a closed `PCNF` `Φ`. -/
structure LQUPlusProof (Φ : PCNF) where
  -- Ordered sequence of `LQU+-Res` derivation steps.
  steps : List LDStep
  -- The derivation contains at least one step.
  nonempty : steps ≠ []
  -- Every step is locally valid under `LQU+-Res` given all preceding steps.
  valid : lquPlusStepsValid Φ [] steps = true
  -- The final derived clause is empty (`[]`).
  concludes_empty : (steps.getLast nonempty).clause = []

/-- Proof size (number of derivation steps) of an `LQUPlusProof`. -/
def LQUPlusProof.size {Φ : PCNF} (π : LQUPlusProof Φ) : Nat :=
  π.steps.length

/-- Every `LQUPlusProof` has size at least `1`. -/
theorem LQUPlusProof.one_le_size {Φ : PCNF} (π : LQUPlusProof Φ) : 1 ≤ π.size :=
  List.length_pos_of_ne_nil π.nonempty

/-- Total literal cost of an `LQUPlusProof`. -/
def LQUPlusProof.litSize {Φ : PCNF} (π : LQUPlusProof Φ) : Nat :=
  π.steps.foldl (fun acc s => acc + s.litCost) 0

/-- Indexed local validity extracted from `lquPlusStepsValid Φ [] steps = true`. -/
theorem lquPlusStepsValid_indexed {Φ : PCNF} {steps : List LDStep}
    (hv : lquPlusStepsValid Φ [] steps = true) :
    ∀ (k : Nat) (hk : k < steps.length),
      lquPlusStepValid Φ ((steps.take k).map LDStep.clause) (steps[k]'hk) = true := by
  suffices hgen : ∀ (ss acc : List LDStep),
      lquPlusStepsValid Φ (acc.map LDStep.clause) ss = true →
      ∀ (k : Nat) (hk : k < ss.length),
        lquPlusStepValid Φ (((acc ++ ss.take k)).map LDStep.clause) (ss[k]'hk) = true by
    intro k hk
    simpa using hgen steps [] hv k hk
  intro ss
  induction ss with
  | nil => intro _ _ k hk; cases hk
  | cons s rest ih =>
      intro acc hval k hk
      simp only [lquPlusStepsValid, Bool.and_eq_true] at hval
      cases k with
      | zero => simpa using hval.1
      | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          have h1 := ih (acc ++ [s]) (by simpa [List.map_append] using hval.2) k' hk'
          simpa [List.append_assoc] using h1

/-- Appending valid `LQU+-Res` step lists preserves `lquPlusStepsValid`. -/
theorem lquPlusStepsValid_append {Φ : PCNF} {prev : List LDClause} {ss₁ ss₂ : List LDStep}
    (h₁ : lquPlusStepsValid Φ prev ss₁ = true)
    (h₂ : lquPlusStepsValid Φ (prev ++ ss₁.map LDStep.clause) ss₂ = true) :
    lquPlusStepsValid Φ prev (ss₁ ++ ss₂) = true := by
  induction ss₁ generalizing prev with
  | nil => simpa using h₂
  | cons s rest ih =>
      simp only [List.cons_append, lquPlusStepsValid, Bool.and_eq_true] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      simpa [List.append_assoc] using h₂

/-- Every valid `LD-Q-Res` step is a valid `LQU+-Res` step. -/
theorem ldStep_imp_lquPlusStep {Φ : PCNF} {prev : List LDClause} {s : LDStep}
    (hv : s.isValid Φ prev = true) : lquPlusStepValid Φ prev s = true := by
  cases s with
  | axiomClause _ => exact hv
  | univRed _ _ _ => exact hv
  | ldResolve piv iL iR c =>
      dsimp only [LDStep.isValid, lquPlusStepValid] at hv ⊢
      cases hL : prev[iL]? with
      | none => rw [hL] at hv; cases hv
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hv; cases hv
          | some cR =>
              rw [hL, hR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
              obtain ⟨⟨⟨⟨⟨⟨hex, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
              have hmem : piv ∈ prefixVars Φ.qprefix :=
                mem_vars_of_quantOf_eq_some (by simpa [isExistVar] using hex)
              exact ⟨⟨⟨⟨⟨⟨hmem, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

private theorem ldStepsValid_imp_lquPlusStepsValid {Φ : PCNF} {steps : List LDStep} :
    ∀ {prev : List LDClause}, ldStepsValid Φ prev steps = true →
      lquPlusStepsValid Φ prev steps = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [ldStepsValid, lquPlusStepsValid, Bool.and_eq_true] at hv ⊢
      exact ⟨ldStep_imp_lquPlusStep hv.1, ih hv.2⟩

/-- Embed any `LDQResProof Φ` directly into `LQUPlusProof Φ` with identical steps and size. -/
def ldQResToLQUPlus {Φ : PCNF} (π : LDQResProof Φ) : LQUPlusProof Φ where
  steps := π.steps
  nonempty := π.nonempty
  valid := ldStepsValid_imp_lquPlusStepsValid π.valid
  concludes_empty := π.concludes_empty

/-- **`LD-Q-Res ≤_p LQU+-Res`:** Exact size-preserving `p`-simulation. -/
theorem lquPlus_p_simulates_ldQRes {Φ : PCNF} (π : LDQResProof Φ) :
    ∃ π' : LQUPlusProof Φ, π'.size = π.size :=
  ⟨ldQResToLQUPlus π, rfl⟩

/-- Single-step correctness translating `QU-Res` (`allowUnivPivot = true`) into `LQU+-Res`. -/
private theorem translateQUResStep_spec (Φ : PCNF) (prevQ : List QClause) (prevLD : List LDClause)
    (s : QBFResStep) (hlen : prevLD.length = prevQ.length)
    (hprev : ∀ (i : Nat) (hi : i < prevQ.length),
      isNonTaut (prevQ[i]) = true ∧
      ∀ l : LDLit, l ∈ prevLD[i]'(hlen ▸ hi) ↔ l ∈ ldClauseFromQClause (prevQ[i]))
    (hs_val : s.isValid true Φ prevQ = true) :
    let s' := translateQResStep prevLD s
    lquPlusStepValid Φ prevLD s' = true ∧
    isNonTaut s.clause = true ∧
    (∀ l : LDLit, l ∈ s'.clause ↔ l ∈ ldClauseFromQClause s.clause) := by
  cases s with
  | axiomClause c =>
      have h1 := translateQResStep_spec Φ prevQ prevLD (.axiomClause c) hlen hprev hs_val
      exact ⟨ldStep_imp_lquPlusStep h1.1, h1.2.1, h1.2.2⟩
  | univRed u idx c =>
      have h1 := translateQResStep_spec Φ prevQ prevLD (.univRed u idx c) hlen hprev hs_val
      exact ⟨ldStep_imp_lquPlusStep h1.1, h1.2.1, h1.2.2⟩
  | resolve piv iL iR c =>
      dsimp only [QBFResStep.isValid] at hs_val
      cases hqL : prevQ[iL]? with
      | none => simp [hqL] at hs_val
      | some cLQ =>
          cases hqR : prevQ[iR]? with
          | none => simp [hqL, hqR] at hs_val
          | some cRQ =>
              have hiLQ : iL < prevQ.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqL; cases hqL
              have hiRQ : iR < prevQ.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqR; cases hqR
              have hcLQ_eq : prevQ[iL] = cLQ := by
                rw [List.getElem?_eq_getElem hiLQ] at hqL; exact Option.some.inj hqL
              have hcRQ_eq : prevQ[iR] = cRQ := by
                rw [List.getElem?_eq_getElem hiRQ] at hqR; exact Option.some.inj hqR
              have hiLLD : iL < prevLD.length := hlen ▸ hiLQ
              have hiRLD : iR < prevLD.length := hlen ▸ hiRQ
              simp only [hqL, hqR, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs_val
              obtain ⟨⟨⟨⟨⟨⟨hpiv, hpL⟩, hpR⟩, hsubL⟩, hsubR⟩, hsubC⟩, hnt⟩ := hs_val
              have ⟨hntL, hmemL⟩ := hprev iL hiLQ
              have ⟨hntR, hmemR⟩ := hprev iR hiRQ
              rw [hcLQ_eq] at hntL hmemL
              rw [hcRQ_eq] at hntR hmemR
              have hposL : (⟨piv, .pos⟩ : LDLit) ∈ prevLD[iL] := by
                rw [hmemL]; exact List.mem_map.mpr ⟨⟨piv, true⟩, hpL, rfl⟩
              have hnegR : (⟨piv, .neg⟩ : LDLit) ∈ prevLD[iR] := by
                rw [hmemR]; exact List.mem_map.mpr ⟨⟨piv, false⟩, hpR, rfl⟩
              have hL_piv : prevLD[iL].all (fun l => l.var != piv || l.pol == .pos) = true := by
                rw [List.all_eq_true]; intro l hl
                rcases List.mem_map.mp ((hmemL l).mp hl) with ⟨ql, hql, rfl⟩
                by_cases hv : ql.var = piv
                · simp [ldLitFromQLit, eq_sign_of_nonTaut hntL hql hpL hv]
                · simp [ldLitFromQLit, bne_iff_ne.mpr hv]
              have hR_piv : prevLD[iR].all (fun l => l.var != piv || l.pol == .neg) = true := by
                rw [List.all_eq_true]; intro l hl
                rcases List.mem_map.mp ((hmemR l).mp hl) with ⟨ql, hql, rfl⟩
                by_cases hv : ql.var = piv
                · simp [ldLitFromQLit, eq_sign_of_nonTaut hntR hql hpR hv]
                · simp [ldLitFromQLit, bne_iff_ne.mpr hv]
              let combined :=
                prevLD[iL].filter (fun l => l.var != piv) ++
                prevLD[iR].filter (fun l => l.var != piv)
              have hcomb_mem : ∀ l : LDLit,
                  l ∈ combined ↔ l ∈ ldClauseFromQClause c := by
                intro l
                simp only [combined, List.mem_append, List.mem_filter, hmemL, hmemR]
                constructor
                · rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
                  · rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                    have hqc := (List.all_eq_true.mp hsubL) ql hql
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hqc
                    rcases hqc with rfl | hmemc
                    · exact False.elim ((bne_iff_ne.mp hne) rfl)
                    · exact List.mem_map.mpr ⟨ql, hmemc, rfl⟩
                  · rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                    have hqc := (List.all_eq_true.mp hsubR) ql hql
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hqc
                    rcases hqc with rfl | hmemc
                    · exact False.elim ((bne_iff_ne.mp hne) rfl)
                    · exact List.mem_map.mpr ⟨ql, hmemc, rfl⟩
                · intro hl
                  rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                  have hqLR := (List.all_eq_true.mp hsubC) ql hql
                  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hqLR
                  rcases hqLR with ⟨hqlL, hqne⟩ | ⟨hqlR, hqne⟩
                  · have hvne : ql.var ≠ piv := fun hveq => by
                      have hsign := eq_sign_of_nonTaut hntL hqlL hpL hveq
                      exact hqne (by cases ql; simp_all)
                    exact Or.inl ⟨List.mem_map.mpr ⟨ql, hqlL, rfl⟩, bne_iff_ne.mpr hvne⟩
                  · have hvne : ql.var ≠ piv := fun hveq => by
                      have hsign := eq_sign_of_nonTaut hntR hqlR hpR hveq
                      exact hqne (by cases ql; simp_all)
                    exact Or.inr ⟨List.mem_map.mpr ⟨ql, hqlR, rfl⟩, bne_iff_ne.mpr hvne⟩
              have hcomb_ns : ∀ x ∈ combined, x.pol ≠ .star := by
                intro x hx
                rcases List.mem_map.mp ((hcomb_mem x).mp hx) with ⟨ql, _, rfl⟩
                exact ldLitFromQLit_ne_star ql
              have hcomb_compat : ∀ x ∈ combined ++ [], ∀ y ∈ combined ++ [],
                  x.var = y.var → x.pol = y.pol := by
                intro x hx y hy hxy
                rw [List.append_nil] at hx hy
                rcases List.mem_map.mp ((hcomb_mem x).mp hx) with ⟨q₁, hq₁, rfl⟩
                rcases List.mem_map.mp ((hcomb_mem y).mp hy) with ⟨q₂, hq₂, rfl⟩
                simp [ldLitFromQLit, eq_sign_of_nonTaut hnt hq₁ hq₂ hxy]
              have hwfL := ldExistWellFormed_of_nonTaut Φ.qprefix hntL (fun l hl => (hmemL l).mp hl)
              have hwfR := ldExistWellFormed_of_nonTaut Φ.qprefix hntR (fun l hl => (hmemR l).mp hl)
              have hcompatLR : ldResolveCompat Φ.qprefix piv prevLD[iL] prevLD[iR] = true := by
                rw [ldResolveCompat, Bool.and_eq_true, Bool.and_eq_true]
                refine ⟨⟨?_, hwfL⟩, hwfR⟩
                rw [List.all_eq_true]; intro l hl
                rw [List.all_eq_true]; intro l' hl'
                by_cases hveq : l.var = l'.var
                · by_cases hvp : l.var = piv
                  · have hvp' : l'.var = piv := hveq.symm.trans hvp
                    simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hvp',
                      beq_self_eq_true]
                  · have hl_c : l ∈ combined :=
                      List.mem_append_left _ (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hvp⟩)
                    have hl'_c : l' ∈ combined :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hl', bne_iff_ne.mpr (fun h => hvp (hveq.trans h))⟩)
                    have hns1 := bne_iff_ne.mpr (hcomb_ns l hl_c)
                    have hns2 := bne_iff_ne.mpr (hcomb_ns l' hl'_c)
                    have hpeq := beq_iff_eq.mpr
                      (hcomb_compat l (by simp [hl_c]) l' (by simp [hl'_c]) hveq)
                    simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                      beq_false_of_ne (hveq ▸ hvp)]
                    split
                    · simp [hns1, hns2, hpeq]
                    · split
                      · simp [hns1, hns2, hpeq]
                      · rfl
                · simp [bne_iff_ne.mpr hveq]
              have hnorm_mem : ∀ l : LDLit,
                  l ∈ ldMergeClauses prevLD[iL] prevLD[iR] piv ↔ l ∈ ldClauseFromQClause c := by
                intro l
                dsimp only [ldMergeClauses, normLDClause]
                rw [mem_foldl_mergeLitInto_compat combined [] hcomb_ns (fun _ h => by { cases h })
                  hcomb_compat l]
                simp [hcomb_mem]
              refine ⟨?_, hnt, ?_⟩
              · simp [translateQResStep, lquPlusStepValid, List.getElem?_eq_getElem hiLLD,
                  List.getElem?_eq_getElem hiRLD, hpiv, hposL, hnegR, hL_piv, hR_piv, hcompatLR]
              · simpa [translateQResStep, LDStep.clause, QBFResStep.clause,
                  List.getElem?_eq_getElem hiLLD, List.getElem?_eq_getElem hiRLD] using hnorm_mem

private theorem translateQUResSteps_spec (Φ : PCNF) (prevQ : List QClause) (prevLD : List LDClause)
    (steps : List QBFResStep) (hlen : prevLD.length = prevQ.length)
    (hprev : ∀ (i : Nat) (hi : i < prevQ.length),
      isNonTaut (prevQ[i]) = true ∧
      ∀ l : LDLit, l ∈ prevLD[i]'(hlen ▸ hi) ↔ l ∈ ldClauseFromQClause (prevQ[i]))
    (hvalid : qbfStepsValid true Φ prevQ steps = true) :
    lquPlusStepsValid Φ prevLD (translateQResSteps prevLD steps) = true ∧
    (∀ hneQ : steps ≠ [],
      ∀ l : LDLit,
        l ∈ ((translateQResSteps prevLD steps).getLast (translateQResSteps_ne_nil prevLD hneQ)).clause ↔
        l ∈ ldClauseFromQClause (steps.getLast hneQ).clause) := by
  induction steps generalizing prevQ prevLD with
  | nil => exact ⟨rfl, fun h => False.elim (h rfl)⟩
  | cons s rest ih =>
      simp only [qbfStepsValid, Bool.and_eq_true] at hvalid
      obtain ⟨hs_val, hrest_val⟩ := hvalid
      have hstep := translateQUResStep_spec Φ prevQ prevLD s hlen hprev hs_val
      let prevQ' := prevQ ++ [s.clause]
      let prevLD' := prevLD ++ [(translateQResStep prevLD s).clause]
      have hlen' : prevLD'.length = prevQ'.length := by simp [prevLD', prevQ', hlen]
      have hprev' : ∀ (i : Nat) (hi : i < prevQ'.length),
          isNonTaut (prevQ'[i]'hi) = true ∧
          ∀ l : LDLit, l ∈ prevLD'[i]'(hlen' ▸ hi) ↔
            l ∈ ldClauseFromQClause (prevQ'[i]'hi) := by
        intro i hi
        by_cases hilt : i < prevQ.length
        · have hild : i < prevLD.length := hlen ▸ hilt
          simp only [prevQ', prevLD', List.getElem_append_left hilt, List.getElem_append_left hild]
          exact hprev i hilt
        · have hieq : i = prevQ.length := by simp [prevQ'] at hi; omega
          subst hieq
          simp only [prevQ', prevLD', List.getElem_append_right (Nat.le_refl _),
            List.getElem_append_right (Nat.le_of_eq hlen), Nat.sub_self, hlen,
            List.getElem_singleton]
          exact ⟨hstep.2.1, hstep.2.2⟩
      have hrec := ih (prevQ ++ [s.clause]) (prevLD ++ [(translateQResStep prevLD s).clause])
        hlen' hprev' hrest_val
      refine ⟨by simp [translateQResSteps, lquPlusStepsValid, hstep.1, hrec.1], fun _ l => ?_⟩
      cases rest with
      | nil => simpa [translateQResSteps] using hstep.2.2 l
      | cons r rs =>
          have hneR : r :: rs ≠ [] := List.cons_ne_nil _ _
          simpa [translateQResSteps, List.getLast_cons (translateQResSteps_ne_nil _ hneR),
            List.getLast_cons hneR] using hrec.2 hneR l

/-- Compile any `QUResProof Φ` directly into `LQUPlusProof Φ` with identical proof size. -/
def quResToLQUPlus {Φ : PCNF} (π : QUResProof Φ) : LQUPlusProof Φ where
  steps := translateQResSteps [] π.steps
  nonempty := translateQResSteps_ne_nil [] π.nonempty
  valid :=
    (translateQUResSteps_spec Φ [] [] π.steps rfl (fun _ hi => by cases hi) π.valid).1
  concludes_empty := by
    have hlast := (translateQUResSteps_spec Φ [] [] π.steps rfl (fun _ hi => by cases hi) π.valid).2
      π.nonempty
    cases hcl : ((translateQResSteps [] π.steps).getLast
        (translateQResSteps_ne_nil [] π.nonempty)).clause with
    | nil => rfl
    | cons l ls =>
        exfalso
        have hm := (hlast l).mp (by rw [hcl]; exact List.mem_cons_self)
        rw [π.last_nil] at hm
        cases hm

/-- **`QU-Res ≤_p LQU+-Res`:** Exact size-preserving `p`-simulation. -/
theorem lquPlus_p_simulates_quRes {Φ : PCNF} (π : QUResProof Φ) :
    ∃ π' : LQUPlusProof Φ, π'.size = π.size :=
  ⟨quResToLQUPlus π, translateQResSteps_length [] π.steps⟩

/-- **`Q-Res ≤_p LQU+-Res`:** Exact size-preserving `p`-simulation. -/
theorem lquPlus_p_simulates_qRes {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : LQUPlusProof Φ, π'.size = π.size :=
  ⟨ldQResToLQUPlus (qResToLDQRes π), translateQResSteps_length [] π.steps⟩

/-! ## Section 2: Inline Soundness & Causal Strategy Extraction for `LQU+-Res` (`0` Black-Boxes) -/

/-- Every valid `LQU+-Res` step preserves variable `Nodup`, `ldExistWellFormed`, and prefix
variable containment. -/
theorem lquPlusStep_preserves_wf {Φ : PCNF} {prev : List LDClause} {s : LDStep}
    (hprev : ∀ c ∈ prev, (c.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix c = true ∧
      ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix)
    (hval : lquPlusStepValid Φ prev s = true) :
    (s.clause.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix s.clause = true ∧
      ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  cases s with
  | axiomClause c =>
      exact ldStep_preserves_wf hprev hval
  | univRed u idx c =>
      exact ldStep_preserves_wf hprev hval
  | ldResolve piv iL iR c =>
      dsimp only [lquPlusStepValid] at hval
      cases hL : prev[iL]? with
      | none => rw [hL] at hval; cases hval
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hval; cases hval
          | some cR =>
              obtain ⟨_, hwfL, hvarsL⟩ := hprev cL (List.mem_of_getElem? hL)
              obtain ⟨_, hwfR, hvarsR⟩ := hprev cR (List.mem_of_getElem? hR)
              simp only [hL, hR, Bool.and_eq_true, decide_eq_true_eq] at hval
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hcompat⟩, rfl⟩ := hval
              dsimp only [LDStep.clause, ldMergeClauses]
              refine ⟨(normLDClause_spec _).1, ?_, ?_⟩
              · rw [ldExistWellFormed, List.all_eq_true]
                intro l hl
                split
                · next hex =>
                  dsimp only [ldResolveCompat] at hcompat
                  rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
                  have hcompat' := hcompat.1.1
                  have hns : l.pol ≠ .star := by
                    intro hst
                    rcases ((normLDClause_spec _).2.2 l hl).2.2 hst with
                      ⟨a, ha, hav, hast⟩ | ⟨a, ha, b, hb, hav, hbv, hne⟩
                    · rcases List.mem_append.mp ha with haL | haR
                      · exact ldExist_no_star hwfL (List.mem_filter.mp haL).1 (hav ▸ hex) hast
                      · exact ldExist_no_star hwfR (List.mem_filter.mp haR).1 (hav ▸ hex) hast
                    · rcases List.mem_append.mp ha with haL | haR <;>
                        rcases List.mem_append.mp hb with hbL | hbR
                      · exact hne (ldExist_unique_pol hwfL
                          (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                          (hav ▸ hex) (hav.trans hbv.symm))
                      · have haL' := List.mem_filter.mp haL
                        have hbR' := List.mem_filter.mp hbR
                        have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat' a haL'.1) b hbR'.1
                        have hveq : a.var = b.var := hav.trans hbv.symm
                        have hvp : b.var ≠ piv := fun h => (bne_iff_ne.mp haL'.2) (hveq.trans h)
                        have hex_b : isExistVar Φ.qprefix b.var = true := hveq ▸ hav ▸ hex
                        simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                          beq_false_of_ne hvp, hex_b, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                        exact hne hcc.2
                      · have haR' := List.mem_filter.mp haR
                        have hbL' := List.mem_filter.mp hbL
                        have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat' b hbL'.1) a haR'.1
                        have hveq : b.var = a.var := hbv.trans hav.symm
                        have hvp : a.var ≠ piv := fun h => (bne_iff_ne.mp hbL'.2) (hveq.trans h)
                        have hex_a : isExistVar Φ.qprefix a.var = true := hveq ▸ hbv ▸ hex
                        simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                          beq_false_of_ne hvp, hex_a, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                        exact hne hcc.2.symm
                      · exact hne (ldExist_unique_pol hwfR
                          (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                          (hav ▸ hex) (hav.trans hbv.symm))
                  rw [Bool.and_eq_true]
                  refine ⟨bne_iff_ne.mpr hns, List.all_eq_true.mpr fun l' hl' => ?_⟩
                  by_cases hveq : l'.var = l.var
                  · simp [eq_of_mem_ld_nodup (normLDClause_spec _).1 hl' hl hveq]
                  · simp [bne_iff_ne.mpr hveq]
                · rfl
              · intro l hl
                obtain ⟨a, ha, hav⟩ := ((normLDClause_spec _).2.2 l hl).1
                rcases List.mem_append.mp ha with haL | haR
                · exact hav ▸ hvarsL a (List.mem_filter.mp haL).1
                · exact hav ▸ hvarsR a (List.mem_filter.mp haR).1

/-- Complete round-`t` active-core state invariant for `LQU+-Res` strategy extraction (generalizing
`ldRoundInv` from existential pivots to all prefix-bound non-star pivots `piv ∈ prefixVars`). -/
def lquPlusRoundInv (Φ : PCNF) (t : Nat) (a : QAssign) (steps : List LDStep)
    (st : List LDStepState) : Prop :=
  ∃ hlen : st.length = steps.length,
  ldStateHasLiveAxiom steps st ∧
  ∀ (k : Nat) (hk : k < steps.length),
    let cK := (steps[k]'hk).clause
    let sk := st[k]'(hlen ▸ hk)
    ((cK.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix cK = true ∧
      ∀ l ∈ cK, l.var ∈ prefixVars Φ.qprefix) ∧
    (∀ u₀ idx qc, steps[k]'hk = .univRed u₀ idx qc →
      ∃ hidx : idx < k, isUnivVar Φ.qprefix u₀ = true ∧
      (∀ l ∈ cK, isExistVar Φ.qprefix l.var = true →
        levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀) ∧
      (sk.core = ((st[idx]'(hlen ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
        d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
          decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))))) ∧
    (∀ piv iL iR qc, steps[k]'hk = .ldResolve piv iL iR qc →
      ∃ hiL : iL < k, ∃ hiR : iR < k, piv ∈ prefixVars Φ.qprefix ∧
      (sk.core.isSome = true → sk.lock = none → t ≤ levelOf Φ.qprefix piv ∧
        ∃ dL dR, (st[iL]'(hlen ▸ Nat.lt_trans hiL hk)).core = some dL ∧
          (st[iR]'(hlen ▸ Nat.lt_trans hiR hk)).core = some dR ∧
          ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
          sk.core = some (ldMergeClauses dL dR piv)) ∧
      (sk.lock = some false → sk.core = (st[iL]'(hlen ▸ Nat.lt_trans hiL hk)).core) ∧
      (sk.lock = some true → sk.core = (st[iR]'(hlen ▸ Nat.lt_trans hiR hk)).core)) ∧
    (∀ dK, sk.core = some dK →
      (∀ l ∈ dK, t ≤ levelOf Φ.qprefix l.var) ∧
      ldClauseApprox dK cK ∧
      (∀ l ∈ dK, levelOf Φ.qprefix l.var = t → l.pol ≠ .star) ∧
      (dK.map LDLit.var).Nodup ∧
      (∀ l ∈ dK, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star)) ∧
    (∀ c, steps[k]'hk = .axiomClause c → sk.core.isSome = true →
      (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
      (∀ l ∈ normLDClause (ldClauseFromQClause c),
        t ≤ levelOf Φ.qprefix l.var → ∃ dK, sk.core = some dK ∧ l ∈ dK))

private theorem stepInitLQUPlusState_props {Φ : PCNF} {accSteps : List LDStep} {a : QAssign}
    {st : List LDStepState} {s : LDStep}
    (hs_val : lquPlusStepValid Φ (accSteps.map LDStep.clause) s = true)
    (hinv : lquPlusRoundInv Φ 0 a accSteps st)
    (hsome : ∀ (j : Nat) (hj : j < accSteps.length), ∃ stj, st[j]? = some stj ∧
      ∃ dj, stj.core = some dj ∧ ldClauseApprox dj (accSteps[j]'hj).clause) :
    let stNew := stepInitLDState Φ.qprefix st s
    let hlen := hinv.1
    ((s.clause.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix s.clause = true ∧
      ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix) ∧
    (∀ u₀ idx qc, s = .univRed u₀ idx qc →
      idx < accSteps.length ∧ isUnivVar Φ.qprefix u₀ = true ∧
      (∀ l ∈ s.clause, isExistVar Φ.qprefix l.var = true →
        levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀) ∧
      (∀ hidx : idx < st.length, stNew.core = ((st[idx]'hidx).core.map fun d₀ =>
        d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
          decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))))) ∧
    (∀ piv iL iR qc, s = .ldResolve piv iL iR qc →
      ∃ hiL : iL < accSteps.length, ∃ hiR : iR < accSteps.length,
        piv ∈ prefixVars Φ.qprefix ∧
        (stNew.core.isSome = true → stNew.lock = none → 0 ≤ levelOf Φ.qprefix piv ∧
          ∃ dL dR, (st[iL]'(hlen ▸ hiL)).core = some dL ∧
            (st[iR]'(hlen ▸ hiR)).core = some dR ∧
            ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
            stNew.core = some (ldMergeClauses dL dR piv)) ∧
        (stNew.lock = some false → stNew.core = (st[iL]'(hlen ▸ hiL)).core) ∧
        (stNew.lock = some true → stNew.core = (st[iR]'(hlen ▸ hiR)).core)) ∧
    (∃ d, stNew.core = some d ∧
      (∀ l ∈ d, 0 ≤ levelOf Φ.qprefix l.var) ∧
      ldClauseApprox d s.clause ∧
      (∀ l ∈ d, levelOf Φ.qprefix l.var = 0 → l.pol ≠ .star) ∧
      (d.map LDLit.var).Nodup ∧
      (∀ l ∈ d, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star)) := by
  intro stNew hlen
  obtain ⟨_, _, hacc⟩ := hinv
  let prevCl := accSteps.map LDStep.clause
  have hprev_wf : ∀ c ∈ prevCl, (c.map LDLit.var).Nodup ∧
      ldExistWellFormed Φ.qprefix c = true ∧ ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨st0, hst0, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hst0
    exact (hacc idx hidx).1
  have hs_wf := lquPlusStep_preserves_wf hprev_wf hs_val
  refine ⟨hs_wf, ?_⟩
  cases s with
  | axiomClause c =>
      simp only [lquPlusStepValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
      obtain ⟨_, hnt⟩ := hs_val
      have hns : ∀ l ∈ normLDClause (ldClauseFromQClause c), l.pol ≠ .star := by
        intro l hl
        rcases List.mem_map.mp ((mem_normLDClause_of_nonTaut hnt l).mp hl) with ⟨ql, _, rfl⟩
        exact ldLitFromQLit_ne_star ql
      refine ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), ?_⟩
      exact ⟨normLDClause (ldClauseFromQClause c), rfl, fun _ _ => Nat.zero_le _,
        fun l hl => ⟨l, hl, ldLitSub_refl l⟩, fun l hl _ => hns l hl,
        (normLDClause_spec _).1, fun l hl _ => hns l hl⟩
  | univRed u₀ idx qc =>
      dsimp only [lquPlusStepValid] at hs_val
      cases hget : prevCl[idx]? with
      | none => rw [hget] at hs_val; cases hs_val
      | some c₀ =>
          have hidx : idx < accSteps.length := by
            have h1 := (List.getElem?_eq_some_iff.mp hget).1
            dsimp only [prevCl] at h1; rwa [List.length_map] at h1
          have hc₀ : accSteps[idx].clause = c₀ := by
            have h2 := (List.getElem?_eq_some_iff.mp hget).2
            dsimp only [prevCl] at h2; rwa [List.getElem_map] at h2
          rw [hget] at hs_val
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
          obtain ⟨⟨hu₀, hlev⟩, rfl⟩ := hs_val
          obtain ⟨st₀, hst₀, d₀, hd₀, ha₀⟩ := hsome idx hidx
          have hlt_st : idx < st.length := hlen ▸ hidx
          have hst₀_eq : st[idx]'hlt_st = st₀ := by
            rw [List.getElem?_eq_getElem hlt_st] at hst₀; exact Option.some.inj hst₀
          have hinv₀ := (hacc idx hidx).2.2.2.1 d₀ (hst₀_eq ▸ hd₀)
          dsimp only [stNew, stepInitLDState]
          rw [hst₀, Option.bind_some, hd₀]
          refine ⟨fun u' i' q' h => ?_, fun _ _ _ _ h => (nomatch h), ?_⟩
          · injection h with hu' hi' hq'; subst hu' hi' hq'
            refine ⟨hidx, hu₀, fun l hl hex => ?_, fun _ => ?_⟩
            · have hl₀ := (List.mem_filter.mp hl).1
              have h1 := (List.all_eq_true.mp hlev) l hl₀
              simp only [hex, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
              exact h1
            · rw [hst₀_eq, hd₀]; rfl
          · refine ⟨d₀.filter (fun l =>
                !(isUnivVar Φ.qprefix l.var &&
                  decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))),
              rfl, fun _ _ => Nat.zero_le _, ?_,
              fun l hl => hinv₀.2.2.1 l (List.mem_filter.mp hl).1,
              List.Nodup.sublist (_root_.List.Sublist.map _ List.filter_sublist) hinv₀.2.2.2.1,
              fun l hl => hinv₀.2.2.2.2 l (List.mem_filter.mp hl).1⟩
            intro l hl
            obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
            obtain ⟨l', hl'c, hsub⟩ := ha₀ l hl₀
            rw [hc₀] at hl'c
            refine ⟨l', List.mem_filter.mpr ⟨hl'c, ?_⟩, hsub⟩
            have hneq : l'.var ≠ u₀ := fun heq => by
              have hlv : l.var = u₀ := hsub.1.trans heq
              rw [hlv] at hkeep; simp [hu₀] at hkeep
            exact bne_iff_ne.mpr hneq
  | ldResolve piv iL iR qc =>
      dsimp only [lquPlusStepValid] at hs_val
      cases hL : prevCl[iL]? with
      | none => rw [hL] at hs_val; cases hs_val
      | some cL =>
          cases hR : prevCl[iR]? with
          | none => rw [hL, hR] at hs_val; cases hs_val
          | some cR =>
              have hiL : iL < accSteps.length := by
                have h1 := (List.getElem?_eq_some_iff.mp hL).1
                dsimp only [prevCl] at h1; rwa [List.length_map] at h1
              have hiR : iR < accSteps.length := by
                have h1 := (List.getElem?_eq_some_iff.mp hR).1
                dsimp only [prevCl] at h1; rwa [List.length_map] at h1
              have hcL : accSteps[iL].clause = cL := by
                have h2 := (List.getElem?_eq_some_iff.mp hL).2
                dsimp only [prevCl] at h2; rwa [List.getElem_map] at h2
              have hcR : accSteps[iR].clause = cR := by
                have h2 := (List.getElem?_eq_some_iff.mp hR).2
                dsimp only [prevCl] at h2; rwa [List.getElem_map] at h2
              rw [hL, hR] at hs_val
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
              obtain ⟨⟨⟨⟨⟨⟨hpivMem, _⟩, _⟩, hLp⟩, hRp⟩, hcompat⟩, rfl⟩ := hs_val
              obtain ⟨stL, hstL, dL, hdL, haL⟩ := hsome iL hiL
              obtain ⟨stR, hstR, dR, hdR, haR⟩ := hsome iR hiR
              have hltL_st : iL < st.length := hlen ▸ hiL
              have hltR_st : iR < st.length := hlen ▸ hiR
              have hstL_eq : st[iL]'hltL_st = stL := by
                rw [List.getElem?_eq_getElem hltL_st] at hstL; exact Option.some.inj hstL
              have hstR_eq : st[iR]'hltR_st = stR := by
                rw [List.getElem?_eq_getElem hltR_st] at hstR; exact Option.some.inj hstR
              have hinvL := (hacc iL hiL).2.2.2.1 dL (hstL_eq ▸ hdL)
              have hinvR := (hacc iR hiR).2.2.2.1 dR (hstR_eq ▸ hdR)
              rw [hcL] at haL; rw [hcR] at haR
              refine ⟨fun _ _ _ h => (nomatch h), fun p' l' r' q' h => ?_, ?_⟩
              · injection h with hp hl hr hq; subst hp hl hr hq
                have hlock_specs :
                    (stNew.core.isSome = true → stNew.lock = none → 0 ≤ levelOf Φ.qprefix piv ∧
                      ∃ dL' dR', (st[iL]'(hlen ▸ hiL)).core = some dL' ∧
                        (st[iR]'(hlen ▸ hiR)).core = some dR' ∧
                        ⟨piv, .pos⟩ ∈ dL' ∧ ⟨piv, .neg⟩ ∈ dR' ∧
                        stNew.core = some (ldMergeClauses dL' dR' piv)) ∧
                    (stNew.lock = some false → stNew.core = (st[iL]'(hlen ▸ hiL)).core) ∧
                    (stNew.lock = some true → stNew.core = (st[iR]'(hlen ▸ hiR)).core) := by
                  dsimp only [stNew, stepInitLDState]
                  rw [hstL, hstR, Option.bind_some, Option.bind_some, hdL, hdR]
                  by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                  · by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                    · simp only [decide_eq_true hpos, decide_eq_true hneg,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨fun _ _ => ⟨Nat.zero_le _, dL, dR, hstL_eq ▸ hdL,
                        hstR_eq ▸ hdR, hpos, hneg, rfl⟩,
                        fun h => by { cases h }, fun h => by { cases h }⟩
                    · simp only [decide_eq_true hpos, decide_eq_false hneg,
                        Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun h => by { cases h },
                        fun _ => by rw [hstR_eq, hdR]⟩
                  · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                    exact ⟨fun _ h => by { cases h }, fun _ => by rw [hstL_eq, hdL],
                      fun h => by { cases h }⟩
                exact ⟨hiL, hiR, hpivMem, hlock_specs⟩
              · dsimp only [stNew, stepInitLDState]
                rw [hstL, hstR, Option.bind_some, Option.bind_some, hdL, hdR]
                by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                · by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                  · simp only [decide_eq_true hpos, decide_eq_true hneg,
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨ldMergeClauses dL dR piv, rfl, fun _ _ => Nat.zero_le _,
                      normLDClause_mono fun x hx => ?_, ?_, (normLDClause_spec _).1, ?_⟩
                    · rcases List.mem_append.mp hx with hxL | hxR
                      · obtain ⟨hxL', hne⟩ := List.mem_filter.mp hxL
                        obtain ⟨y, hyc, hxy⟩ := haL x hxL'
                        exact ⟨y, List.mem_append_left _
                          (List.mem_filter.mpr ⟨hyc, by simpa [hxy.1] using hne⟩), hxy⟩
                      · obtain ⟨hxR', hne⟩ := List.mem_filter.mp hxR
                        obtain ⟨y, hyc, hxy⟩ := haR x hxR'
                        exact ⟨y, List.mem_append_right _
                          (List.mem_filter.mpr ⟨hyc, by simpa [hxy.1] using hne⟩), hxy⟩
                    · intro l hl hlev0 hst
                      rcases ((normLDClause_spec _).2.2 l hl).2.2 hst with
                        ⟨a₀, ha₀, hav, hast⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne⟩
                      · rcases List.mem_append.mp ha₀ with haL0 | haR0
                        · exact hinvL.2.2.1 a₀ (List.mem_filter.mp haL0).1 (hav ▸ hlev0) hast
                        · exact hinvR.2.2.1 a₀ (List.mem_filter.mp haR0).1 (hav ▸ hlev0) hast
                      · have h_ne0 : ∀ (xL xR : LDLit), xL ∈ dL → xR ∈ dR →
                            xL.var = l.var → xR.var = l.var → xL.var ≠ piv →
                            xL.pol ≠ xR.pol → False := by
                          intro xL xR hxL hxR hvL hvR hnpiv0 hxne
                          obtain ⟨cxL, hcxL, hsxL⟩ := haL xL hxL
                          obtain ⟨cxR, hcxR, hsxR⟩ := haR xR hxR
                          have hvcx : cxL.var = cxR.var := by rw [← hsxL.1, ← hsxR.1, hvL, hvR]
                          have hvp_cx : cxL.var ≠ piv := by rw [← hsxL.1]; exact hnpiv0
                          dsimp only [ldResolveCompat] at hcompat
                          rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
                          have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 cxL hcxL) cxR hcxR
                          have h1 : (cxL.var != cxR.var) = false := by rw [hvcx, bne_self_eq_false]
                          have h2 : (cxL.var == piv) = false := beq_false_of_ne hvp_cx
                          rw [h1, h2] at hcc
                          simp only [Bool.false_eq_true, ↓reduceIte] at hcc
                          by_cases hex_c : isExistVar Φ.qprefix cxL.var = true
                          · simp only [hex_c, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                            exact hxne ((hsxL.2.elim id (fun h => absurd h hcc.1.1)).trans
                              (hcc.2.trans (hsxR.2.elim id (fun h => absurd h hcc.1.2)).symm))
                          · simp only [Bool.eq_false_of_ne_true hex_c, Bool.false_eq_true, ↓reduceIte] at hcc
                            by_cases hlt_c : levelOf Φ.qprefix cxL.var < levelOf Φ.qprefix piv
                            · simp only [hlt_c, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
                              exact hxne ((hsxL.2.elim id (fun h => absurd h hcc.1.1)).trans
                                (hcc.2.trans (hsxR.2.elim id (fun h => absurd h hcc.1.2)).symm))
                            · exfalso
                              have hcxl_mem : cxL.var ∈ prefixVars Φ.qprefix :=
                                (hacc iL hiL).1.2.2 cxL (hcL ▸ hcxL)
                              have hcxl_0 : levelOf Φ.qprefix cxL.var = 0 := hsxL.1 ▸ hvL ▸ hlev0
                              have hpiv_0 : levelOf Φ.qprefix piv = 0 := by omega
                              exact hvp_cx (levelOf_inj_of_nodup Φ.wf_prefix hcxl_mem hpivMem
                                (hcxl_0.trans hpiv_0.symm))
                        rcases List.mem_append.mp ha₁ with ha1L | ha1R <;>
                          rcases List.mem_append.mp ha₂ with ha2L | ha2R
                        · exact hne (congrArg LDLit.pol (eq_of_mem_ld_nodup hinvL.2.2.2.1
                            (List.mem_filter.mp ha1L).1 (List.mem_filter.mp ha2L).1 (hv₁.trans hv₂.symm)))
                        · exact h_ne0 a₁ a₂ (List.mem_filter.mp ha1L).1 (List.mem_filter.mp ha2R).1
                            hv₁ hv₂ (bne_iff_ne.mp (List.mem_filter.mp ha1L).2) hne
                        · exact h_ne0 a₂ a₁ (List.mem_filter.mp ha2L).1 (List.mem_filter.mp ha1R).1
                            hv₂ hv₁ (bne_iff_ne.mp (List.mem_filter.mp ha2L).2) hne.symm
                        · exact hne (congrArg LDLit.pol (eq_of_mem_ld_nodup hinvR.2.2.2.1
                            (List.mem_filter.mp ha1R).1 (List.mem_filter.mp ha2R).1 (hv₁.trans hv₂.symm)))
                    · intro l hl hex
                      obtain ⟨d_p, hd_p_mem, hd_p_sub⟩ :=
                        (normLDClause_mono
                          (c₂ := cL.filter (fun y => y.var != piv) ++ cR.filter (fun y => y.var != piv))
                          (fun x hx => by
                            rcases List.mem_append.mp hx with hxL | hxR
                            · obtain ⟨hxL', hne⟩ := List.mem_filter.mp hxL
                              obtain ⟨y, hyc, hxy⟩ := haL x hxL'
                              exact ⟨y, List.mem_append_left _
                                (List.mem_filter.mpr ⟨hyc, bne_iff_ne.mpr (hxy.1 ▸ bne_iff_ne.mp hne)⟩), hxy⟩
                            · obtain ⟨hxR', hne⟩ := List.mem_filter.mp hxR
                              obtain ⟨y, hyc, hxy⟩ := haR x hxR'
                              exact ⟨y, List.mem_append_right _
                                (List.mem_filter.mpr ⟨hyc, bne_iff_ne.mpr (hxy.1 ▸ bne_iff_ne.mp hne)⟩), hxy⟩)) l hl
                      have hns_p := ldExist_no_star hs_wf.2.1 hd_p_mem (hd_p_sub.1 ▸ hex)
                      exact hd_p_sub.2.elim (· ▸ hns_p) (fun h => absurd h hns_p)
                  · simp only [decide_eq_true hpos, decide_eq_false hneg,
                      Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                    have hnp : ∀ l ∈ dR, l.var ≠ piv := fun l hl hlv => by
                      obtain ⟨l', hl'c, hll'⟩ := haR l hl
                      have hlp := (List.all_eq_true.mp hRp) l' hl'c
                      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hlp
                      rcases hlp with hne | hpol
                      · exact hne (hll'.1 ▸ hlv)
                      · have hln : l.pol = .neg :=
                          hll'.2.elim (·.trans hpol) (fun hs => by rw [hpol] at hs; cases hs)
                        exact hneg (by cases l; dsimp at hlv hln; subst hlv hln; exact hl)
                    refine ⟨dR, rfl, fun _ _ => Nat.zero_le _, fun l hl => ?_,
                      hinvR.2.2.1, hinvR.2.2.2.1, hinvR.2.2.2.2⟩
                    obtain ⟨l', hl'c, hll'⟩ := haR l hl
                    have hmem_filt : l' ∈ cL.filter (·.var != piv) ++ cR.filter (·.var != piv) :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hl'c, bne_iff_ne.mpr (fun heq => hnp l hl (hll'.1.trans heq))⟩)
                    obtain ⟨l'', hl''⟩ := (normLDClause_spec _).2.1 l' hmem_filt
                    exact ⟨l'', hl''.1, ldLitSub_trans hll' hl''.2⟩
                · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                  have hnp : ∀ l ∈ dL, l.var ≠ piv := fun l hl hlv => by
                    obtain ⟨l', hl'c, hll'⟩ := haL l hl
                    have hlp := (List.all_eq_true.mp hLp) l' hl'c
                    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hlp
                    rcases hlp with hne | hpol
                    · exact hne (hll'.1 ▸ hlv)
                    · have hlp_eq : l.pol = .pos :=
                        hll'.2.elim (·.trans hpol) (fun hs => by rw [hpol] at hs; cases hs)
                      exact hpos (by cases l; dsimp at hlv hlp_eq; subst hlv hlp_eq; exact hl)
                  refine ⟨dL, rfl, fun _ _ => Nat.zero_le _, fun l hl => ?_,
                    hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2⟩
                  obtain ⟨l', hl'c, hll'⟩ := haL l hl
                  have hmem_filt : l' ∈ cL.filter (·.var != piv) ++ cR.filter (·.var != piv) :=
                    List.mem_append_left _ (List.mem_filter.mpr
                      ⟨hl'c, bne_iff_ne.mpr (fun heq => hnp l hl (hll'.1.trans heq))⟩)
                  obtain ⟨l'', hl''⟩ := (normLDClause_spec _).2.1 l' hmem_filt
                  exact ⟨l'', hl''.1, ldLitSub_trans hll' hl''.2⟩

/-- Round-`0` initialization invariant for `LQU+-Res` using `initLDState`. -/
theorem initLQUPlusState_inv {Φ : PCNF} {steps : List LDStep}
    (hv : lquPlusStepsValid Φ [] steps = true) (a : QAssign) :
    lquPlusRoundInv Φ 0 a steps (initLDState Φ.qprefix steps) ∧
    (∀ hne : steps ≠ [], (steps.getLast hne).clause = [] →
      let st0 := initLDState Φ.qprefix steps
      ∃ stLast, st0[steps.length - 1]? = some stLast ∧ stLast.core = some []) := by
  suffices hgen : ∀ (ss accSteps : List LDStep) (st : List LDStepState),
      lquPlusStepsValid Φ (accSteps.map LDStep.clause) ss = true →
      lquPlusRoundInv Φ 0 a accSteps st →
      (∀ (j : Nat) (hj : j < accSteps.length), ∃ stj, st[j]? = some stj ∧
        ∃ dj, stj.core = some dj ∧ ldClauseApprox dj (accSteps[j]'hj).clause) →
      let stOut := ss.foldl (fun acc s => acc ++ [stepInitLDState Φ.qprefix acc s]) st
      lquPlusRoundInv Φ 0 a (accSteps ++ ss) stOut ∧
      (∀ (k : Nat) (hk : k < (accSteps ++ ss).length),
        let allSteps := accSteps ++ ss
        let stepK := allSteps[k]'hk
        ∃ stk, stOut[k]? = some stk ∧ ∃ dk, stk.core = some dk ∧
          ldClauseApprox dk stepK.clause) by
    have h0 := hgen steps [] [] hv
      ⟨rfl, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk),
        fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
      (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
    refine ⟨by simpa [initLDState] using h0.1, fun hne hlast => ?_⟩
    have hm := h0.2 (steps.length - 1)
      (by simpa using Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    obtain ⟨stLast, hst, dk, hdk, happrox⟩ := hm
    have hcl_last :
        (steps[steps.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)).clause =
        [] := by
      rw [List.getLast_eq_getElem hne] at hlast; exact hlast
    have hdk_nil : dk = [] := by
      cases dk with
      | nil => rfl
      | cons l _ =>
          exfalso
          obtain ⟨l', hl', _⟩ := happrox l List.mem_cons_self
          simp only [List.nil_append] at hl'
          rw [hcl_last] at hl'; cases hl'
    refine ⟨stLast, by simpa [initLDState] using hst, by simpa [hdk_nil] using hdk⟩
  intro ss
  induction ss with
  | nil => intro _ _ _ hinv hsome; simpa using ⟨hinv, hsome⟩
  | cons s rest ih =>
      intro accSteps st hv' hinv hsome
      simp only [lquPlusStepsValid, Bool.and_eq_true] at hv'
      obtain ⟨hs_val, hrest_val⟩ := hv'
      let stNew := stepInitLDState Φ.qprefix st s
      obtain ⟨hs_wf, h_univ, h_res, dNew, hdNew, hdNew_props⟩ :=
        stepInitLQUPlusState_props hs_val hinv hsome
      obtain ⟨hlen, hax, hacc⟩ := hinv
      have hax' : ldStateHasLiveAxiom (accSteps ++ [s]) (st ++ [stNew]) := by
        intro k hk hsk hsome_k
        by_cases hkt : k < accSteps.length
        · have hsk0 : k < st.length := hlen ▸ hkt
          simp only [List.getElem_append_left hsk0] at hsome_k
          obtain ⟨j, hjk, hj1, hj2, c, hjc, hjs⟩ := hax k hkt hsk0 hsome_k
          exact ⟨j, hjk, Nat.lt_of_lt_of_le hj1 (by simp), Nat.lt_of_lt_of_le hj2 (by simp), c,
            by simpa [List.getElem_append_left hj1] using hjc,
            by simpa [List.getElem_append_left hj2] using hjs⟩
        · have hkeq : k = accSteps.length := by simp at hk; omega
          subst hkeq
          have hst_len : accSteps.length < (st ++ [stNew]).length := by simp [hlen]
          cases hs_case : s with
          | axiomClause c =>
              refine ⟨accSteps.length, Nat.le_refl _, by simp, hst_len, c, by simp, ?_⟩
              rw [List.getElem_append_right (Nat.le_of_eq hlen)]
              simp only [hlen, Nat.sub_self, List.getElem_singleton]
              dsimp only [stNew]; rw [hs_case]; rfl
          | univRed u₀ idx qc =>
              have hidx : idx < accSteps.length := (h_univ u₀ idx qc hs_case).1
              have hidx_st : idx < st.length := hlen ▸ hidx
              have hsome_idx : (st[idx]'hidx_st).core.isSome = true := by
                rcases hsome idx hidx with ⟨st0, hst0, dj, hdj, _⟩
                rw [List.getElem?_eq_getElem hidx_st] at hst0
                injection hst0 with h; rw [← h] at hdj; simp [hdj]
              obtain ⟨j, hji, hj1, hj2, c, hjc, hjs⟩ := hax idx hidx hidx_st hsome_idx
              exact ⟨j, Nat.le_trans hji (by omega), Nat.lt_of_lt_of_le hj1 (by simp),
                Nat.lt_of_lt_of_le hj2 (by simp), c,
                by simpa [List.getElem_append_left hj1] using hjc,
                by simpa [List.getElem_append_left hj2] using hjs⟩
          | ldResolve piv iL iR qc =>
              have hiL : iL < accSteps.length := (h_res piv iL iR qc hs_case).1
              have hiL_st : iL < st.length := hlen ▸ hiL
              have hsome_iL : (st[iL]'hiL_st).core.isSome = true := by
                rcases hsome iL hiL with ⟨st0, hst0, dj, hdj, _⟩
                rw [List.getElem?_eq_getElem hiL_st] at hst0
                injection hst0 with h; rw [← h] at hdj; simp [hdj]
              obtain ⟨j, hji, hj1, hj2, c, hjc, hjs⟩ := hax iL hiL hiL_st hsome_iL
              exact ⟨j, Nat.le_trans hji (by omega), Nat.lt_of_lt_of_le hj1 (by simp),
                Nat.lt_of_lt_of_le hj2 (by simp), c,
                by simpa [List.getElem_append_left hj1] using hjc,
                by simpa [List.getElem_append_left hj2] using hjs⟩
      have hinv_next : lquPlusRoundInv Φ 0 a (accSteps ++ [s]) (st ++ [stNew]) := by
        refine ⟨by simp [hlen], hax', fun k hk => ?_⟩
        by_cases hkt : k < accSteps.length
        · have hks : k < st.length := hlen ▸ hkt
          simp only [List.getElem_append_left hkt, List.getElem_append_left hks]
          have h0 := hacc k hkt
          refine ⟨h0.1, fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_, h0.2.2.2.1, h0.2.2.2.2⟩
          · have hu := h0.2.1 u₀ idx qc h
            have hidx_st : idx < st.length := Nat.lt_trans hu.1 hks
            exact ⟨hu.1, hu.2.1, hu.2.2.1,
              by simpa [List.getElem_append_left hidx_st] using hu.2.2.2⟩
          · have hp := h0.2.2.1 piv iL iR qc h
            have hiL_st : iL < st.length := Nat.lt_trans hp.1 hks
            have hiR_st : iR < st.length := Nat.lt_trans hp.2.1 hks
            refine ⟨hp.1, hp.2.1, hp.2.2.1, fun hsome hlock => ?_, fun hl => ?_, fun hl => ?_⟩
            · obtain ⟨h0l, dL, dR, h1, h2, h3, h4, h5⟩ := hp.2.2.2.1 hsome hlock
              exact ⟨h0l, dL, dR, by simpa [List.getElem_append_left hiL_st] using h1,
                by simpa [List.getElem_append_left hiR_st] using h2, h3, h4, h5⟩
            · simpa [List.getElem_append_left hiL_st] using hp.2.2.2.2.1 hl
            · simpa [List.getElem_append_left hiR_st] using hp.2.2.2.2.2 hl
        · have hkeq : k = accSteps.length := by simp at hk; omega
          subst hkeq
          let st' := st ++ [stNew]
          have hst_at : st'[accSteps.length]'(by simp [st', hlen]) = stNew := by
            simp [st', List.getElem_append_right (Nat.le_of_eq hlen), hlen]
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          refine ⟨hs_wf, fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_, fun d hd => ?_,
            fun c hsc _ => ?_⟩
          · have hu := h_univ u₀ idx qc h
            have hidx_st : idx < st.length := hlen ▸ hu.1
            refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
            rw [hst_at]; simpa [List.getElem_append_left hidx_st] using hu.2.2.2 hidx_st
          · obtain ⟨hiL, hiR, hpivMem, hnone, hfl, htr⟩ := h_res piv iL iR qc h
            have hiL_st : iL < st.length := hlen ▸ hiL
            have hiR_st : iR < st.length := hlen ▸ hiR
            refine ⟨hiL, hiR, hpivMem, fun hsome hlock => ?_, fun hl => ?_, fun hl => ?_⟩
            · rw [hst_at] at hsome hlock ⊢
              obtain ⟨h0l, dL, dR, h1, h2, h3, h4, h5⟩ := hnone hsome hlock
              exact ⟨h0l, dL, dR, by simpa [List.getElem_append_left hiL_st] using h1,
                by simpa [List.getElem_append_left hiR_st] using h2, h3, h4, h5⟩
            · rw [hst_at] at hl ⊢; simpa [List.getElem_append_left hiL_st] using hfl hl
            · rw [hst_at] at hl ⊢; simpa [List.getElem_append_left hiR_st] using htr hl
          · rw [hst_at, hdNew] at hd; injection hd with hd_eq; subst hd_eq
            exact hdNew_props
          · refine ⟨fun ql _ hlt => by omega, fun l hl _ => ?_⟩
            have hc_core : stNew.core = some (normLDClause (ldClauseFromQClause c)) := by
              dsimp only [stNew]; rw [hsc]; rfl
            rw [hst_at]; exact ⟨_, hc_core, hl⟩
      have hsome_next : ∀ (j : Nat) (hj : j < (accSteps ++ [s]).length),
          let st' := st ++ [stNew]
          let ss' := accSteps ++ [s]
          ∃ stj, st'[j]? = some stj ∧
            ∃ dj, stj.core = some dj ∧ ldClauseApprox dj (ss'[j]'hj).clause := by
        intro j hj st' ss'
        by_cases hjt : j < accSteps.length
        · have hjs : j < st.length := hlen ▸ hjt
          dsimp only [st', ss']
          simp only [List.getElem_append_left hjt, List.getElem?_append_left hjs]
          exact hsome j hjt
        · have hjeq : j = accSteps.length := by simp at hj; omega
          subst hjeq
          dsimp only [st', ss']
          refine ⟨stNew, by simp [hlen], dNew, hdNew, ?_⟩
          simpa [List.getElem_append_right (Nat.le_refl _)] using hdNew_props.2.1
      have hnext := ih (accSteps ++ [s]) (st ++ [stNew])
        (by simpa [List.map_append] using hrest_val) hinv_next hsome_next
      have hstep_fold : (s :: rest).foldl (fun acc s => acc ++ [stepInitLDState Φ.qprefix acc s]) st =
          rest.foldl (fun acc s => acc ++ [stepInitLDState Φ.qprefix acc s]) (st ++ [stNew]) := rfl
      have h_assoc : (accSteps ++ [s]) ++ rest = accSteps ++ s :: rest :=
        List.append_assoc accSteps [s] rest
      rw [hstep_fold, ← h_assoc]
      exact hnext

private theorem restrictLQUPlus_stepProps {Φ : PCNF} {steps : List LDStep}
    (hv : lquPlusStepsValid Φ [] steps = true)
    {t : Nat} (ht : t < Φ.qprefix.length) (a : QAssign) (b : Bool)
    {st : List LDStepState} (hst_len : st.length = steps.length)
    (hst_k : ∀ (k : Nat) (hk : k < steps.length),
      let cK := (steps[k]'hk).clause
      let sk := st[k]'(hst_len ▸ hk)
      ((cK.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix cK = true ∧
        ∀ l ∈ cK, l.var ∈ prefixVars Φ.qprefix) ∧
      (∀ u₀ idx qc, steps[k]'hk = .univRed u₀ idx qc →
        ∃ hidx : idx < k, isUnivVar Φ.qprefix u₀ = true ∧
        (∀ l ∈ cK, isExistVar Φ.qprefix l.var = true →
          levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀) ∧
        (sk.core = ((st[idx]'(hst_len ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
          d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
            decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))))) ∧
      (∀ piv iL iR qc, steps[k]'hk = .ldResolve piv iL iR qc →
        ∃ hiL : iL < k, ∃ hiR : iR < k, piv ∈ prefixVars Φ.qprefix ∧
        (sk.core.isSome = true → sk.lock = none → t ≤ levelOf Φ.qprefix piv ∧
          ∃ dL dR, (st[iL]'(hst_len ▸ Nat.lt_trans hiL hk)).core = some dL ∧
            (st[iR]'(hst_len ▸ Nat.lt_trans hiR hk)).core = some dR ∧
            ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
            sk.core = some (ldMergeClauses dL dR piv)) ∧
        (sk.lock = some false → sk.core = (st[iL]'(hst_len ▸ Nat.lt_trans hiL hk)).core) ∧
        (sk.lock = some true → sk.core = (st[iR]'(hst_len ▸ Nat.lt_trans hiR hk)).core)) ∧
      (∀ dK, sk.core = some dK →
        (∀ l ∈ dK, t ≤ levelOf Φ.qprefix l.var) ∧
        ldClauseApprox dK cK ∧
        (∀ l ∈ dK, levelOf Φ.qprefix l.var = t → l.pol ≠ .star) ∧
        (dK.map LDLit.var).Nodup ∧
        (∀ l ∈ dK, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star)) ∧
      (∀ c, steps[k]'hk = .axiomClause c → sk.core.isSome = true →
        (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
        (∀ l ∈ normLDClause (ldClauseFromQClause c),
          t ≤ levelOf Φ.qprefix l.var → ∃ dK, sk.core = some dK ∧ l ∈ dK)))
    {m p : Nat} (hm : m < steps.length) (hp_lt : p < steps.length)
    (hmin : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [])
    (huniv_m : ∀ u₀ idx qc, steps[m]'hm = .univRed u₀ idx qc →
      levelOf Φ.qprefix u₀ ≤ t →
      ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
        noSatAt (Φ.qprefix[t]'ht).2 b d₀)
    {accP : List LDStepState} (ih_len : accP.length = p)
    (ih_ax : ldStateHasLiveAxiom (steps.take p) accP)
    (ih_k : ∀ (k : Nat) (hk : k < p),
      let hk_steps : k < steps.length := Nat.lt_trans hk hp_lt
      let hk_st : k < st.length := hst_len ▸ hk_steps
      let sk := st[k]'hk_st
      let sk' := accP[k]'(ih_len ▸ hk)
      let cK := (steps[k]'hk_steps).clause
      (∀ u₀ idx qc, steps[k]'hk_steps = .univRed u₀ idx qc →
        ∃ hidx : idx < k,
          sk'.core = ((accP[idx]'(ih_len ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
            d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
              decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)))) ∧
      (∀ piv iL iR qc, steps[k]'hk_steps = .ldResolve piv iL iR qc →
        ∃ hiL : iL < k, ∃ hiR : iR < k,
          (sk'.core.isSome = true → sk'.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
            ∃ dL dR, (accP[iL]'(ih_len ▸ Nat.lt_trans hiL hk)).core = some dL ∧
              (accP[iR]'(ih_len ▸ Nat.lt_trans hiR hk)).core = some dR ∧
              ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
              sk'.core = some (ldMergeClauses dL dR piv)) ∧
          (sk'.lock = some false → sk'.core = (accP[iL]'(ih_len ▸ Nat.lt_trans hiL hk)).core) ∧
          (sk'.lock = some true → sk'.core = (accP[iR]'(ih_len ▸ Nat.lt_trans hiR hk)).core)) ∧
      (∀ dK', sk'.core = some dK' →
        (∀ l ∈ dK', t + 1 ≤ levelOf Φ.qprefix l.var) ∧
        ldClauseApprox dK' cK ∧
        (∀ l ∈ dK', levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
        (dK'.map LDLit.var).Nodup ∧
        (∀ l ∈ dK', isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
        (∃ dK, sk.core = some dK ∧ ldClauseApprox dK' dK)) ∧
      (∀ c, steps[k]'hk_steps = .axiomClause c → sk'.core.isSome = true →
        (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t + 1 →
          ql.eval (updateAssign a (Φ.qprefix[t]'ht).2 b) = false) ∧
        (∀ l ∈ normLDClause (ldClauseFromQClause c),
          t + 1 ≤ levelOf Φ.qprefix l.var → ∃ dK', sk'.core = some dK' ∧ l ∈ dK')) ∧
      (k ≤ m → ∀ dK, sk.core = some dK → noSatAt (Φ.qprefix[t]'ht).2 b dK →
        ∃ dK', sk'.core = some dK' ∧ ldClauseApprox dK' dK)) :
    let v₀ := (Φ.qprefix[t]'ht).2
    let hp_st : p < st.length := hst_len ▸ hp_lt
    let stP := stepRestrictLDState Φ.qprefix v₀ b accP (steps[p]'hp_lt) (st[p]'hp_st)
    (∀ u₀ idx qc, steps[p]'hp_lt = .univRed u₀ idx qc →
      ∃ hidx : idx < p,
        stP.core = ((accP[idx]'(ih_len ▸ hidx)).core.map fun d₀ =>
          d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
            decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)))) ∧
    (∀ piv iL iR qc, steps[p]'hp_lt = .ldResolve piv iL iR qc →
      ∃ hiL : iL < p, ∃ hiR : iR < p,
        (stP.core.isSome = true → stP.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
          ∃ dL dR, (accP[iL]'(ih_len ▸ hiL)).core = some dL ∧
            (accP[iR]'(ih_len ▸ hiR)).core = some dR ∧
            ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
            stP.core = some (ldMergeClauses dL dR piv)) ∧
        (stP.lock = some false → stP.core = (accP[iL]'(ih_len ▸ hiL)).core) ∧
        (stP.lock = some true → stP.core = (accP[iR]'(ih_len ▸ hiR)).core)) ∧
    (∀ dP, stP.core = some dP →
      (∀ l ∈ dP, t + 1 ≤ levelOf Φ.qprefix l.var) ∧
      ldClauseApprox dP (steps[p]'hp_lt).clause ∧
      (∀ l ∈ dP, levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
      (dP.map LDLit.var).Nodup ∧
      (∀ l ∈ dP, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
      (∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK)) ∧
    (∀ c, steps[p]'hp_lt = .axiomClause c → stP.core.isSome = true →
      (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t + 1 → ql.eval (updateAssign a v₀ b) = false) ∧
      (∀ l ∈ normLDClause (ldClauseFromQClause c),
        t + 1 ≤ levelOf Φ.qprefix l.var → ∃ dP, stP.core = some dP ∧ l ∈ dP)) ∧
    (p ≤ m → ∀ dK, (st[p]'hp_st).core = some dK → noSatAt v₀ b dK →
      ∃ dP, stP.core = some dP ∧ ldClauseApprox dP dK) ∧
    (stP.core.isSome = true → ∃ (j : Nat) (_hj : j ≤ p) (hj' : j < steps.length) (c : QClause),
      steps[j]'hj' = .axiomClause c ∧
      ((∃ (hj_p : j < p), (accP[j]'(ih_len ▸ hj_p)).core.isSome = true) ∨ j = p)) := by
  intro v₀ hp_st stP
  have hval_at := lquPlusStepsValid_indexed hv
  have hlev_v₀ : levelOf Φ.qprefix v₀ = t := levelOf_getElem_eq Φ.wf_prefix ht
  have hv₀_mem : v₀ ∈ prefixVars Φ.qprefix :=
    List.mem_map.mpr ⟨Φ.qprefix[t], List.getElem_mem ht, rfl⟩
  have hinvP := hst_k p hp_lt
  have hvP := hval_at p hp_lt
  cases hs_eq : steps[p]'hp_lt with
  | axiomClause c =>
      rw [hs_eq] at hvP
      simp only [lquPlusStepValid, Bool.and_eq_true, decide_eq_true_eq] at hvP
      obtain ⟨_, hnt⟩ := hvP
      refine ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), ?_, ?_, ?_, fun _ => ?_⟩
      · intro dP hdP
        dsimp only [stP, stepRestrictLDState] at hdP
        rw [hs_eq] at hdP
        cases hprev : (st[p]'hp_st).core with
        | none => rw [hprev] at hdP; cases hdP
        | some dPrev =>
            rw [hprev] at hdP; dsimp only at hdP
            split at hdP
            · cases hdP
            · injection hdP with hd_eq; subst hd_eq
              have hprev_inv := hinvP.2.2.2.1 dPrev hprev
              have hno_v₀ : ∀ l ∈ dPrev.filter (fun l => l.var != v₀),
                  t + 1 ≤ levelOf Φ.qprefix l.var := by
                intro l hl
                obtain ⟨hlp, hne⟩ := List.mem_filter.mp hl
                have hge := hprev_inv.1 l hlp
                have hmem_v : l.var ∈ prefixVars Φ.qprefix := by
                  obtain ⟨l', hl'c, hll'⟩ := hprev_inv.2.1 l hlp
                  rw [hll'.1]; exact hinvP.1.2.2 l' hl'c
                have hne_lev : levelOf Φ.qprefix l.var ≠ t := fun heq =>
                  (bne_iff_ne.mp hne) (levelOf_inj_of_nodup Φ.wf_prefix hmem_v hv₀_mem
                    (heq.trans hlev_v₀.symm))
                omega
              have hns : ∀ l ∈ dPrev.filter (fun l => l.var != v₀), l.pol ≠ .star := by
                intro l hl
                obtain ⟨l', hl'c, hll'⟩ := hprev_inv.2.1 l (List.mem_filter.mp hl).1
                rw [hs_eq] at hl'c
                rcases List.mem_map.mp ((mem_normLDClause_of_nonTaut hnt l').mp hl'c) with
                  ⟨ql, _, rfl⟩
                have hns_ql := ldLitFromQLit_ne_star ql
                exact hll'.2.elim (· ▸ hns_ql) (fun h => absurd h hns_ql)
              rw [hs_eq] at hprev_inv
              exact ⟨hno_v₀, fun l hl => hprev_inv.2.1 l (List.mem_filter.mp hl).1,
                fun l hl _ => hns l hl,
                List.Nodup.sublist (_root_.List.Sublist.map _ List.filter_sublist)
                  hprev_inv.2.2.2.1,
                fun l hl _ => hns l hl,
                ⟨dPrev, rfl, fun l hl => ⟨l, (List.mem_filter.mp hl).1, ldLitSub_refl l⟩⟩⟩
      · intro c' hc' hsome
        injection hc' with hcc; subst hcc
        dsimp only [stP, stepRestrictLDState] at hsome ⊢
        rw [hs_eq] at hsome ⊢
        cases hprev : (st[p]'hp_st).core with
        | none => rw [hprev] at hsome; simp at hsome
        | some dPrev =>
            simp only [hprev] at hsome ⊢
            split at hsome
            · simp at hsome
            · next hnany =>
              simp only [hnany]
              have hprev_ax := hinvP.2.2.2.2 c hs_eq (by simp [hprev])
              refine ⟨fun ql hql hlt1 => ?_, fun l hl hge1 => ?_⟩
              · by_cases hlt0 : levelOf Φ.qprefix ql.var < t
                · have hne0 : ql.var ≠ v₀ := fun heq => by
                    rw [heq, hlev_v₀] at hlt0; exact Nat.lt_irrefl _ hlt0
                  simpa [QLit.eval, updateAssign, hne0] using hprev_ax.1 ql hql hlt0
                · have hlev_ql : levelOf Φ.qprefix ql.var = t := by omega
                  have hql_mem : ql.var ∈ prefixVars Φ.qprefix := by
                    obtain ⟨_, _, hvm⟩ := hinvP.1
                    have hlm : ldLitFromQLit ql ∈ (steps[p]'hp_lt).clause := by
                      rw [hs_eq]
                      exact (mem_normLDClause_of_nonTaut hnt _).mpr
                        (List.mem_map.mpr ⟨ql, hql, rfl⟩)
                    exact hvm _ hlm
                  have hveq : ql.var = v₀ :=
                    levelOf_inj_of_nodup Φ.wf_prefix hql_mem hv₀_mem
                      (hlev_ql.trans hlev_v₀.symm)
                  have hlev_ld : t ≤ levelOf Φ.qprefix (ldLitFromQLit ql).var := by
                    dsimp [ldLitFromQLit]; omega
                  obtain ⟨d0, hd0, hlin⟩ := hprev_ax.2 (ldLitFromQLit ql)
                    ((mem_normLDClause_of_nonTaut hnt _).mpr
                      (List.mem_map.mpr ⟨ql, hql, rfl⟩)) hlev_ld
                  rw [hprev] at hd0; injection hd0 with hd0_eq; subst hd0_eq
                  have hsat_f : ldLitSat b (ldLitFromQLit ql) = false := by
                    by_contra hst
                    have hst' : ldLitSat b (ldLitFromQLit ql) = true :=
                      Bool.eq_true_of_not_eq_false hst
                    exact hnany (List.any_eq_true.mpr ⟨ldLitFromQLit ql, hlin, by
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨hveq, hst'⟩⟩)
                  cases hqs : ql.sign <;>
                    simp only [QLit.eval, updateAssign, hveq, hqs, ldLitFromQLit, ldLitSat,
                      Bool.false_eq_true, ↓reduceIte] at hsat_f ⊢ <;>
                    simpa using hsat_f
              · obtain ⟨d0, hd0, hlin⟩ := hprev_ax.2 l hl (by omega)
                rw [hprev] at hd0; injection hd0 with hd0_eq; subst hd0_eq
                have hne0 : l.var ≠ v₀ := fun heq => by rw [heq, hlev_v₀] at hge1; omega
                exact ⟨_, rfl, List.mem_filter.mpr ⟨hlin, bne_iff_ne.mpr hne0⟩⟩
      · intro _ dK hdK hns
        dsimp only [stP, stepRestrictLDState]
        rw [hs_eq, hdK]; dsimp only
        have hany : dK.any (fun l => decide (l.var = v₀) && ldLitSat b l) = false := by
          rw [Bool.eq_false_iff]; intro ht'
          rcases List.any_eq_true.mp ht' with ⟨l, hl, hbad⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
          have := hns l hl hbad.1
          rw [this] at hbad; cases hbad.2
        simp only [hany, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, fun l hl => ⟨l, (List.mem_filter.mp hl).1, ldLitSub_refl l⟩⟩
      · exact ⟨p, Nat.le_refl _, hp_lt, c, hs_eq, Or.inr rfl⟩
  | univRed u₀ idx qc =>
      have hidx_inv := hinvP.2.1 u₀ idx qc hs_eq
      have hidx_lt : idx < p := hidx_inv.1
      have hidx_ih := ih_k idx hidx_lt
      have hidx_acc : idx < accP.length := ih_len ▸ hidx_lt
      have hidx_st : idx < st.length := Nat.lt_trans hidx_lt hp_st
      have hidx_steps : idx < steps.length := Nat.lt_trans hidx_lt hp_lt
      refine ⟨fun u' i' q' h => ?_, fun _ _ _ _ h => (nomatch h), ?_,
        fun _ h => (nomatch h), ?_, fun hsome => ?_⟩
      · injection h with hu' hi' hq'; subst hu' hi' hq'
        refine ⟨hidx_lt, ?_⟩
        dsimp only [stP, stepRestrictLDState]
        rw [hs_eq]; dsimp only
        rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some]
        cases (accP[idx]'hidx_acc).core <;> rfl
      · intro dP hdP
        dsimp only [stP, stepRestrictLDState] at hdP
        rw [hs_eq] at hdP; dsimp only at hdP
        rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some] at hdP
        cases hcore₀ : (accP[idx]'hidx_acc).core with
        | none => rw [hcore₀] at hdP; cases hdP
        | some d₀ =>
            rw [hcore₀] at hdP; injection hdP with hd_eq; subst hd_eq
            have hd₀_inv := hidx_ih.2.2.1 d₀ hcore₀
            obtain ⟨d₀_old, hd₀_old, happrox_old⟩ := hd₀_inv.2.2.2.2.2
            let prevClP := (steps.take p).map LDStep.clause
            have hget_c : prevClP[idx]? = some (steps[idx]'hidx_steps).clause := by
              dsimp only [prevClP]
              rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt,
                List.getElem?_eq_getElem hidx_steps]; rfl
            have hvP_u : lquPlusStepValid Φ prevClP (.univRed u₀ idx qc) = true := by
              simpa [prevClP, ← hs_eq] using hvP
            simp only [lquPlusStepValid, hget_c, Bool.and_eq_true, decide_eq_true_eq] at hvP_u
            have hcl_eq : (LDStep.univRed u₀ idx qc).clause =
                (steps[idx]'hidx_steps).clause.filter (fun l => l.var != u₀) := hvP_u.2
            have hdK_old : (st[p]'hp_st).core = some (d₀_old.filter fun l =>
                !(isUnivVar Φ.qprefix l.var &&
                  decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))) := by
              simpa [hd₀_old] using hidx_inv.2.2.2
            refine ⟨fun l hl => hd₀_inv.1 l (List.mem_filter.mp hl).1, fun l hl => ?_,
              fun l hl hlev => hd₀_inv.2.2.1 l (List.mem_filter.mp hl).1 hlev,
              List.Nodup.sublist (_root_.List.Sublist.map _ List.filter_sublist)
                hd₀_inv.2.2.2.1,
              fun l hl hex => hd₀_inv.2.2.2.2.1 l (List.mem_filter.mp hl).1 hex,
              ⟨_, hdK_old, fun l hl => ?_⟩⟩
            · obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
              obtain ⟨l', hl'c, hll'⟩ := hd₀_inv.2.1 l hl₀
              rw [hcl_eq]
              have hneq : l'.var ≠ u₀ := fun heq => by
                have hlv : l.var = u₀ := hll'.1.trans heq
                rw [hlv] at hkeep; simp [hidx_inv.2.1] at hkeep
              exact ⟨l', List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hneq⟩, hll'⟩
            · obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
              obtain ⟨l', hl'o, hll'⟩ := happrox_old l hl₀
              exact ⟨l', List.mem_filter.mpr ⟨hl'o, by simpa [hll'.1] using hkeep⟩, hll'⟩
      · intro hpm dK hdK hns
        have hcore_eq := hidx_inv.2.2.2
        rw [hdK] at hcore_eq
        cases hcore₀ : (st[idx]'hidx_st).core with
        | none => rw [hcore₀] at hcore_eq; cases hcore_eq
        | some d₀ =>
            rw [hcore₀, Option.map_some] at hcore_eq
            injection hcore_eq with hd₀_eq
            have hno₀ : noSatAt v₀ b d₀ := by
              by_cases hle_u₀ : levelOf Φ.qprefix u₀ ≤ t
              · by_cases hpeq : p = m
                · subst hpeq
                  exact huniv_m u₀ idx qc hs_eq hle_u₀ (st[idx]'hidx_st) d₀
                    (List.getElem?_eq_getElem hidx_st) hcore₀
                · exfalso
                  have hplt : p < m := Nat.lt_of_le_of_ne hpm hpeq
                  have hne_nil := hmin p hplt (st[p]'hp_st) (List.getElem?_eq_getElem hp_st)
                  have hdK_nil : dK = [] := by
                    rw [hd₀_eq]
                    cases hf : d₀.filter (fun l => !(isUnivVar Φ.qprefix l.var &&
                        decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var))) with
                    | nil => rfl
                    | cons x _ =>
                        exfalso
                        have hx_in : x ∈ d₀.filter _ := hf ▸ List.mem_cons_self
                        obtain ⟨hx₀, hx_keep⟩ := List.mem_filter.mp hx_in
                        have hd₀_inv := (hst_k idx hidx_steps).2.2.2.1 d₀ hcore₀
                        have hge_t := hd₀_inv.1 x hx₀
                        obtain ⟨l', hl'c, hxx'⟩ := hd₀_inv.2.1 x hx₀
                        by_cases hex_x : isExistVar Φ.qprefix x.var = true
                        · have hl'ex : isExistVar Φ.qprefix l'.var = true := hxx'.1 ▸ hex_x
                          have hlt_u₀ : levelOf Φ.qprefix l'.var < levelOf Φ.qprefix u₀ := by
                            let prevClP := (steps.take p).map LDStep.clause
                            have hgc : prevClP[idx]? =
                                some (steps[idx]'hidx_steps).clause := by
                              dsimp only [prevClP]
                              rw [List.getElem?_map, List.getElem?_take_of_lt hidx_lt,
                                List.getElem?_eq_getElem hidx_steps]; rfl
                            have hvP_u : lquPlusStepValid Φ prevClP (.univRed u₀ idx qc) = true := by
                              simpa [prevClP, ← hs_eq] using hvP
                            simp only [lquPlusStepValid, hgc, Bool.and_eq_true,
                              decide_eq_true_eq] at hvP_u
                            have h1 := (List.all_eq_true.mp hvP_u.1.2) l' hl'c
                            simp only [hl'ex, Bool.not_true, Bool.false_or,
                              decide_eq_true_eq] at h1
                            exact h1
                          rw [← hxx'.1] at hlt_u₀; omega
                        · have hx_mem : x.var ∈ prefixVars Φ.qprefix :=
                            hxx'.1 ▸ (hst_k idx hidx_steps).1.2.2 l' hl'c
                          have hu_x : isUnivVar Φ.qprefix x.var = true := by
                            obtain ⟨q, hq⟩ :=
                              Option.isSome_iff_exists.mp (quantOf_isSome_iff_mem_vars.mpr hx_mem)
                            cases q with
                            | exist => exact absurd (by simp [isExistVar, hq]) hex_x
                            | univ => simp [isUnivVar, hq]
                          have hlt_u₀ : levelOf Φ.qprefix x.var < levelOf Φ.qprefix u₀ := by
                            simp [hu_x] at hx_keep; exact hx_keep
                          omega
                  exact hne_nil (hdK ▸ congrArg some hdK_nil)
              · intro l hl hlv
                have hkeep : !(isUnivVar Φ.qprefix l.var &&
                    decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)) = true := by
                  have hnotle : ¬(levelOf Φ.qprefix u₀ ≤ t) := by omega
                  simp [hlv, hlev_v₀, hnotle]
                have hl_f : l ∈ d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
                    decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) :=
                  List.mem_filter.mpr ⟨hl, by simpa only [Bool.decide_coe] using hkeep⟩
                exact hns l (by rw [hd₀_eq]; exact hl_f) hlv
            obtain ⟨d₀', hd₀', ha₀'⟩ :=
              hidx_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hidx_lt) hpm) d₀ hcore₀ hno₀
            dsimp only [stP, stepRestrictLDState]
            rw [hs_eq]; dsimp only
            rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some, hd₀']
            refine ⟨_, rfl, fun l hl => ?_⟩
            obtain ⟨hl₀, hkeep⟩ := List.mem_filter.mp hl
            obtain ⟨l', hl'd₀, hll'⟩ := ha₀' l hl₀
            have hkeep' : !(isUnivVar Φ.qprefix l'.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var)) = true := by
              simpa only [Bool.decide_coe, ← hll'.1] using hkeep
            refine ⟨l', ?_, hll'⟩
            rw [hd₀_eq]
            exact List.mem_filter.mpr ⟨hl'd₀, by simpa only [Bool.decide_coe] using hkeep'⟩
      · dsimp only [stP, stepRestrictLDState] at hsome
        rw [hs_eq] at hsome; dsimp only at hsome
        rw [List.getElem?_eq_getElem hidx_acc, Option.bind_some] at hsome
        cases hcore₀ : (accP[idx]'hidx_acc).core with
        | none => rw [hcore₀] at hsome; simp at hsome
        | some d₀ =>
            have hidx_take : idx < (steps.take p).length := by
              rw [List.length_take]; exact Nat.lt_min.mpr ⟨hidx_lt, hidx_steps⟩
            obtain ⟨j, hji, hj1, _, c, hjc, hjs⟩ :=
              ih_ax idx hidx_take hidx_acc (by rw [hcore₀]; rfl)
            have hj_p : j < p := Nat.lt_of_le_of_lt hji hidx_lt
            rw [List.getElem_take] at hjc
            exact ⟨j, Nat.le_of_lt hj_p, Nat.lt_trans hj_p hp_lt, c, hjc, Or.inl ⟨hj_p, hjs⟩⟩
  | ldResolve piv iL iR qc =>
      have hres_inv := hinvP.2.2.1 piv iL iR qc hs_eq
      obtain ⟨hiL_lt, hiR_lt, hpivMem, hnone_old, hlockF_old, hlockT_old⟩ := hres_inv
      have hiL_ih := ih_k iL hiL_lt
      have hiR_ih := ih_k iR hiR_lt
      have hiL_acc : iL < accP.length := ih_len ▸ hiL_lt
      have hiR_acc : iR < accP.length := ih_len ▸ hiR_lt
      have hiL_steps : iL < steps.length := Nat.lt_trans hiL_lt hp_lt
      have hiR_steps : iR < steps.length := Nat.lt_trans hiR_lt hp_lt
      let prevClP := (steps.take p).map LDStep.clause
      have hgL : prevClP[iL]? = some (steps[iL]'hiL_steps).clause := by
        dsimp only [prevClP]
        rw [List.getElem?_map, List.getElem?_take_of_lt hiL_lt,
          List.getElem?_eq_getElem hiL_steps]; rfl
      have hgR : prevClP[iR]? = some (steps[iR]'hiR_steps).clause := by
        dsimp only [prevClP]
        rw [List.getElem?_map, List.getElem?_take_of_lt hiR_lt,
          List.getElem?_eq_getElem hiR_steps]; rfl
      have hval_res : lquPlusStepValid Φ prevClP (.ldResolve piv iL iR qc) = true := by
        simpa [prevClP, ← hs_eq] using hvP
      dsimp only [lquPlusStepValid] at hval_res
      rw [hgL, hgR] at hval_res
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval_res
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hLonly⟩, hRonly⟩, hcompat⟩, hcl_eq⟩ := hval_res
      have hlock_specs :
          (stP.core.isSome = true → stP.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
            ∃ dL dR, (accP[iL]'hiL_acc).core = some dL ∧
              (accP[iR]'hiR_acc).core = some dR ∧
              ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
              stP.core = some (ldMergeClauses dL dR piv)) ∧
          (stP.lock = some false → stP.core = (accP[iL]'hiL_acc).core) ∧
          (stP.lock = some true → stP.core = (accP[iR]'hiR_acc).core) := by
        dsimp only [stP, stepRestrictLDState]
        rw [hs_eq]
        cases hprev_core : (st[p]'hp_st).core with
        | none =>
            exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
        | some dPrev =>
            have hprev_some : (st[p]'hp_st).core.isSome = true := by rw [hprev_core]; rfl
            cases hprev_lk : (st[p]'hp_st).lock with
            | some dir =>
                cases dir with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte,
                      List.getElem?_eq_getElem hiL_acc, Option.bind_some]
                    cases hL' : (accP[iL]'hiL_acc).core with
                    | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    | some dL => exact ⟨fun _ h => by { cases h }, fun _ => rfl, fun h => by { cases h }⟩
                | true =>
                    simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some]
                    cases hR' : (accP[iR]'hiR_acc).core with
                    | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    | some dR => exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => rfl⟩
            | none =>
                have hpiv_ge_t := (hnone_old hprev_some hprev_lk).1
                by_cases hpiv_v₀ : piv = v₀
                · simp only [hpiv_v₀, ↓reduceIte]
                  cases hb : b with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte,
                        List.getElem?_eq_getElem hiL_acc, Option.bind_some]
                      cases hL' : (accP[iL]'hiL_acc).core with
                      | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                      | some dL => exact ⟨fun _ h => by { cases h }, fun _ => rfl, fun h => by { cases h }⟩
                  | true =>
                      simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some]
                      cases hR' : (accP[iR]'hiR_acc).core with
                      | none => exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                      | some dR => exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => rfl⟩
                · have hpiv_ne_t : levelOf Φ.qprefix piv ≠ t := fun heq =>
                    hpiv_v₀ (levelOf_inj_of_nodup Φ.wf_prefix hpivMem hv₀_mem
                      (heq.trans hlev_v₀.symm))
                  have hpiv_gt : t + 1 ≤ levelOf Φ.qprefix piv := by omega
                  simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                    List.getElem?_eq_getElem hiR_acc, Option.bind_some]
                  cases hL' : (accP[iL]'hiL_acc).core <;> cases hR' : (accP[iR]'hiR_acc).core
                  · exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                  · next dR =>
                    by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                    · simp only [decide_eq_true hneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    · simp only [decide_eq_false hneg, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => trivial⟩
                  · next dL =>
                    by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                    · simp only [decide_eq_true hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨fun h _ => by { cases h }, fun h => by { cases h }, fun h => by { cases h }⟩
                    · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun _ => trivial, fun h => by { cases h }⟩
                  · next dL dR =>
                    by_cases hpos : (⟨piv, .pos⟩ ∈ dL)
                    · by_cases hneg : (⟨piv, .neg⟩ ∈ dR)
                      · simp only [decide_eq_true hpos, decide_eq_true hneg,
                          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨fun _ _ => ⟨hpiv_gt, dL, dR, rfl, rfl, hpos, hneg, rfl⟩,
                          fun h => by { cases h }, fun h => by { cases h }⟩
                      · simp only [decide_eq_true hpos, decide_eq_false hneg,
                          Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
                        exact ⟨fun _ h => by { cases h }, fun h => by { cases h }, fun _ => trivial⟩
                    · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte]
                      exact ⟨fun _ h => by { cases h }, fun _ => trivial, fun h => by { cases h }⟩
      have hcL_no_piv_diff : ∀ l ∈ (steps[iL]'hiL_steps).clause, l.var = piv → l.pol = .pos :=
        fun l hl hv => by
          have h1 := (List.all_eq_true.mp hLonly) l hl
          simp only [hv, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1; exact h1
      have hcR_no_piv_diff : ∀ l ∈ (steps[iR]'hiR_steps).clause, l.var = piv → l.pol = .neg :=
        fun l hl hv => by
          have h1 := (List.all_eq_true.mp hRonly) l hl
          simp only [hv, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1; exact h1
      have hcompat_core : ∀ l ∈ (steps[iL]'hiL_steps).clause,
          ∀ r ∈ (steps[iR]'hiR_steps).clause,
          l.var = r.var → l.var ≠ piv →
          (isExistVar Φ.qprefix l.var = true ∨ levelOf Φ.qprefix l.var < levelOf Φ.qprefix piv) →
          l.pol ≠ .star ∧ r.pol ≠ .star ∧ l.pol = r.pol := by
        intro l hl r hr hveq hnpiv hcond
        dsimp only [ldResolveCompat] at hcompat
        rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
        have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 l hl) r hr
        have h1 : (l.var != r.var) = false := by rw [hveq, bne_self_eq_false]
        have h2 : (l.var == piv) = false := beq_false_of_ne hnpiv
        rw [h1, h2] at hcc
        simp only [Bool.false_eq_true, ↓reduceIte] at hcc
        rcases hcond with hex | hlt
        · simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
          exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
        · by_cases hex' : isExistVar Φ.qprefix l.var = true
          · simp only [hex', ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
            exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
          · simp only [Bool.eq_false_of_ne_true hex', Bool.false_eq_true, ↓reduceIte] at hcc
            simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
            exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
      have hdP_core : ∀ dP, stP.core = some dP →
          (∀ l ∈ dP, t + 1 ≤ levelOf Φ.qprefix l.var) ∧
          ldClauseApprox dP (LDStep.ldResolve piv iL iR qc).clause ∧
          (∀ l ∈ dP, levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
          (dP.map LDLit.var).Nodup ∧
          (∀ l ∈ dP, isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
          (∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK) := by
        intro dP hdP
        have hP_some : stP.core.isSome = true := by rw [hdP]; rfl
        have hprev_some : (st[p]'hp_st).core.isSome = true := by
          cases hpc : (st[p]'hp_st).core with
          | none => dsimp only [stP, stepRestrictLDState] at hdP; rw [hs_eq, hpc] at hdP; cases hdP
          | some _ => rfl
        obtain ⟨dPrev, hprev_core⟩ := Option.isSome_iff_exists.mp hprev_some
        cases hlk : stP.lock with
        | some dir =>
            cases dir with
            | false =>
                have hcore_L := (hlock_specs.2.1 hlk).symm.trans hdP
                have hdL_inv := hiL_ih.2.2.1 dP hcore_L
                obtain ⟨dL_old, hdL_old, happrox_dL⟩ := hdL_inv.2.2.2.2.2
                have hdK_approx : ∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK := by
                  dsimp only [stP, stepRestrictLDState] at hlk
                  rw [hs_eq, hprev_core] at hlk
                  cases hprev_lk : (st[p]'hp_st).lock with
                  | some dir0 =>
                      have hdir0 : dir0 = false := by
                        rw [hprev_lk] at hlk
                        cases dir0 with
                        | false => rfl
                        | true =>
                            exfalso; simp only [↓reduceIte] at hlk
                            cases hR'' : ((accP[iR]?.bind LDStepState.core)) <;> simp [hR''] at hlk
                      subst hdir0
                      have hst_p := hlockF_old hprev_lk
                      rw [hdL_old] at hst_p
                      exact ⟨dL_old, hst_p, happrox_dL⟩
                  | none =>
                      obtain ⟨_, dL0, dR0, hdL0, _, _, _, hdK0⟩ :=
                        hnone_old hprev_some hprev_lk
                      rw [hdL0] at hdL_old; injection hdL_old with hdL_eq
                      rcases hdL_eq with rfl
                      refine ⟨ldMergeClauses dL0 dR0 piv, hdK0, fun l hl => ?_⟩
                      obtain ⟨l', hl'0, hll'⟩ := happrox_dL l hl
                      have hnpiv : l'.var ≠ piv := by
                        intro hlv
                        by_cases hpiv_v₀ : piv = v₀
                        · have := hdL_inv.1 l hl
                          have hlv' : l.var = v₀ := hll'.1.trans (hlv.trans hpiv_v₀)
                          rw [hlv', hlev_v₀] at this; omega
                        · dsimp only [stP, stepRestrictLDState] at hdP
                          rw [hprev_lk] at hlk
                          rw [hs_eq, hprev_core, hprev_lk] at hdP
                          simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                            List.getElem?_eq_getElem hiR_acc, Option.bind_some] at hlk hdP
                          have hnot_pos : ⟨piv, .pos⟩ ∉ dP := by
                            cases hL'' : (accP[iL]'hiL_acc).core with
                            | none => rw [hL''] at hcore_L; cases hcore_L
                            | some dL' =>
                                rw [hL''] at hcore_L; injection hcore_L with hdeq
                                rcases hdeq.symm with rfl
                                by_cases hpos' : (⟨piv, .pos⟩ ∈ dP)
                                · exfalso
                                  cases hR'' : (accP[iR]'hiR_acc).core with
                                  | none => simp [hL'', hR'', decide_eq_true hpos'] at hlk
                                  | some dR' =>
                                      by_cases hneg' : (⟨piv, .neg⟩ ∈ dR') <;>
                                        simp [hL'', hR'', decide_eq_true hpos', hneg'] at hlk
                                · exact hpos'
                          obtain ⟨cl', hcl', hsl'⟩ := hdL_inv.2.1 l hl
                          have hc_pos := hcL_no_piv_diff cl' hcl' (by rw [← hsl'.1, hll'.1, hlv])
                          have hl_pos : l.pol = .pos :=
                            hsl'.2.elim (fun h => h.trans hc_pos)
                              (fun hstar => by rw [hc_pos] at hstar; cases hstar)
                          have hreq : l = ⟨piv, .pos⟩ := by
                            cases l; dsimp at hll' hlv hl_pos; subst hl_pos
                            exact congrArg (fun v => LDLit.mk v .pos) (hll'.1.trans hlv)
                          exact hnot_pos (hreq ▸ hl)
                      have hmem_f : l' ∈ dL0.filter (fun l => l.var != piv) ++
                          dR0.filter (fun l => l.var != piv) :=
                        List.mem_append_left _ (List.mem_filter.mpr ⟨hl'0, bne_iff_ne.mpr hnpiv⟩)
                      obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_f
                      exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
                obtain ⟨dK, hdK, happrox_dK⟩ := hdK_approx
                have happrox_cP :=
                  hs_eq ▸ ldClauseApprox_trans happrox_dK (hinvP.2.2.2.1 dK hdK).2.1
                exact ⟨hdL_inv.1, happrox_cP, hdL_inv.2.2.1, hdL_inv.2.2.2.1,
                  hdL_inv.2.2.2.2.1, ⟨dK, hdK, happrox_dK⟩⟩
            | true =>
                have hcore_R := (hlock_specs.2.2 hlk).symm.trans hdP
                have hdR_inv := hiR_ih.2.2.1 dP hcore_R
                obtain ⟨dR_old, hdR_old, happrox_dR⟩ := hdR_inv.2.2.2.2.2
                have hdK_approx : ∃ dK, (st[p]'hp_st).core = some dK ∧ ldClauseApprox dP dK := by
                  dsimp only [stP, stepRestrictLDState] at hlk
                  rw [hs_eq, hprev_core] at hlk
                  cases hprev_lk : (st[p]'hp_st).lock with
                  | some dir0 =>
                      have hdir0 : dir0 = true := by
                        rw [hprev_lk] at hlk
                        cases dir0 with
                        | false =>
                            exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hlk
                            cases hL'' : ((accP[iL]?.bind LDStepState.core)) <;> simp [hL''] at hlk
                        | true => rfl
                      subst hdir0
                      have hst_p := hlockT_old hprev_lk
                      rw [hdR_old] at hst_p
                      exact ⟨dR_old, hst_p, happrox_dR⟩
                  | none =>
                      obtain ⟨_, dL0, dR0, _, hdR0, _, _, hdK0⟩ :=
                        hnone_old hprev_some hprev_lk
                      rw [hdR0] at hdR_old; injection hdR_old with hdR_eq
                      rcases hdR_eq with rfl
                      refine ⟨ldMergeClauses dL0 dR0 piv, hdK0, fun l hl => ?_⟩
                      obtain ⟨l', hl'0, hll'⟩ := happrox_dR l hl
                      have hnpiv : l'.var ≠ piv := by
                        intro hlv
                        by_cases hpiv_v₀ : piv = v₀
                        · have := hdR_inv.1 l hl
                          have hlv' : l.var = v₀ := hll'.1.trans (hlv.trans hpiv_v₀)
                          rw [hlv', hlev_v₀] at this; omega
                        · dsimp only [stP, stepRestrictLDState] at hdP
                          rw [hprev_lk] at hlk
                          rw [hs_eq, hprev_core, hprev_lk] at hdP
                          simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                            List.getElem?_eq_getElem hiR_acc, Option.bind_some] at hlk hdP
                          have hnot_neg : ⟨piv, .neg⟩ ∉ dP := by
                            cases hR'' : (accP[iR]'hiR_acc).core with
                            | none => rw [hR''] at hcore_R; cases hcore_R
                            | some dR' =>
                                rw [hR''] at hcore_R; injection hcore_R with hdeq
                                rcases hdeq.symm with rfl
                                by_cases hneg' : (⟨piv, .neg⟩ ∈ dP)
                                · exfalso
                                  cases hL'' : (accP[iL]'hiL_acc).core with
                                  | none => simp [hL'', hR'', decide_eq_true hneg'] at hlk
                                  | some dL' =>
                                      by_cases hpos' : (⟨piv, .pos⟩ ∈ dL') <;>
                                        simp [hL'', hR'', decide_eq_true hneg', hpos'] at hlk
                                · exact hneg'
                          obtain ⟨cr', hcr', hsr'⟩ := hdR_inv.2.1 l hl
                          have hc_neg := hcR_no_piv_diff cr' hcr' (by rw [← hsr'.1, hll'.1, hlv])
                          have hl_neg : l.pol = .neg :=
                            hsr'.2.elim (fun h => h.trans hc_neg)
                              (fun hstar => by rw [hc_neg] at hstar; cases hstar)
                          have hreq : l = ⟨piv, .neg⟩ := by
                            cases l; dsimp at hll' hlv hl_neg; subst hl_neg
                            exact congrArg (fun v => LDLit.mk v .neg) (hll'.1.trans hlv)
                          exact hnot_neg (hreq ▸ hl)
                      have hmem_f : l' ∈ dL0.filter (fun l => l.var != piv) ++
                          dR0.filter (fun l => l.var != piv) :=
                        List.mem_append_right _ (List.mem_filter.mpr ⟨hl'0, bne_iff_ne.mpr hnpiv⟩)
                      obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_f
                      exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
                obtain ⟨dK, hdK, happrox_dK⟩ := hdK_approx
                have happrox_cP :=
                  hs_eq ▸ ldClauseApprox_trans happrox_dK (hinvP.2.2.2.1 dK hdK).2.1
                exact ⟨hdR_inv.1, happrox_cP, hdR_inv.2.2.1, hdR_inv.2.2.2.1,
                  hdR_inv.2.2.2.2.1, ⟨dK, hdK, happrox_dK⟩⟩
        | none =>
            obtain ⟨hpiv_gt, dL, dR, hL', hR', _, _, hdP_eq⟩ := hlock_specs.1 hP_some hlk
            rw [hdP_eq] at hdP; injection hdP with hd_eq; subst hd_eq
            have hdL_inv := hiL_ih.2.2.1 dL hL'
            have hdR_inv := hiR_ih.2.2.1 dR hR'
            obtain ⟨dL_old, hdL_old, happrox_dL⟩ := hdL_inv.2.2.2.2.2
            obtain ⟨dR_old, hdR_old, happrox_dR⟩ := hdR_inv.2.2.2.2.2
            have hprev_lk : (st[p]'hp_st).lock = none := by
              cases hpl : (st[p]'hp_st).lock with
              | none => rfl
              | some dir0 =>
                  exfalso
                  dsimp only [stP, stepRestrictLDState] at hlk hP_some
                  rw [hs_eq, hprev_core, hpl] at hlk hP_some
                  cases dir0 with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte,
                        List.getElem?_eq_getElem hiL_acc, Option.bind_some] at hlk hP_some
                      cases hL'' : (accP[iL]'hiL_acc).core with
                      | none => rw [hL''] at hP_some; simp at hP_some
                      | some _ => rw [hL''] at hlk; cases hlk
                  | true =>
                      simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc,
                        Option.bind_some] at hlk hP_some
                      cases hR'' : (accP[iR]'hiR_acc).core with
                      | none => rw [hR''] at hP_some; simp at hP_some
                      | some _ => rw [hR''] at hlk; cases hlk
            obtain ⟨_, dL0, dR0, hdL0, hdR0, _, _, hdK0⟩ := hnone_old hprev_some hprev_lk
            rw [hdL0] at hdL_old; injection hdL_old with hL0; rcases hL0 with rfl
            rw [hdR0] at hdR_old; injection hdR_old with hR0; rcases hR0 with rfl
            have happrox_dK : ldClauseApprox (ldMergeClauses dL dR piv)
                (ldMergeClauses dL0 dR0 piv) := by
              intro l hl
              by_cases hstar : l.pol = .star
              · rcases ((normLDClause_spec _).2.2 l hl).2.2 hstar with
                    ⟨a, ha, hav, hastar⟩ | ⟨a, ha, b₀, hb₀, hav, hbv, hab_ne⟩
                · rcases List.mem_append.mp ha with haL | haR
                  · obtain ⟨aL, hne⟩ := List.mem_filter.mp haL
                    obtain ⟨l', hl'0, hll'⟩ := happrox_dL a aL
                    have hls : l'.pol = .star := hll'.2.elim (fun h => h ▸ hastar) id
                    have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                        dR0.filter (fun x => x.var != piv) :=
                      List.mem_append_left _ (List.mem_filter.mpr
                        ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                    obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                    have hzs : z.pol = .star := hlz.2.elim (fun h => h ▸ hls) id
                    exact ⟨z, hz, hav.symm.trans (hll'.1.trans hlz.1), Or.inr hzs⟩
                  · obtain ⟨aR, hne⟩ := List.mem_filter.mp haR
                    obtain ⟨l', hl'0, hll'⟩ := happrox_dR a aR
                    have hls : l'.pol = .star := hll'.2.elim (fun h => h ▸ hastar) id
                    have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                        dR0.filter (fun x => x.var != piv) :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                    obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                    have hzs : z.pol = .star := hlz.2.elim (fun h => h ▸ hls) id
                    exact ⟨z, hz, hav.symm.trans (hll'.1.trans hlz.1), Or.inr hzs⟩
                · have hmap : ∀ (x y : LDLit),
                      x ∈ dL.filter (·.var != piv) → y ∈ dR.filter (·.var != piv) →
                      x.var = l.var → y.var = l.var → x.pol ≠ y.pol →
                      ∃ z ∈ ldMergeClauses dL0 dR0 piv, ldLitSub l z := by
                    intro x y hx hy hxv hyv hxy_ne
                    obtain ⟨hxL, hxn⟩ := List.mem_filter.mp hx
                    obtain ⟨hyR, hyn⟩ := List.mem_filter.mp hy
                    obtain ⟨x₀, hx₀, hxx₀⟩ := happrox_dL x hxL
                    obtain ⟨y₀, hy₀, hyy₀⟩ := happrox_dR y hyR
                    have hmem_x₀ : x₀ ∈ dL0.filter (fun z => z.var != piv) ++
                        dR0.filter (fun z => z.var != piv) :=
                      List.mem_append_left _ (List.mem_filter.mpr
                        ⟨hx₀, bne_iff_ne.mpr (hxx₀.1 ▸ bne_iff_ne.mp hxn)⟩)
                    have hmem_y₀ : y₀ ∈ dL0.filter (fun z => z.var != piv) ++
                        dR0.filter (fun z => z.var != piv) :=
                      List.mem_append_right _ (List.mem_filter.mpr
                        ⟨hy₀, bne_iff_ne.mpr (hyy₀.1 ▸ bne_iff_ne.mp hyn)⟩)
                    obtain ⟨z₁, hz₁, hxz⟩ := (normLDClause_spec _).2.1 x₀ hmem_x₀
                    obtain ⟨z₂, hz₂, hyz⟩ := (normLDClause_spec _).2.1 y₀ hmem_y₀
                    have hxz' := ldLitSub_trans hxx₀ hxz
                    have hyz' := ldLitSub_trans hyy₀ hyz
                    have hz_eq : z₁ = z₂ := eq_of_mem_ld_nodup (normLDClause_spec _).1 hz₁ hz₂
                      (hxz'.1.symm.trans (hxv.trans (hyv.symm.trans hyz'.1)))
                    subst hz_eq
                    have hzs : z₁.pol = .star := by
                      by_contra hns
                      exact hxy_ne ((hxz'.2.elim id (fun hs => absurd hs hns)).trans
                        (hyz'.2.elim id (fun hs => absurd hs hns)).symm)
                    exact ⟨z₁, hz₁, hxv.symm.trans hxz'.1, Or.inr hzs⟩
                  rcases List.mem_append.mp ha with haL | haR <;>
                    rcases List.mem_append.mp hb₀ with hbL | hbR
                  · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdL_inv.2.2.2.1
                      (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                      (hav.trans hbv.symm))) hab_ne
                  · exact hmap a b₀ haL hbR hav hbv hab_ne
                  · exact hmap b₀ a hbL haR hbv hav hab_ne.symm
                  · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdR_inv.2.2.2.1
                      (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                      (hav.trans hbv.symm))) hab_ne
              · obtain ⟨a, ha, rfl⟩ := ((normLDClause_spec _).2.2 l hl).2.1 hstar
                rcases List.mem_append.mp ha with haL | haR
                · obtain ⟨aL, hne⟩ := List.mem_filter.mp haL
                  obtain ⟨l', hl'0, hll'⟩ := happrox_dL a aL
                  have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                      dR0.filter (fun x => x.var != piv) :=
                    List.mem_append_left _ (List.mem_filter.mpr
                      ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                  obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                  exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
                · obtain ⟨aR, hne⟩ := List.mem_filter.mp haR
                  obtain ⟨l', hl'0, hll'⟩ := happrox_dR a aR
                  have hmem_l' : l' ∈ dL0.filter (fun x => x.var != piv) ++
                      dR0.filter (fun x => x.var != piv) :=
                    List.mem_append_right _ (List.mem_filter.mpr
                      ⟨hl'0, bne_iff_ne.mpr (hll'.1 ▸ bne_iff_ne.mp hne)⟩)
                  obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l' hmem_l'
                  exact ⟨z, hz, ldLitSub_trans hll' hlz⟩
            have happrox_cP : ldClauseApprox (ldMergeClauses dL dR piv)
                (LDStep.ldResolve piv iL iR qc).clause := by
              rw [← hs_eq]
              exact ldClauseApprox_trans happrox_dK (hinvP.2.2.2.1 _ hdK0).2.1
            refine ⟨fun l hl => ?_, happrox_cP, fun l hl hlev => ?_,
              (normLDClause_spec _).1, fun l hl hex => ?_, ⟨_, hdK0, happrox_dK⟩⟩
            · obtain ⟨a, ha, hav⟩ := ((normLDClause_spec _).2.2 l hl).1
              rcases List.mem_append.mp ha with haL | haR
              · exact hav ▸ hdL_inv.1 a (List.mem_filter.mp haL).1
              · exact hav ▸ hdR_inv.1 a (List.mem_filter.mp haR).1
            · by_contra hstar
              rcases ((normLDClause_spec _).2.2 l hl).2.2 hstar with
                  ⟨a, ha, hav, hastar⟩ | ⟨a, ha, b₀, hb₀, hav, hbv, hab_ne⟩
              · rcases List.mem_append.mp ha with haL | haR
                · exact hdL_inv.2.2.1 a (List.mem_filter.mp haL).1 (hav ▸ hlev) hastar
                · exact hdR_inv.2.2.1 a (List.mem_filter.mp haR).1 (hav ▸ hlev) hastar
              · have h_ne1 : ∀ (xL xR : LDLit),
                    xL ∈ dL.filter (·.var != piv) → xR ∈ dR.filter (·.var != piv) →
                    xL.var = l.var → xR.var = l.var → xL.pol ≠ xR.pol → False := by
                  intro xL xR hxL hxR hvL hvR hxne
                  obtain ⟨hxL', hxLn⟩ := List.mem_filter.mp hxL
                  obtain ⟨hxR', _⟩ := List.mem_filter.mp hxR
                  have hnpiv : l.var ≠ piv := hvL ▸ bne_iff_ne.mp hxLn
                  obtain ⟨cxL, hcxL, hsxL⟩ := hdL_inv.2.1 xL hxL'
                  obtain ⟨cxR, hcxR, hsxR⟩ := hdR_inv.2.1 xR hxR'
                  have hcond : isExistVar Φ.qprefix cxL.var = true ∨
                      levelOf Φ.qprefix cxL.var < levelOf Φ.qprefix piv := by
                    rw [← hsxL.1, hvL]
                    by_cases hex : isExistVar Φ.qprefix l.var = true
                    · exact Or.inl hex
                    · right
                      have hl_mem : l.var ∈ prefixVars Φ.qprefix := by
                        rw [← hvL, hsxL.1]; exact (hst_k iL hiL_steps).1.2.2 cxL hcxL
                      have hne_lev : levelOf Φ.qprefix l.var ≠ levelOf Φ.qprefix piv :=
                        fun heq => hnpiv (levelOf_inj_of_nodup Φ.wf_prefix hl_mem hpivMem heq)
                      omega
                  have hcc := hcompat_core cxL hcxL cxR hcxR
                    (by rw [← hsxL.1, ← hsxR.1, hvL, hvR]) (by rw [← hsxL.1, hvL]; exact hnpiv)
                    hcond
                  exact hxne ((hsxL.2.elim id (fun h => absurd h hcc.1)).trans
                    (hcc.2.2.trans (hsxR.2.elim id (fun h => absurd h hcc.2.1)).symm))
                rcases List.mem_append.mp ha with haL | haR <;>
                  rcases List.mem_append.mp hb₀ with hbL | hbR
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdL_inv.2.2.2.1
                    (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                    (hav.trans hbv.symm))) hab_ne
                · exact h_ne1 a b₀ haL hbR hav hbv hab_ne
                · exact h_ne1 b₀ a hbL haR hbv hav hab_ne.symm
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdR_inv.2.2.2.1
                    (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                    (hav.trans hbv.symm))) hab_ne
            · by_contra hstar
              rcases ((normLDClause_spec _).2.2 l hl).2.2 hstar with
                  ⟨a, ha, hav, hastar⟩ | ⟨a, ha, b₀, hb₀, hav, hbv, hab_ne⟩
              · rcases List.mem_append.mp ha with haL | haR
                · exact hdL_inv.2.2.2.2.1 a (List.mem_filter.mp haL).1 (hav ▸ hex) hastar
                · exact hdR_inv.2.2.2.2.1 a (List.mem_filter.mp haR).1 (hav ▸ hex) hastar
              · have h_neE : ∀ (xL xR : LDLit),
                    xL ∈ dL.filter (·.var != piv) → xR ∈ dR.filter (·.var != piv) →
                    xL.var = l.var → xR.var = l.var → xL.pol ≠ xR.pol → False := by
                  intro xL xR hxL hxR hvL hvR hxne
                  obtain ⟨hxL', hxLn⟩ := List.mem_filter.mp hxL
                  obtain ⟨hxR', _⟩ := List.mem_filter.mp hxR
                  have hnpiv : l.var ≠ piv := hvL ▸ bne_iff_ne.mp hxLn
                  obtain ⟨cxL, hcxL, hsxL⟩ := hdL_inv.2.1 xL hxL'
                  obtain ⟨cxR, hcxR, hsxR⟩ := hdR_inv.2.1 xR hxR'
                  have hcc := hcompat_core cxL hcxL cxR hcxR
                    (by rw [← hsxL.1, ← hsxR.1, hvL, hvR]) (by rw [← hsxL.1, hvL]; exact hnpiv)
                    (Or.inl (by rw [← hsxL.1, hvL]; exact hex))
                  exact hxne ((hsxL.2.elim id (fun h => absurd h hcc.1)).trans
                    (hcc.2.2.trans (hsxR.2.elim id (fun h => absurd h hcc.2.1)).symm))
                rcases List.mem_append.mp ha with haL | haR <;>
                  rcases List.mem_append.mp hb₀ with hbL | hbR
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdL_inv.2.2.2.1
                    (List.mem_filter.mp haL).1 (List.mem_filter.mp hbL).1
                    (hav.trans hbv.symm))) hab_ne
                · exact h_neE a b₀ haL hbR hav hbv hab_ne
                · exact h_neE b₀ a hbL haR hbv hav hab_ne.symm
                · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hdR_inv.2.2.2.1
                    (List.mem_filter.mp haR).1 (List.mem_filter.mp hbR).1
                    (hav.trans hbv.symm))) hab_ne
      refine ⟨fun _ _ _ h => (nomatch h), fun p' l' r' q' h => ?_, hdP_core,
        fun _ h => (nomatch h), ?_, fun hsome => ?_⟩
      · injection h with hp' hl' hr' hq'; subst hp' hl' hr' hq'
        exact ⟨hiL_lt, hiR_lt, hlock_specs⟩
      · intro hpm dK hdK hns
        have hprev_some : (st[p]'hp_st).core.isSome = true := by rw [hdK]; rfl
        have hres_one : ∀ (dP : LDClause), stP.core = some dP →
            ∃ dP', stP.core = some dP' ∧ ldClauseApprox dP' dK := by
          intro dP hdP
          obtain ⟨dK₁, hdK₁, happrox⟩ := (hdP_core dP hdP).2.2.2.2.2
          rw [hdK] at hdK₁; injection hdK₁ with heq; subst heq
          exact ⟨dP, hdP, happrox⟩
        cases hprev_lk : (st[p]'hp_st).lock with
        | some dir =>
            cases dir with
            | false =>
                have hdL := (hlockF_old hprev_lk).symm.trans hdK
                obtain ⟨dL', hdL', _⟩ :=
                  hiL_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiL_lt) hpm) dK hdL hns
                have hstP_core : stP.core = some dL' := by
                  dsimp only [stP, stepRestrictLDState]
                  rw [hs_eq, hdK, hprev_lk]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                    Option.bind_some, hdL']
                exact hres_one dL' hstP_core
            | true =>
                have hdR := (hlockT_old hprev_lk).symm.trans hdK
                obtain ⟨dR', hdR', _⟩ :=
                  hiR_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiR_lt) hpm) dK hdR hns
                have hstP_core : stP.core = some dR' := by
                  dsimp only [stP, stepRestrictLDState]
                  rw [hs_eq, hdK, hprev_lk]
                  simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some, hdR']
                exact hres_one dR' hstP_core
        | none =>
            obtain ⟨_, dL, dR, hdL, hdR, hpos, hneg, hdK_eq⟩ := hnone_old hprev_some hprev_lk
            rw [hdK] at hdK_eq; injection hdK_eq with hdK_eq'; subst hdK_eq'
            by_cases hpiv_v₀ : piv = v₀
            · cases hb : b with
              | false =>
                  have hnoL : noSatAt v₀ false dL := fun l hl hlv => by
                    have hndL := ((hst_k iL hiL_steps).2.2.2.1 dL hdL).2.2.2.1
                    rw [eq_of_mem_ld_nodup hndL hl hpos (hlv.trans hpiv_v₀.symm)]; rfl
                  obtain ⟨dL', hdL', _⟩ :=
                    hiL_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiL_lt) hpm) dL hdL (hb ▸ hnoL)
                  have hstP_core : stP.core = some dL' := by
                    dsimp only [stP, stepRestrictLDState]
                    rw [hs_eq, hdK, hprev_lk, hpiv_v₀, hb]
                    simp only [↓reduceIte, Bool.false_eq_true, List.getElem?_eq_getElem hiL_acc,
                      Option.bind_some, hdL']
                  exact hres_one dL' hstP_core
              | true =>
                  have hnoR : noSatAt v₀ true dR := fun l hl hlv => by
                    have hndR := ((hst_k iR hiR_steps).2.2.2.1 dR hdR).2.2.2.1
                    rw [eq_of_mem_ld_nodup hndR hl hneg (hlv.trans hpiv_v₀.symm)]; rfl
                  obtain ⟨dR', hdR', _⟩ :=
                    hiR_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiR_lt) hpm) dR hdR (hb ▸ hnoR)
                  have hstP_core : stP.core = some dR' := by
                    dsimp only [stP, stepRestrictLDState]
                    rw [hs_eq, hdK, hprev_lk, hpiv_v₀, hb]
                    simp only [↓reduceIte, List.getElem?_eq_getElem hiR_acc, Option.bind_some, hdR']
                  exact hres_one dR' hstP_core
            · have hdk_ns := (hinvP.2.2.2.1 (ldMergeClauses dL dR piv) hdK).2.2.1
              have noSat_side : ∀ (dSide : LDClause),
                  (∀ x ∈ dSide.filter (fun z => z.var != piv),
                    x ∈ dL.filter (fun z => z.var != piv) ++
                      dR.filter (fun z => z.var != piv)) →
                  noSatAt v₀ b dSide := fun dSide hmem_sub l hl hlv => by
                by_contra hsat
                have hmem_f : l ∈ dL.filter (·.var != piv) ++ dR.filter (·.var != piv) :=
                  hmem_sub l (List.mem_filter.mpr
                    ⟨hl, bne_iff_ne.mpr (fun heq => hpiv_v₀ (heq.symm.trans hlv))⟩)
                obtain ⟨z, hz, hlz⟩ := (normLDClause_spec _).2.1 l hmem_f
                have hz_ns : z.pol ≠ .star := hdk_ns z hz (by rw [← hlz.1, hlv, hlev_v₀])
                have hz_eq : z = l := by
                  rcases z with ⟨vz, pz⟩; rcases l with ⟨vl, pl⟩
                  obtain ⟨hveq, hp⟩ := hlz
                  dsimp only at hveq hp; subst hveq
                  rcases hp with rfl | hbad
                  · rfl
                  · exact absurd hbad hz_ns
                exact hsat (hz_eq ▸ hns z hz (hlz.1.symm.trans hlv))
              have hnoL := noSat_side dL (fun _ hx => List.mem_append_left _ hx)
              have hnoR := noSat_side dR (fun _ hx => List.mem_append_right _ hx)
              obtain ⟨dL', hdL', _⟩ :=
                hiL_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiL_lt) hpm) dL hdL hnoL
              obtain ⟨dR', hdR', _⟩ :=
                hiR_ih.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hiR_lt) hpm) dR hdR hnoR
              have hsome_core : stP.core.isSome = true := by
                dsimp only [stP, stepRestrictLDState]
                rw [hs_eq, hdK, hprev_lk]
                simp only [hpiv_v₀, ↓reduceIte, List.getElem?_eq_getElem hiL_acc,
                  List.getElem?_eq_getElem hiR_acc, Option.bind_some, hdL', hdR']
                split <;> (try split) <;> simp
              obtain ⟨dP, hdP⟩ := Option.isSome_iff_exists.mp hsome_core
              exact hres_one dP hdP
      · have hax_par : ∀ {idx : Nat} (hi_lt : idx < p) (hi_acc : idx < accP.length)
            (hnon : (accP[idx]'hi_acc).core ≠ none),
            ∃ (j : Nat) (_hj : j ≤ p) (hj' : j < steps.length) (c : QClause),
              steps[j]'hj' = .axiomClause c ∧
              ((∃ (hj_p : j < p), (accP[j]'(ih_len ▸ hj_p)).core.isSome = true) ∨ j = p) := by
          intro idx hi_lt hi_acc hnon
          have hidx_take : idx < (steps.take p).length := by
            rw [List.length_take]; exact Nat.lt_min.mpr ⟨hi_lt, Nat.lt_trans hi_lt hp_lt⟩
          have hsome_idx : (accP[idx]'hi_acc).core.isSome = true := by
            cases hc : (accP[idx]'hi_acc).core with
            | none => exact absurd hc hnon
            | some _ => rfl
          obtain ⟨j, hji, hj1, _, c, hjc, hjs⟩ := ih_ax idx hidx_take hi_acc hsome_idx
          have hj_p : j < p := Nat.lt_of_le_of_lt hji hi_lt
          rw [List.getElem_take] at hjc
          exact ⟨j, Nat.le_of_lt hj_p, Nat.lt_trans hj_p hp_lt, c, hjc, Or.inl ⟨hj_p, hjs⟩⟩
        cases hlk : stP.lock with
        | some dir =>
            cases dir with
            | false =>
                rw [hlock_specs.2.1 hlk] at hsome
                exact hax_par hiL_lt hiL_acc (fun h => by rw [h] at hsome; cases hsome)
            | true =>
                rw [hlock_specs.2.2 hlk] at hsome
                exact hax_par hiR_lt hiR_acc (fun h => by rw [h] at hsome; cases hsome)
        | none =>
            obtain ⟨_, dL, _, hL', _, _, _, _⟩ := hlock_specs.1 hsome hlk
            exact hax_par hiL_lt hiL_acc (fun h => by rw [h] at hL'; cases hL')

/-- Single-round transition (`t → t + 1`) for `restrictLDRound` on an `LQU+-Res` proof. -/
theorem restrictLQUPlusRound_step {Φ : PCNF} {steps : List LDStep}
    (hv : lquPlusStepsValid Φ [] steps = true)
    {t : Nat} (ht : t < Φ.qprefix.length) (a : QAssign) (b : Bool)
    {st : List LDStepState} (hst : lquPlusRoundInv Φ t a steps st)
    {m : Nat} (hm : m < steps.length)
    (hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [])
    (hmin : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [])
    (huniv_m : ∀ u₀ idx qc, steps[m]'hm = .univRed u₀ idx qc →
      levelOf Φ.qprefix u₀ ≤ t →
      ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ →
        noSatAt (Φ.qprefix[t]'ht).2 b d₀) :
    let v₀ := (Φ.qprefix[t]'ht).2
    let st' := restrictLDRound Φ.qprefix v₀ b steps st
    lquPlusRoundInv Φ (t + 1) (updateAssign a v₀ b) steps st' ∧
    (∃ sm', st'[m]? = some sm' ∧ sm'.core = some []) := by
  intro v₀ st'
  obtain ⟨hst_len, _, hst_k⟩ := hst
  let f := fun acc (sp : LDStep × LDStepState) =>
    acc ++ [stepRestrictLDState Φ.qprefix v₀ b acc sp.1 sp.2]
  have hlen_st' : st'.length = steps.length := by
    dsimp only [st', restrictLDRound]
    rw [foldl_zip_append_length]; simp [hst_len]
  suffices hprefix : ∀ (prefixLen : Nat) (hle : prefixLen ≤ steps.length),
      let acc := ((steps.zip st).take prefixLen).foldl f []
      ∃ hlen_acc : acc.length = prefixLen,
      ldStateHasLiveAxiom (steps.take prefixLen) acc ∧
      (∀ (k : Nat) (hk : k < prefixLen),
        let hk_steps : k < steps.length := Nat.lt_of_lt_of_le hk hle
        let hk_st : k < st.length := hst_len ▸ hk_steps
        let sk := st[k]'hk_st
        let sk' := acc[k]'(hlen_acc ▸ hk)
        let cK := (steps[k]'hk_steps).clause
        (∀ u₀ idx qc, steps[k]'hk_steps = .univRed u₀ idx qc →
          ∃ hidx : idx < k,
            sk'.core = ((acc[idx]'(hlen_acc ▸ Nat.lt_trans hidx hk)).core.map fun d₀ =>
              d₀.filter fun l => !(isUnivVar Φ.qprefix l.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l.var)))) ∧
        (∀ piv iL iR qc, steps[k]'hk_steps = .ldResolve piv iL iR qc →
          ∃ hiL : iL < k, ∃ hiR : iR < k,
            (sk'.core.isSome = true → sk'.lock = none → t + 1 ≤ levelOf Φ.qprefix piv ∧
              ∃ dL dR, (acc[iL]'(hlen_acc ▸ Nat.lt_trans hiL hk)).core = some dL ∧
                (acc[iR]'(hlen_acc ▸ Nat.lt_trans hiR hk)).core = some dR ∧
                ⟨piv, .pos⟩ ∈ dL ∧ ⟨piv, .neg⟩ ∈ dR ∧
                sk'.core = some (ldMergeClauses dL dR piv)) ∧
            (sk'.lock = some false → sk'.core = (acc[iL]'(hlen_acc ▸ Nat.lt_trans hiL hk)).core) ∧
            (sk'.lock = some true → sk'.core = (acc[iR]'(hlen_acc ▸ Nat.lt_trans hiR hk)).core)) ∧
        (∀ dK', sk'.core = some dK' →
          (∀ l ∈ dK', t + 1 ≤ levelOf Φ.qprefix l.var) ∧
          ldClauseApprox dK' cK ∧
          (∀ l ∈ dK', levelOf Φ.qprefix l.var = t + 1 → l.pol ≠ .star) ∧
          (dK'.map LDLit.var).Nodup ∧
          (∀ l ∈ dK', isExistVar Φ.qprefix l.var = true → l.pol ≠ .star) ∧
          (∃ dK, sk.core = some dK ∧ ldClauseApprox dK' dK)) ∧
        (∀ c, steps[k]'hk_steps = .axiomClause c → sk'.core.isSome = true →
          (∀ ql ∈ c, levelOf Φ.qprefix ql.var < t + 1 →
            ql.eval (updateAssign a v₀ b) = false) ∧
          (∀ l ∈ normLDClause (ldClauseFromQClause c),
            t + 1 ≤ levelOf Φ.qprefix l.var → ∃ dK', sk'.core = some dK' ∧ l ∈ dK')) ∧
        (k ≤ m → ∀ dK, sk.core = some dK → noSatAt v₀ b dK →
          ∃ dK', sk'.core = some dK' ∧ ldClauseApprox dK' dK)) by
    have hfull := hprefix steps.length (Nat.le_refl _)
    have htake : (steps.zip st).take steps.length = steps.zip st :=
      List.take_of_length_le (by simp [hst_len])
    have htake_s : steps.take steps.length = steps := List.take_of_length_le (Nat.le_refl _)
    rw [htake, htake_s] at hfull
    rcases hfull with ⟨_, hfax, hk_full⟩
    refine ⟨⟨hlen_st', hfax, fun k hk => ?_⟩, ?_⟩
    · have h1 := hst_k k hk
      have h2 := hk_full k hk
      refine ⟨h1.1,
        fun u₀ idx qc h =>
          ⟨(h1.2.1 u₀ idx qc h).1, (h1.2.1 u₀ idx qc h).2.1, (h1.2.1 u₀ idx qc h).2.2.1,
           (h2.1 u₀ idx qc h).2⟩,
        fun piv iL iR qc h =>
          ⟨(h1.2.2.1 piv iL iR qc h).1, (h1.2.2.1 piv iL iR qc h).2.1,
           (h1.2.2.1 piv iL iR qc h).2.2.1, (h2.2.1 piv iL iR qc h).2.2⟩,
        fun dK' hdK' => ?_, h2.2.2.2.1⟩
      have hd := h2.2.2.1 dK' hdK'
      exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩
    · obtain ⟨sm, hsm, hsm_core⟩ := hm_empty
      have hm_st : m < st.length := hst_len ▸ hm
      rw [List.getElem?_eq_getElem hm_st] at hsm
      injection hsm with hsm_eq
      rw [← hsm_eq] at hsm_core
      have hno : noSatAt v₀ b [] := fun _ hx => by cases hx
      obtain ⟨d', hd', happrox⟩ := (hk_full m hm).2.2.2.2 (Nat.le_refl _) [] hsm_core hno
      have hd'_nil : d' = [] := by
        cases d' with
        | nil => rfl
        | cons x _ => exfalso; obtain ⟨_, hy, _⟩ := happrox x List.mem_cons_self; cases hy
      rw [hd'_nil] at hd'
      exact ⟨_, List.getElem?_eq_getElem (by omega : m < st'.length), hd'⟩
  intro prefixLen
  induction prefixLen with
  | zero => intro _; exact ⟨rfl, fun _ hk => by simp at hk, fun _ hk => by cases hk⟩
  | succ p ih =>
      intro hle
      have hle_p : p ≤ steps.length := Nat.le_of_succ_le hle
      obtain ⟨ih_len, ih_ax, ih_k⟩ := ih hle_p
      have hp_lt : p < steps.length := Nat.lt_of_succ_le hle
      have hp_st : p < st.length := hst_len ▸ hp_lt
      have hp_zip : p < (steps.zip st).length := by simp [hst_len]; omega
      have htake_succ : (steps.zip st).take (p + 1) =
          (steps.zip st).take p ++ [(steps[p]'hp_lt, st[p]'hp_st)] := by
        simp [list_take_succ_append (steps.zip st) hp_zip]
      let accP := ((steps.zip st).take p).foldl f []
      let stP := stepRestrictLDState Φ.qprefix v₀ b accP (steps[p]'hp_lt) (st[p]'hp_st)
      let accNext := accP ++ [stP]
      have hacc_eq : ((steps.zip st).take (p + 1)).foldl f [] = accNext := by
        rw [htake_succ, List.foldl_append]; rfl
      have hacc_p : accP.length = p := ih_len
      have hacc_len : accNext.length = p + 1 := by simp [accNext, hacc_p]
      have hstP_props := restrictLQUPlus_stepProps hv ht a b hst_len hst_k hm hp_lt hmin huniv_m
        ih_len ih_ax (fun k hk => ih_k k hk)
      have hacc_eq' : ((steps.zip st).take (p + 1)).foldl f [] = accNext := hacc_eq
      refine ⟨by rw [hacc_eq']; exact hacc_len, ?_, ?_⟩
      · intro k hk hsk hsome_k
        have hsk_next : k < accNext.length := hacc_eq' ▸ hsk
        have hsome_next : (accNext[k]'hsk_next).core.isSome = true := by
          have h1 : ∀ (l : List LDStepState) (hl : l = accNext) (hk1 : k < l.length),
              (l[k]'hk1).core.isSome = true → (accNext[k]'hsk_next).core.isSome = true := by
            intro l hl _ hs; subst hl; exact hs
          exact h1 _ hacc_eq' hsk hsome_k
        by_cases hkp : k < p
        · have hk_take : k < (steps.take p).length := by simp; omega
          have hk_acc : k < accP.length := by omega
          dsimp only [accNext] at hsome_next
          rw [List.getElem_append_left hk_acc] at hsome_next
          obtain ⟨j, hjk, hj1, hj2, c, hjc, hjs⟩ := ih_ax k hk_take hk_acc hsome_next
          have hj_take : j < (steps.take (p + 1)).length := by simp at hj1 ⊢; omega
          rw [List.getElem_take] at hjc
          have hj_acc_next : j < accNext.length := by simp [accNext]; omega
          have hj_res : j < (((steps.zip st).take (p + 1)).foldl f []).length := by
            rw [hacc_eq']; exact hj_acc_next
          refine ⟨j, hjk, hj_take, hj_res, c, by rw [List.getElem_take]; exact hjc, ?_⟩
          have h2 : ∀ (l : List LDStepState) (hl : accNext = l) (hk2 : j < l.length),
              (accNext[j]'hj_acc_next).core.isSome = true → (l[j]'hk2).core.isSome = true := by
            intro l hl _ hs; subst hl; exact hs
          exact h2 _ hacc_eq'.symm hj_res
            (by dsimp only [accNext]; rw [List.getElem_append_left hj2]; exact hjs)
        · have hkeq : k = p := by rw [List.length_take] at hk; omega
          rcases hkeq.symm with rfl
          have hsomeP : stP.core.isSome = true := by
            dsimp only [accNext] at hsome_next
            rw [List.getElem_append_right (Nat.le_of_eq hacc_p)] at hsome_next
            simpa [hacc_p] using hsome_next
          obtain ⟨j, hjp, _, c, hjc, hcase⟩ := hstP_props.2.2.2.2.2 hsomeP
          have hj_take : j < (steps.take (p + 1)).length := by simp; omega
          have hj_acc_next : j < accNext.length := by simp [accNext]; omega
          have hj_res : j < (((steps.zip st).take (p + 1)).foldl f []).length := by
            rw [hacc_eq']; exact hj_acc_next
          refine ⟨j, hjp, hj_take, hj_res, c, by rw [List.getElem_take]; exact hjc, ?_⟩
          have hjs : (accNext[j]'hj_acc_next).core.isSome = true := by
            rcases hcase with ⟨hj_p, hjs0⟩ | hjp_eq
            · dsimp only [accNext]; rw [List.getElem_append_left (ih_len ▸ hj_p)]; exact hjs0
            · subst hjp_eq
              dsimp only [accNext]; rw [List.getElem_append_right (Nat.le_of_eq hacc_p)]
              simpa [hacc_p] using hsomeP
          have h2 : ∀ (l : List LDStepState) (hl : accNext = l) (hk2 : j < l.length),
              (accNext[j]'hj_acc_next).core.isSome = true → (l[j]'hk2).core.isSome = true := by
            intro l hl _ hs; subst hl; exact hs
          exact h2 _ hacc_eq'.symm hj_res hjs
      · intro k hk
        by_cases hkp : k < p
        · have hk_ih := ih_k k hkp
          have hk_acc : k < accP.length := ih_len ▸ hkp
          let accRes := ((steps.zip st).take (p + 1)).foldl f []
          have hget_acc : ∀ (x : Nat) (_hx : x ≤ k) (hx1 : x < accP.length)
              (hx2 : x < accRes.length), accRes[x]'hx2 = accP[x]'hx1 := by
            intro x _ hx1 hx2
            have hget_eq : ∀ (l : List LDStepState) (hl : l = accNext) (hlx : x < l.length),
                l[x]'hlx = accP[x]'hx1 := by
              intro l hl _; subst hl; dsimp only [accNext]; rw [List.getElem_append_left hx1]
            exact hget_eq accRes (show accRes = accNext from hacc_eq') hx2
          refine ⟨fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_,
            fun dK' hdK' => ?_, fun c hc hsome => ?_, fun hkm dK hdK hns => ?_⟩
          · obtain ⟨hidx, heq⟩ := hk_ih.1 u₀ idx qc h
            have hidx_acc : idx < accP.length := ih_len ▸ Nat.lt_trans hidx hkp
            refine ⟨hidx, ?_⟩
            rw [hget_acc k (Nat.le_refl _) hk_acc, hget_acc idx (Nat.le_of_lt hidx) hidx_acc]
            exact heq
          · obtain ⟨hiL, hiR, h1, h2, h3⟩ := hk_ih.2.1 piv iL iR qc h
            have hiL_acc : iL < accP.length := ih_len ▸ Nat.lt_trans hiL hkp
            have hiR_acc : iR < accP.length := ih_len ▸ Nat.lt_trans hiR hkp
            refine ⟨hiL, hiR, fun hsome hl => ?_, fun hl => ?_, fun hl => ?_⟩
            · rw [hget_acc k (Nat.le_refl _) hk_acc] at hsome hl ⊢
              rw [hget_acc iL (Nat.le_of_lt hiL) hiL_acc, hget_acc iR (Nat.le_of_lt hiR) hiR_acc]
              exact h1 hsome hl
            · rw [hget_acc k (Nat.le_refl _) hk_acc] at hl ⊢
              rw [hget_acc iL (Nat.le_of_lt hiL) hiL_acc]; exact h2 hl
            · rw [hget_acc k (Nat.le_refl _) hk_acc] at hl ⊢
              rw [hget_acc iR (Nat.le_of_lt hiR) hiR_acc]; exact h3 hl
          · rw [hget_acc k (Nat.le_refl _) hk_acc] at hdK'; exact hk_ih.2.2.1 dK' hdK'
          · rw [hget_acc k (Nat.le_refl _) hk_acc] at hsome ⊢; exact hk_ih.2.2.2.1 c hc hsome
          · rw [hget_acc k (Nat.le_refl _) hk_acc]; exact hk_ih.2.2.2.2 hkm dK hdK hns
        · have hkeq : k = p := by omega
          rcases hkeq.symm with rfl
          let accRes := ((steps.zip st).take (p + 1)).foldl f []
          have hgetP : accRes[p]'(by dsimp only [accRes]; rw [hacc_eq']; exact hacc_len ▸ Nat.lt_succ_self p) =
              stP := by
            have hget_at : ∀ (l : List LDStepState) (hl : l = accNext) (hlt : p < l.length),
                l[p]'hlt = stP := by
              intro l hl _; subst hl
              dsimp only [accNext]; rw [List.getElem_append_right (Nat.le_of_eq hacc_p)]; simp [hacc_p]
            exact hget_at accRes (show accRes = accNext from hacc_eq') _
          have hget_sub : ∀ (x : Nat) (_hx : x < p) (hx1 : x < accP.length)
              (hx2 : x < accRes.length), accRes[x]'hx2 = accP[x]'hx1 := by
            intro x _ hx1 hx2
            have hget_eq : ∀ (l : List LDStepState) (hl : l = accNext) (hlx : x < l.length),
                l[x]'hlx = accP[x]'hx1 := by
              intro l hl _; subst hl; dsimp only [accNext]; rw [List.getElem_append_left hx1]
            exact hget_eq accRes (show accRes = accNext from hacc_eq') hx2
          refine ⟨fun u₀ idx qc h => ?_, fun piv iL iR qc h => ?_,
            fun dK' hdK' => ?_, fun c hc hsome => ?_, fun hkm dK hdK hns => ?_⟩
          · obtain ⟨hidx, heq⟩ := hstP_props.1 u₀ idx qc h
            refine ⟨hidx, ?_⟩
            rw [hgetP, hget_sub idx hidx (ih_len ▸ hidx)]; exact heq
          · obtain ⟨hiL, hiR, h1, h2, h3⟩ := hstP_props.2.1 piv iL iR qc h
            refine ⟨hiL, hiR, fun hsome hl => ?_, fun hl => ?_, fun hl => ?_⟩
            · rw [hgetP] at hsome hl ⊢
              rw [hget_sub iL hiL (ih_len ▸ hiL), hget_sub iR hiR (ih_len ▸ hiR)]
              exact h1 hsome hl
            · rw [hgetP] at hl ⊢; rw [hget_sub iL hiL (ih_len ▸ hiL)]; exact h2 hl
            · rw [hgetP] at hl ⊢; rw [hget_sub iR hiR (ih_len ▸ hiR)]; exact h3 hl
          · rw [hgetP] at hdK'; exact hstP_props.2.2.1 dK' hdK'
          · rw [hgetP] at hsome ⊢; exact hstP_props.2.2.2.1 c hc hsome
          · rw [hgetP]; exact hstP_props.2.2.2.2.1 hkm dK hdK hns

private theorem runLDQResStrategyAux_congr_lqu (PFull : Prefix) (steps : List LDStep)
    (P : Prefix) (hnd : (prefixVars P).Nodup)
    (st : List LDStepState) {targetU : Nat} (hu : quantOf P targetU = some .univ)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist P targetU e₁ e₂) :
    runLDQResStrategyAux PFull steps P st targetU e₁ =
      runLDQResStrategyAux PFull steps P st targetU e₂ := by
  induction P generalizing st with
  | nil => cases hu
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨(_ | _), w⟩
      · have htu_ne : targetU ≠ w := fun heq => by
          subst heq; simp only [quantOf, ↓reduceIte] at hu; cases hu
        have hu_rest : quantOf rest targetU = some .univ := by
          simpa only [quantOf, htu_ne, ↓reduceIte] using hu
        have he_w : e₁ w = e₂ w := by
          apply he w (by simp only [quantOf, ↓reduceIte])
          simp only [levelOf, ↓reduceIte, htu_ne]; omega
        dsimp only [runLDQResStrategyAux]
        rw [he_w]
        apply ih hrest_nd (restrictLDRound PFull w (e₂ w) steps st) hu_rest
        intro x hx hlt
        have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
        apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
        simp only [levelOf, hxw, htu_ne, ↓reduceIte]; omega
      · dsimp only [runLDQResStrategyAux]
        by_cases htu_eq : targetU = w
        · simp only [htu_eq, ↓reduceIte]
        · simp only [htu_eq, ↓reduceIte]
          have hu_rest : quantOf rest targetU = some .univ := by
            simpa only [quantOf, htu_eq, ↓reduceIte] using hu
          apply ih hrest_nd
            (restrictLDRound PFull w (evalLDQResDecision PFull steps st w) steps st) hu_rest
          intro x hx hlt
          have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
          apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
          simp only [levelOf, hxw, htu_eq, ↓reduceIte]; omega

/-- Causal universal countermodel strategy extracted constructively from any `LQU+-Res` proof. -/
def extractLQUPlusStrategy {Φ : PCNF} (π : LQUPlusProof Φ) : UnivStrategy Φ where
  resp := fun u e =>
    runLDQResStrategyAux Φ.qprefix π.steps Φ.qprefix (initLDState Φ.qprefix π.steps) u e
  respects_prefix := fun _ hu _ _ he =>
    runLDQResStrategyAux_congr_lqu Φ.qprefix π.steps Φ.qprefix Φ.wf_prefix _ hu he

/-- Auxiliary prefix soundness induction for `LQU+-Res` strategy extraction. -/
theorem lquPlus_strategy_aux_sound {Φ : PCNF} {π : LQUPlusProof Φ} (e : QAssign) :
    ∀ (P_rem : Prefix) (t : Nat) (a : QAssign) (st : List LDStepState),
      (∀ (i : Nat) (hi : i < P_rem.length),
        ∃ ht : t + i < Φ.qprefix.length, Φ.qprefix[t + i]'ht = P_rem[i]'hi) →
      t + P_rem.length = Φ.qprefix.length →
      lquPlusRoundInv Φ t a π.steps st →
      (∃ (m : Nat) (_hm : m < π.steps.length), ∃ sm, st[m]? = some sm ∧ sm.core = some []) →
      (∀ v ∈ prefixVars Φ.qprefix, levelOf Φ.qprefix v < t →
        a v = (extractLQUPlusStrategy π).playAssign e v) →
      (∀ u, quantOf P_rem u = some .univ →
        (extractLQUPlusStrategy π).resp u e =
          runLDQResStrategyAux Φ.qprefix π.steps P_rem st u e) →
      evalMatrix Φ.matrix ((extractLQUPlusStrategy π).playAssign e) = false := by
  intro P_rem
  induction P_rem with
  | nil =>
      intro t a st _ hlen hinv hm_ex hagree _
      simp only [List.length_nil, Nat.add_zero] at hlen
      obtain ⟨m, hm, sm, hsm, hsm_core⟩ := hm_ex
      have hm_st : m < st.length := hinv.1 ▸ hm
      have hsm_some : (st[m]'hm_st).core.isSome = true := by
        rw [List.getElem?_eq_getElem hm_st] at hsm
        injection hsm with heq; rw [heq, hsm_core]; rfl
      obtain ⟨j, _, hj', hj'', c, hjc, hjs⟩ := hinv.2.1 m hm hm_st hsm_some
      have hj_val := lquPlusStepsValid_indexed π.valid j hj'
      rw [hjc] at hj_val
      simp only [lquPlusStepValid, Bool.and_eq_true, decide_eq_true_eq] at hj_val
      have hc_ax := (hinv.2.2 j hj').2.2.2.2 c hjc hjs
      have hc_false : QClause.eval c a = false := by
        rw [QClause.eval_eq_false_iff]
        intro ql hql
        have hql_mem : ql.var ∈ prefixVars Φ.qprefix := Φ.wf_matrix c hj_val.1 ql hql
        have hlt : levelOf Φ.qprefix ql.var < t :=
          hlen ▸ levelOf_lt_length_iff_mem_vars.mpr hql_mem
        exact hc_ax.1 ql hql hlt
      have heq_eval := evalMatrix_congr (matrix := Φ.matrix)
        (a₁ := (extractLQUPlusStrategy π).playAssign e) (a₂ := a) fun c' hc' l hl => by
          have hmem := Φ.wf_matrix c' hc' l hl
          have hlt := hlen ▸ levelOf_lt_length_iff_mem_vars.mpr hmem
          exact (hagree l.var hmem hlt).symm
      rw [heq_eval, evalMatrix_eq_false_iff]
      exact ⟨c, hj_val.1, hc_false⟩
  | cons hd tl ih =>
      intro t a st hmatch hlen hinv hm_ex hagree hresp
      obtain ⟨ht0, hq0⟩ := hmatch 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at ht0 hq0
      have hmatch_tl : ∀ (i : Nat) (hi : i < tl.length),
          ∃ ht : (t + 1) + i < Φ.qprefix.length, Φ.qprefix[(t + 1) + i]'ht = tl[i]'hi := by
        intro i hi
        obtain ⟨ht', hq'⟩ := hmatch (i + 1) (Nat.succ_lt_succ hi)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hq'⟩
      have hlen_tl : (t + 1) + tl.length = Φ.qprefix.length := by
        simp only [List.length_cons] at hlen; omega
      let pMin : Nat → Bool := fun k =>
        match st[k]? with
        | some sk => decide (sk.core = some [])
        | none => false
      have hex_pMin : ∃ k < π.steps.length, pMin k = true := by
        obtain ⟨m₀, hm₀, sm₀, hsm₀, hc₀⟩ := hm_ex
        exact ⟨m₀, hm₀, by simp [pMin, hsm₀, hc₀]⟩
      obtain ⟨m, hm, hfind_m, hpm_true, hmin_lt⟩ := list_range_find_min hex_pMin
      have hm_empty : ∃ sm, st[m]? = some sm ∧ sm.core = some [] := by
        dsimp only [pMin] at hpm_true
        cases hsm : st[m]? with
        | none => rw [hsm] at hpm_true; cases hpm_true
        | some sm => rw [hsm] at hpm_true; exact ⟨sm, rfl, decide_eq_true_eq.mp hpm_true⟩
      have hmin_props : ∀ j < m, ∀ sj, st[j]? = some sj → sj.core ≠ some [] := by
        intro j hjm sj hsj hbad
        have hf := hmin_lt j hjm
        dsimp only [pMin] at hf; rw [hsj] at hf; simp [hbad] at hf
      let v₀ := (Φ.qprefix[t]'ht0).2
      have hv₀_eq : hd.2 = v₀ := by rw [← hq0]
      have hlev_v₀ : levelOf Φ.qprefix v₀ = t := levelOf_getElem_eq Φ.wf_prefix ht0
      have hv₀_mem : v₀ ∈ prefixVars Φ.qprefix :=
        List.mem_map.mpr ⟨Φ.qprefix[t], List.getElem_mem ht0, rfl⟩
      have hv₀_quant : quantOf Φ.qprefix v₀ = some hd.1 :=
        (quantOf_getElem_eq Φ.wf_prefix ht0).trans (congrArg (fun x => some x.1) hq0)
      have htl_ne_v₀ : ∀ u, quantOf tl u = some .univ → u ≠ hd.2 := by
        intro u hu heq
        rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hu) with ⟨⟨_, _⟩, hmem_tl, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem_tl
        obtain ⟨ht_idx, hq_idx⟩ := hmatch_tl idx hidx
        have hlev_idx : levelOf Φ.qprefix (Φ.qprefix[t + 1 + idx]'ht_idx).2 = t + 1 + idx :=
          levelOf_getElem_eq Φ.wf_prefix ht_idx
        have hvar_eq : (Φ.qprefix[t + 1 + idx]'ht_idx).2 = hd.2 := by rw [hq_idx, hidx_eq]; exact heq
        have hlev_eq := congrArg (levelOf Φ.qprefix) (hvar_eq.trans hv₀_eq)
        rw [hlev_idx, hlev_v₀] at hlev_eq; omega
      cases hq : hd.1 with
      | exist =>
          let b := e v₀
          let st' := restrictLDRound Φ.qprefix v₀ b π.steps st
          have huniv_m : ∀ u₀ idx qc, π.steps[m]'hm = .univRed u₀ idx qc →
              levelOf Φ.qprefix u₀ ≤ t →
              ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ → noSatAt v₀ b d₀ := by
            intro u₀ idx qc hm_eq _ st₀ d₀ hst₀ hd₀ l hl hlv
            have hidx_inv := (hinv.2.2 m hm).2.1 u₀ idx qc hm_eq
            have hi_st : idx < st.length := hinv.1 ▸ Nat.lt_trans hidx_inv.1 hm
            have hm_st : m < st.length := hinv.1 ▸ hm
            have hcore_m : (st[m]'hm_st).core = some [] := by
              obtain ⟨sm', hsm', hc'⟩ := hm_empty
              rw [List.getElem?_eq_getElem hm_st] at hsm'
              injection hsm' with hmeq; rw [hmeq]; exact hc'
            have hcore_idx : (st[idx]'hi_st).core = some d₀ := by
              rw [List.getElem?_eq_getElem hi_st] at hst₀
              injection hst₀ with hieq; rw [hieq]; exact hd₀
            have hfilt_eq : d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) = [] := by
              have h1 := hidx_inv.2.2.2
              rw [hcore_m, hcore_idx] at h1; exact Option.some.inj h1.symm
            have hnot_u : isUnivVar Φ.qprefix l.var = false := by
              have hqe : quantOf Φ.qprefix l.var = some .exist := by
                rw [hlv]; exact hv₀_quant.trans (congrArg some hq)
              simp [isUnivVar, hqe]
            have hsurv : l ∈ d₀.filter (fun l' => !(isUnivVar Φ.qprefix l'.var &&
                decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix l'.var))) :=
              List.mem_filter.mpr ⟨hl, by simp [hnot_u]⟩
            rw [hfilt_eq] at hsurv; cases hsurv
          have hstep := restrictLQUPlusRound_step π.valid ht0 a b hinv hm hm_empty hmin_props huniv_m
          refine ih (t + 1) (updateAssign a v₀ b) st' hmatch_tl hlen_tl hstep.1
            ⟨m, hm, hstep.2⟩ ?_ ?_
          · intro v hv hlt
            by_cases hvv₀ : v = v₀
            · subst hvv₀; simp only [updateAssign_self, UnivStrategy.playAssign, hv₀_quant, hq]; rfl
            · have hlt_t : levelOf Φ.qprefix v < t := by
                have hne_t : levelOf Φ.qprefix v ≠ t := fun heq =>
                  hvv₀ (levelOf_inj_of_nodup Φ.wf_prefix hv hv₀_mem (heq.trans hlev_v₀.symm))
                omega
              rw [updateAssign_ne _ hvv₀]; exact hagree v hv hlt_t
          · intro u hu
            have hne_hd : u ≠ hd.2 := htl_ne_v₀ u hu
            have hu_cons : quantOf (hd :: tl) u = some .univ := by
              rcases hd with ⟨q1, w1⟩; simp only [quantOf, hne_hd, ↓reduceIte]; exact hu
            have h1 := hresp u hu_cons
            rcases hd with ⟨q1, w1⟩; dsimp only at hq hv₀_eq; subst hq
            dsimp only [st', b]
            simpa only [runLDQResStrategyAux, ← hv₀_eq, hne_hd] using h1
      | univ =>
          let b := evalLDQResDecision Φ.qprefix π.steps st v₀
          let st' := restrictLDRound Φ.qprefix v₀ b π.steps st
          have huniv_m : ∀ u₀ idx qc, π.steps[m]'hm = .univRed u₀ idx qc →
              levelOf Φ.qprefix u₀ ≤ t →
              ∀ st₀ d₀, st[idx]? = some st₀ → st₀.core = some d₀ → noSatAt v₀ b d₀ := by
            intro u₀ idx qc hm_eq hle_u₀ st₀ d₀ hst₀ hd₀ l hl hlv
            have hidx_inv := (hinv.2.2 m hm).2.1 u₀ idx qc hm_eq
            have hd₀_inv := (hinv.2.2 idx (Nat.lt_trans hidx_inv.1 hm)).2.2.2.1 d₀
              (by
                have hi_st : idx < st.length := hinv.1 ▸ Nat.lt_trans hidx_inv.1 hm
                rw [List.getElem?_eq_getElem hi_st] at hst₀
                injection hst₀ with heq; rw [heq]; exact hd₀)
            have hns_t : l.pol ≠ .star := hd₀_inv.2.2.1 l hl (hlv ▸ hlev_v₀)
            have hb_eq : b = !decide (⟨v₀, .pos⟩ ∈ d₀) := by
              dsimp only [b, evalLDQResDecision]
              change (match (List.range π.steps.length).find? pMin with
                | some k =>
                    match π.steps[k]? with
                    | some (.univRed u₀ idx _) =>
                        if decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix v₀) then
                          match (st[idx]?).bind LDStepState.core with
                          | some d₀ => !decide (⟨v₀, .pos⟩ ∈ d₀)
                          | none => false
                        else false
                    | _ => false
                | none => false) = !decide (⟨v₀, .pos⟩ ∈ d₀)
              rw [hfind_m]; dsimp only
              rw [List.getElem?_eq_getElem hm, hm_eq]; dsimp only
              have hcond : decide (levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix v₀) = true :=
                decide_eq_true (by rw [hlev_v₀]; exact hle_u₀)
              simp only [hcond, ↓reduceIte]
              rw [hst₀, Option.bind_some, hd₀]
            rw [hb_eq]
            by_cases hpos : ⟨v₀, .pos⟩ ∈ d₀
            · have hleq := eq_of_mem_ld_nodup hd₀_inv.2.2.2.1 hl hpos hlv
              simp [hpos, hleq, ldLitSat]
            · have hneg : l = ⟨v₀, .neg⟩ := by
                cases l with | mk lv lp =>
                dsimp only at hlv hns_t; subst hlv
                cases lp with
                | pos => exact absurd hl hpos
                | neg => rfl
                | star => exact absurd rfl hns_t
              simp [hpos, hneg, ldLitSat]
          have hstep := restrictLQUPlusRound_step π.valid ht0 a b hinv hm hm_empty hmin_props huniv_m
          refine ih (t + 1) (updateAssign a v₀ b) st' hmatch_tl hlen_tl hstep.1
            ⟨m, hm, hstep.2⟩ ?_ ?_
          · intro v hv hlt
            by_cases hvv₀ : v = v₀
            · subst hvv₀
              have hq_cons : quantOf (hd :: tl) v₀ = some .univ := by
                rcases hd with ⟨q1, w1⟩; dsimp only at hq hv₀_eq; subst hq; simp [quantOf, hv₀_eq]
              have hr := hresp v₀ hq_cons
              have hb_resp : (extractLQUPlusStrategy π).resp v₀ e = b := by
                rw [hr]; rcases hd with ⟨q1, w1⟩; dsimp only at hq hv₀_eq; subst hq
                simp [runLDQResStrategyAux, ← hv₀_eq, b]
              simp only [updateAssign_self, UnivStrategy.playAssign, hv₀_quant, hq,
                beq_self_eq_true, ↓reduceIte]
              exact hb_resp.symm
            · have hlt_t : levelOf Φ.qprefix v < t := by
                have hne_t : levelOf Φ.qprefix v ≠ t := fun heq =>
                  hvv₀ (levelOf_inj_of_nodup Φ.wf_prefix hv hv₀_mem (heq.trans hlev_v₀.symm))
                omega
              rw [updateAssign_ne _ hvv₀]; exact hagree v hv hlt_t
          · intro u hu
            have hne_hd : u ≠ hd.2 := htl_ne_v₀ u hu
            have hu_cons : quantOf (hd :: tl) u = some .univ := by
              rcases hd with ⟨q1, w1⟩; simp only [quantOf, hne_hd, ↓reduceIte]; exact hu
            have h1 := hresp u hu_cons
            rcases hd with ⟨q1, w1⟩; dsimp only at hq hv₀_eq; subst hq
            have hneq_u : u ≠ w1 := hne_hd
            dsimp only [st', b]
            simpa only [runLDQResStrategyAux, ← hv₀_eq, hneq_u, ↓reduceIte] using h1

/-- **Constructive Causal Strategy Extraction (`LQU+-Res`):**
Every valid `LQUPlusProof Φ` yields a causal winning universal countermodel strategy
`extractLQUPlusStrategy π` falsifying `Φ` against every existential assignment. -/
theorem lquPlus_extracts_winning_strategy {Φ : PCNF} (π : LQUPlusProof Φ) :
    (extractLQUPlusStrategy π).falsifies := by
  intro e
  have hinit := initLQUPlusState_inv π.valid (fun _ => false)
  obtain ⟨stL, hstL, hcoreL⟩ := hinit.2 π.nonempty π.concludes_empty
  have hm_lt : π.steps.length - 1 < π.steps.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  exact lquPlus_strategy_aux_sound e Φ.qprefix 0 (fun _ => false) (initLDState Φ.qprefix π.steps)
    (fun i hi => ⟨by omega, by simp⟩) (by simp) hinit.1
    ⟨π.steps.length - 1, hm_lt, stL, hstL, hcoreL⟩
    (fun _ _ hlt => False.elim (Nat.not_lt_zero _ hlt)) (fun _ _ => rfl)

/-- **Unconditional Soundness of `LQU+-Res` (`0` Black-Boxes):**
Every valid `LQUPlusProof Φ` certifies `evalPCNF Φ = false`. -/
theorem lquPlus_sound {Φ : PCNF} (π : LQUPlusProof Φ) : evalPCNF Φ = false :=
  (evalPCNF_eq_false_iff_exists_strategy Φ).mpr
    ⟨extractLQUPlusStrategy π, lquPlus_extracts_winning_strategy π⟩

/-! ## Section 3: Upgraded 7-System QBF Resolution–Expansion Lattice (`+ LQU+-Res`) -/

/-- **Strict Domination `LD-Q-Res ⊊_p LQU+-Res` (on `KBKF-lq`):**
`LQU+-Res` polynomially simulates `LD-Q-Res` with identical size, refutes `kbkflqPCNF n` in
linear size `≤ 17 * n + 7` (via `QU-Res ≤_p LQU+-Res`), while every `LD-Q-Res` refutation of
`kbkflqPCNF n` requires size at least `2 ^ n`. -/
theorem ldQRes_strictly_p_dominated_by_lquPlus :
    (∀ {Φ : PCNF} (π : LDQResProof Φ), ∃ π' : LQUPlusProof Φ, π'.size = π.size) ∧
    (∀ n : Nat, ∃ π : LQUPlusProof (kbkflqPCNF n), π.size ≤ 17 * n + 7) ∧
    (∀ n : Nat, ∀ π : LDQResProof (kbkflqPCNF n), 2 ^ n ≤ π.size) := by
  refine ⟨fun π => lquPlus_p_simulates_ldQRes π, fun n => ?_, ldQRes_kbkflq_exp_lower_bound⟩
  obtain ⟨πq, hsz⟩ := qures_kbkflq_poly_refutation n
  obtain ⟨π', heq⟩ := lquPlus_p_simulates_quRes πq
  exact ⟨π', heq ▸ hsz⟩

/-- **Strict Domination `QU-Res ⊊_p LQU+-Res` (on `QParity`):**
`LQU+-Res` polynomially simulates `QU-Res` with identical size, refutes `qparityPCNF n` in
linear size `≤ 10 * n + 2` (via `LD-Q-Res ≤_p LQU+-Res`), while `QU-Res` has no polynomial-size
refutation family for `qparityPCNF n`. -/
theorem quRes_strictly_p_dominated_by_lquPlus :
    (∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : LQUPlusProof Φ, π'.size = π.size) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : LQUPlusProof (qparityPCNF n), π.size ≤ 10 * n + 2) ∧
    (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) := by
  refine ⟨fun π => lquPlus_p_simulates_quRes π, fun n hn => ?_, qures_qparity_superpoly_lower_bound⟩
  obtain ⟨πld, hsz⟩ := ldQRes_qparity_poly_refutation hn
  obtain ⟨π', heq⟩ := lquPlus_p_simulates_ldQRes πld
  exact ⟨π', heq ▸ hsz⟩

/-- **Non-Simulation `LQU+-Res ⊈_p ∀Exp+Res` and `LQU+-Res ⊈_p IR-calc` (on `KBKF_n`):**
`LQU+-Res` refutes `kbkfPCNF n` in size `≤ 11 * n + 5`, whereas every `IR-calc` refutation
requires at least `2 ^ n` steps and every `∀Exp+Res` refutation satisfies `2 ^ n ≤ 2 * π.size + 1`. -/
theorem lquPlus_not_p_simulated_by_forallExpRes_or_irCalc :
    (∀ n : Nat, ∃ π : LQUPlusProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
    (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
    (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1) := by
  refine ⟨fun n => ?_, irCalc_kbkf_exp_lower_bound,
    ldQRes_incomparable_forallExpRes.1.2.2.2⟩
  obtain ⟨πld, hsz⟩ := ldQRes_kbkf_poly_refutation n
  obtain ⟨π', heq⟩ := lquPlus_p_simulates_ldQRes πld
  exact ⟨π', heq ▸ hsz⟩

/-- **Complete 7-System QBF Resolution–Expansion Lattice Atlas (`+ LQU+-Res`):**
Upgrades `PNP.QBFLatticeCompleteSeparations.qbf_resolution_expansion_complete_lattice_atlas` from
6 to 7 QBF resolution calculi (`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU+-Res`, `∀Exp+Res`, `IR-calc`,
`IR(M)-calc`) with unconditional `LQU+-Res` soundness and strategy extraction, exact `p`-simulations
from `Q-Res`, `QU-Res`, and `LD-Q-Res`, strict dominations `LD-Q-Res ⊊_p LQU+-Res` and
`QU-Res ⊊_p LQU+-Res`, and exponential separation of `LQU+-Res` over `∀Exp+Res` and `IR-calc`. -/
theorem qbf_seven_systems_lattice_atlas :
    (type_of% @qbf_resolution_expansion_complete_lattice_atlas) ∧
    (∀ (Φ : PCNF) (π : LQUPlusProof Φ),
      evalPCNF Φ = false ∧ (extractLQUPlusStrategy π).falsifies) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : LQUPlusProof Φ, π'.size = π.size) ∧
    (type_of% @ldQRes_strictly_p_dominated_by_lquPlus) ∧
    (type_of% @quRes_strictly_p_dominated_by_lquPlus) ∧
    (type_of% @lquPlus_not_p_simulated_by_forallExpRes_or_irCalc) :=
  ⟨@qbf_resolution_expansion_complete_lattice_atlas,
   fun _ π => ⟨lquPlus_sound π, lquPlus_extracts_winning_strategy π⟩,
   fun π => lquPlus_p_simulates_qRes π,
   @ldQRes_strictly_p_dominated_by_lquPlus,
   @quRes_strictly_p_dominated_by_lquPlus,
   @lquPlus_not_p_simulated_by_forallExpRes_or_irCalc⟩


/-! ## Section 4: Definition 2.1 Subsumption (`≼`), `AMerge`, `instmerge`, & Concrete Witnesses -/

/-- Boolean polarity subsumption (`p ≼ q` iff `p = q` or `q = .star`, BCMS17 Definition 2.1). -/
def ldPolSubB (p q : LDPol) : Bool :=
  (p == q) || (q == .star)

/-- Propositional polarity subsumption (`p ≼ q` iff `p = q ∨ q = .star`). -/
def ldPolSub (p q : LDPol) : Prop :=
  p = q ∨ q = .star

/-- Equivalence between `ldPolSubB` and `ldPolSub`. -/
theorem ldPolSubB_eq_true_iff (p q : LDPol) : ldPolSubB p q = true ↔ ldPolSub p q := by
  cases p <;> cases q <;> simp [ldPolSubB, ldPolSub]

/-- Reflexivity of `ldPolSub`. -/
theorem ldPolSub_refl (p : LDPol) : ldPolSub p p := Or.inl rfl

/-- Transitivity of `ldPolSub`. -/
theorem ldPolSub_trans {p q r : LDPol} (h₁ : ldPolSub p q) (h₂ : ldPolSub q r) :
    ldPolSub p r := by
  cases p <;> cases q <;> cases r <;> simp_all [ldPolSub]

/-- Monotonicity of `mergeLDPol` (`AMerge`) under `ldPolSub` across all `{pos, neg, star}`. -/
theorem ldPolSub_mergeLDPol_mono {p₁ q₁ p₂ q₂ : LDPol}
    (h₁ : ldPolSub p₁ q₁) (h₂ : ldPolSub p₂ q₂) :
    ldPolSub (mergeLDPol p₁ p₂) (mergeLDPol q₁ q₂) := by
  cases p₁ <;> cases q₁ <;> cases p₂ <;> cases q₂ <;> simp_all [ldPolSub, mergeLDPol]

/-- Left upper bound `p ≼ mergeLDPol p q`. -/
theorem ldPolSub_mergeLDPol_left (p q : LDPol) : ldPolSub p (mergeLDPol p q) := by
  cases p <;> cases q <;> simp [ldPolSub, mergeLDPol]

/-- Right upper bound `q ≼ mergeLDPol p q`. -/
theorem ldPolSub_mergeLDPol_right (p q : LDPol) : ldPolSub q (mergeLDPol p q) := by
  cases p <;> cases q <;> simp [ldPolSub, mergeLDPol]

/-- Empty-clause subsumption collapses `c` to `[]`. -/
theorem ldClauseApprox_nil_iff {c : LDClause} : ldClauseApprox c [] ↔ c = [] := by
  constructor
  · intro h; cases c with
    | nil => rfl
    | cons l _ => exfalso; obtain ⟨_, hm, _⟩ := h l List.mem_cons_self; cases hm
  · rintro rfl _ h; cases h

/-- Reflexivity of `ldClauseApprox`. -/
theorem ldClauseApprox_refl (c : LDClause) : ldClauseApprox c c :=
  fun l hl => ⟨l, hl, ldLitSub_refl l⟩

/-- Filtering a variable from both sides preserves `ldClauseApprox`. -/
theorem ldClauseApprox_filter_var {c₁ c₂ : LDClause} (h : ldClauseApprox c₁ c₂) (v : Nat) :
    ldClauseApprox (c₁.filter fun l => l.var != v) (c₂.filter fun l => l.var != v) := by
  intro l hl
  obtain ⟨hl₁, hne⟩ := List.mem_filter.mp hl
  obtain ⟨l', hl₂, hsub⟩ := h l hl₁
  exact ⟨l', List.mem_filter.mpr ⟨hl₂, by simpa [hsub.1] using hne⟩, hsub⟩

/-- `ldMergeClauses` is monotone under `ldClauseApprox`. -/
theorem ldClauseApprox_ldMergeClauses {cL₁ cL₂ cR₁ cR₂ : LDClause} {piv : Nat}
    (hL : ldClauseApprox cL₁ cL₂) (hR : ldClauseApprox cR₁ cR₂) :
    ldClauseApprox (ldMergeClauses cL₁ cR₁ piv) (ldMergeClauses cL₂ cR₂ piv) := by
  dsimp only [ldMergeClauses]
  refine normLDClause_mono fun l hl => ?_
  rcases List.mem_append.mp hl with h1 | h2
  · obtain ⟨l', hl', hs⟩ := ldClauseApprox_filter_var hL piv l h1
    exact ⟨l', List.mem_append_left _ hl', hs⟩
  · obtain ⟨l', hl', hs⟩ := ldClauseApprox_filter_var hR piv l h2
    exact ⟨l', List.mem_append_right _ hl', hs⟩

/-- `ldResolveCompat` transfers downward along `ldClauseApprox`. -/
theorem ldResolveCompat_of_approx {P : Prefix} {piv : Nat} {cL₁ cL₂ cR₁ cR₂ : LDClause}
    (hL : ldClauseApprox cL₁ cL₂) (hR : ldClauseApprox cR₁ cR₂)
    (hndL : (cL₁.map LDLit.var).Nodup) (hndR : (cR₁.map LDLit.var).Nodup)
    (hcompat : ldResolveCompat P piv cL₂ cR₂ = true) :
    ldResolveCompat P piv cL₁ cR₁ = true := by
  dsimp only [ldResolveCompat] at hcompat ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat ⊢
  obtain ⟨⟨hpair, hwfL₂⟩, hwfR₂⟩ := hcompat
  have hwf_sub : ∀ {d₁ d₂ : LDClause}, ldClauseApprox d₁ d₂ → (d₁.map LDLit.var).Nodup →
      ldExistWellFormed P d₂ = true → ldExistWellFormed P d₁ = true := by
    intro d₁ d₂ hsub hnd hwf₂
    rw [ldExistWellFormed, List.all_eq_true]
    intro l hl
    split
    · next hex =>
      obtain ⟨l', hl', hll'⟩ := hsub l hl
      have hns' := ldExist_no_star hwf₂ hl' (hll'.1 ▸ hex)
      have hns : l.pol ≠ .star := hll'.2.elim (· ▸ hns') (fun h => absurd h hns')
      rw [Bool.and_eq_true]
      refine ⟨bne_iff_ne.mpr hns, List.all_eq_true.mpr fun l₁ hl₁ => ?_⟩
      by_cases hv : l₁.var = l.var
      · simp [eq_of_mem_ld_nodup hnd hl₁ hl hv]
      · simp [bne_iff_ne.mpr hv]
    · rfl
  refine ⟨⟨?_, hwf_sub hL hndL hwfL₂⟩, hwf_sub hR hndR hwfR₂⟩
  rw [List.all_eq_true]; intro l₁ hl₁
  rw [List.all_eq_true]; intro r₁ hr₁
  by_cases hveq : l₁.var = r₁.var
  · by_cases hvp : l₁.var = piv
    · simp [hveq, hveq.symm.trans hvp]
    · obtain ⟨l₂, hl₂, hsl⟩ := hL l₁ hl₁
      obtain ⟨r₂, hr₂, hsr⟩ := hR r₁ hr₁
      have hcc := List.all_eq_true.mp (List.all_eq_true.mp hpair l₂ hl₂) r₂ hr₂
      have hv2 : l₂.var = r₂.var := hsl.1.symm.trans (hveq.trans hsr.1)
      have hvp2 : l₂.var ≠ piv := fun h => hvp (hsl.1.trans h)
      have h1_c : (l₂.var != r₂.var) = false := by rw [hv2, bne_self_eq_false]
      have h2_c : (l₂.var == piv) = false := beq_false_of_ne hvp2
      have h1_g : (l₁.var != r₁.var) = false := by rw [hveq, bne_self_eq_false]
      have h2_g : (l₁.var == piv) = false := beq_false_of_ne hvp
      rw [h1_c, h2_c] at hcc
      rw [h1_g, h2_g]
      simp only [Bool.false_eq_true, ↓reduceIte] at hcc ⊢
      by_cases hex : isExistVar P l₁.var = true
      · have hex2 : isExistVar P l₂.var = true := hsl.1 ▸ hex
        simp only [hex2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
        obtain ⟨⟨hns1, hns2⟩, hpeq⟩ := hcc
        have hp1 : l₁.pol = l₂.pol := hsl.2.elim id (fun h => absurd h hns1)
        have hp2 : r₁.pol = r₂.pol := hsr.2.elim id (fun h => absurd h hns2)
        simp [hex, hp1, hp2, hns2, hpeq]
      · have hex2 : isExistVar P l₂.var = false := by
          rw [← hsl.1]; exact Bool.eq_false_of_ne_true hex
        simp only [Bool.eq_false_of_ne_true hex, hex2, Bool.false_eq_true, ↓reduceIte] at hcc ⊢
        by_cases hlt : levelOf P l₁.var < levelOf P piv
        · have hlt2 : levelOf P l₂.var < levelOf P piv := hsl.1 ▸ hlt
          simp only [hlt2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
          obtain ⟨⟨hns1, hns2⟩, hpeq⟩ := hcc
          have hp1 : l₁.pol = l₂.pol := hsl.2.elim id (fun h => absurd h hns1)
          have hp2 : r₁.pol = r₂.pol := hsr.2.elim id (fun h => absurd h hns2)
          simp [hlt, hp1, hp2, hns2, hpeq]
        · simp [hlt]
  · simp [bne_iff_ne.mpr hveq]

/-- Lookup of `u` in an appended `IR(M)` annotation `τ₁ ++ τ₂`. -/
theorem irmLookup_append (τ₁ τ₂ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (τ₁ ++ τ₂) u =
      match irmLookup τ₁ u with
      | some p => some p
      | none => irmLookup τ₂ u := by
  induction τ₁ with
  | nil => simp [irmLookup]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      dsimp only [irmLookup, List.cons_append, List.find?]
      by_cases hvu : v = u
      · simp [beq_iff_eq.mpr hvu]
      · simp only [beq_false_of_ne hvu]; exact ih

/-- Lookup of `u` in `irmBoolAnnot τ`. -/
theorem irmLookup_irmBoolAnnot (τ : List (Nat × Bool)) (u : Nat) :
    irmLookup (irmBoolAnnot τ) u = (irLookup τ u).map ldPolOfBool := by
  induction τ with
  | nil => simp [irmLookup, irLookup, irmBoolAnnot]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      by_cases hvu : v = u
      · simp [irmLookup, irLookup, irmBoolAnnot, beq_iff_eq.mpr hvu]
      · dsimp only [irmLookup, irLookup, irmBoolAnnot] at ih ⊢
        simp only [List.map_cons, List.find?, beq_false_of_ne hvu]; exact ih

/-- Lookup characterization for prefix `filterMap` annotations on a `Nodup` prefix. -/
theorem irmLookup_filterMap_prefix (P : Prefix) (hnd : (prefixVars P).Nodup)
    (p : Quant × Nat → Bool) (f : Quant × Nat → Option LDPol) (u : Nat) :
    irmLookup (P.filterMap fun qv => if p qv then (f qv).map (qv.2, ·) else none) u =
      match P.find? (fun qv => qv.2 == u) with
      | some qv => if p qv then f qv else none
      | none => none := by
  induction P with
  | nil => simp [irmLookup]
  | cons hd rest ih =>
      obtain ⟨hnotin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      dsimp only [List.filterMap, List.find?]
      by_cases hwu : w = u
      · subst hwu
        simp only [beq_self_eq_true]
        by_cases hp : p (q, w) = true
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none =>
              rw [Option.map_none]
              have hnone : rest.find? (fun qv => qv.2 == w) = none := by
                rw [List.find?_eq_none]; intro qv hqv hbeq
                exact hnotin (List.mem_map.mpr ⟨qv, hqv, beq_iff_eq.mp hbeq⟩)
              rw [ih hrest_nd, hnone]
          | some pol => simp [irmLookup]
        · simp only [Bool.eq_false_of_ne_true hp, Bool.false_eq_true, ↓reduceIte]
          have hnone : rest.find? (fun qv => qv.2 == w) = none := by
            rw [List.find?_eq_none]; intro qv hqv hbeq
            exact hnotin (List.mem_map.mpr ⟨qv, hqv, beq_iff_eq.mp hbeq⟩)
          rw [ih hrest_nd, hnone]
      · simp only [beq_false_of_ne hwu]
        by_cases hp : p (q, w) = true
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none => rw [Option.map_none]; exact ih hrest_nd
          | some pol =>
              rw [Option.map_some]
              dsimp only [irmLookup, List.find?]
              simp only [beq_false_of_ne hwu]
              exact ih hrest_nd
        · simp only [Bool.eq_false_of_ne_true hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest_nd

private theorem prefix_find?_eq_quantOf (P : Prefix) (u : Nat) :
    P.find? (fun qv => qv.2 == u) = (quantOf P u).map (fun q => (q, u)) := by
  induction P with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, w⟩
      dsimp only [List.find?, quantOf]
      by_cases hwu : w = u
      · subst hwu; simp
      · have huw : u ≠ w := fun h => hwu h.symm
        simp only [beq_false_of_ne hwu, huw, ↓reduceIte]; exact ih

/-- Lookup characterization of `irmCanonAnnot` on any `Nodup` prefix. -/
theorem irmLookup_irmCanonAnnot (P : Prefix) (hnd : (prefixVars P).Nodup)
    (x u : Nat) (τ : List (Nat × LDPol)) :
    irmLookup (irmCanonAnnot P x τ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then irmLookup τ u else none := by
  dsimp only [irmCanonAnnot]
  rw [irmLookup_filterMap_prefix P hnd _ _ u, prefix_find?_eq_quantOf]
  cases hq : quantOf P u with
  | none => simp [isUnivVar, hq]
  | some q => cases q <;> simp [isUnivVar, hq]

/-- Lookup characterization of `irmMergeAnnot` on any `Nodup` prefix. -/
theorem irmLookup_irmMergeAnnot (P : Prefix) (hnd : (prefixVars P).Nodup)
    (x u : Nat) (τ₁ τ₂ : List (Nat × LDPol)) :
    irmLookup (irmMergeAnnot P x τ₁ τ₂) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then
        match irmLookup τ₁ u, irmLookup τ₂ u with
        | some p₁, some p₂ => some (mergeLDPol p₁ p₂)
        | _, _ => none
      else none := by
  have hrew : irmMergeAnnot P x τ₁ τ₂ =
      P.filterMap (fun qv =>
        if (qv.1 == .univ && decide (levelOf P qv.2 < levelOf P x)) then
          (match irmLookup τ₁ qv.2, irmLookup τ₂ qv.2 with
           | some p₁, some p₂ => some (mergeLDPol p₁ p₂)
           | _, _ => none).map (qv.2, ·)
        else none) := by
    dsimp only [irmMergeAnnot]
    refine List.filterMap_congr fun qv _ => ?_
    rcases qv with ⟨q, w⟩
    by_cases hc : (q == .univ && decide (levelOf P w < levelOf P x)) = true
    · simp only [hc, ↓reduceIte]
      cases irmLookup τ₁ w <;> cases irmLookup τ₂ w <;> rfl
    · simp [Bool.eq_false_of_ne_true hc]
  rw [hrew, irmLookup_filterMap_prefix P hnd _ _ u, prefix_find?_eq_quantOf]
  cases hq : quantOf P u with
  | none => simp [isUnivVar, hq]
  | some q => cases q <;> simp [isUnivVar, hq]

/-- Membership in a `Nodup` prefix implies exact `quantOf` recovery. -/
theorem quantOf_eq_some_of_mem {P : Prefix} (hnd : (prefixVars P).Nodup) {q : Quant} {u : Nat}
    (hm : (q, u) ∈ P) : quantOf P u = some q := by
  induction P with
  | nil => cases hm
  | cons hd rest ih =>
      obtain ⟨hnotin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q', w⟩
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with hq hw; subst hq hw; simp [quantOf]
      · have huw : u ≠ w := fun h => hnotin (h ▸ List.mem_map.mpr ⟨(q, u), hmem, rfl⟩)
        dsimp only [quantOf]; simp only [huw, ↓reduceIte]; exact ih hrest_nd hmem

/-- Extensional equality for `irmCanonAnnot` on a `Nodup` prefix. -/
theorem irmCanonAnnot_ext {P : Prefix} (hnd : (prefixVars P).Nodup) (x : Nat)
    (τ₁ τ₂ : List (Nat × LDPol))
    (h : ∀ u, isUnivVar P u = true → levelOf P u < levelOf P x → irmLookup τ₁ u = irmLookup τ₂ u) :
    irmCanonAnnot P x τ₁ = irmCanonAnnot P x τ₂ := by
  dsimp only [irmCanonAnnot]
  refine List.filterMap_congr fun qv hqv => ?_
  rcases qv with ⟨q, u⟩
  by_cases hc : (q == .univ && decide (levelOf P u < levelOf P x)) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have hu : isUnivVar P u = true := by
      simp [isUnivVar, quantOf_eq_some_of_mem hnd (hc.1 ▸ hqv)]
    rw [h u hu hc.2]
  · simp [Bool.eq_false_of_ne_true hc]

/-- Idempotence of `irmCanonAnnot` on a `Nodup` prefix. -/
theorem irmCanonAnnot_idemp {P : Prefix} (hnd : (prefixVars P).Nodup) (x : Nat)
    (τ : List (Nat × LDPol)) :
    irmCanonAnnot P x (irmCanonAnnot P x τ) = irmCanonAnnot P x τ := by
  apply irmCanonAnnot_ext hnd
  intro u hu hlt
  rw [irmLookup_irmCanonAnnot P hnd x u τ, hu, decide_eq_true hlt]; rfl

/-- `irmMergeAnnot` always returns a canonical annotation on a `Nodup` prefix. -/
theorem irmCanonAnnot_irmMergeAnnot {P : Prefix} (hnd : (prefixVars P).Nodup) (x : Nat)
    (τ₁ τ₂ : List (Nat × LDPol)) :
    irmCanonAnnot P x (irmMergeAnnot P x τ₁ τ₂) = irmMergeAnnot P x τ₁ τ₂ := by
  conv_lhs => dsimp only [irmCanonAnnot]
  conv_rhs => dsimp only [irmMergeAnnot]
  refine List.filterMap_congr fun qv hqv => ?_
  rcases qv with ⟨q, u⟩
  by_cases hc : (q == .univ && decide (levelOf P u < levelOf P x)) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have hu : isUnivVar P u = true := by
      simp [isUnivVar, quantOf_eq_some_of_mem hnd (hc.1 ▸ hqv)]
    rw [irmLookup_irmMergeAnnot P hnd x u τ₁ τ₂, hu, decide_eq_true hc.2]
    simp only [Bool.and_self, ↓reduceIte]
    cases irmLookup τ₁ u <;> cases irmLookup τ₂ u <;> rfl
  · simp [Bool.eq_false_of_ne_true hc]

/-- Domain equality of two canonical `IR(M)` annotations is equivalent to pointwise `isSome`
agreement under `irmLookup`. -/
theorem irmCanonAnnot_dom_eq_of_isSome {P : Prefix} (_hnd : (prefixVars P).Nodup) (x : Nat)
    {τ₁ τ₂ : List (Nat × LDPol)}
    (h1 : τ₁ = irmCanonAnnot P x τ₁) (h2 : τ₂ = irmCanonAnnot P x τ₂)
    (hdom : ∀ u, (irmLookup τ₁ u).isSome ↔ (irmLookup τ₂ u).isSome) :
    τ₁.map Prod.fst = τ₂.map Prod.fst := by
  rw [h1, h2]
  dsimp only [irmCanonAnnot]
  suffices hgen : ∀ (Q : Prefix),
      (Q.filterMap fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₁ u).map (u, ·)
        else none).map Prod.fst =
      (Q.filterMap fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₂ u).map (u, ·)
        else none).map Prod.fst from hgen P
  intro Q
  induction Q with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨q, u⟩
      dsimp only [List.filterMap]
      by_cases hc : (q == .univ && decide (levelOf P u < levelOf P x)) = true
      · simp only [hc, ↓reduceIte]
        have hd := hdom u
        cases hl1 : irmLookup τ₁ u <;> cases hl2 : irmLookup τ₂ u
        · exact ih
        · rw [hl1, hl2] at hd; simp at hd
        · rw [hl1, hl2] at hd; simp at hd
        · exact congrArg (u :: ·) ih
      · simp only [Bool.eq_false_of_ne_true hc, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- **BCMS17 Definition 2.1 (`irmAnnotSub`):**
Annotation `τ` is subsumed by `σ` (`τ ≼ σ`) for variable `x` iff both are canonical for `x`,
they share the exact same domain, and every `c/u ∈ τ` has `d/u ∈ σ` with `ldPolSub c d`. -/
def irmAnnotSub (P : Prefix) (x : Nat) (τ σ : List (Nat × LDPol)) : Prop :=
  τ = irmCanonAnnot P x τ ∧
  σ = irmCanonAnnot P x σ ∧
  (∀ u : Nat,
    ((irmLookup τ u).isSome ↔ (irmLookup σ u).isSome) ∧
    (∀ p q, irmLookup τ u = some p → irmLookup σ u = some q → ldPolSub p q))

/-- Reflexivity of `irmAnnotSub` on canonical annotations. -/
theorem irmAnnotSub_refl {P : Prefix} {x : Nat} {τ : List (Nat × LDPol)}
    (hcan : τ = irmCanonAnnot P x τ) : irmAnnotSub P x τ τ :=
  ⟨hcan, hcan, fun _ => ⟨Iff.rfl, fun _ _ h1 h2 => by rw [h1] at h2; injection h2 with heq; exact Or.inl heq⟩⟩

/-- Transitivity of `irmAnnotSub`. -/
theorem irmAnnotSub_trans {P : Prefix} {x : Nat} {τ₁ τ₂ τ₃ : List (Nat × LDPol)}
    (h12 : irmAnnotSub P x τ₁ τ₂) (h23 : irmAnnotSub P x τ₂ τ₃) : irmAnnotSub P x τ₁ τ₃ := by
  refine ⟨h12.1, h23.2.1, fun u => ⟨(h12.2.2 u).1.trans (h23.2.2 u).1, fun p r hp hr => ?_⟩⟩
  have h2some : (irmLookup τ₂ u).isSome = true := (h12.2.2 u).1.mp (by simp [hp])
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h2some
  exact ldPolSub_trans ((h12.2.2 u).2 p q hp hq) ((h23.2.2 u).2 q r hq hr)

/-- Any `irmAnnotSub` pair automatically satisfies `irmSameDomain`. -/
theorem irmSameDomain_of_annotSub {P : Prefix} (hnd : (prefixVars P).Nodup) {x : Nat}
    {τ σ : List (Nat × LDPol)} (h : irmAnnotSub P x τ σ) : irmSameDomain P x τ σ = true := by
  dsimp only [irmSameDomain]
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨⟨h.1, h.2.1⟩, irmCanonAnnot_dom_eq_of_isSome hnd x h.1 h.2.1 (fun u => (h.2.2 u).1)⟩

/-- Monotonicity of `AMerge` (`irmMergeAnnot`) under `irmAnnotSub`: if `τ₁ ≼ σ` and `τ₂ ≼ σ`,
then `AMerge(τ₁, τ₂) ≼ σ` (and `τ₁, τ₂` satisfy `irmSameDomain`). -/
theorem irmAnnotSub_merge_into {P : Prefix} (hnd : (prefixVars P).Nodup) {x : Nat}
    {τ₁ τ₂ σ : List (Nat × LDPol)}
    (h₁ : irmAnnotSub P x τ₁ σ) (h₂ : irmAnnotSub P x τ₂ σ) :
    irmSameDomain P x τ₁ τ₂ = true ∧ irmAnnotSub P x (irmMergeAnnot P x τ₁ τ₂) σ := by
  have hdom12 : ∀ u, (irmLookup τ₁ u).isSome ↔ (irmLookup τ₂ u).isSome := fun u =>
    (h₁.2.2 u).1.trans (h₂.2.2 u).1.symm
  refine ⟨?_, ?_, h₁.2.1, fun u => ?_⟩
  · dsimp only [irmSameDomain]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨⟨h₁.1, h₂.1⟩, irmCanonAnnot_dom_eq_of_isSome hnd x h₁.1 h₂.1 hdom12⟩
  · exact (irmCanonAnnot_irmMergeAnnot hnd x τ₁ τ₂).symm
  · rw [irmLookup_irmMergeAnnot P hnd x u τ₁ τ₂]
    by_cases hc : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = true
    · simp only [hc, ↓reduceIte]
      constructor
      · cases hl1 : irmLookup τ₁ u with
        | none =>
            have hs : (irmLookup σ u).isSome = false := by
              cases h : (irmLookup σ u).isSome
              · rfl
              · have := (h₁.2.2 u).1.mpr h; simp [hl1] at this
            simp [hs]
        | some p₁ =>
            have h2s : (irmLookup τ₂ u).isSome = true := (hdom12 u).mp (by simp [hl1])
            obtain ⟨p₂, hl2⟩ := Option.isSome_iff_exists.mp h2s
            have hss : (irmLookup σ u).isSome = true := (h₁.2.2 u).1.mp (by simp [hl1])
            simp [hl2, hss]
      · intro p q hp hq
        cases hl1 : irmLookup τ₁ u with
        | none => rw [hl1] at hp; cases hp
        | some p₁ =>
            cases hl2 : irmLookup τ₂ u with
            | none => rw [hl1, hl2] at hp; cases hp
            | some p₂ =>
                rw [hl1, hl2] at hp; injection hp with hp_eq; subst hp_eq
                have hs1 := (h₁.2.2 u).2 p₁ q hl1 hq
                have hs2 := (h₂.2.2 u).2 p₂ q hl2 hq
                have hm := ldPolSub_mergeLDPol_mono hs1 hs2
                cases q <;> simpa [mergeLDPol] using hm
    · have hcf : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = false :=
        Bool.eq_false_of_ne_true hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hnone : irmLookup σ u = none := by
        rw [h₁.2.1, irmLookup_irmCanonAnnot P hnd x u σ, hcf]; rfl
      simp [hnone]

/-- General monotonicity of `AMerge` (`irmMergeAnnot`): if `τ₁ ≼ σ₁`, `τ₂ ≼ σ₂`, and
`irmSameDomain P x σ₁ σ₂ = true`, then `AMerge(τ₁, τ₂) ≼ AMerge(σ₁, σ₂)`. -/
theorem irmAnnotSub_merge_mono {P : Prefix} (hnd : (prefixVars P).Nodup) {x : Nat}
    {τ₁ τ₂ σ₁ σ₂ : List (Nat × LDPol)}
    (h₁ : irmAnnotSub P x τ₁ σ₁) (h₂ : irmAnnotSub P x τ₂ σ₂)
    (hdomS : ∀ u, (irmLookup σ₁ u).isSome ↔ (irmLookup σ₂ u).isSome) :
    irmAnnotSub P x (irmMergeAnnot P x τ₁ τ₂) (irmMergeAnnot P x σ₁ σ₂) := by
  refine ⟨(irmCanonAnnot_irmMergeAnnot hnd x τ₁ τ₂).symm,
    (irmCanonAnnot_irmMergeAnnot hnd x σ₁ σ₂).symm, fun u => ?_⟩
  rw [irmLookup_irmMergeAnnot P hnd x u τ₁ τ₂, irmLookup_irmMergeAnnot P hnd x u σ₁ σ₂]
  by_cases hc : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = true
  · simp only [hc, ↓reduceIte]
    constructor
    · cases h1 : irmLookup τ₁ u with
      | none =>
          have hs1 : irmLookup σ₁ u = none := by
            cases h : irmLookup σ₁ u
            · rfl
            · exfalso; have := (h₁.2.2 u).1.mpr (by simp [h]); simp [h1] at this
          simp [hs1]
      | some p₁ =>
          obtain ⟨q₁, hq1⟩ := Option.isSome_iff_exists.mp ((h₁.2.2 u).1.mp (by simp [h1]))
          obtain ⟨q₂, hq2⟩ := Option.isSome_iff_exists.mp ((hdomS u).mp (by simp [hq1]))
          obtain ⟨p₂, hp2⟩ := Option.isSome_iff_exists.mp ((h₂.2.2 u).1.mpr (by simp [hq2]))
          simp [hp2, hq1, hq2]
    · intro p q hp hq
      cases h1 : irmLookup τ₁ u with
      | none => rw [h1] at hp; cases hp
      | some p₁ =>
          cases h2 : irmLookup τ₂ u with
          | none => rw [h1, h2] at hp; cases hp
          | some p₂ =>
              cases hs1 : irmLookup σ₁ u with
              | none => rw [hs1] at hq; cases hq
              | some q₁ =>
                  cases hs2 : irmLookup σ₂ u with
                  | none => rw [hs1, hs2] at hq; cases hq
                  | some q₂ =>
                      rw [h1, h2] at hp; rw [hs1, hs2] at hq
                      injection hp with hp'; injection hq with hq'; subst hp' hq'
                      exact ldPolSub_mergeLDPol_mono ((h₁.2.2 u).2 p₁ q₁ h1 hs1)
                        ((h₂.2.2 u).2 p₂ q₂ h2 hs2)
  · simp [Bool.eq_false_of_ne_true hc]

/-- Booleanize an `IR(M)` annotation by mapping `.star ↦ false` (`0/u`), as in BCMS17 Thm 3.4. -/
def irmBoolify (ξ : List (Nat × LDPol)) : List (Nat × Bool) :=
  ξ.map fun (u, p) => (u, match p with | .pos => true | .neg => false | .star => false)

/-- Lookup in `irmBoolAnnot (irmBoolify ξ)` matches `irmLookup ξ` domain-for-domain and is
pointwise subsumed by `irmLookup ξ`. -/
theorem irmLookup_irmBoolify (ξ : List (Nat × LDPol)) (u : Nat) :
    ((irmLookup (irmBoolAnnot (irmBoolify ξ)) u).isSome ↔ (irmLookup ξ u).isSome) ∧
    (∀ p q, irmLookup (irmBoolAnnot (irmBoolify ξ)) u = some p →
      irmLookup ξ u = some q → ldPolSub p q) := by
  induction ξ with
  | nil => simp [irmBoolify, irmBoolAnnot, irmLookup]
  | cons hd tl ih =>
      rcases hd with ⟨v, r⟩
      simp only [irmBoolify, irmBoolAnnot, List.map_cons, irmLookup, List.find?] at ih ⊢
      by_cases hvu : v = u
      · subst hvu
        refine ⟨by simp, fun p q hp hq => ?_⟩
        simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hp hq
        subst hp hq
        cases r <;> simp [ldPolOfBool, ldPolSub]
      · simp only [beq_false_of_ne hvu]
        exact ih

/-- Monotonicity of `irmInstAnnotLD` under `irmAnnotSub` and domain-matched extension subsumption. -/
theorem irmAnnotSub_instLD {P : Prefix} (hnd : (prefixVars P).Nodup) {x : Nat}
    {τ₁ τ₂ σ₁ σ₂ : List (Nat × LDPol)}
    (hτ : irmAnnotSub P x τ₁ τ₂)
    (hσ : ∀ u, ((irmLookup σ₁ u).isSome ↔ (irmLookup σ₂ u).isSome) ∧
      (∀ p q, irmLookup σ₁ u = some p → irmLookup σ₂ u = some q → ldPolSub p q)) :
    irmAnnotSub P x (irmInstAnnotLD P x τ₁ σ₁) (irmInstAnnotLD P x τ₂ σ₂) := by
  refine ⟨(irmCanonAnnot_idemp hnd x _).symm, (irmCanonAnnot_idemp hnd x _).symm, fun u => ?_⟩
  dsimp only [irmInstAnnotLD]
  rw [irmLookup_irmCanonAnnot P hnd x u, irmLookup_irmCanonAnnot P hnd x u]
  by_cases hc : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = true
  · simp only [hc, ↓reduceIte, irmLookup_append]
    cases hl1 : irmLookup τ₁ u with
    | none =>
        have hl2 : irmLookup τ₂ u = none := by
          cases h : irmLookup τ₂ u
          · rfl
          · exfalso; have := (hτ.2.2 u).1.mpr (by simp [h]); simp [hl1] at this
        simp only [hl2]
        exact hσ u
    | some p₁ =>
        obtain ⟨p₂, hl2⟩ := Option.isSome_iff_exists.mp ((hτ.2.2 u).1.mp (by simp [hl1]))
        refine ⟨by simp [hl2], fun p q hp hq => ?_⟩
        simp only [hl2] at hq
        injection hp with hp'; injection hq with hq'; subst hp' hq'
        exact (hτ.2.2 u).2 p₁ p₂ hl1 hl2
  · simp [Bool.eq_false_of_ne_true hc]

/-- Monotonicity of Boolean instantiation `irmInstAnnot` under `irmAnnotSub`. -/
theorem irmAnnotSub_inst {P : Prefix} (hnd : (prefixVars P).Nodup) {x : Nat}
    {τ₁ τ₂ : List (Nat × LDPol)} (hτ : irmAnnotSub P x τ₁ τ₂) (ξ : List (Nat × Bool)) :
    irmAnnotSub P x (irmInstAnnot P x τ₁ ξ) (irmInstAnnot P x τ₂ ξ) :=
  irmAnnotSub_instLD hnd hτ (fun u => ⟨Iff.rfl, fun p q hp hq => by
    rw [hp] at hq; injection hq with heq; exact Or.inl heq⟩)

/-- Pivot annotation decomposition for BCMS17 Theorem 3.4: given a valid `IR(M)` resolution split
`τ ∪ ξ` (`τ` Boolean, `dom(τ) ∩ dom(ξ) = ∅`) and `annot' ≼ canon(τ ∪ ξ)`, extracting the
`dom(ξ)` restriction `ξ₁` of `annot'` gives `ξ₁ ≼ ξ` and `annot' = canon(τ ∪ ξ₁)`. -/
theorem irmPivot_decomp {P : Prefix} (hnd : (prefixVars P).Nodup) {v : Nat}
    {τ : List (Nat × Bool)} {ξ σ annot' : List (Nat × LDPol)}
    (hdok : irmResolveDomainsOK P v τ ξ σ = true)
    (hsub : irmAnnotSub P v annot' (irmCanonAnnot P v (irmBoolAnnot τ ++ ξ))) :
    ∃ ξ₁ : List (Nat × LDPol),
      irmAnnotSub P v ξ₁ ξ ∧
      annot' = irmCanonAnnot P v (irmBoolAnnot τ ++ ξ₁) := by
  dsimp only [irmResolveDomainsOK] at hdok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hdok
  obtain ⟨⟨⟨⟨hτ_can, hξ_can⟩, _⟩, hτ_disj⟩, _⟩ := hdok
  let ξ₁ : List (Nat × LDPol) :=
    irmCanonAnnot P v (ξ.filterMap fun (u, _) => (irmLookup annot' u).map (u, ·))
  have hξ1_lookup : ∀ u, irmLookup ξ₁ u =
      if (irmLookup ξ u).isSome then irmLookup annot' u else none := by
    intro u
    dsimp only [ξ₁]
    rw [irmLookup_irmCanonAnnot P hnd v u]
    by_cases hc : (isUnivVar P u && decide (levelOf P u < levelOf P v)) = true
    · simp only [hc, ↓reduceIte]
      have hfm : ∀ (l : List (Nat × LDPol)),
          irmLookup (l.filterMap fun (w, _) => (irmLookup annot' w).map (w, ·)) u =
            if (irmLookup l u).isSome then irmLookup annot' u else none := by
        intro l
        induction l with
        | nil => simp [irmLookup]
        | cons hd tl ih =>
            rcases hd with ⟨w, r⟩
            dsimp only [List.filterMap]
            by_cases hwu : w = u
            · subst hwu
              have hls : (irmLookup ((w, r) :: tl) w).isSome = true := by
                simp [irmLookup, List.find?]
              rw [hls]; simp only [↓reduceIte]
              cases hlu : irmLookup annot' w with
              | none =>
                  rw [Option.map_none]
                  have h1 : irmLookup (tl.filterMap fun (w', _) =>
                      (irmLookup annot' w').map (w', ·)) w =
                    if (irmLookup tl w).isSome then irmLookup annot' w else none := ih
                  rw [hlu] at h1; simpa using h1
              | some pol =>
                  rw [Option.map_some]; simp [irmLookup, List.find?]
            · cases hlw : irmLookup annot' w with
              | none =>
                  rw [Option.map_none]
                  have hne : (irmLookup ((w, r) :: tl) u).isSome = (irmLookup tl u).isSome := by
                    simp [irmLookup, List.find?, beq_false_of_ne hwu]
                  rw [hne]; exact ih
              | some pol =>
                  rw [Option.map_some]
                  have hne : (irmLookup ((w, r) :: tl) u).isSome = (irmLookup tl u).isSome := by
                    simp [irmLookup, List.find?, beq_false_of_ne hwu]
                  rw [hne]
                  dsimp only [irmLookup, List.find?] at ih ⊢
                  simp only [beq_false_of_ne hwu]; exact ih
      exact hfm ξ
    · have hcf : (isUnivVar P u && decide (levelOf P u < levelOf P v)) = false :=
        Bool.eq_false_of_ne_true hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      have hnone : irmLookup ξ u = none := by
        rw [hξ_can, irmLookup_irmCanonAnnot P hnd v u ξ, hcf]; rfl
      simp [hnone]
  have hτ_ξ_disj : ∀ u, (irLookup τ u).isSome = true → irmLookup ξ u = none := by
    intro u hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    have hmem : (u, b) ∈ τ := by
      dsimp only [irLookup] at hb
      cases hf : τ.find? (fun p => p.1 == u) with
      | none => rw [hf] at hb; cases hb
      | some p =>
          rw [hf] at hb; injection hb with hpb
          have h1 := List.mem_of_find?_eq_some hf
          have h2 : p.1 = u := by simpa using List.find?_some hf
          cases p; dsimp at h2 hpb; subst h2 hpb; exact h1
    have hall := List.all_eq_true.mp hτ_disj (u, b) hmem
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
    exact hall.1
  refine ⟨ξ₁, ⟨(irmCanonAnnot_idemp hnd v _).symm, hξ_can, fun u => ?_⟩, ?_⟩
  · rw [hξ1_lookup u]
    cases hlu : irmLookup ξ u with
    | none => simp
    | some q =>
        simp only [Option.isSome_some, ↓reduceIte, iff_true]
        have hcan_some : isUnivVar P u = true ∧ levelOf P u < levelOf P v := by
          rw [hξ_can, irmLookup_irmCanonAnnot P hnd v u ξ] at hlu
          by_cases hc : (isUnivVar P u && decide (levelOf P u < levelOf P v)) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc
          · rw [Bool.eq_false_of_ne_true hc] at hlu; cases hlu
        have hτ_none : irLookup τ u = none := by
          cases h : irLookup τ u
          · rfl
          · exfalso; have := hτ_ξ_disj u (by simp [h]); rw [this] at hlu; cases hlu
        have htar : irmLookup (irmCanonAnnot P v (irmBoolAnnot τ ++ ξ)) u = some q := by
          rw [irmLookup_irmCanonAnnot P hnd v u, hcan_some.1, decide_eq_true hcan_some.2]
          simp only [Bool.and_self, ↓reduceIte, irmLookup_append, irmLookup_irmBoolAnnot, hτ_none]
          exact hlu
        have hs' : (irmLookup annot' u).isSome = true := (hsub.2.2 u).1.mpr (by simp [htar])
        refine ⟨hs', fun p q' hp hq' => ?_⟩
        injection hq' with hqq; subst hqq
        exact (hsub.2.2 u).2 p q hp htar
  · rw [hsub.1]
    apply irmCanonAnnot_ext hnd
    intro u hu hlt
    rw [irmLookup_append, irmLookup_irmBoolAnnot, hξ1_lookup u]
    cases hτu : irLookup τ u with
    | some b =>
        have htar : irmLookup (irmCanonAnnot P v (irmBoolAnnot τ ++ ξ)) u = some (ldPolOfBool b) := by
          rw [irmLookup_irmCanonAnnot P hnd v u, hu, decide_eq_true hlt]
          simp only [Bool.and_self, ↓reduceIte, irmLookup_append, irmLookup_irmBoolAnnot, hτu]; rfl
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((hsub.2.2 u).1.mpr (by simp [htar]))
        have hsub_p := (hsub.2.2 u).2 p (ldPolOfBool b) hp htar
        have hp_eq : p = ldPolOfBool b := by
          rcases hsub_p with rfl | hst
          · rfl
          · cases b <;> cases hst
        simp [hp, hp_eq]
    | none =>
        dsimp only [Option.map_none]
        cases hξu : irmLookup ξ u with
        | some q => simp
        | none =>
            have htar : irmLookup (irmCanonAnnot P v (irmBoolAnnot τ ++ ξ)) u = none := by
              rw [irmLookup_irmCanonAnnot P hnd v u, hu, decide_eq_true hlt]
              simp only [Bool.and_self, ↓reduceIte, irmLookup_append, irmLookup_irmBoolAnnot, hτu, hξu]; rfl
            cases ha : irmLookup annot' u with
            | none => rfl
            | some p =>
                exfalso; have := (hsub.2.2 u).1.mp (by simp [ha]); simp [htar] at this

/-- Preserving `irmResolveDomainsOK` when replacing `ξ` and `σ` by subsumed annotations `ξ₁ ≼ ξ`
and `σ₁ ≼ σ`. -/
theorem irmResolveDomainsOK_of_annotSub {P : Prefix} {v : Nat}
    {τ : List (Nat × Bool)} {ξ σ ξ₁ σ₁ : List (Nat × LDPol)}
    (hdok : irmResolveDomainsOK P v τ ξ σ = true)
    (hξ : irmAnnotSub P v ξ₁ ξ) (hσ : irmAnnotSub P v σ₁ σ) :
    irmResolveDomainsOK P v τ ξ₁ σ₁ = true := by
  dsimp only [irmResolveDomainsOK] at hdok ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hdok ⊢
  obtain ⟨⟨⟨⟨hτ_can, _⟩, _⟩, hτ_disj⟩, hξ_disj⟩ := hdok
  have hnone_sub : ∀ {a b : List (Nat × LDPol)},
      (∀ u, (irmLookup a u).isSome ↔ (irmLookup b u).isSome) →
      ∀ u, (irmLookup b u).isNone = true → (irmLookup a u).isNone = true := by
    intro a b hdom u hbn
    cases ha : irmLookup a u with
    | none => rfl
    | some p =>
        have hbs := (hdom u).mp (by simp [ha])
        rw [Option.isNone_iff_eq_none.mp hbn] at hbs; cases hbs
  refine ⟨⟨⟨⟨hτ_can, hξ.1⟩, hσ.1⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]; intro p hp
    have h1 := List.all_eq_true.mp hτ_disj p hp
    rw [Bool.and_eq_true] at h1 ⊢
    exact ⟨hnone_sub (fun u => (hξ.2.2 u).1) p.1 h1.1,
      hnone_sub (fun u => (hσ.2.2 u).1) p.1 h1.2⟩
  · rw [List.all_eq_true]; intro p hp
    have h1s : (irmLookup ξ₁ p.1).isSome = true := by
      dsimp only [irmLookup]
      rw [Option.isSome_iff_exists]
      have hne : (ξ₁.find? (fun q => q.1 == p.1)).isSome = true :=
        List.find?_isSome.mpr ⟨p, hp, beq_self_eq_true p.1⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hne
      exact ⟨q.2, by rw [hq]; rfl⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hξ.2.2 p.1).1.mp h1s)
    have hmem_ξ : (p.1, q) ∈ ξ := by
      dsimp only [irmLookup] at hq
      cases hf : ξ.find? (fun r => r.1 == p.1) with
      | none => rw [hf] at hq; cases hq
      | some r =>
          rw [hf] at hq; injection hq with hrq
          have hr1 : r.1 = p.1 := by simpa using List.find?_some hf
          have hmr := List.mem_of_find?_eq_some hf
          cases r; dsimp at hr1 hrq; subst hr1 hrq; exact hmr
    exact hnone_sub (fun u => (hσ.2.2 u).1) p.1 (List.all_eq_true.mp hξ_disj (p.1, q) hmem_ξ)

/-- **BCMS17 Definition 2.1 Literal Subsumption (`irmLitSub`):**
`l₁ ≼ l₂` iff `l₁.var = l₂.var`, `l₁.sign = l₂.sign`, and `l₁.annot ≼ l₂.annot`. -/
def irmLitSub (P : Prefix) (l₁ l₂ : IRMLit) : Prop :=
  l₁.var = l₂.var ∧ l₁.sign = l₂.sign ∧ irmAnnotSub P l₁.var l₁.annot l₂.annot

/-- **BCMS17 Definition 2.1 Injective Clause Subsumption (`irmClauseSub`):**
`C ≼ D` iff there exists a map `f : IRMLit → IRMLit` that is injective on `C` and maps every
literal `l ∈ C` to `f l ∈ D` with `irmLitSub P l (f l)`. -/
def irmClauseSub (P : Prefix) (C D : IRMClause) : Prop :=
  ∃ f : IRMLit → IRMLit,
    (∀ l ∈ C, f l ∈ D ∧ irmLitSub P l (f l)) ∧
    (∀ l₁ ∈ C, ∀ l₂ ∈ C, f l₁ = f l₂ → l₁ = l₂)

/-- Reflexivity of `irmClauseSub` on well-formed `IRMClause`s. -/
theorem irmClauseSub_refl {P : Prefix} {C : IRMClause} (hwf : irmClauseWF P C = true) :
    irmClauseSub P C C := by
  refine ⟨id, fun l hl => ⟨hl, rfl, rfl, irmAnnotSub_refl ?_⟩, fun _ _ _ _ h => h⟩
  have h1 := List.all_eq_true.mp hwf l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.2

/-- Empty-clause subsumption collapses `C` to `[]`. -/
theorem irmClauseSub_nil_iff {P : Prefix} {C : IRMClause} : irmClauseSub P C [] ↔ C = [] := by
  constructor
  · rintro ⟨f, hmap, _⟩
    cases C with
    | nil => rfl
    | cons l _ => exfalso; exact List.not_mem_nil (hmap l List.mem_cons_self).1
  · rintro rfl; exact ⟨id, fun _ h => by { cases h }, fun _ h => by { cases h }⟩

/-- Invariance of `irmClauseSub` under extensional literal-set equality `irmClauseEq`. -/
theorem irmClauseSub_of_eq {P : Prefix} {C₁ C₂ D₁ D₂ : IRMClause}
    (hC : irmClauseEq C₁ C₂ = true) (hD : irmClauseEq D₁ D₂ = true)
    (hsub : irmClauseSub P C₁ D₁) : irmClauseSub P C₂ D₂ := by
  dsimp only [irmClauseEq] at hC hD
  rw [Bool.and_eq_true] at hC hD
  have hC21 : ∀ l ∈ C₂, l ∈ C₁ := fun l hl => of_decide_eq_true (List.all_eq_true.mp hC.2 l hl)
  have hD12 : ∀ l ∈ D₁, l ∈ D₂ := fun l hl => of_decide_eq_true (List.all_eq_true.mp hD.1 l hl)
  obtain ⟨f, hmap, hinj⟩ := hsub
  exact ⟨f, fun l hl => ⟨hD12 _ (hmap l (hC21 l hl)).1, (hmap l (hC21 l hl)).2⟩,
    fun l₁ hl₁ l₂ hl₂ hf => hinj l₁ (hC21 l₁ hl₁) l₂ (hC21 l₂ hl₂) hf⟩

/-! ### Concrete `decide` Witnesses (Definition 2.1 Injectivity, `AMerge`, & Monotone Selector) -/

/-- Exhaustive Boolean check that a clause `C` has NO injective subsumption into `D` when
`|C| = 2`, `C` has two distinct literals, and `|D| = 1`: verifies BCMS17 Definition 2.1
injectivity (`[x^{0/u}, x^{1/u}] ⋠ [x^{*/u}]`) by `decide`. -/
theorem bcms17_def2_1_injectivity_witness :
    let P : Prefix := [(.univ, 0), (.exist, 1)]
    let l0 : IRMLit := ⟨1, true, [(0, .neg)]⟩
    let l1 : IRMLit := ⟨1, true, [(0, .pos)]⟩
    let lStar : IRMLit := ⟨1, true, [(0, .star)]⟩
    l0 ≠ l1 ∧
    irmMergeAnnot P 1 l0.annot l1.annot = lStar.annot ∧
    ¬ irmClauseSub P [l0, l1] [lStar] := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨f, hmap, hinj⟩
  have h1 : f ⟨1, true, [(0, .neg)]⟩ = ⟨1, true, [(0, .star)]⟩ :=
    List.mem_singleton.mp (hmap _ List.mem_cons_self).1
  have h2 : f ⟨1, true, [(0, .pos)]⟩ = ⟨1, true, [(0, .star)]⟩ :=
    List.mem_singleton.mp (hmap _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
  have heq := hinj _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
    (h1.trans h2.symm)
  cases heq

/-- Exhaustive `decide` verification of `AMerge` (`mergeLDPol`) monotonicity across all
`3 ^ 4 = 81` quadruples `(p₁, q₁, p₂, q₂) ∈ {pos, neg, star} ^ 4`. -/
theorem bcms17_amerge_monotone_witness :
    let allP : List LDPol := [.pos, .neg, .star]
    (allP.all fun p₁ => allP.all fun q₁ => allP.all fun p₂ => allP.all fun q₂ =>
      !(ldPolSubB p₁ q₁ && ldPolSubB p₂ q₂) ||
        ldPolSubB (mergeLDPol p₁ p₂) (mergeLDPol q₁ q₂)) = true := by
  decide

/-- Exhaustive `decide` verification of BCMS17 Theorem 3.5's monotone ternary connective
`m(x, g_v, g_w) = (x ∨ g_v) ∧ g_w` vs. the general selector `sel(x, g_v, g_w)`:
1. They differ on `{0, 1} ^ 3` **strictly** at the unique tuple `(x = false, g_v = true, g_w = false)`.
2. `m` is monotone in all three arguments `(x, g_v, g_w)`. -/
theorem bcms17_selector_vs_monotone_gate_witness :
    let sel : Bool → Bool → Bool → Bool := fun x gv gw => if x then gw else gv
    let mon : Bool → Bool → Bool → Bool := fun x gv gw => (x || gv) && gw
    let bs : List Bool := [false, true]
    (bs.all fun x => bs.all fun gv => bs.all fun gw =>
      decide (sel x gv gw != mon x gv gw) ==
        decide (x = false ∧ gv = true ∧ gw = false)) = true ∧
    (bs.all fun x₁ => bs.all fun x₂ => bs.all fun v₁ => bs.all fun v₂ =>
      bs.all fun w₁ => bs.all fun w₂ =>
        !((!x₁ || x₂) && (!v₁ || v₂) && (!w₁ || w₂)) ||
          (!mon x₁ v₁ w₁ || mon x₂ v₂ w₂)) = true := by
  decide

end PNP.BCMS17LQUPlusAndSubsumptionCore
