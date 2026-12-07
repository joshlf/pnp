/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CDCLClauseLearning1UIPCore
import PNP.AtseriasDalmauWidthDuality
import PNP.BoundedWidthCSPResolutionAndSA
import PNP.BSWWidthBoundedResAutomator

/-!
# Atserias–Fichte–Thurley (2011) Bounded-Width Resolution Simulation by CDCL with Restarts

This module formalizes the deterministic guided and randomized oblivious width-`k` Resolution
simulations by Conflict-Driven Clause Learning (`CDCL`) with asserting learning schemes (including
`1-UIP` and `Last-UIP`) and frequent restarts (Atserias, Fichte, & Thurley, *JAIR* 40:353–373,
2011; Pipatsrisawat & Darwiche, *Artificial Intelligence* 175:512–525, 2011):

* **Deterministic Guided Width-`k` Simulation (`aft_cdcl_simulates_width_k_det`,
  `aft_cdcl_simulates_narrowWidth_poly`):** given ANY `AssertingLearningScheme S` (e.g.
  `firstUIPScheme` or `lastUIPDecisionScheme`) and any `DAGResProof cnf` of `narrowWidth π ≤ k`
  (in particular `π.width ≤ k`), `aftGuidedCDCLRefutation S π` constructs a valid
  `CDCLRefutation cnf` with both:
  - `cdclConflicts ≤ π.size * k * (n + 1) + 1` and
  - `cdclConflicts ≤ (2 * n + 1) ^ k * k * (n + 1) + 1` (independent of `|π|` and `|cnf|`!).
* **Randomized / Uniform-Decision `CDCL` with Frequent Restarts (`randomCDCLTrial`,
  `randomCDCLRun`, `aft_random_cdcl_single_trial_hit_prob`, `aft_random_cdcl_expected_trials_le`,
  `aft_random_cdcl_width_k_prob`, `aft_random_cdcl_width_k_whp`):** pure finite counting over
  uniform length-`k` literal sequences `allDecisionTapes n k` (cardinality `(2 * n) ^ k`, zero
  measure-theory stubs!). Completely oblivious to `π`: whenever `cnf` admits a width-`≤ k`
  `DAGRes` refutation, each restart trial strictly advances the AFT potential with probability
  `≥ 1 / (2 * n) ^ k`, yielding:
  - expected stopping time `≤ (Φ_max + 1) * (2 * n) ^ k`,
  - Markov tail `T * failCount(T) ≤ (Φ_max + 1) * (2 * n) ^ k * ((2 * n) ^ k) ^ T`, and
  - exponential high-probability amplification `2 ^ r * failCount(r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀)`
    with `T₀ = 2 * (Φ_max + 1) * (2 * n) ^ k = n ^ {O(k)}`, where every successful random tape
    directly produces a kernel-valid `CDCLRefutation cnf`!
-/

namespace PNP.AFTBoundedWidthCDCLSimulation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.CDCLClauseLearning1UIPCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BoundedWidthCSPResolutionAndSA
open PNP.BSWWidthBoundedResAutomator

/-! ## Section 1: Deterministic Guided Bounded-Width `CDCL` Simulation -/

/-- If `UPAbsorbed db C` already holds, `aftAbsorbLitAux` emits zero steps and zero conflicts. -/
theorem aftAbsorbLitAux_eq_nil_of_upAbsorbedFor {n : Nat} (S : AssertingLearningScheme n)
    {C : Clause n} {lt : Lit n} {db : List (Clause n)}
    (hnd : ((dedupLits C).map Lit.var).Nodup)
    (ha : UPAbsorbedFor db C lt) :
    let others := (dedupLits C).filter (fun p => decide (p ≠ lt))
    ∀ fuel : Nat, aftAbsorbLitAux S others lt fuel db = ([], db) := by
  intro others fuel
  cases fuel with
  | zero => rfl
  | succ f =>
      dsimp only [aftAbsorbLitAux]
      cases hup : upCloseAssign db (n + 1) (seedAssign others) with
      | none => rfl
      | some ρ =>
          obtain ⟨hseed, hq⟩ := upCloseAssign_some_spec_pub (n + 1) hup (by omega)
          have hnd_o : (others.map Lit.var).Nodup := hnd.sublist (List.filter_sublist.map Lit.var)
          have hfo : ∀ p ∈ C, p ≠ lt → p.falsifiedBy ρ = true := fun p hp hne =>
            beq_iff_eq.mpr (hseed p.var (!p.sign) (beq_iff_eq.mp
              (seedAssign_falsifies_of_nodup_vars hnd_o p
                (List.mem_filter.mpr ⟨mem_dedupLits.mpr hp, decide_eq_true hne⟩))))
          have hlt_eq := ha ρ hq hfo
          simp [hlt_eq]

/-- If `UPAbsorbed db C` already holds, `aftAbsorbClause S C db` emits zero steps and leaves `db`
unchanged. -/
theorem aftAbsorbClause_eq_nil_of_upAbsorbed {n : Nat} (S : AssertingLearningScheme n)
    {C : Clause n} {db : List (Clause n)} (ha : UPAbsorbed db C) :
    aftAbsorbClause S C db = ([], db) := by
  dsimp only [aftAbsorbClause]
  have hdup_spec := findDupVarPair_spec_pub (nodup_dedupLits C)
  cases hdup : findDupVarPair? (dedupLits C) with
  | some _ => rfl
  | none =>
      rw [hdup] at hdup_spec
      have haux : ∀ (rem : List (Lit n)), (∀ lt ∈ rem, lt ∈ C) →
          aftAbsorbClauseAux S C rem db = ([], db) := by
        intro rem
        induction rem with
        | nil => intro _; rfl
        | cons lt rest ih =>
            intro hmem
            dsimp only [aftAbsorbClauseAux]
            have h1 := aftAbsorbLitAux_eq_nil_of_upAbsorbedFor S hdup_spec
              (ha.2 lt (hmem lt List.mem_cons_self)) (n + 1)
            rw [h1]
            exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      exact haux (dedupLits C) (fun x hx => mem_dedupLits.mp hx)

/-- Count `.resolve` steps in a `DAGResStep` list. -/
def dagResResolveCount {n : Nat} : List (DAGResStep n) → Nat
  | [] => 0
  | .resolve _ _ _ _ :: ss => 1 + dagResResolveCount ss
  | _ :: ss => dagResResolveCount ss

/-- `dagResResolveCount steps ≤ steps.length`. -/
theorem dagResResolveCount_le_length {n : Nat} (steps : List (DAGResStep n)) :
    dagResResolveCount steps ≤ steps.length := by
  induction steps with
  | nil => exact Nat.le_refl 0
  | cons s ss ih => cases s <;> simp [dagResResolveCount] <;> omega

/-- Walk a `DAGResStep` derivation in topological order under any `AssertingLearningScheme S`,
absorbing each resolvent into strong absorption (`UPAbsorbed`). -/
def aftAbsorbDAGSteps {n : Nat} (S : AssertingLearningScheme n) :
    List (Clause n) → List (DAGResStep n) → List (Clause n) →
    List (CDCLStep n) × List (Clause n) × List (Clause n)
  | prev, [], db => ([], prev, db)
  | prev, s :: ss, db =>
      let res :=
        match s with
        | .axiomClause _ => ([], db)
        | .weaken _ _ => ([], db)
        | .resolve _ _ _ C => aftAbsorbClause S C db
      let rest := aftAbsorbDAGSteps S (prev ++ [s.clause]) ss res.2
      (res.1 ++ rest.1, rest.2.1, rest.2.2)

private theorem list_nodup_insert_card_le {n w : Nat} (seen : List (Clause n))
    (hnd : seen.Nodup) (hcan : ∀ c ∈ seen, IsCanonClause c ∧ c.length ≤ w) :
    seen.length ≤ (2 * n + 1) ^ w :=
  clause_list_length_le seen hnd (fun c hc => (hcan c hc).2)

private theorem upAbsorbed_of_canonSort_eq {n : Nat} {db : List (Clause n)} {c₁ c₂ : Clause n}
    (ha : UPAbsorbed db c₁) (heq : canonSort c₁ = canonSort c₂) : UPAbsorbed db c₂ :=
  upAbsorbed_of_subset ha fun l hl =>
    (mem_canonSort c₂ l).mp (heq ▸ (mem_canonSort c₁ l).mpr hl)

/-- Specification of `aftAbsorbDAGSteps`: tracks both proof-size (`|π| · k · (n + 1)`) and
canonical-clause-count (`(2n + 1)^k · k · (n + 1)`) conflict & step bounds simultaneously! -/
theorem aftAbsorbDAGSteps_spec {n k : Nat} (S : AssertingLearningScheme n) {cnf : CNF n} :
    ∀ (prev : List (Clause n)) (steps : List (DAGResStep n)) (db : List (Clause n))
      (seen : List (Clause n)),
      dagStepsValid cnf prev steps = true →
      steps.all (isNarrowStep k) = true →
      (∀ c ∈ cnf, c ∈ db) →
      (∀ c ∈ prev, UPAbsorbed db c) →
      seen.Nodup →
      (∀ c ∈ seen, IsCanonClause c ∧ c.length ≤ k ∧ UPAbsorbed db c) →
      let out := aftAbsorbDAGSteps S prev steps db
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      out.2.1 = prev ++ steps.map DAGResStep.clause ∧
      cdclConflictCount out.1 ≤ dagResResolveCount steps * (k * (n + 1)) ∧
      cdclConflictCount out.1 ≤ ((2 * n + 1) ^ k - seen.length) * (k * (n + 1)) ∧
      out.1.length ≤ dagResResolveCount steps * (k * (n + 1) * (n + 2)) ∧
      out.1.length ≤ ((2 * n + 1) ^ k - seen.length) * (k * (n + 1) * (n + 2)) ∧
      (∀ c ∈ out.2.1, UPAbsorbed out.2.2 c)
  | prev, [], db, _, _, _, _, hprev, _, _ =>
      ⟨rfl, rfl, rfl, by simp [aftAbsorbDAGSteps], Nat.zero_le _, Nat.zero_le _,
       Nat.zero_le _, Nat.zero_le _, hprev⟩
  | prev, s :: ss, db, seen, hv, hnw, hcnf, hprev, hseen_nd, hseen_ok => by
      simp only [dagStepsValid, List.all_cons, Bool.and_eq_true] at hv hnw
      have hsub_seen_bound : seen.length ≤ (2 * n + 1) ^ k :=
        list_nodup_insert_card_le seen hseen_nd (fun c hc => ⟨(hseen_ok c hc).1, (hseen_ok c hc).2.1⟩)
      cases s with
      | axiomClause c =>
          dsimp only [DAGResStep.isValid] at hv
          have hc_in : c ∈ db := hcnf c (of_decide_eq_true hv.1)
          have hprev' : ∀ d ∈ prev ++ [c], UPAbsorbed db d := fun d hd => by
            rcases List.mem_append.mp hd with h1 | h2
            · exact hprev d h1
            · obtain rfl := List.mem_singleton.mp h2; exact upAbsorbed_of_mem hc_in
          have hih := aftAbsorbDAGSteps_spec S (prev ++ [c]) ss db seen hv.2 hnw.2 hcnf hprev'
            hseen_nd hseen_ok
          simpa [aftAbsorbDAGSteps, dagResResolveCount, DAGResStep.clause, List.append_assoc] using hih
      | weaken idx c =>
          dsimp only [DAGResStep.isValid] at hv
          cases hget : prev[idx]? with
          | none => rw [hget] at hv; cases hv.1
          | some c₀ =>
              rw [hget] at hv
              have hsub_c : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                of_decide_eq_true ((List.all_eq_true.mp hv.1) l hl)
              have hc_abs : UPAbsorbed db c :=
                upAbsorbed_of_subset (hprev c₀ (List.mem_of_getElem? hget)) hsub_c
              have hprev' : ∀ d ∈ prev ++ [c], UPAbsorbed db d := fun d hd => by
                rcases List.mem_append.mp hd with h1 | h2
                · exact hprev d h1
                · obtain rfl := List.mem_singleton.mp h2; exact hc_abs
              have hih := aftAbsorbDAGSteps_spec S (prev ++ [c]) ss db seen hv.2 hnw.2 hcnf hprev'
                hseen_nd hseen_ok
              simpa [aftAbsorbDAGSteps, dagResResolveCount, DAGResStep.clause, List.append_assoc] using hih
      | resolve v iL iR C =>
          dsimp only [DAGResStep.isValid] at hv
          cases hgL : prev[iL]? with
          | none => rw [hgL] at hv; cases hv.1
          | some cL =>
              cases hgR : prev[iR]? with
              | none => rw [hgL, hgR] at hv; cases hv.1
              | some cR =>
                  rw [hgL, hgR] at hv
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hv
                  obtain ⟨⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩, hss_v⟩ := hv
                  have habsC : IsAbsorbed db C :=
                    isAbsorbed_of_resolve (hprev cL (List.mem_of_getElem? hgL))
                      (hprev cR (List.mem_of_getElem? hgR)) hmL hmR hsL hsR
                  have hwC : clauseWidth C ≤ k := by
                    dsimp only [isNarrowStep] at hnw
                    exact of_decide_eq_true hnw.1
                  let canC := canonSort C
                  have hcanC_ok : IsCanonClause canC ∧ canC.length ≤ k :=
                    ⟨isCanonClause_canonSort C, by rw [canonSort_length_eq_width]; exact hwC⟩
                  by_cases hmem_seen : canC ∈ seen
                  · have hupC : UPAbsorbed db C :=
                      upAbsorbed_of_canonSort_eq (hseen_ok canC hmem_seen).2.2
                        (by
                          have hcan_id : canonSort canC = canC := by
                            have h1 : ∀ a b : Clause n, IsCanonClause a → IsCanonClause b →
                                (∀ l, l ∈ a ↔ l ∈ b) → a = b := by
                              intro a b ha hb hiff
                              have hsort : ∀ (xs ys : List (Lit n)),
                                  xs.Pairwise (fun x y => litKey x < litKey y) →
                                  ys.Pairwise (fun x y => litKey x < litKey y) →
                                  (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys := by
                                intro xs
                                induction xs with
                                | nil =>
                                    intro ys _ _ hiff
                                    cases ys with
                                    | nil => rfl
                                    | cons y _ => exfalso; exact absurd ((hiff y).mpr List.mem_cons_self) (by simp)
                                | cons x xs ih =>
                                    intro ys hpx hpy hiff
                                    cases ys with
                                    | nil => exfalso; exact absurd ((hiff x).mp List.mem_cons_self) (by simp)
                                    | cons y ys =>
                                        have hpx' := List.pairwise_cons.mp hpx
                                        have hpy' := List.pairwise_cons.mp hpy
                                        have hxy : x = y := by
                                          rcases List.mem_cons.mp ((hiff x).mp List.mem_cons_self) with rfl | hxys
                                          · rfl
                                          · rcases List.mem_cons.mp ((hiff y).mpr List.mem_cons_self) with rfl | hyxs
                                            · rfl
                                            · have h1 := hpx'.1 y hyxs
                                              have h2 := hpy'.1 x hxys
                                              omega
                                        subst hxy
                                        congr 1
                                        refine ih ys hpx'.2 hpy'.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
                                        · have hmem := (hiff z).mp (List.mem_cons_of_mem _ hz)
                                          rcases List.mem_cons.mp hmem with rfl | h'
                                          · exfalso; have := hpx'.1 z hz; omega
                                          · exact h'
                                        · have hmem := (hiff z).mpr (List.mem_cons_of_mem _ hz)
                                          rcases List.mem_cons.mp hmem with rfl | h'
                                          · exfalso; have := hpy'.1 z hz; omega
                                          · exact h'
                              exact hsort a b ha hb hiff
                            exact h1 _ _ (isCanonClause_canonSort canC) (isCanonClause_canonSort C)
                              (fun l => mem_canonSort canC l)
                          exact hcan_id)
                    have hnil := aftAbsorbClause_eq_nil_of_upAbsorbed S hupC
                    have hprev' : ∀ d ∈ prev ++ [C], UPAbsorbed db d := fun d hd => by
                      rcases List.mem_append.mp hd with h1 | h2
                      · exact hprev d h1
                      · obtain rfl := List.mem_singleton.mp h2; exact hupC
                    have hih := aftAbsorbDAGSteps_spec S (prev ++ [C]) ss db seen hss_v hnw.2
                      hcnf hprev' hseen_nd hseen_ok
                    dsimp only [aftAbsorbDAGSteps, dagResResolveCount, DAGResStep.clause]
                    rw [hnil]
                    simp only [List.nil_append, List.map_cons]
                    refine ⟨hih.1, hih.2.1, hih.2.2.1,
                      by simpa [DAGResStep.clause, List.append_assoc] using hih.2.2.2.1,
                      Nat.le_trans hih.2.2.2.2.1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),
                      hih.2.2.2.2.2.1,
                      Nat.le_trans hih.2.2.2.2.2.2.1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),
                      hih.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2⟩
                  · have h1 := aft_absorb_clause S habsC
                    obtain ⟨hv1, hdb1, htr1, hsub1, hcc1, hlen1, hupC1⟩ := h1
                    let db1 := (aftAbsorbClause S C db).2
                    have hseen_nd' : (canC :: seen).Nodup := List.nodup_cons.mpr ⟨hmem_seen, hseen_nd⟩
                    have hcanC_up1 : UPAbsorbed db1 canC :=
                      upAbsorbed_of_subset hupC1 fun l hl => (mem_canonSort C l).mpr hl
                    have hseen_ok' : ∀ c ∈ canC :: seen, IsCanonClause c ∧ c.length ≤ k ∧ UPAbsorbed db1 c := by
                      intro c hc
                      rcases List.mem_cons.mp hc with rfl | hm
                      · exact ⟨hcanC_ok.1, hcanC_ok.2, hcanC_up1⟩
                      · exact ⟨(hseen_ok c hm).1, (hseen_ok c hm).2.1,
                          upAbsorbed_mono hsub1 (hseen_ok c hm).2.2⟩
                    have hseen_len_lt : (canC :: seen).length ≤ (2 * n + 1) ^ k :=
                      list_nodup_insert_card_le (canC :: seen) hseen_nd'
                        (fun c hc => ⟨(hseen_ok' c hc).1, (hseen_ok' c hc).2.1⟩)
                    have hprev' : ∀ d ∈ prev ++ [C], UPAbsorbed db1 d := fun d hd => by
                      rcases List.mem_append.mp hd with h1 | h2
                      · exact upAbsorbed_mono hsub1 (hprev d h1)
                      · obtain rfl := List.mem_singleton.mp h2; exact hupC1
                    have hih := aftAbsorbDAGSteps_spec S (prev ++ [C]) ss db1 (canC :: seen) hss_v hnw.2
                      (fun c hc => hsub1 c (hcnf c hc)) hprev' hseen_nd' hseen_ok'
                    obtain ⟨hv2, hdb2, htr2, hp2, hcc2a, hcc2b, hlen2a, hlen2b, habs2⟩ := hih
                    have hst1 : cdclExec { db := db, tr := [] } (aftAbsorbClause S C db).1 =
                        { db := db1, tr := [] } := by
                      cases hce : cdclExec { db := db, tr := [] } (aftAbsorbClause S C db).1
                      simp only [hce] at hdb1 htr1; subst hdb1 htr1; rfl
                    have hcc1' : cdclConflictCount (aftAbsorbClause S C db).1 ≤ k * (n + 1) :=
                      Nat.le_trans hcc1 (Nat.mul_le_mul_right _ hwC)
                    have hlen1' : (aftAbsorbClause S C db).1.length ≤ k * (n + 1) * (n + 2) :=
                      Nat.le_trans hlen1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hwC))
                    have hsub_step : (2 * n + 1) ^ k - seen.length =
                        1 + ((2 * n + 1) ^ k - (canC :: seen).length) := by
                      simp only [List.length_cons] at hseen_len_lt ⊢; omega
                    dsimp only [aftAbsorbDAGSteps, dagResResolveCount, DAGResStep.clause]
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, habs2⟩
                    · rw [cdclStepsValid_append_pub, hv1, Bool.true_and, hst1]; exact hv2
                    · rw [cdclExec_append_pub, hst1]; exact hdb2
                    · rw [cdclExec_append_pub, hst1]; exact htr2
                    · rw [hp2]; simp [DAGResStep.clause, List.append_assoc]
                    · rw [cdclConflictCount_append, Nat.add_mul, Nat.one_mul]
                      dsimp only [db1] at hcc2a; omega
                    · rw [cdclConflictCount_append, hsub_step, Nat.add_mul, Nat.one_mul]
                      dsimp only [db1] at hcc2b; omega
                    · rw [List.length_append, Nat.add_mul, Nat.one_mul]
                      dsimp only [db1] at hlen2a; omega
                    · rw [List.length_append, hsub_step, Nat.add_mul, Nat.one_mul]
                      dsimp only [db1] at hlen2b; omega

/-- Constructive AFT guided compiler turning any `DAGResProof cnf` into a genuine
`CDCLRefutation cnf` under any `AssertingLearningScheme S` (including `1-UIP` and `Last-UIP`). -/
def aftGuidedCDCLRefutation {n : Nat} (S : AssertingLearningScheme n) {cnf : CNF n}
    (π : DAGResProof cnf) : CDCLRefutation cnf :=
  let k := narrowWidth π
  let main := aftAbsorbDAGSteps S [] π.steps cnf
  let close := closeFromAbsorbedEmpty main.2.2
  have hnw : π.steps.all (isNarrowStep k) = true :=
    (narrowWidth_le_iff_all_isNarrowStep π).mp (Nat.le_refl _)
  have hmain := aftAbsorbDAGSteps_spec S [] π.steps cnf [] π.valid hnw
    (fun _ hc => hc) (fun _ h => by cases h) List.nodup_nil (fun _ h => by cases h)
  have hnil_prev : [] ∈ main.2.1 := by
    rw [hmain.2.2.2.1]; simp only [List.nil_append]
    rw [← π.last_nil]
    exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, rfl⟩
  have hclose := closeFromAbsorbedEmpty_spec_pub
    (isAbsorbed_of_upAbsorbed (hmain.2.2.2.2.2.2.2.2 [] hnil_prev))
  have hst : cdclExec { db := cnf, tr := [] } main.1 = { db := main.2.2, tr := [] } := by
    cases hce : cdclExec { db := cnf, tr := [] } main.1
    have hdb : (cdclExec { db := cnf, tr := [] } main.1).db = main.2.2 := hmain.2.1
    have htr : (cdclExec { db := cnf, tr := [] } main.1).tr = [] := hmain.2.2.1
    rw [hce] at hdb htr; dsimp only at hdb htr; subst hdb htr; rfl
  { steps := main.1 ++ close
    valid := by rw [cdclStepsValid_append_pub, hmain.1, Bool.true_and, hst]; exact hclose.1
    refuted := by rw [cdclExec_append_pub, hst]; exact hclose.2.1 }

/-- **Atserias–Fichte–Thurley (2011) Deterministic Guided Bounded-Width Simulation
(`aft_cdcl_simulates_width_k_det`):**
if `π : DAGResProof cnf` has `narrowWidth π ≤ k` (in particular whenever `π.width ≤ k`), then
for ANY `AssertingLearningScheme S` (including `firstUIPScheme` and `lastUIPDecisionScheme`),
`aftGuidedCDCLRefutation S π` is a valid `CDCLRefutation cnf` satisfying BOTH:
1. linear-in-`|π|` bounds: `cdclConflicts ≤ π.size * (k * (n + 1)) + 1` and
   `size ≤ π.size * (k * (n + 1) * (n + 2)) + (n + 1)`;
2. proof-size-independent width-`k` polynomial bounds:
   `cdclConflicts ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1` and
   `size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)`! -/
theorem aft_cdcl_simulates_width_k_det {n k : Nat} (S : AssertingLearningScheme n)
    {cnf : CNF n} (π : DAGResProof cnf) (hnw : narrowWidth π ≤ k) :
    let σ := aftGuidedCDCLRefutation S π
    cdclConflicts σ ≤ dagResResolveCount π.steps * (k * (n + 1)) + 1 ∧
    cdclConflicts σ ≤ π.size * (k * (n + 1)) + 1 ∧
    cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
    σ.size ≤ π.size * (k * (n + 1) * (n + 2)) + (n + 1) ∧
    σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1) := by
  have hall : π.steps.all (isNarrowStep k) = true :=
    (narrowWidth_le_iff_all_isNarrowStep π).mp hnw
  have hmain := aftAbsorbDAGSteps_spec S [] π.steps cnf [] π.valid hall
    (fun _ hc => hc) (fun _ h => by cases h) List.nodup_nil (fun _ h => by cases h)
  have hnil_prev : [] ∈ (aftAbsorbDAGSteps S [] π.steps cnf).2.1 := by
    rw [hmain.2.2.2.1]; simp only [List.nil_append]
    rw [← π.last_nil]
    exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, rfl⟩
  have hclose := closeFromAbsorbedEmpty_spec_pub
    (isAbsorbed_of_upAbsorbed (hmain.2.2.2.2.2.2.2.2 [] hnil_prev))
  have hrc_le : dagResResolveCount π.steps ≤ π.size := dagResResolveCount_le_length π.steps
  have hcc1 := hmain.2.2.2.2.1
  have hcc2 := hmain.2.2.2.2.2.1
  have hln1 := hmain.2.2.2.2.2.2.1
  have hln2 := hmain.2.2.2.2.2.2.2.1
  simp only [List.length_nil, Nat.sub_zero] at hcc2 hln2
  dsimp only [aftGuidedCDCLRefutation, cdclConflicts, CDCLRefutation.size]
  rw [cdclConflictCount_append, List.length_append]
  refine ⟨by omega, ?_, by omega, ?_, by omega⟩
  · have hm := Nat.mul_le_mul_right (k * (n + 1)) hrc_le; omega
  · have hm := Nat.mul_le_mul_right (k * (n + 1) * (n + 2)) hrc_le; omega

/-- Corollary for `HasNarrowWidthRefutation cnf k`: any `AssertingLearningScheme S` produces a
polynomial-size `CDCLRefutation cnf` with `≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1` conflicts. -/
theorem aft_cdcl_simulates_narrowWidth_poly {n k : Nat} (S : AssertingLearningScheme n)
    {cnf : CNF n} (href : HasNarrowWidthRefutation cnf k) :
    ∃ σ : CDCLRefutation cnf,
      cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
      σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1) := by
  obtain ⟨π, hnw, _, _, _, _⟩ := narrowWidth_implies_poly_dagRes_and_sa href
  have h := aft_cdcl_simulates_width_k_det S π hnw
  exact ⟨aftGuidedCDCLRefutation S π, h.2.2.1, h.2.2.2.2⟩

/-! ## Section 2: Finite Uniform Decision-Tape Space & Oblivious Randomized `CDCL` -/

/-- Exhaustive duplicate-free enumeration of all `2 * n` propositional literals over `Fin n`. -/
def allLits (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap fun v => [⟨v, true⟩, ⟨v, false⟩]

/-- Exact cardinality `(allLits n).length = 2 * n`. -/
theorem allLits_length (n : Nat) : (allLits n).length = 2 * n := by
  have hgen : ∀ (vs : List (Fin n)), (vs.flatMap fun v => ([⟨v, true⟩, ⟨v, false⟩] : List (Lit n))).length =
      2 * vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons, ih]; omega
  dsimp only [allLits]
  rw [hgen, List.length_finRange]

/-- Every literal `l : Lit n` appears in `allLits n`. -/
theorem mem_allLits {n : Nat} (l : Lit n) : l ∈ allLits n := by
  dsimp only [allLits]
  refine List.mem_flatMap.mpr ⟨l.var, List.mem_finRange l.var, ?_⟩
  rcases l with ⟨v, s⟩
  cases s <;> simp

/-- Exhaustive list of all `(2 * n) ^ k` uniform length-`k` literal sequences (`allDecisionTapes`). -/
def allDecisionTapes (n : Nat) : Nat → List (List (Lit n))
  | 0 => [[]]
  | k + 1 => (allLits n).flatMap fun l => (allDecisionTapes n k).map (l :: ·)

/-- Exact cardinality `(allDecisionTapes n k).length = (2 * n) ^ k`. -/
theorem allDecisionTapes_length (n : Nat) :
    ∀ k : Nat, (allDecisionTapes n k).length = (2 * n) ^ k
  | 0 => rfl
  | k + 1 => by
      dsimp only [allDecisionTapes]
      have hfm : ∀ (ls : List (Lit n)) (ts : List (List (Lit n))),
          (ls.flatMap fun l => ts.map (l :: ·)).length = ls.length * ts.length := by
        intro ls ts
        induction ls with
        | nil => simp
        | cons l ls ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
              List.length_cons, Nat.succ_mul]
            omega
      rw [hfm, allLits_length, allDecisionTapes_length n k, Nat.pow_succ, Nat.mul_comm]

/-- Membership characterization: `ω ∈ allDecisionTapes n k ↔ ω.length = k`. -/
theorem mem_allDecisionTapes_iff {n : Nat} :
    ∀ {k : Nat} {ω : List (Lit n)}, ω ∈ allDecisionTapes n k ↔ ω.length = k
  | 0, ω => by
      cases ω with
      | nil => simp [allDecisionTapes]
      | cons _ _ => simp [allDecisionTapes]
  | k + 1, ω => by
      dsimp only [allDecisionTapes]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨l, _, hmem⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
        simp [(mem_allDecisionTapes_iff (k := k)).mp ht]
      · intro hlen
        cases ω with
        | nil => simp at hlen
        | cons l rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact ⟨l, mem_allLits l, List.mem_map.mpr
              ⟨rest, (mem_allDecisionTapes_iff (k := k)).mpr hlen, rfl⟩⟩

private theorem list_sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_map_ge_of_witness {α : Type} (xs : List α) (f : α → Nat) (base : Nat)
    (hge : ∀ x ∈ xs, base ≤ f x) {x₀ : α} (hx₀ : x₀ ∈ xs) (hstrict : base + 1 ≤ f x₀) :
    xs.length * base + 1 ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx₀
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rcases List.mem_cons.mp hx₀ with rfl | hm
      · have hrest : xs.length * base ≤ (xs.map f).sum := by
          rw [← list_sum_map_const xs base]
          exact list_sum_map_le xs _ f fun y hy => hge y (List.mem_cons_of_mem _ hy)
        omega
      · have hx := hge x List.mem_cons_self
        have hrec := ih (fun y hy => hge y (List.mem_cons_of_mem _ hy)) hm
        omega

/-- **Oblivious Randomized `CDCL` Single-Restart Trial (`randomCDCLTrial`):**
takes ONLY an asserting learning scheme `S`, the current clause database `db`, and a random
decision tape `ω : List (Lit n)` (completely oblivious to any resolution refutation `π`!):
runs level-`0` UP, then branches along `¬ω` stopping at the first conflict, learns via `S`, and
restarts. -/
def randomCDCLTrial {n : Nat} (S : AssertingLearningScheme n) (db : List (Clause n))
    (ω : List (Lit n)) : List (CDCLStep n) × List (Clause n) :=
  if db.any List.isEmpty then ([], db)
  else
    let br := runBranchNegLits db ω
    match br.2.2 with
    | none => (br.1 ++ [.restart], db)
    | some cIdx =>
        let stp := S.analyze db br.2.1 cIdx
        let D := S.learnedClause db br.2.1 cIdx
        (br.1 ++ [stp, .restart], db ++ [D])

/-- Multi-trial oblivious randomized `CDCL` execution over a sequence of decision tapes `ωs`. -/
def randomCDCLRun {n : Nat} (S : AssertingLearningScheme n) :
    List (Clause n) → List (List (Lit n)) → List (CDCLStep n) × List (Clause n)
  | db, [] => ([], db)
  | db, ω :: ωs =>
      let r1 := randomCDCLTrial S db ω
      let r2 := randomCDCLRun S r1.2 ωs
      (r1.1 ++ r2.1, r2.2)

/-- Specification of `randomCDCLTrial`: ALWAYS valid, monotone on `db`, resets trail to `[]`,
uses at most `1` conflict and `≤ n + 2` CDCL steps. -/
theorem randomCDCLTrial_spec {n : Nat} (S : AssertingLearningScheme n)
    (db : List (Clause n)) (ω : List (Lit n)) :
    let out := randomCDCLTrial S db ω
    cdclStepsValid { db := db, tr := [] } out.1 = true ∧
    (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
    (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
    (∀ c ∈ db, c ∈ out.2) ∧
    cdclConflictCount out.1 ≤ 1 ∧
    out.1.length ≤ n + 2 := by
  dsimp only [randomCDCLTrial]
  by_cases hemp : db.any List.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, fun _ h => h, Nat.zero_le _, Nat.zero_le _⟩
  · have hempf : db.any List.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hempf, Bool.false_eq_true, ↓reduceIte]
    have hup0 := runUP_spec_pub (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
      rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
    obtain ⟨hu0v, hu0db, hu0tr, hu0cc, hu0wf, hu0dec, _, _, hu0len, _, hu0out⟩ := hup0
    have hbr_gen :
        let br := runBranchNegLits db ω
        cdclStepsValid { db := db, tr := [] } br.1 = true ∧
        (cdclExec { db := db, tr := [] } br.1).db = db ∧
        (cdclExec { db := db, tr := [] } br.1).tr = br.2.1 ∧
        cdclConflictCount br.1 = 0 ∧
        trailWF db br.2.1 = true ∧
        br.1.length = br.2.1.length ∧
        (match br.2.2 with
         | none => True
         | some cIdx => ∃ c₀, db[cIdx]? = some c₀ ∧
             Clause.falsifiedBy (trailAssign br.2.1) c₀ = true) := by
      dsimp only [runBranchNegLits]
      cases hu0 : (runUP db (n + 1) []).2.2 with
      | some cIdx =>
          rw [hu0] at hu0out
          exact ⟨hu0v, hu0db, hu0tr, hu0cc, hu0wf, by simpa using hu0len, hu0out⟩
      | none =>
          rw [hu0] at hu0out
          have hbr := branchNegLitsAndUP_spec (db := db) ω (tr := (runUP db (n + 1) []).2.1)
            (decs := ω) hu0wf hu0out (trailDecisionsFrom_mono (fun _ h => by cases h) hu0dec)
            (fun _ h => h)
          obtain ⟨hbv, hbdb, hbtr, hbcc, hbwf, _, hblen, _, hbout⟩ := hbr
          have hst0 : cdclExec { db := db, tr := [] } (runUP db (n + 1) []).1 =
              { db := db, tr := (runUP db (n + 1) []).2.1 } := by
            cases hce : cdclExec { db := db, tr := [] } (runUP db (n + 1) []).1
            simp only [hce] at hu0db hu0tr; subst hu0db hu0tr; rfl
          refine ⟨?_, ?_, ?_, ?_, hbwf, ?_, ?_⟩
          · rw [cdclStepsValid_append_pub, hu0v, Bool.true_and, hst0]; exact hbv
          · rw [cdclExec_append_pub, hst0]; exact hbdb
          · rw [cdclExec_append_pub, hst0]; exact hbtr
          · rw [cdclConflictCount_append, hu0cc, hbcc]
          · simp only [List.length_append, List.length_nil] at hu0len hblen ⊢; omega
          · cases hbc : (branchNegLitsAndUP db ω (runUP db (n + 1) []).2.1).2.2 with
            | none => trivial
            | some cIdx => rw [hbc] at hbout; exact hbout
    obtain ⟨hbv, hbdb, hbtr, hbcc, hbwf, hblen, hbout⟩ := hbr_gen
    have hstF : cdclExec { db := db, tr := [] } (runBranchNegLits db ω).1 =
        { db := db, tr := (runBranchNegLits db ω).2.1 } := by
      cases hce : cdclExec { db := db, tr := [] } (runBranchNegLits db ω).1
      simp only [hce] at hbdb hbtr; subst hbdb hbtr; rfl
    have htr_le : (runBranchNegLits db ω).2.1.length ≤ n :=
      trail_length_le_of_nodup (trailWF_nodup hbwf)
    cases hbc : (runBranchNegLits db ω).2.2 with
    | none =>
        refine ⟨?_, ?_, ?_, fun _ h => h, ?_, ?_⟩
        · rw [cdclStepsValid_append_pub, hbv, Bool.true_and, hstF]; rfl
        · rw [cdclExec_append_pub, hstF]; rfl
        · rw [cdclExec_append_pub, hstF]; rfl
        · rw [cdclConflictCount_append, hbcc]; dsimp only [cdclConflictCount]; omega
        · rw [List.length_append, hblen]; simp; omega
    | some cIdx =>
        rw [hbc] at hbout
        obtain ⟨c₀, hg, hcf⟩ := hbout
        have hS := S.spec db (runBranchNegLits db ω).2.1 cIdx c₀ hbwf hg hcf
        obtain ⟨hSv, hSdb, hScc, _⟩ := hS
        refine ⟨?_, ?_, ?_, fun c hc => List.mem_append_left _ hc, ?_, ?_⟩
        · rw [cdclStepsValid_append_pub, hbv, Bool.true_and, hstF]
          dsimp only [cdclStepsValid]; rw [hSv]; rfl
        · rw [cdclExec_append_pub, hstF]
          dsimp only [cdclExec, CDCLStep.apply]; exact hSdb
        · rw [cdclExec_append_pub, hstF]; rfl
        · rw [cdclConflictCount_append, hbcc]
          simpa [cdclConflictCount] using Nat.le_of_eq hScc
        · rw [List.length_append, hblen]; simp; omega

/-- Every successful multi-trial `randomCDCLRun` directly constructs a valid `CDCLRefutation cnf`
with `cdclConflicts ≤ ωs.length` and `size ≤ ωs.length * (n + 2)`. -/
theorem randomCDCLRun_valid_refutation {n : Nat} (S : AssertingLearningScheme n)
    {cnf : CNF n} (ωs : List (List (Lit n)))
    (hwin : (randomCDCLRun S cnf ωs).2.any List.isEmpty = true) :
    ∃ σ : CDCLRefutation cnf,
      cdclConflicts σ ≤ ωs.length ∧ σ.size ≤ ωs.length * (n + 2) := by
  have hgen : ∀ (xs : List (List (Lit n))) (db : List (Clause n)),
      let out := randomCDCLRun S db xs
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      cdclConflictCount out.1 ≤ xs.length ∧
      out.1.length ≤ xs.length * (n + 2) := by
    intro xs
    induction xs with
    | nil => intro db; exact ⟨rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
    | cons ω rest ih =>
        intro db
        dsimp only [randomCDCLRun]
        have h1 := randomCDCLTrial_spec S db ω
        have h2 := ih (randomCDCLTrial S db ω).2
        have hst1 : cdclExec { db := db, tr := [] } (randomCDCLTrial S db ω).1 =
            { db := (randomCDCLTrial S db ω).2, tr := [] } := by
          cases hce : cdclExec { db := db, tr := [] } (randomCDCLTrial S db ω).1
          have hdb := h1.2.1; have htr := h1.2.2.1
          simp only [hce] at hdb htr; subst hdb htr; rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [cdclStepsValid_append_pub, h1.1, Bool.true_and, hst1]; exact h2.1
        · rw [cdclExec_append_pub, hst1]; exact h2.2.1
        · rw [cdclExec_append_pub, hst1]; exact h2.2.2.1
        · rw [cdclConflictCount_append, List.length_cons]; omega
        · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
  obtain ⟨hv, hdb, _, hcc, hlen⟩ := hgen ωs cnf
  obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hwin
  have hnil : c = [] := by cases c <;> simp at hce ⊢
  subst hnil
  refine ⟨⟨(randomCDCLRun S cnf ωs).1, hv, by rw [hdb]; exact hc⟩, hcc, hlen⟩

/-! ## Section 3: AFT Potential, Single-Trial `≥ 1 / (2n)^k` Hit Bound, & Multi-Trial W.H.P. -/

/-- Extract the deduplicated list of non-tautological `(C, lt)` clause–literal pairs from a
`DAGResProof cnf` (at most `min (π.size * k) ((2 * n + 1) ^ k * k)` pairs for width `k`). -/
def aftResolveClausesAux {n : Nat} : List (Clause n) → List (DAGResStep n) → List (Clause n)
  | _, [] => []
  | seen, .resolve _ _ _ C :: ss =>
      let canC := canonSort C
      if memBool canC seen then aftResolveClausesAux seen ss
      else canC :: aftResolveClausesAux (canC :: seen) ss
  | seen, _ :: ss => aftResolveClausesAux seen ss

/-- Deduplicated canonical resolvent clauses of `π`. -/
def aftResolveClauses {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : List (Clause n) :=
  aftResolveClausesAux [] π.steps

/-- Canonical clause–literal pairs `(C, lt)` tracked by the AFT potential function. -/
def aftPairs {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : List (Clause n × Lit n) :=
  (aftResolveClauses π).flatMap fun C => (dedupLits C).map (C, ·)

/-- Maximum raw AFT potential `aftPairs.length * (n + 1)`. -/
def aftMaxPot {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : Nat :=
  (aftPairs π).length * (n + 1)

/-- Raw AFT potential: sum of `upScore db (C \ {lt})` across all canonical `(C, lt) ∈ aftPairs π`. -/
def aftRawPot {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (db : List (Clause n)) : Nat :=
  ((aftPairs π).map fun p => upScore db ((dedupLits p.1).filter (fun q => decide (q ≠ p.2)))).sum

/-- Augmented AFT potential `aftPot π db ≤ aftMaxPot π + 1`: equals `aftMaxPot π + 1` once `[] ∈ db`,
and `aftRawPot π db` otherwise. -/
def aftPot {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (db : List (Clause n)) : Nat :=
  if db.any List.isEmpty then aftMaxPot π + 1 else aftRawPot π db

private theorem aftResolveClausesAux_spec {n k : Nat} :
    ∀ (seen : List (Clause n)) (steps : List (DAGResStep n)),
      seen.Nodup →
      (∀ c ∈ seen, IsCanonClause c ∧ c.length ≤ k) →
      steps.all (isNarrowStep k) = true →
      let out := aftResolveClausesAux seen steps
      out.Nodup ∧
      (∀ c ∈ out, c ∉ seen) ∧
      (∀ c ∈ out, IsCanonClause c ∧ c.length ≤ k) ∧
      out.length ≤ dagResResolveCount steps ∧
      (out ++ seen).length ≤ (2 * n + 1) ^ k ∧
      ∀ v iL iR C, DAGResStep.resolve v iL iR C ∈ steps → canonSort C ∈ out ++ seen := by
  intro seen steps
  induction steps generalizing seen with
  | nil =>
      intro hnd hok _
      refine ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), Nat.zero_le _,
        list_nodup_insert_card_le seen hnd hok, (fun _ _ _ _ h => by cases h)⟩
  | cons s ss ih =>
      intro hnd hok hnw
      simp only [List.all_cons, Bool.and_eq_true] at hnw
      cases s with
      | axiomClause c =>
          have hrec := ih seen hnd hok hnw.2
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun v iL iR C hm => ?_⟩
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · exact hrec.2.2.2.2.2 v iL iR C h2
      | weaken idx c =>
          have hrec := ih seen hnd hok hnw.2
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun v iL iR C hm => ?_⟩
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · exact hrec.2.2.2.2.2 v iL iR C h2
      | resolve v iL iR C =>
          have hwC : clauseWidth C ≤ k := by dsimp only [isNarrowStep] at hnw; exact of_decide_eq_true hnw.1
          let canC := canonSort C
          have hcan_ok : IsCanonClause canC ∧ canC.length ≤ k :=
            ⟨isCanonClause_canonSort C, by rw [canonSort_length_eq_width]; exact hwC⟩
          dsimp only [aftResolveClausesAux, dagResResolveCount]
          cases hmem : memBool canC seen with
          | true =>
              simp only [↓reduceIte]
              have hcan_in : canC ∈ seen := by
                clear ih hok hnd hnw hwC hcan_ok
                induction seen with
                | nil => cases hmem
                | cons x xs ihs =>
                    simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hmem
                    exact hmem.elim (fun h => h ▸ List.mem_cons_self)
                      (fun h => List.mem_cons_of_mem _ (ihs h))
              have hrec := ih seen hnd hok hnw.2
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, by omega, hrec.2.2.2.2.1, fun v' iL' iR' C' hm => ?_⟩
              rcases List.mem_cons.mp hm with h1 | h2
              · cases h1; exact List.mem_append_right _ hcan_in
              · exact hrec.2.2.2.2.2 v' iL' iR' C' h2
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hcan_nin : canC ∉ seen := fun hm => by
                have htrue : memBool canC seen = true := by
                  clear hmem ih hok hnd hnw hwC hcan_ok
                  induction seen with
                  | nil => cases hm
                  | cons x xs ihs =>
                      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
                      rcases List.mem_cons.mp hm with rfl | h'
                      · exact Or.inl rfl
                      · exact Or.inr (ihs h')
                rw [htrue] at hmem; cases hmem
              have hnd' : (canC :: seen).Nodup := List.nodup_cons.mpr ⟨hcan_nin, hnd⟩
              have hok' : ∀ c ∈ canC :: seen, IsCanonClause c ∧ c.length ≤ k := fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hm
                · exact hcan_ok
                · exact hok c hm
              have hrec := ih (canC :: seen) hnd' hok' hnw.2
              obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hrec
              refine ⟨List.nodup_cons.mpr ⟨fun hm => hr2 canC hm List.mem_cons_self, hr1⟩,
                fun c hc => ?_, fun c hc => ?_,
                by dsimp only [canC] at hr4 ⊢; simp only [List.length_cons]; omega,
                by dsimp only [canC] at hr5 ⊢; simp only [List.length_cons, List.length_append] at hr5 ⊢; omega,
                fun v' iL' iR' C' hm => ?_⟩
              · rcases List.mem_cons.mp hc with rfl | hm
                · exact hcan_nin
                · exact fun hms => hr2 c hm (List.mem_cons_of_mem _ hms)
              · rcases List.mem_cons.mp hc with rfl | hm
                · exact hcan_ok
                · exact hr3 c hm
              · rcases List.mem_cons.mp hm with h1 | h2
                · cases h1; exact List.mem_cons_self
                · have h6 := hr6 v' iL' iR' C' h2
                  rcases List.mem_append.mp h6 with ha | hb
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ha)
                  · rcases List.mem_cons.mp hb with heq | hb'
                    · exact heq ▸ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hb')

/-- Upper bound on `aftMaxPot π`: bounded by both `π.size * k * (n + 1)` and
`(2 * n + 1) ^ k * k * (n + 1)` whenever `narrowWidth π ≤ k`. -/
theorem aftMaxPot_le {n k : Nat} {cnf : CNF n} (π : DAGResProof cnf) (hnw : narrowWidth π ≤ k) :
    aftMaxPot π ≤ π.size * k * (n + 1) ∧ aftMaxPot π ≤ (2 * n + 1) ^ k * k * (n + 1) := by
  have hall : π.steps.all (isNarrowStep k) = true :=
    (narrowWidth_le_iff_all_isNarrowStep π).mp hnw
  have hrc := aftResolveClausesAux_spec (n := n) (k := k) [] π.steps List.nodup_nil
    (fun _ h => by cases h) hall
  obtain ⟨_, _, hcan_ok, hlen_r, hlen_w, _⟩ := hrc
  simp only [List.append_nil] at hlen_w
  have hpairs_le : (aftPairs π).length ≤ (aftResolveClauses π).length * k := by
    have hgen : ∀ (cs : List (Clause n)), (∀ c ∈ cs, c.length ≤ k) →
        (cs.flatMap fun C => (dedupLits C).map (C, ·)).length ≤ cs.length * k := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            Nat.succ_mul]
          have h1 : (dedupLits c).length ≤ c.length := by
            have hnodup := nodup_dedupLits c
            exact nodup_length_le_of_subset (dedupLits c) c hnodup fun l hl => mem_dedupLits.mp hl
          have h2 := hcs c List.mem_cons_self
          have h3 := ih fun d hd => hcs d (List.mem_cons_of_mem _ hd)
          omega
    exact hgen (aftResolveClauses π) fun c hc => (hcan_ok c hc).2
  have hrc_sz : dagResResolveCount π.steps ≤ π.size := dagResResolveCount_le_length π.steps
  dsimp only [aftMaxPot]
  refine ⟨Nat.mul_le_mul_right _ (Nat.le_trans hpairs_le (Nat.mul_le_mul_right _ (Nat.le_trans hlen_r hrc_sz))),
          Nat.mul_le_mul_right _ (Nat.le_trans hpairs_le (Nat.mul_le_mul_right _ hlen_w))⟩

/-- `aftPot π db ≤ aftMaxPot π + 1` for every database `db`. -/
theorem aftPot_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (db : List (Clause n)) :
    aftPot π db ≤ aftMaxPot π + 1 := by
  dsimp only [aftPot]
  split
  · exact Nat.le_refl _
  · have hraw : aftRawPot π db ≤ aftMaxPot π := by
      dsimp only [aftRawPot, aftMaxPot]
      rw [← list_sum_map_const (aftPairs π) (n + 1)]
      exact list_sum_map_le (aftPairs π) _ _ fun p _ => upScore_le db _
    omega

/-- Monotonicity of `aftPot π` under database extension (`db ⊆ db'`). -/
theorem aftPot_mono {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    {db db' : List (Clause n)} (hsub : ∀ c ∈ db, c ∈ db') :
    aftPot π db ≤ aftPot π db' := by
  dsimp only [aftPot]
  by_cases h1 : db.any List.isEmpty = true
  · have h2 : db'.any List.isEmpty = true := by
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp h1
      exact List.any_eq_true.mpr ⟨c, hsub c hc, hce⟩
    simp [h1, h2]
  · have h1f : db.any List.isEmpty = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : db'.any List.isEmpty = true
    · simp only [h2, ↓reduceIte]
      have hraw : aftRawPot π db ≤ aftMaxPot π := by
        dsimp only [aftRawPot, aftMaxPot]
        rw [← list_sum_map_const (aftPairs π) (n + 1)]
        exact list_sum_map_le (aftPairs π) _ _ fun p _ => upScore_le db _
      omega
    · have h2f : db'.any List.isEmpty = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      exact list_sum_map_le (aftPairs π) _ _ fun p _ => upScore_mono hsub _

private theorem branchNegLitsAndUP_append_conflict {n : Nat} {db : List (Clause n)} :
    ∀ (xs ys : List (Lit n)) (tr : List (TrailEntry n)),
      (branchNegLitsAndUP db xs tr).2.2.isSome = true →
      branchNegLitsAndUP db (xs ++ ys) tr = branchNegLitsAndUP db xs tr
  | [], _, _, h => by simp [branchNegLitsAndUP] at h
  | x :: xs, ys, tr, h => by
      dsimp only [List.cons_append, branchNegLitsAndUP] at h ⊢
      cases hhas : trailHasVar tr x.var with
      | true =>
          rw [hhas] at h; simp only [↓reduceIte] at h ⊢
          exact branchNegLitsAndUP_append_conflict xs ys tr h
      | false =>
          rw [hhas] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hu : (runUP db (n + 1) (⟨litNeg x, currentLevel tr + 1, none⟩ :: tr)).2.2 with
          | some _ => rfl
          | none =>
              rw [hu] at h; dsimp only at h
              rw [branchNegLitsAndUP_append_conflict xs ys _ h]

private theorem runBranchNegLits_append_conflict {n : Nat} {db : List (Clause n)}
    {xs ys : List (Lit n)} (h : (runBranchNegLits db xs).2.2.isSome = true) :
    runBranchNegLits db (xs ++ ys) = runBranchNegLits db xs := by
  dsimp only [runBranchNegLits] at h ⊢
  cases hu0 : (runUP db (n + 1) []).2.2 with
  | some _ => rfl
  | none =>
      rw [hu0] at h; dsimp only at h
      rw [branchNegLitsAndUP_append_conflict xs ys _ h]

private theorem exists_first_unabsorbed_resolve {n k : Nat} {cnf : CNF n} {db : List (Clause n)} :
    ∀ (prev : List (Clause n)) (steps : List (DAGResStep n)),
      dagStepsValid cnf prev steps = true →
      steps.all (isNarrowStep k) = true →
      (∀ c ∈ cnf, c ∈ db) →
      (∀ c ∈ prev, UPAbsorbed db c) →
      (∀ c ∈ prev ++ steps.map DAGResStep.clause, UPAbsorbed db c) ∨
      ∃ v iL iR C, DAGResStep.resolve v iL iR C ∈ steps ∧
        clauseWidth C ≤ k ∧ IsAbsorbed db C ∧ ¬ UPAbsorbed db C
  | prev, [], _, _, _, hprev => Or.inl (by simpa using hprev)
  | prev, s :: ss, hv, hnw, hcnf, hprev => by
      simp only [dagStepsValid, List.all_cons, Bool.and_eq_true] at hv hnw
      cases s with
      | axiomClause c =>
          dsimp only [DAGResStep.isValid] at hv
          have hc_abs : UPAbsorbed db c := upAbsorbed_of_mem (hcnf c (of_decide_eq_true hv.1))
          have hprev' : ∀ d ∈ prev ++ [c], UPAbsorbed db d := fun d hd => by
            rcases List.mem_append.mp hd with h1 | h2
            · exact hprev d h1
            · obtain rfl := List.mem_singleton.mp h2; exact hc_abs
          rcases exists_first_unabsorbed_resolve (prev ++ [c]) ss hv.2 hnw.2 hcnf hprev' with hall | hex
          · exact Or.inl (by simpa [DAGResStep.clause, List.append_assoc] using hall)
          · obtain ⟨v, iL, iR, C, hm, hw, ha, hna⟩ := hex
            exact Or.inr ⟨v, iL, iR, C, List.mem_cons_of_mem _ hm, hw, ha, hna⟩
      | weaken idx c =>
          dsimp only [DAGResStep.isValid] at hv
          cases hget : prev[idx]? with
          | none => rw [hget] at hv; cases hv.1
          | some c₀ =>
              rw [hget] at hv
              have hc_abs : UPAbsorbed db c := upAbsorbed_of_subset
                (hprev c₀ (List.mem_of_getElem? hget))
                (fun l hl => of_decide_eq_true ((List.all_eq_true.mp hv.1) l hl))
              have hprev' : ∀ d ∈ prev ++ [c], UPAbsorbed db d := fun d hd => by
                rcases List.mem_append.mp hd with h1 | h2
                · exact hprev d h1
                · obtain rfl := List.mem_singleton.mp h2; exact hc_abs
              rcases exists_first_unabsorbed_resolve (prev ++ [c]) ss hv.2 hnw.2 hcnf hprev' with hall | hex
              · exact Or.inl (by simpa [DAGResStep.clause, List.append_assoc] using hall)
              · obtain ⟨v, iL, iR, C, hm, hw, ha, hna⟩ := hex
                exact Or.inr ⟨v, iL, iR, C, List.mem_cons_of_mem _ hm, hw, ha, hna⟩
      | resolve v iL iR C =>
          dsimp only [DAGResStep.isValid] at hv
          cases hgL : prev[iL]? with
          | none => rw [hgL] at hv; cases hv.1
          | some cL =>
              cases hgR : prev[iR]? with
              | none => rw [hgL, hgR] at hv; cases hv.1
              | some cR =>
                  rw [hgL, hgR] at hv
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hv
                  obtain ⟨⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩, hss_v⟩ := hv
                  have habsC : IsAbsorbed db C :=
                    isAbsorbed_of_resolve (hprev cL (List.mem_of_getElem? hgL))
                      (hprev cR (List.mem_of_getElem? hgR)) hmL hmR hsL hsR
                  have hwC : clauseWidth C ≤ k := by
                    dsimp only [isNarrowStep] at hnw; exact of_decide_eq_true hnw.1
                  by_cases hupC : UPAbsorbed db C
                  · have hprev' : ∀ d ∈ prev ++ [C], UPAbsorbed db d := fun d hd => by
                      rcases List.mem_append.mp hd with h1 | h2
                      · exact hprev d h1
                      · obtain rfl := List.mem_singleton.mp h2; exact hupC
                    rcases exists_first_unabsorbed_resolve (prev ++ [C]) ss hss_v hnw.2 hcnf hprev' with hall | hex
                    · exact Or.inl (by simpa [DAGResStep.clause, List.append_assoc] using hall)
                    · obtain ⟨v', iL', iR', C', hm', hw', ha', hna'⟩ := hex
                      exact Or.inr ⟨v', iL', iR', C', List.mem_cons_of_mem _ hm', hw', ha', hna'⟩
                  · exact Or.inr ⟨v, iL, iR, C, List.mem_cons_self, hwC, habsC, hupC⟩

/-- **Single-Trial `≥ 1 / (2n)^k` Progress Lemma (`aft_random_cdcl_single_trial_hit_prob`):**
whenever `0 < n`, `π : DAGResProof cnf` has `narrowWidth π ≤ k`, `cnf ⊆ db`, and `[] ∉ db`,
at least one uniform length-`k` decision tape `ω ∈ allDecisionTapes n k` strictly increases
`aftPot π` by at least `1`; consequently, the sum of `aftPot π` over all `(2 * n) ^ k` tapes
exceeds `(2 * n) ^ k * aftPot π db` by at least `1`! -/
theorem aft_random_cdcl_single_trial_hit_prob {n k : Nat} (hn : 0 < n)
    (S : AssertingLearningScheme n) {cnf : CNF n} (π : DAGResProof cnf)
    (hnw : narrowWidth π ≤ k) {db : List (Clause n)} (hcnf : ∀ c ∈ cnf, c ∈ db)
    (hnot_ref : db.any List.isEmpty = false) :
    (∃ ω ∈ allDecisionTapes n k, aftPot π db + 1 ≤ aftPot π (randomCDCLTrial S db ω).2) ∧
    (2 * n) ^ k * aftPot π db + 1 ≤
      ((allDecisionTapes n k).map fun ω => aftPot π (randomCDCLTrial S db ω).2).sum := by
  have hall_nw : π.steps.all (isNarrowStep k) = true :=
    (narrowWidth_le_iff_all_isNarrowStep π).mp hnw
  have hwitness : ∃ ω ∈ allDecisionTapes n k,
      aftPot π db + 1 ≤ aftPot π (randomCDCLTrial S db ω).2 := by
    rcases exists_first_unabsorbed_resolve (n := n) (k := k) (cnf := cnf) (db := db)
      [] π.steps π.valid hall_nw hcnf (fun _ h => by cases h) with hall | hex
    · -- Every clause of π (including []) is UPAbsorbed db, so IsAbsorbed db [] holds!
      have hnil_mem : [] ∈ [] ++ π.steps.map DAGResStep.clause := by
        simp only [List.nil_append]
        rw [← π.last_nil]
        exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, rfl⟩
      have habs_nil : IsAbsorbed db [] := isAbsorbed_of_upAbsorbed (hall [] hnil_mem)
      let l0 : Lit n := ⟨⟨0, hn⟩, true⟩
      let ω0 : List (Lit n) := List.replicate k l0
      have hω0_mem : ω0 ∈ allDecisionTapes n k :=
        (mem_allDecisionTapes_iff (k := k)).mpr (List.length_replicate)
      -- Level-0 UP MUST conflict since IsAbsorbed db [].
      have hup0 := runUP_spec_pub (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
        rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
      obtain ⟨_, _, _, _, hu0wf, _, _, hu0cur, _, _, hu0out⟩ := hup0
      cases hu0c : (runUP db (n + 1) []).2.2 with
      | none =>
          exfalso; rw [hu0c] at hu0out
          have hf := habs_nil (trailAssign (runUP db (n + 1) []).2.1) hu0out
          simp [Clause.falsifiedBy] at hf
      | some cIdx =>
          rw [hu0c] at hu0out
          obtain ⟨c₀, hg, hcf⟩ := hu0out
          have hS := S.spec db (runUP db (n + 1) []).2.1 cIdx c₀ hu0wf hg hcf
          have hDnil : S.learnedClause db (runUP db (n + 1) []).2.1 cIdx = [] := by
            rcases hS.2.2.2 with h1 | ⟨aL, bjL, hass⟩
            · exact h1
            · exfalso
              have h1 := (isAssertingClause_iff _ _ _ _).mp hass
              have h1a := h1.1; have h1b := h1.2.1
              rw [hu0cur] at h1b; omega
          have hdb_nil : [] ∈ (randomCDCLTrial S db ω0).2 := by
            dsimp only [randomCDCLTrial, runBranchNegLits]
            simp only [hnot_ref, Bool.false_eq_true, ↓reduceIte, hu0c, hDnil]
            exact List.mem_append_right _ List.mem_cons_self
          have hany : (randomCDCLTrial S db ω0).2.any List.isEmpty = true :=
            List.any_eq_true.mpr ⟨[], hdb_nil, rfl⟩
          refine ⟨ω0, hω0_mem, ?_⟩
          dsimp only [aftPot]
          simp only [hnot_ref, Bool.false_eq_true, ↓reduceIte, hany]
          have hraw : aftRawPot π db ≤ aftMaxPot π := by
            dsimp only [aftRawPot, aftMaxPot]
            rw [← list_sum_map_const (aftPairs π) (n + 1)]
            exact list_sum_map_le (aftPairs π) _ _ fun p _ => upScore_le db _
          omega
    · -- First unabsorbed resolvent C of width ≤ k: find a 1-empowering literal lt ∈ canC!
      obtain ⟨v, iL, iR, C, hC_step, hwC, habsC, hnotC⟩ := hex
      let canC := canonSort C
      have hcanC_in : canC ∈ aftResolveClauses π := by
        have hrc := aftResolveClausesAux_spec (n := n) (k := k) [] π.steps List.nodup_nil
          (fun _ h => by cases h) hall_nw
        have hm := hrc.2.2.2.2.2 v iL iR C hC_step
        simpa [aftResolveClauses] using hm
      have habs_canC : IsAbsorbed db canC := fun ρ hq => by
        cases hf : Clause.falsifiedBy ρ canC with
        | false => rfl
        | true =>
            exfalso
            have hCf : Clause.falsifiedBy ρ C = true := (Clause.falsifiedBy_iff ρ C).mpr fun l hl =>
              (Clause.falsifiedBy_iff ρ canC).mp hf l ((mem_canonSort C l).mpr hl)
            rw [habsC ρ hq] at hCf; cases hCf
      have hnot_canC : ¬ UPAbsorbed db canC := fun hup =>
        hnotC (upAbsorbed_of_subset hup fun l hl => (mem_canonSort C l).mp hl)
      have hnd_canC : ((dedupLits canC).map Lit.var).Nodup := by
        have hdup_spec := findDupVarPair_spec_pub (nodup_dedupLits canC)
        cases hdup : findDupVarPair? (dedupLits canC) with
        | none => rw [hdup] at hdup_spec; exact hdup_spec
        | some p =>
            exfalso; rw [hdup] at hdup_spec
            exact hnot_canC (upAbsorbed_of_tautology
              (mem_dedupLits.mp hdup_spec.1) (mem_dedupLits.mp hdup_spec.2.1)
              hdup_spec.2.2.1 hdup_spec.2.2.2)
      have hex_lt : ∃ lt ∈ canC, ¬ UPAbsorbedFor db canC lt := by
        by_contra hall_l
        apply hnot_canC
        refine ⟨habs_canC, fun lt hlt => ?_⟩
        by_contra hna; exact hall_l ⟨lt, hlt, hna⟩
      obtain ⟨lt, hlt_mem, hnot_lt⟩ := hex_lt
      let others := (dedupLits canC).filter (fun p => decide (p ≠ lt))
      let pref := others ++ [lt]
      have hpref_len : pref.length ≤ k := by
        have hlt_in_ded : lt ∈ dedupLits canC := mem_dedupLits.mpr hlt_mem
        have hsub_len : (others ++ [lt]).length ≤ (dedupLits canC).length := by
          have hnd_pref : (others ++ [lt]).Nodup := by
            refine List.nodup_append.mpr ⟨(nodup_dedupLits canC).filter _, List.nodup_singleton lt, ?_⟩
            intro a ha b hb
            obtain rfl := List.mem_singleton.mp hb
            have hne := of_decide_eq_true (List.mem_filter.mp ha).2
            exact hne
          exact nodup_length_le_of_subset _ (dedupLits canC) hnd_pref fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact (List.mem_filter.mp h1).1
            · obtain rfl := List.mem_singleton.mp h2; exact hlt_in_ded
        have hded_le : (dedupLits canC).length ≤ canC.length :=
          nodup_length_le_of_subset _ canC (nodup_dedupLits canC) fun x hx => mem_dedupLits.mp hx
        have hcan_len : canC.length = clauseWidth C := canonSort_length_eq_width C
        dsimp only [pref]; omega
      let l0 : Lit n := ⟨⟨0, hn⟩, true⟩
      let ω := pref ++ List.replicate (k - pref.length) l0
      have hω_mem : ω ∈ allDecisionTapes n k := by
        refine (mem_allDecisionTapes_iff (k := k)).mpr ?_
        simp only [ω, List.length_append, List.length_replicate]; omega
      -- Apply aft_branch_on_negClause_progress on (canC, lt)!
      have hprog := aft_branch_on_negClause_progress S hnd_canC hlt_mem habs_canC hnot_lt
      obtain ⟨_, _, _, hsub1, hcc1, _, _, hsc_lt⟩ := hprog
      have hbr_some : (runBranchNegLits db pref).2.2.isSome = true := by
        dsimp only [aftLearnOnce] at hcc1
        cases hbc : (runBranchNegLits db pref).2.2 with
        | some _ => rfl
        | none =>
            exfalso
            have hbc' : (runBranchNegLits db (others ++ [lt])).2.2 = none := hbc
            rw [hbc'] at hcc1
            have hbr0 : cdclConflictCount (runBranchNegLits db pref).1 = 0 := by
              dsimp only [runBranchNegLits]
              obtain ⟨_, _, _, hu0cc, hu0wf, hu0dec, _, _, _, _, hu0out⟩ :=
                runUP_spec_pub (n + 1) (db := db) (tr := []) (decs := []) (L := 0)
                  rfl (fun _ h => by cases h) (fun _ h => by cases h) rfl (by omega)
              cases hu0 : (runUP db (n + 1) []).2.2 with
              | some _ => exact hu0cc
              | none =>
                  rw [hu0] at hu0out
                  have hbr := branchNegLitsAndUP_spec (db := db) pref
                    (tr := (runUP db (n + 1) []).2.1) (decs := pref)
                    hu0wf hu0out
                    (trailDecisionsFrom_mono (fun _ h => by cases h) hu0dec)
                    (fun _ h => h)
                  rw [cdclConflictCount_append, hu0cc, hbr.2.2.2.1]
            have hbr0' : cdclConflictCount (runBranchNegLits db (others ++ [lt])).1 = 0 := hbr0
            dsimp only [others] at hbr0' hcc1
            rw [cdclConflictCount_append, hbr0'] at hcc1
            simp [cdclConflictCount] at hcc1
      have hbr_eq : runBranchNegLits db ω = runBranchNegLits db pref :=
        runBranchNegLits_append_conflict hbr_some
      have hdb_eq : (randomCDCLTrial S db ω).2 = (aftLearnOnce S db others lt).2 := by
        unfold randomCDCLTrial aftLearnOnce
        simp only [hnot_ref, Bool.false_eq_true, ↓reduceIte]
        have hbr_eq' : runBranchNegLits db ω = runBranchNegLits db (others ++ [lt]) := hbr_eq
        rw [hbr_eq']
        cases (runBranchNegLits db (others ++ [lt])).2.2 <;> rfl
      refine ⟨ω, hω_mem, ?_⟩
      rw [hdb_eq]
      dsimp only [aftPot]
      simp only [hnot_ref, Bool.false_eq_true, ↓reduceIte]
      by_cases hnew_emp : (aftLearnOnce S db others lt).2.any List.isEmpty = true
      · simp only [hnew_emp, ↓reduceIte]
        have hraw : aftRawPot π db ≤ aftMaxPot π := by
          dsimp only [aftRawPot, aftMaxPot]
          rw [← list_sum_map_const (aftPairs π) (n + 1)]
          exact list_sum_map_le (aftPairs π) _ _ fun p _ => upScore_le db _
        omega
      · have hnew_f : (aftLearnOnce S db others lt).2.any List.isEmpty = false :=
          Bool.eq_false_iff.mpr hnew_emp
        simp only [hnew_f, Bool.false_eq_true, ↓reduceIte]
        have hpair_mem : (canC, lt) ∈ aftPairs π :=
          List.mem_flatMap.mpr ⟨canC, hcanC_in, List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt_mem, rfl⟩⟩
        have hsum_inc : ∀ (ps : List (Clause n × Lit n)) (f g : Clause n × Lit n → Nat),
            (∀ p ∈ ps, f p ≤ g p) →
            ∀ p₀ ∈ ps, f p₀ + 1 ≤ g p₀ →
            (ps.map f).sum + 1 ≤ (ps.map g).sum := by
          intro ps f g hle p₀ hp₀ hst
          induction ps with
          | nil => cases hp₀
          | cons q qs ih =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hp₀ with rfl | hm
              · have hrest := list_sum_map_le qs f g fun y hy => hle y (List.mem_cons_of_mem _ hy)
                omega
              · have hq := hle q List.mem_cons_self
                have hrec := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hm
                omega
        exact hsum_inc (aftPairs π)
          (fun p => upScore db ((dedupLits p.1).filter (fun q => decide (q ≠ p.2))))
          (fun p => upScore (aftLearnOnce S db others lt).2
            ((dedupLits p.1).filter (fun q => decide (q ≠ p.2))))
          (fun p _ => upScore_mono hsub1 _) (canC, lt) hpair_mem hsc_lt
  obtain ⟨ω₀, hω₀, hinc⟩ := hwitness
  refine ⟨⟨ω₀, hω₀, hinc⟩, ?_⟩
  have hsum := list_sum_map_ge_of_witness (allDecisionTapes n k)
    (fun ω => aftPot π (randomCDCLTrial S db ω).2) (aftPot π db)
    (fun ω _ => aftPot_mono π (randomCDCLTrial_spec S db ω).2.2.2.1) hω₀ hinc
  rw [allDecisionTapes_length] at hsum
  exact hsum

/-- Exact finite count of length-`T` sequences of uniform length-`k` decision tapes
(out of `((2 * n) ^ k) ^ T`) that fail to derive `[]` starting from database `db`. -/
def randomCDCLFailCount {n : Nat} (S : AssertingLearningScheme n) (k : Nat)
    (db : List (Clause n)) : Nat → Nat
  | 0 => if db.any List.isEmpty then 0 else 1
  | T + 1 => ((allDecisionTapes n k).map fun ω =>
      randomCDCLFailCount S k (randomCDCLTrial S db ω).2 T).sum

/-- Exact finite sum of final `aftPot π` over all `((2 * n) ^ k) ^ T` length-`T` trial sequences. -/
def randomCDCLPotSum {n : Nat} (S : AssertingLearningScheme n) {cnf : CNF n}
    (π : DAGResProof cnf) (k : Nat) (db : List (Clause n)) : Nat → Nat
  | 0 => aftPot π db
  | T + 1 => ((allDecisionTapes n k).map fun ω =>
      randomCDCLPotSum S π k (randomCDCLTrial S db ω).2 T).sum

/-- Exact finite sum of unrefuted trial steps (numerator of truncated expected stopping time
`E[τ_T] * ((2 * n) ^ k) ^ T`) over all `((2 * n) ^ k) ^ T` length-`T` trial sequences. -/
def randomCDCLTotalUnrefuted {n : Nat} (S : AssertingLearningScheme n) (k : Nat)
    (db : List (Clause n)) : Nat → Nat
  | 0 => 0
  | T + 1 =>
      (if db.any List.isEmpty then 0 else ((2 * n) ^ k) ^ (T + 1)) +
      ((allDecisionTapes n k).map fun ω =>
        randomCDCLTotalUnrefuted S k (randomCDCLTrial S db ω).2 T).sum

private theorem randomCDCLPotSum_le {n : Nat} (S : AssertingLearningScheme n)
    {cnf : CNF n} (π : DAGResProof cnf) (k : Nat) :
    ∀ (T : Nat) (db : List (Clause n)),
      randomCDCLPotSum S π k db T ≤ ((2 * n) ^ k) ^ T * (aftMaxPot π + 1)
  | 0, db => by simpa [randomCDCLPotSum] using aftPot_le π db
  | T + 1, db => by
      dsimp only [randomCDCLPotSum]
      have h1 := list_sum_map_le (allDecisionTapes n k)
        (fun ω => randomCDCLPotSum S π k (randomCDCLTrial S db ω).2 T)
        (fun _ => ((2 * n) ^ k) ^ T * (aftMaxPot π + 1))
        (fun ω _ => randomCDCLPotSum_le S π k T _)
      rw [list_sum_map_const, allDecisionTapes_length] at h1
      rw [Nat.pow_succ]
      calc ((allDecisionTapes n k).map fun ω =>
              randomCDCLPotSum S π k (randomCDCLTrial S db ω).2 T).sum
          ≤ (2 * n) ^ k * (((2 * n) ^ k) ^ T * (aftMaxPot π + 1)) := h1
        _ = ((2 * n) ^ k) ^ T * (2 * n) ^ k * (aftMaxPot π + 1) := by ac_rfl

private theorem randomCDCLFailCount_zero_of_empty {n : Nat} (S : AssertingLearningScheme n)
    (k : Nat) :
    ∀ (T : Nat) {db : List (Clause n)}, db.any List.isEmpty = true →
      randomCDCLFailCount S k db T = 0
  | 0, db, he => by simp [randomCDCLFailCount, he]
  | T + 1, db, he => by
      dsimp only [randomCDCLFailCount]
      have h0 : ∀ ω ∈ allDecisionTapes n k,
          randomCDCLFailCount S k (randomCDCLTrial S db ω).2 T = 0 := fun ω _ => by
        refine randomCDCLFailCount_zero_of_empty S k T ?_
        obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp he
        exact List.any_eq_true.mpr ⟨c, (randomCDCLTrial_spec S db ω).2.2.2.1 c hc, hce⟩
      have hle := list_sum_map_le (allDecisionTapes n k) _ (fun _ => 0)
        (fun ω hω => Nat.le_of_eq (h0 ω hω))
      rw [list_sum_map_const, Nat.mul_zero] at hle
      omega

private theorem randomCDCLFailCount_le_pow {n : Nat} (S : AssertingLearningScheme n) (k : Nat) :
    ∀ (T : Nat) (db : List (Clause n)),
      randomCDCLFailCount S k db T ≤ ((2 * n) ^ k) ^ T
  | 0, db => by dsimp only [randomCDCLFailCount]; split <;> simp
  | T + 1, db => by
      dsimp only [randomCDCLFailCount]
      have h1 := list_sum_map_le (allDecisionTapes n k)
        (fun ω => randomCDCLFailCount S k (randomCDCLTrial S db ω).2 T)
        (fun _ => ((2 * n) ^ k) ^ T)
        (fun ω _ => randomCDCLFailCount_le_pow S k T (randomCDCLTrial S db ω).2)
      rw [list_sum_map_const, allDecisionTapes_length] at h1
      rw [Nat.pow_succ, Nat.mul_comm]
      exact h1

private theorem randomCDCLFailCount_mul_le_totalUnrefuted {n : Nat}
    (S : AssertingLearningScheme n) (k : Nat) :
    ∀ (T : Nat) (db : List (Clause n)),
      T * randomCDCLFailCount S k db T ≤ randomCDCLTotalUnrefuted S k db T
  | 0, _ => by simp
  | T + 1, db => by
      dsimp only [randomCDCLTotalUnrefuted, randomCDCLFailCount]
      by_cases he : db.any List.isEmpty = true
      · have hz := randomCDCLFailCount_zero_of_empty S k (T + 1) he
        dsimp only [randomCDCLFailCount] at hz
        rw [hz, Nat.mul_zero]; exact Nat.zero_le _
      · have hef : db.any List.isEmpty = false := Bool.eq_false_iff.mpr he
        simp only [hef, Bool.false_eq_true, ↓reduceIte]
        have hih : ∀ ω ∈ allDecisionTapes n k,
            T * randomCDCLFailCount S k (randomCDCLTrial S db ω).2 T ≤
              randomCDCLTotalUnrefuted S k (randomCDCLTrial S db ω).2 T := fun ω _ =>
          randomCDCLFailCount_mul_le_totalUnrefuted S k T _
        have hsum_ih := list_sum_map_le (allDecisionTapes n k) _ _ hih
        rw [list_sum_map_mul_left] at hsum_ih
        have hfc_le := randomCDCLFailCount_le_pow S k (T + 1) db
        dsimp only [randomCDCLFailCount] at hfc_le
        rw [Nat.succ_mul]
        omega

private theorem randomCDCL_telescoping_supermartingale {n k : Nat} (hn : 0 < n)
    (S : AssertingLearningScheme n) {cnf : CNF n} (π : DAGResProof cnf)
    (hnw : narrowWidth π ≤ k) :
    ∀ (T : Nat) {db : List (Clause n)}, (∀ c ∈ cnf, c ∈ db) →
      randomCDCLTotalUnrefuted S k db T + ((2 * n) ^ k) ^ (T + 1) * aftPot π db ≤
        (2 * n) ^ k * randomCDCLPotSum S π k db T
  | 0, db, _ => by simp [randomCDCLTotalUnrefuted, randomCDCLPotSum]
  | T + 1, db, hcnf => by
      let M := (2 * n) ^ k
      have hih : ∀ ω ∈ allDecisionTapes n k,
          randomCDCLTotalUnrefuted S k (randomCDCLTrial S db ω).2 T +
            M ^ (T + 1) * aftPot π (randomCDCLTrial S db ω).2 ≤
            M * randomCDCLPotSum S π k (randomCDCLTrial S db ω).2 T := fun ω _ =>
        randomCDCL_telescoping_supermartingale hn S π hnw T
          (fun c hc => (randomCDCLTrial_spec S db ω).2.2.2.1 c (hcnf c hc))
      have hsum := list_sum_map_le (allDecisionTapes n k) _ _ hih
      rw [list_sum_map_add, list_sum_map_mul_left, list_sum_map_mul_left] at hsum
      dsimp only [randomCDCLTotalUnrefuted, randomCDCLPotSum]
      by_cases he : db.any List.isEmpty = true
      · simp only [he, ↓reduceIte, Nat.zero_add]
        have hpot_ge : M * aftPot π db ≤
            ((allDecisionTapes n k).map fun ω => aftPot π (randomCDCLTrial S db ω).2).sum := by
          have h1 := list_sum_map_le (allDecisionTapes n k) (fun _ => aftPot π db) _
            (fun ω _ => aftPot_mono π (randomCDCLTrial_spec S db ω).2.2.2.1)
          rw [list_sum_map_const, allDecisionTapes_length] at h1
          exact h1
        have hmul := Nat.mul_le_mul_left (M ^ (T + 1)) hpot_ge
        have hpow : M ^ (T + 2) * aftPot π db = M ^ (T + 1) * (M * aftPot π db) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        change _ + M ^ (T + 2) * aftPot π db ≤ M * _
        rw [hpow]
        omega
      · have hef : db.any List.isEmpty = false := Bool.eq_false_iff.mpr he
        simp only [hef, Bool.false_eq_true, ↓reduceIte]
        have hhit := (aft_random_cdcl_single_trial_hit_prob hn S π hnw hcnf hef).2
        have hmul := Nat.mul_le_mul_left (M ^ (T + 1)) hhit
        have hpow : M ^ (T + 1) * (M * aftPot π db + 1) =
            M ^ (T + 1) + M ^ (T + 2) * aftPot π db := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.add_comm]
        rw [hpow] at hmul
        change M ^ (T + 1) + _ + M ^ (T + 2) * aftPot π db ≤ M * _
        omega

/-- **Expected Stopping-Time Bound (`aft_random_cdcl_expected_trials_le`):**
for ANY `AssertingLearningScheme S`, `0 < n`, and `π : DAGResProof cnf` with `narrowWidth π ≤ k`,
the truncated expected number of randomized restart trials satisfies
`E[τ_T] ≤ (aftMaxPot π + 1) * (2 * n) ^ k` (written as an exact `Nat` finite sum inequality). -/
theorem aft_random_cdcl_expected_trials_le {n k : Nat} (hn : 0 < n)
    (S : AssertingLearningScheme n) {cnf : CNF n} (π : DAGResProof cnf)
    (hnw : narrowWidth π ≤ k) (T : Nat) :
    randomCDCLTotalUnrefuted S k cnf T ≤
      ((2 * n) ^ k) ^ T * ((aftMaxPot π + 1) * (2 * n) ^ k) := by
  have htel := randomCDCL_telescoping_supermartingale hn S π hnw T (db := cnf) (fun _ h => h)
  have hps := randomCDCLPotSum_le S π k T cnf
  have h1 := Nat.mul_le_mul_left ((2 * n) ^ k) hps
  have h2 : (2 * n) ^ k * (((2 * n) ^ k) ^ T * (aftMaxPot π + 1)) =
      ((2 * n) ^ k) ^ T * ((aftMaxPot π + 1) * (2 * n) ^ k) := by ac_rfl
  omega

/-- **Atserias–Fichte–Thurley (2011) Randomized Width-`k` Markov Probability Bound
(`aft_random_cdcl_width_k_prob`):**
for ANY `AssertingLearningScheme S` (including `1-UIP` and `Last-UIP`), `0 < n`, and `π` with
`narrowWidth π ≤ k`, after `T` uniform length-`k` restart trials (completely oblivious to `π`!),
the failure probability is at most `(aftMaxPot π + 1) * (2 * n) ^ k / T` — expressed with exact
integer arithmetic:
`T * randomCDCLFailCount S k cnf T ≤ ((aftMaxPot π + 1) * (2 * n) ^ k) * ((2 * n) ^ k) ^ T`,
with `aftMaxPot π ≤ min (π.size * k * (n + 1)) ((2 * n + 1) ^ k * k * (n + 1))`. -/
theorem aft_random_cdcl_width_k_prob {n k : Nat} (hn : 0 < n)
    (S : AssertingLearningScheme n) {cnf : CNF n} (π : DAGResProof cnf)
    (hnw : narrowWidth π ≤ k) (T : Nat) :
    T * randomCDCLFailCount S k cnf T ≤
      ((aftMaxPot π + 1) * (2 * n) ^ k) * ((2 * n) ^ k) ^ T ∧
    aftMaxPot π ≤ π.size * k * (n + 1) ∧
    aftMaxPot π ≤ (2 * n + 1) ^ k * k * (n + 1) := by
  have h1 := randomCDCLFailCount_mul_le_totalUnrefuted S k T cnf
  have h2 := aft_random_cdcl_expected_trials_le hn S π hnw T
  have h3 := aftMaxPot_le π hnw
  refine ⟨Nat.le_trans h1 (by rw [Nat.mul_comm]; exact h2), h3.1, h3.2⟩

private theorem randomCDCLFailCount_add_epoch {n : Nat} (S : AssertingLearningScheme n) (k : Nat)
    (T₂ : Nat) (B : Nat) :
    ∀ (T₁ : Nat) (db : List (Clause n)) (P : List (Clause n) → Prop),
      P db →
      (∀ d ω, P d → P (randomCDCLTrial S d ω).2) →
      (∀ d, P d → B * randomCDCLFailCount S k d T₂ ≤ ((2 * n) ^ k) ^ T₂) →
      B * randomCDCLFailCount S k db (T₁ + T₂) ≤
        randomCDCLFailCount S k db T₁ * ((2 * n) ^ k) ^ T₂
  | 0, db, P, hP, _, hT2 => by
      simp only [Nat.zero_add, randomCDCLFailCount]
      by_cases he : db.any List.isEmpty = true
      · simp only [he, ↓reduceIte, Nat.zero_mul]
        rw [randomCDCLFailCount_zero_of_empty S k T₂ he, Nat.mul_zero]
      · have hef : db.any List.isEmpty = false := Bool.eq_false_iff.mpr he
        simp only [hef, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
        exact hT2 db hP
  | T₁ + 1, db, P, hP, hstep, hT2 => by
      have heq : T₁ + 1 + T₂ = (T₁ + T₂) + 1 := by omega
      rw [heq]
      dsimp only [randomCDCLFailCount]
      rw [← list_sum_map_mul_left]
      have hle := list_sum_map_le (allDecisionTapes n k)
        (fun ω => B * randomCDCLFailCount S k (randomCDCLTrial S db ω).2 (T₁ + T₂))
        (fun ω => randomCDCLFailCount S k (randomCDCLTrial S db ω).2 T₁ * ((2 * n) ^ k) ^ T₂)
        (fun ω _ => randomCDCLFailCount_add_epoch S k T₂ B T₁ _ P (hstep db ω hP) hstep hT2)
      have hmul_r : ∀ (xs : List (List (Lit n))) (f : List (Lit n) → Nat) (c : Nat),
          (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
        intro xs f c
        induction xs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      rw [hmul_r] at hle
      exact hle

/-- **Exponential High-Probability Width-`k` Automatability by Randomized `CDCL` with Restarts
(`aft_random_cdcl_width_k_whp`):**
setting the epoch length `T₀ := 2 * (aftMaxPot π + 1) * (2 * n) ^ k = n ^ {O(k)}`, after
`r` consecutive epochs (`r * T₀` uniform restart trials, completely oblivious to `π`!), the
failure probability is at most `2 ^ (-r)`:
`2 ^ r * randomCDCLFailCount S k cnf (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀)`! -/
theorem aft_random_cdcl_width_k_whp {n k : Nat} (hn : 0 < n)
    (S : AssertingLearningScheme n) {cnf : CNF n} (π : DAGResProof cnf)
    (hnw : narrowWidth π ≤ k) (r : Nat) :
    let T₀ := 2 * ((aftMaxPot π + 1) * (2 * n) ^ k)
    2 ^ r * randomCDCLFailCount S k cnf (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀) ∧
    T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k := by
  intro T₀
  have hT0_half : ∀ db : List (Clause n), (∀ c ∈ cnf, c ∈ db) →
      2 * randomCDCLFailCount S k db T₀ ≤ ((2 * n) ^ k) ^ T₀ := by
    intro db hdb
    have h1 := randomCDCLFailCount_mul_le_totalUnrefuted S k T₀ db
    have htel := randomCDCL_telescoping_supermartingale hn S π hnw T₀ hdb
    have hps := randomCDCLPotSum_le S π k T₀ db
    have hmul := Nat.mul_le_mul_left ((2 * n) ^ k) hps
    have hbound : T₀ * randomCDCLFailCount S k db T₀ ≤
        ((aftMaxPot π + 1) * (2 * n) ^ k) * ((2 * n) ^ k) ^ T₀ := by
      have hcomm : (2 * n) ^ k * (((2 * n) ^ k) ^ T₀ * (aftMaxPot π + 1)) =
          ((aftMaxPot π + 1) * (2 * n) ^ k) * ((2 * n) ^ k) ^ T₀ := by ac_rfl
      omega
    have hpos : 0 < (aftMaxPot π + 1) * (2 * n) ^ k :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
    have hrew : T₀ * randomCDCLFailCount S k db T₀ =
        ((aftMaxPot π + 1) * (2 * n) ^ k) * (2 * randomCDCLFailCount S k db T₀) := by
      dsimp only [T₀]; ac_rfl
    rw [hrew] at hbound
    exact Nat.le_of_mul_le_mul_left hbound hpos
  have hamp : ∀ m : Nat, 2 ^ m * randomCDCLFailCount S k cnf (m * T₀) ≤
      ((2 * n) ^ k) ^ (m * T₀) := by
    intro m
    induction m with
    | zero =>
        simp only [Nat.pow_zero, Nat.zero_mul, Nat.one_mul]
        exact randomCDCLFailCount_le_pow S k 0 cnf
    | succ m ih =>
        have hstep := randomCDCLFailCount_add_epoch S k T₀ 2 (m * T₀) cnf
          (fun d => ∀ c ∈ cnf, c ∈ d) (fun _ h => h)
          (fun d ω hd c hc => (randomCDCLTrial_spec S d ω).2.2.2.1 c (hd c hc)) hT0_half
        have hm1 := Nat.mul_le_mul_left (2 ^ m) hstep
        have hm2 := Nat.mul_le_mul_right (((2 * n) ^ k) ^ T₀) ih
        have hpow_l : 2 ^ (m + 1) * randomCDCLFailCount S k cnf ((m + 1) * T₀) =
            2 ^ m * (2 * randomCDCLFailCount S k cnf (m * T₀ + T₀)) := by
          rw [Nat.pow_succ, Nat.succ_mul m T₀, Nat.mul_assoc]
        have hpow_r : ((2 * n) ^ k) ^ ((m + 1) * T₀) =
            ((2 * n) ^ k) ^ (m * T₀) * ((2 * n) ^ k) ^ T₀ := by
          rw [Nat.succ_mul m T₀, Nat.pow_add]
        rw [hpow_l, hpow_r]
        exact Nat.le_trans hm1 (by rw [← Nat.mul_assoc]; exact hm2)
  have hmax := (aftMaxPot_le π hnw).2
  refine ⟨hamp r, ?_⟩
  dsimp only [T₀]
  have h1 : (aftMaxPot π + 1) * (2 * n) ^ k ≤ ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hmax)
  have h2 := Nat.mul_le_mul_left 2 h1
  simpa [Nat.mul_assoc] using h2

/-- **Randomized Width-`k` Automatability from `HasNarrowWidthRefutation`:**
for any `cnf : CNF n` (`0 < n`) with `HasNarrowWidthRefutation cnf k`, oblivious randomized `CDCL`
under ANY `AssertingLearningScheme S` (e.g., `1-UIP`) refutes `cnf` with probability `≥ 1 - 2 ^ (-r)`
within `r * 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k` restart trials! -/
theorem aft_random_cdcl_automates_narrowWidth {n k : Nat} (hn : 0 < n)
    (S : AssertingLearningScheme n) {cnf : CNF n} (href : HasNarrowWidthRefutation cnf k)
    (r : Nat) :
    ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
      2 ^ r * randomCDCLFailCount S k cnf (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀) := by
  obtain ⟨π, hnw, _, _, _, _⟩ := narrowWidth_implies_poly_dagRes_and_sa href
  have h := aft_random_cdcl_width_k_whp hn S π hnw r
  exact ⟨2 * ((aftMaxPot π + 1) * (2 * n) ^ k), h.2, h.1⟩

end PNP.AFTBoundedWidthCDCLSimulation
