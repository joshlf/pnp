/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import PNP.AHIMyopicDrunkenDPLLCore
import PNP.AHIPlantedLinearSatHardnessCore
import PNP.ABSRWAC02UpperBounds

/-!
# Exponential `2^{Ω(n)}` Lower Bounds for `DrunkenDPLL` & `K`-Myopic `DPLL` on Satisfiable CNFs

Mechanizes both main exponential lower bounds of Alekhnovich, Hirsch, and Itsykson (*ICALP* 2004 /
*Journal of Automated Reasoning* 35(1–3):51–72, 2006, `doi:10.1007/s10817-005-9006-x`) for SAT-finding
`DPLL` algorithms on satisfiable planted `𝔽₂`-expander linear-system formulas `plantedLinearCNF A α*`
(`A = explicitFullRankExpanderMat n`), together with polynomial-time `𝔽₂` Gaussian elimination,
`UnrestrictedDPLL`, and UNSAT contrast theorems:

1. **Section 1 — Operational SAT-`DPLL` Lemmas & Planted-CNF Step Characterization:**
   - Proves `dpllSatTree_result_eq_true_of_sat` and `dpllSatTree_result_eq_false_of_unsat`.
   - Proves `planted_allClausesSatBy_false_of_unassigned`, `planted_unitProp_spec`,
     `not_unitRow_var_not_pure`, and `planted_pureLit_spec` for full-rank planted CNFs.

2. **Section 2 — `DrunkenDPLL` Exponential Lower Bound on Satisfiable Formulas (`ahi_drunken_dpll_sat_exp_lb`):**
   - For all `n ≥ 2560000000` (`r = n / 40000000 ≥ 64`), every planted assignment `α*`, and every
     adaptive `DrunkenHeuristic n`, at most a `2 ^ (-(r / 16))` fraction of coin sequences
     `ω ∈ {0, 1}^n` solve satisfiable `plantedLinearCNF (explicitFullRankExpanderMat n) α*` in fewer
     than `2 ^ (r / 8)` steps (`≥ 2 ^ (n / 320000000)` with probability `≥ 1 - 2 ^ (-n / 640000000)`).

3. **Section 3 — `K`-Myopic `DPLL` Exponential Lower Bound (`ahi_myopic_dpll_sat_exp_lb`):**
   - Proves `makeMyopicView_eq_on_aff` (exact view invariance across `affSubspace A ρ αBase (Q ∪ unitRows A ρ)`)
     and `myopicQuery_affine_partition` (exact affine fiber decomposition for adaptive `K`-query trees).
   - Proves that for all `n ≥ 2560000000`, `1 ≤ K ≤ r / 16`, and every adaptive `MyopicHeuristic K n`,
     over random planted `α* ∈ {0, 1}^n` (`plantedLinearCNF A α*` always satisfiable!), at most a
     `2 ^ (-(r / (4 * K + 16)))` fraction finish in `< 2 ^ (r / 8)` steps, forcing both high-probability
     and expected `2 ^ Ω(n)` running time.

4. **Section 4 — Gaussian Elimination Upper Bound vs. UNSAT Contrast (`ahi_sat_vs_unsat_dpll_and_poly_gaussian`):**
   - Implements computable `f2GaussSolve` over `𝔽₂` (`O(m * n^2)` bit operations) with constructive
     soundness (`f2GaussSolve_sound`), completeness (`f2GaussSolve_complete_of_inj`), and an explicit
     `UnrestrictedHeuristic` `gaussianDPLLHeuristic` solving `plantedLinearCNF A α*` in `≤ n + 1` steps.
   - Contrasts `DrunkenDPLL`/`MyopicDPLL` satisfiable hardness against `UnrestrictedDPLL` & `𝔽₂`
     Gaussian elimination on satisfiable `plantedLinearCNF A α*`, and against `2 ^ Ω(n)` `UnrestrictedDPLL`
     & `DAGRes` hardness on unsatisfiable `f2LinearSystemCNF A bBad` and `expanderMod2CNF n`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AHISatisfiableDPLLExpLBTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BKPSDPLLOrderedAverageCase
open PNP.BKPSSuperlinearResolutionLB (litNeg)
open PNP.AHIMyopicDrunkenDPLLCore
open PNP.AHIPlantedLinearSatHardnessCore

/-! ## Section 1: Operational SAT-`DPLL` Helpers & Planted-CNF Step Properties -/

private lemma pureLit_preserves_sat {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {l : Lit n} {a : Assignment n} (hpure : litIsPureIn cnf ρ l = true)
    (hag : assignAgrees a ρ) (hsat : cnf.eval a = true) :
    let a' : Assignment n := fun v => if v = l.var then l.sign else a v
    cnf.eval a' = true ∧ assignAgrees a' (assignSet ρ l.var l.sign) := by
  simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpure
  obtain ⟨hnone, hcls⟩ := hpure
  intro a'
  have hag' : assignAgrees a' (assignSet ρ l.var l.sign) := by
    rw [assignAgrees_assignSet_iff hnone]
    refine ⟨fun u bu hu => ?_, by simp [a']⟩
    have hne : u ≠ l.var := fun h => by rw [h, hnone] at hu; cases hu
    simp [a', hne, hag u bu hu]
  refine ⟨(CNF.eval_eq_true_iff cnf a').mpr fun c hc => ?_, hag'⟩
  rcases hcls c hc with hcsat | hnin
  · obtain ⟨lt, hlt, hρlt⟩ := (clauseSatisfiedBy_iff ρ c).mp hcsat
    refine (Clause.eval_eq_true_iff c a').mpr ⟨lt, hlt, ?_⟩
    have hne : lt.var ≠ l.var := fun h => by rw [h, hnone] at hρlt; cases hρlt
    simp [Lit.eval, a', hne, hag lt.var lt.sign hρlt]
  · have hc_eval := (CNF.eval_eq_true_iff cnf a).mp hsat c hc
    obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff c a).mp hc_eval
    refine (Clause.eval_eq_true_iff c a').mpr ⟨lt, hlt, ?_⟩
    by_cases hvar : lt.var = l.var
    · have hsign : lt.sign = l.sign := by
        cases hls : lt.sign <;> cases hll : l.sign
        · rfl
        · exfalso; apply hnin
          have heq : litNeg l = lt := by
            cases lt; cases l; simp only [litNeg] at *; simp_all
          rwa [heq]
        · exfalso; apply hnin
          have heq : litNeg l = lt := by
            cases lt; cases l; simp only [litNeg] at *; simp_all
          rwa [heq]
        · rfl
      simp [Lit.eval, a', hvar, hsign]
    · simp only [Lit.eval, a', hvar, ↓reduceIte]
      exact hlta

/-- Whenever `cnf` has a satisfying extension `a` agreeing with `ρ`, any valid `DPLLSatTree`
at `ρ` returns `true`. -/
theorem dpllSatTree_result_eq_true_of_sat {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : DPLLSatTree n} (hv : t.isValid cnf ρ = true)
    (hsat : ∃ a : Assignment n, cnf.eval a = true ∧ assignAgrees a ρ) :
    t.result = true := by
  obtain ⟨a, ha_cnf, ha_ρ⟩ := hsat
  induction t generalizing ρ a with
  | sat _ => rfl
  | falsified c =>
      exfalso
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hc_eval := (CNF.eval_eq_true_iff cnf a).mp ha_cnf c hv.1
      obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff c a).mp hc_eval
      have hfl := (Clause.falsifiedBy_iff ρ c).mp hv.2 lt hlt
      have ha_lt := ha_ρ lt.var (!lt.sign) hfl
      dsimp only [Lit.eval] at hlta
      rw [ha_lt] at hlta
      cases hbs : lt.sign <;> simp [hbs] at hlta
  | unitProp c l sub ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hc_mem, hunit⟩, hsub⟩ := hv
      simp only [clauseIsUnitAt, Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hunit
      obtain ⟨⟨hl_c, hnone⟩, hall⟩ := hunit
      have hc_eval := (CNF.eval_eq_true_iff cnf a).mp ha_cnf c hc_mem
      obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff c a).mp hc_eval
      have hal : a l.var = l.sign := by
        rcases hall lt hlt with h_eq | h_fals
        · subst h_eq
          dsimp only [Lit.eval] at hlta
          exact beq_iff_eq.mp hlta
        · exfalso
          have ha_lt := ha_ρ lt.var (!lt.sign) h_fals
          dsimp only [Lit.eval] at hlta
          rw [ha_lt] at hlta
          cases hbs : lt.sign <;> simp [hbs] at hlta
      exact ih hsub a ha_cnf ((assignAgrees_assignSet_iff hnone).mpr ⟨ha_ρ, hal⟩)
  | pureLit l sub ih =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hpure, hsub⟩ := hv
      obtain ⟨hsat', hag'⟩ := pureLit_preserves_sat hpure ha_ρ ha_cnf
      exact ih hsub _ hsat' hag'
  | branchFirst _ _ onFirst _ =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true] at hv
      exact hv.1.2
  | branchBoth v b onFirst onSecond ihL ihR =>
      simp only [DPLLSatTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none,
        Bool.not_eq_true'] at hv
      obtain ⟨⟨⟨hnone, hf1⟩, hv1⟩, hv2⟩ := hv
      by_cases hab : a v = b
      · exfalso
        have ht1 := ihL hv1 a ha_cnf ((assignAgrees_assignSet_iff hnone).mpr ⟨ha_ρ, hab⟩)
        rw [ht1] at hf1
        cases hf1
      · have hnb : a v = !b := by revert hab; cases a v <;> cases b <;> simp
        exact ihR hv2 a ha_cnf ((assignAgrees_assignSet_iff hnone).mpr ⟨ha_ρ, hnb⟩)

/-- Whenever no total extension of `ρ` satisfies `cnf`, any valid `DPLLSatTree` at `ρ`
returns `false`. -/
theorem dpllSatTree_result_eq_false_of_unsat {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : DPLLSatTree n} (hv : t.isValid cnf ρ = true)
    (hunsat : ∀ a : Assignment n, assignAgrees a ρ → cnf.eval a = false) :
    t.result = false := by
  by_contra hne
  have htrue : t.result = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨a, ha, hag⟩ := dpllSatTree_sat_sound hv htrue
  have hf := hunsat a hag
  rw [hf] at ha
  cases ha

/-- On any full-column-rank planted CNF `plantedLinearCNF A αStar`, a partial assignment `ρ`
with `(domFinset ρ).card < n` cannot satisfy all clauses of the formula. -/
theorem planted_allClausesSatBy_false_of_unassigned {m n : Nat} {A : F2Matrix m n}
    (hinj : Function.Injective (f2MatVec A)) (αStar : Assignment n) {ρ : PartialAssign n}
    (hcard : (domFinset ρ).card < n) :
    allClausesSatBy (plantedLinearCNF A αStar) ρ = false := by
  by_contra hne
  have hsat : allClausesSatBy (plantedLinearCNF A αStar) ρ = true :=
    Bool.eq_true_of_not_eq_false hne
  have hlt : (domFinset ρ).card < (Finset.univ : Finset (Fin n)).card := by
    rwa [Finset.card_univ, Fintype.card_fin]
  have hne_sub : (Finset.univ \ domFinset ρ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ domFinset ρ := Finset.sdiff_eq_empty_iff_subset.mp heq
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨w, hw⟩ := hne_sub
  have hw_none : ρ w = none := by
    have hnin := (Finset.mem_sdiff.mp hw).2
    rw [mem_domFinset_iff] at hnin
    cases hρ : ρ w <;> simp_all
  let a₁ := extendDefault ρ
  let a₂ := flipBit a₁ w
  have ha₁ : (plantedLinearCNF A αStar).eval a₁ = true :=
    allClausesSatBy_sound hsat (extendDefault_agrees ρ)
  have hag₂ : assignAgrees a₂ ρ := fun u bu hu => by
    have hne_uw : u ≠ w := fun heq => by rw [heq, hw_none] at hu; cases hu
    dsimp only [a₂]
    rw [flipBit_ne a₁ hne_uw]
    exact extendDefault_agrees ρ u bu hu
  have ha₂ : (plantedLinearCNF A αStar).eval a₂ = true := allClausesSatBy_sound hsat hag₂
  have heq₁ : a₁ = αStar := plantedLinearCNF_unique_sat hinj ha₁
  have heq₂ : a₂ = αStar := plantedLinearCNF_unique_sat hinj ha₂
  have hbw : a₂ w = a₁ w := by rw [heq₁, heq₂]
  dsimp only [a₂] at hbw
  rw [flipBit_self] at hbw
  cases h : a₁ w <;> simp [h] at hbw

/-- Unit-propagation characterization on `plantedLinearCNF A αStar`: any clause `c` unit at `l`
under `ρ` consistent with `αStar` satisfies `l.sign = αStar l.var` and forces `l.var` from
`(domFinset ρ, unitRows A ρ)`. -/
theorem planted_unitProp_spec {m n : Nat} {A : F2Matrix m n}
    {αStar : Assignment n} {ρ : PartialAssign n} (hag : assignAgrees αStar ρ)
    {c : Clause n} {l : Lit n}
    (hc : c ∈ plantedLinearCNF A αStar) (hunit : clauseIsUnitAt ρ c l = true) :
    l.sign = αStar l.var ∧ ForcedVar A (domFinset ρ) (unitRows A ρ) l.var := by
  dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc
  obtain ⟨i₀, _, hci₀⟩ := List.mem_flatMap.mp hc
  simp only [clauseIsUnitAt, Bool.and_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hunit
  obtain ⟨⟨hl_c, hnone⟩, hall⟩ := hunit
  have hne : rowSupport A i₀ ≠ [] := fun hnil => by
    rw [hnil] at hci₀
    cases hparity : f2MatVec A αStar i₀ <;> simp [parityClausesAux, hparity] at hci₀
    rw [hci₀] at hl_c
    cases hl_c
  have hmap := mem_parityClausesAux_map_var hne hci₀
  have hrow_eval : (parityClausesAux (rowSupport A i₀) (f2MatVec A αStar i₀)).eval αStar = true := by
    have hsat := plantedLinearCNF_sat A αStar
    exact (CNF.eval_eq_true_iff _ αStar).mpr fun c' hc' =>
      (CNF.eval_eq_true_iff _ αStar).mp hsat c'
        (List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hc'⟩)
  have hc_eval : c.eval αStar = true := (CNF.eval_eq_true_iff _ αStar).mp hrow_eval c hci₀
  have hsign : l.sign = αStar l.var := by
    obtain ⟨lt, hlt, hlta⟩ := (Clause.eval_eq_true_iff c αStar).mp hc_eval
    rcases hall lt hlt with rfl | h_fals
    · dsimp only [Lit.eval] at hlta; exact (beq_iff_eq.mp hlta).symm
    · exfalso
      have hα := hag lt.var (!lt.sign) h_fals
      dsimp only [Lit.eval] at hlta
      rw [hα] at hlta
      cases hbs : lt.sign <;> simp [hbs] at hlta
  have hall_vars : ∀ w ∈ rowSupport A i₀, w ≠ l.var → (ρ w).isSome = true := by
    intro w hw hne_wl
    rw [← hmap] at hw
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hw
    have hne_lt : lt ≠ l := fun h => hne_wl (congrArg Lit.var h)
    rcases hall lt hlt with h_eq | h_fals
    · exact False.elim (hne_lt h_eq)
    · rw [h_fals]; rfl
  have hi₀_unit : i₀ ∈ unitRows A ρ := by
    simp only [unitRows, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : ∀ x ∈ (rowSupport A i₀).filter (fun j => (ρ j).isNone), x ∈ [l.var] := by
      intro x hx
      obtain ⟨hx_rs, hx_none⟩ := List.mem_filter.mp hx
      by_cases hxl : x = l.var
      · simp [hxl]
      · exfalso
        have hsome := hall_vars x hx_rs hxl
        cases hρ : ρ x <;> simp_all
    exact PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
      ((rowSupport_nodup A i₀).filter _) hsub
  refine ⟨hsign, [i₀], List.nodup_singleton i₀, fun i hi => ?_, fun k hk => ?_⟩
  · rcases List.mem_singleton.mp hi with rfl; exact hi₀_unit
  · dsimp only [xorList]
    rw [Bool.xor_false]
    by_cases hkl : k = l.var
    · subst hkl
      have hl_rs : l.var ∈ rowSupport A i₀ := by rw [← hmap]; exact List.mem_map.mpr ⟨l, hl_c, rfl⟩
      simp [(mem_rowSupport_iff A i₀ l.var).mp hl_rs]
    · rw [decide_eq_false hkl]
      by_contra htrue
      have hAik : A i₀ k = true := Bool.eq_true_of_not_eq_false htrue
      have hk_some := hall_vars k ((mem_rowSupport_iff A i₀ k).mpr hAik) hkl
      exact hk ((mem_domFinset_iff ρ k).mpr hk_some)

/-- If variable `l.var` is unassigned under `ρ` (`assignAgrees αStar ρ`) and occurs in a non-unit
row `i₀ ∉ unitRows A ρ` of `A`, then `l` cannot be pure in `plantedLinearCNF A αStar` under `ρ`. -/
theorem not_unitRow_var_not_pure {m n : Nat} {A : F2Matrix m n}
    {αStar : Assignment n} {ρ : PartialAssign n} (hag : assignAgrees αStar ρ)
    (l : Lit n) (i₀ : Fin m) (hAi₀ : A i₀ l.var = true) (hnonunit : i₀ ∉ unitRows A ρ)
    (hnone : ρ l.var = none) :
    litIsPureIn (plantedLinearCNF A αStar) ρ l = false := by
  let un := (rowSupport A i₀).filter (fun j => (ρ j).isNone)
  have hge2 : 2 ≤ un.length := by
    by_contra hlt
    apply hnonunit
    simp only [unitRows, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_of_not_lt hlt
  have hl_un : l.var ∈ un := List.mem_filter.mpr
    ⟨(mem_rowSupport_iff A i₀ l.var).mpr hAi₀, by simp [hnone]⟩
  have hex_w : ∃ w ∈ un, w ≠ l.var := by
    by_contra hnone_w
    have hsub : ∀ x ∈ un, x ∈ [l.var] := fun x hx => by
      by_cases hxl : x = l.var
      · simp [hxl]
      · exact False.elim (hnone_w ⟨x, hx, hxl⟩)
    have hle1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
      ((rowSupport_nodup A i₀).filter _) hsub
    simp only [List.length_singleton] at hle1
    exact Nat.not_le_of_gt (by omega : 1 < un.length) hle1
  obtain ⟨w, hw_un, hwl⟩ := hex_w
  have hw_rs : w ∈ rowSupport A i₀ := (List.mem_filter.mp hw_un).1
  have hAw : A i₀ w = true := (mem_rowSupport_iff A i₀ w).mp hw_rs
  have hw_none : ρ w = none := Option.isNone_iff_eq_none.mp (List.mem_filter.mp hw_un).2
  let flipW : Bool := if l.sign = αStar l.var then !(αStar w) else αStar w
  let σ : Assignment n := fun u =>
    if u = l.var then l.sign else if u = w then flipW else αStar u
  have hσ_ag : assignAgrees σ ρ := fun u bu hu => by
    have hu_l : u ≠ l.var := fun h => by rw [h, hnone] at hu; cases hu
    have hu_w : u ≠ w := fun h => by rw [h, hw_none] at hu; cases hu
    simp [σ, hu_l, hu_w, hag u bu hu]
  have hxor_diff : f2Dot (A i₀) σ = !(f2MatVec A αStar i₀) := by
    have hpt : ∀ k : Fin n, (A i₀ k && σ k) =
        xor (A i₀ k && αStar k)
          (if k = (if l.sign = αStar l.var then w else l.var) then true else false) := by
      intro k
      by_cases hkl : k = l.var
      · rw [hkl]
        have hnw : l.var ≠ w := Ne.symm hwl
        by_cases hs : l.sign = αStar l.var
        · simp [σ, hAi₀, hs, hnw]
        · simp [σ, hAi₀, hs]
          cases hls : l.sign <;> cases ha : αStar l.var <;> simp_all
      · by_cases hkw : k = w
        · rw [hkw]
          have hnw : w ≠ l.var := hwl
          by_cases hs : l.sign = αStar l.var
          · simp [σ, flipW, hnw, hAw, hs]
          · simp [σ, flipW, hnw, hAw, hs]
        · by_cases hs : l.sign = αStar l.var
          · simp [σ, hkl, hkw, hs]
          · simp [σ, hkl, hkw, hs]
    let piv : Fin n := if l.sign = αStar l.var then w else l.var
    have h1 : f2Dot (A i₀) σ =
        xor (f2MatVec A αStar i₀)
          (xorList (fun k => if k = piv then true else false) (List.finRange n)) := by
      dsimp only [f2MatVec]
      rw [f2Dot_eq_xorList, f2Dot_eq_xorList, ← ahi_xorList_xor]
      exact ahi_xorList_congr fun k _ => hpt k
    rw [h1, ahi_xorList_point_ite piv true (List.nodup_finRange n) (List.mem_finRange piv)]
    cases f2MatVec A αStar i₀ <;> rfl
  have hblock_false : (parityClausesAux (rowSupport A i₀) (f2MatVec A αStar i₀)).eval σ = false := by
    rw [parityClausesAux_eval]
    have hxor : xorList σ (rowSupport A i₀) = f2Dot (A i₀) σ := by
      rw [f2Dot_eq_xorList]
      dsimp only [rowSupport]
      exact ahi_xorList_filter_eq (fun j => A i₀ j) σ (List.finRange n)
    rw [hxor, hxor_diff]
    cases f2MatVec A αStar i₀ <;> rfl
  have hex_c : ∃ c ∈ parityClausesAux (rowSupport A i₀) (f2MatVec A αStar i₀),
      c.eval σ = false := by
    by_contra hnone_c
    have hall_t : (parityClausesAux (rowSupport A i₀) (f2MatVec A αStar i₀)).eval σ = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      by_contra hf
      exact hnone_c ⟨c, hc, Bool.eq_false_of_not_eq_true hf⟩
    rw [hall_t] at hblock_false
    cases hblock_false
  obtain ⟨c, hci₀, hc_false⟩ := hex_c
  have hc_cnf : c ∈ plantedLinearCNF A αStar :=
    List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hci₀⟩
  have hne_rs : rowSupport A i₀ ≠ [] := by
    intro hnil
    have : l.var ∈ rowSupport A i₀ := (mem_rowSupport_iff A i₀ l.var).mpr hAi₀
    rw [hnil] at this; cases this
  have hmap := mem_parityClausesAux_map_var hne_rs hci₀
  have hneg_in : litNeg l ∈ c := by
    have hl_var_in : l.var ∈ c.map Lit.var := by
      rw [hmap]; exact (mem_rowSupport_iff A i₀ l.var).mpr hAi₀
    obtain ⟨lt, hlt, hlt_var⟩ := List.mem_map.mp hl_var_in
    have hlt_eval : lt.eval σ = false := by
      by_contra hlt_t
      have hct : c.eval σ = true :=
        (Clause.eval_eq_true_iff c σ).mpr ⟨lt, hlt, Bool.eq_true_of_not_eq_false hlt_t⟩
      rw [hct] at hc_false; cases hc_false
    have hlt_sign : lt.sign = !(l.sign) := by
      simp only [Lit.eval, σ, hlt_var, ↓reduceIte] at hlt_eval
      cases hlts : lt.sign <;> cases hls : l.sign <;> simp_all
    have heq : litNeg l = lt := by
      cases lt; cases l; simp only [litNeg] at *; simp_all
    rwa [heq]
  have hnot_sat : clauseSatisfiedBy ρ c = false := by
    refine Bool.eq_false_iff.mpr fun hsat => ?_
    obtain ⟨lt, hlt, hρlt⟩ := (clauseSatisfiedBy_iff ρ c).mp hsat
    have hlt_eval : lt.eval σ = true := by
      dsimp only [Lit.eval]
      rw [hσ_ag lt.var lt.sign hρlt]
      exact beq_self_eq_true _
    have hct : c.eval σ = true := (Clause.eval_eq_true_iff c σ).mpr ⟨lt, hlt, hlt_eval⟩
    rw [hct] at hc_false; cases hc_false
  simp only [litIsPureIn, Bool.and_eq_false_iff, List.all_eq_false]
  right
  exact ⟨c, hc_cnf, by simp [hnot_sat, hneg_in]⟩

/-- Pure-literal characterization on `plantedLinearCNF A αStar` when `A` has full column rank
and every column is nonempty: any pure literal `l` under `ρ` consistent with `αStar` satisfies
`l.sign = αStar l.var` and forces `l.var` from `(domFinset ρ, unitRows A ρ)`. -/
theorem planted_pureLit_spec {m n : Nat} {A : F2Matrix m n}
    (hinj : Function.Injective (f2MatVec A))
    (hcol : ∀ j : Fin n, ∃ i : Fin m, A i j = true)
    {αStar : Assignment n} {ρ : PartialAssign n} (hag : assignAgrees αStar ρ) {l : Lit n}
    (hpure : litIsPureIn (plantedLinearCNF A αStar) ρ l = true) :
    l.sign = αStar l.var ∧ ForcedVar A (domFinset ρ) (unitRows A ρ) l.var := by
  obtain ⟨hsat', _⟩ := pureLit_preserves_sat hpure hag (plantedLinearCNF_sat A αStar)
  have ha'_eq : (fun v => if v = l.var then l.sign else αStar v) = αStar :=
    plantedLinearCNF_unique_sat hinj hsat'
  have hsign : l.sign = αStar l.var := by
    have h := congrFun ha'_eq l.var
    simpa using h
  have hnone : ρ l.var = none := by
    simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
    exact hpure.1
  obtain ⟨i₀, hAi₀⟩ := hcol l.var
  have hi₀_unit : i₀ ∈ unitRows A ρ := by
    by_contra hnu
    have hbad := not_unitRow_var_not_pure hag l i₀ hAi₀ hnu hnone
    rw [hbad] at hpure; cases hpure
  have hall_dom : ∀ k : Fin n, A i₀ k = true → k ≠ l.var → k ∈ domFinset ρ := by
    intro k hAik hkne
    by_contra hk_nin
    have hk_in : k ∈ (rowSupport A i₀).filter (fun j => (ρ j).isNone) :=
      List.mem_filter.mpr ⟨(mem_rowSupport_iff A i₀ k).mpr hAik, by
        rw [mem_domFinset_iff] at hk_nin
        cases hρ : ρ k <;> simp_all⟩
    have hl_in : l.var ∈ (rowSupport A i₀).filter (fun j => (ρ j).isNone) :=
      List.mem_filter.mpr ⟨(mem_rowSupport_iff A i₀ l.var).mpr hAi₀, by simp [hnone]⟩
    have h2 : 2 ≤ ((rowSupport A i₀).filter (fun j => (ρ j).isNone)).length := by
      refine PNP.PigeonholeTreeResolution.nodup_length_le_of_subset [k, l.var] _
        (by simp [hkne]) fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact hk_in
      · obtain rfl := List.mem_singleton.mp hx2; exact hl_in
    have h1 : ((rowSupport A i₀).filter (fun j => (ρ j).isNone)).length ≤ 1 :=
      (Finset.mem_filter.mp hi₀_unit).2
    omega
  refine ⟨hsign, [i₀], List.nodup_singleton i₀, fun i hi => ?_, fun k hk => ?_⟩
  · rcases List.mem_singleton.mp hi with rfl; exact hi₀_unit
  · dsimp only [xorList]; rw [Bool.xor_false]
    by_cases hkl : k = l.var
    · subst hkl; simp [hAi₀]
    · rw [decide_eq_false hkl]
      by_contra htrue
      exact hk (hall_dom k (Bool.eq_true_of_not_eq_false htrue) hkl)

/-! ## Section 2: `DrunkenDPLL` Exponential Lower Bound on Satisfiable Planted CNFs -/

private noncomputable def drunkenBranchNode {n : Nat} (cnf : CNF n) (H : DrunkenHeuristic n)
    (ω : Assignment n) (ρ : PartialAssign n) (hist : List (Fin n × Bool))
    (v : Fin n) : DPLLSatTree n :=
  let onFirst := drunkenRun cnf H ω (assignSet ρ v (ω v)) ((v, ω v) :: hist)
  if onFirst.result then .branchFirst v (ω v) onFirst
  else .branchBoth v (ω v) onFirst
    (drunkenRun cnf H ω (assignSet ρ v (!(ω v))) ((v, !(ω v)) :: hist))

/-- `drunkenRun` only reads the branch-coin oracle `ω` on unassigned variables of `ρ`. -/
theorem drunkenRun_congr_on_unassigned {n : Nat} (cnf : CNF n) (H : DrunkenHeuristic n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) (ω₁ ω₂ : Assignment n)
    (heq : ∀ v : Fin n, ρ v = none → ω₁ v = ω₂ v) :
    drunkenRun cnf H ω₁ ρ hist = drunkenRun cnf H ω₂ ρ hist := by
  induction huc : unassignedCount ρ using Nat.strong_induction_on generalizing ρ hist with
  | _ k ih =>
      rw [drunkenRun, drunkenRun]
      cases hfals : findFalsifiedClause cnf ρ with
      | some c => rfl
      | none =>
          by_cases hsat : allClausesSatBy cnf ρ = true
          · simp only [hsat, ↓reduceIte]
          · have hsat_f : allClausesSatBy cnf ρ = false := Bool.eq_false_iff.mpr hsat
            simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
            have hbranch : ∀ (v : Fin n) (hv : ρ v = none),
                drunkenBranchNode cnf H ω₁ ρ hist v =
                  drunkenBranchNode cnf H ω₂ ρ hist v := by
              intro v hv
              have hωv : ω₁ v = ω₂ v := heq v hv
              have heq_child : ∀ b : Bool, ∀ w : Fin n,
                  assignSet ρ v b w = none → ω₁ w = ω₂ w := by
                intro b w hw
                by_cases hwu : w = v
                · rw [hwu, assignSet_self] at hw; cases hw
                · rw [assignSet_ne ρ hwu] at hw; exact heq w hw
              have h1 := ih _ (huc ▸ unassignedCount_assignSet_lt (ω₁ v) hv)
                (assignSet ρ v (ω₁ v)) ((v, ω₁ v) :: hist) (heq_child (ω₁ v)) rfl
              have h2 := ih _ (huc ▸ unassignedCount_assignSet_lt (!(ω₁ v)) hv)
                (assignSet ρ v (!(ω₁ v))) ((v, !(ω₁ v)) :: hist) (heq_child (!(ω₁ v))) rfl
              dsimp only [drunkenBranchNode]
              rw [← hωv, h1, h2]
            have hfb_eq :
                (match hfb : firstUnassignedVar ρ with
                  | none => DPLLSatTree.sat (extendDefault ρ)
                  | some v => drunkenBranchNode cnf H ω₁ ρ hist v) =
                (match hfb : firstUnassignedVar ρ with
                  | none => DPLLSatTree.sat (extendDefault ρ)
                  | some v => drunkenBranchNode cnf H ω₂ ρ hist v) := by
              cases hfb : firstUnassignedVar ρ with
              | none => rfl
              | some v => exact hbranch v (firstUnassignedVar_isNone hfb)
            cases hAct : H cnf hist ρ with
            | unitProp c l =>
                by_cases hunit : (decide (c ∈ cnf) && clauseIsUnitAt ρ c l) = true
                · simp only [hunit, ↓reduceDIte]
                  have hnone : ρ l.var = none := by
                    simp only [Bool.and_eq_true, clauseIsUnitAt, Option.isNone_iff_eq_none] at hunit
                    exact hunit.2.1.2
                  have heq_c : ∀ w : Fin n,
                      assignSet ρ l.var l.sign w = none → ω₁ w = ω₂ w := by
                    intro w hw
                    by_cases hwu : w = l.var
                    · rw [hwu, assignSet_self] at hw; cases hw
                    · rw [assignSet_ne ρ hwu] at hw; exact heq w hw
                  congr 1
                  exact ih _ (huc ▸ unassignedCount_assignSet_lt l.sign hnone)
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) heq_c rfl
                · simp only [hunit, ↓reduceDIte]
                  exact hfb_eq
            | pureLit l =>
                by_cases hpure : litIsPureIn cnf ρ l = true
                · simp only [hpure, ↓reduceDIte]
                  have hnone : ρ l.var = none := by
                    simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
                    exact hpure.1
                  have heq_c : ∀ w : Fin n,
                      assignSet ρ l.var l.sign w = none → ω₁ w = ω₂ w := by
                    intro w hw
                    by_cases hwu : w = l.var
                    · rw [hwu, assignSet_self] at hw; cases hw
                    · rw [assignSet_ne ρ hwu] at hw; exact heq w hw
                  congr 1
                  exact ih _ (huc ▸ unassignedCount_assignSet_lt l.sign hnone)
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) heq_c rfl
                · simp only [hpure, ↓reduceDIte]
                  exact hfb_eq
            | branch v =>
                by_cases hnone : ρ v = none
                · simp only [hnone, ↓reduceDIte]
                  exact hbranch v hnone
                · simp only [hnone, ↓reduceDIte]
                  exact hfb_eq

/-- Finset of total coin oracles (or total assignments) agreeing with partial assignment `ρ`. -/
def coinCube {n : Nat} (ρ : PartialAssign n) : Finset (Assignment n) :=
  Finset.univ.filter (fun ω => assignAgreesBool ω ρ)

/-- Membership in `coinCube ρ` characterizes `assignAgrees ω ρ`. -/
theorem mem_coinCube_iff {n : Nat} (ρ : PartialAssign n) (ω : Assignment n) :
    ω ∈ coinCube ρ ↔ assignAgrees ω ρ := by
  simp [coinCube, assignAgreesBool_iff]

/-- At the empty assignment, `coinCube (emptyAssign n)` is `Finset.univ` of size `2 ^ n`. -/
theorem coinCube_emptyAssign (n : Nat) :
    coinCube (emptyAssign n) = Finset.univ ∧ (coinCube (emptyAssign n)).card = 2 ^ n := by
  have huniv : coinCube (emptyAssign n) = Finset.univ := by
    ext ω; simp [mem_coinCube_iff, assignAgrees_emptyAssign]
  refine ⟨huniv, ?_⟩
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- When `ρ v = none`, splitting `coinCube ρ` on bit `v` partitions it into two equal halves
related by `flipBit · v`. -/
theorem coinCube_split {n : Nat} (ρ : PartialAssign n) {v : Fin n} (hnone : ρ v = none)
    (b : Bool) :
    coinCube ρ = coinCube (assignSet ρ v b) ∪ coinCube (assignSet ρ v (!b)) ∧
    Disjoint (coinCube (assignSet ρ v b)) (coinCube (assignSet ρ v (!b))) ∧
    (coinCube (assignSet ρ v (!b))).card = (coinCube (assignSet ρ v b)).card ∧
    (coinCube ρ).card = 2 * (coinCube (assignSet ρ v b)).card := by
  have hunion : coinCube ρ = coinCube (assignSet ρ v b) ∪ coinCube (assignSet ρ v (!b)) := by
    ext ω
    simp only [Finset.mem_union, mem_coinCube_iff, assignAgrees_assignSet_iff hnone]
    constructor
    · intro hag
      by_cases hω : ω v = b
      · exact Or.inl ⟨hag, hω⟩
      · exact Or.inr ⟨hag, by revert hω; cases ω v <;> cases b <;> simp⟩
    · rintro (⟨hag, _⟩ | ⟨hag, _⟩) <;> exact hag
  have hdisj : Disjoint (coinCube (assignSet ρ v b)) (coinCube (assignSet ρ v (!b))) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    rw [mem_coinCube_iff, assignAgrees_assignSet_iff hnone] at h1 h2
    have hEq := h1.2.symm.trans h2.2
    cases hb : b <;> simp [hb] at hEq
  have hbij : (coinCube (assignSet ρ v (!b))).card = (coinCube (assignSet ρ v b)).card := by
    refine Finset.card_bij (fun ω _ => flipBit ω v) ?_ ?_ ?_
    · intro ω hω
      rw [mem_coinCube_iff, assignAgrees_assignSet_iff hnone] at hω ⊢
      refine ⟨fun u bu hu => ?_, ?_⟩
      · have hne : u ≠ v := fun heq => by rw [heq, hnone] at hu; cases hu
        rw [flipBit_ne ω hne]; exact hω.1 u bu hu
      · rw [flipBit_self, hω.2, Bool.not_not]
    · intro ω₁ _ ω₂ _ h
      ext u
      have hu := congrFun h u
      by_cases huv : u = v
      · subst huv; simp only [flipBit_self] at hu
        cases h1 : ω₁ u <;> cases h2 : ω₂ u <;> simp_all
      · rwa [flipBit_ne ω₁ huv, flipBit_ne ω₂ huv] at hu
    · intro ω hω
      refine ⟨flipBit ω v, ?_, ?_⟩
      · rw [mem_coinCube_iff, assignAgrees_assignSet_iff hnone] at hω ⊢
        refine ⟨fun u bu hu => ?_, ?_⟩
        · have hne : u ≠ v := fun heq => by rw [heq, hnone] at hu; cases hu
          rw [flipBit_ne ω hne]; exact hω.1 u bu hu
        · rw [flipBit_self, hω.2]
      · ext u
        by_cases huv : u = v
        · subst huv; simp [flipBit_self]
        · simp [flipBit_ne _ huv]
  have hcard : (coinCube ρ).card = 2 * (coinCube (assignSet ρ v b)).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij, Nat.two_mul]
  exact ⟨hunion, hdisj, hbij, hcard⟩

private lemma card_filter_flipBit_le {n : Nat} (ρ : PartialAssign n) {v : Fin n}
    (hnone : ρ v = none) (b : Bool) (P Q : Assignment n → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω ∈ coinCube (assignSet ρ v (!b)), Q ω → P (flipBit ω v)) :
    ((coinCube (assignSet ρ v (!b))).filter Q).card ≤
      ((coinCube (assignSet ρ v b)).filter P).card := by
  refine Finset.card_le_card_of_injOn (fun ω => flipBit ω v) ?_ ?_
  · intro ω hω
    obtain ⟨hω_c, hQ⟩ := Finset.mem_filter.mp hω
    refine Finset.mem_filter.mpr ⟨?_, hPQ ω hω_c hQ⟩
    rw [mem_coinCube_iff, assignAgrees_assignSet_iff hnone] at hω_c ⊢
    refine ⟨fun u bu hu => ?_, ?_⟩
    · have hne : u ≠ v := fun heq => by rw [heq, hnone] at hu; cases hu
      dsimp only; rw [flipBit_ne ω hne]; exact hω_c.1 u bu hu
    · dsimp only; rw [flipBit_self, hω_c.2, Bool.not_not]
  · intro ω₁ _ ω₂ _ h
    ext u
    have hu := congrFun h u
    dsimp only at hu
    by_cases huv : u = v
    · subst huv; simp only [flipBit_self] at hu
      cases h1 : ω₁ u <;> cases h2 : ω₂ u <;> simp_all
    · rwa [flipBit_ne ω₁ huv, flipBit_ne ω₂ huv] at hu

/-- Core recursive invariant theorem for `DrunkenDPLL` on `plantedLinearCNF A αStar`:
maintaining unforced branch variables `U`, residual budget `k` (`U.card + k ≤ r / 16`), and
expanding core `IStar`, at most a `2 ^ (-k)` fraction of coin completions in `coinCube ρ`
terminate in `< 2 ^ (r / 8)` steps. -/
theorem drunken_sat_exp_lb_aux {m n r : Nat} (A : F2Matrix m n)
    (hinj : Function.Injective (f2MatVec A))
    (hcol : ∀ j : Fin n, ∃ i : Fin m, A i j = true)
    (hwt : HasBoundedRowWeight A 9)
    (hv : IsVertexExpander A r 6)
    (hbound : IsBoundaryExpander A r 3)
    (hr : 64 ≤ r) (hrn : r ≤ n)
    (H : DrunkenHeuristic n) (αStar : Assignment n) :
    ∀ uc : Nat, ∀ (k : Nat) (ρ : PartialAssign n) (hist : List (Fin n × Bool))
      (U : Finset (Fin n)) (IStar : Finset (Fin m)),
      unassignedCount ρ = uc →
      assignAgrees αStar ρ →
      U ⊆ domFinset ρ →
      (∀ w ∈ domFinset ρ, w ∈ U ∨ ForcedVar A U (unitRows A ρ ∪ IStar) w) →
      IStar.card ≤ r →
      2 * ((neighborsFinset A IStar) \ domFinset ρ).card ≤ 9 * IStar.card →
      3 * IStar.card ≤ 2 * (domFinset ρ).card →
      (unitRows A ρ ∪ IStar).card ≤ r →
      U.card + k ≤ r / 16 →
      ((coinCube ρ).filter fun ω =>
        (drunkenRun (plantedLinearCNF A αStar) H ω ρ hist).steps < 2 ^ (r / 8)).card *
          2 ^ k ≤ (coinCube ρ).card := by
  classical
  intro uc
  induction uc using Nat.strong_induction_on with
  | _ uc ih =>
      intro k ρ hist U IStar huc hag hU_sub hU_for hI_r hI_e hI_32 hQI_r hUk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.pow_zero, Nat.mul_one]
        exact Finset.card_filter_le _ _
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hV_le_U : 2 * (domFinset ρ).card ≤ 3 * U.card := by
        have hF : ∀ w ∈ domFinset ρ \ U,
            w ∉ U ∧ ForcedVar A U (unitRows A ρ ∪ IStar) w := fun w hw => by
          obtain ⟨hwV, hwU⟩ := Finset.mem_sdiff.mp hw
          exact ⟨hwU, (hU_for w hwV).elim (fun h => False.elim (hwU h)) id⟩
        have hcb := forcedVar_card_bound A hbound (by omega) U (unitRows A ρ ∪ IStar) hQI_r
          (domFinset ρ \ U) hF
        have hdiff := Finset.card_sdiff_add_card_eq_card hU_sub
        omega
      have hU_lt : U.card < r / 16 := by omega
      have hV_half : (domFinset ρ).card ≤ r / 2 := by omega
      have hV_lt_n : (domFinset ρ).card < n := by omega
      have hfals : findFalsifiedClause (plantedLinearCNF A αStar) ρ = none :=
        findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A αStar) hag
      have hunsat_b : allClausesSatBy (plantedLinearCNF A αStar) ρ = false :=
        planted_allClausesSatBy_false_of_unassigned hinj αStar hV_lt_n
      have hforced_child :
          ∀ (v : Fin n) (hv_none : ρ v = none)
            (I_next : Finset (Fin m))
            (hI_sub : IStar ⊆ I_next)
            (hI_next_r : I_next.card ≤ r)
            (hI_next_e : 2 * ((neighborsFinset A I_next) \ domFinset ρ).card ≤ 9 * I_next.card)
            (hI_next_32 : 3 * I_next.card ≤ 2 * (domFinset ρ).card)
            (hv_for : ForcedVar A (domFinset ρ) (unitRows A ρ ∪ I_next) v)
            (hist' : List (Fin n × Bool)),
            let ρ' := assignSet ρ v (αStar v)
            ((coinCube ρ').filter fun ω =>
              (drunkenRun (plantedLinearCNF A αStar) H ω ρ' hist').steps <
                2 ^ (r / 8)).card * 2 ^ k ≤ (coinCube ρ').card := by
        intro v hv_none I_next hI_sub hI_next_r hI_next_e hI_next_32 hv_for hist' ρ'
        have hag' : assignAgrees αStar ρ' :=
          (assignAgrees_assignSet_iff hv_none).mpr ⟨hag, rfl⟩
        have hV'_eq : domFinset ρ' = insert v (domFinset ρ) := domFinset_assignSet ρ v (αStar v)
        have hv_nin : v ∉ domFinset ρ := by
          rw [mem_domFinset_iff, hv_none]; simp
        have hV'_card : (domFinset ρ').card = (domFinset ρ).card + 1 := by
          rw [hV'_eq, Finset.card_insert_of_notMem hv_nin]
        have hU_sub' : U ⊆ domFinset ρ' :=
          Finset.Subset.trans hU_sub (hV'_eq ▸ Finset.subset_insert v _)
        have hU_for_curr : ∀ w ∈ domFinset ρ,
            w ∈ U ∨ ForcedVar A U (unitRows A ρ ∪ I_next) w := fun w hw =>
          (hU_for w hw).elim Or.inl fun hf =>
            Or.inr (forcedVar_mono (Finset.Subset.refl U)
              (Finset.union_subset_union (Finset.Subset.refl _) hI_sub) hf)
        have hU_for' : ∀ w ∈ domFinset ρ',
            w ∈ U ∨ ForcedVar A U (unitRows A ρ' ∪ I_next) w := by
          intro w hw
          rw [hV'_eq] at hw
          have hsub_u : unitRows A ρ ∪ I_next ⊆ unitRows A ρ' ∪ I_next :=
            Finset.union_subset_union_left (unitRows_assignSet_subset A ρ v (αStar v))
          rcases Finset.mem_insert.mp hw with rfl | hwV
          · right
            have hv_U := forcedVar_idempotent A U (domFinset ρ) (unitRows A ρ ∪ I_next)
              hU_for_curr hv_for
            exact forcedVar_mono (Finset.Subset.refl U) hsub_u hv_U
          · exact (hU_for_curr w hwV).elim Or.inl fun hf =>
              Or.inr (forcedVar_mono (Finset.Subset.refl U) hsub_u hf)
        have hI'_e : 2 * ((neighborsFinset A I_next) \ domFinset ρ').card ≤ 9 * I_next.card := by
          have hs : (neighborsFinset A I_next) \ domFinset ρ' ⊆
              (neighborsFinset A I_next) \ domFinset ρ :=
            Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
              (hV'_eq ▸ Finset.subset_insert v _)
          exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)) hI_next_e
        have hI'_32 : 3 * I_next.card ≤ 2 * (domFinset ρ').card := by omega
        have hV'_2r : (domFinset ρ').card < (3 - 1) * r := by omega
        have hunit'_b := (unitRows_card_bound A hbound (by omega) ρ' hV'_2r).2
        have hI'_le_U : I_next.card ≤ U.card := by omega
        have hQI'_r : (unitRows A ρ' ∪ I_next).card ≤ r := by
          have hun := Finset.card_union_le (unitRows A ρ') I_next
          omega
        exact ih _ (huc ▸ unassignedCount_assignSet_lt (αStar v) hv_none) k ρ' hist' U I_next
          rfl hag' hU_sub' hU_for' hI_next_r hI'_e hI'_32 hQI'_r hUk
      have hdet_step :
          ∀ (v : Fin n) (hv_none : ρ v = none)
            (hv_for : ForcedVar A (domFinset ρ) (unitRows A ρ) v)
            (hist' : List (Fin n × Bool)),
            ((coinCube ρ).filter fun ω =>
              (drunkenRun (plantedLinearCNF A αStar) H ω
                (assignSet ρ v (αStar v)) hist').steps + 1 < 2 ^ (r / 8)).card *
                2 ^ k ≤ (coinCube ρ).card := by
        intro v hv_none hv_for hist'
        let ρ' := assignSet ρ v (αStar v)
        have hsub_child := hforced_child v hv_none IStar (Finset.Subset.refl IStar) hI_r hI_e hI_32
          (forcedVar_mono (Finset.Subset.refl _) Finset.subset_union_left hv_for) hist'
        obtain ⟨hsplit, _, _, hcard2⟩ := coinCube_split ρ hv_none (αStar v)
        let P : Assignment n → Prop := fun ω =>
          (drunkenRun (plantedLinearCNF A αStar) H ω ρ' hist').steps < 2 ^ (r / 8)
        have hP_cong : ∀ ω ∈ coinCube (assignSet ρ v (!(αStar v))),
            P ω → P (flipBit ω v) := by
          intro ω _ hω
          have htree : drunkenRun (plantedLinearCNF A αStar) H (flipBit ω v) ρ' hist' =
              drunkenRun (plantedLinearCNF A αStar) H ω ρ' hist' := by
            refine drunkenRun_congr_on_unassigned _ _ _ _ _ _ fun w hw => ?_
            have hne : w ≠ v := fun heq => by
              rw [heq] at hw; dsimp only [ρ'] at hw; rw [assignSet_self] at hw; cases hw
            exact flipBit_ne ω hne
          simpa only [P, htree] using hω
        have hflip_le := card_filter_flipBit_le ρ hv_none (αStar v) P P hP_cong
        have hbad_sub :
            (coinCube ρ).filter (fun ω =>
              (drunkenRun (plantedLinearCNF A αStar) H ω ρ' hist').steps + 1 < 2 ^ (r / 8)) ⊆
            ((coinCube (assignSet ρ v (αStar v))).filter P) ∪
            ((coinCube (assignSet ρ v (!(αStar v)))).filter P) := by
          intro ω hω
          obtain ⟨hω_c, hlt⟩ := Finset.mem_filter.mp hω
          have hlt' : (drunkenRun (plantedLinearCNF A αStar) H ω ρ' hist').steps <
              2 ^ (r / 8) := by omega
          rw [hsplit] at hω_c
          rcases Finset.mem_union.mp hω_c with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hlt'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, hlt'⟩)
        have hbad_le :
            ((coinCube ρ).filter fun ω =>
              (drunkenRun (plantedLinearCNF A αStar) H ω ρ' hist').steps + 1 <
                2 ^ (r / 8)).card ≤ 2 * ((coinCube ρ').filter P).card := by
          have hc1 := Finset.card_le_card hbad_sub
          have hc2 := Finset.card_union_le ((coinCube ρ').filter P)
            ((coinCube (assignSet ρ v (!(αStar v)))).filter P)
          dsimp only [ρ'] at hc1 hc2 hflip_le ⊢
          omega
        calc _
            ≤ (2 * ((coinCube ρ').filter P).card) * 2 ^ k := Nat.mul_le_mul_right _ hbad_le
          _ = 2 * (((coinCube ρ').filter P).card * 2 ^ k) := by ring
          _ ≤ 2 * (coinCube ρ').card := Nat.mul_le_mul_left 2 hsub_child
          _ = (coinCube ρ).card := hcard2.symm
      have hbranch_step : ∀ (v : Fin n) (hv_none : ρ v = none),
          ((coinCube ρ).filter fun ω =>
            (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps <
              2 ^ (r / 8)).card * 2 ^ k ≤ (coinCube ρ).card := by
        intro v hv_none
        let I_curr := greedyExpandCore A (domFinset ρ) IStar r
        obtain ⟨hI_sub, hI_c_r, hI_c_e, hI_c_32, _⟩ :=
          greedyExpandCore_spec A hwt hv (domFinset ρ) hV_half IStar hI_r hI_e
        obtain ⟨hsplit, _, _, hcard2⟩ := coinCube_split ρ hv_none (αStar v)
        let ρ' := assignSet ρ v (αStar v)
        let ρBad := assignSet ρ v (!(αStar v))
        let histG := (v, αStar v) :: hist
        let histB := (v, !(αStar v)) :: hist
        have hag' : assignAgrees αStar ρ' := (assignAgrees_assignSet_iff hv_none).mpr ⟨hag, rfl⟩
        have hstep_good : ∀ ω ∈ coinCube ρ',
            (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps =
              (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).steps + 1 := by
          intro ω hω
          have hωv : ω v = αStar v := ((assignAgrees_assignSet_iff hv_none).mp
            ((mem_coinCube_iff ρ' ω).mp hω)).2
          have hres : (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).result = true :=
            dpllSatTree_result_eq_true_of_sat (drunkenRun_valid _ H ω ρ' histG)
              ⟨αStar, plantedLinearCNF_sat A αStar, hag'⟩
          dsimp only [drunkenBranchNode]
          dsimp only [ρ', histG] at hres ⊢
          rw [hωv]
          simp only [hres, ↓reduceIte, DPLLSatTree.steps]
          omega
        have hbad_res : ∀ ω ∈ coinCube ρBad,
            (drunkenRun (plantedLinearCNF A αStar) H ω ρBad histB).result = false := by
          intro ω _
          refine dpllSatTree_result_eq_false_of_unsat (drunkenRun_valid _ H ω ρBad histB) ?_
          intro a ha_ag
          by_contra hnt
          have ht := Bool.eq_true_of_not_eq_false hnt
          have ha_eq : a = αStar := plantedLinearCNF_unique_sat hinj ht
          have hav : a v = !(αStar v) := ha_ag v (!(αStar v)) (assignSet_self ρ v (!(αStar v)))
          rw [ha_eq] at hav
          cases hbv : αStar v <;> simp [hbv] at hav
        by_cases hfv : ForcedVar A (domFinset ρ) I_curr v
        · have hsub_child := hforced_child v hv_none I_curr hI_sub hI_c_r hI_c_e hI_c_32
            (forcedVar_mono (Finset.Subset.refl _) Finset.subset_union_right hfv) histG
          let P : Assignment n → Prop := fun ω =>
            (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).steps < 2 ^ (r / 8)
          have hP_cong : ∀ ω ∈ coinCube ρBad, P ω → P (flipBit ω v) := by
            intro ω _ hω
            have htree : drunkenRun (plantedLinearCNF A αStar) H (flipBit ω v) ρ' histG =
                drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG := by
              refine drunkenRun_congr_on_unassigned _ _ _ _ _ _ fun w hw => ?_
              have hne : w ≠ v := fun heq => by
                rw [heq] at hw; dsimp only [ρ'] at hw; rw [assignSet_self] at hw; cases hw
              exact flipBit_ne ω hne
            simpa only [P, htree] using hω
          have hflip_le := card_filter_flipBit_le ρ hv_none (αStar v) P P hP_cong
          have hbad_sub :
              (coinCube ρ).filter (fun ω =>
                (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps < 2 ^ (r / 8)) ⊆
              ((coinCube ρ').filter P) ∪ ((coinCube ρBad).filter P) := by
            intro ω hω
            obtain ⟨hω_c, hlt⟩ := Finset.mem_filter.mp hω
            rw [hsplit] at hω_c
            rcases Finset.mem_union.mp hω_c with hL | hR
            · rw [hstep_good ω hL] at hlt
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, by omega⟩)
            · have hωv : ω v = !(αStar v) := ((assignAgrees_assignSet_iff hv_none).mp
                ((mem_coinCube_iff ρBad ω).mp hR)).2
              have hres := hbad_res ω hR
              have hsteps_bad :
                  (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps =
                    1 + (drunkenRun (plantedLinearCNF A αStar) H ω ρBad histB).steps +
                      (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).steps := by
                dsimp only [drunkenBranchNode]
                dsimp only [ρBad, histB, ρ', histG] at hres ⊢
                rw [hωv]
                simp only [Bool.not_not, hres, Bool.false_eq_true, ↓reduceIte, DPLLSatTree.steps]
              rw [hsteps_bad] at hlt
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, by omega⟩)
          have hbad_le :
              ((coinCube ρ).filter fun ω =>
                (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps <
                  2 ^ (r / 8)).card ≤ 2 * ((coinCube ρ').filter P).card := by
            have hc1 := Finset.card_le_card hbad_sub
            have hc2 := Finset.card_union_le ((coinCube ρ').filter P) ((coinCube ρBad).filter P)
            dsimp only [ρ', ρBad] at hc1 hc2 hflip_le ⊢
            omega
          calc _
              ≤ (2 * ((coinCube ρ').filter P).card) * 2 ^ k := Nat.mul_le_mul_right _ hbad_le
            _ = 2 * (((coinCube ρ').filter P).card * 2 ^ k) := by ring
            _ ≤ 2 * (coinCube ρ').card := Nat.mul_le_mul_left 2 hsub_child
            _ = (coinCube ρ).card := hcard2.symm
        · obtain ⟨_, _, _, hfail_lb⟩ :=
            planted_wrong_branch_dagRes_exp_lb A hinj hwt hv (by omega : 36 ≤ r) αStar ρ hag
              hV_half IStar hI_r hI_e v hv_none hfv
          let U' := insert v U
          have hv_nin_V : v ∉ domFinset ρ := by
            rw [mem_domFinset_iff]; cases h : ρ v <;> simp_all
          have hv_nin_U : v ∉ U := fun hm => hv_nin_V (hU_sub hm)
          have hU'_card : U'.card = U.card + 1 := Finset.card_insert_of_notMem hv_nin_U
          have hU'_sub : U' ⊆ domFinset ρ' := by
            rw [domFinset_assignSet]; exact Finset.insert_subset_insert v hU_sub
          have hU'_for : ∀ w ∈ domFinset ρ',
              w ∈ U' ∨ ForcedVar A U' (unitRows A ρ' ∪ IStar) w := by
            intro w hw
            rw [domFinset_assignSet] at hw
            rcases Finset.mem_insert.mp hw with rfl | hwV
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact (hU_for w hwV).elim (fun hu => Or.inl (Finset.mem_insert_of_mem hu))
                fun hf => Or.inr (forcedVar_mono (Finset.subset_insert v U)
                  (Finset.union_subset_union_left (unitRows_assignSet_subset A ρ v (αStar v))) hf)
          have hI'_e : 2 * ((neighborsFinset A IStar) \ domFinset ρ').card ≤ 9 * IStar.card := by
            have hs : (neighborsFinset A IStar) \ domFinset ρ' ⊆
                (neighborsFinset A IStar) \ domFinset ρ :=
              Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                (domFinset_assignSet ρ v (αStar v) ▸ Finset.subset_insert v _)
            exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)) hI_e
          have hV'_card : (domFinset ρ').card = (domFinset ρ).card + 1 := by
            rw [domFinset_assignSet, Finset.card_insert_of_notMem hv_nin_V]
          have hI'_32 : 3 * IStar.card ≤ 2 * (domFinset ρ').card := by omega
          have hV'_2r : (domFinset ρ').card < (3 - 1) * r := by omega
          have hunit'_b := (unitRows_card_bound A hbound (by omega) ρ' hV'_2r).2
          have hI_le_U : IStar.card ≤ U.card := by omega
          have hQI'_r : (unitRows A ρ' ∪ IStar).card ≤ r := by
            have hun := Finset.card_union_le (unitRows A ρ') IStar
            omega
          have hUk' : U'.card + (k - 1) ≤ r / 16 := by omega
          have hsub_child := ih _ (huc ▸ unassignedCount_assignSet_lt (αStar v) hv_none)
            (k - 1) ρ' histG U' IStar rfl hag' hU'_sub hU'_for hI_r hI'_e hI'_32 hQI'_r hUk'
          have hbad_sub :
              (coinCube ρ).filter (fun ω =>
                (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps < 2 ^ (r / 8)) ⊆
              (coinCube ρ').filter fun ω =>
                (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).steps < 2 ^ (r / 8) := by
            intro ω hω
            obtain ⟨hω_c, hlt⟩ := Finset.mem_filter.mp hω
            rw [hsplit] at hω_c
            rcases Finset.mem_union.mp hω_c with hL | hR
            · rw [hstep_good ω hL] at hlt
              exact Finset.mem_filter.mpr ⟨hL, by omega⟩
            · exfalso
              have hωv : ω v = !(αStar v) := ((assignAgrees_assignSet_iff hv_none).mp
                ((mem_coinCube_iff ρBad ω).mp hR)).2
              have hres := hbad_res ω hR
              have hlb := hfail_lb (drunkenRun (plantedLinearCNF A αStar) H ω ρBad histB)
                (drunkenRun_valid _ H ω ρBad histB) hres
              have hexp_le : 2 ^ (r / 8) ≤ 2 ^ (r / 4 + 1 - 9) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hsteps_ge : 2 ^ (r / 8) ≤
                  (drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v).steps := by
                dsimp only [drunkenBranchNode]
                dsimp only [ρBad, histB] at hres hlb ⊢
                rw [hωv]
                simp only [Bool.not_not, hres, Bool.false_eq_true, ↓reduceIte, DPLLSatTree.steps]
                omega
              omega
          have hpow_k : 2 ^ k = 2 ^ (k - 1) * 2 := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, Nat.pow_succ]
          calc _
              ≤ ((coinCube ρ').filter fun ω =>
                  (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).steps <
                    2 ^ (r / 8)).card * 2 ^ k := Nat.mul_le_mul_right _ (Finset.card_le_card hbad_sub)
            _ = (((coinCube ρ').filter fun ω =>
                  (drunkenRun (plantedLinearCNF A αStar) H ω ρ' histG).steps <
                    2 ^ (r / 8)).card * 2 ^ (k - 1)) * 2 := by rw [hpow_k]; ring
            _ ≤ (coinCube ρ').card * 2 := Nat.mul_le_mul_right 2 hsub_child
            _ = (coinCube ρ).card := by rw [hcard2, Nat.mul_comm]
      obtain ⟨v_fb, hfb⟩ : ∃ v_fb, firstUnassignedVar ρ = some v_fb := by
        cases h : firstUnassignedVar ρ with
        | some v_fb => exact ⟨v_fb, rfl⟩
        | none =>
            exfalso
            obtain ⟨v, hv⟩ := exists_unassigned_of_unfinished hunsat_b
              ((findFalsifiedClause_eq_none_iff (plantedLinearCNF A αStar) ρ).mp hfals)
            exact firstUnassignedVar_ne_none hv h
      have hv_fb : ρ v_fb = none := firstUnassignedVar_isNone hfb
      cases hAct : H (plantedLinearCNF A αStar) hist ρ with
      | unitProp c l =>
          by_cases hunit : (decide (c ∈ plantedLinearCNF A αStar) && clauseIsUnitAt ρ c l) = true
          · have hrw : ∀ ω : Assignment n,
                drunkenRun (plantedLinearCNF A αStar) H ω ρ hist =
                  DPLLSatTree.unitProp c l (drunkenRun (plantedLinearCNF A αStar) H ω
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist)) := fun ω => by
              rw [drunkenRun, hfals, hunsat_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hAct, hunit, ↓reduceDIte]
            simp_rw [hrw]
            simp only [DPLLSatTree.steps]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hunit
            obtain ⟨hsign, hfor⟩ := planted_unitProp_spec hag hunit.1 hunit.2
            have hnone : ρ l.var = none := by
              simp only [clauseIsUnitAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at hunit
              exact hunit.2.1.2
            rw [hsign]
            simpa only [Nat.add_comm 1 _] using
              hdet_step l.var hnone hfor ((l.var, αStar l.var) :: hist)
          · have hrw : ∀ ω : Assignment n,
                drunkenRun (plantedLinearCNF A αStar) H ω ρ hist =
                  drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v_fb := fun ω => by
              rw [drunkenRun, hfals, hunsat_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hAct, hunit, ↓reduceDIte]
              split
              · rename_i hn; rw [hfb] at hn; cases hn
              · rename_i v hs; rw [hfb] at hs; obtain rfl := Option.some.inj hs; rfl
            simp_rw [hrw]
            exact hbranch_step v_fb hv_fb
      | pureLit l =>
          by_cases hpure : litIsPureIn (plantedLinearCNF A αStar) ρ l = true
          · have hrw : ∀ ω : Assignment n,
                drunkenRun (plantedLinearCNF A αStar) H ω ρ hist =
                  DPLLSatTree.pureLit l (drunkenRun (plantedLinearCNF A αStar) H ω
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist)) := fun ω => by
              rw [drunkenRun, hfals, hunsat_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hAct, hpure, ↓reduceDIte]
            simp_rw [hrw]
            simp only [DPLLSatTree.steps]
            obtain ⟨hsign, hfor⟩ := planted_pureLit_spec hinj hcol hag hpure
            have hnone : ρ l.var = none := by
              simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure
              exact hpure.1
            rw [hsign]
            simpa only [Nat.add_comm 1 _] using
              hdet_step l.var hnone hfor ((l.var, αStar l.var) :: hist)
          · have hrw : ∀ ω : Assignment n,
                drunkenRun (plantedLinearCNF A αStar) H ω ρ hist =
                  drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v_fb := fun ω => by
              rw [drunkenRun, hfals, hunsat_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hAct, hpure, ↓reduceDIte]
              split
              · rename_i hn; rw [hfb] at hn; cases hn
              · rename_i v hs; rw [hfb] at hs; obtain rfl := Option.some.inj hs; rfl
            simp_rw [hrw]
            exact hbranch_step v_fb hv_fb
      | branch v =>
          by_cases hnone : ρ v = none
          · have hrw : ∀ ω : Assignment n,
                drunkenRun (plantedLinearCNF A αStar) H ω ρ hist =
                  drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v := fun ω => by
              rw [drunkenRun, hfals, hunsat_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hAct, hnone, ↓reduceDIte]
              rfl
            simp_rw [hrw]
            exact hbranch_step v hnone
          · have hrw : ∀ ω : Assignment n,
                drunkenRun (plantedLinearCNF A αStar) H ω ρ hist =
                  drunkenBranchNode (plantedLinearCNF A αStar) H ω ρ hist v_fb := fun ω => by
              rw [drunkenRun, hfals, hunsat_b]
              simp only [Bool.false_eq_true, ↓reduceIte, hAct, hnone, ↓reduceDIte]
              split
              · rename_i hn; rw [hfb] at hn; cases hn
              · rename_i v hs; rw [hfb] at hs; obtain rfl := Option.some.inj hs; rfl
            simp_rw [hrw]
            exact hbranch_step v_fb hv_fb

/-- **Alekhnovich–Hirsch–Itsykson (2006) Theorem 1 — Exponential Lower Bound for `DrunkenDPLL` on
Satisfiable Formulas (`ahi_drunken_dpll_sat_exp_lb`):**
for all `n ≥ 2560000000` (`r := n / 40000000 ≥ 64`), let `A := explicitFullRankExpanderMat n`.
For EVERY planted assignment `αStar : Assignment n`, `plantedLinearCNF A αStar` is satisfiable
(with unique satisfying assignment `αStar`), and for EVERY adaptive `DrunkenHeuristic n`:
1. At most a `2 ^ (-(r / 16))` fraction of coin-flip sequences `ω : Assignment n` terminate in
   fewer than `2 ^ (r / 8)` steps (`bad.card * 2 ^ (r / 16) ≤ 2 ^ n`, `bad.card ≤ 2 ^ (n - r / 16)`).
2. On all remaining `ω`, the algorithm finds `αStar` (`result = true`) in `≥ 2 ^ (r / 8)` steps,
   and the total steps summed over all `2 ^ n` coin sequences is at least
   `(2 ^ n - 2 ^ (n - r / 16)) * 2 ^ (r / 8)`. -/
theorem ahi_drunken_dpll_sat_exp_lb (n : Nat) (hn : 2560000000 ≤ n)
    (αStar : Assignment n) (H : DrunkenHeuristic n) :
    let A := explicitFullRankExpanderMat n
    let r := n / 40000000
    let cnf := plantedLinearCNF A αStar
    let bad := Finset.univ.filter fun ω : Assignment n =>
      decide ((drunkenRun cnf H ω (emptyAssign n) []).steps < 2 ^ (r / 8))
    64 ≤ r ∧
    cnf.eval αStar = true ∧
    (∀ ω : Assignment n, (drunkenRun cnf H ω (emptyAssign n) []).result = true) ∧
    bad.card * 2 ^ (r / 16) ≤ 2 ^ n ∧
    bad.card ≤ 2 ^ (n - r / 16) ∧
    (2 ^ n - 2 ^ (n - r / 16)) * 2 ^ (r / 8) ≤
      ∑ ω : Assignment n, (drunkenRun cnf H ω (emptyAssign n) []).steps := by
  classical
  intro A r cnf bad
  have hn2000 : 2000 ≤ n := by omega
  have hr64 : 64 ≤ r := by dsimp only [r]; omega
  have hrn : r ≤ n := Nat.div_le_self n _
  have hsat : cnf.eval αStar = true := plantedLinearCNF_sat A αStar
  have hres : ∀ ω : Assignment n, (drunkenRun cnf H ω (emptyAssign n) []).result = true :=
    fun ω => dpllSatTree_result_eq_true_of_sat (drunkenRun_valid cnf H ω (emptyAssign n) [])
      ⟨αStar, hsat, assignAgrees_emptyAssign αStar⟩
  have hbound := explicitFullRankExpanderMat_boundary_expander n hn2000
  have hunit0_zero : (unitRows A (emptyAssign n)).card = 0 := by
    have hV0 : (domFinset (emptyAssign n)).card = 0 := by simp [domFinset_emptyAssign]
    have hlt : (domFinset (emptyAssign n)).card < (3 - 1) * r := by omega
    have hb := (unitRows_card_bound A hbound (by omega) (emptyAssign n) hlt).2
    omega
  have hunit0 : unitRows A (emptyAssign n) = ∅ := Finset.card_eq_zero.mp hunit0_zero
  have haux := drunken_sat_exp_lb_aux A (explicitFullRankExpanderMat_injective n hn2000)
    (explicitFullRankExpanderMat_colNonempty n hn2000)
    (explicitFullRankExpanderMat_rowWeight_le_9 n hn2000)
    (explicitFullRankExpanderMat_vertex_expander n hn2000)
    hbound hr64 hrn H αStar (unassignedCount (emptyAssign n)) (r / 16) (emptyAssign n) [] ∅ ∅
    rfl (assignAgrees_emptyAssign αStar)
    (by simp [domFinset_emptyAssign])
    (fun w hw => by simp [domFinset_emptyAssign] at hw)
    (by simp) (by simp [neighborsFinset, neighbors, colDegIn]) (by simp)
    (by simp [hunit0]) (by simp [r])
  have ⟨hc_univ, hc_card⟩ := coinCube_emptyAssign n
  rw [hc_univ] at hc_card haux
  rw [hc_card] at haux
  have hbad_eq : bad = Finset.univ.filter fun ω : Assignment n =>
      (drunkenRun cnf H ω (emptyAssign n) []).steps < 2 ^ (r / 8) := by
    ext ω; simp [bad]
  rw [← hbad_eq] at haux
  have hpow_le : 2 ^ (r / 16) * 2 ^ (n - r / 16) = 2 ^ n := by
    rw [← Nat.pow_add]
    have hle : r / 16 ≤ n := le_trans (Nat.div_le_self _ _) hrn
    congr 1; omega
  have hbad_le : bad.card ≤ 2 ^ (n - r / 16) := by
    by_contra hgt
    have hge : 2 ^ (n - r / 16) + 1 ≤ bad.card := Nat.lt_of_not_le hgt
    have hmul := Nat.mul_le_mul_right (2 ^ (r / 16)) hge
    have hpos : 0 < 2 ^ (r / 16) := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (n - r / 16)) (2 ^ (r / 16)), hpow_le] at hmul
    omega
  refine ⟨hr64, hsat, hres, haux, hbad_le, ?_⟩
  let good := Finset.univ \ bad
  have hdisj : Disjoint good bad := disjoint_sdiff_self_left
  have hunion : good ∪ bad = Finset.univ := by
    ext ω; simp only [good, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hgood_card : 2 ^ n - 2 ^ (n - r / 16) ≤ good.card := by
    have hs : good.card + bad.card = 2 ^ n := by
      have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
      rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    omega
  have hgood_sum : good.card * 2 ^ (r / 8) ≤
      ∑ ω ∈ good, (drunkenRun cnf H ω (emptyAssign n) []).steps := by
    have hterm : ∀ ω ∈ good,
        2 ^ (r / 8) ≤ (drunkenRun cnf H ω (emptyAssign n) []).steps := by
      intro ω hω
      have hnin := (Finset.mem_sdiff.mp hω).2
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hnin
      exact Nat.le_of_not_lt hnin
    calc good.card * 2 ^ (r / 8)
        = ∑ _ω ∈ good, 2 ^ (r / 8) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ good, (drunkenRun cnf H ω (emptyAssign n) []).steps := Finset.sum_le_sum hterm
  have hsplit_sum :
      ∑ ω : Assignment n, (drunkenRun cnf H ω (emptyAssign n) []).steps =
      (∑ ω ∈ good, (drunkenRun cnf H ω (emptyAssign n) []).steps) +
      (∑ ω ∈ bad, (drunkenRun cnf H ω (emptyAssign n) []).steps) := by
    rw [← hunion, Finset.sum_union hdisj]
  exact le_trans (Nat.mul_le_mul_right _ hgood_card) (le_trans hgood_sum (by omega))

/-! ## Section 3: `K`-Myopic `DPLL` Exponential Lower Bound on Satisfiable Planted CNFs -/

private noncomputable def myopicBranchNode {K n : Nat} (cnf : CNF n) (M : MyopicHeuristic K n)
    (ρ : PartialAssign n) (hist : List (Fin n × Bool)) (queried : List (Nat × Clause n))
    (v : Fin n) (b : Bool) : DPLLSatTree n :=
  let onFirst := myopicRun cnf M (assignSet ρ v b) ((v, b) :: hist) queried
  if onFirst.result then .branchFirst v b onFirst
  else .branchBoth v b onFirst
    (myopicRun cnf M (assignSet ρ v (!b)) ((v, !b) :: hist) queried)

private lemma zipIdxAux_filterMap_eq_range {α β : Type} (l : List α) (k : Nat)
    (g : α × Nat → Option β) :
    (zipIdxAux l k).filterMap g =
      (List.range l.length).filterMap (fun i => l[i]?.bind fun a => g (a, k + i)) := by
  induction l generalizing k with
  | nil => simp [zipIdxAux]
  | cons x xs ih =>
      dsimp only [zipIdxAux]
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons]
      have h0 : getElem? (x :: xs) 0 = some x := rfl
      have hs : ∀ i : Nat, getElem? (x :: xs) (i + 1) = xs[i]? := fun _ => rfl
      simp only [Nat.add_zero, h0, Option.bind_some]
      have htail :
          (List.map Nat.succ (List.range xs.length)).filterMap
            (fun i => (getElem? (x :: xs) i).bind fun a => g (a, k + i)) =
          (List.range xs.length).filterMap
            (fun i => xs[i]?.bind fun a => g (a, k + 1 + i)) := by
        rw [List.filterMap_map]
        congr 1
        funext i
        simp only [Function.comp, Nat.succ_eq_add_one, hs, Nat.add_assoc, Nat.add_comm 1 i]
      rw [htail, ← ih (k + 1)]

private lemma clauseIsUnitAt_parityBlock_mem_unitRows {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) {i₀ : Fin m} {b : Bool}
    {c : Clause n} {l : Lit n} {ρ : PartialAssign n}
    (hc : c ∈ parityClausesAux (rowSupport A i₀) b)
    (hunit : clauseIsUnitAt ρ c l = true) : i₀ ∈ unitRows A ρ := by
  simp only [clauseIsUnitAt, Bool.and_eq_true, Option.isNone_iff_eq_none,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hunit
  obtain ⟨⟨_, _⟩, hall⟩ := hunit
  have hmap := mem_parityClausesAux_map_var (hne i₀) hc
  have hsub : ∀ x ∈ (rowSupport A i₀).filter (fun j => (ρ j).isNone), x ∈ [l.var] := by
    intro x hx
    obtain ⟨hx_rs, hx_none⟩ := List.mem_filter.mp hx
    by_cases hxl : x = l.var
    · simp [hxl]
    · exfalso
      rw [← hmap] at hx_rs
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx_rs
      have hne_lt : lt ≠ l := fun h => hxl (congrArg Lit.var h)
      rcases hall lt hlt with rfl | h_fals
      · exact hne_lt rfl
      · rw [h_fals] at hx_none
        cases hx_none
  simp only [unitRows, Finset.mem_filter, Finset.mem_univ, true_and]
  exact PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
    ((rowSupport_nodup A i₀).filter _) hsub

private lemma litIsPureIn_planted_mono {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) {ρ : PartialAssign n}
    {α₁ α₂ : Assignment n} {l : Lit n}
    (heq : ∀ i : Fin m, A i l.var = true → f2MatVec A α₁ i = f2MatVec A α₂ i)
    (hpure : litIsPureIn (plantedLinearCNF A α₁) ρ l = true) :
    litIsPureIn (plantedLinearCNF A α₂) ρ l = true := by
  simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpure ⊢
  refine ⟨hpure.1, fun c hc => ?_⟩
  dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc
  obtain ⟨i₀, _, hci₀⟩ := List.mem_flatMap.mp hc
  by_cases hAi₀ : A i₀ l.var = true
  · rw [← heq i₀ hAi₀] at hci₀
    exact hpure.2 c (List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hci₀⟩)
  · right
    intro hmem
    have hmap := mem_parityClausesAux_map_var (hne i₀) hci₀
    have hl_in : l.var ∈ c.map Lit.var :=
      List.mem_map.mpr ⟨litNeg l, hmem, by simp [litNeg]⟩
    rw [hmap, mem_rowSupport_iff] at hl_in
    exact hAi₀ hl_in

private lemma litIsPureIn_eq_on_aff {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ [])
    {ρ : PartialAssign n} {Q : Finset (Fin m)} {αBase α : Assignment n}
    (hα_ag : assignAgrees αBase ρ)
    (hα_aff : α ∈ affSubspace A ρ αBase (Q ∪ unitRows A ρ)) (l : Lit n) :
    litIsPureIn (plantedLinearCNF A α) ρ l =
      litIsPureIn (plantedLinearCNF A αBase) ρ l := by
  rw [mem_affSubspace_iff] at hα_aff
  obtain ⟨hag_α, heq_rows⟩ := hα_aff
  by_cases hnone : ρ l.var = none
  · by_cases hall_u : ∀ i₀ : Fin m, A i₀ l.var = true → i₀ ∈ unitRows A ρ
    · rw [Bool.eq_iff_iff]
      exact ⟨fun h1 => litIsPureIn_planted_mono A hne (fun i hi =>
          heq_rows i (Finset.mem_union_right Q (hall_u i hi))) h1,
        fun h2 => litIsPureIn_planted_mono A hne (fun i hi =>
          (heq_rows i (Finset.mem_union_right Q (hall_u i hi))).symm) h2⟩
    · have hex : ∃ i₀ : Fin m, A i₀ l.var = true ∧ i₀ ∉ unitRows A ρ := by
        by_contra hno
        exact hall_u fun i hi => by by_contra hnu; exact hno ⟨i, hi, hnu⟩
      obtain ⟨i₀, hAi₀, hnu⟩ := hex
      rw [not_unitRow_var_not_pure hag_α l i₀ hAi₀ hnu hnone,
        not_unitRow_var_not_pure hα_ag l i₀ hAi₀ hnu hnone]
  · cases hp : ρ l.var with
    | none => exact absurd hp hnone
    | some _ => simp [litIsPureIn, hp]

private lemma clauseIsUnit_planted_iff_on_aff {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ [])
    {ρ : PartialAssign n} {Q : Finset (Fin m)} {αBase α : Assignment n}
    (hα_aff : α ∈ affSubspace A ρ αBase (Q ∪ unitRows A ρ))
    (c : Clause n) (l : Lit n) :
    (c ∈ plantedLinearCNF A α ∧ clauseIsUnitAt ρ c l = true) ↔
      (c ∈ plantedLinearCNF A αBase ∧ clauseIsUnitAt ρ c l = true) := by
  rw [mem_affSubspace_iff] at hα_aff
  obtain ⟨_, heq_rows⟩ := hα_aff
  constructor
  · rintro ⟨hc, hu⟩
    dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc ⊢
    obtain ⟨i₀, _, hci₀⟩ := List.mem_flatMap.mp hc
    have hi₀ : i₀ ∈ unitRows A ρ := clauseIsUnitAt_parityBlock_mem_unitRows A hne hci₀ hu
    rw [heq_rows i₀ (Finset.mem_union_right Q hi₀)] at hci₀
    exact ⟨List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hci₀⟩, hu⟩
  · rintro ⟨hc, hu⟩
    dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc ⊢
    obtain ⟨i₀, _, hci₀⟩ := List.mem_flatMap.mp hc
    have hi₀ : i₀ ∈ unitRows A ρ := clauseIsUnitAt_parityBlock_mem_unitRows A hne hci₀ hu
    rw [← heq_rows i₀ (Finset.mem_union_right Q hi₀)] at hci₀
    exact ⟨List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hci₀⟩, hu⟩

/-- View invariance across an affine subspace: for all `α ∈ affSubspace A ρ αBase (Q ∪ unitRows A ρ)`,
`makeMyopicView (plantedLinearCNF A α) ρ hist queried` is identical to
`makeMyopicView (plantedLinearCNF A αBase) ρ hist queried`. -/
theorem makeMyopicView_eq_on_aff {m n : Nat} (A : F2Matrix m n)
    (hinj : Function.Injective (f2MatVec A))
    (hne : ∀ i : Fin m, rowSupport A i ≠ [])
    (ρ : PartialAssign n) (hdom : (domFinset ρ).card < n)
    (hist : List (Fin n × Bool)) (Q : Finset (Fin m)) (queried : List (Nat × Clause n))
    (αBase α : Assignment n) (hα_ag : assignAgrees αBase ρ)
    (hα_aff : α ∈ affSubspace A ρ αBase (Q ∪ unitRows A ρ)) :
    makeMyopicView (plantedLinearCNF A α) ρ hist queried =
      makeMyopicView (plantedLinearCNF A αBase) ρ hist queried := by
  have hα_aff_orig := hα_aff
  rw [mem_affSubspace_iff] at hα_aff
  obtain ⟨hag_α, heq_rows⟩ := hα_aff
  obtain ⟨hlen, hskel⟩ := f2LinearSystemCNF_skel_eq A hne (f2MatVec A α) (f2MatVec A αBase)
  have hsat_eq : allClausesSatBy (plantedLinearCNF A α) ρ =
      allClausesSatBy (plantedLinearCNF A αBase) ρ := by
    rw [planted_allClausesSatBy_false_of_unassigned hinj α hdom,
      planted_allClausesSatBy_false_of_unassigned hinj αBase hdom]
  have hfals_empty : ∀ a : Assignment n, assignAgrees a ρ →
      indexedFalsifiedClauses (plantedLinearCNF A a) ρ = [] := by
    intro a hag_a
    dsimp only [indexedFalsifiedClauses]
    rw [List.filterMap_eq_nil_iff]
    intro ⟨c, idx⟩ hp
    cases hf : c.falsifiedBy ρ with
    | false => simp [hf]
    | true =>
        exfalso
        have hfind := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A a) hag_a
        rw [findFalsifiedClause_eq_none_iff] at hfind
        obtain ⟨_, c_p, hget, hp_eq⟩ := (mem_zipIdxAux_iff (plantedLinearCNF A a) 0 (c, idx)).mp hp
        have hc_eq : c = c_p := (Prod.mk.inj hp_eq).1
        rw [← hc_eq] at hget
        have hany := List.any_eq_true.mpr ⟨c, List.mem_of_getElem? hget, hf⟩
        rw [hany] at hfind; cases hfind
  have hunit_eq : indexedUnitClauses (plantedLinearCNF A α) ρ =
      indexedUnitClauses (plantedLinearCNF A αBase) ρ := by
    dsimp only [indexedUnitClauses]
    rw [zipIdxAux_filterMap_eq_range, zipIdxAux_filterMap_eq_range,
      show (plantedLinearCNF A α).length = (plantedLinearCNF A αBase).length from hlen]
    congr 1
    funext idx
    have hspec := f2LinearSystemCNF_getElem_spec A hne idx (f2MatVec A α) (f2MatVec A αBase)
    dsimp only [plantedLinearCNF] at hspec ⊢
    cases hrow : clauseRowIdx A idx with
    | none =>
        rw [hrow] at hspec
        dsimp only at hspec
        rw [hspec.1, hspec.2]
    | some i₀ =>
        rw [hrow] at hspec
        dsimp only at hspec
        by_cases hi₀ : i₀ ∈ unitRows A ρ
        · have heq_b : f2MatVec A α i₀ = f2MatVec A αBase i₀ :=
            heq_rows i₀ (Finset.mem_union_right Q hi₀)
          rw [hspec.2 heq_b]
        · have hspecB := f2LinearSystemCNF_getElem_spec A hne idx (f2MatVec A αBase) (f2MatVec A α)
          rw [hrow] at hspecB
          dsimp only at hspecB
          let cnfα := f2LinearSystemCNF A (f2MatVec A α)
          let cnfB := f2LinearSystemCNF A (f2MatVec A αBase)
          have hnone1 :
              (cnfα[idx]?.bind fun a =>
                match List.find? (fun l => clauseIsUnitAt ρ a l) a with
                | some l => some (0 + idx, a, l)
                | none => none) = none := by
            cases hg : cnfα[idx]? with
            | none => rfl
            | some c =>
                dsimp only [Option.bind_some]
                cases hf : c.find? (fun l => clauseIsUnitAt ρ c l) with
                | none => rfl
                | some l =>
                    exfalso
                    apply hi₀
                    exact clauseIsUnitAt_parityBlock_mem_unitRows A hne
                      (hspec.1 c hg) (List.find?_some hf)
          have hnone2 :
              (cnfB[idx]?.bind fun a =>
                match List.find? (fun l => clauseIsUnitAt ρ a l) a with
                | some l => some (0 + idx, a, l)
                | none => none) = none := by
            cases hg : cnfB[idx]? with
            | none => rfl
            | some c =>
                dsimp only [Option.bind_some]
                cases hf : c.find? (fun l => clauseIsUnitAt ρ c l) with
                | none => rfl
                | some l =>
                    exfalso
                    apply hi₀
                    exact clauseIsUnitAt_parityBlock_mem_unitRows A hne
                      (hspecB.1 c hg) (List.find?_some hf)
          exact hnone1.trans hnone2.symm
  have hpure_eq : allPureLits (plantedLinearCNF A α) ρ =
      allPureLits (plantedLinearCNF A αBase) ρ := by
    dsimp only [allPureLits]
    exact List.filter_congr fun l _ => litIsPureIn_eq_on_aff A hne hα_ag hα_aff_orig l
  dsimp only [makeMyopicView]
  rw [show cnfSkel (plantedLinearCNF A α) = cnfSkel (plantedLinearCNF A αBase) from hskel,
    hunit_eq, hfals_empty α hag_α, hfals_empty αBase hα_ag, hpure_eq, hsat_eq]

private structure MyopicQueryFiber (m n : Nat) where
  αRep : Assignment n
  Q : Finset (Fin m)
  queried : List (Nat × Clause n)
  action : DPLLAction n

private noncomputable def myopicBranchPart {m n qk : Nat} (A : F2Matrix m n)
    (idx : Nat) (cont : Option (Clause n) → MyopicQueryTree n qk)
    (S_b : Finset (Assignment n)) (Q' : Finset (Fin m)) (queried : List (Nat × Clause n))
    (fRec : MyopicQueryTree n qk → Assignment n → Finset (Fin m) → List (Nat × Clause n) →
      List (MyopicQueryFiber m n)) : List (MyopicQueryFiber m n) :=
  if h : S_b.Nonempty then
    let αb := Classical.choose h
    let cnfb := plantedLinearCNF A αb
    let resb := cnfb[idx]?
    let queriedb := match resb with | some c => (idx, c) :: queried | none => queried
    fRec (cont resb) αb Q' queriedb
  else []

private noncomputable def myopicQueryFibers {m n : Nat} (A : F2Matrix m n) (ρ : PartialAssign n) :
    {qk : Nat} → MyopicQueryTree n qk →
    Assignment n → Finset (Fin m) → List (Nat × Clause n) → List (MyopicQueryFiber m n)
  | _, .decide d, αBase, Q, queried => [⟨αBase, Q, queried, d⟩]
  | _, .query idx cont, αBase, Q, queried =>
      let S := affSubspace A ρ αBase (Q ∪ unitRows A ρ)
      match clauseRowIdx A idx with
      | none => myopicQueryFibers A ρ (cont none) αBase Q queried
      | some i₀ =>
          let S_f := S.filter fun α => decide (f2MatVec A α i₀ = false)
          let S_t := S.filter fun α => decide (f2MatVec A α i₀ = true)
          let Q' := insert i₀ Q
          myopicBranchPart A idx cont S_f Q' queried (myopicQueryFibers A ρ) ++
          myopicBranchPart A idx cont S_t Q' queried (myopicQueryFibers A ρ)

private lemma myopicQueryFibers_spec {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) (ρ : PartialAssign n) :
    ∀ {qk : Nat} (qt : MyopicQueryTree n qk) (αBase : Assignment n) (Q : Finset (Fin m))
      (queried : List (Nat × Clause n)),
      assignAgrees αBase ρ →
      (let fibers := myopicQueryFibers A ρ qt αBase Q queried
       (∀ f ∈ fibers,
         assignAgrees f.αRep ρ ∧
         Q ⊆ f.Q ∧
         f.Q.card ≤ Q.card + qk ∧
         affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ) ⊆ affSubspace A ρ αBase (Q ∪ unitRows A ρ) ∧
         (∀ α ∈ affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ),
           evalMyopicQuery (plantedLinearCNF A α) queried qt = (f.action, f.queried))) ∧
       (∀ (P : Assignment n → Prop) [DecidablePred P],
         ((affSubspace A ρ αBase (Q ∪ unitRows A ρ)).filter P).card =
           (fibers.map fun f =>
             ((affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)).filter P).card).sum ∧
         (affSubspace A ρ αBase (Q ∪ unitRows A ρ)).card =
           (fibers.map fun f =>
             (affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)).card).sum)) := by
  classical
  intro qk qt
  induction qt with
  | decide d =>
      intro αBase Q queried hα
      simp [myopicQueryFibers, evalMyopicQuery, hα]
  | query idx cont ih =>
      rename_i qk_sub
      intro αBase Q queried hα
      let S := affSubspace A ρ αBase (Q ∪ unitRows A ρ)
      cases hrow : clauseRowIdx A idx with
      | none =>
          have hfib_eq : myopicQueryFibers A ρ (.query idx cont) αBase Q queried =
              myopicQueryFibers A ρ (cont none) αBase Q queried := by
            simp [myopicQueryFibers, hrow]
          dsimp only
          rw [hfib_eq]
          have ih_r := ih none αBase Q queried hα
          refine ⟨fun f hf => ?_, fun P _ => ?_⟩
          · obtain ⟨hf_ag, hQf, hf_Q, hsub_f, hf_eval⟩ := ih_r.1 f hf
            refine ⟨hf_ag, hQf, Nat.le_trans hf_Q (by omega), hsub_f, fun α hα_f => ?_⟩
            have hget := f2LinearSystemCNF_getElem_spec A hne idx
              (f2MatVec A α) (f2MatVec A αBase)
            rw [hrow] at hget
            dsimp only [plantedLinearCNF, evalMyopicQuery] at hget ⊢
            let cnfα := f2LinearSystemCNF A (f2MatVec A α)
            change evalMyopicQuery cnfα
              (match cnfα[idx]? with
                | some c => (idx, c) :: queried
                | none => queried)
              (cont cnfα[idx]?) = _
            rw [hget.1]
            exact hf_eval α hα_f
          · exact ih_r.2 P
      | some i₀ =>
          let S_f := S.filter fun α => decide (f2MatVec A α i₀ = false)
          let S_t := S.filter fun α => decide (f2MatVec A α i₀ = true)
          let Q' := insert i₀ Q
          have hfib_eq : myopicQueryFibers A ρ (.query idx cont) αBase Q queried =
              myopicBranchPart A idx cont S_f Q' queried (myopicQueryFibers A ρ) ++
              myopicBranchPart A idx cont S_t Q' queried (myopicQueryFibers A ρ) := by
            simp [myopicQueryFibers, hrow, S, S_f, S_t, Q']
          dsimp only
          rw [hfib_eq]
          have hdisj : Disjoint S_f S_t := by
            rw [Finset.disjoint_left]
            intro α h1 h2
            have hf1 := of_decide_eq_true (Finset.mem_filter.mp h1).2
            have ht2 := of_decide_eq_true (Finset.mem_filter.mp h2).2
            rw [hf1] at ht2; cases ht2
          have hunion : S = S_f ∪ S_t := by
            ext α
            simp only [S_f, S_t, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
            constructor
            · intro hS
              cases hb : f2MatVec A α i₀ with
              | false => exact Or.inl ⟨hS, rfl⟩
              | true => exact Or.inr ⟨hS, rfl⟩
            · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
          have hsub_eq : ∀ {b : Bool} {S_b : Finset (Assignment n)}
              (hSb : S_b = S.filter (fun α => decide (f2MatVec A α i₀ = b)))
              (hnb : S_b.Nonempty),
              let αb := Classical.choose hnb
              assignAgrees αb ρ ∧
              S_b = affSubspace A ρ αb (Q' ∪ unitRows A ρ) ∧
              (∀ α ∈ S_b, f2MatVec A α i₀ = f2MatVec A αb i₀) := by
            intro b S_b hSb hnb αb
            have hmem : αb ∈ S_b := Classical.choose_spec hnb
            rw [hSb] at hmem
            obtain ⟨hαb_S, hαb_i⟩ := Finset.mem_filter.mp hmem
            rw [mem_affSubspace_iff] at hαb_S
            refine ⟨hαb_S.1, ?_, fun α hα_m => ?_⟩
            · ext α
              rw [hSb, Finset.mem_filter, mem_affSubspace_iff, mem_affSubspace_iff,
                decide_eq_true_eq]
              constructor
              · rintro ⟨⟨hag, hrows⟩, hbi⟩
                refine ⟨hag, fun i hi => ?_⟩
                rw [Finset.mem_union] at hi
                rcases hi with hiQ' | hiU
                · rw [show Q' = insert i₀ Q from rfl, Finset.mem_insert] at hiQ'
                  rcases hiQ' with rfl | hiQ
                  · rw [hbi, of_decide_eq_true hαb_i]
                  · exact (hrows i (Finset.mem_union_left _ hiQ)).trans
                      (hαb_S.2 i (Finset.mem_union_left _ hiQ)).symm
                · exact (hrows i (Finset.mem_union_right _ hiU)).trans
                    (hαb_S.2 i (Finset.mem_union_right _ hiU)).symm
              · rintro ⟨hag, hrows⟩
                refine ⟨⟨hag, fun i hi => ?_⟩, ?_⟩
                · rcases Finset.mem_union.mp hi with hiQ | hiU
                  · exact (hrows i (Finset.mem_union_left _
                      (Finset.mem_insert_of_mem hiQ))).trans
                      (hαb_S.2 i (Finset.mem_union_left _ hiQ))
                  · exact (hrows i (Finset.mem_union_right _ hiU)).trans
                      (hαb_S.2 i (Finset.mem_union_right _ hiU))
                · exact (hrows i₀ (Finset.mem_union_left _
                    (Finset.mem_insert_self i₀ Q))).trans (of_decide_eq_true hαb_i)
            · rw [hSb] at hα_m
              have h1 := of_decide_eq_true (Finset.mem_filter.mp hα_m).2
              exact h1.trans (of_decide_eq_true hαb_i).symm
          have hbranch_ok : ∀ {b : Bool} (S_b : Finset (Assignment n))
              (hSb : S_b = S.filter (fun α => decide (f2MatVec A α i₀ = b))),
              let part := myopicBranchPart A idx cont S_b Q' queried (myopicQueryFibers A ρ)
              (∀ f ∈ part, assignAgrees f.αRep ρ ∧ Q ⊆ f.Q ∧ f.Q.card ≤ Q.card + (qk_sub + 1) ∧
                affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ) ⊆ S ∧
                (∀ α ∈ affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ),
                  evalMyopicQuery (plantedLinearCNF A α) queried (.query idx cont) =
                    (f.action, f.queried))) ∧
              (∀ (P : Assignment n → Prop) [DecidablePred P],
                (S_b.filter P).card =
                  (part.map fun f =>
                    ((affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)).filter P).card).sum ∧
                S_b.card =
                  (part.map fun f =>
                    (affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)).card).sum) := by
            intro b S_b hSb
            by_cases hnb : S_b.Nonempty
            · have hpart_eq :
                  myopicBranchPart A idx cont S_b Q' queried (myopicQueryFibers A ρ) =
                  let αb := Classical.choose hnb
                  let cnfb := plantedLinearCNF A αb
                  let resb := cnfb[idx]?
                  let queriedb := match resb with | some c => (idx, c) :: queried | none => queried
                  myopicQueryFibers A ρ (cont resb) αb Q' queriedb := by
                simp [myopicBranchPart, hnb]
              dsimp only
              rw [hpart_eq]
              obtain ⟨hαb_ag, hSb_aff, hSb_row⟩ := hsub_eq hSb hnb
              let αb := Classical.choose hnb
              let cnfb := plantedLinearCNF A αb
              let resb := cnfb[idx]?
              let queriedb := match resb with | some c => (idx, c) :: queried | none => queried
              have ih_b := ih resb αb Q' queriedb hαb_ag
              have hQ'_le : Q'.card ≤ Q.card + 1 := Finset.card_insert_le i₀ Q
              have hSb_sub_S : S_b ⊆ S := by rw [hSb]; exact Finset.filter_subset _ _
              refine ⟨fun f hf => ?_, fun P _ => ?_⟩
              · obtain ⟨hf_ag, hQ'f, hf_Q, hsub_f, hf_eval⟩ := ih_b.1 f hf
                have hsub_f_S : affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ) ⊆ S :=
                  Finset.Subset.trans hsub_f (hSb_aff ▸ hSb_sub_S)
                refine ⟨hf_ag, Finset.Subset.trans (Finset.subset_insert i₀ Q) hQ'f,
                  Nat.le_trans hf_Q (by omega), hsub_f_S, fun α hα_f => ?_⟩
                have hα_Sb : α ∈ S_b := hSb_aff ▸ hsub_f hα_f
                have hget := f2LinearSystemCNF_getElem_spec A hne idx
                  (f2MatVec A α) (f2MatVec A αb)
                rw [hrow] at hget
                dsimp only [plantedLinearCNF] at hget
                let cnfα := plantedLinearCNF A α
                have heq_idx : cnfα[idx]? = resb :=
                  hget.2 (hSb_row α hα_Sb)
                dsimp only [evalMyopicQuery]
                change evalMyopicQuery cnfα
                  (match cnfα[idx]? with
                    | some c => (idx, c) :: queried
                    | none => queried)
                  (cont cnfα[idx]?) = _
                rw [heq_idx]
                exact hf_eval α hα_f
              · obtain ⟨h1, h2⟩ := ih_b.2 P
                have hcard1 : (S_b.filter P).card =
                    ((affSubspace A ρ αb (Q' ∪ unitRows A ρ)).filter P).card :=
                  congrArg (fun T => (T.filter P).card) hSb_aff
                have hcard2 : S_b.card = (affSubspace A ρ αb (Q' ∪ unitRows A ρ)).card :=
                  congrArg Finset.card hSb_aff
                exact ⟨hcard1.trans h1, hcard2.trans h2⟩
            · have hpart_eq :
                  myopicBranchPart A idx cont S_b Q' queried (myopicQueryFibers A ρ) = [] := by
                simp [myopicBranchPart, hnb]
              dsimp only
              rw [hpart_eq]
              have hbot : S_b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnb
              rw [hbot]
              simp
          have hokF := hbranch_ok S_f rfl
          have hokT := hbranch_ok S_t rfl
          refine ⟨fun f hf => ?_, fun P _ => ?_⟩
          · rcases List.mem_append.mp hf with hL | hR
            · exact hokF.1 f hL
            · exact hokT.1 f hR
          · have hsplitP : (S.filter P).card = (S_f.filter P).card + (S_t.filter P).card := by
              have huf : S.filter P = (S_f.filter P) ∪ (S_t.filter P) := by
                rw [hunion, Finset.filter_union]
              have hdf : Disjoint (S_f.filter P) (S_t.filter P) :=
                Finset.disjoint_filter_filter hdisj
              rw [huf, Finset.card_union_of_disjoint hdf]
            have hsplitS : S.card = S_f.card + S_t.card := by
              rw [hunion, Finset.card_union_of_disjoint hdisj]
            simp only [List.map_append, List.sum_append]
            exact ⟨by rw [hsplitP, (hokF.2 P).1, (hokT.2 P).1],
              by rw [hsplitS, (hokF.2 P).2, (hokT.2 P).2]⟩

private lemma fibers_weighted_bound {α : Type} (l : List α)
    (num den : α → Nat) (W : Nat)
    (h : ∀ f ∈ l, num f * W ≤ den f) :
    (l.map num).sum * W ≤ (l.map den).sum := by
  induction l with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (h f List.mem_cons_self)
        (ih fun g hg => h g (List.mem_cons_of_mem f hg))

private lemma affSubspace_unitRows_partition {m n : Nat} (A : F2Matrix m n)
    (ρ : PartialAssign n) {v : Fin n} (hnone : ρ v = none) (b : Bool)
    (αBase : Assignment n) (Q : Finset (Fin m))
    (P : Assignment n → Prop) [DecidablePred P] (W : Nat)
    (hstep : ∀ α ∈ (affSubspace A ρ αBase (Q ∪ unitRows A ρ)).filter
        (fun α => decide (α v = b)),
      ((affSubspace A (assignSet ρ v b) α (Q ∪ unitRows A (assignSet ρ v b))).filter P).card *
        W ≤ (affSubspace A (assignSet ρ v b) α (Q ∪ unitRows A (assignSet ρ v b))).card) :
    let S_b := (affSubspace A ρ αBase (Q ∪ unitRows A ρ)).filter
      (fun α => decide (α v = b))
    (S_b.filter P).card * W ≤ S_b.card := by
  classical
  intro S_b
  let ρ' := assignSet ρ v b
  let T := Q ∪ unitRows A ρ'
  let sig : Assignment n → (Fin m → Bool) := fun α i => if i ∈ T then f2MatVec A α i else false
  let Im := S_b.image sig
  have hfib_eq : ∀ s ∈ Im, ∃ αs ∈ S_b,
      sig αs = s ∧ S_b.filter (fun α => sig α = s) = affSubspace A ρ' αs T := by
    intro s hs
    obtain ⟨αs, hαs_mem, hsig_eq⟩ := Finset.mem_image.mp hs
    refine ⟨αs, hαs_mem, hsig_eq, ?_⟩
    have hαs_S := Finset.mem_filter.mp hαs_mem
    have hαs_aff := (mem_affSubspace_iff A ρ αBase (Q ∪ unitRows A ρ) αs).mp hαs_S.1
    ext α
    simp only [Finset.mem_filter, mem_affSubspace_iff]
    constructor
    · rintro ⟨hα_mem, hsig_α⟩
      have hα_S := Finset.mem_filter.mp hα_mem
      have hα_aff := (mem_affSubspace_iff A ρ αBase (Q ∪ unitRows A ρ) α).mp hα_S.1
      refine ⟨(assignAgrees_assignSet_iff hnone).mpr ⟨hα_aff.1, of_decide_eq_true hα_S.2⟩,
        fun i hi => ?_⟩
      have hpt := congrFun (hsig_α.trans hsig_eq.symm) i
      dsimp only [sig] at hpt
      simpa [hi] using hpt
    · rintro ⟨hag', hrows⟩
      have hag_b := (assignAgrees_assignSet_iff hnone).mp hag'
      have hα_S : α ∈ affSubspace A ρ αBase (Q ∪ unitRows A ρ) := by
        rw [mem_affSubspace_iff]
        refine ⟨hag_b.1, fun i hi => ?_⟩
        have hiT : i ∈ T := by
          rcases Finset.mem_union.mp hi with hiQ | hiU
          · exact Finset.mem_union_left _ hiQ
          · exact Finset.mem_union_right _ (unitRows_assignSet_subset A ρ v b hiU)
        exact (hrows i hiT).trans (hαs_aff.2 i hi)
      refine ⟨Finset.mem_filter.mpr ⟨hα_S, decide_eq_true hag_b.2⟩, ?_⟩
      funext i
      dsimp only [sig]
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]
        exact (hrows i hiT).trans (by simpa [sig, hiT] using congrFun hsig_eq i)
      · simp only [hiT, ↓reduceIte]
        have hzero := congrFun hsig_eq i
        dsimp only [sig] at hzero
        simpa [hiT] using hzero
  have hSb_part : S_b = Im.biUnion (fun s => S_b.filter fun α => sig α = s) := by
    ext α
    constructor
    · intro hα
      exact Finset.mem_biUnion.mpr
        ⟨sig α, Finset.mem_image.mpr ⟨α, hα, rfl⟩, Finset.mem_filter.mpr ⟨hα, rfl⟩⟩
    · intro h
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hmem).1
  have hSbP_part :
      S_b.filter P = Im.biUnion (fun s => (S_b.filter fun α => sig α = s).filter P) := by
    ext α
    constructor
    · intro h
      obtain ⟨hα, hP⟩ := Finset.mem_filter.mp h
      exact Finset.mem_biUnion.mpr ⟨sig α, Finset.mem_image.mpr ⟨α, hα, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hα, rfl⟩, hP⟩⟩
    · intro h
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hmem1, hP⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem1).1, hP⟩
  have hdisj1 : Set.PairwiseDisjoint (Im : Set (Fin m → Bool))
      (fun s => S_b.filter fun α => sig α = s) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (e1.symm.trans e2)
  have hdisj2 : Set.PairwiseDisjoint (Im : Set (Fin m → Bool))
      (fun s => (S_b.filter fun α => sig α = s).filter P) := by
    intro s₁ hs₁ s₂ hs₂ hne
    exact Finset.disjoint_filter_filter (hdisj1 hs₁ hs₂ hne)
  have hsum_le : ∀ s ∈ Im,
      ((S_b.filter fun α => sig α = s).filter P).card * W ≤
        (S_b.filter fun α => sig α = s).card := by
    intro s hs
    obtain ⟨αs, hαs_mem, _, hfib⟩ := hfib_eq s hs
    rw [hfib]
    exact hstep αs hαs_mem
  have h1 : (S_b.filter P).card = ∑ s ∈ Im, ((S_b.filter fun α => sig α = s).filter P).card := by
    conv_lhs => rw [hSbP_part]
    exact Finset.card_biUnion hdisj2
  have h2 : S_b.card = ∑ s ∈ Im, (S_b.filter fun α => sig α = s).card := by
    conv_lhs => rw [hSb_part]
    exact Finset.card_biUnion hdisj1
  rw [h1, h2, Finset.sum_mul]
  exact Finset.sum_le_sum hsum_le

private lemma affSubspace_unforced_split {m n : Nat} (A : F2Matrix m n)
    (ρ : PartialAssign n) {v : Fin n}
    (αBase : Assignment n) (R : Finset (Fin m))
    (hnf : ¬ ForcedVar A (domFinset ρ) R v) (b : Bool) :
    let S := affSubspace A ρ αBase R
    let S_b := S.filter (fun α => decide (α v = b))
    let S_nb := S.filter (fun α => decide (α v = !b))
    S = S_b ∪ S_nb ∧ Disjoint S_b S_nb ∧ S_nb.card = S_b.card ∧ S.card = 2 * S_b.card := by
  intro S S_b S_nb
  obtain ⟨z, hzV, hzR, hzv⟩ := not_forcedVar_exists_flip A (domFinset ρ) R v hnf
  have hdisj : Disjoint S_b S_nb := by
    rw [Finset.disjoint_left]
    intro α h1 h2
    have e1 := of_decide_eq_true (Finset.mem_filter.mp h1).2
    have e2 := of_decide_eq_true (Finset.mem_filter.mp h2).2
    have hEq := e1.symm.trans e2
    cases hb : b <;> simp [hb] at hEq
  have hunion : S = S_b ∪ S_nb := by
    ext α
    simp only [S_b, S_nb, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
    constructor
    · intro hS
      by_cases hα : α v = b
      · exact Or.inl ⟨hS, hα⟩
      · exact Or.inr ⟨hS, by revert hα; cases α v <;> cases b <;> simp⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  let flipZ : Assignment n → Assignment n := fun α k => xor (α k) (z k)
  have hflipZ_S : ∀ α ∈ S, flipZ α ∈ S := by
    intro α hα
    rw [mem_affSubspace_iff] at hα ⊢
    refine ⟨fun u bu hu => ?_, fun i hi => ?_⟩
    · have hu_dom : u ∈ domFinset ρ := (mem_domFinset_iff ρ u).mpr (by rw [hu]; rfl)
      dsimp only [flipZ]
      rw [hzV u hu_dom, Bool.xor_false]
      exact hα.1 u bu hu
    · have hlin : f2Dot (A i) (flipZ α) = xor (f2Dot (A i) α) (f2Dot (A i) z) := by
        dsimp only [flipZ]
        rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← ahi_xorList_xor]
        refine ahi_xorList_congr fun k _ => ?_
        cases A i k <;> cases α k <;> cases z k <;> rfl
      dsimp only [f2MatVec]
      rw [hlin, hzR i hi, Bool.xor_false]
      exact hα.2 i hi
  have hflipZ_inv : ∀ α, flipZ (flipZ α) = α := fun α => by
    ext k; dsimp only [flipZ]; cases α k <;> cases z k <;> rfl
  have hbij : S_nb.card = S_b.card := by
    refine Finset.card_bij (fun α _ => flipZ α) ?_ ?_ ?_
    · intro α hα
      obtain ⟨hα_S, hα_v⟩ := Finset.mem_filter.mp hα
      refine Finset.mem_filter.mpr ⟨hflipZ_S α hα_S, decide_eq_true ?_⟩
      dsimp only [flipZ]
      rw [hzv, of_decide_eq_true hα_v]
      cases b <;> rfl
    · intro α₁ _ α₂ _ h
      have h2 := congrArg flipZ h
      simpa only [hflipZ_inv] using h2
    · intro α hα
      obtain ⟨hα_S, hα_v⟩ := Finset.mem_filter.mp hα
      refine ⟨flipZ α, Finset.mem_filter.mpr ⟨hflipZ_S α hα_S, decide_eq_true ?_⟩, hflipZ_inv α⟩
      dsimp only [flipZ]
      rw [hzv, of_decide_eq_true hα_v]
      cases b <;> rfl
  have hcard : S.card = 2 * S_b.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij, Nat.two_mul]
  exact ⟨hunion, hdisj, hbij, hcard⟩

/-- Core recursive invariant theorem for `K`-Myopic `DPLL` on `plantedLinearCNF A α`:
maintaining unforced branch variables `U`, queried row set `Q` (`Q.card ≤ (domFinset ρ).card * K`),
residual budget `k` (`U.card + k ≤ r / (4 * K + 16)`), and expanding core `IStar`, at most a
`2 ^ (-k)` fraction of planted targets in `affSubspace A ρ αBase (Q ∪ unitRows A ρ)` finish in
fewer than `2 ^ (r / 8)` steps. -/
theorem myopic_sat_exp_lb_aux {m n r K : Nat} (A : F2Matrix m n)
    (hinj : Function.Injective (f2MatVec A))
    (hcol : ∀ j : Fin n, ∃ i : Fin m, A i j = true)
    (hne : ∀ i : Fin m, rowSupport A i ≠ [])
    (hwt : HasBoundedRowWeight A 9)
    (hv : IsVertexExpander A r 6)
    (hbound : IsBoundaryExpander A r 3)
    (hK : 1 ≤ K) (_hKr : 16 * K ≤ r) (hr : 64 ≤ r) (hrn : r ≤ n)
    (M : MyopicHeuristic K n) :
    ∀ uc : Nat, ∀ (k : Nat) (ρ : PartialAssign n) (hist : List (Fin n × Bool))
      (Q : Finset (Fin m)) (queried : List (Nat × Clause n)) (αBase : Assignment n)
      (U : Finset (Fin n)) (IStar : Finset (Fin m)),
      unassignedCount ρ = uc →
      assignAgrees αBase ρ →
      U ⊆ domFinset ρ →
      (∀ w ∈ domFinset ρ, w ∈ U ∨ ForcedVar A U (Q ∪ unitRows A ρ ∪ IStar) w) →
      Q.card ≤ (domFinset ρ).card * K →
      IStar.card ≤ r →
      2 * ((neighborsFinset A IStar) \ domFinset ρ).card ≤ 9 * IStar.card →
      3 * IStar.card ≤ 2 * (domFinset ρ).card →
      (Q ∪ unitRows A ρ ∪ IStar).card ≤ r →
      U.card + k ≤ r / (4 * K + 16) →
      ((affSubspace A ρ αBase (Q ∪ unitRows A ρ)).filter fun α =>
        (myopicRun (plantedLinearCNF A α) M ρ hist queried).steps < 2 ^ (r / 8)).card *
          2 ^ k ≤ (affSubspace A ρ αBase (Q ∪ unitRows A ρ)).card := by
  classical
  intro uc
  induction uc using Nat.strong_induction_on with
  | _ uc ih =>
      intro k ρ hist Q queried αBase U IStar huc hag hU_sub hU_for hQ_le hI_r hI_e hI_32
        hQI_r hUk
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.pow_zero, Nat.mul_one]
        exact Finset.card_filter_le _ _
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hr4K : r / (4 * K + 16) ≤ r / 16 :=
        Nat.div_le_div_left (by omega) (by omega)
      have hV_le_U : 2 * (domFinset ρ).card ≤ 3 * U.card := by
        have hF : ∀ w ∈ domFinset ρ \ U,
            w ∉ U ∧ ForcedVar A U (Q ∪ unitRows A ρ ∪ IStar) w := fun w hw => by
          obtain ⟨hwV, hwU⟩ := Finset.mem_sdiff.mp hw
          exact ⟨hwU, (hU_for w hwV).elim (fun h => False.elim (hwU h)) id⟩
        have hcb := forcedVar_card_bound A hbound (by omega) U (Q ∪ unitRows A ρ ∪ IStar) hQI_r
          (domFinset ρ \ U) hF
        have hdiff := Finset.card_sdiff_add_card_eq_card hU_sub
        omega
      have hU_lt : U.card + 1 ≤ r / (4 * K + 16) := by omega
      have hU_mul_r : (U.card + 1) * (4 * K + 16) ≤ r :=
        (Nat.le_div_iff_mul_le (by omega)).mp hU_lt
      have hV_half : (domFinset ρ).card ≤ r / 2 := by omega
      have hV_lt_n : (domFinset ρ).card < n := by omega
      let view0 := makeMyopicView (plantedLinearCNF A αBase) ρ hist queried
      let qt := M view0
      let fibers := myopicQueryFibers A ρ qt αBase Q queried
      have hspec := myopicQueryFibers_spec A hne ρ qt αBase Q queried hag
      let P_step : Assignment n → Prop := fun α =>
        (myopicRun (plantedLinearCNF A α) M ρ hist queried).steps < 2 ^ (r / 8)
      have hpartP := (hspec.2 P_step).1
      have hpartS := (hspec.2 P_step).2
      change ((affSubspace A ρ αBase (Q ∪ unitRows A ρ)).filter P_step).card * 2 ^ k ≤ _
      rw [hpartP, hpartS]
      refine fibers_weighted_bound fibers
        (fun f => ((affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)).filter P_step).card)
        (fun f => (affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)).card)
        (2 ^ k) fun f hf => ?_
      obtain ⟨hf_ag, hQ_sub_f, hf_Q_bound, hsub_aff_f, hf_eval⟩ := hspec.1 f hf
      let Sf := affSubspace A ρ f.αRep (f.Q ∪ unitRows A ρ)
      have hQ_f_le : f.Q.card ≤ (domFinset ρ).card * K + K := by omega
      have hview_eq : ∀ α ∈ Sf, M (makeMyopicView (plantedLinearCNF A α) ρ hist queried) = qt := by
        intro α hα
        have hα_orig : α ∈ affSubspace A ρ αBase (Q ∪ unitRows A ρ) := hsub_aff_f hα
        rw [makeMyopicView_eq_on_aff A hinj hne ρ hV_lt_n hist Q queried αBase α hag hα_orig]
      have hforced_child :
          ∀ (v : Fin n) (hv_none : ρ v = none) (b_val : Bool)
            (I_next : Finset (Fin m))
            (hI_sub : IStar ⊆ I_next)
            (hI_next_r : I_next.card ≤ r)
            (hI_next_e : 2 * ((neighborsFinset A I_next) \ domFinset ρ).card ≤ 9 * I_next.card)
            (hI_next_32 : 3 * I_next.card ≤ 2 * (domFinset ρ).card)
            (hv_for : ForcedVar A (domFinset ρ) (f.Q ∪ unitRows A ρ ∪ I_next) v)
            (hist' : List (Fin n × Bool)),
            ∀ α ∈ Sf.filter (fun α => decide (α v = b_val)),
              ((affSubspace A (assignSet ρ v b_val) α
                  (f.Q ∪ unitRows A (assignSet ρ v b_val))).filter fun α' =>
                (myopicRun (plantedLinearCNF A α') M (assignSet ρ v b_val)
                  hist' f.queried).steps < 2 ^ (r / 8)).card * 2 ^ k ≤
                (affSubspace A (assignSet ρ v b_val) α
                  (f.Q ∪ unitRows A (assignSet ρ v b_val))).card := by
        intro v hv_none b_val I_next hI_sub hI_next_r hI_next_e hI_next_32 hv_for hist' α hα_m
        let ρ' := assignSet ρ v b_val
        have hα_mem := Finset.mem_filter.mp hα_m
        have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα_mem.1
        have hag' : assignAgrees α ρ' :=
          (assignAgrees_assignSet_iff hv_none).mpr ⟨hα_Sf.1, of_decide_eq_true hα_mem.2⟩
        have hV'_eq : domFinset ρ' = insert v (domFinset ρ) := domFinset_assignSet ρ v b_val
        have hv_nin : v ∉ domFinset ρ := by
          rw [mem_domFinset_iff, hv_none]; simp
        have hV'_card : (domFinset ρ').card = (domFinset ρ).card + 1 := by
          rw [hV'_eq, Finset.card_insert_of_notMem hv_nin]
        have hU_sub' : U ⊆ domFinset ρ' :=
          Finset.Subset.trans hU_sub (hV'_eq ▸ Finset.subset_insert v _)
        have hU_for_curr : ∀ w ∈ domFinset ρ,
            w ∈ U ∨ ForcedVar A U (f.Q ∪ unitRows A ρ ∪ I_next) w := by
          intro w hw
          refine (hU_for w hw).elim Or.inl fun hf_w => Or.inr (forcedVar_mono (Finset.Subset.refl U)
            (Finset.union_subset_union (Finset.union_subset_union_left hQ_sub_f) hI_sub) hf_w)
        have hU_for' : ∀ w ∈ domFinset ρ',
            w ∈ U ∨ ForcedVar A U (f.Q ∪ unitRows A ρ' ∪ I_next) w := by
          intro w hw
          rw [hV'_eq] at hw
          have hsub_u : f.Q ∪ unitRows A ρ ∪ I_next ⊆ f.Q ∪ unitRows A ρ' ∪ I_next :=
            Finset.union_subset_union
              (Finset.union_subset_union (Finset.Subset.refl f.Q)
                (unitRows_assignSet_subset A ρ v b_val))
              (Finset.Subset.refl I_next)
          rcases Finset.mem_insert.mp hw with rfl | hwV
          · right
            have hv_U := forcedVar_idempotent A U (domFinset ρ) (f.Q ∪ unitRows A ρ ∪ I_next)
              hU_for_curr hv_for
            exact forcedVar_mono (Finset.Subset.refl U) hsub_u hv_U
          · exact (hU_for_curr w hwV).elim Or.inl fun hf_w =>
              Or.inr (forcedVar_mono (Finset.Subset.refl U) hsub_u hf_w)
        have hQf_V' : f.Q.card ≤ (domFinset ρ').card * K := by
          rw [hV'_card, Nat.add_mul, Nat.one_mul]
          exact hQ_f_le
        have hI'_e : 2 * ((neighborsFinset A I_next) \ domFinset ρ').card ≤ 9 * I_next.card := by
          have hs : (neighborsFinset A I_next) \ domFinset ρ' ⊆
              (neighborsFinset A I_next) \ domFinset ρ :=
            Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
              (hV'_eq ▸ Finset.subset_insert v _)
          exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)) hI_next_e
        have hI'_32 : 3 * I_next.card ≤ 2 * (domFinset ρ').card := by omega
        have hV'_2r : (domFinset ρ').card < (3 - 1) * r := by omega
        have hunit'_b := (unitRows_card_bound A hbound (by omega) ρ' hV'_2r).2
        have hI_le_U : I_next.card ≤ U.card := by omega
        have h2Qf : 2 * f.Q.card ≤ 3 * (U.card * K) + 2 * K := by
          have hmul : 2 * ((domFinset ρ).card * K) ≤ 3 * (U.card * K) := by
            calc 2 * ((domFinset ρ).card * K)
                = (2 * (domFinset ρ).card) * K := by ring
              _ ≤ (3 * U.card) * K := Nat.mul_le_mul_right K hV_le_U
              _ = 3 * (U.card * K) := by ring
          omega
        have h6UK : 6 * (U.card * K) ≤ 16 * (U.card * K) :=
          Nat.mul_le_mul_right _ (by omega)
        have hQI'_4 : 4 * (f.Q.card + (unitRows A ρ').card + I_next.card) ≤ 4 * r := by
          calc 4 * (f.Q.card + (unitRows A ρ').card + I_next.card)
              ≤ 2 * (2 * f.Q.card) + 2 * (2 * (unitRows A ρ').card) + 4 * I_next.card := by omega
            _ ≤ 2 * (3 * (U.card * K) + 2 * K) + 2 * (domFinset ρ').card + 4 * U.card := by omega
            _ ≤ 6 * (U.card * K) + 4 * K + (3 * U.card + 2) + 4 * U.card := by omega
            _ ≤ 16 * (U.card * K) + 64 * U.card + 16 * K + 64 := by omega
            _ = 4 * ((U.card + 1) * (4 * K + 16)) := by ring
            _ ≤ 4 * r := Nat.mul_le_mul_left 4 hU_mul_r
        have hQI'_r : (f.Q ∪ unitRows A ρ' ∪ I_next).card ≤ r := by
          have hu1 := Finset.card_union_le (f.Q ∪ unitRows A ρ') I_next
          have hu2 := Finset.card_union_le f.Q (unitRows A ρ')
          omega
        exact ih _ (huc ▸ unassignedCount_assignSet_lt b_val hv_none) k ρ' hist' f.Q f.queried α
          U I_next rfl hag' hU_sub' hU_for' hQf_V' hI_next_r hI'_e hI'_32 hQI'_r hUk
      have hbranch_step : ∀ (v : Fin n) (hv_none : ρ v = none) (b_val : Bool),
          (Sf.filter fun α =>
            (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b_val).steps <
              2 ^ (r / 8)).card * 2 ^ k ≤ Sf.card := by
        intro v hv_none b_val
        let I_curr := greedyExpandCore A (domFinset ρ) IStar r
        obtain ⟨hI_sub, hI_c_r, hI_c_e, hI_c_32, _⟩ :=
          greedyExpandCore_spec A hwt hv (domFinset ρ) hV_half IStar hI_r hI_e
        let ρF := assignSet ρ v b_val
        let ρS := assignSet ρ v (!b_val)
        let histF := (v, b_val) :: hist
        let histS := (v, !b_val) :: hist
        let Sf_b := Sf.filter (fun α => decide (α v = b_val))
        let Sf_nb := Sf.filter (fun α => decide (α v = !b_val))
        have hdisj_b : Disjoint Sf_b Sf_nb := by
          rw [Finset.disjoint_left]
          intro α h1 h2
          have e1 := of_decide_eq_true (Finset.mem_filter.mp h1).2
          have e2 := of_decide_eq_true (Finset.mem_filter.mp h2).2
          have hEq := e1.symm.trans e2
          cases hb : b_val <;> simp [hb] at hEq
        have hunion_b : Sf = Sf_b ∪ Sf_nb := by
          ext α
          simp only [Sf_b, Sf_nb, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
          constructor
          · intro hS
            by_cases hα : α v = b_val
            · exact Or.inl ⟨hS, hα⟩
            · exact Or.inr ⟨hS, by revert hα; cases α v <;> cases b_val <;> simp⟩
          · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
        have hstep_good : ∀ α ∈ Sf_b,
            (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b_val).steps =
              (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps + 1 := by
          intro α hα
          have hα_m := Finset.mem_filter.mp hα
          have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα_m.1
          have hagF : assignAgrees α ρF :=
            (assignAgrees_assignSet_iff hv_none).mpr ⟨hα_Sf.1, of_decide_eq_true hα_m.2⟩
          have hres : (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).result = true :=
            dpllSatTree_result_eq_true_of_sat (myopicRun_valid _ M ρF histF f.queried)
              ⟨α, plantedLinearCNF_sat A α, hagF⟩
          dsimp only [myopicBranchNode]
          dsimp only [ρF, histF] at hres ⊢
          simp only [hres, ↓reduceIte, DPLLSatTree.steps]
          omega
        have hbad_res : ∀ α ∈ Sf_nb,
            (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).result = false := by
          intro α hα
          have hα_m := Finset.mem_filter.mp hα
          refine dpllSatTree_result_eq_false_of_unsat (myopicRun_valid _ M ρF histF f.queried) ?_
          intro a ha_ag
          by_contra hnt
          have ht := Bool.eq_true_of_not_eq_false hnt
          have ha_eq : a = α := plantedLinearCNF_unique_sat hinj ht
          have hav : a v = b_val := ha_ag v b_val (assignSet_self ρ v b_val)
          rw [ha_eq, of_decide_eq_true hα_m.2] at hav
          cases hb : b_val <;> simp [hb] at hav
        by_cases hfv : ForcedVar A (domFinset ρ) (f.Q ∪ unitRows A ρ ∪ I_curr) v
        · have hgood_child := affSubspace_unitRows_partition A ρ hv_none b_val f.αRep f.Q
            (fun α' => (myopicRun (plantedLinearCNF A α') M ρF histF f.queried).steps < 2 ^ (r / 8))
            (2 ^ k)
            (fun α hα => by
              dsimp only [ρF, histF]
              exact hforced_child v hv_none b_val I_curr hI_sub hI_c_r hI_c_e hI_c_32 hfv
                histF α hα)
          have hgood_part :
              (Sf_b.filter fun α =>
                (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps + 1 <
                  2 ^ (r / 8)).card * 2 ^ k ≤ Sf_b.card := by
            refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) hgood_child
            intro α hα
            obtain ⟨h1, hlt⟩ := Finset.mem_filter.mp hα
            exact Finset.mem_filter.mpr ⟨h1, by omega⟩
          have hbad_child := affSubspace_unitRows_partition A ρ hv_none (!b_val) f.αRep f.Q
            (fun α' => (myopicRun (plantedLinearCNF A α') M ρS histS f.queried).steps < 2 ^ (r / 8))
            (2 ^ k)
            (fun α hα => by
              dsimp only [ρS, histS]
              exact hforced_child v hv_none (!b_val) I_curr hI_sub hI_c_r hI_c_e hI_c_32 hfv
                histS α hα)
          have hbad_part :
              (Sf_nb.filter fun α =>
                (myopicRun (plantedLinearCNF A α) M ρS histS f.queried).steps + 1 <
                  2 ^ (r / 8)).card * 2 ^ k ≤ Sf_nb.card := by
            refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) hbad_child
            intro α hα
            obtain ⟨h1, hlt⟩ := Finset.mem_filter.mp hα
            exact Finset.mem_filter.mpr ⟨h1, by omega⟩
          have hsub_all :
              (Sf.filter fun α =>
                (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b_val).steps <
                  2 ^ (r / 8)) ⊆
              (Sf_b.filter fun α =>
                (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps + 1 <
                  2 ^ (r / 8)) ∪
              (Sf_nb.filter fun α =>
                (myopicRun (plantedLinearCNF A α) M ρS histS f.queried).steps + 1 <
                  2 ^ (r / 8)) := by
            intro α hα
            obtain ⟨hα_Sf, hlt⟩ := Finset.mem_filter.mp hα
            rw [hunion_b] at hα_Sf
            rcases Finset.mem_union.mp hα_Sf with hL | hR
            · rw [hstep_good α hL] at hlt
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hlt⟩)
            · have hres := hbad_res α hR
              have hsteps_bad :
                  (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b_val).steps =
                    1 + (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps +
                      (myopicRun (plantedLinearCNF A α) M ρS histS f.queried).steps := by
                dsimp only [myopicBranchNode]
                dsimp only [ρF, histF, ρS, histS] at hres ⊢
                simp only [hres, Bool.false_eq_true, ↓reduceIte, DPLLSatTree.steps]
              rw [hsteps_bad] at hlt
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, by omega⟩)
          have hc1 := Finset.card_le_card hsub_all
          have hc2 := Finset.card_union_le
            (Sf_b.filter fun α =>
              (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps + 1 < 2 ^ (r / 8))
            (Sf_nb.filter fun α =>
              (myopicRun (plantedLinearCNF A α) M ρS histS f.queried).steps + 1 < 2 ^ (r / 8))
          have hScard : Sf.card = Sf_b.card + Sf_nb.card := by
            rw [hunion_b, Finset.card_union_of_disjoint hdisj_b]
          calc _
              ≤ _ * 2 ^ k := Nat.mul_le_mul_right _ (le_trans hc1 hc2)
            _ = _ + _ := Nat.add_mul _ _ _
            _ ≤ Sf_b.card + Sf_nb.card := Nat.add_le_add hgood_part hbad_part
            _ = Sf.card := hScard.symm
        · have hnf_R : ¬ ForcedVar A (domFinset ρ) (f.Q ∪ unitRows A ρ) v := fun hf =>
            hfv (forcedVar_mono (Finset.Subset.refl _) Finset.subset_union_left hf)
          have hnf_I : ¬ ForcedVar A (domFinset ρ) I_curr v := fun hf =>
            hfv (forcedVar_mono (Finset.Subset.refl _) Finset.subset_union_right hf)
          obtain ⟨_, _, _, hsplit_card⟩ :=
            affSubspace_unforced_split A ρ f.αRep (f.Q ∪ unitRows A ρ) hnf_R b_val
          have hunf_child : ∀ α ∈ Sf_b,
              ((affSubspace A ρF α (f.Q ∪ unitRows A ρF)).filter fun α' =>
                (myopicRun (plantedLinearCNF A α') M ρF histF f.queried).steps <
                  2 ^ (r / 8)).card * 2 ^ (k - 1) ≤
                (affSubspace A ρF α (f.Q ∪ unitRows A ρF)).card := by
            intro α hα
            have hα_m := Finset.mem_filter.mp hα
            have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα_m.1
            have hag' : assignAgrees α ρF :=
              (assignAgrees_assignSet_iff hv_none).mpr ⟨hα_Sf.1, of_decide_eq_true hα_m.2⟩
            let U' := insert v U
            have hv_nin_V : v ∉ domFinset ρ := by
              rw [mem_domFinset_iff, hv_none]; simp
            have hv_nin_U : v ∉ U := fun hm => hv_nin_V (hU_sub hm)
            have hV'_eq : domFinset ρF = insert v (domFinset ρ) := domFinset_assignSet ρ v b_val
            have hU'_card : U'.card = U.card + 1 := Finset.card_insert_of_notMem hv_nin_U
            have hU'_sub : U' ⊆ domFinset ρF := by
              rw [hV'_eq]; exact Finset.insert_subset_insert v hU_sub
            have hU'_for : ∀ w ∈ domFinset ρF,
                w ∈ U' ∨ ForcedVar A U' (f.Q ∪ unitRows A ρF ∪ IStar) w := by
              intro w hw
              rw [hV'_eq] at hw
              rcases Finset.mem_insert.mp hw with rfl | hwV
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact (hU_for w hwV).elim (fun hu => Or.inl (Finset.mem_insert_of_mem hu))
                  fun hf_w => Or.inr (forcedVar_mono (Finset.subset_insert v U)
                    (Finset.union_subset_union_left (Finset.union_subset_union
                      hQ_sub_f (unitRows_assignSet_subset A ρ v b_val))) hf_w)
            have hV'_card : (domFinset ρF).card = (domFinset ρ).card + 1 := by
              rw [hV'_eq, Finset.card_insert_of_notMem hv_nin_V]
            have hQf_V' : f.Q.card ≤ (domFinset ρF).card * K := by
              rw [hV'_card, Nat.add_mul, Nat.one_mul]; exact hQ_f_le
            have hI'_e : 2 * ((neighborsFinset A IStar) \ domFinset ρF).card ≤
                9 * IStar.card := by
              have hs : (neighborsFinset A IStar) \ domFinset ρF ⊆
                  (neighborsFinset A IStar) \ domFinset ρ :=
                Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
                  (hV'_eq ▸ Finset.subset_insert v _)
              exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)) hI_e
            have hI'_32 : 3 * IStar.card ≤ 2 * (domFinset ρF).card := by omega
            have hV'_2r : (domFinset ρF).card < (3 - 1) * r := by omega
            have hunit'_b := (unitRows_card_bound A hbound (by omega) ρF hV'_2r).2
            have hI_le_U : IStar.card ≤ U.card := by omega
            have h2Qf : 2 * f.Q.card ≤ 3 * (U.card * K) + 2 * K := by
              have hmul : 2 * ((domFinset ρ).card * K) ≤ 3 * (U.card * K) := by
                calc 2 * ((domFinset ρ).card * K)
                    = (2 * (domFinset ρ).card) * K := by ring
                  _ ≤ (3 * U.card) * K := Nat.mul_le_mul_right K hV_le_U
                  _ = 3 * (U.card * K) := by ring
              omega
            have h6UK : 6 * (U.card * K) ≤ 16 * (U.card * K) :=
              Nat.mul_le_mul_right _ (by omega)
            have hQI'_4 : 4 * (f.Q.card + (unitRows A ρF).card + IStar.card) ≤ 4 * r := by
              calc 4 * (f.Q.card + (unitRows A ρF).card + IStar.card)
                  ≤ 2 * (2 * f.Q.card) + 2 * (2 * (unitRows A ρF).card) +
                      4 * IStar.card := by omega
                _ ≤ 2 * (3 * (U.card * K) + 2 * K) + 2 * (domFinset ρF).card +
                      4 * U.card := by omega
                _ ≤ 6 * (U.card * K) + 4 * K + (3 * U.card + 2) + 4 * U.card := by omega
                _ ≤ 16 * (U.card * K) + 64 * U.card + 16 * K + 64 := by omega
                _ = 4 * ((U.card + 1) * (4 * K + 16)) := by ring
                _ ≤ 4 * r := Nat.mul_le_mul_left 4 hU_mul_r
            have hQI'_r : (f.Q ∪ unitRows A ρF ∪ IStar).card ≤ r := by
              have hu1 := Finset.card_union_le (f.Q ∪ unitRows A ρF) IStar
              have hu2 := Finset.card_union_le f.Q (unitRows A ρF)
              omega
            have hUk' : U'.card + (k - 1) ≤ r / (4 * K + 16) := by omega
            exact ih _ (huc ▸ unassignedCount_assignSet_lt b_val hv_none) (k - 1) ρF histF
              f.Q f.queried α U' IStar rfl hag' hU'_sub hU'_for hQf_V' hI_r hI'_e hI'_32
              hQI'_r hUk'
          have hgood_part :
              (Sf_b.filter fun α =>
                (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps <
                  2 ^ (r / 8)).card * 2 ^ (k - 1) ≤ Sf_b.card :=
            affSubspace_unitRows_partition A ρ hv_none b_val f.αRep f.Q
              (fun α' =>
                (myopicRun (plantedLinearCNF A α') M ρF histF f.queried).steps < 2 ^ (r / 8))
              (2 ^ (k - 1))
              (fun α hα => by dsimp only [ρF, histF]; exact hunf_child α hα)
          have hsub_all :
              (Sf.filter fun α =>
                (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b_val).steps <
                  2 ^ (r / 8)) ⊆
              (Sf_b.filter fun α =>
                (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps < 2 ^ (r / 8)) := by
            intro α hα
            obtain ⟨hα_Sf, hlt⟩ := Finset.mem_filter.mp hα
            rw [hunion_b] at hα_Sf
            rcases Finset.mem_union.mp hα_Sf with hL | hR
            · rw [hstep_good α hL] at hlt
              exact Finset.mem_filter.mpr ⟨hL, by omega⟩
            · exfalso
              have hα_m := Finset.mem_filter.mp hR
              have hα_S := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα_m.1
              have hres := hbad_res α hR
              have hb_neg : b_val = !(α v) := by
                have hm := of_decide_eq_true hα_m.2
                revert hm
                cases b_val <;> cases α v <;> simp
              obtain ⟨_, _, _, hfail_lb⟩ :=
                planted_wrong_branch_dagRes_exp_lb A hinj hwt hv (by omega : 36 ≤ r) α ρ hα_S.1
                  hV_half IStar hI_r hI_e v hv_none hnf_I
              have hlb := hfail_lb (myopicRun (plantedLinearCNF A α) M ρF histF f.queried)
                (by dsimp only [ρF]; rw [hb_neg]; exact myopicRun_valid _ M _ histF f.queried)
                hres
              have hexp_le : 2 ^ (r / 8) ≤ 2 ^ (r / 4 + 1 - 9) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hsteps_bad :
                  (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b_val).steps =
                    1 + (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps +
                      (myopicRun (plantedLinearCNF A α) M ρS histS f.queried).steps := by
                dsimp only [myopicBranchNode]
                dsimp only [ρF, histF, ρS, histS] at hres ⊢
                simp only [hres, Bool.false_eq_true, ↓reduceIte, DPLLSatTree.steps]
              rw [hsteps_bad] at hlt
              omega
          have hpow_k : 2 ^ k = 2 ^ (k - 1) * 2 := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, Nat.pow_succ]
          calc _
              ≤ ((Sf_b.filter fun α =>
                  (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps <
                    2 ^ (r / 8)).card * 2 ^ k) :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hsub_all)
            _ = ((Sf_b.filter fun α =>
                  (myopicRun (plantedLinearCNF A α) M ρF histF f.queried).steps <
                    2 ^ (r / 8)).card * 2 ^ (k - 1)) * 2 := by rw [hpow_k]; ring
            _ ≤ Sf_b.card * 2 := Nat.mul_le_mul_right 2 hgood_part
            _ = Sf.card := by rw [hsplit_card, Nat.mul_comm]
      obtain ⟨v_fb, hfb⟩ : ∃ v_fb, firstUnassignedVar ρ = some v_fb := by
        cases h : firstUnassignedVar ρ with
        | some v => exact ⟨v, rfl⟩
        | none =>
            exfalso
            have hunsat0 := planted_allClausesSatBy_false_of_unassigned hinj f.αRep hV_lt_n
            have hfals0 := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A f.αRep) hf_ag
            obtain ⟨v, hv⟩ := exists_unassigned_of_unfinished hunsat0
              ((findFalsifiedClause_eq_none_iff (plantedLinearCNF A f.αRep) ρ).mp hfals0)
            exact firstUnassignedVar_ne_none hv h
      have hv_fb : ρ v_fb = none := firstUnassignedVar_isNone hfb
      have hfb_step :
          (Sf.filter fun α =>
            (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false).steps <
              2 ^ (r / 8)).card * 2 ^ k ≤ Sf.card :=
        hbranch_step v_fb hv_fb false
      cases hact : f.action with
      | unitProp c l =>
          by_cases hunit0 : (decide (c ∈ plantedLinearCNF A f.αRep) && clauseIsUnitAt ρ c l) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hunit0
            obtain ⟨hsign, hfor⟩ := planted_unitProp_spec hf_ag hunit0.1 hunit0.2
            have hnone : ρ l.var = none := by
              simp only [clauseIsUnitAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at hunit0
              exact hunit0.2.1.2
            have hunit_all : ∀ α ∈ Sf,
                (decide (c ∈ plantedLinearCNF A α) && clauseIsUnitAt ρ c l) = true := by
              intro α hα
              have hiff := (clauseIsUnit_planted_iff_on_aff A hne hα c l).mpr hunit0
              simp [hiff.1, hiff.2]
            have hsub_all : ∀ α ∈ Sf, α ∈ Sf.filter (fun α => decide (α l.var = l.sign)) := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hunit_α := hunit_all α hα
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hunit_α
              have hsign_α := (planted_unitProp_spec hα_Sf.1 hunit_α.1 hunit_α.2).1
              exact Finset.mem_filter.mpr ⟨hα, decide_eq_true hsign_α.symm⟩
            have hSf_eq : Sf = Sf.filter (fun α => decide (α l.var = l.sign)) :=
              Finset.Subset.antisymm hsub_all (Finset.filter_subset _ _)
            have hrw : ∀ α ∈ Sf,
                myopicRun (plantedLinearCNF A α) M ρ hist queried =
                  DPLLSatTree.unitProp c l (myopicRun (plantedLinearCNF A α) M
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) f.queried) := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A α) hα_Sf.1
              have hunsat := planted_allClausesSatBy_false_of_unassigned hinj α hV_lt_n
              have hres_q := hf_eval α hα
              rw [← hview_eq α hα] at hres_q
              rw [myopicRun, hfals, hunsat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hres_q, hact]
              simp only [hunit_all α hα, ↓reduceDIte]
            have hc_eq :
                (Sf.filter P_step).card ≤
                ((Sf.filter fun α => decide (α l.var = l.sign)).filter fun α =>
                  (myopicRun (plantedLinearCNF A α) M
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) f.queried).steps <
                    2 ^ (r / 8)).card := by
              refine Finset.card_le_card fun α hα => ?_
              obtain ⟨hα_Sf, hlt⟩ := Finset.mem_filter.mp hα
              dsimp only [P_step] at hlt
              rw [hrw α hα_Sf, DPLLSatTree.steps] at hlt
              exact Finset.mem_filter.mpr ⟨hsub_all α hα_Sf, by omega⟩
            have hpart := affSubspace_unitRows_partition A ρ hnone l.sign f.αRep f.Q _ (2 ^ k)
              (hforced_child l.var hnone l.sign IStar (Finset.Subset.refl IStar) hI_r hI_e hI_32
                (forcedVar_mono (Finset.Subset.refl _)
                  (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
                  hfor) ((l.var, l.sign) :: hist))
            calc (Sf.filter P_step).card * 2 ^ k
                ≤ _ * 2 ^ k := Nat.mul_le_mul_right _ hc_eq
              _ ≤ (Sf.filter fun α => decide (α l.var = l.sign)).card := hpart
              _ = Sf.card := by rw [← hSf_eq]
          · have hunit_none : ∀ α ∈ Sf,
                (decide (c ∈ plantedLinearCNF A α) && clauseIsUnitAt ρ c l) = false := by
              intro α hα
              refine Bool.eq_false_iff.mpr fun ht => hunit0 ?_
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
              exact (clauseIsUnit_planted_iff_on_aff A hne hα c l).mp ht
            have hrw : ∀ α ∈ Sf,
                myopicRun (plantedLinearCNF A α) M ρ hist queried =
                  myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A α) hα_Sf.1
              have hunsat := planted_allClausesSatBy_false_of_unassigned hinj α hV_lt_n
              have hres_q := hf_eval α hα
              rw [← hview_eq α hα] at hres_q
              rw [myopicRun, hfals, hunsat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hres_q, hact]
              simp only [hunit_none α hα, Bool.false_eq_true, ↓reduceDIte]
              split
              · rename_i hn; rw [hfb] at hn; cases hn
              · rename_i v hs; rw [hfb] at hs; obtain rfl := Option.some.inj hs; rfl
            have hcongr :
                Sf.filter P_step = Sf.filter fun α =>
                  (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false).steps <
                    2 ^ (r / 8) :=
              Finset.filter_congr fun α hα => by dsimp only [P_step]; rw [hrw α hα]
            rw [hcongr]
            exact hfb_step
      | pureLit l =>
          by_cases hpure0 : litIsPureIn (plantedLinearCNF A f.αRep) ρ l = true
          · obtain ⟨hsign, hfor⟩ := planted_pureLit_spec hinj hcol hf_ag hpure0
            have hnone : ρ l.var = none := by
              simp only [litIsPureIn, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpure0
              exact hpure0.1
            have hpure_all : ∀ α ∈ Sf, litIsPureIn (plantedLinearCNF A α) ρ l = true := by
              intro α hα
              rw [litIsPureIn_eq_on_aff A hne hf_ag hα l]
              exact hpure0
            have hsub_all : ∀ α ∈ Sf, α ∈ Sf.filter (fun α => decide (α l.var = l.sign)) := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hsign_α := (planted_pureLit_spec hinj hcol hα_Sf.1 (hpure_all α hα)).1
              exact Finset.mem_filter.mpr ⟨hα, decide_eq_true hsign_α.symm⟩
            have hSf_eq : Sf = Sf.filter (fun α => decide (α l.var = l.sign)) :=
              Finset.Subset.antisymm hsub_all (Finset.filter_subset _ _)
            have hrw : ∀ α ∈ Sf,
                myopicRun (plantedLinearCNF A α) M ρ hist queried =
                  DPLLSatTree.pureLit l (myopicRun (plantedLinearCNF A α) M
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) f.queried) := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A α) hα_Sf.1
              have hunsat := planted_allClausesSatBy_false_of_unassigned hinj α hV_lt_n
              have hres_q := hf_eval α hα
              rw [← hview_eq α hα] at hres_q
              rw [myopicRun, hfals, hunsat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hres_q, hact]
              simp only [hpure_all α hα, ↓reduceDIte]
            have hc_eq :
                (Sf.filter P_step).card ≤
                ((Sf.filter fun α => decide (α l.var = l.sign)).filter fun α =>
                  (myopicRun (plantedLinearCNF A α) M
                    (assignSet ρ l.var l.sign) ((l.var, l.sign) :: hist) f.queried).steps <
                    2 ^ (r / 8)).card := by
              refine Finset.card_le_card fun α hα => ?_
              obtain ⟨hα_Sf, hlt⟩ := Finset.mem_filter.mp hα
              dsimp only [P_step] at hlt
              rw [hrw α hα_Sf, DPLLSatTree.steps] at hlt
              exact Finset.mem_filter.mpr ⟨hsub_all α hα_Sf, by omega⟩
            have hpart := affSubspace_unitRows_partition A ρ hnone l.sign f.αRep f.Q _ (2 ^ k)
              (hforced_child l.var hnone l.sign IStar (Finset.Subset.refl IStar) hI_r hI_e hI_32
                (forcedVar_mono (Finset.Subset.refl _)
                  (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
                  hfor) ((l.var, l.sign) :: hist))
            calc (Sf.filter P_step).card * 2 ^ k
                ≤ _ * 2 ^ k := Nat.mul_le_mul_right _ hc_eq
              _ ≤ (Sf.filter fun α => decide (α l.var = l.sign)).card := hpart
              _ = Sf.card := by rw [← hSf_eq]
          · have hpure_none : ∀ α ∈ Sf, litIsPureIn (plantedLinearCNF A α) ρ l = false := by
              intro α hα
              rw [litIsPureIn_eq_on_aff A hne hf_ag hα l]
              exact Bool.eq_false_iff.mpr hpure0
            have hrw : ∀ α ∈ Sf,
                myopicRun (plantedLinearCNF A α) M ρ hist queried =
                  myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A α) hα_Sf.1
              have hunsat := planted_allClausesSatBy_false_of_unassigned hinj α hV_lt_n
              have hres_q := hf_eval α hα
              rw [← hview_eq α hα] at hres_q
              rw [myopicRun, hfals, hunsat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hres_q, hact]
              simp only [hpure_none α hα, Bool.false_eq_true, ↓reduceDIte]
              split
              · rename_i hn; rw [hfb] at hn; cases hn
              · rename_i v hs; rw [hfb] at hs; obtain rfl := Option.some.inj hs; rfl
            have hcongr :
                Sf.filter P_step = Sf.filter fun α =>
                  (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false).steps <
                    2 ^ (r / 8) :=
              Finset.filter_congr fun α hα => by dsimp only [P_step]; rw [hrw α hα]
            rw [hcongr]
            exact hfb_step
      | branch v b =>
          by_cases hnone : ρ v = none
          · have hrw : ∀ α ∈ Sf,
                myopicRun (plantedLinearCNF A α) M ρ hist queried =
                  myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A α) hα_Sf.1
              have hunsat := planted_allClausesSatBy_false_of_unassigned hinj α hV_lt_n
              have hres_q := hf_eval α hα
              rw [← hview_eq α hα] at hres_q
              rw [myopicRun, hfals, hunsat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hres_q, hact]
              simp only [hnone, ↓reduceDIte]
              rfl
            have hcongr :
                Sf.filter P_step = Sf.filter fun α =>
                  (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v b).steps <
                    2 ^ (r / 8) :=
              Finset.filter_congr fun α hα => by dsimp only [P_step]; rw [hrw α hα]
            rw [hcongr]
            exact hbranch_step v hnone b
          · have hrw : ∀ α ∈ Sf,
                myopicRun (plantedLinearCNF A α) M ρ hist queried =
                  myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false := by
              intro α hα
              have hα_Sf := (mem_affSubspace_iff A ρ f.αRep (f.Q ∪ unitRows A ρ) α).mp hα
              have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A α) hα_Sf.1
              have hunsat := planted_allClausesSatBy_false_of_unassigned hinj α hV_lt_n
              have hres_q := hf_eval α hα
              rw [← hview_eq α hα] at hres_q
              rw [myopicRun, hfals, hunsat]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hres_q, hact]
              simp only [hnone, ↓reduceDIte]
              split
              · rename_i hn; rw [hfb] at hn; cases hn
              · rename_i v hs; rw [hfb] at hs; obtain rfl := Option.some.inj hs; rfl
            have hcongr :
                Sf.filter P_step = Sf.filter fun α =>
                  (myopicBranchNode (plantedLinearCNF A α) M ρ hist f.queried v_fb false).steps <
                    2 ^ (r / 8) :=
              Finset.filter_congr fun α hα => by dsimp only [P_step]; rw [hrw α hα]
            rw [hcongr]
            exact hfb_step

/-- **Alekhnovich–Hirsch–Itsykson (2006) Theorem 2 — Exponential Lower Bound for `K`-Myopic
`DPLL` on Satisfiable Formulas (`ahi_myopic_dpll_sat_exp_lb`):**
for all `n ≥ 2560000000` (`r := n / 40000000 ≥ 64`) and all `1 ≤ K ≤ r / 16`, let
`A := explicitFullRankExpanderMat n`. Over uniform random `αStar : Assignment n`, EVERY formula
`plantedLinearCNF A αStar` is satisfiable (uniquely satisfied by `αStar`), and for EVERY adaptive
`MyopicHeuristic K n` `M`:
1. At most a `2 ^ (-(r / (4 * K + 16)))` fraction of planted instances terminate in fewer than
   `2 ^ (r / 8)` steps (`bad.card * 2 ^ (r / (4 * K + 16)) ≤ 2 ^ n`).
2. `myopicRun` succeeds (`result = true`) on every `αStar`, and the total steps summed over all
   `2 ^ n` planted formulas is at least `(2 ^ n - 2 ^ (n - r / (4 * K + 16))) * 2 ^ (r / 8)`. -/
theorem ahi_myopic_dpll_sat_exp_lb (n K : Nat) (hn : 2560000000 ≤ n)
    (hK : 1 ≤ K) (hKr : 16 * K ≤ n / 40000000) (M : MyopicHeuristic K n) :
    let A := explicitFullRankExpanderMat n
    let r := n / 40000000
    let k := r / (4 * K + 16)
    let bad := Finset.univ.filter fun αStar : Assignment n =>
      decide ((myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps < 2 ^ (r / 8))
    64 ≤ r ∧
    (∀ αStar : Assignment n,
      (plantedLinearCNF A αStar).eval αStar = true ∧
      (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).result = true) ∧
    bad.card * 2 ^ k ≤ 2 ^ n ∧
    bad.card ≤ 2 ^ (n - k) ∧
    (2 ^ n - 2 ^ (n - k)) * 2 ^ (r / 8) ≤
      ∑ αStar : Assignment n,
        (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps := by
  classical
  intro A r k bad
  have hn2000 : 2000 ≤ n := by omega
  have hr64 : 64 ≤ r := by dsimp only [r]; omega
  have hrn : r ≤ n := Nat.div_le_self n _
  have hne : ∀ i : Fin (72 * n), rowSupport A i ≠ [] := by
    intro i
    have h9 := (explicitFullRankExpanderMat_exactRowWeight n hn2000) i
    intro hnil
    rw [hnil] at h9
    cases h9
  have hbound := explicitFullRankExpanderMat_boundary_expander n hn2000
  have hunit0_zero : (unitRows A (emptyAssign n)).card = 0 := by
    have hV0 : (domFinset (emptyAssign n)).card = 0 := by simp [domFinset_emptyAssign]
    have hlt : (domFinset (emptyAssign n)).card < (3 - 1) * r := by omega
    have hb := (unitRows_card_bound A hbound (by omega) (emptyAssign n) hlt).2
    omega
  have hunit0 : unitRows A (emptyAssign n) = ∅ := Finset.card_eq_zero.mp hunit0_zero
  let α0 : Assignment n := fun _ => false
  have haux := myopic_sat_exp_lb_aux A (explicitFullRankExpanderMat_injective n hn2000)
    (explicitFullRankExpanderMat_colNonempty n hn2000) hne
    (explicitFullRankExpanderMat_rowWeight_le_9 n hn2000)
    (explicitFullRankExpanderMat_vertex_expander n hn2000)
    hbound hK hKr hr64 hrn M (unassignedCount (emptyAssign n)) k (emptyAssign n) [] ∅ [] α0 ∅ ∅
    rfl (assignAgrees_emptyAssign α0)
    (by simp [domFinset_emptyAssign])
    (fun w hw => by simp [domFinset_emptyAssign] at hw)
    (by simp) (by simp) (by simp [neighborsFinset, neighbors, colDegIn]) (by simp)
    (by simp [hunit0]) (by dsimp only [k, r]; simp)
  have haff_univ : affSubspace A (emptyAssign n) α0 (∅ ∪ unitRows A (emptyAssign n)) =
      Finset.univ := by
    ext α
    simp [mem_affSubspace_iff, assignAgrees_emptyAssign, hunit0]
  rw [haff_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at haux
  have hbad_eq : bad = Finset.univ.filter fun αStar : Assignment n =>
      (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps < 2 ^ (r / 8) := by
    ext αStar; simp [bad]
  rw [← hbad_eq] at haux
  have hpow_le : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← Nat.pow_add]
    have hle : k ≤ n := le_trans (Nat.div_le_self _ _) hrn
    congr 1; omega
  have hbad_le : bad.card ≤ 2 ^ (n - k) := by
    by_contra hgt
    have hge : 2 ^ (n - k) + 1 ≤ bad.card := Nat.lt_of_not_le hgt
    have hmul := Nat.mul_le_mul_right (2 ^ k) hge
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (n - k)) (2 ^ k), hpow_le] at hmul
    omega
  refine ⟨hr64, fun αStar => ?_, haux, hbad_le, ?_⟩
  · have hsat := plantedLinearCNF_sat A αStar
    exact ⟨hsat, dpllSatTree_result_eq_true_of_sat (myopicRun_valid _ M (emptyAssign n) [] [])
      ⟨αStar, hsat, assignAgrees_emptyAssign αStar⟩⟩
  · let good := Finset.univ \ bad
    have hdisj : Disjoint good bad := disjoint_sdiff_self_left
    have hunion : good ∪ bad = Finset.univ := by
      ext α; simp only [good, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hgood_card : 2 ^ n - 2 ^ (n - k) ≤ good.card := by
      have hs : good.card + bad.card = 2 ^ n := by
        have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
        rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
      omega
    have hgood_sum : good.card * 2 ^ (r / 8) ≤
        ∑ αStar ∈ good, (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps := by
      have hterm : ∀ αStar ∈ good,
          2 ^ (r / 8) ≤ (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps := by
        intro αStar hα
        have hnin := (Finset.mem_sdiff.mp hα).2
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hnin
        exact Nat.le_of_not_lt hnin
      calc good.card * 2 ^ (r / 8)
          = ∑ _α ∈ good, 2 ^ (r / 8) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ αStar ∈ good,
              (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps :=
            Finset.sum_le_sum hterm
    have hsplit_sum :
        ∑ αStar : Assignment n,
          (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps =
        (∑ αStar ∈ good,
          (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps) +
        (∑ αStar ∈ bad,
          (myopicRun (plantedLinearCNF A αStar) M (emptyAssign n) [] []).steps) := by
      rw [← hunion, Finset.sum_union hdisj]
    exact le_trans (Nat.mul_le_mul_right _ hgood_card) (le_trans hgood_sum (by omega))

/-! ## Section 4: Polynomial-Time `𝔽₂` Gaussian Solver vs. UNSAT `UnrestrictedDPLL` Contrast -/

/-- Exact operation-count bound for computable `𝔽₂` Gaussian elimination on an `m × n` system. -/
def f2GaussSolveOps (m : Nat) : Nat → Nat
  | 0 => m
  | n + 1 => 4 * m * (n + 1) + f2GaussSolveOps m n

/-- Polynomial `O(m * n^2)` operation upper bound for `f2GaussSolveOps m n`. -/
theorem f2GaussSolveOps_bound (m n : Nat) : f2GaussSolveOps m n ≤ 4 * m * n ^ 2 + m := by
  induction n with
  | zero => simp [f2GaussSolveOps]
  | succ n ih =>
      dsimp only [f2GaussSolveOps]
      have hsq : 4 * m * (n + 1) + 4 * m * n ^ 2 ≤ 4 * m * (n + 1) ^ 2 := by
        have hlin : (n + 1) + n ^ 2 ≤ (n + 1) ^ 2 := by nlinarith
        calc 4 * m * (n + 1) + 4 * m * n ^ 2
            = (4 * m) * ((n + 1) + n ^ 2) := by ring
          _ ≤ (4 * m) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hlin
      omega

/-- Computable `𝔽₂` Gaussian elimination solver returning `some x` satisfying `A · x = b` when the
linear system `A · x = b` is consistent, and `none` when inconsistent. -/
def f2GaussSolve : ∀ {m n : Nat}, F2Matrix m n → (Fin m → Bool) → Option (Fin n → Bool)
  | m, 0, _, b =>
      match (List.finRange m).find? (fun i => b i) with
      | none => some (fun j => Fin.elim0 j)
      | some _ => none
  | m, _ + 1, A, b =>
      let c : Fin m → Bool := fun i => A i 0
      let A' : F2Matrix m _ := fun i j => A i j.succ
      match (List.finRange m).find? (fun i => c i) with
      | none =>
          match f2GaussSolve A' b with
          | none => none
          | some x' => some (Fin.cons false x')
      | some p =>
          let A'' : F2Matrix m _ := fun i j =>
            if i = p then false else if c i then xor (A' i j) (A' p j) else A' i j
          let b'' : Fin m → Bool := fun i =>
            if i = p then false else if c i then xor (b i) (b p) else b i
          match f2GaussSolve A'' b'' with
          | none => none
          | some x' => some (Fin.cons (xor (b p) (f2Dot (A' p) x')) x')

/-- Coordinate-`0` splitting identity for `f2Dot` over `Fin (n + 1)`. -/
theorem f2Dot_succ_split {n : Nat} (u v : Fin (n + 1) → Bool) :
    f2Dot u v = xor (u 0 && v 0)
      (f2Dot (fun j : Fin n => u j.succ) (fun j : Fin n => v j.succ)) := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList, List.finRange_succ, xorList]
  congr 1
  have hmap : ∀ (l : List (Fin n)),
      xorList (fun j : Fin (n + 1) => u j && v j) (l.map Fin.succ) =
        xorList (fun j : Fin n => u j.succ && v j.succ) l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, xorList, xorList, ih]
  exact hmap (List.finRange n)

/-- **Soundness of `f2GaussSolve`:** whenever `f2GaussSolve A b = some x`, `x` is an exact
solution to `A · x = b` over `𝔽₂`. -/
theorem f2GaussSolve_sound :
    ∀ {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool) (x : Fin n → Bool),
      f2GaussSolve A b = some x → f2MatVec A x = b
  | m, 0, A, b, x, hsol => by
      dsimp only [f2GaussSolve] at hsol
      cases hf : (List.finRange m).find? (fun i => b i) with
      | some _ => rw [hf] at hsol; cases hsol
      | none =>
          funext i
          have hbi : b i = false := Bool.eq_false_iff.mpr fun ht =>
            List.find?_eq_none.mp hf i (List.mem_finRange i) ht
          dsimp only [f2MatVec]
          rw [hbi, f2Dot_eq_xorList]
          rfl
  | m, n + 1, A, b, x, hsol => by
      dsimp only [f2GaussSolve] at hsol
      let c : Fin m → Bool := fun i => A i 0
      let A' : F2Matrix m n := fun i j => A i j.succ
      cases hpiv : (List.finRange m).find? (fun i => c i) with
      | none =>
          rw [hpiv] at hsol
          dsimp only at hsol
          cases hrec : f2GaussSolve A' b with
          | none => rw [hrec] at hsol; cases hsol
          | some x' =>
              rw [hrec] at hsol
              obtain rfl := Option.some.inj hsol
              have ih := f2GaussSolve_sound A' b x' hrec
              funext i
              dsimp only [f2MatVec]
              rw [f2Dot_succ_split]
              have hc0 : A i 0 = false := Bool.eq_false_iff.mpr fun ht =>
                List.find?_eq_none.mp hpiv i (List.mem_finRange i) ht
              simp only [hc0, Bool.false_and, Bool.false_xor, Fin.cons_succ]
              exact congrFun ih i
      | some p =>
          rw [hpiv] at hsol
          dsimp only at hsol
          let A'' : F2Matrix m n := fun i j =>
            if i = p then false else if c i then xor (A' i j) (A' p j) else A' i j
          let b'' : Fin m → Bool := fun i =>
            if i = p then false else if c i then xor (b i) (b p) else b i
          cases hrec : f2GaussSolve A'' b'' with
          | none => rw [hrec] at hsol; cases hsol
          | some x' =>
              rw [hrec] at hsol
              obtain rfl := Option.some.inj hsol
              have ih := f2GaussSolve_sound A'' b'' x' hrec
              have hcp : A p 0 = true := by simpa [c] using List.find?_some hpiv
              funext i
              dsimp only [f2MatVec]
              rw [f2Dot_succ_split]
              simp only [Fin.cons_zero, Fin.cons_succ]
              by_cases hip : i = p
              · subst hip
                rw [hcp, Bool.true_and]
                change xor (xor (b i) (f2Dot (A' i) x')) (f2Dot (A' i) x') = b i
                cases b i <;> cases f2Dot (A' i) x' <;> rfl
              · have hi_eq := congrFun ih i
                dsimp only [f2MatVec, A'', b''] at hi_eq
                simp only [hip, ↓reduceIte] at hi_eq
                cases hci : c i with
                | false =>
                    have ha0 : A i 0 = false := hci
                    simp only [hci, Bool.false_eq_true, ↓reduceIte] at hi_eq
                    rw [ha0, Bool.false_and, Bool.false_xor]
                    exact hi_eq
                | true =>
                    have ha0 : A i 0 = true := hci
                    simp only [hci, ↓reduceIte] at hi_eq
                    have hlin : f2Dot (fun j => xor (A' i j) (A' p j)) x' =
                        xor (f2Dot (A' i) x') (f2Dot (A' p) x') := by
                      rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← ahi_xorList_xor]
                      exact ahi_xorList_congr fun j _ => by
                        cases A' i j <;> cases A' p j <;> cases x' j <;> rfl
                    rw [hlin] at hi_eq
                    rw [ha0, Bool.true_and]
                    change xor (xor (b p) (f2Dot (A' p) x')) (f2Dot (A' i) x') = b i
                    have hrearr :
                        xor (xor (b p) (f2Dot (A' p) x')) (f2Dot (A' i) x') =
                          xor (b p) (xor (f2Dot (A' i) x') (f2Dot (A' p) x')) := by
                      cases b p <;> cases f2Dot (A' p) x' <;> cases f2Dot (A' i) x' <;> rfl
                    rw [hrearr, hi_eq]
                    cases b i <;> cases b p <;> rfl

/-- **Completeness of `f2GaussSolve`:** if `A · x = b` admits any solution `x`, then
`f2GaussSolve A b` succeeds (`∃ sol, f2GaussSolve A b = some sol`). -/
theorem f2GaussSolve_complete_of_exists :
    ∀ {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool),
      (∃ x : Fin n → Bool, f2MatVec A x = b) →
      ∃ sol : Fin n → Bool, f2GaussSolve A b = some sol
  | m, 0, A, b, ⟨x, hsol⟩ => by
      dsimp only [f2GaussSolve]
      have hnone : (List.finRange m).find? (fun i => b i) = none := by
        rw [List.find?_eq_none]
        intro i _ ht
        have hi := congrFun hsol i
        dsimp only [f2MatVec] at hi
        rw [f2Dot_eq_xorList] at hi
        change false = b i at hi
        rw [← hi] at ht
        cases ht
      rw [hnone]
      exact ⟨fun j => Fin.elim0 j, rfl⟩
  | m, n + 1, A, b, ⟨x, hsol⟩ => by
      dsimp only [f2GaussSolve]
      let c : Fin m → Bool := fun i => A i 0
      let A' : F2Matrix m n := fun i j => A i j.succ
      let x' : Fin n → Bool := fun j => x j.succ
      cases hpiv : (List.finRange m).find? (fun i => c i) with
      | none =>
          have hex' : f2MatVec A' x' = b := by
            funext i
            have hi := congrFun hsol i
            dsimp only [f2MatVec] at hi ⊢
            rw [f2Dot_succ_split] at hi
            have hc0 : A i 0 = false := Bool.eq_false_iff.mpr fun ht =>
              List.find?_eq_none.mp hpiv i (List.mem_finRange i) ht
            simpa [hc0] using hi
          obtain ⟨y', hy'⟩ := f2GaussSolve_complete_of_exists A' b ⟨x', hex'⟩
          dsimp only
          rw [hy']
          exact ⟨Fin.cons false y', rfl⟩
      | some p =>
          have hcp : A p 0 = true := by simpa [c] using List.find?_some hpiv
          let A'' : F2Matrix m n := fun i j =>
            if i = p then false else if c i then xor (A' i j) (A' p j) else A' i j
          let b'' : Fin m → Bool := fun i =>
            if i = p then false else if c i then xor (b i) (b p) else b i
          have hp_eq : xor (x 0) (f2Dot (A' p) x') = b p := by
            have hp := congrFun hsol p
            dsimp only [f2MatVec] at hp
            rw [f2Dot_succ_split, hcp, Bool.true_and] at hp
            exact hp
          have hex' : f2MatVec A'' x' = b'' := by
            funext i
            have hi := congrFun hsol i
            dsimp only [f2MatVec, A'', b''] at hi ⊢
            by_cases hip : i = p
            · simp only [hip, ↓reduceIte]
              rw [f2Dot_eq_xorList]
              exact ahi_xorList_const_false _
            · simp only [hip, ↓reduceIte]
              rw [f2Dot_succ_split] at hi
              cases hci : c i with
              | false =>
                  have ha0 : A i 0 = false := hci
                  simp only [hci, Bool.false_eq_true, ↓reduceIte]
                  simpa [ha0] using hi
              | true =>
                  have ha0 : A i 0 = true := hci
                  simp only [hci, ↓reduceIte]
                  have hlin : f2Dot (fun j => xor (A' i j) (A' p j)) x' =
                      xor (f2Dot (A' i) x') (f2Dot (A' p) x') := by
                    rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← ahi_xorList_xor]
                    exact ahi_xorList_congr fun j _ => by
                      cases A' i j <;> cases A' p j <;> cases x' j <;> rfl
                  rw [hlin]
                  rw [ha0, Bool.true_and] at hi
                  rw [← hp_eq, ← hi]
                  cases x 0 <;> cases f2Dot (A' i) x' <;> cases f2Dot (A' p) x' <;> rfl
          obtain ⟨y', hy'⟩ := f2GaussSolve_complete_of_exists A'' b'' ⟨x', hex'⟩
          dsimp only
          rw [hy']
          exact ⟨Fin.cons (xor (b p) (f2Dot (A' p) y')) y', rfl⟩

/-- Extract the unsigned variable-support indicator row of clause `c : Clause n`. -/
def rowOfClause {n : Nat} (c : Clause n) : Fin n → Bool :=
  fun j => decide (j ∈ c.map Lit.var)

/-- Extract the `𝔽₂` parity right-hand side encoded by clause `c : Clause n` in a
`parityClausesAux` linear-equation block. -/
def rhsOfClause {n : Nat} : Clause n → Bool
  | [] => true
  | l :: ls => if l.sign then rhsOfClause ls else !(rhsOfClause ls)

private lemma parityClausesAux_rhsOfClause {n : Nat} :
    ∀ (vs : List (Fin n)) (b : Bool) (c : Clause n),
      c ∈ parityClausesAux vs b → rhsOfClause c = b
  | [], b, c, hc => by
      cases b with
      | false => cases hc
      | true =>
          dsimp only [parityClausesAux, ite_true] at hc
          rcases List.mem_singleton.mp hc with rfl
          rfl
  | v :: vs, b, c, hc => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have ih := parityClausesAux_rhsOfClause vs (!b) c₀ hc₀
        dsimp only [rhsOfClause]
        simp only [Bool.false_eq_true, ↓reduceIte, ih, Bool.not_not]
      · have ih := parityClausesAux_rhsOfClause vs b c₀ hc₀
        dsimp only [rhsOfClause]
        simp only [↓reduceIte, ih]

private lemma parityClausesAux_rowOfClause {m n : Nat} (A : F2Matrix m n)
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) {i : Fin m} {b : Bool} {c : Clause n}
    (hc : c ∈ parityClausesAux (rowSupport A i) b) : rowOfClause c = A i := by
  funext j
  dsimp only [rowOfClause]
  have hmem_iff : j ∈ c.map Lit.var ↔ A i j = true := by
    rw [mem_parityClausesAux_map_var (hne i) hc, mem_rowSupport_iff]
  by_cases hj : A i j = true
  · simp [hj, hmem_iff.mpr hj]
  · have hni : j ∉ c.map Lit.var := fun hm => hj (hmem_iff.mp hm)
    cases hA : A i j with
    | true => exact absurd hA hj
    | false => simp [hni]

/-- Adaptive `UnrestrictedDPLL` heuristic that reconstructs the linear parity system directly from
the input formula `cnf`, solves it via computable `f2GaussSolve` in `O(cnf.length * n ^ 2)`
operations, and branches on the discovered solution polarity for the next unassigned variable. -/
def gaussianDPLLHeuristic (n : Nat) (hn : 0 < n) : UnrestrictedHeuristic n :=
  fun cnf _hist ρ =>
    let matCnf : F2Matrix cnf.length n := fun idx => rowOfClause cnf[idx.val]
    let rhsCnf : Fin cnf.length → Bool := fun idx => rhsOfClause cnf[idx.val]
    let varPick : Fin n := match firstUnassignedVar ρ with
      | some v => v
      | none => ⟨0, hn⟩
    match f2GaussSolve matCnf rhsCnf with
    | some sol => .branch varPick (sol varPick)
    | none => .branch varPick false

/-- On any full-column-rank planted CNF `plantedLinearCNF A αStar`, `gaussianDPLLHeuristic` solves
the reconstructed clause matrix uniquely to `some αStar` and finishes `unrestrictedRun` in
at most `n + 1` steps (`result = true`, zero wrong-polarity backtracking). -/
theorem gaussianDPLLHeuristic_poly_steps {m n : Nat} (A : F2Matrix m n) (hn : 0 < n)
    (hinj : Function.Injective (f2MatVec A))
    (hne : ∀ i : Fin m, rowSupport A i ≠ []) (αStar : Assignment n) :
    let cnf := plantedLinearCNF A αStar
    let tree := unrestrictedRun cnf (gaussianDPLLHeuristic n hn) (emptyAssign n) []
    tree.isValid cnf (emptyAssign n) = true ∧
    tree.result = true ∧
    tree.steps ≤ n + 1 := by
  intro cnf tree
  let matCnf : F2Matrix cnf.length n := fun idx => rowOfClause cnf[idx.val]
  let rhsCnf : Fin cnf.length → Bool := fun idx => rhsOfClause cnf[idx.val]
  have hα_sol : f2MatVec matCnf αStar = rhsCnf := by
    funext idx
    have hc_mem : cnf[idx.val] ∈ plantedLinearCNF A αStar := List.getElem_mem _
    dsimp only [plantedLinearCNF, f2LinearSystemCNF] at hc_mem
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc_mem
    have hrow := parityClausesAux_rowOfClause A hne hci
    have hrhs := parityClausesAux_rhsOfClause (rowSupport A i) (f2MatVec A αStar i) _ hci
    dsimp only [f2MatVec, matCnf, rhsCnf]
    rw [hrow, hrhs]
    rfl
  obtain ⟨sol, hsol_eq⟩ := f2GaussSolve_complete_of_exists matCnf rhsCnf ⟨αStar, hα_sol⟩
  have hsol_sat : f2MatVec matCnf sol = rhsCnf := f2GaussSolve_sound matCnf rhsCnf sol hsol_eq
  have hsol_α : sol = αStar := by
    refine hinj (funext fun i => ?_)
    obtain ⟨hlen, _⟩ := parityClausesAux_varList_and_len (rowSupport A i)
      (f2MatVec A αStar i) (hne i)
    let blk := parityClausesAux (rowSupport A i) (f2MatVec A αStar i)
    have hpos : 0 < blk.length := by
      dsimp only [blk]
      rw [hlen]
      exact Nat.pow_pos (by decide)
    let cᵢ := blk[0]'hpos
    have hcᵢ_blk : cᵢ ∈ parityClausesAux (rowSupport A i) (f2MatVec A αStar i) :=
      List.getElem_mem _
    have hcᵢ_cnf : cᵢ ∈ cnf := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hcᵢ_blk⟩
    obtain ⟨idxVal, hidx_lt, hcᵢ_eq⟩ := List.mem_iff_getElem.mp hcᵢ_cnf
    let idx : Fin cnf.length := ⟨idxVal, hidx_lt⟩
    have heq_row : rowOfClause cnf[idx.val] = A i := by
      rw [hcᵢ_eq]; exact parityClausesAux_rowOfClause A hne hcᵢ_blk
    have heq_rhs : rhsOfClause cnf[idx.val] = f2MatVec A αStar i := by
      rw [hcᵢ_eq]; exact parityClausesAux_rhsOfClause (rowSupport A i) (f2MatVec A αStar i) _ hcᵢ_blk
    have hdot := congrFun hsol_sat idx
    dsimp only [f2MatVec, matCnf, rhsCnf] at hdot
    rw [heq_row, heq_rhs] at hdot
    exact hdot
  have hsol_exact : f2GaussSolve matCnf rhsCnf = some αStar := hsol_α ▸ hsol_eq
  have hinv : ∀ uc : Nat, ∀ (ρ : PartialAssign n) (hist : List (Fin n × Bool)),
      unassignedCount ρ = uc → assignAgrees αStar ρ →
      (unrestrictedRun cnf (gaussianDPLLHeuristic n hn) ρ hist).result = true ∧
      (unrestrictedRun cnf (gaussianDPLLHeuristic n hn) ρ hist).steps ≤ uc + 1 := by
    intro uc
    induction uc using Nat.strong_induction_on with
    | _ uc ih =>
        intro ρ hist huc hag
        have hfals := findFalsifiedClause_eq_none_of_sat (plantedLinearCNF_sat A αStar) hag
        rw [unrestrictedRun, hfals]
        by_cases hsat : allClausesSatBy cnf ρ = true
        · simp only [hsat, ↓reduceIte, DPLLSatTree.result, DPLLSatTree.steps]
          exact ⟨trivial, by omega⟩
        · have hsat_f : allClausesSatBy cnf ρ = false := Bool.eq_false_iff.mpr hsat
          simp only [hsat_f, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨v, hv⟩ : ∃ v, firstUnassignedVar ρ = some v := by
            cases hf : firstUnassignedVar ρ with
            | some v => exact ⟨v, rfl⟩
            | none =>
                exfalso
                obtain ⟨w, hw⟩ := exists_unassigned_of_unfinished hsat_f
                  ((findFalsifiedClause_eq_none_iff cnf ρ).mp hfals)
                exact firstUnassignedVar_ne_none hw hf
          have hv_none : ρ v = none := firstUnassignedVar_isNone hv
          have hheur : gaussianDPLLHeuristic n hn cnf hist ρ =
              DPLLAction.branch v (αStar v) := by
            dsimp only [gaussianDPLLHeuristic]
            change (match f2GaussSolve matCnf rhsCnf with
              | some sol => DPLLAction.branch (match firstUnassignedVar ρ with
                  | some v => v | none => ⟨0, hn⟩) (sol (match firstUnassignedVar ρ with
                  | some v => v | none => ⟨0, hn⟩))
              | none => DPLLAction.branch (match firstUnassignedVar ρ with
                  | some v => v | none => ⟨0, hn⟩) false) = _
            rw [hsol_exact, hv]
          rw [hheur]
          simp only [hv_none, ↓reduceDIte]
          have hag' : assignAgrees αStar (assignSet ρ v (αStar v)) :=
            (assignAgrees_assignSet_iff hv_none).mpr ⟨hag, rfl⟩
          have hlt : unassignedCount (assignSet ρ v (αStar v)) < uc := by
            rw [← huc]; exact unassignedCount_assignSet_lt (αStar v) hv_none
          obtain ⟨hres_c, hst_c⟩ :=
            ih _ hlt (assignSet ρ v (αStar v)) ((v, αStar v) :: hist) rfl hag'
          simp only [hres_c, ↓reduceIte, DPLLSatTree.result, DPLLSatTree.steps]
          exact ⟨trivial, by omega⟩
  have huc0 : unassignedCount (emptyAssign n) = n := by
    have hs := domFinset_card_add_unassignedCount (emptyAssign n)
    rw [domFinset_emptyAssign, Finset.card_empty, Nat.zero_add] at hs
    exact hs
  obtain ⟨hres, hst⟩ := hinv n (emptyAssign n) [] huc0 (assignAgrees_emptyAssign αStar)
  exact ⟨unrestrictedRun_valid cnf (gaussianDPLLHeuristic n hn) (emptyAssign n) [], hres, hst⟩

/-- Existence of a non-image vector `bBad` whenever `n < m`, making `f2LinearSystemCNF A bBad`
unconditionally unsatisfiable. -/
theorem f2LinearSystem_exists_unsat_rhs {m n : Nat} (hmn : n < m) (A : F2Matrix m n) :
    ∃ bBad : Fin m → Bool, ∀ x : Fin n → Bool, f2MatVec A x ≠ bBad := by
  by_contra hall
  have hsurj : Function.Surjective (f2MatVec A) := fun b => by
    by_contra hno
    exact hall ⟨b, fun x hx => hno ⟨x, hx⟩⟩
  have hle := Fintype.card_le_of_surjective (f2MatVec A) hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) hmn
  omega

private lemma restrictCNF_emptyAssign_eq {n : Nat} (cnf : CNF n) :
    restrictCNF (emptyAssign n) cnf = cnf := by
  have hcft : ∀ c : Clause n, clauseFixedTrue (restrictVarMap (emptyAssign n)) c = false := by
    intro c
    dsimp only [clauseFixedTrue]
    rw [List.any_eq_false]
    intro l _
    dsimp only [litFixedTrue, restrictVarMap, emptyAssign]
    simp
  have hrc : ∀ c : Clause n, restrictClause (emptyAssign n) c = c := by
    intro c
    induction c with
    | nil => rfl
    | cons l ls ih =>
        dsimp only [restrictClause, projClause, restrictVarMap, emptyAssign] at ih ⊢
        rw [List.filterMap_cons]
        exact congrArg (l :: ·) ih
  dsimp only [restrictCNF]
  rw [List.filter_eq_self.mpr fun c _ => by simp [hcft c]]
  exact List.map_id'' hrc cnf

/-- **Exponential `DAGRes`, `TreeRes`, & `UnrestrictedDPLL` Lower Bound on Inconsistent Linear
Systems (`f2LinearSystem_unsat_dagRes_exp_lb`):**
for any `(r, 3)`-boundary expander `A` (`2 ≤ r`) of row weight `≤ 9` and any `b` with
`∀ x, f2MatVec A x ≠ b`, `f2LinearSystemCNF A b` is unsatisfiable and forces `DAGRes` width
`≥ 3 * (r / 2 + 1)`, `DAGRes` size `≥ 2 ^ ((3 * (r / 2 + 1) - 9) ^ 2 / (8 * n))`, `TreeRes` leaves
`≥ 2 ^ (3 * (r / 2 + 1) - 9)`, and `UnrestrictedDPLL` step count `≥ 2 ^ (3 * (r / 2 + 1) - 9)`. -/
theorem f2LinearSystem_unsat_dagRes_exp_lb {m n r : Nat} (A : F2Matrix m n) (b : Fin m → Bool)
    (hwt : HasBoundedRowWeight A 9) (hexp : IsBoundaryExpander A r 3) (hr : 2 ≤ r)
    (hnon : ∀ x : Fin n → Bool, f2MatVec A x ≠ b) :
    let cnf := f2LinearSystemCNF A b
    cnf.Unsatisfiable ∧
    (∀ π : DAGResProof cnf, 3 * (r / 2 + 1) ≤ π.width ∧
      2 ^ ((3 * (r / 2 + 1) - 9) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ tr : TreeResProof cnf, 2 ^ (3 * (r / 2 + 1) - 9) ≤ tr.tree.leaves ∧
      2 ^ (3 * (r / 2 + 1) - 9) ≤ tr.tree.size) ∧
    (∀ H : UnrestrictedHeuristic n,
      (unrestrictedRun cnf H (emptyAssign n) []).result = false ∧
      2 ^ (3 * (r / 2 + 1) - 9) ≤ (unrestrictedRun cnf H (emptyAssign n) []).steps) := by
  intro cnf
  have hunsat : cnf.Unsatisfiable := by
    intro a
    cases he : cnf.eval a with
    | false => rfl
    | true => exact False.elim (hnon a ((f2LinearSystemCNF_eval_iff A b a).mp he))
  let S : ValidRowBlockSystem n m n cnf :=
    { Valid := fun _ => True
      RowSat := fun i a => f2Dot (A i) a = b i
      mat := A
      r := r
      cExp := 3
      blameDeg := 1
      blameCols := fun w => [w]
      blameDeg_le := fun _ => Nat.le_refl 1
      boundary_exp := hexp
      axiom_covered := fun c hc => by
        dsimp only [cnf, f2LinearSystemCNF] at hc
        obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
        refine Or.inr ⟨i, fun a _ ha => ?_⟩
        have hdot : f2Dot (A i) a = b i := ha i List.mem_cons_self
        have hrow : (parityClausesAux (rowSupport A i) (b i)).eval a = true := by
          rw [parityClausesAux_eval]
          have hxor : xorList a (rowSupport A i) = f2Dot (A i) a := by
            rw [f2Dot_eq_xorList]
            dsimp only [rowSupport]
            exact ahi_xorList_filter_eq (fun j => A i j) a (List.finRange n)
          rw [hxor, hdot]
          exact beq_self_eq_true _
        exact (CNF.eval_eq_true_iff _ a).mp hrow c hci
      local_sat := fun I hnd hlen => by
        obtain ⟨x, hx⟩ := boundaryExpander_subsys_sat A hexp (by decide : 1 ≤ 3) b I hnd hlen
        exact ⟨x, trivial, hx⟩
      unique_flip_repair := fun I cj i₀ _ hA0 hother a _ ha_other => by
        by_cases hsat0 : f2Dot (A i₀) a = b i₀
        · exact ⟨a, trivial, fun i hi => by
            by_cases heq : i = i₀
            · subst heq; exact hsat0
            · exact ha_other i hi heq, fun w hw => False.elim (hw rfl)⟩
        · let a' := flipBit a cj
          refine ⟨a', trivial, fun i hi => ?_, fun w hw => ?_⟩
          · by_cases heq : i = i₀
            · subst heq
              dsimp only [a']
              rw [f2Dot_flipBit, hA0]
              cases hf : f2Dot (A i) a <;> cases hb : b i <;> simp_all
            · dsimp only [a']
              rw [f2Dot_flipBit, hother i hi heq, Bool.xor_false]
              exact ha_other i hi heq
          · by_cases hwj : w = cj
            · subst hwj; exact List.mem_singleton_self w
            · exfalso; apply hw; dsimp only [a']; exact (flipBit_ne a hwj).symm }
  have hcnf_w : cnfWidth cnf ≤ 9 := f2LinearSystemCNF_width_le A b 9 hwt
  have hdag : ∀ π : DAGResProof cnf, 3 * (r / 2 + 1) ≤ π.width ∧
      2 ^ ((3 * (r / 2 + 1) - 9) ^ 2 / (8 * n)) ≤ π.size := by
    intro π
    have hw := bsw_expander_width_lb S hr π
    have hw' : 3 * (r / 2 + 1) ≤ π.width := by
      have h1 : S.blameDeg * π.width = π.width := Nat.one_mul π.width
      exact h1 ▸ hw
    have hs := bsw_dag_width_to_size (cnf := cnf) (w := 3 * (r / 2 + 1))
      (fun π' => by
        have hw0 := bsw_expander_width_lb S hr π'
        have h1 : S.blameDeg * π'.width = π'.width := Nat.one_mul π'.width
        exact h1 ▸ hw0) π
    refine ⟨hw', le_trans (Nat.pow_le_pow_right (by decide) ?_) hs⟩
    have hsub : 3 * (r / 2 + 1) - 9 ≤ 3 * (r / 2 + 1) - cnfWidth cnf := by omega
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)
  have htr : ∀ tr : TreeResProof cnf, 2 ^ (3 * (r / 2 + 1) - 9) ≤ tr.tree.leaves ∧
      2 ^ (3 * (r / 2 + 1) - 9) ≤ tr.tree.size := by
    intro tr
    have hwt_tr := bsw_tree_width_to_size (cnf := cnf) (w := 3 * (r / 2 + 1))
      (fun tr' => by
        obtain ⟨π, _, hπw⟩ := treeRes_embeds_in_dagRes tr'
        have h := (hdag π).1
        omega) tr
    refine ⟨le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hwt_tr.1,
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hwt_tr.2.1⟩
  refine ⟨hunsat, hdag, htr, fun H => ?_⟩
  have hv := unrestrictedRun_valid cnf H (emptyAssign n) []
  have hfail : (unrestrictedRun cnf H (emptyAssign n) []).result = false :=
    dpllSatTree_result_eq_false_of_unsat hv fun a _ => hunsat a
  obtain ⟨_, ⟨tr0, hlv, _⟩, _⟩ := failed_dpllSatTree_gives_res_proofs hv hfail
  have hcast_v : ∀ (c₁ c₂ : CNF n) (t : TreeResTree n),
      c₁ = c₂ → t.isValid c₁ = true → t.isValid c₂ = true := by
    rintro c₁ c₂ t rfl h; exact h
  let tr_cast : TreeResProof cnf :=
    { tree := tr0.tree
      valid := hcast_v _ _ tr0.tree (restrictCNF_emptyAssign_eq cnf) tr0.valid
      root_nil := tr0.root_nil }
  exact ⟨hfail, le_trans (htr tr_cast).1 hlv⟩

/-- **Main AHI (2006) Contrast Theorem (`ahi_sat_vs_unsat_dpll_and_poly_gaussian`):**
for every `n ≥ 2560000000` (`r := n / 40000000 ≥ 64`) and every `1 ≤ K ≤ r / 16`, let
`A := explicitFullRankExpanderMat n`:
1. **`DrunkenDPLL` SAT Exponential Lower Bound:** for every planted `α*`, `plantedLinearCNF A α*`
   is uniquely satisfied by `α*` and solved by every `DrunkenHeuristic n`, yet requires
   `≥ 2 ^ (r / 8)` steps on at least a `1 - 2 ^ (-(r / 16))` fraction of coin sequences.
2. **`K`-Myopic `DPLL` SAT Exponential Lower Bound:** over uniform random `α*`, every adaptive
   `MyopicHeuristic K n` solves every `plantedLinearCNF A α*` yet requires `≥ 2 ^ (r / 8)` steps on
   at least a `1 - 2 ^ (-(r / (4 * K + 16)))` fraction of formulas.
3. **Polynomial-Time `𝔽₂` Gaussian Solver (`UnrestrictedDPLL`):** `gaussianDPLLHeuristic` solves
   every `plantedLinearCNF A α*` via `unrestrictedRun` in `≤ n + 1` steps using
   `O(m * n ^ 2)` Gaussian operations (`f2GaussSolveOps`).
4. **UNSAT Contrast (`f2LinearSystemCNF A bBad`, `Res(⊕)` / `AC⁰[2]`-Frege, & `expanderMod2CNF`):**
   there exists `bBad` making `f2LinearSystemCNF A bBad` UNSAT, forcing `2 ^ Ω(n)` `UnrestrictedDPLL`,
   `TreeRes`, and `DAGRes` complexity (and likewise on `expanderMod2CNF n`), while admitting linear
   `Res(⊕)` and polynomial depth-`6` `AC⁰[2]`-Frege refutations (and on `explicitExpanderMat (n + 8)`). -/
theorem ahi_sat_vs_unsat_dpll_and_poly_gaussian (n K : Nat) (hn : 2560000000 ≤ n)
    (hK : 1 ≤ K) (hKr : 16 * K ≤ n / 40000000) :
    (∀ (αStar : Assignment n) (H : DrunkenHeuristic n),
      (plantedLinearCNF (explicitFullRankExpanderMat n) αStar).eval αStar = true ∧
      (∀ a : Assignment n,
        (plantedLinearCNF (explicitFullRankExpanderMat n) αStar).eval a = true → a = αStar) ∧
      (Finset.univ.filter fun ω : Assignment n =>
        decide ((drunkenRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
          H ω (emptyAssign n) []).steps < 2 ^ ((n / 40000000) / 8))).card *
          2 ^ ((n / 40000000) / 16) ≤ 2 ^ n ∧
      (2 ^ n - 2 ^ (n - (n / 40000000) / 16)) * 2 ^ ((n / 40000000) / 8) ≤
        ∑ ω : Assignment n,
          (drunkenRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
            H ω (emptyAssign n) []).steps) ∧
    (∀ (M : MyopicHeuristic K n),
      (∀ αStar : Assignment n,
        (myopicRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
          M (emptyAssign n) [] []).result = true) ∧
      (Finset.univ.filter fun αStar : Assignment n =>
        decide ((myopicRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
          M (emptyAssign n) [] []).steps < 2 ^ ((n / 40000000) / 8))).card *
          2 ^ ((n / 40000000) / (4 * K + 16)) ≤ 2 ^ n ∧
      (2 ^ n - 2 ^ (n - (n / 40000000) / (4 * K + 16))) * 2 ^ ((n / 40000000) / 8) ≤
        ∑ αStar : Assignment n,
          (myopicRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
            M (emptyAssign n) [] []).steps) ∧
    (∀ αStar : Assignment n,
      (unrestrictedRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
        (gaussianDPLLHeuristic n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2559999999) hn))
        (emptyAssign n) []).isValid (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
          (emptyAssign n) = true ∧
      (unrestrictedRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
        (gaussianDPLLHeuristic n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2559999999) hn))
        (emptyAssign n) []).result = true ∧
      (unrestrictedRun (plantedLinearCNF (explicitFullRankExpanderMat n) αStar)
        (gaussianDPLLHeuristic n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2559999999) hn))
        (emptyAssign n) []).steps ≤ n + 1 ∧
      f2GaussSolveOps (plantedLinearCNF (explicitFullRankExpanderMat n) αStar).length n ≤
        4 * (plantedLinearCNF (explicitFullRankExpanderMat n) αStar).length * n ^ 2 +
          (plantedLinearCNF (explicitFullRankExpanderMat n) αStar).length) ∧
    (∃ bBad : Fin (72 * n) → Bool,
      (f2LinearSystemCNF (explicitFullRankExpanderMat n) bBad).Unsatisfiable ∧
      (∀ H : UnrestrictedHeuristic n,
        (unrestrictedRun (f2LinearSystemCNF (explicitFullRankExpanderMat n) bBad)
          H (emptyAssign n) []).result = false ∧
        2 ^ (3 * ((n / 40000000) / 2 + 1) - 9) ≤
          (unrestrictedRun (f2LinearSystemCNF (explicitFullRankExpanderMat n) bBad)
            H (emptyAssign n) []).steps) ∧
      (∀ π : DAGResProof (f2LinearSystemCNF (explicitFullRankExpanderMat n) bBad),
        3 * ((n / 40000000) / 2 + 1) ≤ π.width ∧
        2 ^ ((3 * ((n / 40000000) / 2 + 1) - 9) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∃ πr : ParityExtendedResProof (f2LinearSystemCNF (explicitFullRankExpanderMat n) bBad),
        πr.size ≤ 2 * (72 * n) + 1) ∧
      (∃ πa : AC02BoundedProof (f2LinearSystemCNF (explicitFullRankExpanderMat n) bBad) 6,
        πa.proof.stepCount ≤
          (2 * (72 * n) + 1) * (2 ^ 9 * (8 * 9 ^ 2 + 46 * 9 + 20) + 20 * n + 9 + 8) + 6 ∧
        πa.proof.symbolSize ≤
          ((2 * (72 * n) + 1) * (2 ^ 9 * (8 * 9 ^ 2 + 46 * 9 + 20) + 20 * n + 9 + 8) + 6) *
            (32 * max 9 (2 * n) + 280) + 1)) ∧
    (∀ π : DAGResProof (expanderMod2CNF n),
      2 * ((n / 604) / 2 + 1) ≤ π.width ∧
      2 ^ ((2 * ((n / 604) / 2 + 1) - 8) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ (b : Fin (2 * (n + 8)) → Bool),
      (∀ x : Fin (n + 8) → Bool, f2MatVec (explicitExpanderMat (n + 8)) x ≠ b) →
      (∃ πr : ParityExtendedResProof (f2LinearSystemCNF (explicitExpanderMat (n + 8)) b),
        πr.size ≤ 4 * (n + 8) + 1) ∧
      (∃ πa : AC02BoundedProof (f2LinearSystemCNF (explicitExpanderMat (n + 8)) b) 6,
        πa.proof.stepCount ≤ 3000000 * (n + 8) ^ 2 ∧
        πa.proof.symbolSize ≤ 400000000 * (n + 8) ^ 3)) := by
  let A := explicitFullRankExpanderMat n
  have hn2000 : 2000 ≤ n := by omega
  have hne : ∀ i : Fin (72 * n), rowSupport A i ≠ [] := fun i hnil => by
    have h9 := (explicitFullRankExpanderMat_exactRowWeight n hn2000) i
    rw [hnil] at h9
    cases h9
  have hinj := explicitFullRankExpanderMat_injective n hn2000
  have hwt := explicitFullRankExpanderMat_rowWeight_le_9 n hn2000
  have hbound := explicitFullRankExpanderMat_boundary_expander n hn2000
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro αStar H
    obtain ⟨_, hsat, _, hcard, _, hsum⟩ := ahi_drunken_dpll_sat_exp_lb n hn αStar H
    exact ⟨hsat, fun a ha => plantedLinearCNF_unique_sat hinj ha, hcard, hsum⟩
  · intro M
    obtain ⟨_, hres, hcard, _, hsum⟩ := ahi_myopic_dpll_sat_exp_lb n K hn hK hKr M
    exact ⟨fun αStar => (hres αStar).2, hcard, hsum⟩
  · intro αStar
    obtain ⟨hv, hr, hs⟩ := gaussianDPLLHeuristic_poly_steps A (by omega) hinj hne αStar
    exact ⟨hv, hr, hs, f2GaussSolveOps_bound _ n⟩
  · obtain ⟨bBad, hbBad⟩ := f2LinearSystem_exists_unsat_rhs (by omega : n < 72 * n) A
    obtain ⟨hunsat, hdag, _, hdp⟩ :=
      f2LinearSystem_unsat_dagRes_exp_lb A bBad hwt hbound (by omega) hbBad
    obtain ⟨hrx, hac⟩ := PNP.ABSRWGenerator.nw_xor_easy_in_resXor_and_ac02Frege A bBad hwt hbBad
    exact ⟨bBad, hunsat, hdp, hdag, hrx, hac⟩
  · obtain ⟨hw, hs⟩ := expanderMod2CNF_dagRes_lower_bound (n := n) (by omega)
    exact fun π => ⟨hw π, hs π⟩
  · intro b hb
    exact PNP.ABSRWGenerator.explicitExpanderMat_broken_by_resXor_and_ac02 n b hb

end PNP.AHISatisfiableDPLLExpLBTheorem
