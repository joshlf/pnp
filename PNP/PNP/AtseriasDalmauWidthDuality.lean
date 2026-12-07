/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExistentialPebbleConsistencyCore
import PNP.SheraliAdamsCore

/-!
# Atserias–Dalmau Width–Consistency Duality & Sherali–Adams Pseudo-Expectation Bridge

This module formalizes the exact combinatorial characterization of narrow Resolution width
due to Atserias and Dalmau (*J. Comput. System Sci.* 74(3):323–334, 2008, Lemmas 2–3 and
Theorem 2), together with the Sherali–Adams level-`(k + 1)` pseudo-expectation to
`(k + 1)`-consistency bridge and the `Res(⊕)` parity separation:

1. **Narrow Width-`k` Resolution (`NarrowDAGResProof`, `HasNarrowWidthRefutation`):**
   - Defines clause variable support `clauseVars` and distinct-variable width `clauseVarWidth`,
     proving `clauseVarWidth c ≤ clauseWidth c` and the exact non-tautological falsification
     bound `clauseWidth c ≤ assignCard ρ` whenever `c.falsifiedBy ρ = true`.
   - Defines narrow width-`k` `DAGRes` derivations (`DAGResStep.isNarrowStep`,
     `narrowStepsValid`, `DAGResProof.narrowWidth`, `NarrowDAGResProof F k`,
     `HasNarrowWidthRefutation F k`), where derived `.weaken` and `.resolve` clauses have
     width `≤ k` while initial `.axiomClause` premises may come from any `c ∈ F` (handling
     the initial-width subtlety cleanly even at `k = 0` or on `(k + 1)`-CNFs).
   - Proves exact bridges to standard `DAGResProof.width`: `π.narrowWidth ≤ π.width`,
     `π.width ≤ max π.narrowWidth (cnfWidth F)`, and
     `HasNarrowWidthRefutation F k ↔ ∃ π : DAGResProof F, π.width ≤ k` whenever `cnfWidth F ≤ k`.

2. **Exact Atserias–Dalmau Width Duality (`atserias_dalmau_width_duality`):**
   - **Soundness (`kConsistencyFamily_blocks_narrow_refutation`):** Any `KConsistencyFamily F (k + 1)`
     prevents every `ρ ∈ H` from falsifying any clause in a narrow width-`≤ k` `DAGRes`
     derivation (because resolving `cL ∨ x` and `cR ∨ ¬x` into `c` with `|Var(c)| ≤ k`
     touches at most `k + 1` variables `Var(c) ∪ {x}`), refuting `HasNarrowWidthRefutation F k`.
   - **Completeness (`no_narrow_refutation_implies_kConsistencyFamily`):** Conversely, whenever
     `¬ HasNarrowWidthRefutation F k`, the family of partial assignments of size `≤ k + 1`
     falsifying no narrow-derivable clause forms a valid `KConsistencyFamily F (k + 1)`.
   - Unites both directions with Module 1's game duality to establish for all `F : CNF n` and
     `k : Nat` (with zero initial-width hypothesis):
     `HasNarrowWidthRefutation F k ↔ SpoilerWinsPebbleGame F (k + 1) ↔ IsEmpty (KConsistencyFamily F (k + 1))`.

3. **Sherali–Adams Level-`(k + 1)` Bridge & Linear-Algebra Separation (`Section 3`):**
   - Any degree-`(k + 1)` `SAPseudoExpectation (k + 1) F` induces a non-empty
     `KConsistencyFamily F (k + 1)` via `H = {ρ : |Dom(ρ)| ≤ k + 1 ∧ Ẽ(partAssignJunta ρ) > 0}`
     (`sa_level_k_plus_1_implies_kConsistencyFamily` under duplicate-free clauses `CNF.ClauseNodup F`,
     and `sa_level_k_plus_1_implies_kConsistencyFamily_of_cnfWidth_le` under `cnfWidth F ≤ k`),
     immediately implying `¬ HasNarrowWidthRefutation F k`.
   - Exhibits `gridTseitinCNF m hm` (`m ≥ 5`) as an explicit `𝔽₂` parity witness admitting a
     `KConsistencyFamily` of order `m ^ 3 / 9 = Ω(N^{3/4})` (hence exponential `DAGRes` size)
     while `ParityExtendedResProof` (`Res(⊕)`) refutes it in `≤ 2 * m ^ 4 + 1` linear steps
     (`kConsistency_strict_vs_linear_algebra`).

## Prior-Art Context

Complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/ExistentialPebble.lean`,
`Logics/Propositional/Resolution/SpaceWidth.lean`, `Logics/SecondOrder/Horn/PebbleGame.lean`,
`Logics/FirstOrder/FiniteVariable/PebbleGame.lean`, and `Problems/HornSAT.lean`) and
`PierreSenellart/descriptive-complexity` (`PebbleGames.lean`) by mechanizing derived-only
`HasNarrowWidthRefutation` duality (`cnfWidth F ≤ k`), the Sherali–Adams degree-`(k + 1)`
pseudo-expectation to `(k + 1)`-consistency bridge, and the `gridTseitinCNF` `Res(⊕)` separation.

## References

- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Hanif D. Sherali and Warren P. Adams (1990), *A hierarchy of relaxations between the
  continuous and convex hull representations for zero-one programming problems*, SIAM J.
  Discrete Math. 3(3), 411–430.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasDalmauWidthDuality

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.SheraliAdamsCore

/-! ## Section 1: Clause Variable Support, Narrow Width-`k` Resolution, & Standard Width Bridge -/

/-- Deduplicated list of propositional variables occurring in clause `c : Clause n`. -/
def clauseVars {n : Nat} (c : Clause n) : List (Fin n) :=
  dedupLits (c.map Lit.var)

/-- `clauseVars c` is duplicate-free. -/
theorem clauseVars_nodup {n : Nat} (c : Clause n) : (clauseVars c).Nodup :=
  nodup_dedupLits _

/-- Variable `v` belongs to `clauseVars c` iff `v = lt.var` for some literal `lt ∈ c`. -/
theorem mem_clauseVars_iff {n : Nat} (c : Clause n) (v : Fin n) :
    v ∈ clauseVars c ↔ ∃ lt ∈ c, lt.var = v := by
  simp only [clauseVars, mem_dedupLits, List.mem_map]

/-- Every literal `lt ∈ c` has `lt.var ∈ clauseVars c`. -/
theorem var_mem_clauseVars_of_mem {n : Nat} {c : Clause n} {lt : Lit n} (h : lt ∈ c) :
    lt.var ∈ clauseVars c :=
  (mem_clauseVars_iff c lt.var).mpr ⟨lt, h, rfl⟩

/-- Distinct-variable width `|Var(c)|` of clause `c`. -/
def clauseVarWidth {n : Nat} (c : Clause n) : Nat :=
  (clauseVars c).length

/-- Variable width never exceeds literal width: `clauseVarWidth c ≤ clauseWidth c`. -/
theorem clauseVarWidth_le_clauseWidth {n : Nat} (c : Clause n) :
    clauseVarWidth c ≤ clauseWidth c := by
  have hsub : ∀ v ∈ clauseVars c, v ∈ (dedupLits c).map Lit.var := by
    intro v hv
    obtain ⟨lt, hlt, rfl⟩ := (mem_clauseVars_iff c v).mp hv
    exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt, rfl⟩
  have hle := nodup_length_le_of_subset (clauseVars c) ((dedupLits c).map Lit.var)
    (clauseVars_nodup c) hsub
  simpa only [clauseVarWidth, clauseWidth, List.length_map] using hle

/-- Crucial non-tautological falsification bound: whenever partial assignment `ρ` falsifies
clause `c`, `c` cannot contain complementary literals on any variable, so `clauseWidth c ≤ assignCard ρ`. -/
theorem clauseWidth_le_assignCard_of_falsifiedBy {n : Nat} {c : Clause n} {ρ : PartialAssign n}
    (hf : c.falsifiedBy ρ = true) : clauseWidth c ≤ assignCard ρ := by
  have hall := (Clause.falsifiedBy_iff ρ c).mp hf
  have hinj : ∀ x ∈ dedupLits c, ∀ y ∈ dedupLits c, Lit.var x = Lit.var y → x = y := by
    intro x hx y hy hvar
    have hfx := hall x (mem_dedupLits.mp hx)
    have hfy := hall y (mem_dedupLits.mp hy)
    rw [hvar, hfy] at hfx
    have hsign : x.sign = y.sign := by
      have hnot : (!x.sign) = (!y.sign) := Option.some.inj hfx.symm
      cases hx_s : x.sign <;> cases hy_s : y.sign <;> simp_all
    cases x; cases y
    simp only [Lit.mk.injEq] at hvar hsign ⊢
    exact ⟨hvar, hsign⟩
  have hnd_map : ((dedupLits c).map Lit.var).Nodup :=
    (List.nodup_map_iff_inj_on (nodup_dedupLits c)).mpr hinj
  have hsub : ∀ v ∈ (dedupLits c).map Lit.var, v ∈ assignDom ρ := by
    intro v hv
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hv
    rw [mem_assignDom_iff, hall lt (mem_dedupLits.mp hlt)]
    rfl
  have hle := nodup_length_le_of_subset _ (assignDom ρ) hnd_map hsub
  simpa only [List.length_map, clauseWidth, assignCard] using hle

/-- If `c.Nodup` and `c.falsifiedBy ρ = true`, the raw list length `c.length` is bounded by `assignCard ρ`. -/
theorem clause_length_le_assignCard_of_nodup_falsifiedBy {n : Nat} {c : Clause n} {ρ : PartialAssign n}
    (hnd : c.Nodup) (hf : c.falsifiedBy ρ = true) : c.length ≤ assignCard ρ := by
  have hall := (Clause.falsifiedBy_iff ρ c).mp hf
  have hinj : ∀ x ∈ c, ∀ y ∈ c, Lit.var x = Lit.var y → x = y := by
    intro x hx y hy hvar
    have hfx := hall x hx
    have hfy := hall y hy
    rw [hvar, hfy] at hfx
    have hnot : (!x.sign) = (!y.sign) := Option.some.inj hfx.symm
    cases x with | mk vx sx =>
    cases y with | mk vy sy =>
    dsimp only at hvar hnot
    subst hvar
    cases sx <;> cases sy <;> first | rfl | cases hnot
  have hnd_map : (c.map Lit.var).Nodup := (List.nodup_map_iff_inj_on hnd).mpr hinj
  have hsub : ∀ v ∈ c.map Lit.var, v ∈ assignDom ρ := by
    intro v hv
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hv
    rw [mem_assignDom_iff, hall lt hlt]
    rfl
  have hle := nodup_length_le_of_subset _ (assignDom ρ) hnd_map hsub
  simpa only [List.length_map, assignCard] using hle

/-- Step-level narrow width-`k` predicate (Atserias–Dalmau 2008, Section 2.2): initial axiom
clauses from `F` are unrestricted, while derived `.weaken` and `.resolve` clauses have
`clauseWidth ≤ k`. -/
def isNarrowStep {n : Nat} (k : Nat) : DAGResStep n → Bool
  | .axiomClause _ => true
  | .weaken _ c => decide (clauseWidth c ≤ k)
  | .resolve _ _ _ c => decide (clauseWidth c ≤ k)

/-- Step-level narrow variable-width predicate (`clauseVarWidth ≤ k` on derived steps). -/
def isNarrowVarStep {n : Nat} (k : Nat) : DAGResStep n → Bool
  | .axiomClause _ => true
  | .weaken _ c => decide (clauseVarWidth c ≤ k)
  | .resolve _ _ _ c => decide (clauseVarWidth c ≤ k)

/-- Shifting premise indices via `shiftDAGStep` preserves `isNarrowStep k`. -/
@[simp] theorem shiftDAGStep_isNarrowStep {n : Nat} (off k : Nat) (s : DAGResStep n) :
    isNarrowStep k (shiftDAGStep off s) = isNarrowStep k s := by
  cases s <;> rfl

/-- Every `isNarrowStep k` step is also `isNarrowVarStep k`. -/
theorem isNarrowVarStep_of_isNarrowStep {n k : Nat} {s : DAGResStep n}
    (h : isNarrowStep k s = true) : isNarrowVarStep k s = true := by
  cases s with
  | axiomClause _ => rfl
  | weaken _ c =>
      exact decide_eq_true (Nat.le_trans (clauseVarWidth_le_clauseWidth c) (of_decide_eq_true h))
  | resolve _ _ _ c =>
      exact decide_eq_true (Nat.le_trans (clauseVarWidth_le_clauseWidth c) (of_decide_eq_true h))

/-- Derived-clause width contribution of a single `DAGResStep` (`0` on axioms, `clauseWidth` on
derived steps). -/
def stepDerivedWidth {n : Nat} : DAGResStep n → Nat
  | .axiomClause _ => 0
  | .weaken _ c => clauseWidth c
  | .resolve _ _ _ c => clauseWidth c

/-- Exact equivalence `isNarrowStep k s = true ↔ stepDerivedWidth s ≤ k`. -/
theorem isNarrowStep_iff_derivedWidth_le {n k : Nat} (s : DAGResStep n) :
    isNarrowStep k s = true ↔ stepDerivedWidth s ≤ k := by
  cases s with
  | axiomClause _ => exact Iff.intro (fun _ => Nat.zero_le k) (fun _ => rfl)
  | weaken _ _ => simp only [isNarrowStep, stepDerivedWidth, decide_eq_true_eq]
  | resolve _ _ _ _ => simp only [isNarrowStep, stepDerivedWidth, decide_eq_true_eq]

/-- Narrow width of a `DAGResProof`: maximum `clauseWidth` across all non-axiom steps (`0` if all
steps are axioms). -/
def narrowWidth {n : Nat} {F : CNF n} (π : DAGResProof F) : Nat :=
  π.steps.foldl (fun m s => max m (stepDerivedWidth s)) 0

/-- Exact characterization `narrowWidth π ≤ k ↔ π.steps.all (isNarrowStep k) = true`. -/
theorem narrowWidth_le_iff_all_isNarrowStep {n k : Nat} {F : CNF n} (π : DAGResProof F) :
    narrowWidth π ≤ k ↔ π.steps.all (isNarrowStep k) = true := by
  have hfold : ∀ (ss : List (DAGResStep n)) (init : Nat),
      ss.foldl (fun m s => max m (stepDerivedWidth s)) init ≤ k ↔
        init ≤ k ∧ ∀ s ∈ ss, stepDerivedWidth s ≤ k := by
    intro ss
    induction ss with
    | nil =>
        intro init
        exact Iff.intro
          (fun h => ⟨h, fun _ hs => nomatch hs⟩)
          (fun h => h.1)
    | cons d ds ih =>
        intro init
        dsimp only [List.foldl_cons]
        rw [ih (max init (stepDerivedWidth d)), Nat.max_le]
        constructor
        · rintro ⟨⟨hi, hd⟩, hds⟩
          refine ⟨hi, fun s hs => ?_⟩
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact hd
          · exact hds s hmem
        · rintro ⟨hi, hall⟩
          exact ⟨⟨hi, hall d List.mem_cons_self⟩, fun s hs => hall s (List.mem_cons_of_mem d hs)⟩
  dsimp only [narrowWidth]
  rw [hfold π.steps 0, List.all_eq_true]
  constructor
  · rintro ⟨_, hall⟩ s hs
    exact (isNarrowStep_iff_derivedWidth_le s).mpr (hall s hs)
  · intro hall
    exact ⟨Nat.zero_le k, fun s hs => (isNarrowStep_iff_derivedWidth_le s).mp (hall s hs)⟩

/-- Validity of a narrow width-`k` step list relative to `F` and prefix `prev`. -/
def narrowStepsValid {n : Nat} (F : CNF n) (k : Nat) (prev : List (Clause n))
    (steps : List (DAGResStep n)) : Bool :=
  dagStepsValid F prev steps && steps.all (isNarrowStep k)

/-- A **Narrow Width-`k` DAG Resolution Refutation (`NarrowDAGResProof F k`)** is a valid
`DAGResProof F` whose derived steps all have `clauseWidth ≤ k` (`narrowWidth π ≤ k`). -/
structure NarrowDAGResProof {n : Nat} (F : CNF n) (k : Nat) where
  proof : DAGResProof F
  narrow : narrowWidth proof ≤ k

/-- Existence of a narrow width-`≤ k` `DAGRes` refutation of `F`. -/
def HasNarrowWidthRefutation {n : Nat} (F : CNF n) (k : Nat) : Prop :=
  Nonempty (NarrowDAGResProof F k)

/-- Unfolding characterization: `HasNarrowWidthRefutation F k ↔ ∃ π : DAGResProof F, narrowWidth π ≤ k`. -/
theorem hasNarrowWidthRefutation_iff {n : Nat} (F : CNF n) (k : Nat) :
    HasNarrowWidthRefutation F k ↔ ∃ π : DAGResProof F, narrowWidth π ≤ k :=
  ⟨fun ⟨⟨π, hn⟩⟩ => ⟨π, hn⟩, fun ⟨π, hn⟩ => ⟨⟨π, hn⟩⟩⟩

/-- Narrow width is bounded above by standard proof width (`narrowWidth π ≤ π.width`). -/
theorem narrowWidth_le_width {n : Nat} {F : CNF n} (π : DAGResProof F) :
    narrowWidth π ≤ π.width := by
  rw [narrowWidth_le_iff_all_isNarrowStep, List.all_eq_true]
  intro s hs
  rw [isNarrowStep_iff_derivedWidth_le]
  have hw : clauseWidth s.clause ≤ π.width := clauseWidth_le_dagStepsWidth hs
  cases s with
  | axiomClause _ => exact Nat.zero_le _
  | weaken _ _ => exact hw
  | resolve _ _ _ _ => exact hw

private theorem axiomClause_mem_cnf_of_stepsValid {n : Nat} {F : CNF n} :
    ∀ {prev : List (Clause n)} {steps : List (DAGResStep n)},
      dagStepsValid F prev steps = true →
      ∀ c : Clause n, DAGResStep.axiomClause c ∈ steps → c ∈ F
  | _, [], _, _, hm => nomatch hm
  | prev, s :: ss, hv, c, hm => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact of_decide_eq_true hv.1
      · exact axiomClause_mem_cnf_of_stepsValid hv.2 c hrest

/-- Standard proof width is bounded by `max (narrowWidth π) (cnfWidth F)`. -/
theorem width_le_max_narrowWidth_cnfWidth {n : Nat} {F : CNF n} (π : DAGResProof F) :
    π.width ≤ max (narrowWidth π) (cnfWidth F) := by
  apply dagStepsWidth_le_of_all
  intro s hs
  have hall := List.all_eq_true.mp ((narrowWidth_le_iff_all_isNarrowStep π).mp (Nat.le_refl _)) s hs
  have hd := (isNarrowStep_iff_derivedWidth_le s).mp hall
  cases s with
  | axiomClause c =>
      have hc : c ∈ F := axiomClause_mem_cnf_of_stepsValid π.valid c hs
      exact Nat.le_trans (clauseWidth_le_cnfWidth hc) (Nat.le_max_right _ _)
  | weaken _ c =>
      exact Nat.le_trans hd (Nat.le_max_left _ _)
  | resolve _ _ _ c =>
      exact Nat.le_trans hd (Nat.le_max_left _ _)

/-- Exact bridge to standard `DAGResProof.width`: whenever every initial clause of `F` has
`clauseWidth ≤ k` (`cnfWidth F ≤ k`), narrow width-`≤ k` refutability coincides with standard
width-`≤ k` `DAGResProof` refutability. -/
theorem hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le {n k : Nat} {F : CNF n}
    (hk : cnfWidth F ≤ k) :
    HasNarrowWidthRefutation F k ↔ ∃ π : DAGResProof F, π.width ≤ k := by
  rw [hasNarrowWidthRefutation_iff]
  constructor
  · rintro ⟨π, hn⟩
    exact ⟨π, Nat.le_trans (width_le_max_narrowWidth_cnfWidth π) (Nat.max_le.mpr ⟨hn, hk⟩)⟩
  · rintro ⟨π, hw⟩
    exact ⟨π, Nat.le_trans (narrowWidth_le_width π) hw⟩

/-! ## Section 2: Soundness, Completeness, & Exact Atserias–Dalmau Width Duality -/

private theorem kConsistency_blocks_step {n k : Nat} {F : CNF n}
    (H : KConsistencyFamily F (k + 1))
    {prev : List (Clause n)}
    (hprev : ∀ c ∈ prev, ∀ {ρ : PartialAssign n}, H.mem ρ → c.falsifiedBy ρ = false)
    {s : DAGResStep n}
    (hvalid : s.isValid F prev = true)
    (hnarrow : isNarrowVarStep k s = true) :
    ∀ {ρ : PartialAssign n}, H.mem ρ → s.clause.falsifiedBy ρ = false := by
  intro ρ hρ
  cases s with
  | axiomClause c =>
      have hc : c ∈ F := of_decide_eq_true hvalid
      exact (locallyConsistent_iff F ρ).mp (H.locally_consistent hρ) c hc
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hvalid
      cases hget : prev[idx]? with
      | none => rw [hget] at hvalid; cases hvalid
      | some c₀ =>
          rw [hget, List.all_eq_true] at hvalid
          have hc₀_in : c₀ ∈ prev := List.mem_of_getElem? hget
          have hc₀_nf := hprev c₀ hc₀_in hρ
          cases hfc : Clause.falsifiedBy ρ c with
          | false => exact hfc
          | true =>
              have hfc₀ : Clause.falsifiedBy ρ c₀ = true := by
                rw [Clause.falsifiedBy_iff] at hfc ⊢
                intro lt hlt
                exact hfc lt (of_decide_eq_true (hvalid lt hlt))
              rw [hc₀_nf] at hfc₀; cases hfc₀
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hvalid
      cases hL : prev[iL]? with
      | none => rw [hL] at hvalid; cases hvalid
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hvalid; cases hvalid
          | some cR =>
              rw [hL, hR] at hvalid
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hvalid
              obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hvalid
              have hcL_in : cL ∈ prev := List.mem_of_getElem? hL
              have hcR_in : cR ∈ prev := List.mem_of_getElem? hR
              have hcw : clauseVarWidth c ≤ k := of_decide_eq_true hnarrow
              cases hfc : Clause.falsifiedBy ρ c with
              | false => exact hfc
              | true =>
                  exfalso
                  let ρ₀ := assignRestrict ρ (clauseVars c)
                  have hsub₀ : SubAssign ρ₀ ρ := assignRestrict_subAssign ρ (clauseVars c)
                  have hρ₀ : H.mem ρ₀ := H.downward_closed hρ hsub₀
                  have hcard₀ : assignCard ρ₀ ≤ k :=
                    Nat.le_trans (assignCard_assignRestrict_le ρ (clauseVars c)) hcw
                  have hfc₀ : Clause.falsifiedBy ρ₀ c = true :=
                    falsifiedBy_assignRestrict_of_vars_sub
                      (fun _ hlt => var_mem_clauseVars_of_mem hlt) hfc
                  have hf_cL_of : ∀ {σ : PartialAssign n},
                      Clause.falsifiedBy σ c = true → σ v = some false →
                      Clause.falsifiedBy σ cL = true := by
                    intro σ hσ hσv
                    rw [Clause.falsifiedBy_iff] at hσ ⊢
                    intro lt hlt
                    rcases hsubL lt hlt with rfl | hlt_c
                    · exact hσv
                    · exact hσ lt hlt_c
                  have hf_cR_of : ∀ {σ : PartialAssign n},
                      Clause.falsifiedBy σ c = true → σ v = some true →
                      Clause.falsifiedBy σ cR = true := by
                    intro σ hσ hσv
                    rw [Clause.falsifiedBy_iff] at hσ ⊢
                    intro lt hlt
                    rcases hsubR lt hlt with rfl | hlt_c
                    · exact hσv
                    · exact hσ lt hlt_c
                  cases hrv : ρ₀ v with
                  | some val =>
                      cases val with
                      | false =>
                          have hfL := hf_cL_of hfc₀ hrv
                          rw [hprev cL hcL_in hρ₀] at hfL; cases hfL
                      | true =>
                          have hfR := hf_cR_of hfc₀ hrv
                          rw [hprev cR hcR_in hρ₀] at hfR; cases hfR
                  | none =>
                      obtain ⟨b, hρ₁⟩ := H.forth v hρ₀ (Nat.succ_le_succ hcard₀)
                      have hfc₁ : Clause.falsifiedBy (assignSet ρ₀ v b) c = true :=
                        Clause.falsifiedBy_of_sub (subAssign_assignSet_of_none hrv b) hfc₀
                      cases b with
                      | false =>
                          have hfL := hf_cL_of hfc₁ (assignSet_self ρ₀ v false)
                          rw [hprev cL hcL_in hρ₁] at hfL; cases hfL
                      | true =>
                          have hfR := hf_cR_of hfc₁ (assignSet_self ρ₀ v true)
                          rw [hprev cR hcR_in hρ₁] at hfR; cases hfR

private theorem kConsistency_blocks_steps {n k : Nat} {F : CNF n}
    (H : KConsistencyFamily F (k + 1)) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)),
      (∀ c ∈ prev, ∀ {ρ : PartialAssign n}, H.mem ρ → c.falsifiedBy ρ = false) →
      dagStepsValid F prev steps = true →
      steps.all (isNarrowVarStep k) = true →
      ∀ s ∈ steps, ∀ {ρ : PartialAssign n}, H.mem ρ → s.clause.falsifiedBy ρ = false
  | [], _, _, _, _, _, hs, _, _ => nomatch hs
  | s :: ss, prev, hprev, hv, hn, t, ht, ρ, hρ => by
      simp only [dagStepsValid, List.all_cons, Bool.and_eq_true] at hv hn
      have hs_nf : ∀ {σ : PartialAssign n}, H.mem σ → s.clause.falsifiedBy σ = false :=
        kConsistency_blocks_step H hprev hv.1 hn.1
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact hs_nf hρ
      · refine kConsistency_blocks_steps H ss (prev ++ [s.clause]) ?_ hv.2 hn.2 t hmem hρ
        intro c hc σ hσ
        rcases List.mem_append.mp hc with hcp | hcs
        · exact hprev c hcp hσ
        · obtain rfl := List.mem_singleton.mp hcs
          exact hs_nf hσ

/-- **Atserias–Dalmau Soundness (`kConsistencyFamily_blocks_narrow_var_refutation`):**
If `H : KConsistencyFamily F (k + 1)` exists, no `DAGResProof F` can have every derived step
of variable-width `≤ k`. -/
theorem kConsistencyFamily_blocks_narrow_var_refutation {n k : Nat} {F : CNF n}
    (H : KConsistencyFamily F (k + 1)) (π : DAGResProof F)
    (hn : π.steps.all (isNarrowVarStep k) = true) : False := by
  have hlast_mem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
  have hnf := kConsistency_blocks_steps H π.steps []
    (fun _ hc => nomatch hc) π.valid hn
    (π.steps.getLast π.nonempty) hlast_mem H.emptyAssign_mem
  rw [π.last_nil] at hnf
  cases hnf

/-- **Atserias–Dalmau Soundness (`kConsistencyFamily_blocks_narrow_refutation`):**
A `(k + 1)`-consistency family `H : KConsistencyFamily F (k + 1)` blocks every narrow
width-`≤ k` `DAGRes` refutation (`¬ HasNarrowWidthRefutation F k`). -/
theorem kConsistencyFamily_blocks_narrow_refutation {n k : Nat} {F : CNF n}
    (H : KConsistencyFamily F (k + 1)) : ¬ HasNarrowWidthRefutation F k := by
  rintro ⟨⟨π, hn⟩⟩
  have hall := List.all_eq_true.mp ((narrowWidth_le_iff_all_isNarrowStep π).mp hn)
  have hvar : π.steps.all (isNarrowVarStep k) = true :=
    List.all_eq_true.mpr fun s hs => isNarrowVarStep_of_isNarrowStep (hall s hs)
  exact kConsistencyFamily_blocks_narrow_var_refutation H π hvar

/-- Standard-width corollary (`kConsistencyFamily_blocks_width_k_refutation`): a
`(k + 1)`-consistency family blocks every `DAGResProof F` with `π.width ≤ k`. -/
theorem kConsistencyFamily_blocks_width_k_refutation {n k : Nat} {F : CNF n}
    (H : KConsistencyFamily F (k + 1)) (π : DAGResProof F) (hw : π.width ≤ k) : False :=
  kConsistencyFamily_blocks_narrow_refutation H ⟨⟨π, Nat.le_trans (narrowWidth_le_width π) hw⟩⟩

/-- Canonical deduplicated resolvent of `cL` (containing `⟨x, true⟩`) and `cR`
(containing `⟨x, false⟩`) on pivot variable `x : Fin n`. -/
def canonResolvent {n : Nat} (x : Fin n) (cL cR : Clause n) : Clause n :=
  dedupLits
    ((cL.filter fun lt => decide (lt ≠ ⟨x, true⟩)) ++
     (cR.filter fun lt => decide (lt ≠ ⟨x, false⟩)))

/-- Predicate `NarrowDerivableClause F k c`: clause `c` is derivable from `F` by a non-empty
valid `DAGResStep` sequence whose non-axiom steps all have `clauseWidth ≤ k`. -/
def NarrowDerivableClause {n : Nat} (F : CNF n) (k : Nat) (c : Clause n) : Prop :=
  ∃ (steps : List (DAGResStep n)) (hne : steps ≠ []),
    narrowStepsValid F k [] steps = true ∧ (steps.getLast hne).clause = c

private theorem narrowDerivable_axiom {n k : Nat} {F : CNF n} {c : Clause n} (hc : c ∈ F) :
    NarrowDerivableClause F k c := by
  refine ⟨[.axiomClause c], List.cons_ne_nil _ _, ?_, rfl⟩
  simp only [narrowStepsValid, dagStepsValid, DAGResStep.isValid, hc, decide_true,
    List.all_cons, List.all_nil, isNarrowStep, Bool.and_self]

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
        List.singleton_append, Bool.and_assoc]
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

private theorem narrowDerivable_resolve {n k : Nat} {F : CNF n} {x : Fin n} {cL cR : Clause n}
    (hdL : NarrowDerivableClause F k cL)
    (hdR : NarrowDerivableClause F k cR)
    (hxL : ⟨x, true⟩ ∈ cL)
    (hxR : ⟨x, false⟩ ∈ cR)
    (hw : clauseWidth (canonResolvent x cL cR) ≤ k) :
    NarrowDerivableClause F k (canonResolvent x cL cR) := by
  obtain ⟨sL, hneL, hvL, hlastL⟩ := hdL
  obtain ⟨sR, hneR, hvR, hlastR⟩ := hdR
  simp only [narrowStepsValid, Bool.and_eq_true] at hvL hvR
  let R := canonResolvent x cL cR
  let iL := sL.length - 1
  let iR := sL.length + (sR.length - 1)
  let sR_sh := sR.map (shiftDAGStep sL.length)
  let stepRes : DAGResStep n := .resolve x iL iR R
  let steps := sL ++ sR_sh ++ [stepRes]
  have hne : steps ≠ [] := by
    dsimp only [steps]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨steps, hne, ?_, ?_⟩
  · simp only [narrowStepsValid, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [dagStepsValid_append_local, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [dagStepsValid_append_local, Bool.and_eq_true]
        refine ⟨hvL.1, ?_⟩
        rw [List.nil_append]
        have hsh := dagStepsValid_shift_local (sL.map DAGResStep.clause) sR (prev := []) hvR.1
        rw [List.append_nil, List.length_map] at hsh
        exact hsh
      · dsimp only [dagStepsValid]
        rw [Bool.and_true, List.nil_append]
        let prev := (sL ++ sR_sh).map DAGResStep.clause
        change stepRes.isValid F prev = true
        have hposL : 0 < sL.length := List.length_pos_of_ne_nil hneL
        have hposR : 0 < sR.length := List.length_pos_of_ne_nil hneR
        have hiL_lt : iL < sL.length := Nat.sub_lt hposL Nat.one_pos
        have hiR_sub : sR.length - 1 < sR.length := Nat.sub_lt hposR Nat.one_pos
        have hgetL : prev[iL]? = some cL := by
          dsimp only [prev]
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hiL_lt),
            List.getElem?_map, List.getElem?_eq_getElem hiL_lt, Option.map_some]
          rw [← List.getLast_eq_getElem hneL, hlastL]
        have hgetR : prev[iR]? = some cR := by
          dsimp only [prev, iR, sR_sh]
          rw [List.map_append,
            List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right _ _),
            List.length_map, Nat.add_sub_cancel_left, List.map_map, List.getElem?_map,
            List.getElem?_eq_getElem hiR_sub, Option.map_some, Function.comp_apply,
            shiftDAGStep_clause, ← List.getLast_eq_getElem hneR, hlastR]
        dsimp only [stepRes, DAGResStep.isValid]
        rw [hgetL, hgetR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨hxL, hxR⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
        · by_cases heq : lt = ⟨x, true⟩
          · exact Or.inl heq
          · refine Or.inr (mem_dedupLits.mpr (List.mem_append_left _ ?_))
            exact List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
        · by_cases heq : lt = ⟨x, false⟩
          · exact Or.inl heq
          · refine Or.inr (mem_dedupLits.mpr (List.mem_append_right _ ?_))
            exact List.mem_filter.mpr ⟨hlt, decide_eq_true heq⟩
    · rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨hvL.2, ?_⟩, ?_⟩
      · rw [List.all_map]
        refine List.all_eq_true.mpr fun s hs => ?_
        rw [Function.comp_apply, shiftDAGStep_isNarrowStep]
        exact List.all_eq_true.mp hvR.2 s hs
      · simp only [List.all_cons, List.all_nil, Bool.and_true, stepRes,
          isNarrowStep, decide_eq_true_eq]
        exact hw
  · dsimp only [steps]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl

/-- **Atserias–Dalmau Completeness (`completenessKConsistencyFamily`):**
Whenever `F` admits no narrow width-`≤ k` `DAGRes` refutation (`¬ HasNarrowWidthRefutation F k`),
the family of partial assignments of cardinality `≤ k + 1` falsifying no `NarrowDerivableClause F k`
is a valid `KConsistencyFamily F (k + 1)`. -/
def completenessKConsistencyFamily {n k : Nat} (F : CNF n)
    (hno : ¬ HasNarrowWidthRefutation F k) : KConsistencyFamily F (k + 1) where
  mem ρ := assignCard ρ ≤ k + 1 ∧ ∀ c : Clause n, NarrowDerivableClause F k c → c.falsifiedBy ρ = false
  witness := emptyAssign n
  witness_mem := by
    refine ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _, fun c ⟨steps, hne, hv, hlast⟩ => ?_⟩
    cases hf : c.falsifiedBy (emptyAssign n) with
    | false => rfl
    | true =>
        exfalso
        have hnil : c = [] := (Clause.falsifiedBy_emptyAssign_iff c).mp hf
        simp only [narrowStepsValid, Bool.and_eq_true] at hv
        let π : DAGResProof F :=
          { steps := steps
            valid := hv.1
            nonempty := hne
            last_nil := hlast.trans hnil }
        exact hno ⟨⟨π, (narrowWidth_le_iff_all_isNarrowStep π).mpr hv.2⟩⟩
  card_le h := h.1
  locally_consistent := by
    rintro ρ ⟨_, hno_f⟩
    rw [locallyConsistent_iff]
    exact fun c hc => hno_f c (narrowDerivable_axiom hc)
  downward_closed := by
    rintro ρ' ρ ⟨hcard, hno_f⟩ hsub
    refine ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard, fun c hd => ?_⟩
    cases hf' : c.falsifiedBy ρ' with
    | false => rfl
    | true =>
        have hf := Clause.falsifiedBy_of_sub hsub hf'
        rw [hno_f c hd] at hf; cases hf
  forth := by
    rintro ρ x ⟨hcard_le, hno_f⟩ hcard_lt
    have hk : assignCard ρ ≤ k := Nat.le_of_succ_le_succ hcard_lt
    cases hrx : ρ x with
    | some b =>
        refine ⟨b, ?_⟩
        rw [assignSet_eq_self_of_some hrx]
        exact ⟨hcard_le, hno_f⟩
    | none =>
        -- Check whether `assignSet ρ x false` or `assignSet ρ x true` is blocked; we argue
        -- constructively by testing if `assignSet ρ x false` satisfies `mem` via Classical.em?
        -- WAIT: `mem` is `Prop`! Can we prove `∃ b : Bool, mem (assignSet ρ x b)`?
        by_cases hF_ok : ∀ c : Clause n, NarrowDerivableClause F k c →
            c.falsifiedBy (assignSet ρ x false) = false
        · exact ⟨false, Nat.le_trans (assignCard_assignSet_le ρ x false) hcard_lt, hF_ok⟩
        · refine ⟨true, Nat.le_trans (assignCard_assignSet_le ρ x true) hcard_lt, ?_⟩
          intro cT hdT
          cases hfT : cT.falsifiedBy (assignSet ρ x true) with
          | false => rfl
          | true =>
              exfalso
              apply hF_ok
              intro cF hdF
              cases hfF : cF.falsifiedBy (assignSet ρ x false) with
              | false => rfl
              | true =>
                  exfalso
                  -- `cF` is falsified by `assignSet ρ x false`, so `⟨x, true⟩ ∈ cF` (else `ρ` falsifies `cF`)
                  have hx_in_cF : ⟨x, true⟩ ∈ cF := by
                    by_cases hmem : (⟨x, true⟩ : Lit n) ∈ cF
                    · exact hmem
                    · exfalso
                      have hf_ρ : cF.falsifiedBy ρ = true := by
                        rw [Clause.falsifiedBy_iff] at hfF ⊢
                        intro lt hlt
                        have hlt_f := hfF lt hlt
                        by_cases hvx : lt.var = x
                        · exfalso
                          cases lt with
                          | mk lv ls =>
                              dsimp only at hvx hlt_f
                              subst hvx
                              rw [assignSet_self] at hlt_f
                              cases ls
                              · cases hlt_f
                              · exact hmem hlt
                        · rwa [assignSet_ne ρ hvx] at hlt_f
                      rw [hno_f cF hdF] at hf_ρ; cases hf_ρ
                  -- Symmetrically, `cT` is falsified by `assignSet ρ x true`, so `⟨x, false⟩ ∈ cT`
                  have hx_in_cT : ⟨x, false⟩ ∈ cT := by
                    by_cases hmem : (⟨x, false⟩ : Lit n) ∈ cT
                    · exact hmem
                    · exfalso
                      have hf_ρ : cT.falsifiedBy ρ = true := by
                        rw [Clause.falsifiedBy_iff] at hfT ⊢
                        intro lt hlt
                        have hlt_t := hfT lt hlt
                        by_cases hvx : lt.var = x
                        · exfalso
                          cases lt with
                          | mk lv ls =>
                              dsimp only at hvx hlt_t
                              subst hvx
                              rw [assignSet_self] at hlt_t
                              cases ls
                              · exact hmem hlt
                              · cases hlt_t
                        · rwa [assignSet_ne ρ hvx] at hlt_t
                      rw [hno_f cT hdT] at hf_ρ; cases hf_ρ
                  -- Form canonical resolvent `R := canonResolvent x cF cT`
                  let R := canonResolvent x cF cT
                  have hfR : R.falsifiedBy ρ = true := by
                    rw [Clause.falsifiedBy_iff]
                    intro lt hlt
                    dsimp only [R, canonResolvent] at hlt
                    rcases List.mem_append.mp (mem_dedupLits.mp hlt) with hL | hR
                    · obtain ⟨hlt_F, hne_x⟩ := List.mem_filter.mp hL
                      have hne_x' : lt ≠ ⟨x, true⟩ := of_decide_eq_true hne_x
                      have hlt_f := (Clause.falsifiedBy_iff _ cF).mp hfF lt hlt_F
                      by_cases hvx : lt.var = x
                      · exfalso
                        rw [hvx, assignSet_self] at hlt_f
                        have := Option.some.inj hlt_f
                        apply hne_x'
                        cases lt; dsimp only at hvx this
                        subst hvx
                        cases ‹Bool› <;> first | rfl | cases this
                      · rwa [assignSet_ne ρ hvx] at hlt_f
                    · obtain ⟨hlt_T, hne_x⟩ := List.mem_filter.mp hR
                      have hne_x' : lt ≠ ⟨x, false⟩ := of_decide_eq_true hne_x
                      have hlt_t := (Clause.falsifiedBy_iff _ cT).mp hfT lt hlt_T
                      by_cases hvx : lt.var = x
                      · exfalso
                        rw [hvx, assignSet_self] at hlt_t
                        have := Option.some.inj hlt_t
                        apply hne_x'
                        cases lt; dsimp only at hvx this
                        subst hvx
                        cases ‹Bool› <;> first | rfl | cases this
                      · rwa [assignSet_ne ρ hvx] at hlt_t
                  have hwR : clauseWidth R ≤ k :=
                    Nat.le_trans (clauseWidth_le_assignCard_of_falsifiedBy hfR) hk
                  have hdR : NarrowDerivableClause F k R :=
                    narrowDerivable_resolve hdF hdT hx_in_cF hx_in_cT hwR
                  rw [hno_f R hdR] at hfR; cases hfR

/-- **Atserias–Dalmau Completeness (`no_width_k_refutation_implies_kConsistencyFamily`):**
If `F` has no narrow width-`≤ k` `DAGRes` refutation, `KConsistencyFamily F (k + 1)` is non-empty. -/
theorem no_width_k_refutation_implies_kConsistencyFamily {n k : Nat} {F : CNF n}
    (hno : ¬ HasNarrowWidthRefutation F k) : Nonempty (KConsistencyFamily F (k + 1)) :=
  ⟨completenessKConsistencyFamily F hno⟩

/-- **The Atserias–Dalmau Theorem (*JCSS* 2008, Theorem 2 — `atserias_dalmau_width_duality`):**
For every `F : CNF n` and every `k : Nat`, narrow width-`≤ k` `DAGRes` refutability is
equivalent to Spoiler winning the existential `(k + 1)`-pebble game and to emptiness of
`KConsistencyFamily F (k + 1)`. -/
theorem atserias_dalmau_width_duality {n : Nat} (F : CNF n) (k : Nat) :
    (HasNarrowWidthRefutation F k ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
    (HasNarrowWidthRefutation F k ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
    (¬ HasNarrowWidthRefutation F k ↔ Nonempty (KConsistencyFamily F (k + 1))) := by
  have hgame := (spoiler_wins_pebble_game_duality F k).1
  have hemp : HasNarrowWidthRefutation F k ↔ IsEmpty (KConsistencyFamily F (k + 1)) := by
    constructor
    · intro href
      exact ⟨fun H => kConsistencyFamily_blocks_narrow_refutation H href⟩
    · intro hisEmpty
      by_cases href : HasNarrowWidthRefutation F k
      · exact href
      · exfalso
        exact hisEmpty.false (completenessKConsistencyFamily F href)
  refine ⟨hemp.trans hgame.symm, hemp, ?_⟩
  constructor
  · exact no_width_k_refutation_implies_kConsistencyFamily
  · rintro ⟨H⟩
    exact kConsistencyFamily_blocks_narrow_refutation H

/-- Standard-width specialization (`atserias_dalmau_standard_width_duality`): whenever every
initial clause of `F` has `clauseWidth ≤ k` (`cnfWidth F ≤ k`), standard width-`≤ k`
`DAGResProof` refutability is equivalent to `SpoilerWinsPebbleGame F (k + 1)` and to
`IsEmpty (KConsistencyFamily F (k + 1))`. -/
theorem atserias_dalmau_standard_width_duality {n k : Nat} {F : CNF n} (hk : cnfWidth F ≤ k) :
    ((∃ π : DAGResProof F, π.width ≤ k) ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
    ((∃ π : DAGResProof F, π.width ≤ k) ↔ IsEmpty (KConsistencyFamily F (k + 1))) := by
  have hbr := (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hk).symm
  obtain ⟨h1, h2, _⟩ := atserias_dalmau_width_duality F k
  exact ⟨hbr.trans h1, hbr.trans h2⟩

/-! ## Section 3: Sherali–Adams Level-`(k + 1)` Pseudo-Expectation Bridge & `Res(⊕)` Separation -/

/-- Predicate `CNF.ClauseNodup F`: every initial clause `c ∈ F` contains no duplicate literals. -/
def CNF.ClauseNodup {n : Nat} (F : CNF n) : Prop :=
  ∀ c ∈ F, c.Nodup

/-- Canonical literal list encoding all assigned variables `(v ↦ b)` of `ρ : PartialAssign n`. -/
def partAssignLits {n : Nat} (ρ : PartialAssign n) : List (Lit n) :=
  (assignDom ρ).filterMap fun v => (ρ v).map fun b => ⟨v, b⟩

/-- Literal-conjunction junta `∏_{v ∈ Dom(ρ)} [x_v = ρ(v)]` associated with `ρ : PartialAssign n`. -/
def partAssignJunta {n : Nat} (ρ : PartialAssign n) : JuntaTerm n :=
  ⟨partAssignLits ρ⟩

/-- Exact literal membership characterization of `partAssignJunta ρ`. -/
theorem mem_partAssignJunta_iff {n : Nat} (ρ : PartialAssign n) (lt : Lit n) :
    lt ∈ (partAssignJunta ρ).lits ↔ ρ lt.var = some lt.sign := by
  dsimp only [partAssignJunta, partAssignLits]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hmap⟩
    cases hrv : ρ v with
    | none => rw [hrv] at hmap; cases hmap
    | some b =>
        rw [hrv, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact hrv
  · intro hrv
    refine ⟨lt.var, ?_, ?_⟩
    · rw [mem_assignDom_iff, hrv]; rfl
    · rw [hrv, Option.map_some]

/-- `partAssignJunta (emptyAssign n)` is `JuntaTerm.one n`. -/
@[simp] theorem partAssignJunta_emptyAssign (n : Nat) :
    partAssignJunta (emptyAssign n) = JuntaTerm.one n := by
  simp only [partAssignJunta, partAssignLits, assignDom_emptyAssign, List.filterMap_nil]
  rfl

/-- Degree bound `(partAssignJunta ρ).deg ≤ assignCard ρ`. -/
theorem partAssignJunta_deg_le {n : Nat} (ρ : PartialAssign n) :
    (partAssignJunta ρ).deg ≤ assignCard ρ := by
  have h1 : (dedupLits (partAssignLits ρ)).length ≤ (partAssignLits ρ).length :=
    length_dedupLits_le _
  have h2 : (partAssignLits ρ).length ≤ (assignDom ρ).length :=
    List.length_filterMap_le _ _
  exact Nat.le_trans h1 h2

private theorem partAssignJunta_assignSet_equiv {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (hnone : ρ v = none) (b : Bool) :
    (partAssignJunta (assignSet ρ v b)).toMLPoly.Equiv
      ((partAssignJunta ρ).toMLPoly.mul (litPoly ⟨v, b⟩)) := by
  have hmem : ∀ lt : Lit n,
      lt ∈ (partAssignJunta (assignSet ρ v b)).lits ↔
        lt ∈ ((partAssignJunta ρ).mul (JuntaTerm.ofLit ⟨v, b⟩)).lits := by
    intro lt
    rw [mem_partAssignJunta_iff]
    dsimp only [JuntaTerm.mul, JuntaTerm.ofLit]
    rw [List.mem_append, List.mem_singleton, mem_partAssignJunta_iff]
    by_cases hv : lt.var = v
    · constructor
      · intro hs
        rw [hv, assignSet_self] at hs
        have hb : lt.sign = b := (Option.some.inj hs).symm
        cases lt; subst hv hb; exact Or.inr rfl
      · rintro (hρ | rfl)
        · rw [hv, hnone] at hρ; cases hρ
        · exact assignSet_self ρ v b
    · rw [assignSet_ne ρ hv]
      exact ⟨Or.inl, fun h => h.elim id fun heq => False.elim (hv (congrArg Lit.var heq))⟩
  exact (JuntaTerm.toMLPoly_equiv_of_mem_iff hmem).trans
    ((JuntaTerm.toMLPoly_mul_equiv _ _).trans
      (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv ⟨v, b⟩)))

/-- Partition-of-unity splitting identity on an unassigned variable `ρ v = none`:
`partAssignJunta (assignSet ρ v false) + partAssignJunta (assignSet ρ v true) ≡ partAssignJunta ρ`. -/
theorem partAssignJunta_split_equiv {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (hnone : ρ v = none) :
    ((partAssignJunta (assignSet ρ v false)).toMLPoly.add
      (partAssignJunta (assignSet ρ v true)).toMLPoly).Equiv
      (partAssignJunta ρ).toMLPoly := by
  have hF := partAssignJunta_assignSet_equiv hnone false
  have hT := partAssignJunta_assignSet_equiv hnone true
  have hsum : (((partAssignJunta ρ).toMLPoly.mul (litPoly ⟨v, false⟩)).add
      ((partAssignJunta ρ).toMLPoly.mul (litPoly ⟨v, true⟩))).Equiv
      ((partAssignJunta ρ).toMLPoly.mul ((litPoly ⟨v, false⟩).add (litPoly ⟨v, true⟩))) :=
    (MLPoly.mul_add_equiv _ _ _).symm
  have h1 : ((litPoly ⟨v, false⟩).add (litPoly ⟨v, true⟩)).Equiv (MLPoly.one n) :=
    litPoly_add_negLit_equiv ⟨v, false⟩
  exact (MLPoly.equiv_add hF hT).trans
    (hsum.trans ((MLPoly.equiv_mul (MLPoly.Equiv.refl _) h1).trans (MLPoly.mul_one_equiv _)))

private def assignErase {n : Nat} (ρ : PartialAssign n) (v : Fin n) : PartialAssign n :=
  fun u => if u = v then none else ρ u

private theorem assignErase_card_lt {n : Nat} {ρ : PartialAssign n} {v : Fin n} {b : Bool}
    (hv : ρ v = some b) :
    assignCard (assignErase ρ v) + 1 = assignCard ρ := by
  have hnone : assignErase ρ v v = none := by simp only [assignErase, ↓reduceIte]
  have hset : assignSet (assignErase ρ v) v b = ρ := by
    funext u
    by_cases huv : u = v
    · subst huv; simp only [assignSet_self, hv]
    · simp only [assignSet_ne _ huv, assignErase, huv, ↓reduceIte]
  have hc := assignCard_assignSet_of_none hnone b
  rw [hset] at hc
  exact hc.symm

private theorem pseudoExp_mono_subAssign_aux {n d : Nat} {F : CNF n}
    (E : SAPseudoExpectation d F) :
    ∀ (diff : Nat) {ρ' ρ : PartialAssign n},
      SubAssign ρ' ρ →
      assignCard ρ ≤ d →
      assignCard ρ - assignCard ρ' ≤ diff →
      E.eval (partAssignJunta ρ).toMLPoly ≤ E.eval (partAssignJunta ρ').toMLPoly
  | 0, ρ', ρ, hsub, _, hdiff => by
      have hcard_le : assignCard ρ ≤ assignCard ρ' := by omega
      have hsub_rev : SubAssign ρ ρ' := by
        intro v b hv
        cases h' : ρ' v with
        | some b' =>
            have hb' := hsub v b' h'
            rw [hv] at hb'
            exact hb'.symm
        | none =>
            exfalso
            have hv_in : v ∈ assignDom ρ := by rw [mem_assignDom_iff, hv]; rfl
            have hv_nin : v ∉ assignDom ρ' := by rw [mem_assignDom_iff, h']; decide
            -- `assignDom ρ'` is a subset of `assignDom ρ \ {v}`
            have hsub_strict : ∀ u ∈ v :: assignDom ρ', u ∈ assignDom ρ := by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hmem
              · exact hv_in
              · exact assignDom_subset_of_subAssign hsub u hmem
            have hnd : (v :: assignDom ρ').Nodup :=
              List.nodup_cons.mpr ⟨hv_nin, assignDom_nodup ρ'⟩
            have hlt := nodup_length_le_of_subset _ _ hnd hsub_strict
            simp only [List.length_cons, assignCard] at hlt hcard_le
            omega
      rw [SubAssign.antisymm hsub hsub_rev]
  | diff + 1, ρ', ρ, hsub, hcard, hdiff => by
      cases hfind : (assignDom ρ).find? (fun v => !(ρ' v).isSome) with
      | none =>
          have hsub_rev : SubAssign ρ ρ' := by
            intro v b hv
            have hv_in : v ∈ assignDom ρ := by rw [mem_assignDom_iff, hv]; rfl
            have hnf := List.find?_eq_none.mp hfind v hv_in
            cases h' : ρ' v with
            | none => simp [h'] at hnf
            | some b' =>
                have hb' := hsub v b' h'
                rw [hv] at hb'
                exact hb'.symm
          rw [SubAssign.antisymm hsub hsub_rev]
      | some v =>
          have hv_in : v ∈ assignDom ρ := List.mem_of_find?_eq_some hfind
          have hv_pred := List.find?_some hfind
          have hv_none' : ρ' v = none := by
            cases h' : ρ' v with
            | none => rfl
            | some _ => simp [h'] at hv_pred
          have hv_some : (ρ v).isSome = true := (mem_assignDom_iff ρ v).mp hv_in
          cases hrv : ρ v with
          | none => rw [hrv] at hv_some; cases hv_some
          | some b₀ =>
              let ρ₀ := assignErase ρ v
              have hnone₀ : ρ₀ v = none := by simp only [ρ₀, assignErase, ↓reduceIte]
              have hset₀ : assignSet ρ₀ v b₀ = ρ := by
                funext u
                by_cases huv : u = v
                · subst huv; simp only [assignSet_self, hrv]
                · simp only [assignSet_ne _ huv, ρ₀, assignErase, huv, ↓reduceIte]
              have hcard₀_eq : assignCard ρ₀ + 1 = assignCard ρ := assignErase_card_lt hrv
              have hsub₀ : SubAssign ρ' ρ₀ := by
                intro u b hu
                dsimp only [ρ₀, assignErase]
                by_cases huv : u = v
                · subst huv; rw [hv_none'] at hu; cases hu
                · simp only [huv, ↓reduceIte]; exact hsub u b hu
              have hcard_ge' : assignCard ρ' ≤ assignCard ρ₀ := assignCard_mono_of_subAssign hsub₀
              have hdiff₀ : assignCard ρ₀ - assignCard ρ' ≤ diff := by omega
              have hcard₀_le : assignCard ρ₀ ≤ d := by omega
              have ih := pseudoExp_mono_subAssign_aux E diff hsub₀ hcard₀_le hdiff₀
              have hsplit := evalLinear_eq_of_equiv E.mono (partAssignJunta_split_equiv hnone₀)
              rw [evalLinear_add] at hsplit
              change E.eval (partAssignJunta (assignSet ρ₀ v false)).toMLPoly +
                  E.eval (partAssignJunta (assignSet ρ₀ v true)).toMLPoly =
                  E.eval (partAssignJunta ρ₀).toMLPoly at hsplit
              have hstep : E.eval (partAssignJunta ρ).toMLPoly ≤
                  E.eval (partAssignJunta ρ₀).toMLPoly := by
                rw [← hset₀]
                cases b₀ with
                | false =>
                    have hdegT : (partAssignJunta (assignSet ρ₀ v true)).deg ≤ d := by
                      have h1 := partAssignJunta_deg_le (assignSet ρ₀ v true)
                      have h2 := assignCard_assignSet_le ρ₀ v true
                      omega
                    have hnnT : 0 ≤ E.eval (partAssignJunta (assignSet ρ₀ v true)).toMLPoly :=
                      E.junta_nonneg _ hdegT
                    linarith
                | true =>
                    have hdegF : (partAssignJunta (assignSet ρ₀ v false)).deg ≤ d := by
                      have h1 := partAssignJunta_deg_le (assignSet ρ₀ v false)
                      have h2 := assignCard_assignSet_le ρ₀ v false
                      omega
                    have hnnF : 0 ≤ E.eval (partAssignJunta (assignSet ρ₀ v false)).toMLPoly :=
                      E.junta_nonneg _ hdegF
                    linarith
              exact le_trans hstep ih

/-- Anti-monotonicity of `E.eval (partAssignJunta ρ).toMLPoly` under `SubAssign ρ' ρ`
whenever `assignCard ρ ≤ d`. -/
theorem pseudoExp_partAssignJunta_mono {n d : Nat} {F : CNF n}
    (E : SAPseudoExpectation d F) {ρ' ρ : PartialAssign n}
    (hsub : SubAssign ρ' ρ) (hcard : assignCard ρ ≤ d) :
    E.eval (partAssignJunta ρ).toMLPoly ≤ E.eval (partAssignJunta ρ').toMLPoly :=
  pseudoExp_mono_subAssign_aux E (assignCard ρ - assignCard ρ') hsub hcard (Nat.le_refl _)

private theorem evalLinear_neg_eq {n : Nat} (μ : Monomial n → ℚ) (p : MLPoly n) :
    evalLinear μ p.neg = -evalLinear μ p := by
  dsimp only [MLPoly.neg]
  rw [evalLinear_scale]
  ring

private theorem junta_sub_partAssign_le {n d : Nat} {F : CNF n}
    (E : SAPseudoExpectation d F) {J : JuntaTerm n} {ρ : PartialAssign n}
    (hcard : assignCard ρ ≤ d)
    (hsub_lits : ∀ lt ∈ J.lits, lt ∈ (partAssignJunta ρ).lits) :
    E.eval (partAssignJunta ρ).toMLPoly ≤ E.eval J.toMLPoly := by
  let S := J.lits.map Lit.var
  let ρ_J := assignRestrict ρ S
  have hsub_assign : SubAssign ρ_J ρ := assignRestrict_subAssign ρ S
  have hmono := pseudoExp_partAssignJunta_mono E hsub_assign hcard
  have heq_junta : J.toMLPoly.Equiv (partAssignJunta ρ_J).toMLPoly := by
    refine JuntaTerm.toMLPoly_equiv_of_mem_iff fun lt => ?_
    rw [mem_partAssignJunta_iff]
    dsimp only [ρ_J]
    constructor
    · intro hlt
      have hρ := (mem_partAssignJunta_iff ρ lt).mp (hsub_lits lt hlt)
      have hvS : lt.var ∈ S := List.mem_map.mpr ⟨lt, hlt, rfl⟩
      rw [assignRestrict_of_mem ρ hvS]
      exact hρ
    · intro hρJ
      by_cases hvS : lt.var ∈ S
      · rw [assignRestrict_of_mem ρ hvS] at hρJ
        obtain ⟨lt₀, hlt₀, hvar⟩ := List.mem_map.mp hvS
        have hρ₀ := (mem_partAssignJunta_iff ρ lt₀).mp (hsub_lits lt₀ hlt₀)
        rw [hvar, hρJ] at hρ₀
        have hsign : lt₀.sign = lt.sign := Option.some.inj hρ₀.symm
        have heq_lt : lt₀ = lt := by
          cases lt₀; cases lt
          simp only [Lit.mk.injEq] at hvar hsign ⊢
          exact ⟨hvar, hsign⟩
        exact heq_lt ▸ hlt₀
      · rw [assignRestrict_of_not_mem ρ hvS] at hρJ
        cases hρJ
  have heval_eq : E.eval J.toMLPoly = E.eval (partAssignJunta ρ_J).toMLPoly :=
    evalLinear_eq_of_equiv E.mono heq_junta
  linarith

private theorem list_flatMap_nil_rhs {α β : Type} :
    ∀ (xs : List α), xs.flatMap (fun _ => ([] : List β)) = []
  | [] => rfl
  | _ :: xs => list_flatMap_nil_rhs xs

private theorem tailJunta_mul_clausePoly_equiv {n : Nat} (l₀ : Lit n) (rest : Clause n) :
    let J_rest : JuntaTerm n := ⟨rest.map negLit⟩
    let J_full : JuntaTerm n := ⟨(l₀ :: rest).map negLit⟩
    (J_rest.toMLPoly.mul (clausePoly (l₀ :: rest))).Equiv J_full.toMLPoly.neg := by
  intro J_rest J_full
  have hkill : ∀ (xs : Clause n), (∀ l ∈ xs, l ∈ rest) →
      (J_rest.toMLPoly.mul
        (xs.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n))).Equiv (MLPoly.zero n) := by
    intro xs hsub
    induction xs with
    | nil =>
        intro m
        dsimp only [List.foldr_nil, MLPoly.mul, MLPoly.zero, MLPoly.coeff]
        simp only [List.map_nil, list_flatMap_nil_rhs]
    | cons l ls ih =>
        rw [List.foldr_cons]
        refine (MLPoly.mul_add_equiv _ _ _).trans ?_
        have hmem_neg : negLit l ∈ J_rest.lits :=
          List.mem_map.mpr ⟨l, hsub l List.mem_cons_self, rfl⟩
        have hl0 : (J_rest.toMLPoly.mul (litPoly l)).Equiv (MLPoly.zero n) :=
          (MLPoly.mul_comm_equiv _ _).trans (JuntaTerm.mul_litPoly_eq_zero_of_negLit_mem hmem_neg)
        have hls0 := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        exact (MLPoly.equiv_add hl0 hls0).trans fun _ => rfl
  -- Note `litPoly l₀ + (-1) ≡ -(litPoly (negLit l₀))` since `litPoly l₀ + litPoly (negLit l₀) ≡ 1`
  have hl₀_sub1 : ((litPoly l₀).add (MLPoly.const n (-1))).Equiv (litPoly (negLit l₀)).neg := by
    intro m
    have h1 := litPoly_add_negLit_equiv l₀ m
    rw [MLPoly.coeff_add, MLPoly.coeff_one] at h1
    rw [MLPoly.coeff_add, MLPoly.coeff_const, MLPoly.coeff_neg]
    split_ifs at h1 ⊢ <;> omega
  have hfull_eq : J_full.toMLPoly.Equiv (J_rest.toMLPoly.mul (litPoly (negLit l₀))) := by
    have hmem : ∀ lt : Lit n,
        lt ∈ J_full.lits ↔ lt ∈ (J_rest.mul (JuntaTerm.ofLit (negLit l₀))).lits := by
      intro lt
      dsimp only [J_full, J_rest, JuntaTerm.mul, JuntaTerm.ofLit]
      rw [List.map_cons, List.mem_cons, List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
    exact (JuntaTerm.toMLPoly_equiv_of_mem_iff hmem).trans
      ((JuntaTerm.toMLPoly_mul_equiv _ _).trans
        (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv (negLit l₀))))
  dsimp only [clausePoly]
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (MLPoly.compress_equiv _)).trans ?_
  rw [List.foldr_cons]
  -- Rearrange `(litPoly l₀ + sum_rest) + (-1)` to `sum_rest + (litPoly l₀ + (-1))`
  let sum_rest := rest.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)
  have hassoc : (((litPoly l₀).add sum_rest).add (MLPoly.const n (-1))).Equiv
      (sum_rest.add ((litPoly l₀).add (MLPoly.const n (-1)))) := by
    intro m
    simp only [MLPoly.coeff_add]
    omega
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hassoc).trans ?_
  refine (MLPoly.mul_add_equiv _ _ _).trans ?_
  have hterm1 := hkill rest fun _ h => h
  have hterm2 : (J_rest.toMLPoly.mul ((litPoly l₀).add (MLPoly.const n (-1)))).Equiv
      J_full.toMLPoly.neg := by
    refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hl₀_sub1).trans ?_
    intro m
    have hf := hfull_eq m
    dsimp only [MLPoly.neg] at hf ⊢
    -- Compute `(J_rest * scale (-1) (litPoly (negLit l₀))).coeff m = -(J_rest * litPoly ...).coeff m`
    have hsc : (J_rest.toMLPoly.mul ((litPoly (negLit l₀)).scale (-1))).coeff m =
        -(J_rest.toMLPoly.mul (litPoly (negLit l₀))).coeff m := by
      have hcomm1 := MLPoly.mul_comm_equiv J_rest.toMLPoly ((litPoly (negLit l₀)).scale (-1)) m
      have hsm := MLPoly.scale_mul_equiv (-1) (litPoly (negLit l₀)) J_rest.toMLPoly m
      have hcomm2 := MLPoly.mul_comm_equiv (litPoly (negLit l₀)) J_rest.toMLPoly m
      rw [MLPoly.coeff_scale] at hsm
      omega
    rw [MLPoly.coeff_scale, hsc, hf]
    omega
  refine (MLPoly.equiv_add hterm1 hterm2).trans ?_
  intro m
  simp only [MLPoly.coeff_add, MLPoly.coeff_zero, Int.zero_add]

/-- **Sherali–Adams Level-`(k + 1)` Pseudo-Expectation → `(k + 1)`-Consistency (`CNF.ClauseNodup`):**
For any `F : CNF n` with duplicate-free clauses (`CNF.ClauseNodup F`, with **zero** upper bound
on initial clause width!), any degree-`(k + 1)` Sherali–Adams pseudo-expectation
`E : SAPseudoExpectation (k + 1) F` induces a non-empty `KConsistencyFamily F (k + 1)` defined by
`H = { ρ : assignCard ρ ≤ k + 1 ∧ 0 < E.eval (partAssignJunta ρ).toMLPoly }`. -/
def sa_level_k_plus_1_implies_kConsistencyFamily {n k : Nat} {F : CNF n}
    (hnd : CNF.ClauseNodup F) (E : SAPseudoExpectation (k + 1) F) :
    KConsistencyFamily F (k + 1) where
  mem ρ := assignCard ρ ≤ k + 1 ∧ 0 < E.eval (partAssignJunta ρ).toMLPoly
  witness := emptyAssign n
  witness_mem := by
    refine ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _, ?_⟩
    rw [partAssignJunta_emptyAssign, JuntaTerm.toMLPoly_one, E.eval_one]
    exact zero_lt_one
  card_le h := h.1
  locally_consistent := by
    rintro ρ ⟨hcard, hpos⟩
    rw [locallyConsistent_iff]
    intro c hc
    cases hf : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        cases c with
        | nil =>
            have hdeg0 : (JuntaTerm.one n).deg + clauseAxDeg ([] : Clause n) ≤ k + 1 := by
              rw [JuntaTerm.deg_one]
              change 0 + 0 ≤ k + 1
              omega
            have hax := E.axiom_nonneg [] hc (JuntaTerm.one n) hdeg0
            have heq : ((JuntaTerm.one n).toMLPoly.mul (clausePoly ([] : Clause n))).Equiv
                (MLPoly.const n (-1)) :=
              (MLPoly.one_mul_equiv _).trans (MLPoly.compress_equiv _)
            have hev := evalLinear_eq_of_equiv E.mono heq
            rw [evalLinear_const, E.mono_one, mul_one] at hev
            have hneg : ((-1 : Int) : ℚ) = -1 := by norm_num
            rw [hneg] at hev
            linarith
        | cons l₀ rest =>
            have hlen_le : (l₀ :: rest).length ≤ k + 1 :=
              Nat.le_trans (clause_length_le_assignCard_of_nodup_falsifiedBy (hnd _ hc) hf) hcard
            have hrest_le : rest.length ≤ k := by simp only [List.length_cons] at hlen_le; omega
            let J_rest : JuntaTerm n := ⟨rest.map negLit⟩
            let J_full : JuntaTerm n := ⟨(l₀ :: rest).map negLit⟩
            have hdeg_rest : J_rest.deg + clauseAxDeg (l₀ :: rest) ≤ k + 1 := by
              have hd1 : J_rest.deg ≤ (rest.map negLit).length := length_dedupLits_le _
              rw [List.length_map] at hd1
              have hd2 : clauseAxDeg (l₀ :: rest) = 1 := rfl
              omega
            have hax := E.axiom_nonneg (l₀ :: rest) hc J_rest hdeg_rest
            have heq := evalLinear_eq_of_equiv E.mono (tailJunta_mul_clausePoly_equiv l₀ rest)
            rw [evalLinear_neg_eq] at heq
            have hsub_lits : ∀ lt ∈ J_full.lits, lt ∈ (partAssignJunta ρ).lits := by
              intro lt hlt
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlt
              rw [mem_partAssignJunta_iff, negLit_var]
              have hfl := (Clause.falsifiedBy_iff ρ (l₀ :: rest)).mp hf l hl
              exact hfl
            have hle_junta := junta_sub_partAssign_le E hcard hsub_lits
            change 0 ≤ evalLinear E.mono (J_rest.toMLPoly.mul (clausePoly (l₀ :: rest))) at hax
            change evalLinear E.mono (partAssignJunta ρ).toMLPoly ≤ evalLinear E.mono J_full.toMLPoly at hle_junta
            change 0 < evalLinear E.mono (partAssignJunta ρ).toMLPoly at hpos
            linarith
  downward_closed := by
    rintro ρ' ρ ⟨hcard, hpos⟩ hsub
    exact ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
      lt_of_lt_of_le hpos (pseudoExp_partAssignJunta_mono E hsub hcard)⟩
  forth := by
    rintro ρ v ⟨hcard_le, hpos⟩ hcard_lt
    cases hrv : ρ v with
    | some b =>
        refine ⟨b, ?_⟩
        rw [assignSet_eq_self_of_some hrv]
        exact ⟨hcard_le, hpos⟩
    | none =>
        have hsplit := evalLinear_eq_of_equiv E.mono (partAssignJunta_split_equiv hrv)
        rw [evalLinear_add] at hsplit
        have hcardF : assignCard (assignSet ρ v false) ≤ k + 1 :=
          Nat.le_trans (assignCard_assignSet_le ρ v false) hcard_lt
        have hcardT : assignCard (assignSet ρ v true) ≤ k + 1 :=
          Nat.le_trans (assignCard_assignSet_le ρ v true) hcard_lt
        have hnnF : 0 ≤ E.eval (partAssignJunta (assignSet ρ v false)).toMLPoly :=
          E.junta_nonneg _ (Nat.le_trans (partAssignJunta_deg_le _) hcardF)
        have hnnT : 0 ≤ E.eval (partAssignJunta (assignSet ρ v true)).toMLPoly :=
          E.junta_nonneg _ (Nat.le_trans (partAssignJunta_deg_le _) hcardT)
        by_cases hgtF : 0 < E.eval (partAssignJunta (assignSet ρ v false)).toMLPoly
        · exact ⟨false, hcardF, hgtF⟩
        · refine ⟨true, hcardT, ?_⟩
          change E.eval (partAssignJunta (assignSet ρ v false)).toMLPoly +
              E.eval (partAssignJunta (assignSet ρ v true)).toMLPoly =
              E.eval (partAssignJunta ρ).toMLPoly at hsplit
          linarith

/-- **Sherali–Adams Level-`(k + 1)` Pseudo-Expectation → `(k + 1)`-Consistency (`cnfWidth F ≤ k`):**
For any `F : CNF n` with `cnfWidth F ≤ k` (even if clauses contain duplicate literals), any
`E : SAPseudoExpectation (k + 1) F` induces a non-empty `KConsistencyFamily F (k + 1)`. -/
def sa_level_k_plus_1_implies_kConsistencyFamily_of_cnfWidth_le {n k : Nat} {F : CNF n}
    (hw : cnfWidth F ≤ k) (E : SAPseudoExpectation (k + 1) F) :
    KConsistencyFamily F (k + 1) where
  mem ρ := assignCard ρ ≤ k + 1 ∧ 0 < E.eval (partAssignJunta ρ).toMLPoly
  witness := emptyAssign n
  witness_mem := by
    refine ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _, ?_⟩
    rw [partAssignJunta_emptyAssign, JuntaTerm.toMLPoly_one, E.eval_one]
    exact zero_lt_one
  card_le h := h.1
  locally_consistent := by
    rintro ρ ⟨hcard, hpos⟩
    rw [locallyConsistent_iff]
    intro c hc
    cases hf : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        have hcw : clauseWidth c ≤ k := Nat.le_trans (clauseWidth_le_cnfWidth hc) hw
        have hdeg : (falsifyingJunta c).deg + clauseAxDeg c ≤ k + 1 := by
          have hd1 := falsifyingJunta_deg_le c
          have hd2 : clauseAxDeg c ≤ 1 := by
            dsimp only [clauseAxDeg]; split_ifs <;> omega
          omega
        have hax := E.axiom_nonneg c hc (falsifyingJunta c) hdeg
        have heq := evalLinear_eq_of_equiv E.mono (falsifyingJunta_mul_clausePoly_equiv c)
        rw [evalLinear_neg_eq] at heq
        have hsub_lits : ∀ lt ∈ (falsifyingJunta c).lits, lt ∈ (partAssignJunta ρ).lits := by
          intro lt hlt
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hlt
          rw [mem_partAssignJunta_iff, negLit_var]
          exact (Clause.falsifiedBy_iff ρ c).mp hf l (mem_dedupLits.mp hl)
        have hle_junta := junta_sub_partAssign_le E hcard hsub_lits
        change 0 ≤ evalLinear E.mono ((falsifyingJunta c).toMLPoly.mul (clausePoly c)) at hax
        change evalLinear E.mono (partAssignJunta ρ).toMLPoly ≤
          evalLinear E.mono (falsifyingJunta c).toMLPoly at hle_junta
        change 0 < evalLinear E.mono (partAssignJunta ρ).toMLPoly at hpos
        linarith
  downward_closed := by
    rintro ρ' ρ ⟨hcard, hpos⟩ hsub
    exact ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
      lt_of_lt_of_le hpos (pseudoExp_partAssignJunta_mono E hsub hcard)⟩
  forth := by
    rintro ρ v ⟨hcard_le, hpos⟩ hcard_lt
    cases hrv : ρ v with
    | some b =>
        refine ⟨b, ?_⟩
        rw [assignSet_eq_self_of_some hrv]
        exact ⟨hcard_le, hpos⟩
    | none =>
        have hsplit := evalLinear_eq_of_equiv E.mono (partAssignJunta_split_equiv hrv)
        rw [evalLinear_add] at hsplit
        have hcardF : assignCard (assignSet ρ v false) ≤ k + 1 :=
          Nat.le_trans (assignCard_assignSet_le ρ v false) hcard_lt
        have hcardT : assignCard (assignSet ρ v true) ≤ k + 1 :=
          Nat.le_trans (assignCard_assignSet_le ρ v true) hcard_lt
        have hnnF : 0 ≤ E.eval (partAssignJunta (assignSet ρ v false)).toMLPoly :=
          E.junta_nonneg _ (Nat.le_trans (partAssignJunta_deg_le _) hcardF)
        have hnnT : 0 ≤ E.eval (partAssignJunta (assignSet ρ v true)).toMLPoly :=
          E.junta_nonneg _ (Nat.le_trans (partAssignJunta_deg_le _) hcardT)
        by_cases hgtF : 0 < E.eval (partAssignJunta (assignSet ρ v false)).toMLPoly
        · exact ⟨false, hcardF, hgtF⟩
        · refine ⟨true, hcardT, ?_⟩
          change E.eval (partAssignJunta (assignSet ρ v false)).toMLPoly +
              E.eval (partAssignJunta (assignSet ρ v true)).toMLPoly =
              E.eval (partAssignJunta ρ).toMLPoly at hsplit
          linarith

/-- One-way semi-algebraic to combinatorial hierarchy (`sheraliAdams_pseudoExpectation_implies_kConsistency`):
existence of a degree-`(k + 1)` Sherali–Adams pseudo-expectation implies `(k + 1)`-consistency,
Duplicator's infinite-horizon survival in the `(k + 1)`-pebble game, and absence of narrow
width-`≤ k` `DAGRes` refutations. -/
theorem sheraliAdams_pseudoExpectation_implies_kConsistency {n k : Nat} {F : CNF n}
    (hF : CNF.ClauseNodup F ∨ cnfWidth F ≤ k)
    (E : SAPseudoExpectation (k + 1) F) :
    Nonempty (KConsistencyFamily F (k + 1)) ∧
    DuplicatorSurvivesAllRounds F (k + 1) ∧
    ¬ HasNarrowWidthRefutation F k := by
  have hH : Nonempty (KConsistencyFamily F (k + 1)) :=
    hF.elim
      (fun hnd => ⟨sa_level_k_plus_1_implies_kConsistencyFamily hnd E⟩)
      (fun hw => ⟨sa_level_k_plus_1_implies_kConsistencyFamily_of_cnfWidth_le hw E⟩)
  obtain ⟨H⟩ := hH
  exact ⟨⟨H⟩,
    (duplicator_survives_all_rounds_iff_kConsistencyFamily F (k + 1)).1.mpr ⟨H⟩,
    kConsistencyFamily_blocks_narrow_refutation H⟩

/-- **`(k + 1)`-Consistency Does Not Imply `Res(⊕)` Hardness (`kConsistency_strict_vs_linear_algebra`):**
For every grid side `m ≥ 5`, `gridTseitinCNF m` is unsatisfiable of `cnfWidth ≤ 8`, admits a
non-empty `KConsistencyFamily` of high pebble order `m ^ 3 / 9` (blocking all `DAGRes` proofs of
width `< m ^ 3 / 9` and forcing `2 ^ (m ^ 2 / 4096)` `DAGRes` size), yet is refuted in linear
`≤ 2 * m ^ 4 + 1` steps by `ParityExtendedResProof` (`Res(⊕)` over `𝔽₂`). -/
theorem kConsistency_strict_vs_linear_algebra (m : Nat) (hm5 : 5 ≤ m) :
    let hm : 2 ≤ m := by omega
    let F := gridTseitinCNF m hm
    F.Unsatisfiable ∧
    cnfWidth F ≤ 8 ∧
    Nonempty (KConsistencyFamily F (m ^ 3 / 9)) ∧
    (∀ π : DAGResProof F, 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∃ π_xor : ParityExtendedResProof F, π_xor.size ≤ 2 * m ^ 4 + 1) := by
  intro hm F
  have hcw8 : cnfWidth F ≤ 8 :=
    tseitinCNF_width_le (grid4Graph m hm) (grid4OddCharge m hm) 8 (grid4_maxDeg_le_8 m hm)
  have hm3 : 125 ≤ m ^ 3 := by
    have := Nat.pow_le_pow_left hm5 3
    simpa using this
  have hk_ge8 : 8 ≤ m ^ 3 / 9 - 1 := by omega
  have hk_pos : 1 ≤ m ^ 3 / 9 := by omega
  let k := m ^ 3 / 9 - 1
  have hk_succ : k + 1 = m ^ 3 / 9 := by omega
  have hno_narrow : ¬ HasNarrowWidthRefutation F k := by
    intro href
    obtain ⟨π, hpw⟩ := (hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le
      (Nat.le_trans hcw8 hk_ge8)).mp href
    have hlb := gridTseitin_dag_width_lower_bound m hm π
    omega
  have hH : Nonempty (KConsistencyFamily F (m ^ 3 / 9)) := by
    rw [← hk_succ]
    exact no_width_k_refutation_implies_kConsistencyFamily hno_narrow
  exact ⟨(gridTseitin_unsat m hm).1, hcw8, hH,
    gridTseitin_dag_resolution_lower_bound m hm,
    gridTseitin_parity_refutation_linear m hm⟩

end PNP.AtseriasDalmauWidthDuality
