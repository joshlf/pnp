/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS17LQUPlusAndSubsumptionCore
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Feasible Interpolation & Strategy-Interpolation Duality for QBF Resolution (`PNP.BCMS17QBFResFeasibleInterpolation`)

Formalizes the core feasible interpolation and strategy-interpolation duality theorems of
Beyersdorff, Chew, Mahajan, and Shukla, *"Feasible Interpolation for QBF Resolution Calculi"*
(LMCS 13(2:7), 2017, `https://doi.org/10.23638/LMCS-13(2:7)2017` ; ICALP 2015,
`https://doi.org/10.1007/978-3-662-47672-7_15` ; arXiv:1611.01328; ECCC TR15-059):

1. **Derivability Infrastructure & `IR(M)-calc` `instmerge` Engine:**
   - `LQUPlusDerivable` and `IRMDerivable` closure under shifting, universal reduction,
     resolution, instantiation, and merging.
   - `irmDerivable_instMerge`: constructive `IR(M)-calc` merge loop turning any non-injective
     literal-wise subsumption map into an **injective** Definition 2.1 subsumption
     `irmClauseSub` via `.merge` steps while preserving existential variable/sign support.

2. **Split PCNFs, Prefix-Invariance, and Selector Duality (`F → F^b`):**
   - `SplitPCNF` (`∃ p⃗ Q q⃗ Q r⃗. A(p⃗, q⃗) ∧ B(p⃗, r⃗)`), `IRSplitSpec` (allowing shared
     universal variables so `F^b` is directly an instance for `IR(M)-calc`), `leftPCNF`,
     `rightPCNF`, `evalPCNF_drop_unused_vars` proving exact equality with `Q q⃗. A(a, q⃗)` and
     `Q r⃗. B(a, r⃗)`, and `toSelectorPCNF` (`F^b = ∃ p⃗ ∀ b Q q⃗ Q r⃗. (A ∨ b) ∧ (B ∨ ¬b)`).

3. **General, Monotone, and `F^b` Feasible Interpolation for `LQU+-Res` (Theorems 3.3, 3.5, 5.2):**
   - Bottom-up Pudlák–Krajíček / BCMS17 general (`≤ 3 * π.size`, `InterpCircuit`) and monotone
     (`≤ 2 * π.size`, `MonotoneCircuit`) circuit extractors, proving both `F` (Theorems 3.3, 3.5)
     and `F^b` (Theorem 5.2(1)–(2)) through a single unified inductive invariant.
   - `IR(M)-calc` interpolation (Theorems 3.4, 3.5, 5.4), propagation across all 7 QBF resolution
     calculi, and Remark 5.1 strategy-interpolation duality follow in
     `PNP.BCMS17IRMCalcInterpolationAndDuality`.
-/

namespace PNP.BCMS17QBFResFeasibleInterpolation

open PNP.FiniteSearch
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.IRMStrategySoundness
open PNP.BCMS17LQUPlusAndSubsumptionCore
open PNP.BoundedDepthFregeAndInterpolation

/-! ## Section 1: `LQU+-Res` & `IR(M)-calc` Derivability and the `instmerge` Engine -/

/-- Derivability of an `LDClause` `c` in `LQU+-Res` from a closed `PCNF Φ`. -/
def LQUPlusDerivable (Φ : PCNF) (c : LDClause) : Prop :=
  ∃ (steps : List LDStep) (hne : steps ≠ []),
    lquPlusStepsValid Φ [] steps = true ∧ (steps.getLast hne).clause = c

/-- Derivability of the empty clause in `LQU+-Res` implies `evalPCNF Φ = false`. -/
theorem evalPCNF_false_of_lquPlusDerivable_nil {Φ : PCNF} (h : LQUPlusDerivable Φ []) :
    evalPCNF Φ = false := by
  obtain ⟨steps, hne, hval, hlast⟩ := h
  exact lquPlus_sound ⟨steps, hne, hval, hlast⟩

/-- Shift step reference indices in an `LDStep` by `off`. -/
def shiftLDStep (off : Nat) : LDStep → LDStep
  | .axiomClause c => .axiomClause c
  | .univRed u idx c => .univRed u (off + idx) c
  | .ldResolve piv iL iR c => .ldResolve piv (off + iL) (off + iR) c

/-- Shifting preserves `LDStep.clause`. -/
@[simp] theorem shiftLDStep_clause (off : Nat) (s : LDStep) :
    (shiftLDStep off s).clause = s.clause := by
  cases s <;> rfl

/-- Shifting preserves local `lquPlusStepValid` when prepending `pfx`. -/
theorem shiftLDStep_valid {Φ : PCNF} {pfx prev : List LDClause} {s : LDStep}
    (hv : lquPlusStepValid Φ prev s = true) :
    lquPlusStepValid Φ (pfx ++ prev) (shiftLDStep pfx.length s) = true := by
  cases s with
  | axiomClause _ => exact hv
  | univRed u idx c =>
      dsimp only [shiftLDStep, lquPlusStepValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv
  | ldResolve piv iL iR c =>
      dsimp only [shiftLDStep, lquPlusStepValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv

/-- Shifting preserves sequential `lquPlusStepsValid` when prepending `pfx`. -/
theorem shiftLDSteps_valid {Φ : PCNF} {pfx : List LDClause} {steps : List LDStep} :
    ∀ {prev : List LDClause}, lquPlusStepsValid Φ prev steps = true →
      lquPlusStepsValid Φ (pfx ++ prev) (steps.map (shiftLDStep pfx.length)) = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro prev hv
      simp only [List.map_cons, lquPlusStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨shiftLDStep_valid hv.1, ?_⟩
      rw [shiftLDStep_clause, List.append_assoc]
      exact ih hv.2

/-- Introduce a non-tautological matrix clause as a 1-step `LQUPlusDerivable` clause. -/
theorem lquPlusDerivable_axiom {Φ : PCNF} {raw : QClause}
    (hmem : raw ∈ Φ.matrix) (hnt : isNonTaut raw = true) :
    LQUPlusDerivable Φ (normLDClause (ldClauseFromQClause raw)) := by
  refine ⟨[.axiomClause raw], by simp, ?_, rfl⟩
  simp [lquPlusStepsValid, lquPlusStepValid, hmem, hnt]

/-- Extend an `LQUPlusDerivable` clause by one universal-reduction step. -/
theorem lquPlusDerivable_univRed {Φ : PCNF} {c₀ : LDClause} (hder : LQUPlusDerivable Φ c₀)
    {u : Nat} (hu : isUnivVar Φ.qprefix u = true)
    (hlev : ∀ l ∈ c₀, isExistVar Φ.qprefix l.var = true →
      levelOf Φ.qprefix l.var < levelOf Φ.qprefix u) :
    LQUPlusDerivable Φ (c₀.filter (fun l => l.var != u)) := by
  obtain ⟨steps, hne, hval, hlast⟩ := hder
  let idx := steps.length - 1
  have hidx_lt : idx < steps.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  let cl := steps.map LDStep.clause
  have hget : cl[idx]? = some c₀ := by
    dsimp only [cl]
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx_lt]
    simp only [Option.map_some, Option.some.injEq]
    rw [← List.getLast_eq_getElem hne]; exact hlast
  let cOut := c₀.filter (fun l => l.var != u)
  have hall : c₀.all (fun l => !isExistVar Φ.qprefix l.var ||
      decide (levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)) = true := by
    rw [List.all_eq_true]; intro l hl
    cases hex : isExistVar Φ.qprefix l.var
    · simp
    · simp [hlev l hl hex]
  have hstep : lquPlusStepValid Φ (steps.map LDStep.clause) (.univRed u idx cOut) = true := by
    dsimp only [lquPlusStepValid]; rw [hget]
    simp [hu, hall, cOut]
  exact ⟨steps ++ [.univRed u idx cOut], by simp,
    lquPlusStepsValid_append hval (by simp [lquPlusStepsValid, hstep]),
    by simp [LDStep.clause, cOut]⟩

/-- Combine two `LQUPlusDerivable` clauses via one `LQU+-Res` resolution step. -/
theorem lquPlusDerivable_resolve {Φ : PCNF} {cL cR : LDClause}
    (hL : LQUPlusDerivable Φ cL) (hR : LQUPlusDerivable Φ cR)
    {piv : Nat} (hpiv : piv ∈ prefixVars Φ.qprefix)
    (hpos : (⟨piv, .pos⟩ : LDLit) ∈ cL) (hneg : (⟨piv, .neg⟩ : LDLit) ∈ cR)
    (hpos_only : cL.all (fun l => l.var != piv || l.pol == .pos) = true)
    (hneg_only : cR.all (fun l => l.var != piv || l.pol == .neg) = true)
    (hcompat : ldResolveCompat Φ.qprefix piv cL cR = true) :
    LQUPlusDerivable Φ (ldMergeClauses cL cR piv) := by
  obtain ⟨ssL, hneL, hvL, hlastL⟩ := hL
  obtain ⟨ssR, hneR, hvR, hlastR⟩ := hR
  let ssR' := ssR.map (shiftLDStep ssL.length)
  have hprevL : (ssL.map LDStep.clause).length = ssL.length := List.length_map _
  have hvR' : lquPlusStepsValid Φ (ssL.map LDStep.clause) ssR' = true := by
    simpa [ssR', hprevL] using shiftLDSteps_valid (pfx := ssL.map LDStep.clause) hvR
  have hvBoth : lquPlusStepsValid Φ [] (ssL ++ ssR') = true :=
    lquPlusStepsValid_append hvL (by simpa using hvR')
  let prev := (ssL ++ ssR').map LDStep.clause
  let iL := ssL.length - 1
  let iR := ssL.length + (ssR.length - 1)
  have hiL_lt : iL < ssL.length := Nat.sub_lt (List.length_pos_of_ne_nil hneL) Nat.one_pos
  have hiR_lt : ssR.length - 1 < ssR.length := Nat.sub_lt (List.length_pos_of_ne_nil hneR) Nat.one_pos
  have hgetL : prev[iL]? = some cL := by
    dsimp only [prev]; rw [List.map_append, List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_map, List.getElem?_eq_getElem hiL_lt]
    simp only [Option.map_some, Option.some.injEq]
    rw [← List.getLast_eq_getElem hneL]; exact hlastL
  have hgetR : prev[iR]? = some cR := by
    dsimp only [prev]; rw [List.map_append]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : iR - (ssL.map LDStep.clause).length = ssR.length - 1 := by simp [iR]
    rw [hsub, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hiR_lt]
    simp only [Option.map_some, shiftLDStep_clause, Option.some.injEq]
    rw [← List.getLast_eq_getElem hneR]; exact hlastR
  let cOut := ldMergeClauses cL cR piv
  have hstep : lquPlusStepValid Φ prev (.ldResolve piv iL iR cOut) = true := by
    dsimp only [lquPlusStepValid]; rw [hgetL, hgetR]
    simp [hpiv, hpos, hneg, hpos_only, hneg_only, hcompat, cOut]
  exact ⟨(ssL ++ ssR') ++ [.ldResolve piv iL iR cOut], by simp,
    lquPlusStepsValid_append hvBoth (by simpa [prev] using (show lquPlusStepsValid Φ prev
      [.ldResolve piv iL iR cOut] = true by simp [lquPlusStepsValid, hstep])),
    by simp [LDStep.clause, cOut]⟩

/-- Transitivity of `ldClauseApprox`. -/
theorem ldClauseApprox_trans {c₁ c₂ c₃ : LDClause}
    (h₁ : ldClauseApprox c₁ c₂) (h₂ : ldClauseApprox c₂ c₃) :
    ldClauseApprox c₁ c₃ := by
  intro l₁ hl₁
  obtain ⟨l₂, hl₂, hv12, hp12⟩ := h₁ l₁ hl₁
  obtain ⟨l₃, hl₃, hv23, hp23⟩ := h₂ l₂ hl₂
  exact ⟨l₃, hl₃, hv12.trans hv23, ldPolSub_trans hp12 hp23⟩

/-- `mergeLitInto acc l` approximates both `acc` and `[l]`. -/
private theorem ldClauseApprox_mergeLitInto (acc : LDClause) (l : LDLit) :
    ldClauseApprox acc (mergeLitInto acc l) ∧
    ∃ y ∈ mergeLitInto acc l, l.var = y.var ∧ ldPolSub l.pol y.pol := by
  induction acc with
  | nil =>
      refine ⟨fun _ h => by { cases h }, l, by simp [mergeLitInto], rfl, ldPolSub_refl _⟩
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte]
        refine ⟨fun x hx => ?_, ⟨h.var, mergeLDPol h.pol l.pol⟩, List.mem_cons_self,
          hveq.symm, ldPolSub_mergeLDPol_right _ _⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨⟨x.var, mergeLDPol x.pol l.pol⟩, List.mem_cons_self, rfl,
            ldPolSub_mergeLDPol_left _ _⟩
        · exact ⟨x, List.mem_cons_of_mem _ hxt, rfl, ldPolSub_refl _⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ih1, y, hy, hyv, hyp⟩ := ih
        refine ⟨fun x hx => ?_, y, List.mem_cons_of_mem _ hy, hyv, hyp⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact ⟨x, List.mem_cons_self, rfl, ldPolSub_refl _⟩
        · obtain ⟨z, hz, hzv, hzp⟩ := ih1 x hxt
          exact ⟨z, List.mem_cons_of_mem _ hz, hzv, hzp⟩

/-- Folding `mergeLitInto` approximates both the initial accumulator and the folded list. -/
private theorem ldClauseApprox_foldl_mergeLitInto (xs acc : LDClause) :
    ldClauseApprox acc (xs.foldl mergeLitInto acc) ∧
    ldClauseApprox xs (xs.foldl mergeLitInto acc) := by
  induction xs generalizing acc with
  | nil => exact ⟨ldClauseApprox_refl _, fun _ h => by cases h⟩
  | cons l ls ih =>
      simp only [List.foldl_cons]
      obtain ⟨hacc_m, y, hy, hyv, hyp⟩ := ldClauseApprox_mergeLitInto acc l
      obtain ⟨ih_acc, ih_ls⟩ := ih (mergeLitInto acc l)
      refine ⟨ldClauseApprox_trans hacc_m ih_acc, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxls
      · obtain ⟨z, hz, hzv, hzp⟩ := ih_acc y hy
        exact ⟨z, hz, hyv.trans hzv, ldPolSub_trans hyp hzp⟩
      · exact ih_ls x hxls

/-- `c` is approximated by `normLDClause c`. -/
theorem ldClauseApprox_normLDClause (c : LDClause) :
    ldClauseApprox c (normLDClause c) :=
  (ldClauseApprox_foldl_mergeLitInto c []).2

/-- Left non-pivot parent approximates `ldMergeClauses cL cR piv`. -/
theorem ldClauseApprox_ldMergeClauses_left (cL cR : LDClause) (piv : Nat) :
    ldClauseApprox (cL.filter (fun l => l.var != piv)) (ldMergeClauses cL cR piv) := fun l hl =>
  ldClauseApprox_normLDClause _ l (List.mem_append_left _ hl)

/-- Right non-pivot parent approximates `ldMergeClauses cL cR piv`. -/
theorem ldClauseApprox_ldMergeClauses_right (cL cR : LDClause) (piv : Nat) :
    ldClauseApprox (cR.filter (fun l => l.var != piv)) (ldMergeClauses cL cR piv) := fun l hl =>
  ldClauseApprox_normLDClause _ l (List.mem_append_right _ hl)

/-- Every variable occurring in `mergeLitInto acc l` occurs in `acc` or equals `l.var`. -/
private theorem mem_mergeLitInto_pol_sub {acc : LDClause} {l y : LDLit}
    (hy : y ∈ mergeLitInto acc l) :
    (∃ x ∈ acc, x.var = y.var ∧ (y.pol = x.pol ∨ y.pol = .star)) ∨
    (y.var = l.var ∧ (y.pol = l.pol ∨ y.pol = .star)) := by
  induction acc with
  | nil =>
      simp [mergeLitInto] at hy; subst hy
      exact Or.inr ⟨rfl, Or.inl rfl⟩
  | cons h t ih =>
      dsimp only [mergeLitInto] at hy
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.mem_cons] at hy
        rcases hy with rfl | hyt
        · exact Or.inl ⟨h, List.mem_cons_self, rfl, by
            cases h.pol <;> cases l.pol <;> simp [mergeLDPol]⟩
        · exact Or.inl ⟨y, List.mem_cons_of_mem _ hyt, rfl, Or.inl rfl⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
        rcases hy with rfl | hyt
        · exact Or.inl ⟨y, List.mem_cons_self, rfl, Or.inl rfl⟩
        · rcases ih hyt with ⟨x, hxt, hxv, hxp⟩ | hr
          · exact Or.inl ⟨x, List.mem_cons_of_mem _ hxt, hxv, hxp⟩
          · exact Or.inr hr

/-- Every literal in `normLDClause c` has a matching variable in `c`, with equal or `.star` polarity. -/
theorem mem_normLDClause_support {c : LDClause} {y : LDLit} (hy : y ∈ normLDClause c) :
    ∃ x ∈ c, x.var = y.var ∧ (y.pol = x.pol ∨ y.pol = .star) := by
  suffices h : ∀ (xs acc : LDClause) (z : LDLit), z ∈ xs.foldl mergeLitInto acc →
      (∃ x ∈ acc, x.var = z.var ∧ (z.pol = x.pol ∨ z.pol = .star)) ∨
      (∃ x ∈ xs, x.var = z.var ∧ (z.pol = x.pol ∨ z.pol = .star)) by
    rcases h c [] y hy with ⟨_, hm, _⟩ | hr
    · cases hm
    · exact hr
  intro xs
  induction xs with
  | nil => intro acc z hz; exact Or.inl ⟨z, hz, rfl, Or.inl rfl⟩
  | cons l ls ih =>
      intro acc z hz
      simp only [List.foldl_cons] at hz
      rcases ih (mergeLitInto acc l) z hz with ⟨w, hw, hwv, hwp⟩ | ⟨x, hxls, hxv, hxp⟩
      · rcases mem_mergeLitInto_pol_sub hw with ⟨x, hxa, hxw, hxp⟩ | ⟨hwl, hlp⟩
        · exact Or.inl ⟨x, hxa, hxw.trans hwv, hwp.elim (fun h => h ▸ hxp) (fun h => Or.inr h)⟩
        · exact Or.inr ⟨l, List.mem_cons_self, hwl.symm.trans hwv,
            hwp.elim (fun h => h ▸ hlp) (fun h => Or.inr h)⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hxls, hxv, hxp⟩

/-- For a non-tautological `raw : QClause`, `normLDClause (ldClauseFromQClause raw)` contains only
non-star literals coming directly from `raw`. -/
theorem mem_normLDClause_fromQClause_of_nonTaut {raw : QClause} (hnt : isNonTaut raw = true) :
    ∀ l ∈ normLDClause (ldClauseFromQClause raw),
      ∃ ql ∈ raw, l = ⟨ql.var, ldPolOfBool ql.sign⟩ := by
  have hcompat : ∀ (xs acc : LDClause),
      (∀ a ∈ acc, ∃ ql ∈ raw, a = ⟨ql.var, ldPolOfBool ql.sign⟩) →
      (∀ x ∈ xs, ∃ ql ∈ raw, x = ⟨ql.var, ldPolOfBool ql.sign⟩) →
      ∀ l ∈ xs.foldl mergeLitInto acc, ∃ ql ∈ raw, l = ⟨ql.var, ldPolOfBool ql.sign⟩ := by
    intro xs
    induction xs with
    | nil => intro acc ha _ l hl; exact ha l hl
    | cons x rest ih =>
        intro acc ha hx l hl
        simp only [List.foldl_cons] at hl
        obtain ⟨qlx, hqlx, rfl⟩ := hx x List.mem_cons_self
        have hxns : (ldPolOfBool qlx.sign) ≠ .star := by cases qlx.sign <;> decide
        have hacc_c : ∀ a ∈ acc, a.pol ≠ .star ∧
            (a.var = qlx.var → a.pol = ldPolOfBool qlx.sign) := by
          intro a ha_mem
          obtain ⟨qla, hqla, rfl⟩ := ha a ha_mem
          refine ⟨by cases qla.sign <;> simp [ldPolOfBool], fun hv => ?_⟩
          by_cases hs : qla.sign = qlx.sign
          · rw [hs]
          · exfalso
            have hcomp : ({ var := qlx.var, sign := !qlx.sign } : QLit) ∈ raw := by
              have heq : ({ var := qlx.var, sign := !qlx.sign } : QLit) = qla := by
                cases qla; cases qlx; dsimp at hv hs; subst hv
                cases qla_sign : (by assumption : Bool) <;> cases qlx_sign : (by assumption : Bool) <;>
                  simp_all
              exact heq ▸ hqla
            exact nonTaut_no_complementary hnt hqlx hcomp
        have hm := (mem_mergeLitInto_compat (l := ⟨qlx.var, ldPolOfBool qlx.sign⟩) hxns hacc_c).1
        refine ih (mergeLitInto acc ⟨qlx.var, ldPolOfBool qlx.sign⟩) (fun a ha_m => ?_)
          (fun y hy => hx y (List.mem_cons_of_mem _ hy)) l hl
        rcases hm a ha_m with ha_old | rfl
        · exact ha a ha_old
        · exact ⟨qlx, hqlx, rfl⟩
  exact hcompat (ldClauseFromQClause raw) [] (fun _ h => by cases h) (fun x hx => by
    obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hx
    exact ⟨ql, hql, by cases hs : ql.sign <;> simp [ldLitFromQLit, ldPolOfBool, hs]⟩)

/-- Exact variable-membership preservation when normalizing a non-tautological `QClause`. -/
theorem mem_normLDClause_fromQClause_iff {raw : QClause} (hnt : isNonTaut raw = true) (ql : QLit)
    (hql : ql ∈ raw) :
    (⟨ql.var, ldPolOfBool ql.sign⟩ : LDLit) ∈ normLDClause (ldClauseFromQClause raw) := by
  have hmem : (⟨ql.var, ldPolOfBool ql.sign⟩ : LDLit) ∈ ldClauseFromQClause raw :=
    List.mem_map.mpr ⟨ql, hql, by cases hs : ql.sign <;> simp [ldLitFromQLit, ldPolOfBool, hs]⟩
  obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_normLDClause (ldClauseFromQClause raw) _ hmem
  obtain ⟨ql', hql', rfl⟩ := mem_normLDClause_fromQClause_of_nonTaut hnt y hy
  have hns : ldPolOfBool ql'.sign ≠ .star := by cases ql'.sign <;> decide
  have hpeq : ldPolOfBool ql.sign = ldPolOfBool ql'.sign := hyp.elim id (fun h => absurd h hns)
  dsimp only at hyv
  rw [hyv, hpeq]; exact hy

/-- Derivability of an annotated clause `c` in `IR(M)-calc` from a closed `PCNF Φ`. -/
def IRMDerivable (Φ : PCNF) (c : IRMClause) : Prop :=
  ∃ (steps : List IRMStep) (hne : steps ≠ []),
    irmStepsValid Φ [] steps = true ∧ (steps.getLast hne).clause = c

/-- Derivability of the empty clause in `IR(M)-calc` implies `evalPCNF Φ = false`. -/
theorem evalPCNF_false_of_irmDerivable_nil {Φ : PCNF} (h : IRMDerivable Φ []) :
    evalPCNF Φ = false := by
  obtain ⟨steps, hne, hval, hlast⟩ := h
  exact irmCalc_sound ⟨steps, hne, hval, hlast⟩

/-- Appending valid `IRMStep` lists preserves `irmStepsValid`. -/
theorem irmStepsValid_append {Φ : PCNF} {prev : List IRMClause} {ss₁ ss₂ : List IRMStep}
    (h₁ : irmStepsValid Φ prev ss₁ = true)
    (h₂ : irmStepsValid Φ (prev ++ ss₁.map IRMStep.clause) ss₂ = true) :
    irmStepsValid Φ prev (ss₁ ++ ss₂) = true := by
  induction ss₁ generalizing prev with
  | nil => simpa using h₂
  | cons s rest ih =>
      simp only [List.cons_append, irmStepsValid, Bool.and_eq_true] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      simpa [List.append_assoc] using h₂

/-- Shift step reference indices in an `IRMStep` by `off`. -/
def shiftIRMStep (off : Nat) : IRMStep → IRMStep
  | .axiomClause raw c => .axiomClause raw c
  | .inst idx ξ c => .inst (off + idx) ξ c
  | .resolve v τ ξ σ iL iR c => .resolve v τ ξ σ (off + iL) (off + iR) c
  | .merge idx v s τ₁ τ₂ c => .merge (off + idx) v s τ₁ τ₂ c

/-- Shifting preserves `IRMStep.clause`. -/
@[simp] theorem shiftIRMStep_clause (off : Nat) (s : IRMStep) :
    (shiftIRMStep off s).clause = s.clause := by
  cases s <;> rfl

/-- Shifting preserves local `IRMStep.isValid` when prepending `pfx`. -/
theorem shiftIRMStep_valid {Φ : PCNF} {pfx prev : List IRMClause} {s : IRMStep}
    (hv : s.isValid Φ prev = true) :
    (shiftIRMStep pfx.length s).isValid Φ (pfx ++ prev) = true := by
  cases s with
  | axiomClause _ _ => exact hv
  | inst idx ξ c =>
      dsimp only [shiftIRMStep, IRMStep.isValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv
  | resolve v τ ξ σ iL iR c =>
      dsimp only [shiftIRMStep, IRMStep.isValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv
  | merge idx v s τ₁ τ₂ c =>
      dsimp only [shiftIRMStep, IRMStep.isValid] at hv ⊢
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hv

/-- Shifting preserves sequential `irmStepsValid` when prepending `pfx`. -/
theorem shiftIRMSteps_valid {Φ : PCNF} {pfx : List IRMClause} {steps : List IRMStep} :
    ∀ {prev : List IRMClause}, irmStepsValid Φ prev steps = true →
      irmStepsValid Φ (pfx ++ prev) (steps.map (shiftIRMStep pfx.length)) = true := by
  induction steps with
  | nil => intro _ _; rfl
  | cons s rest ih =>
      intro prev hv
      simp only [List.map_cons, irmStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨shiftIRMStep_valid hv.1, ?_⟩
      rw [shiftIRMStep_clause, List.append_assoc]
      exact ih hv.2

/-- Extensional reflexivity of `irmClauseEq`. -/
theorem irmClauseEq_refl_pub (c : IRMClause) : irmClauseEq c c = true := by
  dsimp only [irmClauseEq]; rw [Bool.and_self, List.all_eq_true]
  intro l hl; exact decide_eq_true hl

/-- Introduce an `IR(M)-calc` axiom clause from `Φ.matrix`. -/
theorem irmDerivable_axiom {Φ : PCNF} {raw : QClause} {ξ : List (Nat × Bool)}
    (hmem : raw ∈ Φ.matrix) (hξ : univLitsFalsifying Φ.qprefix raw = some ξ) :
    let cAx := irmAxiomClause Φ.qprefix raw ξ
    IRMDerivable Φ cAx ∧ irmClauseWF Φ.qprefix cAx = true := by
  intro cAx
  have hwf : irmClauseWF Φ.qprefix cAx = true := by
    rw [irmClauseWF, List.all_eq_true]; intro l hl
    obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp hl
    have hex := (List.mem_filter.mp hql).2
    simp only [hex, Bool.true_and, decide_eq_true_eq]
    exact (irmCanonAnnot_idemp Φ.wf_prefix ql.var _).symm
  refine ⟨⟨[.axiomClause raw cAx], by simp, ?_, rfl⟩, hwf⟩
  simp [irmStepsValid, IRMStep.isValid, hmem, hwf, hξ, cAx, irmClauseEq_refl_pub]

/-- Extend an `IRMDerivable` clause by one Boolean `.inst` step. -/
theorem irmDerivable_inst {Φ : PCNF} {c₀ : IRMClause} (hder : IRMDerivable Φ c₀)
    (hwf₀ : irmClauseWF Φ.qprefix c₀ = true) (ξ : List (Nat × Bool)) :
    let cOut := irmInstClause Φ.qprefix ξ c₀
    IRMDerivable Φ cOut ∧ irmClauseWF Φ.qprefix cOut = true := by
  intro cOut
  obtain ⟨steps, hne, hval, hlast⟩ := hder
  have hwfOut : irmClauseWF Φ.qprefix cOut = true := by
    rw [irmClauseWF, List.all_eq_true]; intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hex := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hwf₀ l₀ hl₀)).1
    simp only [irmInstLit, irmInstAnnot, hex, Bool.true_and]
    exact decide_eq_true (irmCanonAnnot_idemp Φ.wf_prefix l₀.var _).symm
  let idx := steps.length - 1
  have hidx_lt : idx < steps.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  let cl := steps.map IRMStep.clause
  have hget : cl[idx]? = some c₀ := by
    dsimp only [cl]
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx_lt]
    simp only [Option.map_some, Option.some.injEq]
    rw [← List.getLast_eq_getElem hne]; exact hlast
  have hstep : (IRMStep.inst idx ξ cOut).isValid Φ (steps.map IRMStep.clause) = true := by
    dsimp only [IRMStep.isValid]; rw [hget]
    simp [hwfOut, irmClauseEq_refl_pub, cOut]
  exact ⟨⟨steps ++ [.inst idx ξ cOut], by simp,
    irmStepsValid_append hval (by simp [irmStepsValid, hstep]),
    by simp [IRMStep.clause, cOut]⟩, hwfOut⟩

/-- Combine two `IRMDerivable` clauses via one `.resolve` step. -/
theorem irmDerivable_resolve {Φ : PCNF} {cL cR : IRMClause}
    (hL : IRMDerivable Φ cL) (hwfL : irmClauseWF Φ.qprefix cL = true)
    (hR : IRMDerivable Φ cR) (hwfR : irmClauseWF Φ.qprefix cR = true)
    {v : Nat} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    (hv : isExistVar Φ.qprefix v = true)
    (hdom : irmResolveDomainsOK Φ.qprefix v τ ξ σ = true)
    (hmemL : (⟨v, true, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)⟩ : IRMLit) ∈ cL)
    (hmemR : (⟨v, false, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)⟩ : IRMLit) ∈ cR) :
    let pL : IRMLit := ⟨v, true, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ ξ)⟩
    let pR : IRMLit := ⟨v, false, irmCanonAnnot Φ.qprefix v (irmBoolAnnot τ ++ σ)⟩
    let cOut := irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
                irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR))
    IRMDerivable Φ cOut ∧ irmClauseWF Φ.qprefix cOut = true := by
  intro pL pR cOut
  obtain ⟨ssL, hneL, hvL, hlastL⟩ := hL
  obtain ⟨ssR, hneR, hvR, hlastR⟩ := hR
  have hwfOut : irmClauseWF Φ.qprefix cOut = true := by
    rw [irmClauseWF, List.all_eq_true]; intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h1
      have hex := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hwfL l₀ (List.mem_filter.mp hl₀).1)).1
      simp only [irmInstLitLD, irmInstAnnotLD, hex, Bool.true_and]
      exact decide_eq_true (irmCanonAnnot_idemp Φ.wf_prefix l₀.var _).symm
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h2
      have hex := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hwfR l₀ (List.mem_filter.mp hl₀).1)).1
      simp only [irmInstLitLD, irmInstAnnotLD, hex, Bool.true_and]
      exact decide_eq_true (irmCanonAnnot_idemp Φ.wf_prefix l₀.var _).symm
  let ssR' := ssR.map (shiftIRMStep ssL.length)
  have hprevL : (ssL.map IRMStep.clause).length = ssL.length := List.length_map _
  have hvR' : irmStepsValid Φ (ssL.map IRMStep.clause) ssR' = true := by
    simpa [ssR', hprevL] using shiftIRMSteps_valid (pfx := ssL.map IRMStep.clause) hvR
  have hvBoth : irmStepsValid Φ [] (ssL ++ ssR') = true :=
    irmStepsValid_append hvL (by simpa using hvR')
  let prev := (ssL ++ ssR').map IRMStep.clause
  let iL := ssL.length - 1
  let iR := ssL.length + (ssR.length - 1)
  have hiL_lt : iL < ssL.length := Nat.sub_lt (List.length_pos_of_ne_nil hneL) Nat.one_pos
  have hiR_lt : ssR.length - 1 < ssR.length := Nat.sub_lt (List.length_pos_of_ne_nil hneR) Nat.one_pos
  have hgetL : prev[iL]? = some cL := by
    dsimp only [prev]; rw [List.map_append, List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_map, List.getElem?_eq_getElem hiL_lt]
    simp only [Option.map_some, Option.some.injEq]
    rw [← List.getLast_eq_getElem hneL]; exact hlastL
  have hgetR : prev[iR]? = some cR := by
    dsimp only [prev]; rw [List.map_append]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : iR - (ssL.map IRMStep.clause).length = ssR.length - 1 := by simp [iR]
    rw [hsub, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hiR_lt]
    simp only [Option.map_some, shiftIRMStep_clause, Option.some.injEq]
    rw [← List.getLast_eq_getElem hneR]; exact hlastR
  have hstep : (IRMStep.resolve v τ ξ σ iL iR cOut).isValid Φ prev = true := by
    dsimp only [IRMStep.isValid]; rw [hgetL, hgetR]
    simp only [hv, hdom, hwfOut, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hmemL, hmemR⟩, irmClauseEq_refl_pub cOut⟩
  exact ⟨⟨(ssL ++ ssR') ++ [.resolve v τ ξ σ iL iR cOut], by simp,
    irmStepsValid_append hvBoth (by simpa [prev] using (show irmStepsValid Φ prev
      [.resolve v τ ξ σ iL iR cOut] = true by simp [irmStepsValid, hstep])),
    by simp [IRMStep.clause, cOut]⟩, hwfOut⟩

/-- Extend an `IRMDerivable` clause by one `.merge` step. -/
theorem irmDerivable_merge {Φ : PCNF} {c₀ : IRMClause} (hder : IRMDerivable Φ c₀)
    (hwf₀ : irmClauseWF Φ.qprefix c₀ = true) {v : Nat} {s : Bool} {τ₁ τ₂ : List (Nat × LDPol)}
    (hv : isExistVar Φ.qprefix v = true) (hdom : irmSameDomain Φ.qprefix v τ₁ τ₂ = true)
    (hm1 : (⟨v, s, τ₁⟩ : IRMLit) ∈ c₀) (hm2 : (⟨v, s, τ₂⟩ : IRMLit) ∈ c₀) :
    let p₁ : IRMLit := ⟨v, s, τ₁⟩
    let p₂ : IRMLit := ⟨v, s, τ₂⟩
    let pM : IRMLit := ⟨v, s, irmMergeAnnot Φ.qprefix v τ₁ τ₂⟩
    let cOut := c₀.filter (fun l => l != p₁ && l != p₂) ++ [pM]
    IRMDerivable Φ cOut ∧ irmClauseWF Φ.qprefix cOut = true := by
  intro p₁ p₂ pM cOut
  obtain ⟨steps, hne, hval, hlast⟩ := hder
  have hwfOut : irmClauseWF Φ.qprefix cOut = true := by
    rw [irmClauseWF, List.all_eq_true]
    intro l hl
    rcases List.mem_append.mp hl with hf | hsing
    · exact List.all_eq_true.mp hwf₀ l (List.mem_filter.mp hf).1
    · obtain rfl := List.mem_singleton.mp hsing
      simp only [pM, hv, Bool.true_and, decide_eq_true_eq]
      exact (irmCanonAnnot_irmMergeAnnot Φ.wf_prefix v τ₁ τ₂).symm
  let idx := steps.length - 1
  have hidx_lt : idx < steps.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  let cl := steps.map IRMStep.clause
  have hget : cl[idx]? = some c₀ := by
    dsimp only [cl]
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx_lt]
    simp only [Option.map_some, Option.some.injEq]
    rw [← List.getLast_eq_getElem hne]; exact hlast
  have hstep : (IRMStep.merge idx v s τ₁ τ₂ cOut).isValid Φ (steps.map IRMStep.clause) = true := by
    dsimp only [IRMStep.isValid]
    rw [hget]
    simp only [hv, hdom, hwfOut, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hm1, hm2⟩, irmClauseEq_refl_pub cOut⟩
  exact ⟨⟨steps ++ [.merge idx v s τ₁ τ₂ cOut], by simp,
    irmStepsValid_append hval (by simp [irmStepsValid, hstep]),
    by simp [IRMStep.clause, cOut]⟩, hwfOut⟩

/-- Deduplicate an `IRMClause` preserving exact literal membership. -/
def eraseDupsIRM : IRMClause → IRMClause
  | [] => []
  | l :: ls => if l ∈ ls then eraseDupsIRM ls else l :: eraseDupsIRM ls

private theorem mem_eraseDupsIRM (c : IRMClause) (l : IRMLit) :
    l ∈ eraseDupsIRM c ↔ l ∈ c := by
  induction c with
  | nil => simp [eraseDupsIRM]
  | cons a as ih =>
      dsimp only [eraseDupsIRM]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte, ih, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ ha) id⟩
      · simp only [ha, ↓reduceIte, List.mem_cons, ih]

private theorem nodup_eraseDupsIRM (c : IRMClause) : (eraseDupsIRM c).Nodup := by
  induction c with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      dsimp only [eraseDupsIRM]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte]; exact ih
      · simp only [ha, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨fun h => ha ((mem_eraseDupsIRM as a).mp h), ih⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → xs ⊆ ys → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, ys, hnd, hsub => by
      obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
      have ha : a ∈ ys := hsub List.mem_cons_self
      have hsub' : as ⊆ ys.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun hxa : x = a => hanot (hxa ▸ hx))).mpr
          (hsub (List.mem_cons_of_mem _ hx))
      have ih := nodup_length_le_of_subset hnd' hsub'
      have hlen_er : (ys.erase a).length + 1 = ys.length := by
        rw [List.length_erase_of_mem ha]
        exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
      simp only [List.length_cons]; omega

private theorem length_eraseDupsIRM_strict_sub {c₁ c₂ : IRMClause}
    (hsub : ∀ l ∈ c₁, l ∈ c₂) {w : IRMLit} (hw2 : w ∈ c₂) (hw1 : w ∉ c₁) :
    (eraseDupsIRM c₁).length < (eraseDupsIRM c₂).length := by
  have hnod1 := nodup_eraseDupsIRM c₁
  have hsub' : ∀ l ∈ eraseDupsIRM c₁, l ∈ eraseDupsIRM c₂ := fun l hl =>
    (mem_eraseDupsIRM c₂ l).mpr (hsub l ((mem_eraseDupsIRM c₁ l).mp hl))
  have hw2' : w ∈ eraseDupsIRM c₂ := (mem_eraseDupsIRM c₂ w).mpr hw2
  have hw1' : w ∉ eraseDupsIRM c₁ := fun h => hw1 ((mem_eraseDupsIRM c₁ w).mp h)
  have hle : (w :: eraseDupsIRM c₁).length ≤ (eraseDupsIRM c₂).length := by
    have hnodW : (w :: eraseDupsIRM c₁).Nodup := List.nodup_cons.mpr ⟨hw1', hnod1⟩
    have hsubW : (w :: eraseDupsIRM c₁) ⊆ eraseDupsIRM c₂ := fun x hx =>
      (List.mem_cons.mp hx).elim (fun heq => heq ▸ hw2') (hsub' x)
    exact nodup_length_le_of_subset hnodW hsubW
  simp only [List.length_cons] at hle; omega

/-- **BCMS17 `instmerge` Engine (`irmDerivable_instMerge`):**
Given any `IR(M)-calc`-derivable well-formed clause `C₀` and any (not necessarily injective) map
`g : IRMLit → IRMLit` mapping every `l ∈ C₀` to `g l ∈ D` with `irmLitSub Φ.qprefix l (g l)`,
repeated `.merge` steps produce a derivable clause `C'` satisfying the **injective** Definition 2.1
subsumption `irmClauseSub Φ.qprefix C' D` while preserving the `(var, sign)` support of `C₀`. -/
theorem irmDerivable_instMerge {Φ : PCNF} {C₀ D : IRMClause}
    (hder : IRMDerivable Φ C₀) (hwf : irmClauseWF Φ.qprefix C₀ = true)
    (g : IRMLit → IRMLit) (hg : ∀ l ∈ C₀, g l ∈ D ∧ irmLitSub Φ.qprefix l (g l)) :
    ∃ C' : IRMClause,
      IRMDerivable Φ C' ∧
      irmClauseWF Φ.qprefix C' = true ∧
      irmClauseSub Φ.qprefix C' D ∧
      (∀ l ∈ C', ∃ l₀ ∈ C₀, l.var = l₀.var ∧ l.sign = l₀.sign) := by
  suffices hgen : ∀ (k : Nat) (C : IRMClause), (eraseDupsIRM C).length ≤ k →
      IRMDerivable Φ C → irmClauseWF Φ.qprefix C = true →
      ∀ (f : IRMLit → IRMLit), (∀ l ∈ C, f l ∈ D ∧ irmLitSub Φ.qprefix l (f l)) →
      ∃ C' : IRMClause,
        IRMDerivable Φ C' ∧ irmClauseWF Φ.qprefix C' = true ∧
        irmClauseSub Φ.qprefix C' D ∧
        (∀ l ∈ C', ∃ l₀ ∈ C, l.var = l₀.var ∧ l.sign = l₀.sign) from
    hgen (eraseDupsIRM C₀).length C₀ (Nat.le_refl _) hder hwf g hg
  intro k
  induction k with
  | zero =>
      intro C hlen hderC hwfC f hf
      have hnil : C = [] := by
        cases C with
        | nil => rfl
        | cons l ls =>
            exfalso
            have hm : l ∈ eraseDupsIRM (l :: ls) := (mem_eraseDupsIRM (l :: ls) l).mpr List.mem_cons_self
            have hpos := List.length_pos_of_mem hm; omega
      subst hnil
      exact ⟨[], hderC, hwfC, ⟨f, fun _ h => by { cases h }, fun _ h => by { cases h }⟩,
        fun _ h => by cases h⟩
  | succ m ih =>
      intro C hlen hderC hwfC f hf
      by_cases hinj : ∀ l₁ ∈ C, ∀ l₂ ∈ C, f l₁ = f l₂ → l₁ = l₂
      · exact ⟨C, hderC, hwfC, ⟨f, hf, hinj⟩, fun l hl => ⟨l, hl, rfl, rfl⟩⟩
      · have hex_coll : ∃ l₁ ∈ C, ∃ l₂ ∈ C, f l₁ = f l₂ ∧ l₁ ≠ l₂ := by
          classical
          by_contra hno
          apply hinj; intro l₁ hl₁ l₂ hl₂ hfeq
          by_contra hne; exact hno ⟨l₁, hl₁, l₂, hl₂, hfeq, hne⟩
        obtain ⟨l₁, hl₁, l₂, hl₂, hfeq, hne⟩ := hex_coll
        obtain ⟨hD1, hv1, hs1, ha1⟩ := hf l₁ hl₁
        obtain ⟨_, hv2, hs2, ha2⟩ := hf l₂ hl₂
        have hveq : l₁.var = l₂.var := hv1.trans (by rw [hfeq]; exact hv2.symm)
        have hseq : l₁.sign = l₂.sign := hs1.trans (by rw [hfeq]; exact hs2.symm)
        have ha2' : irmAnnotSub Φ.qprefix l₁.var l₂.annot (f l₁).annot := by
          rw [hfeq, hveq]; exact ha2
        obtain ⟨hdom12, haM⟩ := irmAnnotSub_merge_into Φ.wf_prefix ha1 ha2'
        have hexV : isExistVar Φ.qprefix l₁.var = true := by
          have h1 := List.all_eq_true.mp hwfC l₁ hl₁
          exact ((Bool.and_eq_true _ _).mp h1).1
        have hl1_eq : (⟨l₁.var, l₁.sign, l₁.annot⟩ : IRMLit) = l₁ := by cases l₁; rfl
        have hl2_eq : (⟨l₁.var, l₁.sign, l₂.annot⟩ : IRMLit) = l₂ := by
          cases l₁; cases l₂; dsimp at hveq hseq; subst hveq hseq; rfl
        obtain ⟨hder1, hwf1⟩ := irmDerivable_merge hderC hwfC hexV hdom12 (hl1_eq ▸ hl₁) (hl2_eq ▸ hl₂)
        let lM : IRMLit := ⟨l₁.var, l₁.sign, irmMergeAnnot Φ.qprefix l₁.var l₁.annot l₂.annot⟩
        let C₁ : IRMClause := C.filter (fun l => l != l₁ && l != l₂) ++ [lM]
        have hC1_eq : C.filter (fun l => l != ⟨l₁.var, l₁.sign, l₁.annot⟩ &&
            l != ⟨l₁.var, l₁.sign, l₂.annot⟩) ++ [lM] = C₁ := by
          simp only [C₁, hl1_eq, hl2_eq]
        rw [hC1_eq] at hder1 hwf1
        have hlen1 : (eraseDupsIRM C₁).length ≤ m := by
          by_cases hMin : lM ∈ C
          · have hsubC : ∀ l ∈ C₁, l ∈ C := fun l hl => by
              rcases List.mem_append.mp hl with hf' | hsing
              · exact (List.mem_filter.mp hf').1
              · obtain rfl := List.mem_singleton.mp hsing; exact hMin
            have hdrop : (l₁ ∉ C₁ ∨ l₂ ∉ C₁) := by
              by_cases hm1 : lM = l₁
              · right; intro hbad
                rcases List.mem_append.mp hbad with hf' | hsing
                · have := (List.mem_filter.mp hf').2; simp at this
                · exact hne (hm1.symm.trans (List.mem_singleton.mp hsing).symm)
              · left; intro hbad
                rcases List.mem_append.mp hbad with hf' | hsing
                · have := (List.mem_filter.mp hf').2; simp at this
                · exact hm1 (List.mem_singleton.mp hsing).symm
            have hlt : (eraseDupsIRM C₁).length < (eraseDupsIRM C).length := by
              rcases hdrop with h1 | h2
              · exact length_eraseDupsIRM_strict_sub hsubC hl₁ h1
              · exact length_eraseDupsIRM_strict_sub hsubC hl₂ h2
            omega
          · let Cfilt := C.filter (fun l => l != l₁ && l != l₂)
            have hlen_c1 : (eraseDupsIRM C₁).length ≤ (eraseDupsIRM Cfilt).length + 1 := by
              have hnod_1 := nodup_eraseDupsIRM C₁
              have hsub_1 : eraseDupsIRM C₁ ⊆ lM :: eraseDupsIRM Cfilt := fun x hx => by
                have hx' := (mem_eraseDupsIRM C₁ x).mp hx
                rcases List.mem_append.mp hx' with hf' | hsing
                · exact List.mem_cons_of_mem _ ((mem_eraseDupsIRM Cfilt x).mpr hf')
                · exact (List.mem_singleton.mp hsing) ▸ List.mem_cons_self
              simpa using nodup_length_le_of_subset hnod_1 hsub_1
            have hlt_f : (eraseDupsIRM Cfilt).length + 2 ≤ (eraseDupsIRM C).length := by
              have hnd_e : (l₁ :: l₂ :: eraseDupsIRM Cfilt).Nodup := by
                refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_eraseDupsIRM Cfilt⟩⟩
                · intro h
                  rcases List.mem_cons.mp h with rfl | hm
                  · exact hne rfl
                  · have := (List.mem_filter.mp ((mem_eraseDupsIRM Cfilt l₁).mp hm)).2
                    simp at this
                · intro hm
                  have := (List.mem_filter.mp ((mem_eraseDupsIRM Cfilt l₂).mp hm)).2
                  simp at this
              have hsub_e : l₁ :: l₂ :: eraseDupsIRM Cfilt ⊆ eraseDupsIRM C := fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx2
                · exact (mem_eraseDupsIRM C x).mpr hl₁
                · rcases List.mem_cons.mp hx2 with rfl | hxf
                  · exact (mem_eraseDupsIRM C x).mpr hl₂
                  · exact (mem_eraseDupsIRM C x).mpr
                      (List.mem_filter.mp ((mem_eraseDupsIRM Cfilt x).mp hxf)).1
              have hle' := nodup_length_le_of_subset hnd_e hsub_e
              simp only [List.length_cons] at hle'; omega
            omega
        let f₁ : IRMLit → IRMLit := fun l => if l == lM then f l₁ else f l
        have hf₁ : ∀ l ∈ C₁, f₁ l ∈ D ∧ irmLitSub Φ.qprefix l (f₁ l) := by
          intro l hl
          by_cases hlm : l = lM
          · subst hlm
            simp only [f₁, beq_self_eq_true, ↓reduceIte]
            exact ⟨hD1, hv1, hs1, haM⟩
          · simp only [f₁, beq_false_of_ne hlm, Bool.false_eq_true, ↓reduceIte]
            rcases List.mem_append.mp hl with hf' | hsing
            · exact hf l (List.mem_filter.mp hf').1
            · exact absurd (List.mem_singleton.mp hsing) hlm
        obtain ⟨C', hder', hwf', hsub', hsupp'⟩ := ih C₁ hlen1 hder1 hwf1 f₁ hf₁
        refine ⟨C', hder', hwf', hsub', fun l hl => ?_⟩
        obtain ⟨l₀, hl₀, hlv, hls⟩ := hsupp' l hl
        rcases List.mem_append.mp hl₀ with hf' | hsing
        · exact ⟨l₀, (List.mem_filter.mp hf').1, hlv, hls⟩
        · obtain rfl := List.mem_singleton.mp hsing
          exact ⟨l₁, hl₁, hlv, hls⟩

/-! ## Section 2: Split PCNFs, Prefix Invariance, and Selector Duality (`F → F^b`) -/

/-- Outermost existential quantifier block `∃ 0 ∃ 1 ... ∃ (nP - 1)` for shared variables `p⃗`. -/
def pPrefix (nP : Nat) : Prefix :=
  (List.range nP).map fun i => (.exist, i)

/-- `prefixVars (pPrefix nP) = List.range nP`. -/
@[simp] theorem prefixVars_pPrefix (nP : Nat) :
    prefixVars (pPrefix nP) = List.range nP := by
  simp [prefixVars, pPrefix, List.map_map]

/-- `pPrefix nP` has duplicate-free variable identifiers. -/
theorem nodup_prefixVars_pPrefix (nP : Nat) : (prefixVars (pPrefix nP)).Nodup := by
  rw [prefixVars_pPrefix]; exact List.nodup_range

/-- Combining `pPrefix nP` with a duplicate-free prefix `P` on variables `≥ nP` stays `Nodup`. -/
theorem nodup_pPrefix_append {nP : Nat} {P : Prefix}
    (hnd : (prefixVars P).Nodup) (hge : ∀ v ∈ prefixVars P, nP ≤ v) :
    (prefixVars (pPrefix nP ++ P)).Nodup := by
  simp only [prefixVars, List.map_append]
  rw [show (pPrefix nP).map Prod.snd = List.range nP from prefixVars_pPrefix nP]
  refine List.nodup_append.mpr ⟨List.nodup_range, hnd, fun x hx y hy hxy => ?_⟩
  subst hxy
  have h1 := List.mem_range.mp hx
  have h2 := hge x hy
  omega

/-- Looking up `v < nP` in `pPrefix nP ++ P` returns `some .exist`. -/
theorem quantOf_pPrefix_lt {nP : Nat} (P : Prefix) {v : Nat} (hv : v < nP) :
    quantOf (pPrefix nP ++ P) v = some .exist := by
  have hgen : ∀ (k : Nat) (P' : Prefix), v < k → quantOf (pPrefix k ++ P') v = some .exist := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ m ih =>
        intro P' hlt
        have hsplit : pPrefix (m + 1) = pPrefix m ++ [(.exist, m)] := by
          simp [pPrefix, List.range_succ]
        rw [hsplit, List.append_assoc]
        by_cases hvm : v < m
        · exact ih ((.exist, m) :: P') hvm
        · have heq : v = m := by omega
          subst heq
          have hnin : v ∉ prefixVars (pPrefix v) := by simp
          suffices hskip : ∀ (Q R : Prefix), v ∉ prefixVars Q → quantOf (Q ++ R) v = quantOf R v by
            rw [hskip _ _ hnin]; simp [quantOf]
          intro Q R hQ
          induction Q with
          | nil => rfl
          | cons hd tl ihQ =>
              rcases hd with ⟨q, w⟩
              have hne : v ≠ w := fun h => hQ (by simp [prefixVars, h])
              simp only [List.cons_append, quantOf, hne, ↓reduceIte]
              exact ihQ (fun hm => hQ (List.mem_cons_of_mem _ hm))
  exact hgen nP P hv

/-- Looking up `v ≥ nP` in `pPrefix nP ++ P` skips `pPrefix nP` and agrees with `quantOf P v`. -/
theorem quantOf_pPrefix_ge {nP : Nat} (P : Prefix) {v : Nat} (hv : nP ≤ v) :
    quantOf (pPrefix nP ++ P) v = quantOf P v := by
  have hnin : v ∉ prefixVars (pPrefix nP) := by simp; omega
  suffices hskip : ∀ (Q R : Prefix), v ∉ prefixVars Q → quantOf (Q ++ R) v = quantOf R v from
    hskip _ _ hnin
  intro Q R hQ
  induction Q with
  | nil => rfl
  | cons hd tl ihQ =>
      rcases hd with ⟨q, w⟩
      have hne : v ≠ w := fun h => hQ (by simp [prefixVars, h])
      simp only [List.cons_append, quantOf, hne, ↓reduceIte]
      exact ihQ (fun hm => hQ (List.mem_cons_of_mem _ hm))

/-- `levelOf (pPrefix nP ++ P) v = v` for `v < nP`. -/
theorem levelOf_pPrefix_lt {nP : Nat} (P : Prefix) {v : Nat} (hv : v < nP) :
    levelOf (pPrefix nP ++ P) v = v := by
  have hgen : ∀ (Q R : Prefix),
      ∀ i (hi : i < Q.length), (prefixVars Q).Nodup → (Q[i]'hi).2 = v →
        levelOf (Q ++ R) v = i := by
    intro Q
    induction Q with
    | nil => intro _ _ hi _ _; cases hi
    | cons hd tl ih =>
        intro R i hi hnd hget
        rcases hd with ⟨q, w⟩
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero] at hget
            simp [levelOf, hget]
        | succ j =>
            simp only [List.getElem_cons_succ] at hget
            obtain ⟨hwn, htl_nd⟩ := List.nodup_cons.mp hnd
            have hne : v ≠ w := by
              intro h; subst h
              have hmem : (tl[j]'(Nat.lt_of_succ_lt_succ hi)).2 ∈ prefixVars tl :=
                List.mem_map.mpr ⟨tl[j]'(Nat.lt_of_succ_lt_succ hi), List.getElem_mem _, rfl⟩
              exact hwn (hget ▸ hmem)
            simp only [List.cons_append, levelOf, hne, ↓reduceIte]
            rw [ih R j (Nat.lt_of_succ_lt_succ hi) htl_nd hget]; omega
  have hlt : v < (pPrefix nP).length := by simp [pPrefix, hv]
  exact hgen (pPrefix nP) P v hlt (nodup_prefixVars_pPrefix nP) (by simp [pPrefix])

/-- `levelOf (pPrefix nP ++ P) v = nP + levelOf P v` for `v ≥ nP`. -/
theorem levelOf_pPrefix_ge {nP : Nat} (P : Prefix) {v : Nat} (hv : nP ≤ v) :
    levelOf (pPrefix nP ++ P) v = nP + levelOf P v := by
  have hnin : v ∉ prefixVars (pPrefix nP) := by simp; omega
  have hlen : (pPrefix nP).length = nP := by simp [pPrefix]
  have hskip : ∀ (Q R : Prefix), v ∉ prefixVars Q → levelOf (Q ++ R) v = Q.length + levelOf R v := by
    intro Q R hQ
    induction Q with
    | nil => simp
    | cons hd tl ihQ =>
        rcases hd with ⟨q, w⟩
        have hne : v ≠ w := fun h => hQ (by simp [prefixVars, h])
        simp only [List.cons_append, levelOf, hne, ↓reduceIte, List.length_cons]
        rw [ihQ (fun hm => hQ (List.mem_cons_of_mem _ hm))]; omega
  rw [hskip (pPrefix nP) P hnin, hlen]

/-- `isUnivVar (pPrefix nP ++ P) u = isUnivVar P u` for every `u` when `P` uses only vars `≥ nP`. -/
theorem isUnivVar_pPrefix_append {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v) (u : Nat) :
    isUnivVar (pPrefix nP ++ P) u = isUnivVar P u := by
  by_cases hu : u < nP
  · have hnin : u ∉ prefixVars P := fun hm => by have := hge u hm; omega
    have hnone : quantOf P u = none := quantOf_eq_none_iff_not_mem.mpr hnin
    simp [isUnivVar, quantOf_pPrefix_lt P hu, hnone]
  · simp [isUnivVar, quantOf_pPrefix_ge P (Nat.le_of_not_lt hu)]

/-- `isExistVar (pPrefix nP ++ P) v = isExistVar P v` for `v ≥ nP`. -/
theorem isExistVar_pPrefix_ge {nP : Nat} (P : Prefix) {v : Nat} (hv : nP ≤ v) :
    isExistVar (pPrefix nP ++ P) v = isExistVar P v := by
  simp [isExistVar, quantOf_pPrefix_ge P hv]

/-- `irmCanonAnnot (pPrefix nP ++ P) x τ = irmCanonAnnot P x τ` for all `x ≥ nP`. -/
theorem irmCanonAnnot_pPrefix_ge {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    {x : Nat} (hx : nP ≤ x) (τ : List (Nat × LDPol)) :
    irmCanonAnnot (pPrefix nP ++ P) x τ = irmCanonAnnot P x τ := by
  dsimp only [irmCanonAnnot]
  rw [List.filterMap_append]
  have hleft : (pPrefix nP).filterMap (fun (q, u) =>
      if q == .univ && decide (levelOf (pPrefix nP ++ P) u < levelOf (pPrefix nP ++ P) x) then
        (irmLookup τ u).map (u, ·)
      else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro qv hqv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hqv
    rfl
  rw [hleft, List.nil_append]
  refine List.filterMap_congr fun qv hqv => ?_
  rcases qv with ⟨q, u⟩
  have hu : nP ≤ u := hge u (List.mem_map.mpr ⟨(q, u), hqv, rfl⟩)
  rw [levelOf_pPrefix_ge P hu, levelOf_pPrefix_ge P hx]
  have hiff : (nP + levelOf P u < nP + levelOf P x) ↔ (levelOf P u < levelOf P x) := by omega
  simp [hiff]

/-- `canonAnnot (pPrefix nP ++ P) x τ = canonAnnot P x τ` for all `x ≥ nP`. -/
theorem canonAnnot_pPrefix_ge {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    {x : Nat} (hx : nP ≤ x) (τ : List (Nat × Bool)) :
    canonAnnot (pPrefix nP ++ P) x τ = canonAnnot P x τ := by
  dsimp only [canonAnnot]
  rw [List.filterMap_append]
  have hleft : (pPrefix nP).filterMap (fun (q, u) =>
      if q == .univ && decide (levelOf (pPrefix nP ++ P) u < levelOf (pPrefix nP ++ P) x) then
        (irLookup τ u).map (u, ·)
      else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro qv hqv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hqv
    rfl
  rw [hleft, List.nil_append]
  refine List.filterMap_congr fun qv hqv => ?_
  rcases qv with ⟨q, u⟩
  have hu : nP ≤ u := hge u (List.mem_map.mpr ⟨(q, u), hqv, rfl⟩)
  rw [levelOf_pPrefix_ge P hu, levelOf_pPrefix_ge P hx]
  have hiff : (nP + levelOf P u < nP + levelOf P x) ↔ (levelOf P u < levelOf P x) := by omega
  simp [hiff]

/-- For `x < nP`, no universal variable precedes `x` in `pPrefix nP ++ P`, so `irmCanonAnnot = []`. -/
theorem irmCanonAnnot_pPrefix_lt {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    {x : Nat} (hx : x < nP) (τ : List (Nat × LDPol)) :
    irmCanonAnnot (pPrefix nP ++ P) x τ = [] := by
  dsimp only [irmCanonAnnot]
  rw [List.filterMap_eq_nil_iff]
  intro qv hqv
  rcases List.mem_append.mp hqv with hp | hP
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; rfl
  · rcases qv with ⟨q, u⟩
    have hu : nP ≤ u := hge u (List.mem_map.mpr ⟨(q, u), hP, rfl⟩)
    rw [levelOf_pPrefix_ge P hu, levelOf_pPrefix_lt P hx]
    have hnot : ¬(nP + levelOf P u < x) := by omega
    simp [hnot]

/-- For `x < nP`, `canonAnnot (pPrefix nP ++ P) x τ = []`. -/
theorem canonAnnot_pPrefix_lt {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    {x : Nat} (hx : x < nP) (τ : List (Nat × Bool)) :
    canonAnnot (pPrefix nP ++ P) x τ = [] := by
  dsimp only [canonAnnot]
  rw [List.filterMap_eq_nil_iff]
  intro qv hqv
  rcases List.mem_append.mp hqv with hp | hP
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; rfl
  · rcases qv with ⟨q, u⟩
    have hu : nP ≤ u := hge u (List.mem_map.mpr ⟨(q, u), hP, rfl⟩)
    rw [levelOf_pPrefix_ge P hu, levelOf_pPrefix_lt P hx]
    have hnot : ¬(nP + levelOf P u < x) := by omega
    simp [hnot]

/-- `irmResolveDomainsOK` on `pPrefix nP ++ P` equals `irmResolveDomainsOK` on `P` for `v ≥ nP`. -/
theorem irmResolveDomainsOK_pPrefix_ge {nP : Nat} {P : Prefix} (hge : ∀ v ∈ prefixVars P, nP ≤ v)
    {v : Nat} (hv : nP ≤ v) (τ : List (Nat × Bool)) (ξ σ : List (Nat × LDPol)) :
    irmResolveDomainsOK (pPrefix nP ++ P) v τ ξ σ = irmResolveDomainsOK P v τ ξ σ := by
  simp only [irmResolveDomainsOK, canonAnnot_pPrefix_ge hge hv, irmCanonAnnot_pPrefix_ge hge hv]

/-- `univLitsFalsifying` is unaffected by prepending `pPrefix nP` and dropping `< nP` literals. -/
theorem univLitsFalsifying_pPrefix_filter {nP : Nat} {P : Prefix}
    (hge : ∀ v ∈ prefixVars P, nP ≤ v) (raw : QClause) :
    univLitsFalsifying (pPrefix nP ++ P) raw =
      univLitsFalsifying P (raw.filter (fun l => !(decide (l.var < nP)))) := by
  induction raw with
  | nil => rfl
  | cons l ls ih =>
      simp only [univLitsFalsifying, List.filter_cons, ih, isUnivVar_pPrefix_append hge]
      by_cases hlt : l.var < nP
      · have hnin : l.var ∉ prefixVars P := fun hm => by have := hge l.var hm; omega
        have hnu : isUnivVar P l.var = false := by
          simp [isUnivVar, quantOf_eq_none_iff_not_mem.mpr hnin]
        simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnu]
        cases univLitsFalsifying P (ls.filter (fun l => !(decide (l.var < nP)))) <;> rfl
      · simp only [decide_eq_false hlt, Bool.not_false, ↓reduceIte, univLitsFalsifying]

/-- Extend a Boolean assignment `a : Assignment nP` on `[0, nP)` over a background `QAssign`. -/
def extendPAssign (nP : Nat) (a : Assignment nP) (bg : QAssign) : QAssign :=
  fun v => if h : v < nP then a ⟨v, h⟩ else bg v

/-- Restrict a matrix clause `c` by assignment `a : Assignment nP` on shared variables `p⃗`:
returns `none` if `a` already satisfies some `p`-literal in `c`, otherwise drops all `< nP`
literals. -/
def restrictClauseP (nP : Nat) (a : Assignment nP) (c : QClause) : Option QClause :=
  if c.any (fun l => if h : l.var < nP then a ⟨l.var, h⟩ == l.sign else false) then
    none
  else
    some (c.filter (fun l => !(decide (l.var < nP))))

/-- Exact evaluation equivalence for `restrictClauseP`. -/
theorem evalMatrix_restrictClauseP (nP : Nat) (a : Assignment nP) (mat : List QClause) (bg : QAssign) :
    evalMatrix (mat.filterMap (restrictClauseP nP a)) bg =
      evalMatrix mat (extendPAssign nP a bg) := by
  induction mat with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.filterMap_cons, evalMatrix, List.all_cons]
      dsimp only [restrictClauseP]
      by_cases hsat : c.any (fun l => if h : l.var < nP then a ⟨l.var, h⟩ == l.sign else false) = true
      · simp only [hsat, ↓reduceIte]
        have hc_true : QClause.eval c (extendPAssign nP a bg) = true := by
          obtain ⟨l, hl, hlb⟩ := List.any_eq_true.mp hsat
          refine (QClause.eval_eq_true_iff c _).mpr ⟨l, hl, ?_⟩
          by_cases hlt : l.var < nP
          · simp only [hlt, ↓reduceDIte] at hlb
            simp [QLit.eval, extendPAssign, hlt, hlb]
          · simp [hlt] at hlb
        rw [hc_true, Bool.true_and]; exact ih
      · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, List.all_cons]
        have hc_eq : QClause.eval (c.filter (fun l => !(decide (l.var < nP)))) bg =
            QClause.eval c (extendPAssign nP a bg) := by
          cases h1 : QClause.eval (c.filter (fun l => !(decide (l.var < nP)))) bg with
          | true =>
              obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff _ _).mp h1
              obtain ⟨hlc, hge⟩ := List.mem_filter.mp hl
              have hnotlt : ¬(l.var < nP) := by simpa using hge
              symm; refine (QClause.eval_eq_true_iff c _).mpr ⟨l, hlc, ?_⟩
              simpa [QLit.eval, extendPAssign, hnotlt] using hle
          | false =>
              have hall := (QClause.eval_eq_false_iff _ _).mp h1
              symm; refine (QClause.eval_eq_false_iff c _).mpr fun l hl => ?_
              by_cases hlt : l.var < nP
              · have hnf := List.any_eq_false.mp (Bool.eq_false_of_ne_true hsat) l hl
                simp only [hlt, ↓reduceDIte, Bool.not_eq_true] at hnf
                simp [QLit.eval, extendPAssign, hlt, hnf]
              · have hmem : l ∈ c.filter (fun l => !(decide (l.var < nP))) :=
                  List.mem_filter.mpr ⟨hl, by simp [hlt]⟩
                simpa [QLit.eval, extendPAssign, hlt] using hall l hmem
        rw [hc_eq]; exact congrArg (QClause.eval c (extendPAssign nP a bg) && ·) ih

/-- Evaluating `evalPrefixAux` over `P` (with all vars `≥ nP`) on `restrictClauseP`-filtered
clauses agrees with `evalPrefixAux P mat (extendPAssign nP a bg)`. -/
theorem evalPrefixAux_restrictClauseP {nP : Nat} (a : Assignment nP) (P : Prefix)
    (hge : ∀ v ∈ prefixVars P, nP ≤ v) (mat : List QClause) (bg : QAssign) :
    evalPrefixAux P (mat.filterMap (restrictClauseP nP a)) bg =
      evalPrefixAux P mat (extendPAssign nP a bg) := by
  induction P generalizing bg with
  | nil => exact evalMatrix_restrictClauseP nP a mat bg
  | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      have hv_ge : nP ≤ v := hge v List.mem_cons_self
      have htl_ge : ∀ w ∈ prefixVars tl, nP ≤ w := fun w hw => hge w (List.mem_cons_of_mem _ hw)
      have hupd : ∀ b : Bool,
          extendPAssign nP a (updateAssign bg v b) = updateAssign (extendPAssign nP a bg) v b := by
        intro b; funext w
        by_cases hw : w < nP
        · have hne : w ≠ v := by omega
          simp [extendPAssign, hw, updateAssign_ne _ hne]
        · simp [extendPAssign, hw, updateAssign]
      cases q <;> simp only [evalPrefixAux, ih htl_ge, hupd]

/-- Dropping prefix variables that do not occur in `mat` preserves `evalPrefixAux`. -/
theorem evalPrefixAux_filter_unused (P : Prefix) (keep : Nat → Bool) (mat : List QClause)
    (hused : ∀ c ∈ mat, ∀ l ∈ c, keep l.var = true) (a : QAssign) :
    evalPrefixAux (P.filter (fun qv => keep qv.2)) mat a = evalPrefixAux P mat a := by
  induction P generalizing a with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      simp only [List.filter_cons]
      by_cases hk : keep v = true
      · simp only [hk, ↓reduceIte]
        cases q <;> simp only [evalPrefixAux, ih]
      · simp only [Bool.eq_false_of_ne_true hk, Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ b : Bool, evalPrefixAux tl mat (updateAssign a v b) = evalPrefixAux tl mat a := by
          intro b
          refine evalPrefixAux_congr tl mat fun c hc l hl _ => ?_
          have hne : l.var ≠ v := fun heq => hk (heq ▸ hused c hc l hl)
          exact updateAssign_ne a hne b
        rw [ih]
        cases q <;> simp only [evalPrefixAux, hstep, Bool.or_self, Bool.and_self]

/-- Evaluating an outer `pPrefix nP` existential block is equivalent to existence of `a : Assignment nP`. -/
theorem evalPrefixAux_pPrefix_eq_true_iff (nP : Nat) (P : Prefix) (mat : List QClause)
    (hge : ∀ v ∈ prefixVars P, nP ≤ v) (bg : QAssign) :
    evalPrefixAux (pPrefix nP ++ P) mat bg = true ↔
      ∃ a : Assignment nP, evalPrefixAux P mat (extendPAssign nP a bg) = true := by
  suffices hgen : ∀ (k : Nat) (P' : Prefix) (bg' : QAssign),
      (∀ v ∈ prefixVars P', k ≤ v) →
      (evalPrefixAux (pPrefix k ++ P') mat bg' = true ↔
        ∃ a : Assignment k, evalPrefixAux P' mat (extendPAssign k a bg') = true) from
    hgen nP P bg hge
  intro k
  induction k with
  | zero =>
      intro P' bg' _
      have h0 : pPrefix 0 = [] := rfl
      rw [h0, List.nil_append]
      constructor
      · intro h; refine ⟨fun i => Fin.elim0 i, ?_⟩
        have heq : extendPAssign 0 (fun i => Fin.elim0 i) bg' = bg' := by
          funext v; simp [extendPAssign]
        rwa [heq]
      · rintro ⟨a, ha⟩
        have heq : extendPAssign 0 a bg' = bg' := by funext v; simp [extendPAssign]
        rwa [heq] at ha
  | succ m ih =>
      intro P' bg' hge'
      have hsplit : pPrefix (m + 1) = pPrefix m ++ [(.exist, m)] := by
        simp [pPrefix, List.range_succ]
      rw [hsplit, List.append_assoc, List.singleton_append]
      have hge_m : ∀ v ∈ prefixVars ((.exist, m) :: P'), m ≤ v := fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hm
        · exact Nat.le_refl _
        · have := hge' v hm; omega
      rw [ih ((.exist, m) :: P') bg' hge_m]
      constructor
      · rintro ⟨a_m, hm⟩
        simp only [evalPrefixAux, Bool.or_eq_true] at hm
        have hstep : ∀ (b : Bool),
            evalPrefixAux P' mat (updateAssign (extendPAssign m a_m bg') m b) = true →
            ∃ a : Assignment (m + 1), evalPrefixAux P' mat (extendPAssign (m + 1) a bg') = true := by
          intro b hb
          let a' : Assignment (m + 1) := fun i => if h : i.val < m then a_m ⟨i.val, h⟩ else b
          refine ⟨a', ?_⟩
          have heq : extendPAssign (m + 1) a' bg' = updateAssign (extendPAssign m a_m bg') m b := by
            funext v
            by_cases hvm : v < m
            · have hne : v ≠ m := by omega
              have hlt : v < m + 1 := by omega
              simp [extendPAssign, a', hlt, hvm, updateAssign_ne _ hne]
            · by_cases hveq : v = m
              · subst hveq; simp [extendPAssign, a']
              · have hnlt : ¬(v < m + 1) := by omega
                simp [extendPAssign, hnlt, hvm, updateAssign_ne _ hveq]
          rwa [heq]
        exact hm.elim (hstep false) (hstep true)
      · rintro ⟨a, ha⟩
        let a_m : Assignment m := fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        let b : Bool := a ⟨m, Nat.lt_succ_self m⟩
        refine ⟨a_m, ?_⟩
        simp only [evalPrefixAux, Bool.or_eq_true]
        have heq : updateAssign (extendPAssign m a_m bg') m b = extendPAssign (m + 1) a bg' := by
          funext v
          by_cases hvm : v < m
          · have hne : v ≠ m := by omega
            have hlt : v < m + 1 := by omega
            simp [extendPAssign, a_m, hlt, hvm, updateAssign_ne _ hne]
          · by_cases hveq : v = m
            · subst hveq; simp [extendPAssign, b]
            · have hnlt : ¬(v < m + 1) := by omega
              simp [extendPAssign, hnlt, hvm, updateAssign_ne _ hveq]
        cases hb : b
        · left; rw [hb] at heq; rw [heq]; exact ha
        · right; rw [hb] at heq; rw [heq]; exact ha

/-- **Split PCNF (`SplitPCNF`):**
Closed QBF `∃ p⃗ Q q⃗ Q r⃗. A(p⃗, q⃗) ∧ B(p⃗, r⃗)` with outermost shared existential block
`p⃗ = 0 .. nP - 1`, private prefix `privPrefix` over variables `≥ nP` partitioned by `isR`,
`matrixA` using only `p⃗, q⃗`, and `matrixB` using only `p⃗, r⃗`. -/
structure SplitPCNF where
  nP : Nat
  privPrefix : Prefix
  isR : Nat → Bool
  matrixA : List QClause
  matrixB : List QClause
  priv_nodup : (prefixVars privPrefix).Nodup
  priv_ge : ∀ v ∈ prefixVars privPrefix, nP ≤ v
  matrixA_vars : ∀ c ∈ matrixA, ∀ l ∈ c,
    l.var < nP ∨ (l.var ∈ prefixVars privPrefix ∧ isR l.var = false)
  matrixB_vars : ∀ c ∈ matrixB, ∀ l ∈ c,
    l.var < nP ∨ (l.var ∈ prefixVars privPrefix ∧ isR l.var = true)

/-- Assemble a `SplitPCNF` into a closed `PCNF`. -/
def SplitPCNF.toPCNF (S : SplitPCNF) : PCNF where
  qprefix := pPrefix S.nP ++ S.privPrefix
  matrix := S.matrixA ++ S.matrixB
  wf_prefix := nodup_pPrefix_append S.priv_nodup S.priv_ge
  wf_matrix := by
    intro c hc l hl
    simp only [List.map_append, List.mem_append]
    rw [show (pPrefix S.nP).map Prod.snd = List.range S.nP from prefixVars_pPrefix S.nP]
    rcases List.mem_append.mp hc with hA | hB
    · rcases S.matrixA_vars c hA l hl with hlt | ⟨hm, _⟩
      · exact Or.inl (List.mem_range.mpr hlt)
      · exact Or.inr hm
    · rcases S.matrixB_vars c hB l hl with hlt | ⟨hm, _⟩
      · exact Or.inl (List.mem_range.mpr hlt)
      · exact Or.inr hm

/-- Left restricted sub-QBF `Q priv. A(a, q⃗)` (retaining full `privPrefix` for level alignment). -/
def SplitPCNF.leftPCNF (S : SplitPCNF) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix
  matrix := S.matrixA.filterMap (restrictClauseP S.nP a)
  wf_prefix := S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hm, _⟩
      · exact absurd hlt hnotlt
      · exact hm

/-- Right restricted sub-QBF `Q priv. B(a, r⃗)` (retaining full `privPrefix` for level alignment). -/
def SplitPCNF.rightPCNF (S : SplitPCNF) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix
  matrix := S.matrixB.filterMap (restrictClauseP S.nP a)
  wf_prefix := S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hm, _⟩
      · exact absurd hlt hnotlt
      · exact hm

/-- Monotonicity condition: every shared `p`-variable occurs only positively in `S.matrixA`. -/
def SplitPCNF.pPosInA (S : SplitPCNF) : Prop :=
  ∀ c ∈ S.matrixA, ∀ l ∈ c, l.var < S.nP → l.sign = true

/-- Pruned `q`-only left sub-QBF `Q q⃗. A(a, q⃗)`. -/
def SplitPCNF.leftPCNF_qOnly (S : SplitPCNF) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix.filter (fun qv => !S.isR qv.2)
  matrix := S.matrixA.filterMap (restrictClauseP S.nP a)
  wf_prefix := by
    have hsub : ((S.privPrefix.filter (fun qv => !S.isR qv.2)).map Prod.snd).Sublist
        (S.privPrefix.map Prod.snd) :=
      List.Sublist.map Prod.snd (List.filter_sublist)
    exact List.Nodup.sublist hsub S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hm, hnr⟩
      · exact absurd hlt hnotlt
      · obtain ⟨qv, hqv, hqv_eq⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨qv, List.mem_filter.mpr ⟨hqv, by simp [hqv_eq, hnr]⟩, hqv_eq⟩

/-- Pruned `r`-only right sub-QBF `Q r⃗. B(a, r⃗)`. -/
def SplitPCNF.rightPCNF_rOnly (S : SplitPCNF) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix.filter (fun qv => S.isR qv.2)
  matrix := S.matrixB.filterMap (restrictClauseP S.nP a)
  wf_prefix := by
    have hsub : ((S.privPrefix.filter (fun qv => S.isR qv.2)).map Prod.snd).Sublist
        (S.privPrefix.map Prod.snd) :=
      List.Sublist.map Prod.snd (List.filter_sublist)
    exact List.Nodup.sublist hsub S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hm, hr⟩
      · exact absurd hlt hnotlt
      · obtain ⟨qv, hqv, hqv_eq⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨qv, List.mem_filter.mpr ⟨hqv, by rw [hqv_eq]; exact hr⟩, hqv_eq⟩

/-- `leftPCNF S a` evaluates identically to `leftPCNF_qOnly S a` (`Q q⃗. A(a, q⃗)`). -/
theorem SplitPCNF.eval_leftPCNF_eq_qOnly (S : SplitPCNF) (a : Assignment S.nP) :
    evalPCNF (S.leftPCNF a) = evalPCNF (S.leftPCNF_qOnly a) := by
  symm
  refine evalPrefixAux_filter_unused S.privPrefix (fun v => !S.isR v) _ ?_ _
  intro c hc l hl
  obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
  dsimp only [restrictClauseP] at hres
  by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
  · simp [hsat] at hres
  · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
    rw [← hres] at hl
    obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
    have hnotlt : ¬(l.var < S.nP) := by simpa using hge
    rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨_, hnr⟩
    · exact absurd hlt hnotlt
    · simp [hnr]

/-- `rightPCNF S a` evaluates identically to `rightPCNF_rOnly S a` (`Q r⃗. B(a, r⃗)`). -/
theorem SplitPCNF.eval_rightPCNF_eq_rOnly (S : SplitPCNF) (a : Assignment S.nP) :
    evalPCNF (S.rightPCNF a) = evalPCNF (S.rightPCNF_rOnly a) := by
  symm
  refine evalPrefixAux_filter_unused S.privPrefix S.isR _ ?_ _
  intro c hc l hl
  obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
  dsimp only [restrictClauseP] at hres
  by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
  · simp [hsat] at hres
  · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
    rw [← hres] at hl
    obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
    have hnotlt : ¬(l.var < S.nP) := by simpa using hge
    rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨_, hr⟩
    · exact absurd hlt hnotlt
    · exact hr

/-- **BCMS17 Selector Reformulation (`F^b = ∃ p⃗ ∀ b Q q⃗ Q r⃗. (A ∨ b) ∧ (B ∨ ¬b)`):**
Inserts a fresh universal selector variable `bVar` immediately after `p⃗`, tagging every clause of
`A` with `+bVar` and every clause of `B` with `-bVar`. -/
def SplitPCNF.toSelectorPCNF (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix) : PCNF where
  qprefix := pPrefix S.nP ++ ((.univ, bVar) :: S.privPrefix)
  matrix := S.matrixA.map (⟨bVar, true⟩ :: ·) ++ S.matrixB.map (⟨bVar, false⟩ :: ·)
  wf_prefix := by
    refine nodup_pPrefix_append (List.nodup_cons.mpr ⟨hb_fresh, S.priv_nodup⟩) fun v hv => ?_
    rcases List.mem_cons.mp hv with rfl | hm
    · exact hb_ge
    · exact S.priv_ge v hm
  wf_matrix := by
    intro c hc l hl
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rw [show (pPrefix S.nP).map Prod.snd = List.range S.nP from prefixVars_pPrefix S.nP]
    rcases List.mem_append.mp hc with hA | hB
    · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_cons.mp hl with rfl | hlr
      · exact Or.inr (Or.inl rfl)
      · rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hm, _⟩
        · exact Or.inl (List.mem_range.mpr hlt)
        · exact Or.inr (Or.inr hm)
    · obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hB
      rcases List.mem_cons.mp hl with rfl | hlr
      · exact Or.inr (Or.inl rfl)
      · rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hm, _⟩
        · exact Or.inl (List.mem_range.mpr hlt)
        · exact Or.inr (Or.inr hm)

/-- Left selector sub-QBF `∀ b Q priv. (A(a) ∨ b)`. -/
def SplitPCNF.selectorLeftPCNF (S : SplitPCNF) (bVar : Nat)
    (hb_fresh : bVar ∉ prefixVars S.privPrefix) (a : Assignment S.nP) : PCNF where
  qprefix := (.univ, bVar) :: S.privPrefix
  matrix := (S.matrixA.map (⟨bVar, true⟩ :: ·)).filterMap (restrictClauseP S.nP a)
  wf_prefix := List.nodup_cons.mpr ⟨hb_fresh, S.priv_nodup⟩
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    obtain ⟨raw₀, hraw₀, rfl⟩ := List.mem_map.mp hraw
    dsimp only [restrictClauseP] at hres
    by_cases hsat : (⟨bVar, true⟩ :: raw₀).any
        (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases List.mem_cons.mp hlr with rfl | hlr₀
      · exact List.mem_cons_self
      · rcases S.matrixA_vars raw₀ hraw₀ l hlr₀ with hlt | ⟨hm, _⟩
        · exact absurd hlt hnotlt
        · exact List.mem_cons_of_mem _ hm

/-- Right selector sub-QBF `∀ b Q priv. (B(a) ∨ ¬b)`. -/
def SplitPCNF.selectorRightPCNF (S : SplitPCNF) (bVar : Nat)
    (hb_fresh : bVar ∉ prefixVars S.privPrefix) (a : Assignment S.nP) : PCNF where
  qprefix := (.univ, bVar) :: S.privPrefix
  matrix := (S.matrixB.map (⟨bVar, false⟩ :: ·)).filterMap (restrictClauseP S.nP a)
  wf_prefix := List.nodup_cons.mpr ⟨hb_fresh, S.priv_nodup⟩
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    obtain ⟨raw₀, hraw₀, rfl⟩ := List.mem_map.mp hraw
    dsimp only [restrictClauseP] at hres
    by_cases hsat : (⟨bVar, false⟩ :: raw₀).any
        (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases List.mem_cons.mp hlr with rfl | hlr₀
      · exact List.mem_cons_self
      · rcases S.matrixB_vars raw₀ hraw₀ l hlr₀ with hlt | ⟨hm, _⟩
        · exact absurd hlt hnotlt
        · exact List.mem_cons_of_mem _ hm

/-- Evaluating a matrix where every clause contains `⟨bVar, s⟩` under `bg bVar = s` is `true`,
and under `bg bVar = !s` drops `⟨bVar, s⟩`. -/
theorem evalMatrix_map_cons_lit (mat : List QClause) (bVar : Nat) (s : Bool) (bg : QAssign) :
    evalMatrix (mat.map (⟨bVar, s⟩ :: ·)) bg =
      if bg bVar == s then true else evalMatrix mat bg := by
  induction mat with
  | nil => simp [evalMatrix]
  | cons c cs ih =>
      simp only [List.map_cons, evalMatrix, List.all_cons, QClause.eval, List.any_cons, QLit.eval]
      by_cases hb : (bg bVar == s) = true
      · simp only [hb, Bool.true_or, Bool.true_and, ↓reduceIte] at ih ⊢; exact ih
      · simp only [Bool.eq_false_of_ne_true hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        simp only [evalMatrix, QClause.eval, QLit.eval] at ih
        rw [ih]

/-- `evalPrefixAux` over `P` with `bVar ∉ prefixVars P` on `mat.map (⟨bVar, s⟩ :: ·)`. -/
theorem evalPrefixAux_map_cons_lit (P : Prefix) (mat : List QClause) (bVar : Nat) (s : Bool)
    (hb_fresh : bVar ∉ prefixVars P) (bg : QAssign) :
    evalPrefixAux P (mat.map (⟨bVar, s⟩ :: ·)) bg =
      if bg bVar == s then true else evalPrefixAux P mat bg := by
  induction P generalizing bg with
  | nil => exact evalMatrix_map_cons_lit mat bVar s bg
  | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      have hne : bVar ≠ v := fun h => hb_fresh (by simp [prefixVars, h])
      have htl : bVar ∉ prefixVars tl := fun hm => hb_fresh (List.mem_cons_of_mem _ hm)
      cases q <;>
        simp only [evalPrefixAux, ih htl, updateAssign_ne _ hne] <;>
        split <;> simp

/-- `evalPCNF (S.selectorLeftPCNF bVar hb_fresh a) = evalPCNF (S.leftPCNF a)`. -/
theorem SplitPCNF.eval_selectorLeftPCNF_eq (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix) (a : Assignment S.nP) :
    evalPCNF (S.selectorLeftPCNF bVar hb_fresh a) = evalPCNF (S.leftPCNF a) := by
  have hge_b : ∀ v ∈ prefixVars ((.univ, bVar) :: S.privPrefix), S.nP ≤ v := fun v hv =>
    (List.mem_cons.mp hv).elim (fun h => h ▸ hb_ge) (S.priv_ge v)
  dsimp only [evalPCNF, SplitPCNF.selectorLeftPCNF, SplitPCNF.leftPCNF]
  rw [evalPrefixAux_restrictClauseP a ((.univ, bVar) :: S.privPrefix) hge_b,
      evalPrefixAux_restrictClauseP a S.privPrefix S.priv_ge]
  dsimp only [evalPrefixAux]
  rw [evalPrefixAux_map_cons_lit S.privPrefix S.matrixA bVar true hb_fresh,
      evalPrefixAux_map_cons_lit S.privPrefix S.matrixA bVar true hb_fresh]
  simp [updateAssign_self]
  refine evalPrefixAux_congr S.privPrefix S.matrixA fun c hc l hl hnin => ?_
  have hne : l.var ≠ bVar := by
    intro h; subst h
    rcases S.matrixA_vars c hc l hl with hlt | ⟨hm, _⟩
    · omega
    · exact hb_fresh hm
  exact updateAssign_ne _ hne false

/-- `evalPCNF (S.selectorRightPCNF bVar hb_fresh a) = evalPCNF (S.rightPCNF a)`. -/
theorem SplitPCNF.eval_selectorRightPCNF_eq (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix) (a : Assignment S.nP) :
    evalPCNF (S.selectorRightPCNF bVar hb_fresh a) = evalPCNF (S.rightPCNF a) := by
  have hge_b : ∀ v ∈ prefixVars ((.univ, bVar) :: S.privPrefix), S.nP ≤ v := fun v hv =>
    (List.mem_cons.mp hv).elim (fun h => h ▸ hb_ge) (S.priv_ge v)
  dsimp only [evalPCNF, SplitPCNF.selectorRightPCNF, SplitPCNF.rightPCNF]
  rw [evalPrefixAux_restrictClauseP a ((.univ, bVar) :: S.privPrefix) hge_b,
      evalPrefixAux_restrictClauseP a S.privPrefix S.priv_ge]
  dsimp only [evalPrefixAux]
  rw [evalPrefixAux_map_cons_lit S.privPrefix S.matrixB bVar false hb_fresh,
      evalPrefixAux_map_cons_lit S.privPrefix S.matrixB bVar false hb_fresh]
  simp [updateAssign_self]
  refine evalPrefixAux_congr S.privPrefix S.matrixB fun c hc l hl hnin => ?_
  have hne : l.var ≠ bVar := by
    intro h; subst h
    rcases S.matrixB_vars c hc l hl with hlt | ⟨hm, _⟩
    · omega
    · exact hb_fresh hm
  exact updateAssign_ne _ hne true

/-- **BCMS17 General QBF Interpolant Property (`IsQBFInterpolant`):**
A Boolean function `f : Assignment S.nP → Bool` separates `S` iff `f a = false` certifies
`Q q⃗. A(a, q⃗)` false and `f a = true` certifies `Q r⃗. B(a, r⃗)` false (matching BCMS17 Def 3.2:
when `p` is positive-only in `A`, `A` true forces `f a = true` and `B` true forces `f a = false`). -/
def IsQBFInterpolant (S : SplitPCNF) (f : Assignment S.nP → Bool) : Prop :=
  ∀ a : Assignment S.nP,
    (f a = false → evalPCNF (S.leftPCNF a) = false) ∧
    (f a = true → evalPCNF (S.rightPCNF a) = false)

/-- General Boolean circuit `C : InterpCircuit S.nP` is a valid QBF interpolant for `S`. -/
def IsQBFInterpolantCircuit (S : SplitPCNF) (C : InterpCircuit S.nP) : Prop :=
  C.WellFormed ∧ IsQBFInterpolant S C.eval

/-- Negation-free `MonotoneCircuit S.nP` is a valid monotone QBF interpolant for `S`. -/
def IsQBFMonoInterpolantCircuit (S : SplitPCNF) (C : MonotoneCircuit S.nP) : Prop :=
  C.WellFormed ∧ IsQBFInterpolant S C.eval

/-- **Generalized Split Specification for `IR(M)-calc` (`IRSplitSpec`):**
Relaxes private variable disjointness to existential private variables only, allowing shared
universal variables (such as the selector variable `b` in `F^b`) to appear in both `A` and `B`. -/
structure IRSplitSpec where
  nP : Nat
  privPrefix : Prefix
  isR : Nat → Bool
  matrixA : List QClause
  matrixB : List QClause
  priv_nodup : (prefixVars privPrefix).Nodup
  priv_ge : ∀ v ∈ prefixVars privPrefix, nP ≤ v
  matrixA_vars : ∀ c ∈ matrixA, ∀ l ∈ c,
    l.var < nP ∨ (l.var ∈ prefixVars privPrefix ∧
      (isExistVar privPrefix l.var = true → isR l.var = false))
  matrixB_vars : ∀ c ∈ matrixB, ∀ l ∈ c,
    l.var < nP ∨ (l.var ∈ prefixVars privPrefix ∧
      (isExistVar privPrefix l.var = true → isR l.var = true))

/-- Assemble an `IRSplitSpec` into a closed `PCNF`. -/
def IRSplitSpec.toPCNF (S : IRSplitSpec) : PCNF where
  qprefix := pPrefix S.nP ++ S.privPrefix
  matrix := S.matrixA ++ S.matrixB
  wf_prefix := nodup_pPrefix_append S.priv_nodup S.priv_ge
  wf_matrix := by
    intro c hc l hl
    simp only [List.map_append, List.mem_append]
    rw [show (pPrefix S.nP).map Prod.snd = List.range S.nP from prefixVars_pPrefix S.nP]
    rcases List.mem_append.mp hc with hA | hB
    · rcases S.matrixA_vars c hA l hl with hlt | ⟨hm, _⟩
      · exact Or.inl (List.mem_range.mpr hlt)
      · exact Or.inr hm
    · rcases S.matrixB_vars c hB l hl with hlt | ⟨hm, _⟩
      · exact Or.inl (List.mem_range.mpr hlt)
      · exact Or.inr hm

/-- Left restricted sub-QBF of an `IRSplitSpec`. -/
def IRSplitSpec.leftPCNF (S : IRSplitSpec) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix
  matrix := S.matrixA.filterMap (restrictClauseP S.nP a)
  wf_prefix := S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hm, _⟩
      · exact absurd hlt hnotlt
      · exact hm

/-- Right restricted sub-QBF of an `IRSplitSpec`. -/
def IRSplitSpec.rightPCNF (S : IRSplitSpec) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix
  matrix := S.matrixB.filterMap (restrictClauseP S.nP a)
  wf_prefix := S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hm, _⟩
      · exact absurd hlt hnotlt
      · exact hm

/-- Monotonicity predicate for `IRSplitSpec`: `p` appears only positively in `matrixA`. -/
def IRSplitSpec.pPosInA (S : IRSplitSpec) : Prop :=
  ∀ c ∈ S.matrixA, ∀ l ∈ c, l.var < S.nP → l.sign = true

/-- Embed any `SplitPCNF` as an `IRSplitSpec` with identical `.toPCNF`, `.leftPCNF`, `.rightPCNF`. -/
def SplitPCNF.toIRSplitSpec (S : SplitPCNF) : IRSplitSpec where
  nP := S.nP
  privPrefix := S.privPrefix
  isR := S.isR
  matrixA := S.matrixA
  matrixB := S.matrixB
  priv_nodup := S.priv_nodup
  priv_ge := S.priv_ge
  matrixA_vars := fun c hc l hl => (S.matrixA_vars c hc l hl).imp id fun ⟨hm, hnr⟩ => ⟨hm, fun _ => hnr⟩
  matrixB_vars := fun c hc l hl => (S.matrixB_vars c hc l hl).imp id fun ⟨hm, hr⟩ => ⟨hm, fun _ => hr⟩

/-- Embed the selector formula `F^b` of any `SplitPCNF` directly as an `IRSplitSpec` (since `bVar`
is universal, existential variable disjointness is preserved verbatim). -/
def SplitPCNF.toSelectorIRSplitSpec (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix) : IRSplitSpec where
  nP := S.nP
  privPrefix := (.univ, bVar) :: S.privPrefix
  isR := S.isR
  matrixA := S.matrixA.map (⟨bVar, true⟩ :: ·)
  matrixB := S.matrixB.map (⟨bVar, false⟩ :: ·)
  priv_nodup := List.nodup_cons.mpr ⟨hb_fresh, S.priv_nodup⟩
  priv_ge := fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ hb_ge) (S.priv_ge v)
  matrixA_vars := by
    intro c hc l hl
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hlr
    · refine Or.inr ⟨List.mem_cons_self, fun hex => ?_⟩
      simp [isExistVar, quantOf] at hex
    · rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hm, hnr⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, fun _ => hnr⟩
  matrixB_vars := by
    intro c hc l hl
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hlr
    · refine Or.inr ⟨List.mem_cons_self, fun hex => ?_⟩
      simp [isExistVar, quantOf] at hex
    · rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hm, hr⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, fun _ => hr⟩

/-! ## Section 3: General, Monotone, and `F^b` Feasible Interpolation for `LQU+-Res` (Thms 3.3, 3.5, 5.2) -/

/-- Any `LQUPlusDerivable` clause has `ldExistWellFormed Φ.qprefix c = true`. -/
theorem ldExistWellFormed_of_lquPlusDerivable {Φ : PCNF} {c : LDClause}
    (h : LQUPlusDerivable Φ c) : ldExistWellFormed Φ.qprefix c = true := by
  obtain ⟨steps, hne, hval, hlast⟩ := h
  have hgen : ∀ (ss : List LDStep) (prev : List LDClause),
      lquPlusStepsValid Φ prev ss = true →
      (∀ d ∈ prev, (d.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix d = true ∧
        ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) →
      ∀ d ∈ ss.map LDStep.clause, (d.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix d = true ∧
        ∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix := by
    intro ss
    induction ss with
    | nil => intro _ _ _ _ hm; cases hm
    | cons s rest ih =>
        intro prev hv hprev d hd
        simp only [lquPlusStepsValid, Bool.and_eq_true] at hv
        have hs := lquPlusStep_preserves_wf hprev hv.1
        rcases List.mem_cons.mp hd with rfl | hrest
        · exact hs
        · refine ih (prev ++ [s.clause]) hv.2 (fun x hx => ?_) d hrest
          rcases List.mem_append.mp hx with hp | hsing
          · exact hprev x hp
          · exact (List.mem_singleton.mp hsing) ▸ hs
  have hall := hgen steps [] hval (fun _ hm => by cases hm)
  have hmem : c ∈ steps.map LDStep.clause := hlast ▸ List.mem_map_of_mem (List.getLast_mem hne)
  exact (hall c hmem).2.1

/-- Unified split specification for `LQU+-Res`, accommodating both standard split formulas `F`
(`optB = none`, BCMS17 Thms 3.3 & 3.5) and selector formulas `F^b` (`optB = some bVar`,
BCMS17 Thm 5.2(1)–(2)). -/
structure LQUSplitSpec where
  nP : Nat
  privPrefix : Prefix
  optB : Option Nat
  isR : Nat → Bool
  matrixA : List QClause
  matrixB : List QClause
  priv_nodup : (prefixVars privPrefix).Nodup
  priv_ge : ∀ v ∈ prefixVars privPrefix, nP ≤ v
  optB_spec : ∀ b, optB = some b →
    isUnivVar privPrefix b = true ∧ b ∈ prefixVars privPrefix
  matrixA_vars : ∀ c ∈ matrixA, ∀ l ∈ c,
    l.var < nP ∨
    (optB = some l.var ∧ l.sign = true) ∨
    (optB ≠ some l.var ∧ l.var ∈ prefixVars privPrefix ∧ isR l.var = false)
  matrixB_vars : ∀ c ∈ matrixB, ∀ l ∈ c,
    l.var < nP ∨
    (optB = some l.var ∧ l.sign = false) ∨
    (optB ≠ some l.var ∧ l.var ∈ prefixVars privPrefix ∧ isR l.var = true)

/-- Assemble an `LQUSplitSpec` into a closed `PCNF`. -/
def LQUSplitSpec.toPCNF (S : LQUSplitSpec) : PCNF where
  qprefix := pPrefix S.nP ++ S.privPrefix
  matrix := S.matrixA ++ S.matrixB
  wf_prefix := nodup_pPrefix_append S.priv_nodup S.priv_ge
  wf_matrix := by
    intro c hc l hl
    simp only [List.map_append, List.mem_append]
    rw [show (pPrefix S.nP).map Prod.snd = List.range S.nP from prefixVars_pPrefix S.nP]
    rcases List.mem_append.mp hc with hA | hB
    · rcases S.matrixA_vars c hA l hl with hlt | ⟨hb, _⟩ | ⟨_, hm, _⟩
      · exact Or.inl (List.mem_range.mpr hlt)
      · exact Or.inr (S.optB_spec l.var hb).2
      · exact Or.inr hm
    · rcases S.matrixB_vars c hB l hl with hlt | ⟨hb, _⟩ | ⟨_, hm, _⟩
      · exact Or.inl (List.mem_range.mpr hlt)
      · exact Or.inr (S.optB_spec l.var hb).2
      · exact Or.inr hm

/-- Left restricted sub-QBF of an `LQUSplitSpec`. -/
def LQUSplitSpec.leftPCNF (S : LQUSplitSpec) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix
  matrix := S.matrixA.filterMap (restrictClauseP S.nP a)
  wf_prefix := S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hb, _⟩ | ⟨_, hm, _⟩
      · exact absurd hlt hnotlt
      · exact (S.optB_spec l.var hb).2
      · exact hm

/-- Right restricted sub-QBF of an `LQUSplitSpec`. -/
def LQUSplitSpec.rightPCNF (S : LQUSplitSpec) (a : Assignment S.nP) : PCNF where
  qprefix := S.privPrefix
  matrix := S.matrixB.filterMap (restrictClauseP S.nP a)
  wf_prefix := S.priv_nodup
  wf_matrix := by
    intro c hc l hl
    obtain ⟨raw, hraw, hres⟩ := List.mem_filterMap.mp hc
    dsimp only [restrictClauseP] at hres
    by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
    · simp [hsat] at hres
    · simp only [Bool.eq_false_of_ne_true hsat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
      rw [← hres] at hl
      obtain ⟨hlr, hge⟩ := List.mem_filter.mp hl
      have hnotlt : ¬(l.var < S.nP) := by simpa using hge
      rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hb, _⟩ | ⟨_, hm, _⟩
      · exact absurd hlt hnotlt
      · exact (S.optB_spec l.var hb).2
      · exact hm

/-- Monotonicity predicate for `LQUSplitSpec`: `p` appears only positively in `matrixA`. -/
def LQUSplitSpec.pPosInA (S : LQUSplitSpec) : Prop :=
  ∀ c ∈ S.matrixA, ∀ l ∈ c, l.var < S.nP → l.sign = true

/-- Embed any `SplitPCNF` as an `LQUSplitSpec` with `optB = none`. -/
def SplitPCNF.toLQUSplitSpec (S : SplitPCNF) : LQUSplitSpec where
  nP := S.nP
  privPrefix := S.privPrefix
  optB := none
  isR := S.isR
  matrixA := S.matrixA
  matrixB := S.matrixB
  priv_nodup := S.priv_nodup
  priv_ge := S.priv_ge
  optB_spec := fun _ h => by cases h
  matrixA_vars := fun c hc l hl =>
    (S.matrixA_vars c hc l hl).elim Or.inl fun ⟨hm, hnr⟩ => Or.inr (Or.inr ⟨by simp, hm, hnr⟩)
  matrixB_vars := fun c hc l hl =>
    (S.matrixB_vars c hc l hl).elim Or.inl fun ⟨hm, hr⟩ => Or.inr (Or.inr ⟨by simp, hm, hr⟩)

/-- Embed the selector formula `F^b` of any `SplitPCNF` as an `LQUSplitSpec` with `optB = some bVar`. -/
def SplitPCNF.toSelectorLQUSplitSpec (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix) : LQUSplitSpec where
  nP := S.nP
  privPrefix := (.univ, bVar) :: S.privPrefix
  optB := some bVar
  isR := S.isR
  matrixA := S.matrixA.map (⟨bVar, true⟩ :: ·)
  matrixB := S.matrixB.map (⟨bVar, false⟩ :: ·)
  priv_nodup := List.nodup_cons.mpr ⟨hb_fresh, S.priv_nodup⟩
  priv_ge := fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ hb_ge) (S.priv_ge v)
  optB_spec := fun b hb => by
    injection hb with h; subst h
    exact ⟨by simp [isUnivVar, quantOf], List.mem_cons_self⟩
  matrixA_vars := by
    intro c hc l hl
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hlr
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases S.matrixA_vars raw hraw l hlr with hlt | ⟨hm, hnr⟩
      · exact Or.inl hlt
      · have hne : some bVar ≠ some l.var := fun h => by
          injection h with heq; exact hb_fresh (heq ▸ hm)
        exact Or.inr (Or.inr ⟨hne, List.mem_cons_of_mem _ hm, hnr⟩)
  matrixB_vars := by
    intro c hc l hl
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hlr
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases S.matrixB_vars raw hraw l hlr with hlt | ⟨hm, hr⟩
      · exact Or.inl hlt
      · have hne : some bVar ≠ some l.var := fun h => by
          injection h with heq; exact hb_fresh (heq ▸ hm)
        exact Or.inr (Or.inr ⟨hne, List.mem_cons_of_mem _ hm, hr⟩)

/-- Drop all shared `p`-literals (`l.var < nP`) from an `LDClause`. -/
def dropPLD (nP : Nat) (c : LDClause) : LDClause :=
  c.filter fun l => !(decide (l.var < nP))

/-- Single-step general Pudlák–Krajíček / BCMS17 circuit builder for `LQU+-Res` (adding `≤ 3` gates). -/
def lquInterpStep (S : LQUSplitSpec)
    (st : List (InterpGate S.nP) × List (InterpWire S.nP)) (s : LDStep) :
    List (InterpGate S.nP) × List (InterpWire S.nP) :=
  let gates := st.1
  let wires := st.2
  match s with
  | .axiomClause raw =>
      let w := if decide (raw ∈ S.matrixA) then InterpWire.const false else InterpWire.const true
      (gates, wires ++ [w])
  | .univRed _ idx _ =>
      (gates, wires ++ [wires.getD idx (.const false)])
  | .ldResolve piv iL iR _ =>
      let wL := wires.getD iL (.const false)
      let wR := wires.getD iR (.const false)
      if hlt : piv < S.nP then
        let p : Fin S.nP := ⟨piv, hlt⟩
        let k := gates.length
        (gates ++ [.and (.lit p true) wR, .and (.lit p false) wL, .or (.gate k) (.gate (k + 1))],
          wires ++ [.gate (k + 2)])
      else if S.optB == some piv then
        (gates, wires ++ [wL])
      else if S.isR piv then
        (gates ++ [.and wL wR], wires ++ [.gate gates.length])
      else
        (gates ++ [.or wL wR], wires ++ [.gate gates.length])

/-- Extract a general Boolean interpolant circuit (`size ≤ 3 * π.size`) from an `LQUPlusProof`. -/
def extractLQUPlusSpecInterpolant (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF) :
    InterpCircuit S.nP :=
  let st := π.steps.foldl (lquInterpStep S) ([], [])
  { gates := st.1
    output := st.2.getD (π.steps.length - 1) (.const false) }

/-- Single-step monotone BCMS17 circuit builder for `LQU+-Res` (adding `≤ 2` monotone gates). -/
def lquMonoStep (S : LQUSplitSpec)
    (st : List (MonoGate S.nP) × List (MonoWire S.nP)) (s : LDStep) :
    List (MonoGate S.nP) × List (MonoWire S.nP) :=
  let gates := st.1
  let wires := st.2
  match s with
  | .axiomClause raw =>
      let w := if decide (raw ∈ S.matrixA) then MonoWire.const false else MonoWire.const true
      (gates, wires ++ [w])
  | .univRed _ idx _ =>
      (gates, wires ++ [wires.getD idx (.const false)])
  | .ldResolve piv iL iR _ =>
      let wL := wires.getD iL (.const false)
      let wR := wires.getD iR (.const false)
      if hlt : piv < S.nP then
        let p : Fin S.nP := ⟨piv, hlt⟩
        let k := gates.length
        (gates ++ [.or (.var p) wL, .and (.gate k) wR], wires ++ [.gate (k + 1)])
      else if S.optB == some piv then
        (gates, wires ++ [wL])
      else if S.isR piv then
        (gates ++ [.and wL wR], wires ++ [.gate gates.length])
      else
        (gates ++ [.or wL wR], wires ++ [.gate gates.length])

/-- Extract a negation-free monotone interpolant circuit (`size ≤ 2 * π.size`) from an `LQUPlusProof`. -/
def extractLQUPlusSpecMonoInterpolant (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF) :
    MonotoneCircuit S.nP :=
  let st := π.steps.foldl (lquMonoStep S) ([], [])
  { gates := st.1
    output := st.2.getD (π.steps.length - 1) (.const false) }

/-- Side-conditioned shared-literal satisfaction predicate for `LQU+-Res` interpolation:
in monotone mode on the `A`-side (`mono = true, side = false`), only **positive** `p`-literals
with `a(p) = true` qualify; otherwise any `p`-literal satisfied by `a` qualifies. -/
private def lquPSat (nP : Nat) (a : Assignment nP) (mono side : Bool) (c : LDClause) : Prop :=
  if mono && !side then
    ∃ l ∈ c, ∃ hlt : l.var < nP, l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
  else
    ∃ l ∈ c, ∃ hlt : l.var < nP,
      (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)

/-- Unified inductive soundness predicate for a derived `LQU+-Res` clause `c` assigned to `side`
(`false` = `A`-side, `true` = `B`-side) under shared assignment `a`. -/
private def lquSideValid (S : LQUSplitSpec) (a : Assignment S.nP) (mono side : Bool)
    (c : LDClause) : Prop :=
  lquPSat S.nP a mono side c ∨
  ∃ D : LDClause,
    LQUPlusDerivable (if side then S.rightPCNF a else S.leftPCNF a) D ∧
    ldClauseApprox (D.filter (fun l => S.optB != some l.var)) (dropPLD S.nP c) ∧
    ∀ l ∈ D,
      (S.optB = some l.var ∧ l.pol = if side then .neg else .pos) ∨
      (S.optB ≠ some l.var ∧ l.var ∈ prefixVars S.privPrefix ∧ S.isR l.var = side)

/-- `lquPSat` transfers across `ldMergeClauses` when the pivot cannot eliminate the witnessing literal. -/
private theorem lquPSat_ldMergeClauses_left {nP : Nat} {P : Prefix} {a : Assignment nP}
    {mono side : Bool} {cL cR : LDClause} {piv : Nat}
    (hL : lquPSat nP a mono side cL)
    (hkeep : ∀ l ∈ cL, (hlt : l.var < nP) →
      (if mono && !side then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
       else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
      l.var ≠ piv)
    (hcompat : ldResolveCompat (pPrefix nP ++ P) piv cL cR = true) :
    lquPSat nP a mono side (ldMergeClauses cL cR piv) := by
  have hwf_res : ∀ l ∈ cL, l.var < nP → l.var ≠ piv →
      l.pol ≠ .star → ∃ y ∈ ldMergeClauses cL cR piv, y.var = l.var ∧ y.pol = l.pol := by
    intro l hl hlt hne hns
    have hmem : l ∈ cL.filter (fun x => x.var != piv) :=
      List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩
    obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_left cL cR piv l hmem
    refine ⟨y, hy, hyv.symm, ?_⟩
    rcases hyp with hpeq | hstar
    · exact hpeq.symm
    · exfalso
      have hwf_all := ((Bool.and_eq_true _ _).mp hcompat)
      have hwf_L := ((Bool.and_eq_true _ _).mp hwf_all.1).2
      have hwf_R := hwf_all.2
      have hcc_all := ((Bool.and_eq_true _ _).mp hwf_all.1).1
      -- Since `y.var = l.var < nP`, `y.var` is existential in `pPrefix nP ++ P`,
      -- and `ldMergeClauses` can only produce `.star` if two distinct polarities occur across `cL`/`cR`.
      -- Wait: check directly via `mem_normLDClause_support`? No, `.star` arises from merging `l₁, l₂`.
      -- Use `ldResolveCompat` directly via `ldExistWellFormed`:
      have hex_y : isExistVar (pPrefix nP ++ P) l.var = true := by
        simp [isExistVar, quantOf_pPrefix_lt P hlt]
      have h1 : ∀ z ∈ cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv),
          z.var = l.var → z.pol = l.pol := by
        intro z hz hzv
        rcases List.mem_append.mp hz with hzL | hzR
        · have hzL' := (List.mem_filter.mp hzL).1
          have hwfL_l := List.all_eq_true.mp hwf_L l hl
          simp only [hex_y, ↓reduceIte, Bool.and_eq_true] at hwfL_l
          have hz_eq := List.all_eq_true.mp hwfL_l.2 z hzL'
          simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hz_eq
          exact hz_eq.elim (fun h => absurd hzv h) id
        · have hzR' := (List.mem_filter.mp hzR).1
          have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcc_all l hl) z hzR'
          have h1' : (l.var != z.var) = false := by rw [hzv, bne_self_eq_false]
          have h2' : (l.var == piv) = false := beq_false_of_ne hne
          rw [h1', h2'] at hcc
          simp only [Bool.false_eq_true, ↓reduceIte, hex_y, Bool.and_eq_true, beq_iff_eq] at hcc
          exact hcc.2.symm
      have hpol_eq : ∀ (xs acc : LDClause),
          (∀ w ∈ acc, w.var = l.var → w.pol = l.pol) →
          (∀ w ∈ xs, w.var = l.var → w.pol = l.pol) →
          ∀ w ∈ xs.foldl mergeLitInto acc, w.var = l.var → w.pol = l.pol := by
        intro xs
        induction xs with
        | nil => intro acc ha _ w hw hvw; exact ha w hw hvw
        | cons x rest ih =>
            intro acc ha hx w hw hvw
            simp only [List.foldl_cons] at hw
            refine ih (mergeLitInto acc x) (fun u hu huv => ?_)
              (fun u hu => hx u (List.mem_cons_of_mem _ hu)) w hw hvw
            have hxx0 : x.var = l.var → x.pol = l.pol := hx x List.mem_cons_self
            clear ih hw hvw w hx rest
            induction acc with
            | nil =>
                simp [mergeLitInto] at hu; subst hu
                exact hxx0 huv
            | cons hd tl ihA =>
                dsimp only [mergeLitInto] at hu
                by_cases hveq : hd.var = x.var
                · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.mem_cons] at hu
                  rcases hu with rfl | hutl
                  · have hhd : hd.pol = l.pol := ha hd List.mem_cons_self huv
                    have hxx : x.pol = l.pol := hxx0 (hveq.symm.trans huv)
                    rw [hhd, hxx]; cases hl_p : l.pol with
                    | pos => rfl
                    | neg => rfl
                    | star => exact absurd hl_p hns
                  · exact ha u (List.mem_cons_of_mem _ hutl) huv
                · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hu
                  rcases hu with rfl | hutl
                  · exact ha u List.mem_cons_self huv
                  · exact ihA (fun v hv => ha v (List.mem_cons_of_mem _ hv)) hutl
      have hy_pol := hpol_eq _ [] (fun _ hm => by cases hm) h1 y hy hyv.symm
      rw [hstar] at hy_pol; exact hns hy_pol.symm
  dsimp only [lquPSat] at hL ⊢
  split at hL
  · next hcond =>
    simp only [hcond, ↓reduceIte]
    obtain ⟨l, hl, hlt, hpol, ha⟩ := hL
    have hne : l.var ≠ piv := hkeep l hl hlt (by simp [hcond, hpol, ha])
    obtain ⟨y, hy, hyv, hyp⟩ := hwf_res l hl hlt hne (by rw [hpol]; decide)
    exact ⟨y, hy, hyv ▸ hlt, hyp.trans hpol, by simpa [hyv] using ha⟩
  · next hcond =>
    simp only [hcond]
    obtain ⟨l, hl, hlt, hpol⟩ := hL
    have hne : l.var ≠ piv := hkeep l hl hlt (by simp [hcond, hpol])
    have hns : l.pol ≠ .star := hpol.elim (fun h => by rw [h.1]; decide) (fun h => by rw [h.1]; decide)
    obtain ⟨y, hy, hyv, hyp⟩ := hwf_res l hl hlt hne hns
    refine ⟨y, hy, hyv ▸ hlt, ?_⟩
    rcases hpol with ⟨hp, ha⟩ | ⟨hp, ha⟩
    · left; exact ⟨hyp.trans hp, by simpa [hyv] using ha⟩
    · right; exact ⟨hyp.trans hp, by simpa [hyv] using ha⟩

/-- Symmetric right-parent version of `lquPSat_ldMergeClauses_left`. -/
private theorem lquPSat_ldMergeClauses_right {nP : Nat} {P : Prefix} {a : Assignment nP}
    {mono side : Bool} {cL cR : LDClause} {piv : Nat}
    (hR : lquPSat nP a mono side cR)
    (hkeep : ∀ l ∈ cR, (hlt : l.var < nP) →
      (if mono && !side then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
       else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
      l.var ≠ piv)
    (hcompat : ldResolveCompat (pPrefix nP ++ P) piv cL cR = true) :
    lquPSat nP a mono side (ldMergeClauses cL cR piv) := by
  have hwf_res : ∀ l ∈ cR, l.var < nP → l.var ≠ piv →
      l.pol ≠ .star → ∃ y ∈ ldMergeClauses cL cR piv, y.var = l.var ∧ y.pol = l.pol := by
    intro l hl hlt hne hns
    have hmem : l ∈ cR.filter (fun x => x.var != piv) :=
      List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩
    obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_right cL cR piv l hmem
    refine ⟨y, hy, hyv.symm, ?_⟩
    rcases hyp with hpeq | hstar
    · exact hpeq.symm
    · exfalso
      have hwf_all := ((Bool.and_eq_true _ _).mp hcompat)
      have hwf_R := hwf_all.2
      have hcc_all := ((Bool.and_eq_true _ _).mp hwf_all.1).1
      have hex_y : isExistVar (pPrefix nP ++ P) l.var = true := by
        simp [isExistVar, quantOf_pPrefix_lt P hlt]
      have h1 : ∀ z ∈ cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv),
          z.var = l.var → z.pol = l.pol := by
        intro z hz hzv
        rcases List.mem_append.mp hz with hzL | hzR
        · have hzL' := (List.mem_filter.mp hzL).1
          have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcc_all z hzL') l hl
          have h1' : (z.var != l.var) = false := by rw [hzv, bne_self_eq_false]
          have h2' : (z.var == piv) = false := beq_false_of_ne (hzv ▸ hne)
          rw [h1', h2'] at hcc
          simp only [Bool.false_eq_true, ↓reduceIte, hzv, hex_y, Bool.and_eq_true, beq_iff_eq] at hcc
          exact hcc.2
        · have hzR' := (List.mem_filter.mp hzR).1
          have hwfR_l := List.all_eq_true.mp hwf_R l hl
          simp only [hex_y, ↓reduceIte, Bool.and_eq_true] at hwfR_l
          have hz_eq := List.all_eq_true.mp hwfR_l.2 z hzR'
          simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hz_eq
          exact hz_eq.elim (fun h => absurd hzv h) id
      have hpol_eq : ∀ (xs acc : LDClause),
          (∀ w ∈ acc, w.var = l.var → w.pol = l.pol) →
          (∀ w ∈ xs, w.var = l.var → w.pol = l.pol) →
          ∀ w ∈ xs.foldl mergeLitInto acc, w.var = l.var → w.pol = l.pol := by
        intro xs
        induction xs with
        | nil => intro acc ha _ w hw hvw; exact ha w hw hvw
        | cons x rest ih =>
            intro acc ha hx w hw hvw
            simp only [List.foldl_cons] at hw
            refine ih (mergeLitInto acc x) (fun u hu huv => ?_)
              (fun u hu => hx u (List.mem_cons_of_mem _ hu)) w hw hvw
            have hxx0 : x.var = l.var → x.pol = l.pol := hx x List.mem_cons_self
            clear ih hw hvw w hx rest
            induction acc with
            | nil =>
                simp [mergeLitInto] at hu; subst hu
                exact hxx0 huv
            | cons hd tl ihA =>
                dsimp only [mergeLitInto] at hu
                by_cases hveq : hd.var = x.var
                · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.mem_cons] at hu
                  rcases hu with rfl | hutl
                  · have hhd : hd.pol = l.pol := ha hd List.mem_cons_self huv
                    have hxx : x.pol = l.pol := hxx0 (hveq.symm.trans huv)
                    rw [hhd, hxx]; cases hl_p : l.pol with
                    | pos => rfl
                    | neg => rfl
                    | star => exact absurd hl_p hns
                  · exact ha u (List.mem_cons_of_mem _ hutl) huv
                · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hu
                  rcases hu with rfl | hutl
                  · exact ha u List.mem_cons_self huv
                  · exact ihA (fun v hv => ha v (List.mem_cons_of_mem _ hv)) hutl
      have hy_pol := hpol_eq _ [] (fun _ hm => by cases hm) h1 y hy hyv.symm
      rw [hstar] at hy_pol; exact hns hy_pol.symm
  dsimp only [lquPSat] at hR ⊢
  split at hR
  · next hcond =>
    simp only [hcond, ↓reduceIte]
    obtain ⟨l, hl, hlt, hpol, ha⟩ := hR
    have hne : l.var ≠ piv := hkeep l hl hlt (by simp [hcond, hpol, ha])
    obtain ⟨y, hy, hyv, hyp⟩ := hwf_res l hl hlt hne (by rw [hpol]; decide)
    exact ⟨y, hy, hyv ▸ hlt, hyp.trans hpol, by simpa [hyv] using ha⟩
  · next hcond =>
    simp only [hcond]
    obtain ⟨l, hl, hlt, hpol⟩ := hR
    have hne : l.var ≠ piv := hkeep l hl hlt (by simp [hcond, hpol])
    have hns : l.pol ≠ .star := hpol.elim (fun h => by rw [h.1]; decide) (fun h => by rw [h.1]; decide)
    obtain ⟨y, hy, hyv, hyp⟩ := hwf_res l hl hlt hne hns
    refine ⟨y, hy, hyv ▸ hlt, ?_⟩
    rcases hpol with ⟨hp, ha⟩ | ⟨hp, ha⟩
    · left; exact ⟨hyp.trans hp, by simpa [hyv] using ha⟩
    · right; exact ⟨hyp.trans hp, by simpa [hyv] using ha⟩

/-- Core single-step preservation of `lquSideValid` across every `LQU+-Res` inference rule
(unified across general/monotone and `F`/`F^b`). -/
private theorem lquSideValid_step {S : LQUSplitSpec} (a : Assignment S.nP) (mono : Bool)
    (hmono : mono = true → S.pPosInA)
    {prev : List LDClause} {s : LDStep}
    (hv : lquPlusStepValid S.toPCNF prev s = true)
    (vals : Nat → Bool)
    (hprev : ∀ (i : Nat) (hi : i < prev.length), lquSideValid S a mono (vals i) (prev[i]'hi))
    (sideOut : Bool)
    (hwire : match s with
      | .axiomClause raw => sideOut = !decide (raw ∈ S.matrixA)
      | .univRed _ idx _ => sideOut = vals idx
      | .ldResolve piv iL iR _ =>
          if hlt : piv < S.nP then
            if mono then sideOut = ((a ⟨piv, hlt⟩ || vals iL) && vals iR)
            else sideOut = ((a ⟨piv, hlt⟩ && vals iR) || (!a ⟨piv, hlt⟩ && vals iL))
          else if S.optB == some piv then sideOut = vals iL
          else if S.isR piv then sideOut = (vals iL && vals iR)
          else sideOut = (vals iL || vals iR)) :
    lquSideValid S a mono sideOut s.clause := by
  cases s with
  | axiomClause raw =>
      simp only [lquPlusStepValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hmem, hnt⟩ := hv
      dsimp only [LDStep.clause]
      by_cases hA : raw ∈ S.matrixA
      · have hs : sideOut = false := by simp [hA] at hwire; exact hwire
        subst hs
        by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
        · left
          obtain ⟨ql, hql, hqlb⟩ := List.any_eq_true.mp hsat
          by_cases hlt : ql.var < S.nP
          · simp only [hlt, ↓reduceDIte, beq_iff_eq] at hqlb
            have hmemLD := mem_normLDClause_fromQClause_iff hnt ql hql
            dsimp only [lquPSat]
            split
            · next hmc =>
              have hm_t : mono = true := by simpa using hmc
              have hsign : ql.sign = true := hmono hm_t raw hA ql hql hlt
              exact ⟨⟨ql.var, ldPolOfBool ql.sign⟩, hmemLD, hlt, by simp [hsign, ldPolOfBool],
                by simpa [hsign] using hqlb⟩
            · refine ⟨⟨ql.var, ldPolOfBool ql.sign⟩, hmemLD, hlt, ?_⟩
              cases hsgn : ql.sign
              · right; exact ⟨by simp [ldPolOfBool], by simpa [hsgn] using hqlb⟩
              · left; exact ⟨by simp [ldPolOfBool], by simpa [hsgn] using hqlb⟩
          · simp [hlt] at hqlb
        · right
          let raw' := raw.filter (fun l => !(decide (l.var < S.nP)))
          have hmem_left : raw' ∈ (S.leftPCNF a).matrix := by
            refine List.mem_filterMap.mpr ⟨raw, hA, ?_⟩
            simp [restrictClauseP, Bool.eq_false_of_ne_true hsat, raw']
          have hnt' : isNonTaut raw' = true :=
            isNonTaut_of_subset (fun l hl => (List.mem_filter.mp hl).1) hnt
          let D := normLDClause (ldClauseFromQClause raw')
          refine ⟨D, lquPlusDerivable_axiom hmem_left hnt', ?_, ?_⟩
          · intro l hl
            obtain ⟨hlD, _⟩ := List.mem_filter.mp hl
            obtain ⟨ql, hql, rfl⟩ := mem_normLDClause_fromQClause_of_nonTaut hnt' l hlD
            obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql
            exact ⟨⟨ql.var, ldPolOfBool ql.sign⟩,
              List.mem_filter.mpr ⟨mem_normLDClause_fromQClause_iff hnt ql hql_raw, hge⟩,
              rfl, ldPolSub_refl _⟩
          · intro l hl
            obtain ⟨ql, hql, rfl⟩ := mem_normLDClause_fromQClause_of_nonTaut hnt' l hl
            obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql
            have hnotlt : ¬(ql.var < S.nP) := by simpa using hge
            rcases S.matrixA_vars raw hA ql hql_raw with hlt | ⟨hb, hsgn⟩ | ⟨hne, hm, hnr⟩
            · exact absurd hlt hnotlt
            · exact Or.inl ⟨hb, by simp [hsgn, ldPolOfBool]⟩
            · exact Or.inr ⟨hne, hm, hnr⟩
      · have hB : raw ∈ S.matrixB := (List.mem_append.mp hmem).resolve_left hA
        have hs : sideOut = true := by simp [hA] at hwire; exact hwire
        subst hs
        by_cases hsat : raw.any (fun l => if h : l.var < S.nP then a ⟨l.var, h⟩ == l.sign else false) = true
        · left
          obtain ⟨ql, hql, hqlb⟩ := List.any_eq_true.mp hsat
          by_cases hlt : ql.var < S.nP
          · simp only [hlt, ↓reduceDIte, beq_iff_eq] at hqlb
            have hmemLD := mem_normLDClause_fromQClause_iff hnt ql hql
            dsimp only [lquPSat]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨ql.var, ldPolOfBool ql.sign⟩, hmemLD, hlt, ?_⟩
            cases hsgn : ql.sign
            · right; exact ⟨by simp [ldPolOfBool], by simpa [hsgn] using hqlb⟩
            · left; exact ⟨by simp [ldPolOfBool], by simpa [hsgn] using hqlb⟩
          · simp [hlt] at hqlb
        · right
          let raw' := raw.filter (fun l => !(decide (l.var < S.nP)))
          have hmem_right : raw' ∈ (S.rightPCNF a).matrix := by
            refine List.mem_filterMap.mpr ⟨raw, hB, ?_⟩
            simp [restrictClauseP, Bool.eq_false_of_ne_true hsat, raw']
          have hnt' : isNonTaut raw' = true :=
            isNonTaut_of_subset (fun l hl => (List.mem_filter.mp hl).1) hnt
          let D := normLDClause (ldClauseFromQClause raw')
          refine ⟨D, lquPlusDerivable_axiom hmem_right hnt', ?_, ?_⟩
          · intro l hl
            obtain ⟨hlD, _⟩ := List.mem_filter.mp hl
            obtain ⟨ql, hql, rfl⟩ := mem_normLDClause_fromQClause_of_nonTaut hnt' l hlD
            obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql
            exact ⟨⟨ql.var, ldPolOfBool ql.sign⟩,
              List.mem_filter.mpr ⟨mem_normLDClause_fromQClause_iff hnt ql hql_raw, hge⟩,
              rfl, ldPolSub_refl _⟩
          · intro l hl
            obtain ⟨ql, hql, rfl⟩ := mem_normLDClause_fromQClause_of_nonTaut hnt' l hl
            obtain ⟨hql_raw, hge⟩ := List.mem_filter.mp hql
            have hnotlt : ¬(ql.var < S.nP) := by simpa using hge
            rcases S.matrixB_vars raw hB ql hql_raw with hlt | ⟨hb, hsgn⟩ | ⟨hne, hm, hr⟩
            · exact absurd hlt hnotlt
            · exact Or.inl ⟨hb, by simp [hsgn, ldPolOfBool]⟩
            · exact Or.inr ⟨hne, hm, hr⟩
  | univRed u idx c =>
      dsimp only [lquPlusStepValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some c₀ =>
          rw [hget] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨hu_tot, hlev_all⟩, rfl⟩ := hv
          have hidx_lt : idx < prev.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
          have hc₀_eq : prev[idx]'hidx_lt = c₀ := by
            rw [List.getElem?_eq_getElem hidx_lt] at hget; exact Option.some.inj hget
          have hu_priv : isUnivVar S.privPrefix u = true := by
            rwa [LQUSplitSpec.toPCNF, isUnivVar_pPrefix_append S.priv_ge] at hu_tot
          have hu_ge : S.nP ≤ u :=
            S.priv_ge u (mem_vars_of_quantOf_eq_some (by simpa [isUnivVar] using hu_priv))
          subst hwire
          dsimp only [LDStep.clause]
          rcases hc₀_eq ▸ hprev idx hidx_lt with hpsat | ⟨D, hder, happ, hsupp⟩
          · left
            dsimp only [lquPSat] at hpsat ⊢
            split at hpsat
            · next hc =>
              simp only [hc, ↓reduceIte]
              obtain ⟨l, hl, hlt, hp, ha⟩ := hpsat
              exact ⟨l, List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (by omega)⟩, hlt, hp, ha⟩
            · next hc =>
              simp only [hc]
              obtain ⟨l, hl, hlt, hp⟩ := hpsat
              exact ⟨l, List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (by omega)⟩, hlt, hp⟩
          · right
            by_cases huB : S.optB = some u
            · -- `u` is the selector variable `bVar`: `D` unchanged already works since `bVar` is excluded from `happ`!
              refine ⟨D, hder, fun l hl => ?_, hsupp⟩
              obtain ⟨hlD, hnb⟩ := List.mem_filter.mp hl
              obtain ⟨l', hl', hvv, hpp⟩ := happ l hl
              obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
              have hne_u : l'.var ≠ u := fun h => by
                have : S.optB = some l.var := by rw [huB, hvv, h]
                exact (bne_iff_ne.mp hnb) this
              exact ⟨l', List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hne_u⟩, hge'⟩,
                hvv, hpp⟩
            · -- Standard universal variable `u ≠ bVar`: apply `univRed u` to `D`!
              have hD_lev : ∀ l ∈ D, isExistVar S.privPrefix l.var = true →
                  levelOf S.privPrefix l.var < levelOf S.privPrefix u := by
                intro l hl hex
                have hnb : S.optB ≠ some l.var := fun hb => by
                  have hu_l := (S.optB_spec l.var hb).1
                  simp [isUnivVar] at hu_l; simp [isExistVar, hu_l] at hex
                obtain ⟨l', hl', hvv, _⟩ := happ l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnb⟩)
                obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
                have hge_l : S.nP ≤ l.var := by
                  have hnl : ¬(l'.var < S.nP) := by simpa using hge'
                  omega
                have hex_tot : isExistVar S.toPCNF.qprefix l'.var = true := by
                  rw [← hvv, LQUSplitSpec.toPCNF, isExistVar_pPrefix_ge S.privPrefix hge_l]; exact hex
                have h1 := List.all_eq_true.mp hlev_all l' hl'c
                simp only [hex_tot, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
                rw [LQUSplitSpec.toPCNF, levelOf_pPrefix_ge S.privPrefix (hvv ▸ hge_l),
                    levelOf_pPrefix_ge S.privPrefix hu_ge] at h1
                rw [hvv]; omega
              have hPhi_eq : (if vals idx then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
                cases vals idx <;> rfl
              refine ⟨D.filter (fun l => l.var != u),
                lquPlusDerivable_univRed hder (by rw [hPhi_eq]; exact hu_priv)
                  (by rw [hPhi_eq]; exact hD_lev), ?_, ?_⟩
              · intro l hl
                obtain ⟨hlf, hnb⟩ := List.mem_filter.mp hl
                obtain ⟨hlD, hnu⟩ := List.mem_filter.mp hlf
                obtain ⟨l', hl', hvv, hpp⟩ := happ l (List.mem_filter.mpr ⟨hlD, hnb⟩)
                obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
                exact ⟨l', List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hl'c,
                  bne_iff_ne.mpr (hvv ▸ bne_iff_ne.mp hnu)⟩, hge'⟩, hvv, hpp⟩
              · intro l hl; exact hsupp l (List.mem_filter.mp hl).1
  | ldResolve piv iL iR c =>
      dsimp only [lquPlusStepValid] at hv
      cases hgetL : prev[iL]? with
      | none => rw [hgetL] at hv; cases hv
      | some cL =>
          cases hgetR : prev[iR]? with
          | none => rw [hgetL, hgetR] at hv; cases hv
          | some cR =>
              rw [hgetL, hgetR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              obtain ⟨⟨⟨⟨⟨⟨hpiv_mem, hposL⟩, hnegR⟩, hLonly⟩, hRonly⟩, hcompat⟩, rfl⟩ := hv
              have hiL_lt : iL < prev.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetL; cases hgetL
              have hiR_lt : iR < prev.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgetR; cases hgetR
              have hcL_eq : prev[iL]'hiL_lt = cL := by
                rw [List.getElem?_eq_getElem hiL_lt] at hgetL; exact Option.some.inj hgetL
              have hcR_eq : prev[iR]'hiR_lt = cR := by
                rw [List.getElem?_eq_getElem hiR_lt] at hgetR; exact Option.some.inj hgetR
              have hinvL := hcL_eq ▸ hprev iL hiL_lt
              have hinvR := hcR_eq ▸ hprev iR hiR_lt
              dsimp only [LDStep.clause]
              -- Helper: lift left parent's `D_L` when `D_L` has no `piv`-literal (or `piv < nP` or `optB = some piv`).
              have hLiftL : ∀ (sL : Bool),
                  (∀ l ∈ cL, (hlt : l.var < S.nP) →
                    (if mono && !sL then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
                     else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
                    l.var ≠ piv) →
                  (∀ D : LDClause, (∀ l ∈ D, (S.optB = some l.var ∧ l.pol = if sL then .neg else .pos) ∨
                    (S.optB ≠ some l.var ∧ l.var ∈ prefixVars S.privPrefix ∧ S.isR l.var = sL)) →
                    ∀ l ∈ D, S.optB ≠ some l.var → l.var ≠ piv) →
                  lquSideValid S a mono sL cL →
                  lquSideValid S a mono sL (ldMergeClauses cL cR piv) := by
                intro sL hkeepP hnoP hL
                rcases hL with hps | ⟨D, hder, happ, hsupp⟩
                · exact Or.inl (lquPSat_ldMergeClauses_left hps hkeepP hcompat)
                · refine Or.inr ⟨D, hder, fun l hl => ?_, hsupp⟩
                  obtain ⟨hlD, hnb⟩ := List.mem_filter.mp hl
                  obtain ⟨l', hl', hvv, hpp⟩ := happ l hl
                  obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
                  have hne_p : l'.var ≠ piv := hvv ▸ hnoP D hsupp l hlD (bne_iff_ne.mp hnb)
                  obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_left cL cR piv l'
                    (List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hne_p⟩)
                  exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← hyv]; exact hge'⟩,
                    hvv.trans hyv, ldPolSub_trans hpp hyp⟩
              have hLiftR : ∀ (sR : Bool),
                  (∀ l ∈ cR, (hlt : l.var < S.nP) →
                    (if mono && !sR then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
                     else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
                    l.var ≠ piv) →
                  (∀ D : LDClause, (∀ l ∈ D, (S.optB = some l.var ∧ l.pol = if sR then .neg else .pos) ∨
                    (S.optB ≠ some l.var ∧ l.var ∈ prefixVars S.privPrefix ∧ S.isR l.var = sR)) →
                    ∀ l ∈ D, S.optB ≠ some l.var → l.var ≠ piv) →
                  lquSideValid S a mono sR cR →
                  lquSideValid S a mono sR (ldMergeClauses cL cR piv) := by
                intro sR hkeepP hnoP hR
                rcases hR with hps | ⟨D, hder, happ, hsupp⟩
                · exact Or.inl (lquPSat_ldMergeClauses_right hps hkeepP hcompat)
                · refine Or.inr ⟨D, hder, fun l hl => ?_, hsupp⟩
                  obtain ⟨hlD, hnb⟩ := List.mem_filter.mp hl
                  obtain ⟨l', hl', hvv, hpp⟩ := happ l hl
                  obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
                  have hne_p : l'.var ≠ piv := hvv ▸ hnoP D hsupp l hlD (bne_iff_ne.mp hnb)
                  obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_right cL cR piv l'
                    (List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hne_p⟩)
                  exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← hyv]; exact hge'⟩,
                    hvv.trans hyv, ldPolSub_trans hpp hyp⟩
              -- Case split on `piv`: shared `p`, selector `bVar`, `r`-var, or `q`-var.
              by_cases hpiv_p : piv < S.nP
              · simp only [hpiv_p, ↓reduceDIte] at hwire
                have hnoP_p : ∀ (s' : Bool) (D : LDClause),
                    (∀ l ∈ D, (S.optB = some l.var ∧ l.pol = if s' then .neg else .pos) ∨
                      (S.optB ≠ some l.var ∧ l.var ∈ prefixVars S.privPrefix ∧ S.isR l.var = s')) →
                    ∀ l ∈ D, S.optB ≠ some l.var → l.var ≠ piv := fun s' D hsupp l hl hnb => by
                  rcases hsupp l hl with ⟨hb, _⟩ | ⟨_, hm, _⟩
                  · exact absurd hb hnb
                  · have := S.priv_ge l.var hm; omega
                have hkeepL_false : ∀ (sL : Bool), a ⟨piv, hpiv_p⟩ = false →
                    ∀ l ∈ cL, (hlt : l.var < S.nP) →
                      (if mono && !sL then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
                       else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
                      l.var ≠ piv := fun sL haF l hl hlt hcond heq => by
                  have hpolL := List.all_eq_true.mp hLonly l hl
                  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpolL
                  have hpos : l.pol = .pos := hpolL.resolve_left (fun h => h heq)
                  have ha_l : a ⟨l.var, hlt⟩ = false := by
                    have hfin : (⟨l.var, hlt⟩ : Fin S.nP) = ⟨piv, hpiv_p⟩ := Fin.ext heq
                    rw [hfin]; exact haF
                  split at hcond
                  · rw [ha_l] at hcond; cases hcond.2
                  · rcases hcond with ⟨_, h1⟩ | ⟨h2, _⟩
                    · rw [ha_l] at h1; cases h1
                    · rw [hpos] at h2; cases h2
                have hkeepR_true : ∀ (sR : Bool), a ⟨piv, hpiv_p⟩ = true →
                    ∀ l ∈ cR, (hlt : l.var < S.nP) →
                      (if mono && !sR then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
                       else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
                      l.var ≠ piv := fun sR haT l hl hlt hcond heq => by
                  have hpolR := List.all_eq_true.mp hRonly l hl
                  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpolR
                  have hneg : l.pol = .neg := hpolR.resolve_left (fun h => h heq)
                  have ha_l : a ⟨l.var, hlt⟩ = true := by
                    have hfin : (⟨l.var, hlt⟩ : Fin S.nP) = ⟨piv, hpiv_p⟩ := Fin.ext heq
                    rw [hfin]; exact haT
                  split at hcond
                  · rw [hneg] at hcond; cases hcond.1
                  · rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩
                    · rw [hneg] at h1; cases h1
                    · rw [ha_l] at h2; cases h2
                cases mono
                · -- General mode (`mono = false`)
                  simp only [Bool.false_eq_true, ↓reduceIte] at hwire
                  cases haP : a ⟨piv, hpiv_p⟩
                  · have hs : sideOut = vals iL := by simp [haP] at hwire; exact hwire
                    rw [hs]; exact hLiftL (vals iL) (hkeepL_false _ haP) (hnoP_p _) hinvL
                  · have hs : sideOut = vals iR := by simp [haP] at hwire; exact hwire
                    rw [hs]; exact hLiftR (vals iR) (hkeepR_true _ haP) (hnoP_p _) hinvR
                · -- Monotone mode (`mono = true`): `sideOut = (a[piv] || vals iL) && vals iR`
                  simp only [↓reduceIte] at hwire
                  cases haP : a ⟨piv, hpiv_p⟩
                  · cases hvL : vals iL
                    · have hs : sideOut = false := by simp [haP, hvL] at hwire; exact hwire
                      rw [hs]; rw [hvL] at hinvL
                      exact hLiftL false (hkeepL_false false haP) (hnoP_p false) hinvL
                    · cases hvR : vals iR
                      · -- Critical monotone Case 4: `a[piv] = false, vals iL = true, vals iR = false`!
                        have hs : sideOut = false := by simp [haP, hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvR] at hinvR
                        refine hLiftR false (fun l hl hlt hcond heq => ?_) (hnoP_p false) hinvR
                        have hpolR := List.all_eq_true.mp hRonly l hl
                        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hpolR
                        have hneg : l.pol = .neg := hpolR.resolve_left (fun h => h heq)
                        simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hcond
                        rw [hneg] at hcond; cases hcond.1
                      · have hs : sideOut = true := by simp [haP, hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvL] at hinvL
                        exact hLiftL true (hkeepL_false true haP) (hnoP_p true) hinvL
                  · have hs : sideOut = vals iR := by simp [haP] at hwire; exact hwire
                    rw [hs]; exact hLiftR (vals iR) (hkeepR_true _ haP) (hnoP_p _) hinvR
              · simp only [hpiv_p, ↓reduceDIte] at hwire
                have hpiv_ge : S.nP ≤ piv := Nat.le_of_not_lt hpiv_p
                have hkeep_ge : ∀ (s' : Bool) (c' : LDClause) (l : LDLit), l ∈ c' →
                    (hlt : l.var < S.nP) →
                    (if mono && !s' then l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true
                     else (l.pol = .pos ∧ a ⟨l.var, hlt⟩ = true) ∨ (l.pol = .neg ∧ a ⟨l.var, hlt⟩ = false)) →
                    l.var ≠ piv := fun _ _ _ _ hlt _ => by omega
                by_cases hpivB : S.optB = some piv
                · simp only [hpivB, beq_self_eq_true, ↓reduceIte] at hwire
                  rw [hwire]
                  exact hLiftL (vals iL) (hkeep_ge _ _) (fun _ _ l _ hnb heq => hnb (hpivB.trans (by rw [heq]))) hinvL
                · have hneB : (S.optB == some piv) = false := beq_false_of_ne hpivB
                  simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hwire
                  have hpiv_priv : piv ∈ prefixVars S.privPrefix := by
                    simp only [LQUSplitSpec.toPCNF, prefixVars, List.map_append, List.mem_append] at hpiv_mem
                    rw [show (pPrefix S.nP).map Prod.snd = List.range S.nP from prefixVars_pPrefix S.nP] at hpiv_mem
                    exact hpiv_mem.resolve_left (fun hm => by have := List.mem_range.mp hm; omega)
                  -- When both `vals iL = side`, `vals iR = side`, and `S.isR piv = side`, resolve `DL, DR`.
                  have hResolveSame : ∀ (side : Bool), S.isR piv = side →
                      lquSideValid S a mono side cL → lquSideValid S a mono side cR →
                      lquSideValid S a mono side (ldMergeClauses cL cR piv) := by
                    intro side hside hL hR
                    rcases hL with hpsL | ⟨DL, hderL, happL, hsuppL⟩
                    · exact Or.inl (lquPSat_ldMergeClauses_left hpsL (hkeep_ge side cL) hcompat)
                    · rcases hR with hpsR | ⟨DR, hderR, happR, hsuppR⟩
                      · exact Or.inl (lquPSat_ldMergeClauses_right hpsR (hkeep_ge side cR) hcompat)
                      · by_cases hposDL : (⟨piv, .pos⟩ : LDLit) ∈ DL
                        · by_cases hnegDR : (⟨piv, .neg⟩ : LDLit) ∈ DR
                          · have hDL_only : DL.all (fun l => l.var != piv || l.pol == .pos) = true := by
                              rw [List.all_eq_true]; intro l hl
                              by_cases hv : l.var = piv
                              · have hnb : S.optB ≠ some l.var := hv ▸ hpivB
                                obtain ⟨l', hl', hvv, hpp⟩ := happL l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnb⟩)
                                have h1 := List.all_eq_true.mp hLonly l' (List.mem_filter.mp hl').1
                                simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
                                have hp' : l'.pol = .pos := h1.resolve_left (fun h => h (hvv.symm.trans hv))
                                have hp : l.pol = .pos := hpp.elim (·.trans hp') (fun h => by rw [hp'] at h; cases h)
                                simp [hp]
                              · simp [bne_iff_ne.mpr hv]
                            have hDR_only : DR.all (fun l => l.var != piv || l.pol == .neg) = true := by
                              rw [List.all_eq_true]; intro l hl
                              by_cases hv : l.var = piv
                              · have hnb : S.optB ≠ some l.var := hv ▸ hpivB
                                obtain ⟨l', hl', hvv, hpp⟩ := happR l (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hnb⟩)
                                have h1 := List.all_eq_true.mp hRonly l' (List.mem_filter.mp hl').1
                                simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
                                have hp' : l'.pol = .neg := h1.resolve_left (fun h => h (hvv.symm.trans hv))
                                have hp : l.pol = .neg := hpp.elim (·.trans hp') (fun h => by rw [hp'] at h; cases h)
                                simp [hp]
                              · simp [bne_iff_ne.mpr hv]
                            have hPhi_eq : (if side then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
                              cases side <;> rfl
                            have hwfDL : ldExistWellFormed S.privPrefix DL = true :=
                              hPhi_eq ▸ ldExistWellFormed_of_lquPlusDerivable hderL
                            have hwfDR : ldExistWellFormed S.privPrefix DR = true :=
                              hPhi_eq ▸ ldExistWellFormed_of_lquPlusDerivable hderR
                            have hcompatD : ldResolveCompat S.privPrefix piv DL DR = true := by
                              simp only [ldResolveCompat, hwfDL, hwfDR, Bool.and_true, List.all_eq_true]
                              intro l₁ hl₁ l₂ hl₂
                              by_cases hveq : l₁.var = l₂.var
                              · simp only [hveq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                                by_cases hvp : l₂.var = piv
                                · simp [hvp]
                                · simp only [beq_false_of_ne hvp, Bool.false_eq_true, ↓reduceIte]
                                  by_cases hB1 : S.optB = some l₂.var
                                  · have h1p : l₁.pol = if side then .neg else .pos :=
                                      (hsuppL l₁ hl₁).elim (fun h => h.2) (fun h => absurd (hveq ▸ hB1) h.1)
                                    have h2p : l₂.pol = if side then .neg else .pos :=
                                      (hsuppR l₂ hl₂).elim (fun h => h.2) (fun h => absurd hB1 h.1)
                                    have hns : (if side then LDPol.neg else LDPol.pos) ≠ .star := by
                                      cases side <;> decide
                                    by_cases hex : isExistVar S.privPrefix l₂.var = true
                                    · simp [hex, h1p, h2p, hns]
                                    · simp only [Bool.eq_false_of_ne_true hex, Bool.false_eq_true, ↓reduceIte]
                                      split <;> simp [h1p, h2p, hns]
                                  · have hnb1 : S.optB ≠ some l₁.var := fun h => hB1 (hveq ▸ h)
                                    obtain ⟨c₁, hc₁, hv₁, hp₁⟩ :=
                                      happL l₁ (List.mem_filter.mpr ⟨hl₁, bne_iff_ne.mpr hnb1⟩)
                                    obtain ⟨c₂, hc₂, hv₂, hp₂⟩ :=
                                      happR l₂ (List.mem_filter.mpr ⟨hl₂, bne_iff_ne.mpr hB1⟩)
                                    have hcc := List.all_eq_true.mp (List.all_eq_true.mp
                                      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcompat).1).1
                                      c₁ (List.mem_filter.mp hc₁).1) c₂ (List.mem_filter.mp hc₂).1
                                    have hcv : c₁.var = c₂.var := hv₁.symm.trans (hveq.trans hv₂)
                                    have h1c : (c₁.var != c₂.var) = false := by rw [hcv, bne_self_eq_false]
                                    have h2c : (c₁.var == piv) = false := beq_false_of_ne (hv₁ ▸ hveq ▸ hvp)
                                    rw [h1c, h2c] at hcc
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hcc
                                    have hl2_ge : S.nP ≤ l₂.var := by
                                      have : ¬(c₂.var < S.nP) := by simpa using (List.mem_filter.mp hc₂).2
                                      omega
                                    have hex_eq :
                                        isExistVar S.toPCNF.qprefix c₁.var = isExistVar S.privPrefix l₂.var := by
                                      rw [hcv, ← hv₂, LQUSplitSpec.toPCNF, isExistVar_pPrefix_ge S.privPrefix hl2_ge]
                                    by_cases hex : isExistVar S.privPrefix l₂.var = true
                                    · rw [hex_eq] at hcc
                                      simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc ⊢
                                      have hp1' : l₁.pol = c₁.pol := hp₁.elim id (fun h => absurd h hcc.1.1)
                                      have hp2' : l₂.pol = c₂.pol := hp₂.elim id (fun h => absurd h hcc.1.2)
                                      exact ⟨⟨hp1' ▸ hcc.1.1, hp2' ▸ hcc.1.2⟩, hp1'.trans (hcc.2.trans hp2'.symm)⟩
                                    · have hexf := Bool.eq_false_of_ne_true hex
                                      rw [hex_eq, hexf] at hcc
                                      simp only [hexf, Bool.false_eq_true, ↓reduceIte] at hcc ⊢
                                      have hlt_eq : (levelOf S.toPCNF.qprefix c₁.var < levelOf S.toPCNF.qprefix piv) ↔
                                          (levelOf S.privPrefix l₂.var < levelOf S.privPrefix piv) := by
                                        rw [hcv, ← hv₂, LQUSplitSpec.toPCNF,
                                            levelOf_pPrefix_ge S.privPrefix hl2_ge,
                                            levelOf_pPrefix_ge S.privPrefix hpiv_ge]
                                        omega
                                      by_cases hlt : levelOf S.privPrefix l₂.var < levelOf S.privPrefix piv
                                      · have hlt' := hlt_eq.mpr hlt
                                        simp only [hlt, hlt', ↓reduceIte, Bool.and_eq_true,
                                          bne_iff_ne, beq_iff_eq] at hcc ⊢
                                        have hp1' : l₁.pol = c₁.pol := hp₁.elim id (fun h => absurd h hcc.1.1)
                                        have hp2' : l₂.pol = c₂.pol := hp₂.elim id (fun h => absurd h hcc.1.2)
                                        exact ⟨⟨hp1' ▸ hcc.1.1, hp2' ▸ hcc.1.2⟩, hp1'.trans (hcc.2.trans hp2'.symm)⟩
                                      · simp [hlt]
                              · simp [bne_iff_ne.mpr hveq]
                            refine Or.inr ⟨ldMergeClauses DL DR piv,
                              lquPlusDerivable_resolve hderL hderR (by rw [hPhi_eq]; exact hpiv_priv)
                                hposDL hnegDR hDL_only hDR_only (by rw [hPhi_eq]; exact hcompatD), ?_, ?_⟩
                            · intro l hl
                              obtain ⟨hlM, hnb⟩ := List.mem_filter.mp hl
                              have hraw := ldClauseApprox_ldMergeClauses (piv := piv)
                                (cL₁ := DL.filter (fun x => S.optB != some x.var))
                                (cL₂ := dropPLD S.nP cL)
                                (cR₁ := DR.filter (fun x => S.optB != some x.var))
                                (cR₂ := dropPLD S.nP cR) happL happR
                              -- Use `mem_normLDClause_support` on `ldMergeClauses DL DR piv`.
                              obtain ⟨x, hx, hxv, hxp⟩ := mem_normLDClause_support hlM
                              have hnb_x : S.optB ≠ some x.var := hxv.symm ▸ bne_iff_ne.mp hnb
                              have hSub_x : ∀ (cP : LDClause) (happrox_p : ldClauseApprox
                                    (cP.filter (fun z => S.optB != some z.var)) (dropPLD S.nP cL) ∨
                                    ldClauseApprox (cP.filter (fun z => S.optB != some z.var)) (dropPLD S.nP cR)),
                                  x ∈ cP.filter (fun z => z.var != piv) →
                                  ∃ y ∈ dropPLD S.nP (ldMergeClauses cL cR piv),
                                    l.var = y.var ∧ ldPolSub l.pol y.pol := by
                                intro cP happrox_p hxf
                                obtain ⟨hxP, hxne⟩ := List.mem_filter.mp hxf
                                have hne_p : x.var ≠ piv := bne_iff_ne.mp hxne
                                rcases hxp with hpeq | hstar
                                · rcases happrox_p with haL | haR
                                  · obtain ⟨u, hu, huv, hup⟩ := haL x (List.mem_filter.mpr ⟨hxP, bne_iff_ne.mpr hnb_x⟩)
                                    obtain ⟨huc, huge⟩ := List.mem_filter.mp hu
                                    obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_left cL cR piv u
                                      (List.mem_filter.mpr ⟨huc, bne_iff_ne.mpr (huv ▸ hne_p)⟩)
                                    exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← hyv]; exact huge⟩,
                                      hxv.symm.trans (huv.trans hyv), hpeq ▸ ldPolSub_trans hup hyp⟩
                                  · obtain ⟨u, hu, huv, hup⟩ := haR x (List.mem_filter.mpr ⟨hxP, bne_iff_ne.mpr hnb_x⟩)
                                    obtain ⟨huc, huge⟩ := List.mem_filter.mp hu
                                    obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_right cL cR piv u
                                      (List.mem_filter.mpr ⟨huc, bne_iff_ne.mpr (huv ▸ hne_p)⟩)
                                    exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← hyv]; exact huge⟩,
                                      hxv.symm.trans (huv.trans hyv), hpeq ▸ ldPolSub_trans hup hyp⟩
                                · -- `l.pol = .star`: filter commutes with `normLDClause` on variable predicates!
                                  have hcomm : ∀ (xs acc : LDClause) (p : Nat → Bool),
                                      (xs.foldl mergeLitInto acc).filter (fun z => p z.var) =
                                      (xs.filter (fun z => p z.var)).foldl mergeLitInto
                                        (acc.filter (fun z => p z.var)) := by
                                    intro xs
                                    induction xs with
                                    | nil => intro _ _; rfl
                                    | cons x₀ rest ih =>
                                        intro acc p
                                        have h1 : ∀ (ys : LDClause),
                                            (mergeLitInto ys x₀).filter (fun z => p z.var) =
                                            if p x₀.var then mergeLitInto (ys.filter (fun z => p z.var)) x₀
                                            else ys.filter (fun z => p z.var) := by
                                          intro ys
                                          induction ys with
                                          | nil =>
                                              cases hpa : p x₀.var <;> simp [mergeLitInto, hpa]
                                          | cons hd tl ihY =>
                                              dsimp only [mergeLitInto]
                                              by_cases hv : hd.var = x₀.var
                                              · simp only [beq_iff_eq.mpr hv, ↓reduceIte, List.filter_cons]
                                                rw [hv]
                                                cases hpa : p x₀.var
                                                · simp
                                                · simp [mergeLitInto, hv]
                                              · simp only [beq_false_of_ne hv, Bool.false_eq_true,
                                                  ↓reduceIte, List.filter_cons]
                                                by_cases hphd : p hd.var = true
                                                · simp only [hphd, ↓reduceIte, ihY]
                                                  cases hpa : p x₀.var
                                                  · simp
                                                  · simp [mergeLitInto, beq_false_of_ne hv]
                                                · simp only [Bool.eq_false_of_ne_true hphd,
                                                    Bool.false_eq_true, ↓reduceIte, ihY]
                                        simp only [List.foldl_cons, List.filter_cons, ih, h1]
                                        cases hpa : p x₀.var <;> simp
                                  have hmem_filt : l ∈ ldMergeClauses (DL.filter (fun z => S.optB != some z.var))
                                      (DR.filter (fun z => S.optB != some z.var)) piv := by
                                    have hcf := hcomm
                                      (DL.filter (fun z => z.var != piv) ++ DR.filter (fun z => z.var != piv))
                                      [] (fun v => S.optB != some v)
                                    have hl_in : l ∈ (ldMergeClauses DL DR piv).filter
                                        (fun z => S.optB != some z.var) :=
                                      List.mem_filter.mpr ⟨hlM, hnb⟩
                                    dsimp only [ldMergeClauses, normLDClause] at hl_in ⊢
                                    rw [hcf, List.filter_nil, List.filter_append] at hl_in
                                    have hfl : ∀ (C : LDClause),
                                        (C.filter (fun z => z.var != piv)).filter (fun z => S.optB != some z.var) =
                                        (C.filter (fun z => S.optB != some z.var)).filter
                                          (fun z => z.var != piv) := fun C => by
                                      simp only [List.filter_filter, Bool.and_comm]
                                    rw [hfl DL, hfl DR] at hl_in; exact hl_in
                                  obtain ⟨y, hy, hyv, hyp⟩ := hraw l hmem_filt
                                  have hcf2 := hcomm
                                    (cL.filter (fun z => z.var != piv) ++ cR.filter (fun z => z.var != piv))
                                    [] (fun v => !(decide (v < S.nP)))
                                  have hfl2 : ∀ (C : LDClause),
                                      (C.filter (fun z => z.var != piv)).filter (fun z => !(decide (z.var < S.nP))) =
                                      (dropPLD S.nP C).filter (fun z => z.var != piv) := fun C => by
                                    simp only [dropPLD, List.filter_filter, Bool.and_comm]
                                  have hy' : y ∈ dropPLD S.nP (ldMergeClauses cL cR piv) := by
                                    dsimp only [dropPLD, ldMergeClauses, normLDClause] at hy ⊢
                                    rw [hcf2, List.filter_nil, List.filter_append, hfl2 cL, hfl2 cR]
                                    exact hy
                                  exact ⟨y, hy', hyv, hyp⟩
                              rcases List.mem_append.mp hx with hxL | hxR
                              · exact hSub_x DL (Or.inl happL) hxL
                              · exact hSub_x DR (Or.inr happR) hxR
                            · intro l hl
                              obtain ⟨x, hx, hxv, hxp⟩ := mem_normLDClause_support hl
                              have hxS : (S.optB = some x.var ∧ x.pol = if side then .neg else .pos) ∨
                                  (S.optB ≠ some x.var ∧ x.var ∈ prefixVars S.privPrefix ∧ S.isR x.var = side) := by
                                rcases List.mem_append.mp hx with hxL | hxR
                                · exact hsuppL x (List.mem_filter.mp hxL).1
                                · exact hsuppR x (List.mem_filter.mp hxR).1
                              rcases hxS with ⟨hb, hpol⟩ | ⟨hnb, hm, hr⟩
                              · left
                                refine ⟨hxv ▸ hb, ?_⟩
                                -- On `bVar`, both `DL` and `DR` carry `if side then .neg else .pos`.
                                rcases hxp with hp | hst
                                · exact hp.trans hpol
                                · exfalso
                                  have hpol_all : ∀ z ∈ DL.filter (fun z => z.var != piv) ++
                                      DR.filter (fun z => z.var != piv),
                                      z.var = l.var → z.pol = if side then .neg else .pos := fun z hz hzv => by
                                    have hzb : S.optB = some z.var := by rw [hzv, ← hxv]; exact hb
                                    rcases List.mem_append.mp hz with hzL | hzR
                                    · exact (hsuppL z (List.mem_filter.mp hzL).1).elim (·.2) (fun h => absurd hzb h.1)
                                    · exact (hsuppR z (List.mem_filter.mp hzR).1).elim (·.2) (fun h => absurd hzb h.1)
                                  have hmerge_const : ∀ (xs acc : LDClause),
                                      (∀ w ∈ acc, w.var = l.var → w.pol = if side then .neg else .pos) →
                                      (∀ w ∈ xs, w.var = l.var → w.pol = if side then .neg else .pos) →
                                      ∀ w ∈ xs.foldl mergeLitInto acc,
                                        w.var = l.var → w.pol = if side then .neg else .pos := by
                                    intro xs
                                    induction xs with
                                    | nil => intro acc ha _ w hw hvw; exact ha w hw hvw
                                    | cons a rest ih =>
                                        intro acc ha hx w hw hvw
                                        simp only [List.foldl_cons] at hw
                                        refine ih (mergeLitInto acc a) (fun u hu huv => ?_)
                                          (fun u hu => hx u (List.mem_cons_of_mem _ hu)) w hw hvw
                                        have hxx0 : a.var = l.var → a.pol = if side then .neg else .pos :=
                                          hx a List.mem_cons_self
                                        clear ih hw hvw w hx rest
                                        induction acc with
                                        | nil => simp [mergeLitInto] at hu; subst hu; exact hxx0 huv
                                        | cons hd tl ihA =>
                                            dsimp only [mergeLitInto] at hu
                                            by_cases hv : hd.var = a.var
                                            · simp only [beq_iff_eq.mpr hv, ↓reduceIte, List.mem_cons] at hu
                                              rcases hu with rfl | hutl
                                              · rw [ha hd List.mem_cons_self huv, hxx0 (hv.symm.trans huv)]
                                                cases side <;> rfl
                                              · exact ha u (List.mem_cons_of_mem _ hutl) huv
                                            · simp only [beq_false_of_ne hv, Bool.false_eq_true,
                                                ↓reduceIte, List.mem_cons] at hu
                                              rcases hu with rfl | hutl
                                              · exact ha u List.mem_cons_self huv
                                              · exact ihA (fun v hv => ha v (List.mem_cons_of_mem _ hv)) hutl
                                  have hlp := hmerge_const _ [] (fun _ hm => by cases hm) hpol_all l hl rfl
                                  rw [hst] at hlp; cases side <;> cases hlp
                              · exact Or.inr ⟨hxv ▸ hnb, hxv ▸ hm, hxv ▸ hr⟩
                          · -- `⟨piv, .neg⟩ ∉ DR`, so `DR` has no `piv` literal at all!
                            refine Or.inr ⟨DR, hderR, fun l hl => ?_, hsuppR⟩
                            obtain ⟨hlD, hnb⟩ := List.mem_filter.mp hl
                            obtain ⟨l', hl', hvv, hpp⟩ := happR l hl
                            obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
                            have hne_p : l'.var ≠ piv := fun h => by
                              have h1 := List.all_eq_true.mp hRonly l' hl'c
                              simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
                              have hp' : l'.pol = .neg := h1.resolve_left (fun hne => hne h)
                              have hp : l.pol = .neg := hpp.elim (·.trans hp') (fun hs => by rw [hp'] at hs; cases hs)
                              have heq_l : l = ⟨piv, .neg⟩ := by cases l; dsimp at hvv hp; rw [hvv, h, hp]
                              exact hnegDR (heq_l ▸ hlD)
                            obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_right cL cR piv l'
                              (List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hne_p⟩)
                            exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← hyv]; exact hge'⟩,
                              hvv.trans hyv, ldPolSub_trans hpp hyp⟩
                        · -- `⟨piv, .pos⟩ ∉ DL`, so `DL` has no `piv` literal at all!
                          refine Or.inr ⟨DL, hderL, fun l hl => ?_, hsuppL⟩
                          obtain ⟨hlD, hnb⟩ := List.mem_filter.mp hl
                          obtain ⟨l', hl', hvv, hpp⟩ := happL l hl
                          obtain ⟨hl'c, hge'⟩ := List.mem_filter.mp hl'
                          have hne_p : l'.var ≠ piv := fun h => by
                            have h1 := List.all_eq_true.mp hLonly l' hl'c
                            simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
                            have hp' : l'.pol = .pos := h1.resolve_left (fun hne => hne h)
                            have hp : l.pol = .pos := hpp.elim (·.trans hp') (fun hs => by rw [hp'] at hs; cases hs)
                            have heq_l : l = ⟨piv, .pos⟩ := by cases l; dsimp at hvv hp; rw [hvv, h, hp]
                            exact hposDL (heq_l ▸ hlD)
                          obtain ⟨y, hy, hyv, hyp⟩ := ldClauseApprox_ldMergeClauses_left cL cR piv l'
                            (List.mem_filter.mpr ⟨hl'c, bne_iff_ne.mpr hne_p⟩)
                          exact ⟨y, List.mem_filter.mpr ⟨hy, by rw [← hyv]; exact hge'⟩,
                            hvv.trans hyv, ldPolSub_trans hpp hyp⟩
                  cases hR_piv : S.isR piv
                  · -- `q`-pivot (`S.isR piv = false`): `sideOut = vals iL || vals iR`
                    simp only [hR_piv, Bool.false_eq_true, ↓reduceIte] at hwire
                    cases hvL : vals iL
                    · cases hvR : vals iR
                      · have hs : sideOut = false := by simp [hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvL] at hinvL; rw [hvR] at hinvR
                        exact hResolveSame false hR_piv hinvL hinvR
                      · have hs : sideOut = true := by simp [hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvR] at hinvR
                        refine hLiftR true (hkeep_ge true cR) (fun D hsupp l hl hnb heq => ?_) hinvR
                        rcases hsupp l hl with ⟨hb, _⟩ | ⟨_, _, hr⟩
                        · exact hnb hb
                        · rw [heq, hR_piv] at hr; cases hr
                    · have hs : sideOut = true := by simp [hvL] at hwire; exact hwire
                      rw [hs]; rw [hvL] at hinvL
                      refine hLiftL true (hkeep_ge true cL) (fun D hsupp l hl hnb heq => ?_) hinvL
                      rcases hsupp l hl with ⟨hb, _⟩ | ⟨_, _, hr⟩
                      · exact hnb hb
                      · rw [heq, hR_piv] at hr; cases hr
                  · -- `r`-pivot (`S.isR piv = true`): `sideOut = vals iL && vals iR`
                    simp only [hR_piv, ↓reduceIte] at hwire
                    cases hvL : vals iL
                    · have hs : sideOut = false := by simp [hvL] at hwire; exact hwire
                      rw [hs]; rw [hvL] at hinvL
                      refine hLiftL false (hkeep_ge false cL) (fun D hsupp l hl hnb heq => ?_) hinvL
                      rcases hsupp l hl with ⟨hb, _⟩ | ⟨_, _, hr⟩
                      · exact hnb hb
                      · rw [heq, hR_piv] at hr; cases hr
                    · cases hvR : vals iR
                      · have hs : sideOut = false := by simp [hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvR] at hinvR
                        refine hLiftR false (hkeep_ge false cR) (fun D hsupp l hl hnb heq => ?_) hinvR
                        rcases hsupp l hl with ⟨hb, _⟩ | ⟨_, _, hr⟩
                        · exact hnb hb
                        · rw [heq, hR_piv] at hr; cases hr
                      · have hs : sideOut = true := by simp [hvL, hvR] at hwire; exact hwire
                        rw [hs]; rw [hvL] at hinvL; rw [hvR] at hinvR
                        exact hResolveSame true hR_piv hinvL hinvR

/-- Final root deduction: `lquSideValid S a mono side []` implies the corresponding sub-QBF is false. -/
private theorem evalPCNF_false_of_lquSideValid_nil {S : LQUSplitSpec} {a : Assignment S.nP}
    {mono side : Bool} (h : lquSideValid S a mono side []) :
    evalPCNF (if side then S.rightPCNF a else S.leftPCNF a) = false := by
  rcases h with hps | ⟨D, hder, happ, hsupp⟩
  · dsimp only [lquPSat] at hps
    split at hps
    · obtain ⟨_, hm, _⟩ := hps; cases hm
    · obtain ⟨_, hm, _⟩ := hps; cases hm
  · have hfilt_nil : D.filter (fun l => S.optB != some l.var) = [] :=
      ldClauseApprox_nil_iff.mp happ
    cases hopt : S.optB with
    | none =>
        have hD_nil : D = [] := by
          cases D with
          | nil => rfl
          | cons l ls =>
              have hmem : l ∈ (l :: ls).filter (fun l => (none : Option Nat) != some l.var) :=
                List.mem_filter.mpr ⟨List.mem_cons_self, by simp⟩
              rw [hopt] at hfilt_nil; rw [hfilt_nil] at hmem; cases hmem
        exact evalPCNF_false_of_lquPlusDerivable_nil (hD_nil ▸ hder)
    | some bVar =>
        have hall_b : ∀ l ∈ D, l.var = bVar := fun l hl => by
          by_contra hne
          have hmem : l ∈ D.filter (fun x => S.optB != some x.var) :=
            List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr (by rw [hopt]; intro h; injection h with heq; exact hne heq.symm)⟩
          rw [hfilt_nil] at hmem; cases hmem
        have hPhi_eq : (if side then S.rightPCNF a else S.leftPCNF a).qprefix = S.privPrefix := by
          cases side <;> rfl
        have hb_univ : isUnivVar S.privPrefix bVar = true := (S.optB_spec bVar hopt).1
        have hno_ex : ∀ l ∈ D, isExistVar S.privPrefix l.var = true →
            levelOf S.privPrefix l.var < levelOf S.privPrefix bVar := fun l hl hex => by
          rw [hall_b l hl] at hex
          simp [isUnivVar] at hb_univ; simp [isExistVar, hb_univ] at hex
        have hder_nil := lquPlusDerivable_univRed hder (by rw [hPhi_eq]; exact hb_univ)
          (by rw [hPhi_eq]; exact hno_ex)
        have hdrop_nil : D.filter (fun l => l.var != bVar) = [] := by
          rw [List.filter_eq_nil_iff]
          intro l hl; simp [hall_b l hl]
        exact evalPCNF_false_of_lquPlusDerivable_nil (hdrop_nil ▸ hder_nil)

/-- **Unified General Feasible Interpolation for `LQU+-Res` (`lquPlusSpec_feasible_interpolation`):**
Covers both BCMS17 Theorem 3.3 (`optB = none`) and Theorem 5.2(1) (`optB = some bVar`). -/
theorem lquPlusSpec_feasible_interpolation (S : LQUSplitSpec) (π : LQUPlusProof S.toPCNF) :
    let C := extractLQUPlusSpecInterpolant S π
    C.WellFormed ∧ C.size ≤ 3 * π.size ∧
    ∀ a : Assignment S.nP,
      (C.eval a = false → evalPCNF (S.leftPCNF a) = false) ∧
      (C.eval a = true → evalPCNF (S.rightPCNF a) = false) := by
  have hfold : ∀ (ss : List LDStep) (prev : List LDClause)
      (gs : List (InterpGate S.nP)) (ws : List (InterpWire S.nP)),
      lquPlusStepsValid S.toPCNF prev ss = true →
      ws.length = prev.length →
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < prev.length),
        lquSideValid S a false ((ws.getD i (.const false)).eval a (evalInterpGates a gs [])) (prev[i]'hi)) →
      let st := ss.foldl (lquInterpStep S) (gs, ws)
      st.1.length ≤ gs.length + 3 * ss.length ∧
      st.2.length = prev.length + ss.length ∧
      (∀ i (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ ss.map LDStep.clause).length),
        lquSideValid S a false ((st.2.getD i (.const false)).eval a (evalInterpGates a st.1 []))
          (getElem (prev ++ ss.map LDStep.clause) i hi)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev gs ws _ hlen hwfG hwfW hinv
        refine ⟨by simp, by simp [hlen], hwfG, hwfW, fun a i hi => ?_⟩
        simpa using hinv a i (by simpa using hi)
    | cons s rest ih =>
        intro prev gs ws hv hlen hwfG hwfW hinv
        simp only [lquPlusStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hs_val, hrest_val⟩ := hv
        let st1 := lquInterpStep S (gs, ws) s
        have hstep_props :
            st1.1.length ≤ gs.length + 3 ∧
            (∃ ext : List (InterpGate S.nP), st1.1 = gs ++ ext) ∧
            (∃ wNew : InterpWire S.nP, st1.2 = ws ++ [wNew] ∧ wNew.valid st1.1.length = true ∧
              (∀ i (hi : i < st1.1.length), st1.1[i].valid i = true) ∧
              ∀ a : Assignment S.nP,
                lquSideValid S a false (wNew.eval a (evalInterpGates a st1.1 [])) s.clause) := by
          have hw_val : ∀ k, (ws.getD k (.const false)).valid gs.length = true := fun k => by
            by_cases hk : k < ws.length
            · rw [List.getD_eq_getElem _ _ hk]; exact hwfW _ (List.getElem_mem hk)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
          have hStepEval : ∀ (a : Assignment S.nP) (sideOut : Bool),
              (match s with
                | .axiomClause raw => sideOut = !decide (raw ∈ S.matrixA)
                | .univRed _ idx _ => sideOut = (ws.getD idx (.const false)).eval a (evalInterpGates a gs [])
                | .ldResolve piv iL iR _ =>
                    if hlt : piv < S.nP then
                      sideOut = ((a ⟨piv, hlt⟩ && (ws.getD iR (.const false)).eval a (evalInterpGates a gs [])) ||
                        (!a ⟨piv, hlt⟩ && (ws.getD iL (.const false)).eval a (evalInterpGates a gs [])))
                    else if S.optB == some piv then
                      sideOut = (ws.getD iL (.const false)).eval a (evalInterpGates a gs [])
                    else if S.isR piv then
                      sideOut = ((ws.getD iL (.const false)).eval a (evalInterpGates a gs []) &&
                        (ws.getD iR (.const false)).eval a (evalInterpGates a gs []))
                    else
                      sideOut = ((ws.getD iL (.const false)).eval a (evalInterpGates a gs []) ||
                        (ws.getD iR (.const false)).eval a (evalInterpGates a gs []))) →
              lquSideValid S a false sideOut s.clause := fun a sideOut hw =>
            lquSideValid_step a false (fun h => by cases h) hs_val
              (fun i => (ws.getD i (.const false)).eval a (evalInterpGates a gs []))
              (fun i hi => hinv a i hi) sideOut (by cases s <;> simpa using hw)
          cases s with
          | axiomClause raw =>
              refine ⟨by simp [st1, lquInterpStep], ⟨[], by simp [st1, lquInterpStep]⟩,
                _, ⟨rfl, by split <;> rfl, hwfG, fun a => hStepEval a _ (by
                  by_cases hA : raw ∈ S.matrixA <;> simp [hA, InterpWire.eval])⟩⟩
          | univRed u idx c =>
              refine ⟨by simp [st1, lquInterpStep], ⟨[], by simp [st1, lquInterpStep]⟩,
                ws.getD idx (.const false), ⟨rfl, hw_val idx, hwfG, fun a => hStepEval a _ rfl⟩⟩
          | ldResolve piv iL iR c =>
              let wL := ws.getD iL (.const false)
              let wR := ws.getD iR (.const false)
              have hwL : wL.valid gs.length = true := hw_val iL
              have hwR : wR.valid gs.length = true := hw_val iR
              by_cases hlt : piv < S.nP
              · let p : Fin S.nP := ⟨piv, hlt⟩
                let k := gs.length
                let g1 : InterpGate S.nP := .and (.lit p true) wR
                let g2 : InterpGate S.nP := .and (.lit p false) wL
                let g3 : InterpGate S.nP := .or (.gate k) (.gate (k + 1))
                have hst1 : st1 = (gs ++ [g1, g2, g3], ws ++ [.gate (k + 2)]) := by
                  simp [st1, lquInterpStep, hlt, p, k, g1, g2, g3, wL, wR]
                refine ⟨by rw [hst1]; simp, ⟨[g1, g2, g3], by rw [hst1]⟩,
                  .gate (k + 2), ⟨by rw [hst1], by rw [hst1]; simp [InterpWire.valid, k], ?_, fun a => ?_⟩⟩
                · suffices hwf' : ∀ i (hi : i < (gs ++ [g1, g2, g3]).length),
                      (getElem (gs ++ [g1, g2, g3]) i hi).valid i = true by
                    simpa [hst1] using hwf'
                  intro i hi
                  by_cases hik : i < gs.length
                  · rw [List.getElem_append_left hik]; exact hwfG i hik
                  · have hcase : i = k ∨ i = k + 1 ∨ i = k + 2 := by simp at hi; omega
                    rcases hcase with rfl | rfl | rfl
                    · rw [List.getElem_append_right (Nat.le_refl _)]
                      simp only [Nat.sub_self, List.getElem_cons_zero, g1, InterpGate.valid, k, hwR]
                      rfl
                    · rw [List.getElem_append_right (by omega)]
                      have h1 : k + 1 - gs.length = 1 := by omega
                      simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, g2, InterpGate.valid]
                      simp only [InterpWire.valid, Bool.true_and]
                      exact InterpWire.valid_mono (by omega : gs.length ≤ k + 1) hwL
                    · rw [List.getElem_append_right (by omega)]
                      have h2 : k + 2 - gs.length = 2 := by omega
                      simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, g3, InterpGate.valid,
                        InterpWire.valid, Bool.and_eq_true, decide_eq_true_eq]
                      omega
                · rw [hst1]; dsimp only
                  refine hStepEval a _ ?_
                  simp only [hlt, ↓reduceDIte]
                  have hg1_e : g1.eval a (evalInterpGates a gs []) =
                      (a p && wR.eval a (evalInterpGates a gs [])) := by simp [g1, InterpGate.eval, InterpWire.eval]
                  have hg2_e : g2.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])]) =
                      (!a p && wL.eval a (evalInterpGates a gs [])) := by
                    have heq_wL := InterpWire.eval_append a gs [g1] hwL
                    rw [evalInterpGates_append, evalInterpGates_singleton] at heq_wL
                    change ((InterpWire.lit p false).eval a
                        (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])]) &&
                      wL.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])])) =
                      (!a p && wL.eval a (evalInterpGates a gs []))
                    rw [heq_wL]
                    dsimp only [InterpWire.eval]
                    cases a p <;> simp
                  have hg3_e : (InterpWire.gate (k + 2)).eval a (evalInterpGates a (gs ++ [g1, g2, g3]) []) =
                      (g1.eval a (evalInterpGates a gs []) ||
                        g2.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])])) := by
                    have hsplit : gs ++ [g1, g2, g3] = (gs ++ [g1, g2]) ++ [g3] := by simp
                    have hk2 : (gs ++ [g1, g2]).length = k + 2 := by simp [k]
                    rw [hsplit, show InterpWire.gate (k + 2) = InterpWire.gate (gs ++ [g1, g2]).length by rw [hk2]]
                    dsimp only [InterpWire.eval]
                    rw [evalInterpGates_snoc_getD]
                    change ((evalInterpGates a (gs ++ [g1, g2]) []).getD k false ||
                      (evalInterpGates a (gs ++ [g1, g2]) []).getD (k + 1) false) = _
                    have h1 : (evalInterpGates a (gs ++ [g1, g2]) []).getD k false =
                        g1.eval a (evalInterpGates a gs []) := by
                      have hsp1 : gs ++ [g1, g2] = (gs ++ [g1]) ++ [g2] := by simp
                      rw [hsp1, evalInterpGates_append, List.getD_eq_getElem?_getD,
                        evalInterpGates_getElem?_prefix a [g2] _ k (by simp [evalInterpGates_length, k]),
                        ← List.getD_eq_getElem?_getD]
                      exact evalInterpGates_snoc_getD a gs g1
                    have h2 : (evalInterpGates a (gs ++ [g1, g2]) []).getD (k + 1) false =
                        g2.eval a (evalInterpGates a gs [] ++ [g1.eval a (evalInterpGates a gs [])]) := by
                      have hsp1 : gs ++ [g1, g2] = (gs ++ [g1]) ++ [g2] := by simp
                      have hk1 : (gs ++ [g1]).length = k + 1 := by simp [k]
                      rw [hsp1, ← hk1, evalInterpGates_snoc_getD, evalInterpGates_append, evalInterpGates_singleton]
                    rw [h1, h2]
                  rw [hg3_e, hg2_e, hg1_e]
              · by_cases hB : (S.optB == some piv) = true
                · have hst1 : st1 = (gs, ws ++ [wL]) := by simp [st1, lquInterpStep, hlt, hB, wL]
                  refine ⟨by rw [hst1]; simp, ⟨[], by rw [hst1]; simp⟩,
                    wL, ⟨by rw [hst1], by rw [hst1]; exact hwL, by rw [hst1]; exact hwfG, fun a => ?_⟩⟩
                  rw [hst1]; dsimp only
                  exact hStepEval a _ (by simp [hlt, hB, wL])
                · have hBf := Bool.eq_false_of_ne_true hB
                  cases hR : S.isR piv
                  · let g1 : InterpGate S.nP := .or wL wR
                    have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                      simp [st1, lquInterpStep, hlt, hBf, hR, g1, wL, wR]
                    refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                      .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [InterpWire.valid], ?_, fun a => ?_⟩⟩
                    · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                          (getElem (gs ++ [g1]) i hi).valid i = true by
                        simpa [hst1] using hwf'
                      intro i hi
                      by_cases hik : i < gs.length
                      · rw [List.getElem_append_left hik]; exact hwfG i hik
                      · have heq : i = gs.length := by simp at hi; omega
                        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                        simp [g1, InterpGate.valid, hwL, hwR]
                    · rw [hst1]; dsimp only
                      refine hStepEval a _ ?_
                      simp only [hlt, hBf, hR, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [InterpWire.eval]; rw [evalInterpGates_snoc_getD]
                      rfl
                  · let g1 : InterpGate S.nP := .and wL wR
                    have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                      simp [st1, lquInterpStep, hlt, hBf, hR, g1, wL, wR]
                    refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                      .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [InterpWire.valid], ?_, fun a => ?_⟩⟩
                    · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                          (getElem (gs ++ [g1]) i hi).valid i = true by
                        simpa [hst1] using hwf'
                      intro i hi
                      by_cases hik : i < gs.length
                      · rw [List.getElem_append_left hik]; exact hwfG i hik
                      · have heq : i = gs.length := by simp at hi; omega
                        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                        simp [g1, InterpGate.valid, hwL, hwR]
                    · rw [hst1]; dsimp only
                      refine hStepEval a _ ?_
                      simp only [hlt, hBf, hR, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [InterpWire.eval]; rw [evalInterpGates_snoc_getD]
                      rfl
        obtain ⟨hlen1, ⟨ext, hext⟩, wNew, hwNew_eq, hwNew_val, hwfG1, hinv_new⟩ := hstep_props
        have hgs_le : gs.length ≤ st1.1.length := by rw [hext]; simp
        have hwfW1 : ∀ w ∈ st1.2, w.valid st1.1.length = true := by
          intro w hw; rw [hwNew_eq] at hw
          rcases List.mem_append.mp hw with hw_old | hsing
          · exact InterpWire.valid_mono hgs_le (hwfW w hw_old)
          · exact (List.mem_singleton.mp hsing) ▸ hwNew_val
        have hlenW1 : st1.2.length = (prev ++ [s.clause]).length := by
          rw [hwNew_eq]; simp [hlen]
        have hinv1 : ∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ [s.clause]).length),
            lquSideValid S a false ((st1.2.getD i (.const false)).eval a (evalInterpGates a st1.1 []))
              (getElem (prev ++ [s.clause]) i hi) := by
          intro a i hi
          by_cases hip : i < prev.length
          · rw [List.getElem_append_left hip, hwNew_eq,
              List.getD_eq_getElem _ _ (by simp [hlen]; omega),
              List.getElem_append_left (by omega : i < ws.length), hext]
            have hw_i := hwfW (ws[i]'(by omega)) (List.getElem_mem _)
            rw [InterpWire.eval_append a gs ext hw_i]
            have hgetD : ws.getD i (.const false) = ws[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
            rw [← hgetD]; exact hinv a i hip
          · have heq : i = prev.length := by simp at hi; omega
            subst heq
            have hcl : getElem (prev ++ [s.clause]) prev.length hi = s.clause := by simp
            rw [hcl, hwNew_eq, List.getD_eq_getElem _ _ (by simp [hlen])]
            have hwi : getElem (ws ++ [wNew]) prev.length (by simp [hlen]) = wNew := by
              rw [List.getElem_append_right (by omega)]
              simp [hlen]
            rw [hwi]
            exact hinv_new a
        have hrec := ih (prev ++ [s.clause]) st1.1 st1.2 hrest_val hlenW1 hwfG1 hwfW1 hinv1
        have hst1_pair : lquInterpStep S (gs, ws) s = (st1.1, st1.2) := rfl
        simp only [List.foldl_cons, hst1_pair]
        refine ⟨by simp only [List.length_cons]; omega,
          by have := hrec.2.1; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega,
          hrec.2.2.1, hrec.2.2.2.1, fun a i hi => ?_⟩
        have hcongr : prev ++ (s :: rest).map LDStep.clause =
            (prev ++ [s.clause]) ++ rest.map LDStep.clause := by simp [List.append_assoc]
        simpa only [hcongr] using hrec.2.2.2.2 a i (by simpa [hcongr] using hi)
  have hrun := hfold π.steps [] [] [] π.valid rfl (fun _ hi => by cases hi) (fun _ hm => by cases hm)
    (fun _ _ hi => by cases hi)
  let st := π.steps.foldl (lquInterpStep S) ([], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < st.2.length := by
    have := hrun.2.1; simp only [List.length_nil, Nat.zero_add] at this; dsimp only [st]; omega
  have hwf_out : (st.2.getD (π.steps.length - 1) (.const false)).valid st.1.length = true := by
    rw [List.getD_eq_getElem _ _ hlast_lt]; exact hrun.2.2.2.1 _ (List.getElem_mem hlast_lt)
  refine ⟨⟨hwf_out, hrun.2.2.1⟩,
    by simpa [extractLQUPlusSpecInterpolant, InterpCircuit.size, LQUPlusProof.size] using hrun.1,
    fun a => ?_⟩
  have hlast_len : π.steps.length - 1 < ([] ++ π.steps.map LDStep.clause).length := by simp; omega
  have hlast_c : getElem ([] ++ π.steps.map LDStep.clause) (π.steps.length - 1) hlast_len = [] := by
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
  have hvalid_root := hlast_c ▸ hrun.2.2.2.2 a (π.steps.length - 1) hlast_len
  constructor
  · intro hf
    dsimp only [extractLQUPlusSpecInterpolant, InterpCircuit.eval] at hf
    rw [hf] at hvalid_root
    exact evalPCNF_false_of_lquSideValid_nil hvalid_root
  · intro ht
    dsimp only [extractLQUPlusSpecInterpolant, InterpCircuit.eval] at ht
    rw [ht] at hvalid_root
    exact evalPCNF_false_of_lquSideValid_nil hvalid_root

/-- **Unified Monotone Feasible Interpolation for `LQU+-Res` (`lquPlusSpec_monotone_feasible_interpolation`):**
Covers both BCMS17 Theorem 3.5 (`optB = none`) and Theorem 5.2(2) (`optB = some bVar`). -/
theorem lquPlusSpec_monotone_feasible_interpolation (S : LQUSplitSpec) (hpos : S.pPosInA)
    (π : LQUPlusProof S.toPCNF) :
    let C := extractLQUPlusSpecMonoInterpolant S π
    C.WellFormed ∧ C.size ≤ 2 * π.size ∧
    ∀ a : Assignment S.nP,
      (C.eval a = false → evalPCNF (S.leftPCNF a) = false) ∧
      (C.eval a = true → evalPCNF (S.rightPCNF a) = false) := by
  have hfold : ∀ (ss : List LDStep) (prev : List LDClause)
      (gs : List (MonoGate S.nP)) (ws : List (MonoWire S.nP)),
      lquPlusStepsValid S.toPCNF prev ss = true →
      ws.length = prev.length →
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < prev.length),
        lquSideValid S a true ((ws.getD i (.const false)).eval a (evalMonoGates a gs [])) (prev[i]'hi)) →
      let st := ss.foldl (lquMonoStep S) (gs, ws)
      st.1.length ≤ gs.length + 2 * ss.length ∧
      st.2.length = prev.length + ss.length ∧
      (∀ i (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ ss.map LDStep.clause).length),
        lquSideValid S a true ((st.2.getD i (.const false)).eval a (evalMonoGates a st.1 []))
          (getElem (prev ++ ss.map LDStep.clause) i hi)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev gs ws _ hlen hwfG hwfW hinv
        refine ⟨by simp, by simp [hlen], hwfG, hwfW, fun a i hi => ?_⟩
        simpa using hinv a i (by simpa using hi)
    | cons s rest ih =>
        intro prev gs ws hv hlen hwfG hwfW hinv
        simp only [lquPlusStepsValid, Bool.and_eq_true] at hv
        obtain ⟨hs_val, hrest_val⟩ := hv
        let st1 := lquMonoStep S (gs, ws) s
        have hstep_props :
            st1.1.length ≤ gs.length + 2 ∧
            (∃ ext : List (MonoGate S.nP), st1.1 = gs ++ ext) ∧
            (∃ wNew : MonoWire S.nP, st1.2 = ws ++ [wNew] ∧ wNew.valid st1.1.length = true ∧
              (∀ i (hi : i < st1.1.length), st1.1[i].valid i = true) ∧
              ∀ a : Assignment S.nP,
                lquSideValid S a true (wNew.eval a (evalMonoGates a st1.1 [])) s.clause) := by
          have hw_val : ∀ k, (ws.getD k (.const false)).valid gs.length = true := fun k => by
            by_cases hk : k < ws.length
            · rw [List.getD_eq_getElem _ _ hk]; exact hwfW _ (List.getElem_mem hk)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; rfl
          have hStepEval : ∀ (a : Assignment S.nP) (sideOut : Bool),
              (match s with
                | .axiomClause raw => sideOut = !decide (raw ∈ S.matrixA)
                | .univRed _ idx _ => sideOut = (ws.getD idx (.const false)).eval a (evalMonoGates a gs [])
                | .ldResolve piv iL iR _ =>
                    if hlt : piv < S.nP then
                      sideOut = ((a ⟨piv, hlt⟩ || (ws.getD iL (.const false)).eval a (evalMonoGates a gs [])) &&
                        (ws.getD iR (.const false)).eval a (evalMonoGates a gs []))
                    else if S.optB == some piv then sideOut = (ws.getD iL (.const false)).eval a (evalMonoGates a gs [])
                    else if S.isR piv then
                      sideOut = ((ws.getD iL (.const false)).eval a (evalMonoGates a gs []) &&
                        (ws.getD iR (.const false)).eval a (evalMonoGates a gs []))
                    else
                      sideOut = ((ws.getD iL (.const false)).eval a (evalMonoGates a gs []) ||
                        (ws.getD iR (.const false)).eval a (evalMonoGates a gs []))) →
              lquSideValid S a true sideOut s.clause := fun a sideOut hw =>
            lquSideValid_step a true (fun _ => hpos) hs_val
              (fun i => (ws.getD i (.const false)).eval a (evalMonoGates a gs []))
              (fun i hi => hinv a i hi) sideOut (by cases s <;> simpa using hw)
          cases s with
          | axiomClause raw =>
              refine ⟨by simp [st1, lquMonoStep], ⟨[], by simp [st1, lquMonoStep]⟩,
                _, ⟨rfl, by split <;> rfl, hwfG, fun a => hStepEval a _ (by
                  by_cases hA : raw ∈ S.matrixA <;> simp [hA, MonoWire.eval])⟩⟩
          | univRed u idx c =>
              refine ⟨by simp [st1, lquMonoStep], ⟨[], by simp [st1, lquMonoStep]⟩,
                ws.getD idx (.const false), ⟨rfl, hw_val idx, hwfG, fun a => hStepEval a _ rfl⟩⟩
          | ldResolve piv iL iR c =>
              let wL := ws.getD iL (.const false)
              let wR := ws.getD iR (.const false)
              have hwL : wL.valid gs.length = true := hw_val iL
              have hwR : wR.valid gs.length = true := hw_val iR
              by_cases hlt : piv < S.nP
              · let p : Fin S.nP := ⟨piv, hlt⟩
                let k := gs.length
                let g1 : MonoGate S.nP := .or (.var p) wL
                let g2 : MonoGate S.nP := .and (.gate k) wR
                have hst1 : st1 = (gs ++ [g1, g2], ws ++ [.gate (k + 1)]) := by
                  simp [st1, lquMonoStep, hlt, p, k, g1, g2, wL, wR]
                refine ⟨by rw [hst1]; simp, ⟨[g1, g2], by rw [hst1]⟩,
                  .gate (k + 1), ⟨by rw [hst1], by rw [hst1]; simp [MonoWire.valid, k], ?_, fun a => ?_⟩⟩
                · suffices hwf' : ∀ i (hi : i < (gs ++ [g1, g2]).length),
                      (getElem (gs ++ [g1, g2]) i hi).valid i = true by
                    simpa [hst1] using hwf'
                  intro i hi
                  by_cases hik : i < gs.length
                  · rw [List.getElem_append_left hik]; exact hwfG i hik
                  · have hcase : i = k ∨ i = k + 1 := by simp at hi; omega
                    rcases hcase with rfl | rfl
                    · rw [List.getElem_append_right (Nat.le_refl _)]
                      simp only [Nat.sub_self, List.getElem_cons_zero, g1, MonoGate.valid, k, hwL]
                      rfl
                    · rw [List.getElem_append_right (by omega)]
                      have h1 : k + 1 - gs.length = 1 := by omega
                      simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, g2, MonoGate.valid, MonoWire.valid]
                      simp only [Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨by omega, MonoWire.valid_mono (by omega : gs.length ≤ k + 1) hwR⟩
                · rw [hst1]; dsimp only
                  refine hStepEval a _ ?_
                  simp only [hlt, ↓reduceDIte]
                  have hsp : gs ++ [g1, g2] = (gs ++ [g1]) ++ [g2] := by simp
                  have hk1 : (gs ++ [g1]).length = k + 1 := by simp [k]
                  rw [hsp, show MonoWire.gate (k + 1) = MonoWire.gate (gs ++ [g1]).length by rw [hk1]]
                  dsimp only [MonoWire.eval]
                  rw [evalMonoGates_snoc_getD]
                  change ((evalMonoGates a (gs ++ [g1]) []).getD k false &&
                    wR.eval a (evalMonoGates a (gs ++ [g1]) [])) = _
                  rw [evalMonoGates_snoc_getD, MonoWire.eval_append a gs [g1] hwR]
                  rfl
              · by_cases hB : (S.optB == some piv) = true
                · have hst1 : st1 = (gs, ws ++ [wL]) := by simp [st1, lquMonoStep, hlt, hB, wL]
                  refine ⟨by rw [hst1]; simp, ⟨[], by rw [hst1]; simp⟩,
                    wL, ⟨by rw [hst1], by rw [hst1]; exact hwL, by rw [hst1]; exact hwfG, fun a => ?_⟩⟩
                  rw [hst1]; dsimp only
                  exact hStepEval a _ (by simp [hlt, hB, wL])
                · have hBf := Bool.eq_false_of_ne_true hB
                  cases hR : S.isR piv
                  · let g1 : MonoGate S.nP := .or wL wR
                    have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                      simp [st1, lquMonoStep, hlt, hBf, hR, g1, wL, wR]
                    refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                      .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [MonoWire.valid], ?_, fun a => ?_⟩⟩
                    · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                          (getElem (gs ++ [g1]) i hi).valid i = true by
                        simpa [hst1] using hwf'
                      intro i hi
                      by_cases hik : i < gs.length
                      · rw [List.getElem_append_left hik]; exact hwfG i hik
                      · have heq : i = gs.length := by simp at hi; omega
                        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                        simp [g1, MonoGate.valid, hwL, hwR]
                    · rw [hst1]; dsimp only
                      refine hStepEval a _ ?_
                      simp only [hlt, hBf, hR, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [MonoWire.eval]; rw [evalMonoGates_snoc_getD]; rfl
                  · let g1 : MonoGate S.nP := .and wL wR
                    have hst1 : st1 = (gs ++ [g1], ws ++ [.gate gs.length]) := by
                      simp [st1, lquMonoStep, hlt, hBf, hR, g1, wL, wR]
                    refine ⟨by rw [hst1]; simp, ⟨[g1], by rw [hst1]⟩,
                      .gate gs.length, ⟨by rw [hst1], by rw [hst1]; simp [MonoWire.valid], ?_, fun a => ?_⟩⟩
                    · suffices hwf' : ∀ i (hi : i < (gs ++ [g1]).length),
                          (getElem (gs ++ [g1]) i hi).valid i = true by
                        simpa [hst1] using hwf'
                      intro i hi
                      by_cases hik : i < gs.length
                      · rw [List.getElem_append_left hik]; exact hwfG i hik
                      · have heq : i = gs.length := by simp at hi; omega
                        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
                        simp [g1, MonoGate.valid, hwL, hwR]
                    · rw [hst1]; dsimp only
                      refine hStepEval a _ ?_
                      simp only [hlt, hBf, hR, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [MonoWire.eval]; rw [evalMonoGates_snoc_getD]; rfl
        obtain ⟨hlen1, ⟨ext, hext⟩, wNew, hwNew_eq, hwNew_val, hwfG1, hinv_new⟩ := hstep_props
        have hgs_le : gs.length ≤ st1.1.length := by rw [hext]; simp
        have hwfW1 : ∀ w ∈ st1.2, w.valid st1.1.length = true := by
          intro w hw; rw [hwNew_eq] at hw
          rcases List.mem_append.mp hw with hw_old | hsing
          · exact MonoWire.valid_mono hgs_le (hwfW w hw_old)
          · exact (List.mem_singleton.mp hsing) ▸ hwNew_val
        have hlenW1 : st1.2.length = (prev ++ [s.clause]).length := by
          rw [hwNew_eq]; simp [hlen]
        have hinv1 : ∀ (a : Assignment S.nP) (i : Nat) (hi : i < (prev ++ [s.clause]).length),
            lquSideValid S a true ((st1.2.getD i (.const false)).eval a (evalMonoGates a st1.1 []))
              (getElem (prev ++ [s.clause]) i hi) := by
          intro a i hi
          by_cases hip : i < prev.length
          · rw [List.getElem_append_left hip, hwNew_eq,
              List.getD_eq_getElem _ _ (by simp [hlen]; omega),
              List.getElem_append_left (by omega : i < ws.length), hext]
            have hw_i := hwfW (ws[i]'(by omega)) (List.getElem_mem _)
            rw [MonoWire.eval_append a gs ext hw_i]
            have hgetD : ws.getD i (.const false) = ws[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
            rw [← hgetD]; exact hinv a i hip
          · have heq : i = prev.length := by simp at hi; omega
            subst heq
            have hcl : getElem (prev ++ [s.clause]) prev.length hi = s.clause := by simp
            rw [hcl, hwNew_eq, List.getD_eq_getElem _ _ (by simp [hlen])]
            have hwi : getElem (ws ++ [wNew]) prev.length (by simp [hlen]) = wNew := by
              rw [List.getElem_append_right (by omega)]
              simp [hlen]
            rw [hwi]
            exact hinv_new a
        have hrec := ih (prev ++ [s.clause]) st1.1 st1.2 hrest_val hlenW1 hwfG1 hwfW1 hinv1
        have hst1_pair : lquMonoStep S (gs, ws) s = (st1.1, st1.2) := rfl
        simp only [List.foldl_cons, hst1_pair]
        refine ⟨by simp only [List.length_cons]; omega,
          by have := hrec.2.1; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega,
          hrec.2.2.1, hrec.2.2.2.1, fun a i hi => ?_⟩
        have hcongr : prev ++ (s :: rest).map LDStep.clause =
            (prev ++ [s.clause]) ++ rest.map LDStep.clause := by simp [List.append_assoc]
        simpa only [hcongr] using hrec.2.2.2.2 a i (by simpa [hcongr] using hi)
  have hrun := hfold π.steps [] [] [] π.valid rfl (fun _ hi => by cases hi) (fun _ hm => by cases hm)
    (fun _ _ hi => by cases hi)
  let st := π.steps.foldl (lquMonoStep S) ([], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < st.2.length := by
    have := hrun.2.1; simp only [List.length_nil, Nat.zero_add] at this; dsimp only [st]; omega
  have hwf_out : (st.2.getD (π.steps.length - 1) (.const false)).valid st.1.length = true := by
    rw [List.getD_eq_getElem _ _ hlast_lt]; exact hrun.2.2.2.1 _ (List.getElem_mem hlast_lt)
  refine ⟨⟨hwf_out, hrun.2.2.1⟩,
    by simpa [extractLQUPlusSpecMonoInterpolant, MonotoneCircuit.size, LQUPlusProof.size] using hrun.1,
    fun a => ?_⟩
  have hlast_len : π.steps.length - 1 < ([] ++ π.steps.map LDStep.clause).length := by simp; omega
  have hlast_c : getElem ([] ++ π.steps.map LDStep.clause) (π.steps.length - 1) hlast_len = [] := by
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
  have hvalid_root := hlast_c ▸ hrun.2.2.2.2 a (π.steps.length - 1) hlast_len
  constructor
  · intro hf
    dsimp only [extractLQUPlusSpecMonoInterpolant, MonotoneCircuit.eval] at hf
    rw [hf] at hvalid_root
    exact evalPCNF_false_of_lquSideValid_nil hvalid_root
  · intro ht
    dsimp only [extractLQUPlusSpecMonoInterpolant, MonotoneCircuit.eval] at ht
    rw [ht] at hvalid_root
    exact evalPCNF_false_of_lquSideValid_nil hvalid_root

/-- Extract a general Boolean interpolant circuit from an `LQU+-Res` refutation of `S.toPCNF`. -/
def extractLQUPlusInterpolant (S : SplitPCNF) (π : LQUPlusProof S.toPCNF) : InterpCircuit S.nP :=
  extractLQUPlusSpecInterpolant S.toLQUSplitSpec π

/-- Extract a negation-free monotone interpolant circuit from an `LQU+-Res` refutation of `S.toPCNF`. -/
def extractLQUPlusMonoInterpolant (S : SplitPCNF) (π : LQUPlusProof S.toPCNF) : MonotoneCircuit S.nP :=
  extractLQUPlusSpecMonoInterpolant S.toLQUSplitSpec π

/-- **BCMS17 Theorem 3.3 (`lquPlus_feasible_interpolation`):**
Every `LQU+-Res` refutation `π` of a split QBF `S` yields a well-formed Boolean interpolant
circuit of size `≤ 3 * π.size`. -/
theorem lquPlus_feasible_interpolation (S : SplitPCNF) (π : LQUPlusProof S.toPCNF) :
    let C := extractLQUPlusInterpolant S π
    IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size := by
  have h := lquPlusSpec_feasible_interpolation S.toLQUSplitSpec π
  exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- **BCMS17 Theorem 3.5 for `LQU+-Res` (`lquPlus_monotone_feasible_interpolation`):**
When shared variables `p⃗` occur only positively in `A`, every `LQU+-Res` refutation `π` yields
a well-formed negation-free `MonotoneCircuit` interpolant of size `≤ 2 * π.size`. -/
theorem lquPlus_monotone_feasible_interpolation (S : SplitPCNF) (hpos : S.pPosInA)
    (π : LQUPlusProof S.toPCNF) :
    let C := extractLQUPlusMonoInterpolant S π
    IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size := by
  have h := lquPlusSpec_monotone_feasible_interpolation S.toLQUSplitSpec hpos π
  exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- **BCMS17 Theorem 5.2(1) (`lquPlus_selector_feasible_interpolation`):**
From any `LQU+-Res` refutation `π` of the selector reformulation `F^b`, extract a well-formed
Boolean circuit of size `≤ 3 * π.size` computing a valid interpolant / winning `b`-strategy. -/
theorem lquPlus_selector_feasible_interpolation (S : SplitPCNF) (bVar : Nat)
    (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (π : LQUPlusProof (S.toSelectorPCNF bVar hb_ge hb_fresh)) :
    let C := extractLQUPlusSpecInterpolant (S.toSelectorLQUSplitSpec bVar hb_ge hb_fresh) π
    IsQBFInterpolantCircuit S C ∧ C.size ≤ 3 * π.size := by
  have h := lquPlusSpec_feasible_interpolation (S.toSelectorLQUSplitSpec bVar hb_ge hb_fresh) π
  refine ⟨⟨h.1, fun a => ?_⟩, h.2.1⟩
  obtain ⟨h0, h1⟩ := h.2.2 a
  exact ⟨fun hf => (S.eval_selectorLeftPCNF_eq bVar hb_ge hb_fresh a) ▸ h0 hf,
    fun ht => (S.eval_selectorRightPCNF_eq bVar hb_ge hb_fresh a) ▸ h1 ht⟩

/-- **BCMS17 Theorem 5.2(2) (`lquPlus_selector_monotone_feasible_interpolation`):**
When shared variables `p⃗` occur only positively in `A`, any `LQU+-Res` refutation `π` of `F^b`
yields a negation-free `MonotoneCircuit` of size `≤ 2 * π.size` computing the `b`-strategy. -/
theorem lquPlus_selector_monotone_feasible_interpolation (S : SplitPCNF) (hpos : S.pPosInA)
    (bVar : Nat) (hb_ge : S.nP ≤ bVar) (hb_fresh : bVar ∉ prefixVars S.privPrefix)
    (π : LQUPlusProof (S.toSelectorPCNF bVar hb_ge hb_fresh)) :
    let C := extractLQUPlusSpecMonoInterpolant (S.toSelectorLQUSplitSpec bVar hb_ge hb_fresh) π
    IsQBFMonoInterpolantCircuit S C ∧ C.size ≤ 2 * π.size := by
  have hpos_sel : (S.toSelectorLQUSplitSpec bVar hb_ge hb_fresh).pPosInA := by
    intro c hc l hl hlt
    obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_cons.mp hl with rfl | hlr
    · dsimp only [SplitPCNF.toSelectorLQUSplitSpec] at hlt; omega
    · exact hpos raw hraw l hlr hlt
  have h := lquPlusSpec_monotone_feasible_interpolation
    (S.toSelectorLQUSplitSpec bVar hb_ge hb_fresh) hpos_sel π
  refine ⟨⟨h.1, fun a => ?_⟩, h.2.1⟩
  obtain ⟨h0, h1⟩ := h.2.2 a
  exact ⟨fun hf => (S.eval_selectorLeftPCNF_eq bVar hb_ge hb_fresh a) ▸ h0 hf,
    fun ht => (S.eval_selectorRightPCNF_eq bVar hb_ge hb_fresh a) ▸ h1 ht⟩

end PNP.BCMS17QBFResFeasibleInterpolation
