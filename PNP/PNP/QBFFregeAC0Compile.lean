/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFFregeStrategyCore
import PNP.QBFFregeParitySeparation

/-!
# QBF Frege `QEFDerives` Layer & `AC⁰`-Frege Sequent Compilation

Building on `PNP.QBFFregeStrategyCore` and `PNP.QBFFregeParitySeparation`, this module provides
the reusable Hilbert + `∀-red` proof-building combinators (`QEFDerives`) and compiles XOR-free
`AC02Formula` / `AC0Sequent` / `AC0FregeStep` derivations into `Frege + ∀-red` (`QEFDerives` with
empty extension list):

1. **Reusable `QEFDerives` Proof-Building Layer:**
   - `FDerivVarOk`, `QEFDerives`, `QEFDerives.of_fDeriv`, `QEFDerives.of_schema`,
     `QEFDerives.univRed`, `QEFDerives.mp`, `QEFDerives.chain`: `Prop`-valued, choice-free
     (`100%` `[propext, Quot.sound]`) Hilbert + `∀-red` proof-extension combinators with explicit
     formula-size cost accounting, reused by `PNP.QBFFregeHierarchySim` and
     `PNP.QBFFregeGenuineTransfer`.

2. **Compiling `AC02Formula` / `AC0Sequent` & `AC0FregeStep` into `QEFDerives`:**
   - `ac02ToPForm` / `ac0SeqToPForm`: compiles XOR-free `AC02Formula` / `AC0Sequent` into
     implicational `PForm` (`PForm.wrapImp` over `pformOrList`).
   - `ac0FregeStep_to_qefDerives` & `bussDerives_nil_to_qefDerives`: polynomial compilation of
     every `AC0FregeStep` and empty-premise `BussFregePHP.Derives` tree into `QEFDerives`.

## Related Mechanizations

Zero prior formalization of QBF Frege proof calculi, `AC⁰`-Frege-to-`Frege + ∀-red` sequent
compilation, or `C-Frege + ∀-red` strategy extraction exists in Lean, Coq/Rocq, or Isabelle/HOL:
`cslib-frontier` (`Logics/Propositional/QBF/{Arithmetization,Assignment,Blocks}.lean`,
`Computability/Complexity/Classes/Space/TQBF/*`) models QBF syntax and `IP = PSPACE` (`TQBF`),
and Axel Bergström & Tjark Weber's Isabelle AFP entry `QBF_Solver_Verification` (March 2024)
verifies QBF solvers and QDIMACS parsing, with zero QBF proof-complexity overlap.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFFregeAC0Compile

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation

/-! ## Section 1: `QEFDerives`, `TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`, & Full Hierarchy -/

/-- Monotonicity of `PForm.maxVarSucc` under `PForm.subst`. -/
theorem maxVarSucc_subst_le (σ : Nat → PForm) (B : Nat)
    (hσ : ∀ v, (σ v).maxVarSucc ≤ B) :
    ∀ φ : PForm, (φ.subst σ).maxVarSucc ≤ B
  | .var v => hσ v
  | .bot => Nat.zero_le B
  | .imp α β =>
      Nat.max_le.mpr ⟨maxVarSucc_subst_le σ B hσ α, maxVarSucc_subst_le σ B hσ β⟩

/-- All formulas appearing in an `FDeriv` tree stay strictly below variable bound `B`. -/
@[reducible] def FDerivVarOk (B : Nat) {Γ : List PForm} : ∀ {φ : PForm}, FDeriv Γ φ → Prop
  | φ, .hyp _ _ _ => φ.maxVarSucc ≤ B
  | _, .axK _ A B' => A.maxVarSucc ≤ B ∧ B'.maxVarSucc ≤ B
  | _, .axS _ A B' C => A.maxVarSucc ≤ B ∧ B'.maxVarSucc ≤ B ∧ C.maxVarSucc ≤ B
  | _, .axDN _ A => A.maxVarSucc ≤ B
  | _, .mp d₁ d₂ => FDerivVarOk B d₁ ∧ FDerivVarOk B d₂

/-- The conclusion of an `FDerivVarOk B` derivation has `maxVarSucc ≤ B`. -/
theorem fDerivVarOk_goal {B : Nat} {Γ : List PForm} {φ : PForm} {d : FDeriv Γ φ}
    (h : FDerivVarOk B d) : φ.maxVarSucc ≤ B := by
  induction d with
  | hyp _ _ => exact h
  | axK A B' =>
      rcases h with ⟨hA, hB⟩
      exact Nat.max_le.mpr ⟨hA, Nat.max_le.mpr ⟨hB, hA⟩⟩
  | axS A B' C =>
      rcases h with ⟨hA, hB, hC⟩
      exact Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨hA, Nat.max_le.mpr ⟨hB, hC⟩⟩,
         Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hA, hB⟩, Nat.max_le.mpr ⟨hA, hC⟩⟩⟩
  | axDN A =>
      exact Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h, Nat.zero_le B⟩, Nat.zero_le B⟩, h⟩
  | mp _ _ ih₁ _ =>
      exact (Nat.max_le.mp (ih₁ h.1)).2

/-- `FDerivVarOk B` is preserved by context weakening. -/
theorem fDerivVarOk_weaken {B : Nat} {Γ Γ' : List PForm} {hsub : ∀ x ∈ Γ, x ∈ Γ'}
    {φ : PForm} {d : FDeriv Γ φ} (h : FDerivVarOk B d) :
    FDerivVarOk B (d.weaken hsub) := by
  induction d with
  | hyp _ _ => exact h
  | axK _ _ => exact h
  | axS _ _ _ => exact h
  | axDN _ => exact h
  | mp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `FDerivVarOk B` holds for any substitution `d.subst σ` whose range stays below `B`. -/
theorem fDerivVarOk_subst {B : Nat} (σ : Nat → PForm)
    (hσ : ∀ v, (σ v).maxVarSucc ≤ B) {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    FDerivVarOk B (d.subst σ) := by
  induction d with
  | hyp ψ _ => exact maxVarSucc_subst_le σ B hσ ψ
  | axK A B' => exact ⟨maxVarSucc_subst_le σ B hσ A, maxVarSucc_subst_le σ B hσ B'⟩
  | axS A B' C =>
      exact ⟨maxVarSucc_subst_le σ B hσ A, maxVarSucc_subst_le σ B hσ B',
        maxVarSucc_subst_le σ B hσ C⟩
  | axDN A => exact maxVarSucc_subst_le σ B hσ A
  | mp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Variable bound for `PForm.wrapImp Γ φ`. -/
theorem maxVarSucc_wrapImp_le {B : Nat} :
    ∀ {Γ : List PForm} {φ : PForm},
      (∀ ψ ∈ Γ, ψ.maxVarSucc ≤ B) → φ.maxVarSucc ≤ B → (PForm.wrapImp Γ φ).maxVarSucc ≤ B
  | [], _, _, hφ => hφ
  | ψ :: _, _, hΓ, hφ =>
      Nat.max_le.mpr ⟨hΓ ψ List.mem_cons_self,
        maxVarSucc_wrapImp_le (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)) hφ⟩

/-- `FDerivVarOk B` for `fDeriv_id`. -/
theorem fDerivVarOk_id {B : Nat} {Γ : List PForm} {A : PForm} (hA : A.maxVarSucc ≤ B) :
    FDerivVarOk B (fDeriv_id Γ A) := by
  have hAA : (A.imp A).maxVarSucc ≤ B := Nat.max_le.mpr ⟨hA, hA⟩
  exact ⟨⟨⟨hA, hAA, hA⟩, ⟨hA, hAA⟩⟩, ⟨hA, hA⟩⟩

/-- `FDerivVarOk B` for `fDeriv_liftImp`. -/
theorem fDerivVarOk_liftImp {B : Nat} {Γ : List PForm} {H φ : PForm}
    (hH : H.maxVarSucc ≤ B) {d : FDeriv Γ φ} (hd : FDerivVarOk B d) :
    FDerivVarOk B (fDeriv_liftImp H d) :=
  ⟨⟨fDerivVarOk_goal hd, hH⟩, hd⟩

/-- `FDerivVarOk B` for `fDeriv_comp`. -/
theorem fDerivVarOk_comp {B : Nat} {Γ : List PForm} {A B' C : PForm}
    {d₁ : FDeriv Γ (B'.imp C)} {d₂ : FDeriv Γ (A.imp B')}
    (h₁ : FDerivVarOk B d₁) (h₂ : FDerivVarOk B d₂) :
    FDerivVarOk B (fDeriv_comp d₁ d₂) := by
  have hBC := fDerivVarOk_goal h₁
  have hAB := fDerivVarOk_goal h₂
  have hB' : B'.maxVarSucc ≤ B := (Nat.max_le.mp hBC).1
  have hC : C.maxVarSucc ≤ B := (Nat.max_le.mp hBC).2
  have hA : A.maxVarSucc ≤ B := (Nat.max_le.mp hAB).1
  exact ⟨⟨⟨hA, hB', hC⟩, fDerivVarOk_liftImp hA h₁⟩, h₂⟩

/-- `FDerivVarOk B` for `fDeriv_wrapImp_lift`. -/
theorem fDerivVarOk_wrapImp_lift {B : Nat} {Δ Γ : List PForm} {φ : PForm}
    (hΓ : ∀ ψ ∈ Γ, ψ.maxVarSucc ≤ B) {d : FDeriv Δ φ} (hd : FDerivVarOk B d) :
    FDerivVarOk B (fDeriv_wrapImp_lift Δ Γ d) := by
  induction Γ with
  | nil => exact hd
  | cons H Γ' ih =>
      exact fDerivVarOk_liftImp (hΓ H List.mem_cons_self)
        (ih (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))

/-- `FDerivVarOk B` for `fDeriv_wrapImp_head`. -/
theorem fDerivVarOk_wrapImp_head {B : Nat} {Δ Γ : List PForm} {H : PForm}
    (hH : H.maxVarSucc ≤ B) (hΓ : ∀ ψ ∈ Γ, ψ.maxVarSucc ≤ B) :
    FDerivVarOk B (fDeriv_wrapImp_head Δ Γ H) := by
  induction Γ with
  | nil => exact fDerivVarOk_id hH
  | cons K Γ' ih =>
      have hK : K.maxVarSucc ≤ B := hΓ K List.mem_cons_self
      have hΓ' : ∀ ψ ∈ Γ', ψ.maxVarSucc ≤ B := fun x hx => hΓ x (List.mem_cons_of_mem _ hx)
      have hW : (PForm.wrapImp Γ' H).maxVarSucc ≤ B := maxVarSucc_wrapImp_le hΓ' hH
      exact fDerivVarOk_comp ⟨hW, hK⟩ (ih hΓ')

/-- `FDerivVarOk B` for `fDeriv_wrapImp_mem`. -/
theorem fDerivVarOk_wrapImp_mem {B : Nat} {Δ Γ : List PForm} {ψ : PForm}
    (hmem : ψ ∈ Γ) (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ B) :
    FDerivVarOk B (fDeriv_wrapImp_mem Δ Γ ψ hmem) := by
  induction Γ with
  | nil => cases hmem
  | cons H Γ' ih =>
      dsimp only [fDeriv_wrapImp_mem]
      by_cases hEq : ψ = H
      · subst hEq
        simp only [↓reduceDIte]
        exact fDerivVarOk_wrapImp_head (hΓ _ List.mem_cons_self)
          (fun x hx => hΓ x (List.mem_cons_of_mem _ hx))
      · simp only [hEq, ↓reduceDIte]
        exact fDerivVarOk_liftImp (hΓ H List.mem_cons_self)
          (ih ((List.mem_cons.mp hmem).resolve_left hEq)
            (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))

/-- `FDerivVarOk B` for `fDeriv_wrapImp_mp_schema`. -/
theorem fDerivVarOk_wrapImp_mp_schema {B : Nat} {Δ Γ : List PForm} {P Q : PForm}
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ B) (hP : P.maxVarSucc ≤ B) (hQ : Q.maxVarSucc ≤ B) :
    FDerivVarOk B (fDeriv_wrapImp_mp_schema Δ Γ P Q) := by
  induction Γ with
  | nil => exact fDerivVarOk_id (Nat.max_le.mpr ⟨hP, hQ⟩)
  | cons H Γ' ih =>
      have hH : H.maxVarSucc ≤ B := hΓ H List.mem_cons_self
      have hΓ' : ∀ x ∈ Γ', x.maxVarSucc ≤ B := fun x hx => hΓ x (List.mem_cons_of_mem _ hx)
      have hWP : (PForm.wrapImp Γ' P).maxVarSucc ≤ B := maxVarSucc_wrapImp_le hΓ' hP
      have hWQ : (PForm.wrapImp Γ' Q).maxVarSucc ≤ B := maxVarSucc_wrapImp_le hΓ' hQ
      have hWPQ : (PForm.wrapImp Γ' (P.imp Q)).maxVarSucc ≤ B :=
        maxVarSucc_wrapImp_le hΓ' (Nat.max_le.mpr ⟨hP, hQ⟩)
      exact fDerivVarOk_comp ⟨hH, hWP, hWQ⟩
        ⟨⟨hH, hWPQ, Nat.max_le.mpr ⟨hWP, hWQ⟩⟩, fDerivVarOk_liftImp hH (ih hΓ')⟩

/-- `FDerivVarOk B` for `fDeriv_multi_deduction`. -/
theorem fDerivVarOk_multi_deduction {B : Nat} {Γ Δ : List PForm} {φ : PForm}
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ B) {d : FDeriv (Γ ++ Δ) φ} (hd : FDerivVarOk B d) :
    FDerivVarOk B (fDeriv_multi_deduction Γ Δ d) := by
  induction d with
  | hyp ψ hm =>
      dsimp only [fDeriv_multi_deduction]
      split
      next hmem => exact fDerivVarOk_wrapImp_mem hmem hΓ
      next => exact fDerivVarOk_wrapImp_lift hΓ hd
  | axK _ _ => exact fDerivVarOk_wrapImp_lift hΓ hd
  | axS _ _ _ => exact fDerivVarOk_wrapImp_lift hΓ hd
  | axDN _ => exact fDerivVarOk_wrapImp_lift hΓ hd
  | mp d₁ d₂ ih₁ ih₂ =>
      have hPQ := fDerivVarOk_goal hd.1
      exact ⟨⟨fDerivVarOk_wrapImp_mp_schema hΓ (Nat.max_le.mp hPQ).1 (Nat.max_le.mp hPQ).2,
        ih₁ hd.1⟩, ih₂ hd.2⟩

/-- **Prop-valued `QEF` Derivability with Formula-Size Cost (`QEFDerives`):**
every valid `QEFStep` trace already containing `avail` extends to contain `φ` with added total
formula size at most `cost`. Being `Prop`-valued prevents kernel proof-term blowup while staying
100% `[propext, Quot.sound]` choice-free. -/
def QEFDerives (Φ : PCNF) (base : Nat) (defs : List PForm)
    (avail : List PForm) (φ : PForm) (cost : Nat) : Prop :=
  ∀ pre : List QEFStep,
    qefStepsValid Φ base defs [] pre = true →
    (∀ ψ ∈ avail, ψ ∈ pre.map QEFStep.formula) →
    ∃ ext : List QEFStep,
      qefStepsValid Φ base defs [] (pre ++ ext) = true ∧
      PForm.listFormSize (ext.map QEFStep.formula) ≤ cost ∧
      φ ∈ (pre ++ ext).map QEFStep.formula

/-- Monotonicity of `QEFDerives` in available lines and formula-size cost. -/
theorem QEFDerives.mono {Φ : PCNF} {base : Nat} {defs : List PForm}
    {avail avail' : List PForm} {φ : PForm} {c c' : Nat}
    (h : QEFDerives Φ base defs avail φ c) (hav : ∀ ψ ∈ avail, ψ ∈ avail') (hc : c ≤ c') :
    QEFDerives Φ base defs avail' φ c' := by
  intro pre hv hpre
  obtain ⟨ext, hv', hsz, hmem⟩ := h pre hv (fun ψ hψ => hpre ψ (hav ψ hψ))
  exact ⟨ext, hv', Nat.le_trans hsz hc, hmem⟩

/-- Any formula already in `avail` is derivable in `QEFDerives` at zero cost. -/
theorem QEFDerives.of_avail {Φ : PCNF} {base : Nat} {defs avail : List PForm} {φ : PForm}
    (hmem : φ ∈ avail) : QEFDerives Φ base defs avail φ 0 := by
  intro pre hv hpre
  exact ⟨[], by rw [List.append_nil]; exact hv, Nat.le_refl 0,
    by rw [List.append_nil]; exact hpre φ hmem⟩

/-- Modus ponens inside `QEFDerives`. -/
theorem QEFDerives.mp {Φ : PCNF} {base : Nat} {defs avail : List PForm} {A B : PForm}
    {c₁ c₂ : Nat}
    (h₁ : QEFDerives Φ base defs avail (A.imp B) c₁)
    (h₂ : QEFDerives Φ base defs avail A c₂)
    (hB_var : B.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail B (c₁ + c₂ + B.formSize) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  have hpre₁ : ∀ ψ ∈ avail, ψ ∈ (pre ++ ext₁).map QEFStep.formula := fun ψ hψ => by
    rw [List.map_append]; exact List.mem_append_left _ (hpre ψ hψ)
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hpre₁
  have hm₁' : A.imp B ∈ (pre ++ ext₁ ++ ext₂).map QEFStep.formula := by
    rw [List.map_append]; exact List.mem_append_left _ hm₁
  obtain ⟨i₁, hi₁⟩ := List.getElem?_of_mem hm₁'
  obtain ⟨i₂, hi₂⟩ := List.getElem?_of_mem hm₂
  let σ : Nat → PForm := fun v => if v = 0 then A else B
  let s : QEFStep := .prop (.rule 3 [i₁, i₂] σ)
  have hs_form : s.formula = B := rfl
  have hs_val : s.isValid Φ base defs ((pre ++ ext₁ ++ ext₂).map QEFStep.formula) = true := by
    have hlt₁ : i₁ < ((pre ++ ext₁ ++ ext₂).map QEFStep.formula).length :=
      (List.getElem?_eq_some_iff.mp hi₁).1
    have hlt₂ : i₂ < ((pre ++ ext₁ ++ ext₂).map QEFStep.formula).length :=
      (List.getElem?_eq_some_iff.mp hi₂).1
    have hgd₁ : ((pre ++ ext₁ ++ ext₂).map QEFStep.formula).getD i₁ PForm.bot = A.imp B := by
      rw [List.getD_eq_getElem?_getD, hi₁]; rfl
    have hgd₂ : ((pre ++ ext₁ ++ ext₂).map QEFStep.formula).getD i₂ PForm.bot = A := by
      rw [List.getD_eq_getElem?_getD, hi₂]; rfl
    dsimp only [s, QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      show (3 : Nat) < 4 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
      pformLang, PForm.subst, σ, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, hgd₁, hgd₂,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, ⟨decide_eq_true hlt₁, trivial⟩, ⟨decide_eq_true hlt₂, trivial⟩⟩, hB_var⟩
  refine ⟨ext₁ ++ ext₂ ++ [s], ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc, qefStepsValid_append, hv₂, Bool.true_and,
      qefRun_nil_eq_map]
    simp only [qefStepsValid, hs_val, Bool.and_true]
  · rw [List.map_append, List.map_append, PForm.listFormSize_append, PForm.listFormSize_append]
    have hss : PForm.listFormSize ([s].map QEFStep.formula) = B.formSize := by
      simp only [List.map_singleton, PForm.listFormSize, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hs_form]; omega
    omega
  · rw [← List.append_assoc, ← List.append_assoc, List.map_append, List.map_singleton]
    exact List.mem_append_right _ (by rw [hs_form]; exact List.mem_singleton.mpr rfl)

/-- Compile any `FDerivVarOk`-bounded Hilbert `FDeriv` tree into `QEFDerives`. -/
theorem QEFDerives.of_fDeriv {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {φ : PForm} (d : FDeriv (avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ)) φ)
    (hok : FDerivVarOk (base + defs.length) d) :
    QEFDerives Φ base defs avail φ d.treeSize := by
  induction d with
  | hyp ψ hm =>
      intro pre hv hpre
      rcases List.mem_append.mp hm with hav | hax
      · exact ⟨[], by rw [List.append_nil]; exact hv, Nat.zero_le _,
          by rw [List.append_nil]; exact hpre ψ hav⟩
      · let s : QEFStep := .prop (.hyp ψ)
        have hs_val : s.isValid Φ base defs (pre.map QEFStep.formula) = true := by
          dsimp only [s, QEFStep.isValid, GenFregeStep.isValid, GenFregeStep.formula]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hax, decide_eq_true hok⟩
        refine ⟨[s], ?_, ?_, ?_⟩
        · rw [qefStepsValid_append, hv, Bool.true_and, qefRun_nil_eq_map]
          simp only [qefStepsValid, hs_val, Bool.and_true]
        · simp only [List.map_singleton, PForm.listFormSize, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, s, QEFStep.formula, GenFregeStep.formula,
            FDeriv.treeSize]; omega
        · rw [List.map_append, List.map_singleton]
          exact List.mem_append_right _ List.mem_cons_self
  | axK A B' =>
      intro pre hv _
      let σ : Nat → PForm := fun v => if v = 0 then A else B'
      let s : QEFStep := .prop (.rule 0 [] σ)
      have hs_form : s.formula = A.imp (B'.imp A) := rfl
      have hs_val : s.isValid Φ base defs (pre.map QEFStep.formula) = true := by
        dsimp only [s, QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          show (0 : Nat) < 4 by decide, ↓reduceDIte, List.getElem_cons_zero,
          List.zip_nil_right, List.all_nil, Bool.and_true, pformLang, PForm.subst, σ,
          ↓reduceIte, show (1 : Nat) ≠ 0 by decide, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, fDerivVarOk_goal (d := FDeriv.axK _ A B') hok⟩
      refine ⟨[s], ?_, ?_, ?_⟩
      · rw [qefStepsValid_append, hv, Bool.true_and, qefRun_nil_eq_map]
        simp only [qefStepsValid, hs_val, Bool.and_true]
      · simp only [List.map_singleton, PForm.listFormSize, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hs_form, FDeriv.treeSize]; omega
      · rw [List.map_append, List.map_singleton, hs_form]
        exact List.mem_append_right _ List.mem_cons_self
  | axS A B' C =>
      intro pre hv _
      let σ : Nat → PForm := fun v => if v = 0 then A else if v = 1 then B' else C
      let s : QEFStep := .prop (.rule 1 [] σ)
      have hs_form : s.formula =
          (A.imp (B'.imp C)).imp ((A.imp B').imp (A.imp C)) := rfl
      have hs_val : s.isValid Φ base defs (pre.map QEFStep.formula) = true := by
        dsimp only [s, QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          show (1 : Nat) < 4 by decide, ↓reduceDIte, List.getElem_cons_succ,
          List.getElem_cons_zero, List.zip_nil_right, List.all_nil, Bool.and_true, pformLang,
          PForm.subst, σ, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, fDerivVarOk_goal (d := FDeriv.axS _ A B' C) hok⟩
      refine ⟨[s], ?_, ?_, ?_⟩
      · rw [qefStepsValid_append, hv, Bool.true_and, qefRun_nil_eq_map]
        simp only [qefStepsValid, hs_val, Bool.and_true]
      · simp only [List.map_singleton, PForm.listFormSize, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hs_form, FDeriv.treeSize]; omega
      · rw [List.map_append, List.map_singleton, hs_form]
        exact List.mem_append_right _ List.mem_cons_self
  | axDN A =>
      intro pre hv _
      let σ : Nat → PForm := fun _ => A
      let s : QEFStep := .prop (.rule 2 [] σ)
      have hs_form : s.formula = (((A.imp .bot).imp .bot).imp A) := rfl
      have hs_val : s.isValid Φ base defs (pre.map QEFStep.formula) = true := by
        dsimp only [s, QEFStep.isValid, GenFregeStep.isValid, stdPFormRules, GenFregeStep.formula]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
          show (2 : Nat) < 4 by decide, ↓reduceDIte, List.getElem_cons_succ,
          List.getElem_cons_zero, List.zip_nil_right, List.all_nil, Bool.and_true, pformLang,
          PForm.subst, σ, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, fDerivVarOk_goal (d := FDeriv.axDN _ A) hok⟩
      refine ⟨[s], ?_, ?_, ?_⟩
      · rw [qefStepsValid_append, hv, Bool.true_and, qefRun_nil_eq_map]
        simp only [qefStepsValid, hs_val, Bool.and_true]
      · simp only [List.map_singleton, PForm.listFormSize, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hs_form, FDeriv.treeSize]; omega
      · rw [List.map_append, List.map_singleton, hs_form]
        exact List.mem_append_right _ List.mem_cons_self
  | mp d₁ d₂ ih₁ ih₂ =>
      have hB : _ ≤ base + defs.length := (Nat.max_le.mp (fDerivVarOk_goal hok.1)).2
      exact QEFDerives.mp (ih₁ hok.1) (ih₂ hok.2) hB

/-- Instantiate a closed propositional Hilbert schema `d : FDeriv [] T` inside `QEFDerives`. -/
theorem QEFDerives.of_schema {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {T : PForm} (d : FDeriv [] T) (σ : Nat → PForm) {M : Nat} (hM : 1 ≤ M)
    (hσ_sz : ∀ v, (σ v).formSize ≤ M) (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (T.subst σ) (d.treeSize * M) := by
  let d' : FDeriv (avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ)) (T.subst σ) :=
    (d.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
  have hok : FDerivVarOk (base + defs.length) d' :=
    fDerivVarOk_weaken (fDerivVarOk_subst σ hσ_var d)
  have hsz : d'.treeSize ≤ d.treeSize * M := by
    rw [FDeriv.treeSize_weaken]
    exact FDeriv.treeSize_subst_le σ d M hM hσ_sz
  exact (QEFDerives.of_fDeriv d' hok).mono (fun _ h => h) hsz

/-- Universal-reduction step (`∀-red`) inside `QEFDerives`. -/
theorem QEFDerives.univRed {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {φ₀ : PForm} {c : Nat} (u : Nat) (b : Bool)
    (hu : quantOf Φ.qprefix u = some .univ)
    (hall : pformVarsAllowed u (extDepLevel Φ base defs) (levelOf Φ.qprefix u) φ₀ = true)
    (h : QEFDerives Φ base defs avail φ₀ c) :
    QEFDerives Φ base defs avail (pformSubstBool u b φ₀)
      (c + (pformSubstBool u b φ₀).formSize) := by
  intro pre hv hpre
  obtain ⟨ext, hv', hsz, hmem⟩ := h pre hv hpre
  obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hmem
  let s : QEFStep := .univRed u b idx (pformSubstBool u b φ₀)
  have hs_val : s.isValid Φ base defs ((pre ++ ext).map QEFStep.formula) = true := by
    dsimp only [s, QEFStep.isValid]
    rw [hidx]
    simp only [hu, beq_self_eq_true, hall, decide_true, Bool.and_self]
  refine ⟨ext ++ [s], ?_, ?_, ?_⟩
  · rw [← List.append_assoc, qefStepsValid_append, hv', Bool.true_and, qefRun_nil_eq_map]
    simp only [qefStepsValid, hs_val, Bool.and_true]
  · rw [List.map_append, PForm.listFormSize_append]
    have hss : PForm.listFormSize ([s].map QEFStep.formula) = (pformSubstBool u b φ₀).formSize := by
      simp only [List.map_singleton, PForm.listFormSize, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, s, QEFStep.formula]; omega
    omega
  · rw [← List.append_assoc, List.map_append, List.map_singleton]
    exact List.mem_append_right _ List.mem_cons_self

/-- Sequential chaining of two `QEFDerives` derivations. -/
theorem QEFDerives.chain {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {φ ψ : PForm} {c₁ c₂ : Nat}
    (h₁ : QEFDerives Φ base defs avail φ c₁)
    (h₂ : QEFDerives Φ base defs (φ :: avail) ψ c₂) :
    QEFDerives Φ base defs avail ψ (c₁ + c₂) := by
  intro pre hv hpre
  obtain ⟨ext₁, hv₁, hsz₁, hm₁⟩ := h₁ pre hv hpre
  have hav' : ∀ x ∈ φ :: avail, x ∈ (pre ++ ext₁).map QEFStep.formula := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hm₁
    · rw [List.map_append]; exact List.mem_append_left _ (hpre x hx')
  obtain ⟨ext₂, hv₂, hsz₂, hm₂⟩ := h₂ (pre ++ ext₁) hv₁ hav'
  refine ⟨ext₁ ++ ext₂, by rwa [← List.append_assoc], ?_, by rwa [← List.append_assoc]⟩
  simp only [List.map_append, PForm.listFormSize_append]; omega

/-- Instantiate any bounded propositional schema `∃ d : FDeriv [] T, d.treeSize ≤ K`. -/
theorem QEFDerives.of_schema_le {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {T : PForm} {K : Nat} (hd : ∃ d : FDeriv [] T, d.treeSize ≤ K) (σ : Nat → PForm)
    {M : Nat} (hM : 1 ≤ M)
    (hσ_sz : ∀ v, (σ v).formSize ≤ M) (hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (T.subst σ) (K * M) := by
  obtain ⟨d, hle⟩ := hd
  exact (QEFDerives.of_schema d σ hM hσ_sz hσ_var).mono (fun _ h => h)
    (Nat.mul_le_mul_right M hle)

/-! ### Constant-Size Propositional Schemas (Symbolically Bounded Hilbert Derivations) -/

/-- Uniform concrete upper bound on the tree sizes of all fixed propositional combinator schemas. -/
def schemaMaxTree : Nat := 10 ^ 28

/-- Positivity of `schemaMaxTree`. -/
theorem schemaMaxTree_pos : 1 ≤ schemaMaxTree := by
  dsimp only [schemaMaxTree]; decide

private theorem treeSize_weaken_subst {Γ : List PForm} {T : PForm} (σ : Nat → PForm)
    (d : FDeriv [] T) {hsub : ∀ x ∈ ([] : List PForm).map (PForm.subst σ), x ∈ Γ} :
    ((d.subst σ).weaken hsub).treeSize = (d.subst σ).treeSize :=
  FDeriv.treeSize_weaken hsub (d.subst σ)

private theorem ded_cons_le {Γ : List PForm} (A : PForm) {B : PForm}
    {d : FDeriv (A :: Γ) B} {K : Nat} (hd : d.treeSize ≤ K) :
    (fDeriv_deduction_cons A d).treeSize ≤ 64 * (A.formSize + 1) * K :=
  Nat.le_trans (fDeriv_deduction_cons_treeSize_le A d) (Nat.mul_le_mul_left _ hd)

private theorem schemaCaseSplit_ex :
    ∃ d : FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp
      ((((PForm.var 0).neg).imp (PForm.var 1)).imp (PForm.var 1))),
      d.treeSize ≤ 10 ^ 13 := by
  let A := PForm.var 0
  let B := PForm.var 1
  let Γ₃ : List PForm := [B.neg, A.neg.imp B, A.imp B]
  let dneg : FDeriv Γ₃ A.neg :=
    fDeriv_deduction_cons A
      (.mp (.hyp _ B.neg (by simp [Γ₃]))
        (.mp (.hyp _ (A.imp B) (by simp [Γ₃])) (.hyp _ A (by simp))))
  have hneg : dneg.treeSize ≤ 64 * (A.formSize + 1) * 20 :=
    ded_cons_le A (by simp [FDeriv.treeSize, A, B, PForm.neg, PForm.formSize])
  let dbot : FDeriv Γ₃ PForm.bot :=
    .mp (.hyp _ B.neg (by simp [Γ₃])) (.mp (.hyp _ (A.neg.imp B) (by simp [Γ₃])) dneg)
  have hbot : dbot.treeSize ≤ 10 ^ 4 := by
    have h1 : dbot.treeSize = B.neg.formSize + ((A.neg.imp B).formSize + dneg.treeSize + B.formSize) +
        PForm.bot.formSize := rfl
    simp only [A, B, PForm.neg, PForm.formSize] at hneg h1 ⊢; omega
  let d1 : FDeriv [A.neg.imp B, A.imp B] B :=
    .mp (.axDN _ B) (fDeriv_deduction_cons B.neg dbot)
  have h1 : d1.treeSize ≤ 10 ^ 7 := by
    have hdc := ded_cons_le B.neg hbot
    have h2 : d1.treeSize = ((((B.imp .bot).imp .bot).imp B)).formSize +
        (fDeriv_deduction_cons B.neg dbot).treeSize + B.formSize := rfl
    simp only [B, PForm.neg, PForm.formSize] at hdc h2 ⊢; omega
  let d2 := fDeriv_deduction_cons (A.neg.imp B) d1
  have h2 : d2.treeSize ≤ 10 ^ 10 := by
    have hdc := ded_cons_le (A.neg.imp B) h1
    dsimp only [d2]; simp only [A, B, PForm.neg, PForm.formSize] at hdc ⊢; omega
  let d3 := fDeriv_deduction_cons (A.imp B) d2
  have h3 : d3.treeSize ≤ 10 ^ 13 := by
    have hdc := ded_cons_le (A.imp B) h2
    dsimp only [d3]; simp only [A, B, PForm.formSize] at hdc ⊢; omega
  exact ⟨d3, h3⟩

private theorem fDeriv_case_split_ex {Γ : List PForm} {A B : PForm}
    {d₁ : FDeriv Γ (A.imp B)} {d₂ : FDeriv Γ (A.neg.imp B)} {K₁ K₂ : Nat}
    (h₁ : d₁.treeSize ≤ K₁) (h₂ : d₂.treeSize ≤ K₂) :
    ∃ d : FDeriv Γ B,
      d.treeSize ≤ K₁ + K₂ + 10 ^ 14 * (A.formSize + B.formSize + 1) := by
  obtain ⟨dCS, hdCS⟩ := schemaCaseSplit_ex
  let σ : Nat → PForm := fun v => if v = 0 then A else B
  let ds : FDeriv Γ ((A.imp B).imp ((A.neg.imp B).imp B)) :=
    (dCS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
  refine ⟨.mp (.mp ds d₁) d₂, ?_⟩
  have hM : 1 ≤ A.formSize + B.formSize + 1 := by omega
  have hσ : ∀ v, (σ v).formSize ≤ A.formSize + B.formSize + 1 := fun v => by
    dsimp only [σ]; split <;> omega
  have hds : ds.treeSize ≤ 10 ^ 13 * (A.formSize + B.formSize + 1) := by
    have hwk : ds.treeSize = (dCS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dCS.subst σ)
    rw [hwk]
    exact Nat.le_trans (FDeriv.treeSize_subst_le σ dCS _ hM hσ) (Nat.mul_le_mul_right _ hdCS)
  have hsz : (FDeriv.mp (.mp ds d₁) d₂).treeSize =
      ds.treeSize + d₁.treeSize + ((A.neg.imp B).imp B).formSize + d₂.treeSize + B.formSize := rfl
  have hmid : ((A.neg.imp B).imp B).formSize ≤ 6 * (A.formSize + B.formSize + 1) := by
    simp only [PForm.neg, PForm.formSize]; omega
  omega

private theorem schemaTop_ex : ∃ d : FDeriv [] PForm.top, d.treeSize ≤ schemaMaxTree :=
  ⟨fDeriv_id [] PForm.bot, by decide⟩

private theorem schemaOrInl_ex :
    ∃ d : FDeriv [] ((PForm.var 0).imp ((PForm.var 0).or (PForm.var 1))),
      d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [(PForm.var 0).neg, PForm.var 0] (PForm.var 1) :=
    .mp (fDeriv_efq _ (PForm.var 1))
      (.mp (.hyp _ (PForm.var 0).neg (by simp)) (.hyp _ (PForm.var 0) (by simp)))
  have h0 : d0.treeSize ≤ 200 := by
    have he := fDeriv_efq_treeSize_le [(PForm.var 0).neg, PForm.var 0] (PForm.var 1)
    have h1 : d0.treeSize = (fDeriv_efq [(PForm.var 0).neg, PForm.var 0] (PForm.var 1)).treeSize +
        ((PForm.var 0).neg.formSize + (PForm.var 0).formSize + PForm.bot.formSize) +
        (PForm.var 1).formSize := rfl
    simp only [PForm.neg, PForm.formSize] at he h1 ⊢; omega
  have h1 := ded_cons_le (PForm.var 0).neg h0
  have h2 := ded_cons_le (PForm.var 0) h1
  refine ⟨fDeriv_deduction_cons (PForm.var 0) (fDeriv_deduction_cons (PForm.var 0).neg d0), ?_⟩
  simp only [PForm.neg, PForm.formSize, schemaMaxTree] at h2 ⊢
  exact Nat.le_trans h2 (by decide)

private theorem schemaOrInr_ex :
    ∃ d : FDeriv [] ((PForm.var 1).imp ((PForm.var 0).or (PForm.var 1))),
      d.treeSize ≤ schemaMaxTree :=
  ⟨.axK [] (PForm.var 1) (PForm.var 0).neg, by decide⟩

private theorem schemaOrElim_ex :
    ∃ d : FDeriv [] (((PForm.var 0).imp (PForm.var 2)).imp
      (((PForm.var 1).imp (PForm.var 2)).imp (((PForm.var 0).or (PForm.var 1)).imp (PForm.var 2)))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [(PForm.var 0).or (PForm.var 1), (PForm.var 1).imp (PForm.var 2),
    (PForm.var 0).imp (PForm.var 2)]
  let d1 : FDeriv Γ ((PForm.var 0).imp (PForm.var 2)) := .hyp Γ _ (by simp [Γ])
  let d2 : FDeriv Γ ((PForm.var 0).neg.imp (PForm.var 2)) :=
    fDeriv_comp (.hyp Γ ((PForm.var 1).imp (PForm.var 2)) (by simp [Γ]))
      (.hyp Γ ((PForm.var 0).or (PForm.var 1)) (by simp [Γ]))
  have hd2 : d2.treeSize ≤ 200 := by
    have hc := fDeriv_comp_treeSize_le (.hyp Γ ((PForm.var 1).imp (PForm.var 2)) (by simp [Γ]))
      (.hyp Γ ((PForm.var 0).or (PForm.var 1)) (by simp [Γ]))
    dsimp only [d2]; simp only [FDeriv.treeSize, PForm.or, PForm.neg, PForm.formSize] at hc ⊢; omega
  obtain ⟨d0, hd0⟩ := fDeriv_case_split_ex (d₁ := d1) (d₂ := d2) (K₁ := 10) (K₂ := 200)
    (by simp [d1, FDeriv.treeSize, PForm.formSize]) hd2
  have h1 := ded_cons_le ((PForm.var 0).or (PForm.var 1)) hd0
  have h2 := ded_cons_le ((PForm.var 1).imp (PForm.var 2)) h1
  have h3 := ded_cons_le ((PForm.var 0).imp (PForm.var 2)) h2
  refine ⟨fDeriv_deduction_cons _ (fDeriv_deduction_cons _ (fDeriv_deduction_cons _ d0)), ?_⟩
  simp only [PForm.or, PForm.neg, PForm.formSize, schemaMaxTree] at h3 ⊢; omega

private theorem schemaAndInl_ex :
    ∃ d : FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 0)),
      d.treeSize ≤ schemaMaxTree := by
  let dbot : FDeriv [(PForm.var 1), (PForm.var 0), (PForm.var 0).neg,
      (PForm.var 0).and (PForm.var 1)] PForm.bot :=
    .mp (.hyp _ (PForm.var 0).neg (by simp)) (.hyp _ (PForm.var 0) (by simp))
  have hbot : dbot.treeSize ≤ 20 := by simp [dbot, FDeriv.treeSize, PForm.neg, PForm.formSize]
  have h1 := ded_cons_le (PForm.var 1) hbot
  have h2 := ded_cons_le (PForm.var 0) h1
  let d3 : FDeriv [(PForm.var 0).neg, (PForm.var 0).and (PForm.var 1)] PForm.bot :=
    .mp (.hyp _ ((PForm.var 0).and (PForm.var 1)) (by simp))
      (fDeriv_deduction_cons (PForm.var 0) (fDeriv_deduction_cons (PForm.var 1) dbot))
  have h3 : d3.treeSize ≤ 10 ^ 6 := by
    have heq : d3.treeSize = ((PForm.var 0).and (PForm.var 1)).formSize +
        (fDeriv_deduction_cons (PForm.var 0) (fDeriv_deduction_cons (PForm.var 1) dbot)).treeSize +
        PForm.bot.formSize := rfl
    simp only [PForm.and, PForm.neg, PForm.formSize] at h2 heq ⊢; omega
  let d4 : FDeriv [(PForm.var 0).and (PForm.var 1)] (PForm.var 0) :=
    .mp (.axDN _ (PForm.var 0)) (fDeriv_deduction_cons (PForm.var 0).neg d3)
  have h4 : d4.treeSize ≤ 10 ^ 9 := by
    have hdc := ded_cons_le (PForm.var 0).neg h3
    have heq : d4.treeSize = ((((PForm.var 0).imp .bot).imp .bot).imp (PForm.var 0)).formSize +
        (fDeriv_deduction_cons (PForm.var 0).neg d3).treeSize + (PForm.var 0).formSize := rfl
    simp only [PForm.neg, PForm.formSize] at hdc heq ⊢; omega
  have h5 := ded_cons_le ((PForm.var 0).and (PForm.var 1)) h4
  refine ⟨fDeriv_deduction_cons ((PForm.var 0).and (PForm.var 1)) d4, ?_⟩
  simp only [PForm.and, PForm.neg, PForm.formSize, schemaMaxTree] at h5 ⊢; omega

private theorem schemaAndInr_ex :
    ∃ d : FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 1)),
      d.treeSize ≤ schemaMaxTree := by
  let d1 : FDeriv [(PForm.var 0), (PForm.var 1).neg, (PForm.var 0).and (PForm.var 1)]
      (PForm.var 1).neg := .hyp _ (PForm.var 1).neg (by simp)
  have h1 : d1.treeSize ≤ 20 := by simp [d1, FDeriv.treeSize, PForm.neg, PForm.formSize]
  have h2 := ded_cons_le (PForm.var 0) h1
  let d3 : FDeriv [(PForm.var 1).neg, (PForm.var 0).and (PForm.var 1)] PForm.bot :=
    .mp (.hyp _ ((PForm.var 0).and (PForm.var 1)) (by simp)) (fDeriv_deduction_cons (PForm.var 0) d1)
  have h3 : d3.treeSize ≤ 10 ^ 4 := by
    have heq : d3.treeSize = ((PForm.var 0).and (PForm.var 1)).formSize +
        (fDeriv_deduction_cons (PForm.var 0) d1).treeSize + PForm.bot.formSize := rfl
    simp only [PForm.and, PForm.neg, PForm.formSize] at h2 heq ⊢; omega
  let d4 : FDeriv [(PForm.var 0).and (PForm.var 1)] (PForm.var 1) :=
    .mp (.axDN _ (PForm.var 1)) (fDeriv_deduction_cons (PForm.var 1).neg d3)
  have h4 : d4.treeSize ≤ 10 ^ 7 := by
    have hdc := ded_cons_le (PForm.var 1).neg h3
    have heq : d4.treeSize = ((((PForm.var 1).imp .bot).imp .bot).imp (PForm.var 1)).formSize +
        (fDeriv_deduction_cons (PForm.var 1).neg d3).treeSize + (PForm.var 1).formSize := rfl
    simp only [PForm.neg, PForm.formSize] at hdc heq ⊢; omega
  have h5 := ded_cons_le ((PForm.var 0).and (PForm.var 1)) h4
  refine ⟨fDeriv_deduction_cons ((PForm.var 0).and (PForm.var 1)) d4, ?_⟩
  simp only [PForm.and, PForm.neg, PForm.formSize, schemaMaxTree] at h5 ⊢; omega

private theorem schemaAndIntro_ex :
    ∃ d : FDeriv [] ((PForm.var 0).imp ((PForm.var 1).imp ((PForm.var 0).and (PForm.var 1)))),
      d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [(PForm.var 0).imp (PForm.var 1).neg, PForm.var 1, PForm.var 0] PForm.bot :=
    .mp (.mp (.hyp _ ((PForm.var 0).imp (PForm.var 1).neg) (by simp))
      (.hyp _ (PForm.var 0) (by simp))) (.hyp _ (PForm.var 1) (by simp))
  have h0 : d0.treeSize ≤ 30 := by simp [d0, FDeriv.treeSize, PForm.neg, PForm.formSize]
  have h1 := ded_cons_le ((PForm.var 0).imp (PForm.var 1).neg) h0
  have h2 := ded_cons_le (PForm.var 1) h1
  have h3 := ded_cons_le (PForm.var 0) h2
  refine ⟨fDeriv_deduction_cons _ (fDeriv_deduction_cons _ (fDeriv_deduction_cons _ d0)), ?_⟩
  simp only [PForm.neg, PForm.formSize, schemaMaxTree] at h3 ⊢
  exact Nat.le_trans h3 (by decide)

private theorem schemaCutOr_ex :
    ∃ d : FDeriv [] (((PForm.var 0).or (PForm.var 1)).imp
      (((PForm.var 0).imp (PForm.var 1)).imp (PForm.var 1))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [(PForm.var 0).imp (PForm.var 1), (PForm.var 0).or (PForm.var 1)]
  obtain ⟨d0, hd0⟩ := fDeriv_case_split_ex
    (d₁ := .hyp Γ ((PForm.var 0).imp (PForm.var 1)) (by simp [Γ]))
    (d₂ := .hyp Γ ((PForm.var 0).or (PForm.var 1)) (by simp [Γ]))
    (K₁ := 10) (K₂ := 10)
    (by simp [FDeriv.treeSize, PForm.formSize])
    (by simp [FDeriv.treeSize, PForm.or, PForm.neg, PForm.formSize])
  have h1 := ded_cons_le ((PForm.var 0).imp (PForm.var 1)) hd0
  have h2 := ded_cons_le ((PForm.var 0).or (PForm.var 1)) h1
  refine ⟨fDeriv_deduction_cons _ (fDeriv_deduction_cons _ d0), ?_⟩
  simp only [PForm.or, PForm.neg, PForm.formSize, schemaMaxTree] at h2 ⊢; omega

private theorem schemaNegL_ex :
    ∃ d : FDeriv [] (((PForm.var 0).or (PForm.var 1)).imp (((PForm.var 0).neg).imp (PForm.var 1))),
      d.treeSize ≤ schemaMaxTree :=
  ⟨fDeriv_id [] ((PForm.var 0).neg.imp (PForm.var 1)), by decide⟩

private theorem schemaNegR_ex :
    ∃ d : FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp (((PForm.var 0).neg).or (PForm.var 1))),
      d.treeSize ≤ schemaMaxTree := by
  let d0 : FDeriv [(PForm.var 0).imp (PForm.var 1)] (((PForm.var 0).neg).or (PForm.var 1)) :=
    fDeriv_comp (.hyp _ ((PForm.var 0).imp (PForm.var 1)) (by simp)) (.axDN _ (PForm.var 0))
  have h0 : d0.treeSize ≤ 200 := by
    have hc := fDeriv_comp_treeSize_le (.hyp [(PForm.var 0).imp (PForm.var 1)]
      ((PForm.var 0).imp (PForm.var 1)) (by simp)) (.axDN _ (PForm.var 0))
    exact Nat.le_trans hc (by simp [FDeriv.treeSize, PForm.neg, PForm.formSize])
  have h1 := ded_cons_le ((PForm.var 0).imp (PForm.var 1)) h0
  refine ⟨fDeriv_deduction_cons _ d0, ?_⟩
  simp only [PForm.formSize, schemaMaxTree] at h1 ⊢; omega

private theorem schemaBotImp_ex :
    ∃ d : FDeriv [] (PForm.bot.imp (PForm.var 0)), d.treeSize ≤ schemaMaxTree :=
  ⟨fDeriv_efq [] (PForm.var 0), by
    have h := fDeriv_efq_treeSize_le [] (PForm.var 0)
    simp only [PForm.formSize, schemaMaxTree] at h ⊢; omega⟩

/-- Universal-peeling tautology `((⊥ ↔ x₀) → x₁) → ((⊤ ↔ x₀) → x₁) → x₁` with bounded tree size. -/
theorem schemaUnivPeel_ex :
    ∃ d : FDeriv [] ((((PForm.bot.iff (PForm.var 0)).imp (PForm.var 1)).imp
      (((PForm.top.iff (PForm.var 0)).imp (PForm.var 1)).imp (PForm.var 1)))),
      d.treeSize ≤ schemaMaxTree := by
  let X := PForm.var 0
  let Y := PForm.var 1
  let H1 := (PForm.bot.iff X).imp Y
  let H2 := (PForm.top.iff X).imp Y
  let Γ : List PForm := [H2, H1]
  let P_top := (PForm.top.imp X).imp (X.imp PForm.top).neg
  let dT_in : FDeriv (P_top :: X :: Γ) PForm.bot :=
    .mp (.mp (.hyp _ P_top (by simp))
      (.mp (.axK _ X PForm.top) (.hyp _ X (by simp))))
      (.mp (.axK _ PForm.top X) (fDeriv_id _ PForm.bot))
  have hT_in : dT_in.treeSize ≤ 200 := by
    simp [dT_in, P_top, X, PForm.top, PForm.neg, PForm.formSize, FDeriv.treeSize, fDeriv_id]
  have hT_iff := ded_cons_le P_top hT_in
  let dT_Y : FDeriv (X :: Γ) Y :=
    .mp (.hyp _ H2 (by simp [Γ])) (fDeriv_deduction_cons P_top dT_in)
  have hT_Y : dT_Y.treeSize ≤ 10 ^ 6 := by
    have heq : dT_Y.treeSize = H2.formSize + (fDeriv_deduction_cons P_top dT_in).treeSize +
        Y.formSize := rfl
    simp only [H2, P_top, X, Y, PForm.iff, PForm.and, PForm.top, PForm.neg, PForm.formSize]
      at hT_iff heq ⊢; omega
  have hBranchT := ded_cons_le X hT_Y
  let P_bot := (PForm.bot.imp X).imp (X.imp PForm.bot).neg
  let dB_in : FDeriv (P_bot :: X.neg :: Γ) PForm.bot :=
    .mp (.mp (.hyp _ P_bot (by simp)) (fDeriv_efq _ X))
      (.hyp _ X.neg (by simp [PForm.neg]))
  have hB_in : dB_in.treeSize ≤ 300 := by
    have he := fDeriv_efq_treeSize_le (P_bot :: X.neg :: Γ) X
    have heq : dB_in.treeSize = P_bot.formSize + (fDeriv_efq (P_bot :: X.neg :: Γ) X).treeSize +
        (X.imp PForm.bot).neg.formSize + X.neg.formSize + PForm.bot.formSize := rfl
    simp only [P_bot, X, PForm.neg, PForm.formSize] at he heq ⊢; omega
  have hB_iff := ded_cons_le P_bot hB_in
  let dB_Y : FDeriv (X.neg :: Γ) Y :=
    .mp (.hyp _ H1 (by simp [Γ])) (fDeriv_deduction_cons P_bot dB_in)
  have hB_Y : dB_Y.treeSize ≤ 10 ^ 6 := by
    have heq : dB_Y.treeSize = H1.formSize + (fDeriv_deduction_cons P_bot dB_in).treeSize +
        Y.formSize := rfl
    simp only [H1, P_bot, X, Y, PForm.iff, PForm.and, PForm.neg, PForm.formSize]
      at hB_iff heq ⊢; omega
  have hBranchB := ded_cons_le X.neg hB_Y
  obtain ⟨d0, hd0⟩ := fDeriv_case_split_ex
    (d₁ := fDeriv_deduction_cons X dT_Y) (d₂ := fDeriv_deduction_cons X.neg dB_Y)
    hBranchT hBranchB
  have h1 := ded_cons_le H2 hd0
  have h2 := ded_cons_le H1 h1
  refine ⟨fDeriv_deduction_cons H1 (fDeriv_deduction_cons H2 d0), ?_⟩
  simp only [H1, H2, X, Y, PForm.iff, PForm.and, PForm.top, PForm.neg, PForm.formSize,
    schemaMaxTree] at h2 ⊢; omega

private theorem schemaAndOrCombine_ex :
    ∃ d : FDeriv [] (((PForm.var 0).or (PForm.var 2)).imp
      (((PForm.var 1).or (PForm.var 2)).imp (((PForm.var 0).and (PForm.var 1)).or (PForm.var 2)))),
      d.treeSize ≤ schemaMaxTree := by
  let A := PForm.var 0
  let B := PForm.var 1
  let C := PForm.var 2
  let Γ : List PForm := [(A.and B).neg, B.or C, A.or C]
  let dLeaf : FDeriv ((A.imp B.neg) :: B :: A :: Γ) PForm.bot :=
    .mp (.mp (.hyp _ (A.imp B.neg) (by simp)) (.hyp _ A (by simp))) (.hyp _ B (by simp))
  have hLeaf : dLeaf.treeSize ≤ 30 := by simp [dLeaf, FDeriv.treeSize, A, B, PForm.neg, PForm.formSize]
  have hAB : (fDeriv_deduction_cons (A.imp B.neg) dLeaf).treeSize ≤ 10 ^ 5 := by
    have hdc := ded_cons_le (A.imp B.neg) hLeaf
    dsimp only [A, B, PForm.neg] at hdc ⊢
    simp only [PForm.formSize] at hdc; omega
  let dC_in : FDeriv (B :: A :: Γ) C :=
    .mp (fDeriv_efq _ C) (.mp (.hyp _ (A.and B).neg (by simp [Γ]))
      (fDeriv_deduction_cons (A.imp B.neg) dLeaf))
  have hC_in : dC_in.treeSize ≤ 10 ^ 6 := by
    have he := fDeriv_efq_treeSize_le (B :: A :: Γ) C
    have heq : dC_in.treeSize = (fDeriv_efq (B :: A :: Γ) C).treeSize +
        ((A.and B).neg.formSize + (fDeriv_deduction_cons (A.imp B.neg) dLeaf).treeSize +
          PForm.bot.formSize) + C.formSize := rfl
    simp only [A, B, C, PForm.and, PForm.neg, PForm.formSize] at he hAB heq ⊢; omega
  have hBC1 := ded_cons_le B hC_in
  obtain ⟨dA_C, hdA_C⟩ := fDeriv_case_split_ex
    (d₁ := fDeriv_deduction_cons B dC_in)
    (d₂ := .hyp (A :: Γ) (B.or C) (by simp [Γ]))
    hBC1 (K₂ := 20) (by simp [FDeriv.treeSize, B, C, PForm.or, PForm.neg, PForm.formSize])
  have hA_C := ded_cons_le A hdA_C
  obtain ⟨d0, hd0⟩ := fDeriv_case_split_ex
    (d₁ := fDeriv_deduction_cons A dA_C)
    (d₂ := .hyp Γ (A.or C) (by simp [Γ]))
    hA_C (K₂ := 20) (by simp [FDeriv.treeSize, A, C, PForm.or, PForm.neg, PForm.formSize])
  have h1 := ded_cons_le (A.and B).neg hd0
  have h2 := ded_cons_le (B.or C) h1
  have h3 := ded_cons_le (A.or C) h2
  refine ⟨fDeriv_deduction_cons (A.or C)
    (fDeriv_deduction_cons (B.or C) (fDeriv_deduction_cons (A.and B).neg d0)), ?_⟩
  simp only [A, B, C, PForm.and, PForm.or, PForm.neg, PForm.formSize, schemaMaxTree] at h3 ⊢; omega

private theorem schemaImpTrans_ex :
    ∃ d : FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp
      (((PForm.var 1).imp (PForm.var 2)).imp ((PForm.var 0).imp (PForm.var 2)))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [(PForm.var 1).imp (PForm.var 2), (PForm.var 0).imp (PForm.var 1)]
  let d0 : FDeriv Γ ((PForm.var 0).imp (PForm.var 2)) :=
    fDeriv_comp (.hyp Γ ((PForm.var 1).imp (PForm.var 2)) (by simp [Γ]))
      (.hyp Γ ((PForm.var 0).imp (PForm.var 1)) (by simp [Γ]))
  have h0 : d0.treeSize ≤ 200 := by
    have hc := fDeriv_comp_treeSize_le (.hyp Γ ((PForm.var 1).imp (PForm.var 2)) (by simp [Γ]))
      (.hyp Γ ((PForm.var 0).imp (PForm.var 1)) (by simp [Γ]))
    dsimp only [d0]; simp only [FDeriv.treeSize, PForm.formSize] at hc ⊢; omega
  have h1 := ded_cons_le ((PForm.var 1).imp (PForm.var 2)) h0
  have h2 := ded_cons_le ((PForm.var 0).imp (PForm.var 1)) h1
  refine ⟨fDeriv_deduction_cons _ (fDeriv_deduction_cons _ d0), ?_⟩
  simp only [PForm.formSize, schemaMaxTree] at h2 ⊢; omega

private theorem schemaOrMonL_ex :
    ∃ d : FDeriv [] (((PForm.var 0).imp (PForm.var 1)).imp
      (((PForm.var 0).or (PForm.var 2)).imp ((PForm.var 1).or (PForm.var 2)))),
      d.treeSize ≤ schemaMaxTree := by
  let Γ : List PForm := [(PForm.var 1).neg, (PForm.var 0).or (PForm.var 2),
    (PForm.var 0).imp (PForm.var 1)]
  let d0 : FDeriv Γ (PForm.var 2) :=
    .mp (.hyp Γ ((PForm.var 0).or (PForm.var 2)) (by simp [Γ]))
      (fDeriv_comp (.hyp Γ (PForm.var 1).neg (by simp [Γ]))
        (.hyp Γ ((PForm.var 0).imp (PForm.var 1)) (by simp [Γ])))
  have h0 : d0.treeSize ≤ 300 := by
    have hc := fDeriv_comp_treeSize_le (.hyp Γ (PForm.var 1).neg (by simp [Γ]))
      (.hyp Γ ((PForm.var 0).imp (PForm.var 1)) (by simp [Γ]))
    have heq : d0.treeSize = ((PForm.var 0).or (PForm.var 2)).formSize +
        (fDeriv_comp (.hyp Γ (PForm.var 1).neg (by simp [Γ]))
          (.hyp Γ ((PForm.var 0).imp (PForm.var 1)) (by simp [Γ]))).treeSize +
        (PForm.var 2).formSize := rfl
    simp only [FDeriv.treeSize, PForm.or, PForm.neg, PForm.formSize] at hc heq ⊢; omega
  have h1 := ded_cons_le (PForm.var 1).neg h0
  have h2 := ded_cons_le ((PForm.var 0).or (PForm.var 2)) h1
  have h3 := ded_cons_le ((PForm.var 0).imp (PForm.var 1)) h2
  refine ⟨fDeriv_deduction_cons _ (fDeriv_deduction_cons _ (fDeriv_deduction_cons _ d0)), ?_⟩
  simp only [PForm.or, PForm.neg, PForm.formSize, schemaMaxTree] at h3 ⊢; omega

private theorem listFormSize_nil : PForm.listFormSize [] = 0 := rfl

private theorem listFormSize_cons (x : PForm) (xs : List PForm) :
    PForm.listFormSize (x :: xs) = x.formSize + PForm.listFormSize xs := rfl

private theorem formSize_le_listFormSize_of_mem {x : PForm} :
    ∀ {xs : List PForm}, x ∈ xs → x.formSize ≤ PForm.listFormSize xs
  | [], hm => by cases hm
  | y :: ys, hm => by
      rw [listFormSize_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · omega
      · have := formSize_le_listFormSize_of_mem hm'; omega

/-! ### Compiling `AC02Formula` / `AC0Sequent` into `PForm` and `QEFDerives` -/

/-- Right-nested conjunction `a₁ ∧ (a₂ ∧ … ∧ ⊤)` over `PForm`. -/
def pformAndList : List PForm → PForm
  | [] => PForm.top
  | a :: as => a.and (pformAndList as)

/-- Right-nested disjunction `a₁ ∨ (a₂ ∨ … ∨ ⊥)` over `PForm`. -/
def pformOrList : List PForm → PForm
  | [] => PForm.bot
  | a :: as => a.or (pformOrList as)

/-- Compile an XOR-free `AC02Formula n` into implicational `PForm`. -/
def ac02ToPForm {n : Nat} : AC02Formula n → PForm
  | .const false => PForm.bot
  | .const true => PForm.top
  | .var v => PForm.var v.val
  | .neg φ => (ac02ToPForm φ).neg
  | .andList fs => pformAndList (mapList fs)
  | .orList fs => pformOrList (mapList fs)
  | .xorList _ => PForm.bot
where
  mapList {n : Nat} : List (AC02Formula n) → List PForm
    | [] => []
    | f :: fs => ac02ToPForm f :: mapList fs

private theorem ac02ToPForm_mapList_eq {n : Nat} :
    ∀ fs : List (AC02Formula n), ac02ToPForm.mapList fs = fs.map ac02ToPForm
  | [] => rfl
  | f :: fs => by simp only [ac02ToPForm.mapList, List.map_cons, ac02ToPForm_mapList_eq fs]

/-- Compile an `AC0Sequent n` (`Γ ⇒ Δ`) into `PForm.wrapImp Γ (pformOrList Δ)`. -/
def ac0SeqToPForm {n : Nat} (S : AC0Sequent n) : PForm :=
  PForm.wrapImp (S.lhs.map ac02ToPForm) (pformOrList (S.rhs.map ac02ToPForm))

private theorem maxVarSucc_pformAndList {B : Nat} :
    ∀ {xs : List PForm}, (∀ x ∈ xs, x.maxVarSucc ≤ B) → (pformAndList xs).maxVarSucc ≤ B
  | [], _ => Nat.max_le.mpr ⟨Nat.zero_le B, Nat.zero_le B⟩
  | x :: _, h =>
      have hx := h x List.mem_cons_self
      have hxs := maxVarSucc_pformAndList (fun y hy => h y (List.mem_cons_of_mem _ hy))
      Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨hx, Nat.max_le.mpr ⟨hxs, Nat.zero_le B⟩⟩, Nat.zero_le B⟩

private theorem maxVarSucc_pformOrList {B : Nat} :
    ∀ {xs : List PForm}, (∀ x ∈ xs, x.maxVarSucc ≤ B) → (pformOrList xs).maxVarSucc ≤ B
  | [], _ => Nat.zero_le B
  | x :: _, h =>
      have hx := h x List.mem_cons_self
      have hxs := maxVarSucc_pformOrList (fun y hy => h y (List.mem_cons_of_mem _ hy))
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hx, Nat.zero_le B⟩, hxs⟩

private theorem maxVarSucc_ac02ToPForm {n : Nat} :
    ∀ φ : AC02Formula n, (ac02ToPForm φ).maxVarSucc ≤ n
  | .const false => Nat.zero_le n
  | .const true => Nat.max_le.mpr ⟨Nat.zero_le n, Nat.zero_le n⟩
  | .var v => v.isLt
  | .neg φ => Nat.max_le.mpr ⟨maxVarSucc_ac02ToPForm φ, Nat.zero_le n⟩
  | .andList fs => by
      rw [ac02ToPForm, ac02ToPForm_mapList_eq]
      exact maxVarSucc_pformAndList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
  | .orList fs => by
      rw [ac02ToPForm, ac02ToPForm_mapList_eq]
      exact maxVarSucc_pformOrList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
  | .xorList _ => Nat.zero_le n

private theorem maxVarSucc_ac0SeqToPForm {n : Nat} (S : AC0Sequent n) :
    (ac0SeqToPForm S).maxVarSucc ≤ n :=
  maxVarSucc_wrapImp_le
    (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f)
    (maxVarSucc_pformOrList fun x hx => by
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f)

private theorem formSize_pformAndList :
    ∀ xs : List PForm, (pformAndList xs).formSize = PForm.listFormSize xs + 5 * xs.length + 3
  | [] => rfl
  | x :: xs => by
      simp only [pformAndList, PForm.formSize_and, formSize_pformAndList xs, listFormSize_cons,
        List.length_cons]; omega

private theorem formSize_pformOrList :
    ∀ xs : List PForm, (pformOrList xs).formSize = PForm.listFormSize xs + 3 * xs.length + 1
  | [] => rfl
  | x :: xs => by
      simp only [pformOrList, PForm.formSize_or, formSize_pformOrList xs, listFormSize_cons,
        List.length_cons]; omega

private theorem formSize_ac02ToPForm_strong {n : Nat} :
    ∀ φ : AC02Formula n, (ac02ToPForm φ).formSize + 5 ≤ 10 * φ.size
  | .const false => by simp [ac02ToPForm, PForm.formSize, AC02Formula.size]
  | .const true => by simp [ac02ToPForm, PForm.formSize_top, AC02Formula.size]
  | .var _ => by simp [ac02ToPForm, PForm.formSize, AC02Formula.size]
  | .neg φ => by
      have ih := formSize_ac02ToPForm_strong φ
      simp only [ac02ToPForm, PForm.formSize_neg, AC02Formula.size]; omega
  | .andList fs => by
      have ih := sum_strong fs
      simp only [ac02ToPForm, ac02ToPForm_mapList_eq, formSize_pformAndList, List.length_map,
        AC02Formula.size]; omega
  | .orList fs => by
      have ih := sum_strong fs
      simp only [ac02ToPForm, ac02ToPForm_mapList_eq, formSize_pformOrList, List.length_map,
        AC02Formula.size]; omega
  | .xorList _ => by simp only [ac02ToPForm, PForm.formSize, AC02Formula.size]; omega
where
  sum_strong {n : Nat} : ∀ fs : List (AC02Formula n),
      PForm.listFormSize (fs.map ac02ToPForm) + 5 * fs.length ≤ 10 * AC02Formula.size.sumSize fs
    | [] => Nat.zero_le 0
    | f :: fs => by
        have h1 := formSize_ac02ToPForm_strong f
        have h2 := sum_strong fs
        simp only [List.map_cons, listFormSize_cons, List.length_cons, AC02Formula.size.sumSize]
        omega

private theorem formSize_ac02ToPForm_le {n : Nat} (φ : AC02Formula n) :
    (ac02ToPForm φ).formSize ≤ 10 * φ.size := by
  have := formSize_ac02ToPForm_strong φ; omega

private theorem formSize_ac02ToPForm_sum_le {n : Nat} (fs : List (AC02Formula n)) :
    PForm.listFormSize (fs.map ac02ToPForm) ≤ 10 * AC02Formula.size.sumSize fs := by
  have := formSize_ac02ToPForm_strong.sum_strong fs; omega

private theorem ac02_len_le_sum {n : Nat} :
    ∀ fs : List (AC02Formula n), fs.length ≤ AC02Formula.size.sumSize fs
  | [] => Nat.zero_le 0
  | f :: fs => by
      have hpos : 1 ≤ f.size := by cases f <;> simp [AC02Formula.size]
      have h2 := ac02_len_le_sum fs
      simp only [List.length_cons, AC02Formula.size.sumSize]; omega

/-- Linear upper bound `(ac0SeqToPForm S).formSize ≤ 14 * S.size` on compiled sequents. -/
theorem formSize_ac0SeqToPForm_le {n : Nat} (S : AC0Sequent n) :
    (ac0SeqToPForm S).formSize ≤ 14 * S.size := by
  have hl := formSize_ac02ToPForm_sum_le S.lhs
  have hr := formSize_ac02ToPForm_sum_le S.rhs
  have hll := ac02_len_le_sum S.lhs
  have hrl := ac02_len_le_sum S.rhs
  dsimp only [PForm.listFormSize] at hl
  simp only [ac0SeqToPForm, PForm.formSize_wrapImp, formSize_pformOrList, List.length_map,
    AC0Sequent.size]
  omega

private theorem ac02ToPForm_clauseToAC02_eq {Φ : PCNF} (qc : QClause)
    (hqc : qc ∈ Φ.matrix) :
    ac02ToPForm (clauseToAC02 (qClauseToClause (pcnfVarBound Φ) qc)) = qClauseToPForm qc := by
  have hvars : ∀ l ∈ qc, l.var < pcnfVarBound Φ := fun l hl =>
    lt_pcnfVarBound_of_mem_matrix hqc hl
  dsimp only [clauseToAC02, ac02ToPForm]
  rw [ac02ToPForm_mapList_eq, List.map_map]
  suffices ∀ c : QClause, (∀ l ∈ c, l.var < pcnfVarBound Φ) →
      pformOrList ((qClauseToClause (pcnfVarBound Φ) c).map (ac02ToPForm ∘ litToAC02)) =
        qClauseToPForm c from this qc hvars
  intro c
  induction c with
  | nil => intro _; rfl
  | cons l rest ih =>
      intro hv
      have hl : l.var < pcnfVarBound Φ := hv l List.mem_cons_self
      have hrest := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      simp only [qClauseToClause, hl, ↓reduceDIte, List.map_cons, Function.comp_apply,
        pformOrList, qClauseToPForm, hrest]
      rcases l with ⟨v, s⟩
      cases s <;> rfl

/-! ### Propositional `FDeriv` Combinators for `pformOrList` / `pformAndList` / `AC0FregeStep` -/

private theorem fDeriv_mem_orList {Γ : List PForm} {a : PForm} {B : Nat}
    (ha : a.maxVarSucc ≤ B) :
    ∀ {Δ : List PForm}, a ∈ Δ → (∀ x ∈ Δ, x.maxVarSucc ≤ B) →
      ∃ d : FDeriv Γ (a.imp (pformOrList Δ)),
        FDerivVarOk B d ∧
        d.treeSize ≤ 20 * schemaMaxTree * (PForm.listFormSize Δ + 3 * Δ.length + 2) *
          (Δ.length + 1)
  | [], hm, _ => by cases hm
  | x :: xs, hm, hΔ => by
      have hx : x.maxVarSucc ≤ B := hΔ x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y.maxVarSucc ≤ B := fun y hy => hΔ y (List.mem_cons_of_mem _ hy)
      have hor_var : (pformOrList xs).maxVarSucc ≤ B := maxVarSucc_pformOrList hxs
      have hsz_x := PForm.formSize_pos x
      rcases List.mem_cons.mp hm with rfl | hmem
      · obtain ⟨dS, hdS⟩ := schemaOrInl_ex
        let σ : Nat → PForm := fun v => if v = 0 then a else pformOrList xs
        let d : FDeriv Γ (a.imp (a.or (pformOrList xs))) :=
          (dS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
        refine ⟨d, fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by
          dsimp only [σ]; split <;> assumption) dS), ?_⟩
        have hM : ∀ v, (σ v).formSize ≤ PForm.listFormSize (a :: xs) + 3 * (a :: xs).length + 2 := by
          intro v; dsimp only [σ]; split
          · simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
          · rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        have htr := FDeriv.treeSize_subst_le σ dS
          (PForm.listFormSize (a :: xs) + 3 * (a :: xs).length + 2) (by omega) hM
        have hwk : d.treeSize = (dS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dS.subst σ)
        have hm1 : dS.treeSize * (PForm.listFormSize (a :: xs) + 3 * (a :: xs).length + 2) ≤
            schemaMaxTree * (PForm.listFormSize (a :: xs) + 3 * (a :: xs).length + 2) :=
          Nat.mul_le_mul_right _ hdS
        have hm2 := Nat.mul_le_mul_right (PForm.listFormSize (a :: xs) + 3 * (a :: xs).length + 2)
          (by omega : schemaMaxTree ≤ 20 * schemaMaxTree)
        have hm3 := Nat.le_mul_of_pos_right
          (20 * schemaMaxTree * (PForm.listFormSize (a :: xs) + 3 * (a :: xs).length + 2))
          (Nat.succ_pos (a :: xs).length)
        exact Nat.le_trans (Nat.le_of_eq hwk) (Nat.le_trans htr (Nat.le_trans hm1 (Nat.le_trans hm2 hm3)))
      · obtain ⟨d₀, hok₀, hsz₀⟩ := fDeriv_mem_orList ha hmem hxs
        obtain ⟨dS, hdS⟩ := schemaOrInr_ex
        let σ : Nat → PForm := fun v => if v = 0 then x else pformOrList xs
        let dInr : FDeriv Γ ((pformOrList xs).imp (x.or (pformOrList xs))) :=
          (dS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
        have hokInr : FDerivVarOk B dInr :=
          fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by
            dsimp only [σ]; split <;> assumption) dS)
        let d := fDeriv_comp dInr d₀
        refine ⟨d, fDerivVarOk_comp hokInr hok₀, ?_⟩
        let M := PForm.listFormSize (x :: xs) + 3 * (x :: xs).length + 2
        have hM_ge : PForm.listFormSize xs + 3 * xs.length + 2 ≤ M := by
          simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        have hσ_le : ∀ v, (σ v).formSize ≤ M := fun v => by
          dsimp only [σ]; split
          · simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
          · rw [formSize_pformOrList]; simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        have hInr_sz : dInr.treeSize ≤ schemaMaxTree * M := by
          have hwk : dInr.treeSize = (dS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dS.subst σ)
          rw [hwk]
          exact Nat.le_trans (FDeriv.treeSize_subst_le σ dS M (by omega) hσ_le)
            (Nat.mul_le_mul_right M hdS)
        have ha_le : a.formSize ≤ M := by
          have := formSize_le_listFormSize_of_mem hmem
          simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        have hbc_le : (pformOrList xs).formSize ≤ M ∧ (x.or (pformOrList xs)).formSize ≤ M := by
          rw [formSize_pformOrList, PForm.formSize_or, formSize_pformOrList]
          simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        have hcomp := fDeriv_comp_treeSize_le dInr d₀
        have hd0_le : d₀.treeSize ≤ 20 * schemaMaxTree * M * (xs.length + 1) :=
          Nat.le_trans hsz₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_ge))
        have h1 : 1 ≤ schemaMaxTree := schemaMaxTree_pos
        have h10 : 40 * M + schemaMaxTree * M ≤ 20 * schemaMaxTree * M := by
          have ha1 : 40 * M ≤ 19 * schemaMaxTree * M :=
            Nat.mul_le_mul_right M (by dsimp only [schemaMaxTree]; decide)
          have ha2 : 19 * schemaMaxTree * M + schemaMaxTree * M = 20 * schemaMaxTree * M := by
            rw [show schemaMaxTree * M = 1 * schemaMaxTree * M by simp,
              ← Nat.add_mul, ← Nat.add_mul]
          omega
        have hmul_step : 20 * schemaMaxTree * M * ((x :: xs).length + 1) =
            20 * schemaMaxTree * M * (xs.length + 1) + 20 * schemaMaxTree * M := by
          simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        have hcomp_bound : d.treeSize ≤ dInr.treeSize + d₀.treeSize + 40 * M := by
          dsimp only [d]; omega
        exact Nat.le_trans hcomp_bound (by rw [hmul_step]; omega)

private theorem fDeriv_orList_subset {Γ : List PForm} {B : Nat} {Δ' : List PForm}
    (hΔ' : ∀ x ∈ Δ', x.maxVarSucc ≤ B) :
    ∀ {Δ : List PForm}, (∀ x ∈ Δ, x ∈ Δ') → (∀ x ∈ Δ, x.maxVarSucc ≤ B) →
      ∃ d : FDeriv Γ ((pformOrList Δ).imp (pformOrList Δ')),
        FDerivVarOk B d ∧
        d.treeSize ≤ 40 * schemaMaxTree * (PForm.listFormSize Δ + PForm.listFormSize Δ' +
          3 * Δ.length + 3 * Δ'.length + 4) * (Δ.length + 1) * (Δ'.length + 1)
  | [], _, _ => by
      obtain ⟨dS, hdS⟩ := schemaBotImp_ex
      let σ : Nat → PForm := fun _ => pformOrList Δ'
      let d : FDeriv Γ (PForm.bot.imp (pformOrList Δ')) :=
        (dS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      refine ⟨d, fDerivVarOk_weaken (fDerivVarOk_subst σ (fun _ => maxVarSucc_pformOrList hΔ')
        dS), ?_⟩
      let M := PForm.listFormSize [] + PForm.listFormSize Δ' + 3 * 0 + 3 * Δ'.length + 4
      have htr := FDeriv.treeSize_subst_le σ dS M (by omega) (fun _ => by
        dsimp only [σ, M]; rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil]; omega)
      have hwk : d.treeSize = (dS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dS.subst σ)
      have h1 := Nat.mul_le_mul_right M hdS
      have h2 := Nat.mul_le_mul_right M (by omega : schemaMaxTree ≤ 40 * schemaMaxTree)
      have h3 : 40 * schemaMaxTree * M * (0 + 1) * (Δ'.length + 1) ≥ 40 * schemaMaxTree * M := by
        rw [Nat.mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact Nat.le_trans (Nat.le_of_eq hwk) (Nat.le_trans htr (Nat.le_trans h1 (Nat.le_trans h2 h3)))
  | x :: xs, hsub, hΔ => by
      have hx_mem : x ∈ Δ' := hsub x List.mem_cons_self
      have hx_v : x.maxVarSucc ≤ B := hΔ x List.mem_cons_self
      have hxs_v : ∀ y ∈ xs, y.maxVarSucc ≤ B := fun y hy => hΔ y (List.mem_cons_of_mem _ hy)
      obtain ⟨d₁, hok₁, hsz₁⟩ := fDeriv_mem_orList (Γ := Γ) hx_v hx_mem hΔ'
      obtain ⟨d₂, hok₂, hsz₂⟩ := fDeriv_orList_subset hΔ'
        (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hxs_v
      obtain ⟨dS, hdS⟩ := schemaOrElim_ex
      let σ : Nat → PForm := fun v =>
        if v = 0 then x else if v = 1 then pformOrList xs else pformOrList Δ'
      let dEl : FDeriv Γ ((x.imp (pformOrList Δ')).imp
          (((pformOrList xs).imp (pformOrList Δ')).imp
            ((x.or (pformOrList xs)).imp (pformOrList Δ')))) :=
        (dS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      have hokEl : FDerivVarOk B dEl :=
        fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by
          dsimp only [σ]; split
          · exact hx_v
          · split
            · exact maxVarSucc_pformOrList hxs_v
            · exact maxVarSucc_pformOrList hΔ') dS)
      refine ⟨.mp (.mp dEl d₁) d₂, ⟨⟨hokEl, hok₁⟩, hok₂⟩, ?_⟩
      let M := PForm.listFormSize (x :: xs) + PForm.listFormSize Δ' +
        3 * (x :: xs).length + 3 * Δ'.length + 4
      have hM_xs : PForm.listFormSize xs + PForm.listFormSize Δ' +
          3 * xs.length + 3 * Δ'.length + 4 ≤ M := by
        simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hM_d1 : PForm.listFormSize Δ' + 3 * Δ'.length + 2 ≤ M := by
        simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hσ_le : ∀ v, (σ v).formSize ≤ M := fun v => by
        dsimp only [σ, M]; split
        · simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        · split
          · rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
          · rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hdEl_sz : dEl.treeSize ≤ schemaMaxTree * M := by
        have hwk : dEl.treeSize = (dS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dS.subst σ)
        rw [hwk]
        exact Nat.le_trans (FDeriv.treeSize_subst_le σ dS M (by omega) hσ_le)
          (Nat.mul_le_mul_right M hdS)
      have h1_le : d₁.treeSize ≤ 20 * schemaMaxTree * M * (Δ'.length + 1) :=
        Nat.le_trans hsz₁ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_d1))
      have h2_le : d₂.treeSize ≤ 40 * schemaMaxTree * M * (xs.length + 1) * (Δ'.length + 1) :=
        Nat.le_trans hsz₂ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hM_xs)))
      have hf1 : (((pformOrList xs).imp (pformOrList Δ')).imp
          ((x.or (pformOrList xs)).imp (pformOrList Δ'))).formSize ≤ 5 * M := by
        simp only [PForm.formSize, PForm.formSize_or, formSize_pformOrList, M, listFormSize_cons,
          List.length_cons]; omega
      have hf2 : ((x.or (pformOrList xs)).imp (pformOrList Δ')).formSize ≤ 3 * M := by
        simp only [PForm.formSize, PForm.formSize_or, formSize_pformOrList, M, listFormSize_cons,
          List.length_cons]; omega
      have hsch1 : 1 ≤ schemaMaxTree := schemaMaxTree_pos
      have hstep : dEl.treeSize + d₁.treeSize + 5 * M + 3 * M ≤
          40 * schemaMaxTree * M * (Δ'.length + 1) := by
        have h8 : schemaMaxTree * M + 8 * M ≤ 20 * schemaMaxTree * M := by
          have ha1 : 8 * M ≤ 19 * schemaMaxTree * M := Nat.mul_le_mul_right M (by omega)
          have ha2 : schemaMaxTree * M + 19 * schemaMaxTree * M = 20 * schemaMaxTree * M := by
            rw [show schemaMaxTree * M = 1 * schemaMaxTree * M by simp,
              ← Nat.add_mul, ← Nat.add_mul]
          omega
        have hpos : 1 ≤ Δ'.length + 1 := Nat.succ_pos _
        have hmul : 20 * schemaMaxTree * M ≤ 20 * schemaMaxTree * M * (Δ'.length + 1) :=
          Nat.le_mul_of_pos_right _ hpos
        have heq : 20 * schemaMaxTree * M * (Δ'.length + 1) +
            20 * schemaMaxTree * M * (Δ'.length + 1) =
            40 * schemaMaxTree * M * (Δ'.length + 1) := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        omega
      have htot : 40 * schemaMaxTree * M * ((x :: xs).length + 1) * (Δ'.length + 1) =
          40 * schemaMaxTree * M * (xs.length + 1) * (Δ'.length + 1) +
          40 * schemaMaxTree * M * (Δ'.length + 1) := by
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
      have hgoal : (FDeriv.mp (.mp dEl d₁) d₂).treeSize =
          dEl.treeSize + d₁.treeSize +
          (((pformOrList xs).imp (pformOrList Δ')).imp
            ((x.or (pformOrList xs)).imp (pformOrList Δ'))).formSize +
          d₂.treeSize + ((x.or (pformOrList xs)).imp (pformOrList Δ')).formSize := rfl
      refine Nat.le_trans (Nat.le_of_eq hgoal) ?_
      change _ ≤ 40 * schemaMaxTree * M * ((x :: xs).length + 1) * (Δ'.length + 1)
      rw [htot]; omega

private theorem fDeriv_andList_proj {Γ : List PForm} {B : Nat} :
    ∀ (xs : List PForm) (k : Nat), k < xs.length → (∀ x ∈ xs, x.maxVarSucc ≤ B) →
      ∃ d : FDeriv Γ ((pformAndList xs).imp (xs.getD k PForm.bot)),
        FDerivVarOk B d ∧
        d.treeSize ≤ 20 * schemaMaxTree * (PForm.listFormSize xs + 5 * xs.length + 4) *
          (xs.length + 1)
  | [], _, hk, _ => by cases hk
  | x :: xs, 0, _, hxs => by
      have hx : x.maxVarSucc ≤ B := hxs x List.mem_cons_self
      have hrest : ∀ y ∈ xs, y.maxVarSucc ≤ B := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      obtain ⟨dS, hdS⟩ := schemaAndInl_ex
      let σ : Nat → PForm := fun v => if v = 0 then x else pformAndList xs
      let d : FDeriv Γ ((x.and (pformAndList xs)).imp x) :=
        (dS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      refine ⟨d, fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by
        dsimp only [σ]; split
        · exact hx
        · exact maxVarSucc_pformAndList hrest) dS), ?_⟩
      let M := PForm.listFormSize (x :: xs) + 5 * (x :: xs).length + 4
      have htr := FDeriv.treeSize_subst_le σ dS M (by omega) (fun v => by
        dsimp only [σ, M]; split
        · simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        · rw [formSize_pformAndList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega)
      have hwk : d.treeSize = (dS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dS.subst σ)
      have h1 := Nat.mul_le_mul_right M hdS
      have h2 := Nat.mul_le_mul_right M (by omega : schemaMaxTree ≤ 20 * schemaMaxTree)
      have h3 := Nat.le_mul_of_pos_right (20 * schemaMaxTree * M) (Nat.succ_pos (x :: xs).length)
      exact Nat.le_trans (Nat.le_of_eq hwk) (Nat.le_trans htr (Nat.le_trans h1 (Nat.le_trans h2 h3)))
  | x :: xs, k + 1, hk, hxs => by
      have hx : x.maxVarSucc ≤ B := hxs x List.mem_cons_self
      have hrest : ∀ y ∈ xs, y.maxVarSucc ≤ B := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      obtain ⟨d₀, hok₀, hsz₀⟩ := fDeriv_andList_proj xs k (Nat.lt_of_succ_lt_succ hk) hrest
      obtain ⟨dS, hdS⟩ := schemaAndInr_ex
      let σ : Nat → PForm := fun v => if v = 0 then x else pformAndList xs
      let dInr : FDeriv Γ ((x.and (pformAndList xs)).imp (pformAndList xs)) :=
        (dS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      have hokInr : FDerivVarOk B dInr :=
        fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by
          dsimp only [σ]; split
          · exact hx
          · exact maxVarSucc_pformAndList hrest) dS)
      refine ⟨fDeriv_comp d₀ dInr, fDerivVarOk_comp hok₀ hokInr, ?_⟩
      let M := PForm.listFormSize (x :: xs) + 5 * (x :: xs).length + 4
      have hM_xs : PForm.listFormSize xs + 5 * xs.length + 4 ≤ M := by
        simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hInr_sz : dInr.treeSize ≤ schemaMaxTree * M := by
        have hwk : dInr.treeSize = (dS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dS.subst σ)
        rw [hwk]
        exact Nat.le_trans (FDeriv.treeSize_subst_le σ dS M (by omega) (fun v => by
          dsimp only [σ, M]; split
          · simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
          · rw [formSize_pformAndList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega))
          (Nat.mul_le_mul_right M hdS)
      have hd0_le : d₀.treeSize ≤ 20 * schemaMaxTree * M * (xs.length + 1) :=
        Nat.le_trans hsz₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_xs))
      have hcomp := fDeriv_comp_treeSize_le d₀ dInr
      have hmem_k : xs.getD k PForm.bot ∈ xs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ hk)]
        exact List.getElem_mem _
      have hget_sz : (xs.getD k PForm.bot).formSize ≤ M := by
        have := formSize_le_listFormSize_of_mem hmem_k
        simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hA_sz : (x.and (pformAndList xs)).formSize ≤ M ∧ (pformAndList xs).formSize ≤ M := by
        rw [PForm.formSize_and, formSize_pformAndList]
        simp only [M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hsch1 : 1 ≤ schemaMaxTree := schemaMaxTree_pos
      have hstep : 30 * M + schemaMaxTree * M ≤ 20 * schemaMaxTree * M := by
        have ha1 : 30 * M ≤ 19 * schemaMaxTree * M :=
          Nat.mul_le_mul_right M (by dsimp only [schemaMaxTree]; decide)
        have ha2 : 19 * schemaMaxTree * M + schemaMaxTree * M = 20 * schemaMaxTree * M := by
          rw [show schemaMaxTree * M = 1 * schemaMaxTree * M by simp,
            ← Nat.add_mul, ← Nat.add_mul]
        omega
      have htot : 20 * schemaMaxTree * M * ((x :: xs).length + 1) =
          20 * schemaMaxTree * M * (xs.length + 1) + 20 * schemaMaxTree * M := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      have hcomp_bound : (fDeriv_comp d₀ dInr).treeSize ≤ d₀.treeSize + dInr.treeSize + 30 * M := by
        omega
      change (fDeriv_comp d₀ dInr).treeSize ≤ 20 * schemaMaxTree * M * ((x :: xs).length + 1)
      rw [htot]; omega

/-- Lift any `FDeriv [] φ` under `PForm.wrapImp Γ` inside `QEFDerives`. -/
private theorem qef_wrapImp_0 {Φ : PCNF} {base : Nat} {defs avail Γ : List PForm} {φ : PForm}
    (d : FDeriv [] φ) (hok : FDerivVarOk (base + defs.length) d)
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ base + defs.length) :
    QEFDerives Φ base defs avail (PForm.wrapImp Γ φ)
      (d.treeSize + 20 * (PForm.listFormSize Γ + Γ.length + 1) *
        (PForm.listFormSize Γ + φ.formSize + 1)) := by
  let hyps := avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ)
  let d' : FDeriv hyps (PForm.wrapImp Γ φ) :=
    fDeriv_wrapImp_lift hyps Γ (d.weaken (fun _ h => False.elim (List.not_mem_nil h)))
  have hok' : FDerivVarOk (base + defs.length) d' :=
    fDerivVarOk_wrapImp_lift hΓ (fDerivVarOk_weaken hok)
  have htr : d'.treeSize ≤ d.treeSize + 20 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + φ.formSize + 1) := by
    have h0 := fDeriv_wrapImp_lift_treeSize_le hyps Γ (d.weaken (fun _ h => False.elim (List.not_mem_nil h)))
    rw [FDeriv.treeSize_weaken] at h0
    exact Nat.le_trans h0 (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 20))) _)
  exact (QEFDerives.of_fDeriv d' hok').mono (fun _ h => h) htr

/-- Apply `FDeriv [] (A → B)` under `PForm.wrapImp Γ` to `wrapImp Γ A` inside `QEFDerives`. -/
private theorem qef_wrapImp_1 {Φ : PCNF} {base : Nat} {defs avail Γ : List PForm} {A B : PForm}
    {cA : Nat}
    (d : FDeriv [] (A.imp B)) (hok : FDerivVarOk (base + defs.length) d)
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ base + defs.length)
    (hA : QEFDerives Φ base defs avail (PForm.wrapImp Γ A) cA) :
    QEFDerives Φ base defs avail (PForm.wrapImp Γ B)
      (cA + d.treeSize +
        20 * (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + A.formSize + B.formSize + 2) +
        72 * (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + Γ.length + A.formSize + B.formSize + 2) +
        (Γ.length + PForm.listFormSize Γ + A.formSize + B.formSize + 2) * 3) := by
  have hAB_var := fDerivVarOk_goal hok
  have hA_var : A.maxVarSucc ≤ base + defs.length := (Nat.max_le.mp hAB_var).1
  have hB_var : B.maxVarSucc ≤ base + defs.length := (Nat.max_le.mp hAB_var).2
  let hyps := avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ)
  have hLift := qef_wrapImp_0 (Φ := Φ) (base := base) (defs := defs) (avail := avail) d hok hΓ
  let dMP : FDeriv hyps
      ((PForm.wrapImp Γ (A.imp B)).imp ((PForm.wrapImp Γ A).imp (PForm.wrapImp Γ B))) :=
    fDeriv_wrapImp_mp_schema hyps Γ A B
  have hMP_ok : FDerivVarOk (base + defs.length) dMP :=
    fDerivVarOk_wrapImp_mp_schema hΓ hA_var hB_var
  have hMP_sz : dMP.treeSize ≤ 72 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + A.formSize + B.formSize + 2) :=
    fDeriv_wrapImp_mp_schema_treeSize_le hyps Γ A B
  have hStep1 := QEFDerives.mp (QEFDerives.of_fDeriv dMP hMP_ok) hLift
    (Nat.max_le.mpr ⟨maxVarSucc_wrapImp_le hΓ hA_var, maxVarSucc_wrapImp_le hΓ hB_var⟩)
  have hStep2 := QEFDerives.mp hStep1 hA (maxVarSucc_wrapImp_le hΓ hB_var)
  refine hStep2.mono (fun _ h => h) ?_
  have hsz1 : ((PForm.wrapImp Γ A).imp (PForm.wrapImp Γ B)).formSize =
      1 + (Γ.length + PForm.listFormSize Γ + A.formSize) +
        (Γ.length + PForm.listFormSize Γ + B.formSize) := by
    simp only [PForm.formSize, PForm.formSize_wrapImp]; rfl
  have hsz2 : (PForm.wrapImp Γ B).formSize = Γ.length + PForm.listFormSize Γ + B.formSize :=
    PForm.formSize_wrapImp Γ B
  have hszAB : (A.imp B).formSize = 1 + A.formSize + B.formSize := rfl
  rw [hsz1, hsz2, hszAB]
  have h1 : PForm.listFormSize Γ + (1 + A.formSize + B.formSize) + 1 =
      PForm.listFormSize Γ + A.formSize + B.formSize + 2 := by omega
  rw [h1]
  omega

/-- Apply `FDeriv [] (A → B → C)` under `PForm.wrapImp Γ` to `wrapImp Γ A` and `wrapImp Γ B`. -/
private theorem qef_wrapImp_2 {Φ : PCNF} {base : Nat} {defs avail Γ : List PForm}
    {A B C : PForm} {cA cB : Nat}
    (d : FDeriv [] (A.imp (B.imp C))) (hok : FDerivVarOk (base + defs.length) d)
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ base + defs.length)
    (hA : QEFDerives Φ base defs avail (PForm.wrapImp Γ A) cA)
    (hB : QEFDerives Φ base defs avail (PForm.wrapImp Γ B) cB) :
    QEFDerives Φ base defs avail (PForm.wrapImp Γ C)
      (cA + cB + d.treeSize +
        250 * (PForm.listFormSize Γ + Γ.length + 2) *
          (PForm.listFormSize Γ + Γ.length + A.formSize + B.formSize + C.formSize + 4)) := by
  have hABC_var := fDerivVarOk_goal hok
  have hBC_var := (Nat.max_le.mp hABC_var).2
  have hB_var : B.maxVarSucc ≤ base + defs.length := (Nat.max_le.mp hBC_var).1
  have hC_var : C.maxVarSucc ≤ base + defs.length := (Nat.max_le.mp hBC_var).2
  have h1 := qef_wrapImp_1 d hok hΓ hA
  let hyps := avail ++ (pefExtHyps base defs ++ pcnfMatrixPForms Φ)
  let dMP : FDeriv hyps
      ((PForm.wrapImp Γ (B.imp C)).imp ((PForm.wrapImp Γ B).imp (PForm.wrapImp Γ C))) :=
    fDeriv_wrapImp_mp_schema hyps Γ B C
  have hMP_ok : FDerivVarOk (base + defs.length) dMP :=
    fDerivVarOk_wrapImp_mp_schema hΓ hB_var hC_var
  have hMP_sz : dMP.treeSize ≤ 72 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + B.formSize + C.formSize + 2) :=
    fDeriv_wrapImp_mp_schema_treeSize_le hyps Γ B C
  have h2 := QEFDerives.mp (QEFDerives.of_fDeriv dMP hMP_ok) h1
    (Nat.max_le.mpr ⟨maxVarSucc_wrapImp_le hΓ hB_var, maxVarSucc_wrapImp_le hΓ hC_var⟩)
  have h3 := QEFDerives.mp h2 hB (maxVarSucc_wrapImp_le hΓ hC_var)
  refine h3.mono (fun _ h => h) ?_
  let K := PForm.listFormSize Γ + Γ.length + 2
  let M := PForm.listFormSize Γ + Γ.length + A.formSize + B.formSize + C.formSize + 4
  have hsz_bc : (B.imp C).formSize = 1 + B.formSize + C.formSize := rfl
  have hsz1 : ((PForm.wrapImp Γ B).imp (PForm.wrapImp Γ C)).formSize =
      1 + (Γ.length + PForm.listFormSize Γ + B.formSize) +
        (Γ.length + PForm.listFormSize Γ + C.formSize) := by
    simp only [PForm.formSize, PForm.formSize_wrapImp]; rfl
  have hsz2 : (PForm.wrapImp Γ C).formSize = Γ.length + PForm.listFormSize Γ + C.formSize :=
    PForm.formSize_wrapImp Γ C
  rw [hsz_bc, hsz1, hsz2]
  have hp1 : (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + A.formSize + (1 + B.formSize + C.formSize) + 2) ≤ K * M :=
    Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
  have hp2 : (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + A.formSize + (1 + B.formSize + C.formSize) + 2) ≤ K * M :=
    Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
  have hp3 : (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + B.formSize + C.formSize + 2) ≤ K * M :=
    Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [M]; omega)
  have hp4 : M ≤ K * M := Nat.le_mul_of_pos_left M (by dsimp only [K]; omega)
  have hlin : (Γ.length + PForm.listFormSize Γ + A.formSize + (1 + B.formSize + C.formSize) + 2) * 3 +
      (1 + (Γ.length + PForm.listFormSize Γ + B.formSize) +
        (Γ.length + PForm.listFormSize Γ + C.formSize)) +
      (Γ.length + PForm.listFormSize Γ + C.formSize) ≤ 20 * M := by
    dsimp only [M]; omega
  have h20 : 20 * M ≤ 20 * (K * M) := Nat.mul_le_mul_left 20 hp4
  have h72a : 72 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + B.formSize + C.formSize + 2) ≤ 72 * (K * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 72 hp3
  have h72b : 72 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + Γ.length + A.formSize + (1 + B.formSize + C.formSize) + 2) ≤
      72 * (K * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 72 hp2
  have h20a : 20 * (PForm.listFormSize Γ + Γ.length + 1) *
      (PForm.listFormSize Γ + A.formSize + (1 + B.formSize + C.formSize) + 2) ≤
      20 * (K * M) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20 hp1
  change _ ≤ cA + cB + d.treeSize + 250 * K * M
  rw [Nat.mul_assoc 250 K M]
  omega

/-- Derive `PForm.wrapImp Γ (pformOrList (pformAndList xs :: Δ))` from
`PForm.wrapImp Γ (pformOrList (x :: Δ))` for every `x ∈ xs`. -/
private theorem qef_andR_list {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {Γ Δ : List PForm}
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ base + defs.length)
    (hΔ : ∀ x ∈ Δ, x.maxVarSucc ≤ base + defs.length) :
    ∀ xs : List PForm, (∀ x ∈ xs, x.maxVarSucc ≤ base + defs.length) →
      (∀ x ∈ xs, PForm.wrapImp Γ (pformOrList (x :: Δ)) ∈ avail) →
      QEFDerives Φ base defs avail (PForm.wrapImp Γ (pformOrList (pformAndList xs :: Δ)))
        (3000 * schemaMaxTree * (PForm.listFormSize Γ + PForm.listFormSize Δ +
          PForm.listFormSize xs + 5 * (Γ.length + Δ.length + xs.length) + 12) ^ 2 *
          (xs.length + 1)) := by
  intro xs
  induction xs with
  | nil =>
      intro _ _
      obtain ⟨dT, hdT⟩ := schemaTop_ex
      obtain ⟨dO, hdO⟩ := schemaOrInl_ex
      let D := pformOrList Δ
      let σ : Nat → PForm := fun v => if v = 0 then PForm.top else D
      let dTop : FDeriv [] PForm.top := dT.subst (fun _ => PForm.bot)
      let d0 : FDeriv [] (PForm.top.or D) := .mp (dO.subst σ) dTop
      have hok0 : FDerivVarOk (base + defs.length) d0 :=
        ⟨fDerivVarOk_subst σ (fun v => by
          dsimp only [σ]; split
          · exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩
          · exact maxVarSucc_pformOrList hΔ) dO,
         fDerivVarOk_subst (fun _ => PForm.bot) (fun _ => Nat.zero_le _) dT⟩
      have h := qef_wrapImp_0 (Φ := Φ) (base := base) (defs := defs) (avail := avail) d0 hok0 hΓ
      refine h.mono (fun _ hx => hx) ?_
      let M := PForm.listFormSize Γ + PForm.listFormSize Δ +
        PForm.listFormSize [] + 5 * (Γ.length + Δ.length + 0) + 12
      have hD_le : D.formSize ≤ M := by
        dsimp only [D, M]; rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil]; omega
      have htr1 : (dO.subst σ).treeSize ≤ schemaMaxTree * M :=
        Nat.le_trans (FDeriv.treeSize_subst_le σ dO M (by dsimp only [M]; omega) (fun v => by
          dsimp only [σ, M]; split
          · rw [PForm.formSize_top]; omega
          · exact hD_le)) (Nat.mul_le_mul_right M hdO)
      have htr2 : dTop.treeSize ≤ schemaMaxTree * M :=
        Nat.le_trans (FDeriv.treeSize_subst_le (fun _ => PForm.bot) dT M
          (by dsimp only [M]; omega) (fun _ => by simp only [PForm.formSize, M]; omega))
          (Nat.mul_le_mul_right M hdT)
      have hd0_sz : d0.treeSize ≤ 3 * schemaMaxTree * M := by
        have hsch : 1 ≤ schemaMaxTree := schemaMaxTree_pos
        have hMpos : 1 ≤ M := by dsimp only [M]; omega
        have htop_or : (PForm.top.or D).formSize ≤ schemaMaxTree * M := by
          rw [PForm.formSize_or, PForm.formSize_top]
          have : D.formSize + 6 ≤ M := by
            dsimp only [D, M]; rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil]; omega
          exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left M hsch)
        have hsum3 : schemaMaxTree * M + schemaMaxTree * M + schemaMaxTree * M =
            3 * schemaMaxTree * M := by
          rw [show schemaMaxTree * M = 1 * schemaMaxTree * M by simp,
            ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        have heq : d0.treeSize = (dO.subst σ).treeSize + dTop.treeSize +
            (PForm.top.or D).formSize := rfl
        rw [heq]; omega
      have hprod : (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + (PForm.top.or D).formSize + 1) ≤ M ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul (by dsimp only [M]; omega) (by
          rw [PForm.formSize_or, PForm.formSize_top]
          dsimp only [D, M]; rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil]; omega)
      have hM_le_sq : M ≤ M ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right M (by dsimp only [M]; omega)
      have hsch : 1 ≤ schemaMaxTree := schemaMaxTree_pos
      have h1 : 3 * schemaMaxTree * M ≤ 3 * schemaMaxTree * M ^ 2 :=
        Nat.mul_le_mul_left _ hM_le_sq
      have h2 : 20 * M ^ 2 ≤ 20 * schemaMaxTree * M ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 20 hsch)
      have h20 : 20 * (PForm.listFormSize Γ + Γ.length + 1) *
          (PForm.listFormSize Γ + (PForm.top.or D).formSize + 1) ≤ 20 * M ^ 2 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20 hprod
      simp only [pformAndList, pformOrList, List.length_nil, Nat.zero_add, Nat.mul_one]
      have h3000 : 3 * schemaMaxTree * M ^ 2 + 20 * schemaMaxTree * M ^ 2 ≤
          3000 * schemaMaxTree * M ^ 2 := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3 + 20 ≤ 3000))
      dsimp only [M] at h1 h2 h20 h3000 hd0_sz ⊢; omega
  | cons x xs ih =>
      intro hxs hav
      have hx_v : x.maxVarSucc ≤ base + defs.length := hxs x List.mem_cons_self
      have hxs_v : ∀ y ∈ xs, y.maxVarSucc ≤ base + defs.length :=
        fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hih := ih hxs_v (fun y hy => hav y (List.mem_cons_of_mem _ hy))
      have hx_drv : QEFDerives Φ base defs avail (PForm.wrapImp Γ (pformOrList (x :: Δ))) 0 :=
        QEFDerives.of_avail (hav x List.mem_cons_self)
      obtain ⟨dS, hdS⟩ := schemaAndOrCombine_ex
      let D := pformOrList Δ
      let Y := pformAndList xs
      let σ : Nat → PForm := fun v => if v = 0 then x else if v = 1 then Y else D
      let dComb : FDeriv [] ((x.or D).imp ((Y.or D).imp ((x.and Y).or D))) :=
        dS.subst σ
      have hokComb : FDerivVarOk (base + defs.length) dComb :=
        fDerivVarOk_subst σ (fun v => by
          dsimp only [σ]; split
          · exact hx_v
          · split
            · exact maxVarSucc_pformAndList hxs_v
            · exact maxVarSucc_pformOrList hΔ) dS
      have hstep := qef_wrapImp_2 dComb hokComb hΓ hx_drv hih
      refine hstep.mono (fun _ hx => hx) ?_
      let M := PForm.listFormSize Γ + PForm.listFormSize Δ +
        PForm.listFormSize (x :: xs) + 5 * (Γ.length + Δ.length + (x :: xs).length) + 12
      let M' := PForm.listFormSize Γ + PForm.listFormSize Δ +
        PForm.listFormSize xs + 5 * (Γ.length + Δ.length + xs.length) + 12
      have hM'_le : M' ≤ M := by
        simp only [M, M', listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hih_le : 3000 * schemaMaxTree * M' ^ 2 * (xs.length + 1) ≤
          3000 * schemaMaxTree * M ^ 2 * (xs.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM'_le 2))
      have hσ_le : ∀ v, (σ v).formSize ≤ M := fun v => by
        dsimp only [σ, M, Y, D]; split
        · simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        · split
          · rw [formSize_pformAndList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
          · rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hdComb_sz : dComb.treeSize ≤ schemaMaxTree * M :=
        Nat.le_trans (FDeriv.treeSize_subst_le σ dS M (by dsimp only [M]; omega) hσ_le)
          (Nat.mul_le_mul_right M hdS)
      have hM_le_sq : M ≤ M ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right M (by dsimp only [M]; omega)
      have hsch : 1 ≤ schemaMaxTree := schemaMaxTree_pos
      have hdComb_sq : dComb.treeSize ≤ schemaMaxTree * M ^ 2 :=
        Nat.le_trans hdComb_sz (Nat.mul_le_mul_left _ hM_le_sq)
      have hbig : (PForm.listFormSize Γ + Γ.length + 2) *
          (PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
            ((x.and Y).or D).formSize + 4) ≤ 10 * M ^ 2 := by
        have h1 : PForm.listFormSize Γ + Γ.length + 2 ≤ M := by dsimp only [M]; omega
        have h2 : PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
            ((x.and Y).or D).formSize + 4 ≤ 10 * M := by
          simp only [PForm.formSize_or, PForm.formSize_and, Y, D, formSize_pformAndList,
            formSize_pformOrList, M, listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        have hp := Nat.mul_le_mul h1 h2
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hp
        exact hp
      have h250 : 250 * (PForm.listFormSize Γ + Γ.length + 2) *
          (PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
            ((x.and Y).or D).formSize + 4) ≤ 2500 * schemaMaxTree * M ^ 2 := by
        have h1 : 250 * (PForm.listFormSize Γ + Γ.length + 2) *
            (PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
              ((x.and Y).or D).formSize + 4) ≤ 2500 * M ^ 2 := by
          rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 250 hbig)
            (by rw [← Nat.mul_assoc])
        exact Nat.le_trans h1 (Nat.mul_le_mul_right (M ^ 2) (Nat.le_mul_of_pos_right 2500 hsch))
      have htot : 3000 * schemaMaxTree * M ^ 2 * ((x :: xs).length + 1) =
          3000 * schemaMaxTree * M ^ 2 * (xs.length + 1) + 3000 * schemaMaxTree * M ^ 2 := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      have hcomb_sum : schemaMaxTree * M ^ 2 + 2500 * schemaMaxTree * M ^ 2 ≤
          3000 * schemaMaxTree * M ^ 2 := by
        have : 2501 * schemaMaxTree * M ^ 2 ≤ 3000 * schemaMaxTree * M ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2501 ≤ 3000))
        have heq : schemaMaxTree * M ^ 2 + 2500 * schemaMaxTree * M ^ 2 =
            2501 * schemaMaxTree * M ^ 2 := by
          rw [show schemaMaxTree * M ^ 2 = 1 * schemaMaxTree * M ^ 2 by simp,
            ← Nat.add_mul, ← Nat.add_mul]
        omega
      change 0 + 3000 * schemaMaxTree * M' ^ 2 * (xs.length + 1) + dComb.treeSize +
        250 * (PForm.listFormSize Γ + Γ.length + 2) *
          (PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
            ((x.and Y).or D).formSize + 4) ≤ 3000 * schemaMaxTree * M ^ 2 * ((x :: xs).length + 1)
      rw [htot, Nat.zero_add]
      calc 3000 * schemaMaxTree * M' ^ 2 * (xs.length + 1) + dComb.treeSize +
            250 * (PForm.listFormSize Γ + Γ.length + 2) *
              (PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
                ((x.and Y).or D).formSize + 4)
          = 3000 * schemaMaxTree * M' ^ 2 * (xs.length + 1) +
            (dComb.treeSize + 250 * (PForm.listFormSize Γ + Γ.length + 2) *
              (PForm.listFormSize Γ + Γ.length + (x.or D).formSize + (Y.or D).formSize +
                ((x.and Y).or D).formSize + 4)) := Nat.add_assoc _ _ _
        _ ≤ 3000 * schemaMaxTree * M ^ 2 * (xs.length + 1) +
            (schemaMaxTree * M ^ 2 + 2500 * schemaMaxTree * M ^ 2) :=
              Nat.add_le_add hih_le (Nat.add_le_add hdComb_sq h250)
        _ ≤ 3000 * schemaMaxTree * M ^ 2 * (xs.length + 1) + 3000 * schemaMaxTree * M ^ 2 :=
              Nat.add_le_add_left hcomb_sum _

/-- Derive `PForm.wrapImp (pformOrList xs :: Γ) D` from `PForm.wrapImp (x :: Γ) D`
for every `x ∈ xs`. -/
private theorem qef_orL_list {Φ : PCNF} {base : Nat} {defs avail : List PForm}
    {Γ : List PForm} {D : PForm}
    (hΓ : ∀ x ∈ Γ, x.maxVarSucc ≤ base + defs.length)
    (hD : D.maxVarSucc ≤ base + defs.length) :
    ∀ xs : List PForm, (∀ x ∈ xs, x.maxVarSucc ≤ base + defs.length) →
      (∀ x ∈ xs, PForm.wrapImp (x :: Γ) D ∈ avail) →
      QEFDerives Φ base defs avail (PForm.wrapImp (pformOrList xs :: Γ) D)
        (20 * schemaMaxTree * (PForm.listFormSize Γ + Γ.length + D.formSize +
          PForm.listFormSize xs + 3 * xs.length + 6) * (xs.length + 1)) := by
  intro xs
  let W := PForm.wrapImp Γ D
  have hW_var : W.maxVarSucc ≤ base + defs.length := maxVarSucc_wrapImp_le hΓ hD
  have hW_sz : W.formSize = Γ.length + PForm.listFormSize Γ + D.formSize := PForm.formSize_wrapImp Γ D
  induction xs with
  | nil =>
      intro _ _
      let σ : Nat → PForm := fun _ => W
      let M := PForm.listFormSize Γ + Γ.length + D.formSize + 0 + 0 + 6
      have h := QEFDerives.of_schema_le (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        schemaBotImp_ex σ (M := M) (by dsimp only [M]; omega)
        (fun _ => by dsimp only [σ, M]; omega) (fun _ => hW_var)
      refine h.mono (fun _ hx => hx) ?_
      have h2 := Nat.mul_le_mul_right M (by omega : schemaMaxTree ≤ 20 * schemaMaxTree)
      simp only [pformOrList, PForm.wrapImp, List.length_nil, Nat.zero_add, Nat.mul_one,
        listFormSize_nil]
      exact h2
  | cons x xs ih =>
      intro hxs hav
      have hx_v : x.maxVarSucc ≤ base + defs.length := hxs x List.mem_cons_self
      have hxs_v : ∀ y ∈ xs, y.maxVarSucc ≤ base + defs.length :=
        fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have hih := ih hxs_v (fun y hy => hav y (List.mem_cons_of_mem _ hy))
      have hx_drv : QEFDerives Φ base defs avail (x.imp W) 0 :=
        QEFDerives.of_avail (hav x List.mem_cons_self)
      let Y := pformOrList xs
      let σ : Nat → PForm := fun v => if v = 0 then x else if v = 1 then Y else W
      let M := PForm.listFormSize Γ + Γ.length + D.formSize +
        PForm.listFormSize (x :: xs) + 3 * (x :: xs).length + 6
      have hσ_sz : ∀ v, (σ v).formSize ≤ M := fun v => by
        dsimp only [σ, M, Y]; split
        · simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
        · split
          · rw [formSize_pformOrList]; simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega
          · omega
      have hσ_var : ∀ v, (σ v).maxVarSucc ≤ base + defs.length := fun v => by
        dsimp only [σ]; split
        · exact hx_v
        · split
          · exact maxVarSucc_pformOrList hxs_v
          · exact hW_var
      have hEl := QEFDerives.of_schema_le (Φ := Φ) (base := base) (defs := defs) (avail := avail)
        schemaOrElim_ex σ (M := M) (by dsimp only [M]; omega) hσ_sz hσ_var
      have h1 := QEFDerives.mp hEl hx_drv
        (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨maxVarSucc_pformOrList hxs_v, hW_var⟩,
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hx_v, Nat.zero_le _⟩,
            maxVarSucc_pformOrList hxs_v⟩, hW_var⟩⟩)
      have h2 := QEFDerives.mp h1 hih
        (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hx_v, Nat.zero_le _⟩,
          maxVarSucc_pformOrList hxs_v⟩, hW_var⟩)
      refine h2.mono (fun _ hx => hx) ?_
      let M' := PForm.listFormSize Γ + Γ.length + D.formSize +
        PForm.listFormSize xs + 3 * xs.length + 6
      have hM'_le : M' ≤ M := by
        simp only [M, M', listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hih_le : 20 * schemaMaxTree * M' * (xs.length + 1) ≤
          20 * schemaMaxTree * M * (xs.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM'_le)
      have hsch : 1 ≤ schemaMaxTree := schemaMaxTree_pos
      have hf1 : ((Y.imp W).imp ((x.or Y).imp W)).formSize ≤ 6 * M := by
        simp only [PForm.formSize, PForm.formSize_or, Y, formSize_pformOrList, hW_sz, M,
          listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hf2 : ((x.or Y).imp W).formSize ≤ 3 * M := by
        simp only [PForm.formSize, PForm.formSize_or, Y, formSize_pformOrList, hW_sz, M,
          listFormSize_cons, listFormSize_nil, List.length_cons]; omega
      have hstep : schemaMaxTree * M + 9 * M ≤ 20 * schemaMaxTree * M := by
        have ha1 : 9 * M ≤ 19 * schemaMaxTree * M := Nat.mul_le_mul_right M (by omega)
        have ha2 : schemaMaxTree * M + 19 * schemaMaxTree * M = 20 * schemaMaxTree * M := by
          rw [show schemaMaxTree * M = 1 * schemaMaxTree * M by simp,
            ← Nat.add_mul, ← Nat.add_mul]
        omega
      have htot : 20 * schemaMaxTree * M * ((x :: xs).length + 1) =
          20 * schemaMaxTree * M * (xs.length + 1) + 20 * schemaMaxTree * M := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      change schemaMaxTree * M + 0 + ((Y.imp W).imp ((x.or Y).imp W)).formSize +
        20 * schemaMaxTree * M' * (xs.length + 1) + ((x.or Y).imp W).formSize ≤
        20 * schemaMaxTree * M * ((x :: xs).length + 1)
      rw [htot]; omega

/-- Unwrap `PForm.wrapImp Xs R` inside any context `Γ` containing every formula of `Xs`. -/
private theorem fDeriv_unwrapImp {Γ : List PForm} {B : Nat} :
    ∀ (Xs : List PForm) (R : PForm),
      (∀ x ∈ Xs, x ∈ Γ) → (∀ x ∈ Xs, x.maxVarSucc ≤ B) → R.maxVarSucc ≤ B →
      ∀ d0 : FDeriv Γ (PForm.wrapImp Xs R), FDerivVarOk B d0 →
        ∃ d : FDeriv Γ R, FDerivVarOk B d ∧
          d.treeSize ≤ d0.treeSize +
            (Xs.length + 1) * (PForm.listFormSize Xs + Xs.length + R.formSize + 1)
  | [], _, _, _, _, d0, hok =>
      ⟨d0, hok, by exact Nat.le_add_right _ _⟩
  | x :: xs, R, hsub, hxs, hR, d0, hok => by
      have hx_mem : x ∈ Γ := hsub x List.mem_cons_self
      have hx_v : x.maxVarSucc ≤ B := hxs x List.mem_cons_self
      let d1 : FDeriv Γ (PForm.wrapImp xs R) := .mp d0 (.hyp Γ x hx_mem)
      have hok1 : FDerivVarOk B d1 := ⟨hok, hx_v⟩
      obtain ⟨d, hokd, hszd⟩ := fDeriv_unwrapImp xs R
        (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hR d1 hok1
      refine ⟨d, hokd, ?_⟩
      have hd1_sz : d1.treeSize = d0.treeSize + x.formSize + (PForm.wrapImp xs R).formSize := rfl
      have hwrap_sz : (PForm.wrapImp xs R).formSize = xs.length + PForm.listFormSize xs + R.formSize :=
        PForm.formSize_wrapImp xs R
      rw [hd1_sz, hwrap_sz] at hszd
      have hmul1 : (xs.length + 1) * (PForm.listFormSize xs + xs.length + R.formSize + 1) ≤
          (xs.length + 1) * (PForm.listFormSize (x :: xs) + (x :: xs).length + R.formSize + 1) :=
        Nat.mul_le_mul_left _ (by simp only [listFormSize_cons, listFormSize_nil, List.length_cons]; omega)
      have htot : ((x :: xs).length + 1) *
          (PForm.listFormSize (x :: xs) + (x :: xs).length + R.formSize + 1) =
          (xs.length + 1) * (PForm.listFormSize (x :: xs) + (x :: xs).length + R.formSize + 1) +
          (PForm.listFormSize (x :: xs) + (x :: xs).length + R.formSize + 1) := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hstep : x.formSize + (xs.length + PForm.listFormSize xs + R.formSize) ≤
          PForm.listFormSize (x :: xs) + (x :: xs).length + R.formSize + 1 := by
        simp only [listFormSize_cons, List.length_cons]; omega
      change d.treeSize ≤ d0.treeSize + ((x :: xs).length + 1) *
        (PForm.listFormSize (x :: xs) + (x :: xs).length + R.formSize + 1)
      rw [htot]; omega

private theorem ac0_list_bounds {N : Nat} (W : Nat) (xs : List (AC02Formula N))
    (hsz : AC02Formula.size.sumSize xs ≤ W) :
    PForm.listFormSize (xs.map ac02ToPForm) ≤ 10 * W ∧ (xs.map ac02ToPForm).length ≤ W := by
  have h1 := formSize_ac02ToPForm_sum_le xs
  have h2 := ac02_len_le_sum xs
  rw [List.length_map]
  exact ⟨by omega, by omega⟩

/-- Compile a single valid `AC0FregeStep (pcnfVarBound Φ)` into `QEFDerives Φ (pcnfVarBound Φ) []`
with explicit polynomial formula-size cost `O(W^6)` where `W ≥ s.sequent.size`. -/
theorem ac0FregeStep_to_qefDerives {Φ : PCNF} {prev : List (AC0Sequent (pcnfVarBound Φ))}
    (s : AC0FregeStep (pcnfVarBound Φ)) (hv : s.isValid (pcnfToCNF Φ) prev = true)
    {W : Nat} (hW : 1 ≤ W) (hsz : s.sequent.size ≤ W)
    (hprev_sz : ∀ T ∈ prev, T.size ≤ W) :
    QEFDerives Φ (pcnfVarBound Φ) [] (prev.map ac0SeqToPForm) (ac0SeqToPForm s.sequent)
      (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6) := by
  let N := pcnfVarBound Φ
  let avail := prev.map ac0SeqToPForm
  have hvar : ∀ f : AC02Formula N, (ac02ToPForm f).maxVarSucc ≤ N + ([] : List PForm).length :=
    fun f => by simpa only [List.length_nil, Nat.add_zero] using maxVarSucc_ac02ToPForm f
  have hsch : 1 ≤ schemaMaxTree := schemaMaxTree_pos
  have hW_pow1 : W + 4 ≤ (W + 4) ^ 6 := by
    have := Nat.pow_le_pow_right (show 1 ≤ W + 4 by omega) (by decide : 1 ≤ 6)
    rwa [Nat.pow_one] at this
  have hW_pow2 : (W + 4) ^ 2 ≤ (W + 4) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)
  have hW_pow3 : (W + 4) ^ 3 ≤ (W + 4) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)
  have hW_pow4 : (W + 4) ^ 4 ≤ (W + 4) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6)
  have hW_pow5 : (W + 4) ^ 5 ≤ (W + 4) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 6)
  cases s with
  | ax φ =>
      let A := ac02ToPForm φ
      let σ : Nat → PForm := fun v => if v = 0 then A else PForm.bot
      have hA_sz : A.formSize ≤ 10 * W := by
        have h1 := formSize_ac02ToPForm_le φ
        dsimp only [A]
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz
        omega
      have h := QEFDerives.of_schema_le (Φ := Φ) (base := N) (defs := []) (avail := avail)
        schemaOrInl_ex σ (M := 10 * (W + 4)) (by omega)
        (fun v => by by_cases hv0 : v = 0 <;> simp only [σ, hv0, ↓reduceIte, PForm.formSize] <;> omega)
        (fun v => by
          by_cases hv0 : v = 0
          · simp only [σ, hv0, ↓reduceIte]; exact hvar φ
          · simp only [σ, hv0, ↓reduceIte]; exact Nat.zero_le _)
      refine h.mono (fun _ hx => hx) ?_
      have h2 : schemaMaxTree * (10 * (W + 4)) ≤ 10 * schemaMaxTree * (W + 4) ^ 6 := by
        calc schemaMaxTree * (10 * (W + 4))
            = 10 * schemaMaxTree * (W + 4) := by
                rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 10]
          _ ≤ 10 * schemaMaxTree * (W + 4) ^ 6 := Nat.mul_le_mul_left _ hW_pow1
      exact Nat.le_trans h2 (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right schemaMaxTree (by decide : 10 ≤ 10 ^ 12)))
  | hyp c =>
      have hc_mem : c ∈ pcnfToCNF Φ := of_decide_eq_true hv
      obtain ⟨qc, hqc_mem, rfl⟩ := List.mem_map.mp hc_mem
      have hcl_eq : ac02ToPForm (clauseToAC02 (qClauseToClause N qc)) = qClauseToPForm qc :=
        ac02ToPForm_clauseToAC02_eq qc hqc_mem
      have hqc_hyp : qClauseToPForm qc ∈ pcnfMatrixPForms Φ := List.mem_map_of_mem hqc_mem
      have hqc_var : (qClauseToPForm qc).maxVarSucc ≤ N + ([] : List PForm).length := by
        rw [← hcl_eq]; exact hvar _
      have hcl_sz : (qClauseToPForm qc).formSize ≤ 10 * W := by
        rw [← hcl_eq]
        have h1 := formSize_ac02ToPForm_le (clauseToAC02 (qClauseToClause N qc))
        dsimp only [N] at h1 ⊢
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz
        omega
      let σ : Nat → PForm := fun v => if v = 0 then qClauseToPForm qc else PForm.bot
      have hInl := QEFDerives.of_schema_le (Φ := Φ) (base := N) (defs := []) (avail := avail)
        schemaOrInl_ex σ (M := 10 * (W + 4)) (by omega)
        (fun v => by by_cases hv0 : v = 0 <;> simp only [σ, hv0, ↓reduceIte, PForm.formSize] <;> omega)
        (fun v => by
          by_cases hv0 : v = 0
          · simp only [σ, hv0, ↓reduceIte]; exact hqc_var
          · simp only [σ, hv0, ↓reduceIte]; exact Nat.zero_le _)
      let hyps := avail ++ (pefExtHyps N [] ++ pcnfMatrixPForms Φ)
      let dHyp : FDeriv hyps (qClauseToPForm qc) :=
        .hyp hyps (qClauseToPForm qc) (List.mem_append_right _ (List.mem_append_right _ hqc_hyp))
      have hHyp := QEFDerives.of_fDeriv dHyp hqc_var
      have hmp := QEFDerives.mp hInl hHyp (Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨hqc_var, Nat.zero_le _⟩, Nat.zero_le _⟩)
      have hconcl : PForm.subst σ ((PForm.var 0).or (PForm.var 1)) =
          ac0SeqToPForm (AC0FregeStep.hyp (qClauseToClause N qc)).sequent := by
        simp only [AC0FregeStep.sequent, ac0SeqToPForm, List.map_nil, List.map_cons, PForm.wrapImp,
          pformOrList, hcl_eq, PForm.subst, PForm.or, PForm.neg, σ, ↓reduceIte,
          show (1 : Nat) ≠ 0 by decide]; rfl
      rw [hconcl] at hmp
      refine hmp.mono (fun _ hx => hx) ?_
      have h2 : dHyp.treeSize = (qClauseToPForm qc).formSize := rfl
      have h3 : (ac0SeqToPForm (AC0FregeStep.hyp (qClauseToClause N qc)).sequent).formSize =
          (qClauseToPForm qc).formSize + 4 := by
        rw [← hconcl]; simp only [PForm.subst, PForm.or, PForm.neg, σ, ↓reduceIte,
          show (1 : Nat) ≠ 0 by decide, PForm.formSize]; omega
      have h4 : schemaMaxTree * (10 * (W + 4)) + 20 * (W + 4) + 4 ≤
          40 * schemaMaxTree * (W + 4) := by
        have ha : 20 * (W + 4) + 4 ≤ 30 * (W + 4) := by omega
        have hb : 30 * (W + 4) ≤ 30 * schemaMaxTree * (W + 4) :=
          Nat.mul_le_mul_right (W + 4) (Nat.le_mul_of_pos_right 30 hsch)
        have hc : schemaMaxTree * (10 * (W + 4)) = 10 * schemaMaxTree * (W + 4) := by
          rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 10]
        have hd : 10 * schemaMaxTree * (W + 4) + 30 * schemaMaxTree * (W + 4) =
            40 * schemaMaxTree * (W + 4) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        omega
      have h5 : 40 * schemaMaxTree * (W + 4) ≤ 10 ^ 12 * schemaMaxTree * (W + 4) ^ 6 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right schemaMaxTree (by decide)) hW_pow1
      omega
  | constFalseL =>
      let σ : Nat → PForm := fun _ => PForm.bot
      have h := QEFDerives.of_schema_le (Φ := Φ) (base := N) (defs := []) (avail := avail)
        schemaBotImp_ex σ (M := 1) (Nat.le_refl 1) (fun _ => Nat.le_refl 1) (fun _ => Nat.zero_le _)
      refine h.mono (fun _ hx => hx) ?_
      rw [Nat.mul_one]
      exact Nat.le_trans (Nat.le_mul_of_pos_left schemaMaxTree (by decide : 0 < 10 ^ 12))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  | constTrueR =>
      let σ : Nat → PForm := fun v => if v = 0 then PForm.top else PForm.bot
      have hTop := QEFDerives.of_schema_le (Φ := Φ) (base := N) (defs := []) (avail := avail)
        schemaTop_ex (fun _ => PForm.bot) (M := 1) (Nat.le_refl 1) (fun _ => Nat.le_refl 1)
        (fun _ => Nat.zero_le _)
      have hInl := QEFDerives.of_schema_le (Φ := Φ) (base := N) (defs := []) (avail := avail)
        schemaOrInl_ex σ (M := 3) (by decide)
        (fun v => by dsimp only [σ]; split <;> simp [PForm.formSize_top, PForm.formSize])
        (fun v => by
          dsimp only [σ]; split
          · exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩
          · exact Nat.zero_le _)
      have hmp := QEFDerives.mp hInl hTop (Nat.max_le.mpr
        ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩,
          Nat.zero_le _⟩)
      refine hmp.mono (fun _ hx => hx) ?_
      have h1 : schemaMaxTree * 3 + schemaMaxTree * 1 +
          (PForm.top.or PForm.bot).formSize ≤ 11 * schemaMaxTree := by
        simp only [PForm.formSize_or, PForm.formSize_top, PForm.formSize]; omega
      have h2 : 11 * schemaMaxTree ≤ 10 ^ 12 * schemaMaxTree * (W + 4) ^ 6 :=
        Nat.le_trans (Nat.mul_le_mul_right schemaMaxTree (by decide : 11 ≤ 10 ^ 12))
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      exact Nat.le_trans h1 h2
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hi : prev[i]? with
      | none => simp [hi] at hv
      | some T =>
          simp only [hi, Bool.and_eq_true] at hv
          have hL : ∀ f ∈ T.lhs, f ∈ Γ' :=
            (@listSubsetBool_eq_true_iff _ instDecEqAC02FormulaCF T.lhs Γ').mp hv.1.1.1
          have hR : ∀ f ∈ T.rhs, f ∈ Δ' :=
            (@listSubsetBool_eq_true_iff _ instDecEqAC02FormulaCF T.rhs Δ').mp hv.1.1.2
          have hT_mem : T ∈ prev := List.mem_of_getElem? hi
          have hT_sz : T.size ≤ W := hprev_sz T hT_mem
          let G := T.lhs.map ac02ToPForm
          let G' := Γ'.map ac02ToPForm
          let D := T.rhs.map ac02ToPForm
          let D' := Δ'.map ac02ToPForm
          have hG_v : ∀ x ∈ G, x.maxVarSucc ≤ N := fun x hx => by
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
          have hG'_v : ∀ x ∈ G', x.maxVarSucc ≤ N := fun x hx => by
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
          have hD_v : ∀ x ∈ D, x.maxVarSucc ≤ N := fun x hx => by
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
          have hD'_v : ∀ x ∈ D', x.maxVarSucc ≤ N := fun x hx => by
            obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
          have hL_p : ∀ x ∈ G, x ∈ G' := fun x hx => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hL f hf)
          have hR_p : ∀ x ∈ D, x ∈ D' := fun x hx => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (hR f hf)
          let hyps := avail ++ (pefExtHyps N [] ++ pcnfMatrixPForms Φ)
          let dT_hyp : FDeriv (G' ++ hyps) (PForm.wrapImp G (pformOrList D)) :=
            .hyp _ _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hT_mem)))
          obtain ⟨dD, hok_D, hsz_D⟩ := fDeriv_unwrapImp G (pformOrList D)
            (fun x hx => List.mem_append_left _ (hL_p x hx)) hG_v (maxVarSucc_pformOrList hD_v)
            dT_hyp (maxVarSucc_ac0SeqToPForm T)
          obtain ⟨dSub, hok_Sub, hsz_Sub⟩ := fDeriv_orList_subset (Γ := G' ++ hyps) (B := N)
            hD'_v hR_p hD_v
          let dBody : FDeriv (G' ++ hyps) (pformOrList D') := .mp dSub dD
          have hok_Ded : FDerivVarOk (N + ([] : List PForm).length) (fDeriv_multi_deduction G' hyps dBody) :=
            fDerivVarOk_multi_deduction
              (fun x hx => by simpa only [List.length_nil, Nat.add_zero] using hG'_v x hx)
              (by simpa only [List.length_nil, Nat.add_zero] using ⟨hok_Sub, hok_D⟩)
          have hDed_sz := fDeriv_multi_deduction_treeSize_le G' hyps dBody
          refine (QEFDerives.of_fDeriv (fDeriv_multi_deduction G' hyps dBody) hok_Ded).mono
            (fun _ hx => hx) ?_
          have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
            ac0_list_bounds W T.lhs (by simp only [AC0Sequent.size] at hT_sz; omega)
          have hDs : PForm.listFormSize D ≤ 10 * W ∧ D.length ≤ W :=
            ac0_list_bounds W T.rhs (by simp only [AC0Sequent.size] at hT_sz; omega)
          have hG's : PForm.listFormSize G' ≤ 10 * W ∧ G'.length ≤ W :=
            ac0_list_bounds W Γ' (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hsz; omega)
          have hD's : PForm.listFormSize D' ≤ 10 * W ∧ D'.length ≤ W :=
            ac0_list_bounds W Δ' (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hsz; omega)
          obtain ⟨hGs1, hGs2⟩ := hGs
          obtain ⟨hDs1, hDs2⟩ := hDs
          obtain ⟨hG's1, hG's2⟩ := hG's
          obtain ⟨hD's1, hD's2⟩ := hD's
          have hK_sq : (PForm.listFormSize G' + G'.length + 2) ^ 2 ≤ 144 * (W + 4) ^ 2 := by
            have hp := Nat.pow_le_pow_left (show PForm.listFormSize G' + G'.length + 2 ≤ 12 * (W + 4) by omega) 2
            rwa [Nat.mul_pow] at hp
          have hBody_le : dBody.treeSize ≤ 1600 * schemaMaxTree * (W + 4) ^ 3 := by
            have hdT_sz : dT_hyp.treeSize ≤ 14 * W := by
              change (ac0SeqToPForm T).formSize ≤ 14 * W
              exact Nat.le_trans (formSize_ac0SeqToPForm_le T) (by omega)
            have hUnw_le : dD.treeSize ≤ 40 * (W + 4) ^ 2 := by
              have h1 : (G.length + 1) * (PForm.listFormSize G + G.length + (pformOrList D).formSize + 1) ≤
                  (W + 4) * (25 * (W + 4)) := by
                rw [formSize_pformOrList]; exact Nat.mul_le_mul (by omega) (by omega)
              rw [Nat.mul_left_comm, ← Nat.pow_two] at h1
              have hW2 : W + 4 ≤ (W + 4) ^ 2 := by
                rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hSub_le : dSub.treeSize ≤ 1200 * schemaMaxTree * (W + 4) ^ 3 := by
              have hA : PForm.listFormSize D + PForm.listFormSize D' + 3 * D.length + 3 * D'.length + 4 ≤
                  28 * (W + 4) := by omega
              have h3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (40 * schemaMaxTree) hA)
                (show D.length + 1 ≤ W + 4 by omega)) (show D'.length + 1 ≤ W + 4 by omega)
              have hpow3 : 40 * schemaMaxTree * (28 * (W + 4)) * (W + 4) * (W + 4) =
                  1120 * schemaMaxTree * (W + 4) ^ 3 := by
                calc 40 * schemaMaxTree * (28 * (W + 4)) * (W + 4) * (W + 4)
                    = (40 * 28) * schemaMaxTree * ((W + 4) * (W + 4) * (W + 4)) := by
                        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ = 1120 * schemaMaxTree * (W + 4) ^ 3 := by
                        rw [show (W + 4) ^ 3 = (W + 4) * (W + 4) * (W + 4) by
                          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]]
              rw [hpow3] at h3
              exact Nat.le_trans hsz_Sub (Nat.le_trans h3
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 1120 ≤ 1200))))
            have hD'_fsz : (pformOrList D').formSize ≤ 14 * (W + 4) := by
              rw [formSize_pformOrList]; omega
            have hW13 : W + 4 ≤ (W + 4) ^ 3 := by
              have := Nat.pow_le_pow_right (show 1 ≤ W + 4 by omega) (by decide : 1 ≤ 3)
              rwa [Nat.pow_one] at this
            have hW23 : (W + 4) ^ 2 ≤ (W + 4) ^ 3 :=
              Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
            have hUnw3 : 40 * (W + 4) ^ 2 ≤ 40 * schemaMaxTree * (W + 4) ^ 3 :=
              Nat.mul_le_mul (Nat.le_mul_of_pos_right 40 hsch) hW23
            have hD'3 : 14 * (W + 4) ≤ 14 * schemaMaxTree * (W + 4) ^ 3 :=
              Nat.mul_le_mul (Nat.le_mul_of_pos_right 14 hsch) hW13
            have hsum_bd : 1200 * schemaMaxTree * (W + 4) ^ 3 + 40 * schemaMaxTree * (W + 4) ^ 3 +
                14 * schemaMaxTree * (W + 4) ^ 3 ≤ 1600 * schemaMaxTree * (W + 4) ^ 3 := by
              simp only [← Nat.add_mul]
              exact Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (by decide : 1200 + 40 + 14 ≤ 1600))
            have hbody_eq : dBody.treeSize =
                dSub.treeSize + dD.treeSize + (pformOrList D').formSize := rfl
            omega
          have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hK_sq) hBody_le
          have hpow5 : 400 * (144 * (W + 4) ^ 2) * (1600 * schemaMaxTree * (W + 4) ^ 3) =
              92160000 * schemaMaxTree * (W + 4) ^ 5 := by
            calc 400 * (144 * (W + 4) ^ 2) * (1600 * schemaMaxTree * (W + 4) ^ 3)
                = (400 * 144 * 1600) * schemaMaxTree * ((W + 4) ^ 2 * (W + 4) ^ 3) := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = 92160000 * schemaMaxTree * (W + 4) ^ 5 := by rw [← Nat.pow_add]
          rw [hpow5] at hprod
          exact Nat.le_trans hDed_sz (Nat.le_trans hprod
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 92160000 ≤ 10 ^ 12)) hW_pow5))
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hm1 : (⟨Γ, φ :: Δ⟩ : AC0Sequent N) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv.1)
      have hm2 : (⟨φ :: Γ, Δ⟩ : AC0Sequent N) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv.2)
      have h1sz : (⟨Γ, φ :: Δ⟩ : AC0Sequent N).size ≤ W := hprev_sz _ hm1
      let A := ac02ToPForm φ
      let G := Γ.map ac02ToPForm
      let D := pformOrList (Δ.map ac02ToPForm)
      have hA_v : A.maxVarSucc ≤ N := maxVarSucc_ac02ToPForm φ
      have hG_v : ∀ x ∈ G, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hD_v : D.maxVarSucc ≤ N := maxVarSucc_pformOrList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      let hyps := avail ++ (pefExtHyps N [] ++ pcnfMatrixPForms Φ)
      have hP1_av : PForm.wrapImp G (A.or D) ∈ avail := List.mem_map_of_mem hm1
      have hP2_av : A.imp (PForm.wrapImp G D) ∈ avail := List.mem_map_of_mem hm2
      let dP1_hyp : FDeriv (G ++ hyps) (PForm.wrapImp G (A.or D)) :=
        .hyp _ _ (List.mem_append_right _ (List.mem_append_left _ hP1_av))
      obtain ⟨dOr, hok_Or, hsz_Or⟩ := fDeriv_unwrapImp G (A.or D)
        (fun x hx => List.mem_append_left _ hx) hG_v
        (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hA_v, Nat.zero_le N⟩, hD_v⟩)
        dP1_hyp (maxVarSucc_ac0SeqToPForm ⟨Γ, φ :: Δ⟩)
      let dP2_app : FDeriv ([A] ++ (G ++ hyps)) (PForm.wrapImp G D) :=
        .mp (.hyp _ _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hP2_av))))
          (.hyp _ _ (List.mem_append_left _ List.mem_cons_self))
      have hok_P2 : FDerivVarOk N dP2_app := ⟨maxVarSucc_ac0SeqToPForm ⟨φ :: Γ, Δ⟩, hA_v⟩
      obtain ⟨dD_in, hok_Din, hsz_Din⟩ := fDeriv_unwrapImp G D
        (fun x hx => List.mem_append_right _ (List.mem_append_left _ hx)) hG_v hD_v dP2_app hok_P2
      let dAD : FDeriv (G ++ hyps) (A.imp D) := fDeriv_multi_deduction [A] (G ++ hyps) dD_in
      have hok_AD : FDerivVarOk N dAD :=
        fDerivVarOk_multi_deduction (fun x hx => by rw [List.mem_singleton.mp hx]; exact hA_v) hok_Din
      have hsz_AD := fDeriv_multi_deduction_treeSize_le [A] (G ++ hyps) dD_in
      obtain ⟨dCutS, hdCutS⟩ := schemaCutOr_ex
      let σ : Nat → PForm := fun v => if v = 0 then A else D
      let dCut : FDeriv (G ++ hyps) ((A.or D).imp ((A.imp D).imp D)) :=
        (dCutS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      have hok_Cut : FDerivVarOk N dCut :=
        fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by dsimp only [σ]; split <;> assumption) dCutS)
      let dBody : FDeriv (G ++ hyps) D := .mp (.mp dCut dOr) dAD
      let dDed : FDeriv hyps (PForm.wrapImp G D) := fDeriv_multi_deduction G hyps dBody
      have hok_Ded : FDerivVarOk (N + ([] : List PForm).length) dDed :=
        fDerivVarOk_multi_deduction
          (fun x hx => by simpa only [List.length_nil, Nat.add_zero] using hG_v x hx)
          (by simpa only [List.length_nil, Nat.add_zero] using ⟨⟨hok_Cut, hok_Or⟩, hok_AD⟩)
      have hDed_sz := fDeriv_multi_deduction_treeSize_le G hyps dBody
      refine (QEFDerives.of_fDeriv dDed hok_Ded).mono (fun _ hx => hx) ?_
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ (by simp only [AC0Sequent.size] at h1sz; omega)
      have hDs : PForm.listFormSize (Δ.map ac02ToPForm) ≤ 10 * W ∧
          (Δ.map ac02ToPForm).length ≤ W :=
        ac0_list_bounds W Δ
          (by simp only [AC0Sequent.size, AC02Formula.size.sumSize] at h1sz; omega)
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hA_sz : A.formSize ≤ 10 * W := by
        have h1 := formSize_ac02ToPForm_le φ
        dsimp only [A]
        simp only [AC0Sequent.size, AC02Formula.size.sumSize] at h1sz; omega
      have hD_sz : D.formSize ≤ 14 * (W + 4) := by
        dsimp only [D]; rw [formSize_pformOrList]; omega
      have hK_sq : (PForm.listFormSize G + G.length + 2) ^ 2 ≤ 144 * (W + 4) ^ 2 := by
        have hp := Nat.pow_le_pow_left (show PForm.listFormSize G + G.length + 2 ≤ 12 * (W + 4) by omega) 2
        rwa [Nat.mul_pow] at hp
      have hA_sq : (PForm.listFormSize [A] + ([A] : List PForm).length + 2) ^ 2 ≤ 144 * (W + 4) ^ 2 := by
        have h1 : PForm.listFormSize [A] + ([A] : List PForm).length + 2 ≤ 12 * (W + 4) := by
          simp only [listFormSize_cons, listFormSize_nil, List.length_singleton]; omega
        have hp := Nat.pow_le_pow_left h1 2; rwa [Nat.mul_pow] at hp
      have hW12 : W + 4 ≤ (W + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hW24 : (W + 4) ^ 2 ≤ (W + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
      have hW14 : W + 4 ≤ (W + 4) ^ 4 := Nat.le_trans hW12 hW24
      have hDin_le : dD_in.treeSize ≤ 120 * (W + 4) ^ 2 := by
        have hmp_sz : dP2_app.treeSize ≤ 70 * (W + 4) := by
          have hwrap : (PForm.wrapImp G D).formSize = G.length + PForm.listFormSize G + D.formSize :=
            PForm.formSize_wrapImp G D
          have heq : dP2_app.treeSize = (A.imp (PForm.wrapImp G D)).formSize + A.formSize +
              (PForm.wrapImp G D).formSize := rfl
          rw [heq]; simp only [PForm.formSize, hwrap]; omega
        have hmul : (G.length + 1) * (PForm.listFormSize G + G.length + D.formSize + 1) ≤
            (W + 4) * (30 * (W + 4)) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul; omega
      have hAD_le : dAD.treeSize ≤ 7000000 * (W + 4) ^ 4 := by
        have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hA_sq) hDin_le
        have heq : 400 * (144 * (W + 4) ^ 2) * (120 * (W + 4) ^ 2) = 6912000 * (W + 4) ^ 4 := by
          calc 400 * (144 * (W + 4) ^ 2) * (120 * (W + 4) ^ 2)
              = (400 * 144 * 120) * ((W + 4) ^ 2 * (W + 4) ^ 2) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 6912000 * (W + 4) ^ 4 := by rw [← Nat.pow_add]
        rw [heq] at hp
        exact Nat.le_trans hsz_AD (Nat.le_trans hp (Nat.mul_le_mul_right _ (by decide : 6912000 ≤ 7000000)))
      have hOr_le : dOr.treeSize ≤ 120 * (W + 4) ^ 2 := by
        have h1 : dP1_hyp.treeSize ≤ 50 * (W + 4) := by
          have hwrap : (PForm.wrapImp G (A.or D)).formSize =
              G.length + PForm.listFormSize G + (A.or D).formSize := PForm.formSize_wrapImp G (A.or D)
          have heq : dP1_hyp.treeSize = (PForm.wrapImp G (A.or D)).formSize := rfl
          rw [heq, hwrap, PForm.formSize_or]; omega
        have hmul : (G.length + 1) * (PForm.listFormSize G + G.length + (A.or D).formSize + 1) ≤
            (W + 4) * (50 * (W + 4)) := by
          rw [PForm.formSize_or]; exact Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul; omega
      have hCut_le : dCut.treeSize ≤ 20 * schemaMaxTree * (W + 4) := by
        have hwk : dCut.treeSize = (dCutS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dCutS.subst σ)
        rw [hwk]
        have htr := FDeriv.treeSize_subst_le σ dCutS (20 * (W + 4)) (by omega) (fun v => by
          dsimp only [σ]; split <;> omega)
        have h1 : dCutS.treeSize * (20 * (W + 4)) ≤ 20 * schemaMaxTree * (W + 4) := by
          calc dCutS.treeSize * (20 * (W + 4))
              ≤ schemaMaxTree * (20 * (W + 4)) := Nat.mul_le_mul_right _ hdCutS
            _ = 20 * schemaMaxTree * (W + 4) := by
                rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 20]
        exact Nat.le_trans htr h1
      have hBody_le : dBody.treeSize ≤ 7001000 * schemaMaxTree * (W + 4) ^ 4 := by
        have h1 : dCut.treeSize ≤ 20 * schemaMaxTree * (W + 4) ^ 4 :=
          Nat.le_trans hCut_le (Nat.mul_le_mul_left _ hW14)
        have h2 : dOr.treeSize ≤ 120 * schemaMaxTree * (W + 4) ^ 4 :=
          Nat.le_trans hOr_le (Nat.mul_le_mul (Nat.le_mul_of_pos_right 120 hsch) hW24)
        have h3 : dAD.treeSize ≤ 7000000 * schemaMaxTree * (W + 4) ^ 4 :=
          Nat.le_trans hAD_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hsch))
        have h4 : (((A.imp D).imp D).formSize + D.formSize) ≤ 100 * schemaMaxTree * (W + 4) ^ 4 := by
          have ha : ((A.imp D).imp D).formSize + D.formSize ≤ 100 * (W + 4) := by
            simp only [PForm.formSize]; omega
          exact Nat.le_trans ha (Nat.mul_le_mul (Nat.le_mul_of_pos_right 100 hsch) hW14)
        have hsum_bd : 20 * schemaMaxTree * (W + 4) ^ 4 + 120 * schemaMaxTree * (W + 4) ^ 4 +
            7000000 * schemaMaxTree * (W + 4) ^ 4 + 100 * schemaMaxTree * (W + 4) ^ 4 ≤
            7001000 * schemaMaxTree * (W + 4) ^ 4 := by
          simp only [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (by decide : 20 + 120 + 7000000 + 100 ≤ 7001000))
        have hbody_eq : dBody.treeSize = dCut.treeSize + dOr.treeSize +
            ((A.imp D).imp D).formSize + dAD.treeSize + D.formSize := rfl
        rw [hbody_eq]; omega
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hK_sq) hBody_le
      have hpow6 : 400 * (144 * (W + 4) ^ 2) * (7001000 * schemaMaxTree * (W + 4) ^ 4) =
          403257600000 * schemaMaxTree * (W + 4) ^ 6 := by
        calc 400 * (144 * (W + 4) ^ 2) * (7001000 * schemaMaxTree * (W + 4) ^ 4)
            = (400 * 144 * 7001000) * schemaMaxTree * ((W + 4) ^ 2 * (W + 4) ^ 4) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 403257600000 * schemaMaxTree * (W + 4) ^ 6 := by rw [← Nat.pow_add]
      rw [hpow6] at hprod
      exact Nat.le_trans hDed_sz (Nat.le_trans hprod
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 403257600000 ≤ 10 ^ 12))))
  | negL i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      have hm1 : (⟨Γ, φ :: Δ⟩ : AC0Sequent N) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv)
      have h1sz : (⟨Γ, φ :: Δ⟩ : AC0Sequent N).size ≤ W := hprev_sz _ hm1
      let A := ac02ToPForm φ
      let G := Γ.map ac02ToPForm
      let D := pformOrList (Δ.map ac02ToPForm)
      have hA_v : A.maxVarSucc ≤ N := maxVarSucc_ac02ToPForm φ
      have hG_v : ∀ x ∈ G, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hD_v : D.maxVarSucc ≤ N := maxVarSucc_pformOrList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      let hyps := avail ++ (pefExtHyps N [] ++ pcnfMatrixPForms Φ)
      let G' := A.neg :: G
      have hG'_v : ∀ x ∈ G', x.maxVarSucc ≤ N := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.max_le.mpr ⟨hA_v, Nat.zero_le N⟩
        · exact hG_v x hx'
      let dP1 : FDeriv (G' ++ hyps) (PForm.wrapImp G (A.or D)) :=
        .hyp _ _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hm1)))
      obtain ⟨dOr, hok_Or, hsz_Or⟩ := fDeriv_unwrapImp G (A.or D)
        (fun x hx => List.mem_append_left _ (List.mem_cons_of_mem _ hx)) hG_v
        (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hA_v, Nat.zero_le N⟩, hD_v⟩)
        dP1 (maxVarSucc_ac0SeqToPForm ⟨Γ, φ :: Δ⟩)
      obtain ⟨dNLS, hdNLS⟩ := schemaNegL_ex
      let σ : Nat → PForm := fun v => if v = 0 then A else D
      let dNL : FDeriv (G' ++ hyps) ((A.or D).imp (A.neg.imp D)) :=
        (dNLS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      have hok_NL : FDerivVarOk N dNL :=
        fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by dsimp only [σ]; split <;> assumption) dNLS)
      let dBody : FDeriv (G' ++ hyps) D :=
        .mp (.mp dNL dOr) (.hyp _ _ (List.mem_append_left _ List.mem_cons_self))
      let dDed : FDeriv hyps (PForm.wrapImp G' D) := fDeriv_multi_deduction G' hyps dBody
      have hok_Ded : FDerivVarOk (N + ([] : List PForm).length) dDed :=
        fDerivVarOk_multi_deduction
          (fun x hx => by simpa only [List.length_nil, Nat.add_zero] using hG'_v x hx)
          (by simpa only [List.length_nil, Nat.add_zero] using
            ⟨⟨hok_NL, hok_Or⟩, Nat.max_le.mpr ⟨hA_v, Nat.zero_le N⟩⟩)
      have hDed_sz := fDeriv_multi_deduction_treeSize_le G' hyps dBody
      refine (QEFDerives.of_fDeriv dDed hok_Ded).mono (fun _ hx => hx) ?_
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ (by simp only [AC0Sequent.size] at h1sz; omega)
      have hDs : PForm.listFormSize (Δ.map ac02ToPForm) ≤ 10 * W ∧
          (Δ.map ac02ToPForm).length ≤ W :=
        ac0_list_bounds W Δ
          (by simp only [AC0Sequent.size, AC02Formula.size.sumSize] at h1sz; omega)
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hA_sz : A.formSize ≤ 10 * W := by
        have h1 := formSize_ac02ToPForm_le φ
        dsimp only [A]
        simp only [AC0Sequent.size, AC02Formula.size.sumSize] at h1sz; omega
      have hD_sz : D.formSize ≤ 14 * (W + 4) := by
        dsimp only [D]; rw [formSize_pformOrList]; omega
      have hK_sq : (PForm.listFormSize G' + G'.length + 2) ^ 2 ≤ 576 * (W + 4) ^ 2 := by
        have h1 : PForm.listFormSize G' + G'.length + 2 ≤ 24 * (W + 4) := by
          simp only [G', listFormSize_cons, listFormSize_nil, PForm.formSize_neg, List.length_cons]; omega
        have hp := Nat.pow_le_pow_left h1 2; rwa [Nat.mul_pow] at hp
      have hW12 : W + 4 ≤ (W + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hOr_le : dOr.treeSize ≤ 120 * (W + 4) ^ 2 := by
        have h1 : dP1.treeSize ≤ 50 * (W + 4) := by
          have hwrap : (PForm.wrapImp G (A.or D)).formSize =
              G.length + PForm.listFormSize G + (A.or D).formSize := PForm.formSize_wrapImp G (A.or D)
          have heq : dP1.treeSize = (PForm.wrapImp G (A.or D)).formSize := rfl
          rw [heq, hwrap, PForm.formSize_or]; omega
        have hmul : (G.length + 1) * (PForm.listFormSize G + G.length + (A.or D).formSize + 1) ≤
            (W + 4) * (50 * (W + 4)) := by
          rw [PForm.formSize_or]; exact Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul; omega
      have hNL_le : dNL.treeSize ≤ 20 * schemaMaxTree * (W + 4) := by
        have hwk : dNL.treeSize = (dNLS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dNLS.subst σ)
        rw [hwk]
        have htr := FDeriv.treeSize_subst_le σ dNLS (20 * (W + 4)) (by omega) (fun v => by
          dsimp only [σ]; split <;> omega)
        have h1 : dNLS.treeSize * (20 * (W + 4)) ≤ 20 * schemaMaxTree * (W + 4) := by
          calc dNLS.treeSize * (20 * (W + 4))
              ≤ schemaMaxTree * (20 * (W + 4)) := Nat.mul_le_mul_right _ hdNLS
            _ = 20 * schemaMaxTree * (W + 4) := by
                rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 20]
        exact Nat.le_trans htr h1
      have hBody_le : dBody.treeSize ≤ 300 * schemaMaxTree * (W + 4) ^ 2 := by
        have h1 : dNL.treeSize ≤ 20 * schemaMaxTree * (W + 4) ^ 2 :=
          Nat.le_trans hNL_le (Nat.mul_le_mul_left _ hW12)
        have h2 : dOr.treeSize ≤ 120 * schemaMaxTree * (W + 4) ^ 2 :=
          Nat.le_trans hOr_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 120 hsch))
        have h3 : (A.neg.imp D).formSize + A.neg.formSize + D.formSize ≤ 100 * schemaMaxTree * (W + 4) ^ 2 := by
          have ha : (A.neg.imp D).formSize + A.neg.formSize + D.formSize ≤ 100 * (W + 4) := by
            simp only [PForm.formSize, PForm.formSize_neg]; omega
          exact Nat.le_trans ha (Nat.mul_le_mul (Nat.le_mul_of_pos_right 100 hsch) hW12)
        have hsum_bd : 20 * schemaMaxTree * (W + 4) ^ 2 + 120 * schemaMaxTree * (W + 4) ^ 2 +
            100 * schemaMaxTree * (W + 4) ^ 2 ≤ 300 * schemaMaxTree * (W + 4) ^ 2 := by
          simp only [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 20 + 120 + 100 ≤ 300))
        have hbody_eq : dBody.treeSize = dNL.treeSize + dOr.treeSize +
            (A.neg.imp D).formSize + A.neg.formSize + D.formSize := rfl
        rw [hbody_eq]; omega
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hK_sq) hBody_le
      have hpow4 : 400 * (576 * (W + 4) ^ 2) * (300 * schemaMaxTree * (W + 4) ^ 2) =
          69120000 * schemaMaxTree * (W + 4) ^ 4 := by
        calc 400 * (576 * (W + 4) ^ 2) * (300 * schemaMaxTree * (W + 4) ^ 2)
            = (400 * 576 * 300) * schemaMaxTree * ((W + 4) ^ 2 * (W + 4) ^ 2) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 69120000 * schemaMaxTree * (W + 4) ^ 4 := by rw [← Nat.pow_add]
      rw [hpow4] at hprod
      exact Nat.le_trans hDed_sz (Nat.le_trans hprod
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 69120000 ≤ 10 ^ 12)) hW_pow4))
  | negR i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      have hm1 : (⟨φ :: Γ, Δ⟩ : AC0Sequent N) ∈ prev := List.mem_of_getElem? (of_decide_eq_true hv)
      have h1sz : (⟨φ :: Γ, Δ⟩ : AC0Sequent N).size ≤ W := hprev_sz _ hm1
      let A := ac02ToPForm φ
      let G := Γ.map ac02ToPForm
      let D := pformOrList (Δ.map ac02ToPForm)
      have hA_v : A.maxVarSucc ≤ N := maxVarSucc_ac02ToPForm φ
      have hG_v : ∀ x ∈ G, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hD_v : D.maxVarSucc ≤ N := maxVarSucc_pformOrList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      let hyps := avail ++ (pefExtHyps N [] ++ pcnfMatrixPForms Φ)
      let dP1_app : FDeriv ([A] ++ (G ++ hyps)) (PForm.wrapImp G D) :=
        .mp (.hyp _ _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hm1)))))
          (.hyp _ _ (List.mem_append_left _ List.mem_cons_self))
      obtain ⟨dD_in, hok_Din, hsz_Din⟩ := fDeriv_unwrapImp G D
        (fun x hx => List.mem_append_right _ (List.mem_append_left _ hx)) hG_v hD_v dP1_app
        ⟨maxVarSucc_ac0SeqToPForm ⟨φ :: Γ, Δ⟩, hA_v⟩
      let dAD : FDeriv (G ++ hyps) (A.imp D) := fDeriv_multi_deduction [A] (G ++ hyps) dD_in
      have hok_AD : FDerivVarOk N dAD :=
        fDerivVarOk_multi_deduction (fun x hx => by rw [List.mem_singleton.mp hx]; exact hA_v) hok_Din
      have hsz_AD := fDeriv_multi_deduction_treeSize_le [A] (G ++ hyps) dD_in
      obtain ⟨dNRS, hdNRS⟩ := schemaNegR_ex
      let σ : Nat → PForm := fun v => if v = 0 then A else D
      let dNR : FDeriv (G ++ hyps) ((A.imp D).imp (A.neg.or D)) :=
        (dNRS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      have hok_NR : FDerivVarOk N dNR :=
        fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by dsimp only [σ]; split <;> assumption) dNRS)
      let dBody : FDeriv (G ++ hyps) (A.neg.or D) := .mp dNR dAD
      let dDed : FDeriv hyps (PForm.wrapImp G (A.neg.or D)) := fDeriv_multi_deduction G hyps dBody
      have hok_Ded : FDerivVarOk (N + ([] : List PForm).length) dDed :=
        fDerivVarOk_multi_deduction
          (fun x hx => by simpa only [List.length_nil, Nat.add_zero] using hG_v x hx)
          (by simpa only [List.length_nil, Nat.add_zero] using ⟨hok_NR, hok_AD⟩)
      have hDed_sz := fDeriv_multi_deduction_treeSize_le G hyps dBody
      refine (QEFDerives.of_fDeriv dDed hok_Ded).mono (fun _ hx => hx) ?_
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ (by simp only [AC0Sequent.size, AC02Formula.size.sumSize] at h1sz; omega)
      have hDs : PForm.listFormSize (Δ.map ac02ToPForm) ≤ 10 * W ∧
          (Δ.map ac02ToPForm).length ≤ W :=
        ac0_list_bounds W Δ (by simp only [AC0Sequent.size] at h1sz; omega)
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hA_sz : A.formSize ≤ 10 * W := by
        have h1 := formSize_ac02ToPForm_le φ
        dsimp only [A]
        simp only [AC0Sequent.size, AC02Formula.size.sumSize] at h1sz; omega
      have hD_sz : D.formSize ≤ 14 * (W + 4) := by
        dsimp only [D]; rw [formSize_pformOrList]; omega
      have hK_sq : (PForm.listFormSize G + G.length + 2) ^ 2 ≤ 144 * (W + 4) ^ 2 := by
        have hp := Nat.pow_le_pow_left (show PForm.listFormSize G + G.length + 2 ≤ 12 * (W + 4) by omega) 2
        rwa [Nat.mul_pow] at hp
      have hA_sq : (PForm.listFormSize [A] + ([A] : List PForm).length + 2) ^ 2 ≤ 144 * (W + 4) ^ 2 := by
        have h1 : PForm.listFormSize [A] + ([A] : List PForm).length + 2 ≤ 12 * (W + 4) := by
          simp only [listFormSize_cons, listFormSize_nil, List.length_singleton]; omega
        have hp := Nat.pow_le_pow_left h1 2; rwa [Nat.mul_pow] at hp
      have hW12 : W + 4 ≤ (W + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hW24 : (W + 4) ^ 2 ≤ (W + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
      have hW14 : W + 4 ≤ (W + 4) ^ 4 := Nat.le_trans hW12 hW24
      have hDin_le : dD_in.treeSize ≤ 120 * (W + 4) ^ 2 := by
        have hmp_sz : dP1_app.treeSize ≤ 70 * (W + 4) := by
          have hwrap : (PForm.wrapImp G D).formSize = G.length + PForm.listFormSize G + D.formSize :=
            PForm.formSize_wrapImp G D
          have heq : dP1_app.treeSize = (A.imp (PForm.wrapImp G D)).formSize + A.formSize +
              (PForm.wrapImp G D).formSize := rfl
          rw [heq]; simp only [PForm.formSize, hwrap]; omega
        have hmul : (G.length + 1) * (PForm.listFormSize G + G.length + D.formSize + 1) ≤
            (W + 4) * (30 * (W + 4)) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul; omega
      have hAD_le : dAD.treeSize ≤ 7000000 * (W + 4) ^ 4 := by
        have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hA_sq) hDin_le
        have heq : 400 * (144 * (W + 4) ^ 2) * (120 * (W + 4) ^ 2) = 6912000 * (W + 4) ^ 4 := by
          calc 400 * (144 * (W + 4) ^ 2) * (120 * (W + 4) ^ 2)
              = (400 * 144 * 120) * ((W + 4) ^ 2 * (W + 4) ^ 2) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 6912000 * (W + 4) ^ 4 := by rw [← Nat.pow_add]
        rw [heq] at hp
        exact Nat.le_trans hsz_AD (Nat.le_trans hp (Nat.mul_le_mul_right _ (by decide : 6912000 ≤ 7000000)))
      have hNR_le : dNR.treeSize ≤ 20 * schemaMaxTree * (W + 4) := by
        have hwk : dNR.treeSize = (dNRS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dNRS.subst σ)
        rw [hwk]
        have htr := FDeriv.treeSize_subst_le σ dNRS (20 * (W + 4)) (by omega) (fun v => by
          dsimp only [σ]; split <;> omega)
        have h1 : dNRS.treeSize * (20 * (W + 4)) ≤ 20 * schemaMaxTree * (W + 4) := by
          calc dNRS.treeSize * (20 * (W + 4))
              ≤ schemaMaxTree * (20 * (W + 4)) := Nat.mul_le_mul_right _ hdNRS
            _ = 20 * schemaMaxTree * (W + 4) := by
                rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 20]
        exact Nat.le_trans htr h1
      have hBody_le : dBody.treeSize ≤ 7001000 * schemaMaxTree * (W + 4) ^ 4 := by
        have h1 : dNR.treeSize ≤ 20 * schemaMaxTree * (W + 4) ^ 4 :=
          Nat.le_trans hNR_le (Nat.mul_le_mul_left _ hW14)
        have h2 : dAD.treeSize ≤ 7000000 * schemaMaxTree * (W + 4) ^ 4 :=
          Nat.le_trans hAD_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hsch))
        have h3 : (A.neg.or D).formSize ≤ 100 * schemaMaxTree * (W + 4) ^ 4 := by
          have ha : (A.neg.or D).formSize ≤ 100 * (W + 4) := by
            simp only [PForm.formSize_or, PForm.formSize_neg]; omega
          exact Nat.le_trans ha (Nat.mul_le_mul (Nat.le_mul_of_pos_right 100 hsch) hW14)
        have hsum_bd : 20 * schemaMaxTree * (W + 4) ^ 4 + 7000000 * schemaMaxTree * (W + 4) ^ 4 +
            100 * schemaMaxTree * (W + 4) ^ 4 ≤ 7001000 * schemaMaxTree * (W + 4) ^ 4 := by
          simp only [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (by decide : 20 + 7000000 + 100 ≤ 7001000))
        have hbody_eq : dBody.treeSize = dNR.treeSize + dAD.treeSize + (A.neg.or D).formSize := rfl
        rw [hbody_eq]; omega
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hK_sq) hBody_le
      have hpow6 : 400 * (144 * (W + 4) ^ 2) * (7001000 * schemaMaxTree * (W + 4) ^ 4) =
          403257600000 * schemaMaxTree * (W + 4) ^ 6 := by
        calc 400 * (144 * (W + 4) ^ 2) * (7001000 * schemaMaxTree * (W + 4) ^ 4)
            = (400 * 144 * 7001000) * schemaMaxTree * ((W + 4) ^ 2 * (W + 4) ^ 4) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 403257600000 * schemaMaxTree * (W + 4) ^ 6 := by rw [← Nat.pow_add]
      rw [hpow6] at hprod
      exact Nat.le_trans hDed_sz (Nat.le_trans hprod
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 403257600000 ≤ 10 ^ 12))))
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      have hm1 : (⟨fs.getD k (.const false) :: Γ, Δ⟩ : AC0Sequent N) ∈ prev :=
        List.mem_of_getElem? (of_decide_eq_true hv.2)
      let xs := fs.map ac02ToPForm
      let G := Γ.map ac02ToPForm
      let D := pformOrList (Δ.map ac02ToPForm)
      have hxs_v : ∀ x ∈ xs, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hG_v : ∀ x ∈ G, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hD_v : D.maxVarSucc ≤ N := maxVarSucc_pformOrList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hget_eq : ac02ToPForm (fs.getD k (.const false)) = xs.getD k PForm.bot := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rfl
      let hyps := avail ++ (pefExtHyps N [] ++ pcnfMatrixPForms Φ)
      obtain ⟨dProj, hok_Proj, hsz_Proj⟩ := fDeriv_andList_proj (Γ := hyps) (B := N) xs k
        (by simp only [xs, List.length_map]; exact hk) hxs_v
      obtain ⟨dTrS, hdTrS⟩ := schemaImpTrans_ex
      let fk := xs.getD k PForm.bot
      let σ : Nat → PForm := fun v =>
        if v = 0 then pformAndList xs else if v = 1 then fk else PForm.wrapImp G D
      let dTr : FDeriv hyps (((pformAndList xs).imp fk).imp
          ((fk.imp (PForm.wrapImp G D)).imp ((pformAndList xs).imp (PForm.wrapImp G D)))) :=
        (dTrS.subst σ).weaken (fun _ h => False.elim (List.not_mem_nil h))
      have hfk_v : fk.maxVarSucc ≤ N := by
        dsimp only [fk]; rw [← hget_eq]; exact maxVarSucc_ac02ToPForm _
      have hok_Tr : FDerivVarOk N dTr :=
        fDerivVarOk_weaken (fDerivVarOk_subst σ (fun v => by
          dsimp only [σ]; split
          · exact maxVarSucc_pformAndList hxs_v
          · split
            · exact hfk_v
            · exact maxVarSucc_wrapImp_le hG_v hD_v) dTrS)
      have hm1_eq : fk.imp (PForm.wrapImp G D) =
          ac0SeqToPForm ⟨fs.getD k (.const false) :: Γ, Δ⟩ := by
        dsimp only [fk]; rw [← hget_eq]; rfl
      let dP1 : FDeriv hyps (fk.imp (PForm.wrapImp G D)) :=
        .hyp hyps _ (List.mem_append_left _ (hm1_eq ▸ List.mem_map_of_mem hm1))
      let dFin : FDeriv hyps ((pformAndList xs).imp (PForm.wrapImp G D)) :=
        .mp (.mp dTr dProj) dP1
      have hok_Fin : FDerivVarOk (N + ([] : List PForm).length) dFin := by
        have hp1 : FDerivVarOk N dP1 := by
          change (fk.imp (PForm.wrapImp G D)).maxVarSucc ≤ N
          rw [hm1_eq]; exact maxVarSucc_ac0SeqToPForm ⟨fs.getD k (.const false) :: Γ, Δ⟩
        simpa only [List.length_nil, Nat.add_zero] using ⟨⟨hok_Tr, hok_Proj⟩, hp1⟩
      simp only [AC0FregeStep.sequent, ac0SeqToPForm, List.map_cons, ac02ToPForm,
        ac02ToPForm_mapList_eq, PForm.wrapImp]
      refine (QEFDerives.of_fDeriv dFin hok_Fin).mono (fun _ hx => hx) ?_
      have hxs : PForm.listFormSize xs ≤ 10 * W ∧ xs.length ≤ W :=
        ac0_list_bounds W fs
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hsz; omega)
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz; omega)
      have hDs : PForm.listFormSize (Δ.map ac02ToPForm) ≤ 10 * W ∧
          (Δ.map ac02ToPForm).length ≤ W :=
        ac0_list_bounds W Δ (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hsz; omega)
      obtain ⟨hx1, hx2⟩ := hxs
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hfk_sz : fk.formSize ≤ 10 * W := by
        dsimp only [fk]; rw [← hget_eq]
        have hmem_k : fs.getD k (.const false) ∈ fs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
        have h1 := formSize_ac02ToPForm_le (fs.getD k (.const false))
        have h2 : (fs.getD k (.const false)).size ≤ AC02Formula.size.sumSize fs := by
          suffices ∀ (g : AC02Formula N) (l : List (AC02Formula N)),
              g ∈ l → g.size ≤ AC02Formula.size.sumSize l from this _ fs hmem_k
          intro g l hg
          induction l with
          | nil => cases hg
          | cons f fs' ihf =>
              simp only [AC02Formula.size.sumSize]
              rcases List.mem_cons.mp hg with rfl | hmem'
              · omega
              · have := ihf hmem'; omega
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size] at hsz; omega
      have hGD_sz : (PForm.wrapImp G D).formSize ≤ 30 * (W + 4) := by
        have hwrap : (PForm.wrapImp G D).formSize = G.length + PForm.listFormSize G + D.formSize :=
          PForm.formSize_wrapImp G D
        rw [hwrap]; dsimp only [D]; rw [formSize_pformOrList]; omega
      have hAnd_sz : (pformAndList xs).formSize ≤ 16 * (W + 4) := by
        rw [formSize_pformAndList]; omega
      have hTr_sz : dTr.treeSize ≤ 30 * schemaMaxTree * (W + 4) := by
        have hwk : dTr.treeSize = (dTrS.subst σ).treeSize := FDeriv.treeSize_weaken _ (dTrS.subst σ)
        rw [hwk]
        have htr := FDeriv.treeSize_subst_le σ dTrS (30 * (W + 4)) (by omega) (fun v => by
          dsimp only [σ]; split
          · exact Nat.le_trans hAnd_sz (by omega)
          · split <;> omega)
        have h1 : dTrS.treeSize * (30 * (W + 4)) ≤ 30 * schemaMaxTree * (W + 4) := by
          calc dTrS.treeSize * (30 * (W + 4))
              ≤ schemaMaxTree * (30 * (W + 4)) := Nat.mul_le_mul_right _ hdTrS
            _ = 30 * schemaMaxTree * (W + 4) := by
                rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 30]
        exact Nat.le_trans htr h1
      have hProj_sz : dProj.treeSize ≤ 320 * schemaMaxTree * (W + 4) ^ 2 := by
        have h1 : PForm.listFormSize xs + 5 * xs.length + 4 ≤ 16 * (W + 4) := by omega
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left (20 * schemaMaxTree) h1)
          (show xs.length + 1 ≤ W + 4 by omega)
        have heq : 20 * schemaMaxTree * (16 * (W + 4)) * (W + 4) =
            320 * schemaMaxTree * (W + 4) ^ 2 := by
          calc 20 * schemaMaxTree * (16 * (W + 4)) * (W + 4)
              = (20 * 16) * schemaMaxTree * ((W + 4) * (W + 4)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = 320 * schemaMaxTree * (W + 4) ^ 2 := by rw [← Nat.pow_two]
        rw [heq] at h2; exact Nat.le_trans hsz_Proj h2
      have hTr6 : dTr.treeSize ≤ 30 * schemaMaxTree * (W + 4) ^ 6 :=
        Nat.le_trans hTr_sz (Nat.mul_le_mul_left _ hW_pow1)
      have hProj6 : dProj.treeSize ≤ 320 * schemaMaxTree * (W + 4) ^ 6 :=
        Nat.le_trans hProj_sz (Nat.mul_le_mul_left _ hW_pow2)
      have hRest : dP1.treeSize + ((fk.imp (PForm.wrapImp G D)).imp
          ((pformAndList xs).imp (PForm.wrapImp G D))).formSize +
          ((pformAndList xs).imp (PForm.wrapImp G D)).formSize ≤
          200 * schemaMaxTree * (W + 4) ^ 6 := by
        have hlin : dP1.treeSize + ((fk.imp (PForm.wrapImp G D)).imp
            ((pformAndList xs).imp (PForm.wrapImp G D))).formSize +
            ((pformAndList xs).imp (PForm.wrapImp G D)).formSize ≤ 200 * (W + 4) := by
          simp only [dP1, FDeriv.treeSize, PForm.formSize]; omega
        exact Nat.le_trans hlin (Nat.mul_le_mul (Nat.le_mul_of_pos_right 200 hsch) hW_pow1)
      have hsum_andL : 30 * schemaMaxTree * (W + 4) ^ 6 + 320 * schemaMaxTree * (W + 4) ^ 6 +
          200 * schemaMaxTree * (W + 4) ^ 6 ≤ 10 ^ 12 * schemaMaxTree * (W + 4) ^ 6 := by
        simp only [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 30 + 320 + 200 ≤ 10 ^ 12))
      have hfin_eq : dFin.treeSize = dTr.treeSize + dProj.treeSize +
          ((fk.imp (PForm.wrapImp G D)).imp ((pformAndList xs).imp (PForm.wrapImp G D))).formSize +
          dP1.treeSize + ((pformAndList xs).imp (PForm.wrapImp G D)).formSize := rfl
      rw [hfin_eq]; omega
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      have hlen_eq : idxs.length = fs.length := hv.1.1.1
      have hzip := hv.2
      have hmem_all : ∀ f ∈ fs, (⟨Γ, f :: Δ⟩ : AC0Sequent N) ∈ prev := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        have hzk : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]
          refine ⟨k, by rw [List.length_zip, hlen_eq, Nat.min_self]; exact hk, ?_⟩
          simp [List.getElem_zip]
        exact List.mem_of_getElem? (hzip _ hzk)
      let xs := fs.map ac02ToPForm
      let G := Γ.map ac02ToPForm
      let Ds := Δ.map ac02ToPForm
      have hq := qef_andR_list (Φ := Φ) (base := N) (defs := []) (avail := avail)
        (Γ := G) (Δ := Ds)
        (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact hvar f)
        (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact hvar f)
        xs
        (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact hvar f)
        (fun x hx => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map_of_mem (hmem_all f hf))
      simp only [AC0FregeStep.sequent, ac0SeqToPForm, List.map_cons, ac02ToPForm,
        ac02ToPForm_mapList_eq]
      refine hq.mono (fun _ hx => hx) ?_
      have hxs : PForm.listFormSize xs ≤ 10 * W ∧ xs.length ≤ W :=
        ac0_list_bounds W fs
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hsz; omega)
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hsz; omega)
      have hDs : PForm.listFormSize Ds ≤ 10 * W ∧ Ds.length ≤ W :=
        ac0_list_bounds W Δ
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz; omega)
      obtain ⟨hx1, hx2⟩ := hxs
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hM : PForm.listFormSize G + PForm.listFormSize Ds + PForm.listFormSize xs +
          5 * (G.length + Ds.length + xs.length) + 12 ≤ 50 * (W + 4) := by omega
      have hsq : (PForm.listFormSize G + PForm.listFormSize Ds + PForm.listFormSize xs +
          5 * (G.length + Ds.length + xs.length) + 12) ^ 2 ≤ 2500 * (W + 4) ^ 2 := by
        have hp := Nat.pow_le_pow_left hM 2; rwa [Nat.mul_pow] at hp
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (3000 * schemaMaxTree) hsq)
        (show xs.length + 1 ≤ W + 4 by omega)
      have heq : 3000 * schemaMaxTree * (2500 * (W + 4) ^ 2) * (W + 4) =
          7500000 * schemaMaxTree * (W + 4) ^ 3 := by
        calc 3000 * schemaMaxTree * (2500 * (W + 4) ^ 2) * (W + 4)
            = (3000 * 2500) * schemaMaxTree * ((W + 4) ^ 2 * (W + 4)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 7500000 * schemaMaxTree * (W + 4) ^ 3 := by rw [← Nat.pow_succ]
      rw [heq] at hm
      exact Nat.le_trans hm
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 7500000 ≤ 10 ^ 12)) hW_pow3)
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      have hlen_eq : idxs.length = fs.length := hv.1.1.1
      have hzip := hv.2
      have hmem_all : ∀ f ∈ fs, (⟨f :: Γ, Δ⟩ : AC0Sequent N) ∈ prev := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        have hzk : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
          rw [List.mem_iff_getElem]
          refine ⟨k, by rw [List.length_zip, hlen_eq, Nat.min_self]; exact hk, ?_⟩
          simp [List.getElem_zip]
        exact List.mem_of_getElem? (hzip _ hzk)
      let xs := fs.map ac02ToPForm
      let G := Γ.map ac02ToPForm
      let D := pformOrList (Δ.map ac02ToPForm)
      have hq := qef_orL_list (Φ := Φ) (base := N) (defs := []) (avail := avail)
        (Γ := G) (D := D)
        (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact hvar f)
        (maxVarSucc_pformOrList fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact hvar f)
        xs
        (fun x hx => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact hvar f)
        (fun x hx => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
          exact List.mem_map_of_mem (hmem_all f hf))
      simp only [AC0FregeStep.sequent, ac0SeqToPForm, List.map_cons, ac02ToPForm,
        ac02ToPForm_mapList_eq]
      refine hq.mono (fun _ hx => hx) ?_
      have hxs : PForm.listFormSize xs ≤ 10 * W ∧ xs.length ≤ W :=
        ac0_list_bounds W fs
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hsz; omega)
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz; omega)
      have hDs : PForm.listFormSize (Δ.map ac02ToPForm) ≤ 10 * W ∧
          (Δ.map ac02ToPForm).length ≤ W :=
        ac0_list_bounds W Δ (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hsz; omega)
      obtain ⟨hx1, hx2⟩ := hxs
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hD_sz : D.formSize ≤ 14 * (W + 4) := by
        dsimp only [D]; rw [formSize_pformOrList]; omega
      have hM : PForm.listFormSize G + G.length + D.formSize +
          PForm.listFormSize xs + 3 * xs.length + 6 ≤ 45 * (W + 4) := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (20 * schemaMaxTree) hM)
        (show xs.length + 1 ≤ W + 4 by omega)
      have heq : 20 * schemaMaxTree * (45 * (W + 4)) * (W + 4) =
          900 * schemaMaxTree * (W + 4) ^ 2 := by
        calc 20 * schemaMaxTree * (45 * (W + 4)) * (W + 4)
            = (20 * 45) * schemaMaxTree * ((W + 4) * (W + 4)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 900 * schemaMaxTree * (W + 4) ^ 2 := by rw [← Nat.pow_two]
      rw [heq] at hm
      exact Nat.le_trans hm
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 900 ≤ 10 ^ 12)) hW_pow2)
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      have hm1 : (⟨Γ, fs.getD k (.const false) :: Δ⟩ : AC0Sequent N) ∈ prev :=
        List.mem_of_getElem? (of_decide_eq_true hv.2)
      let xs := fs.map ac02ToPForm
      let G := Γ.map ac02ToPForm
      let D := pformOrList (Δ.map ac02ToPForm)
      let fk := ac02ToPForm (fs.getD k (.const false))
      have hxs_v : ∀ x ∈ xs, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hG_v : ∀ x ∈ G, x.maxVarSucc ≤ N := fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hD_v : D.maxVarSucc ≤ N := maxVarSucc_pformOrList fun x hx => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx; exact maxVarSucc_ac02ToPForm f
      have hfk_mem : fk ∈ xs := by
        have hmem_k : fs.getD k (.const false) ∈ fs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
        exact List.mem_map_of_mem hmem_k
      obtain ⟨dInj, hok_Inj, hsz_Inj⟩ := fDeriv_mem_orList (Γ := []) (B := N)
        (maxVarSucc_ac02ToPForm _) hfk_mem hxs_v
      obtain ⟨dMonS, hdMonS⟩ := schemaOrMonL_ex
      let σ : Nat → PForm := fun v => if v = 0 then fk else if v = 1 then pformOrList xs else D
      let dMon : FDeriv [] ((fk.or D).imp ((pformOrList xs).or D)) :=
        .mp (dMonS.subst σ) dInj
      have hok_Mon : FDerivVarOk (N + ([] : List PForm).length) dMon := by
        simpa only [List.length_nil, Nat.add_zero] using
          ⟨fDerivVarOk_subst σ (fun v => by
            dsimp only [σ]; split
            · exact maxVarSucc_ac02ToPForm _
            · split
              · exact maxVarSucc_pformOrList hxs_v
              · exact hD_v) dMonS, hok_Inj⟩
      have hq := qef_wrapImp_1 (Φ := Φ) (base := N) (defs := []) (avail := avail)
        (Γ := G) dMon hok_Mon
        (fun x hx => by simpa only [List.length_nil, Nat.add_zero] using hG_v x hx)
        (QEFDerives.of_avail (List.mem_map_of_mem hm1))
      simp only [AC0FregeStep.sequent, ac0SeqToPForm, List.map_cons, ac02ToPForm,
        ac02ToPForm_mapList_eq, pformOrList]
      refine hq.mono (fun _ hx => hx) ?_
      have hxs : PForm.listFormSize xs ≤ 10 * W ∧ xs.length ≤ W :=
        ac0_list_bounds W fs
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size] at hsz; omega)
      have hGs : PForm.listFormSize G ≤ 10 * W ∧ G.length ≤ W :=
        ac0_list_bounds W Γ (by simp only [AC0FregeStep.sequent, AC0Sequent.size] at hsz; omega)
      have hDs : PForm.listFormSize (Δ.map ac02ToPForm) ≤ 10 * W ∧
          (Δ.map ac02ToPForm).length ≤ W :=
        ac0_list_bounds W Δ
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize] at hsz; omega)
      obtain ⟨hx1, hx2⟩ := hxs
      obtain ⟨hGs1, hGs2⟩ := hGs
      obtain ⟨hDs1, hDs2⟩ := hDs
      have hfk_sz : fk.formSize ≤ 10 * W := by
        have := formSize_le_listFormSize_of_mem hfk_mem; omega
      have hOrxs_sz : (pformOrList xs).formSize ≤ 14 * (W + 4) := by
        rw [formSize_pformOrList]; omega
      have hD_sz : D.formSize ≤ 14 * (W + 4) := by
        dsimp only [D]; rw [formSize_pformOrList]; omega
      have hMon_sz : dMon.treeSize ≤ 500 * schemaMaxTree * (W + 4) ^ 2 := by
        have h1 : (dMonS.subst σ).treeSize ≤ 20 * schemaMaxTree * (W + 4) := by
          have htr := FDeriv.treeSize_subst_le σ dMonS (20 * (W + 4)) (by omega) (fun v => by
            dsimp only [σ]; split
            · omega
            · split <;> omega)
          have hb : dMonS.treeSize * (20 * (W + 4)) ≤ 20 * schemaMaxTree * (W + 4) := by
            calc dMonS.treeSize * (20 * (W + 4))
                ≤ schemaMaxTree * (20 * (W + 4)) := Nat.mul_le_mul_right _ hdMonS
              _ = 20 * schemaMaxTree * (W + 4) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm schemaMaxTree 20]
          exact Nat.le_trans htr hb
        have h2 : dInj.treeSize ≤ 280 * schemaMaxTree * (W + 4) ^ 2 := by
          have hA : PForm.listFormSize xs + 3 * xs.length + 2 ≤ 14 * (W + 4) := by omega
          have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (20 * schemaMaxTree) hA)
            (show xs.length + 1 ≤ W + 4 by omega)
          have heq : 20 * schemaMaxTree * (14 * (W + 4)) * (W + 4) =
              280 * schemaMaxTree * (W + 4) ^ 2 := by
            calc 20 * schemaMaxTree * (14 * (W + 4)) * (W + 4)
                = (20 * 14) * schemaMaxTree * ((W + 4) * (W + 4)) := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = 280 * schemaMaxTree * (W + 4) ^ 2 := by rw [← Nat.pow_two]
          rw [heq] at hm; exact Nat.le_trans hsz_Inj hm
        have hW12 : W + 4 ≤ (W + 4) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        have h1' : 20 * schemaMaxTree * (W + 4) ≤ 20 * schemaMaxTree * (W + 4) ^ 2 :=
          Nat.mul_le_mul_left _ hW12
        have h3 : ((fk.or D).imp ((pformOrList xs).or D)).formSize ≤ 100 * schemaMaxTree * (W + 4) ^ 2 := by
          have ha : ((fk.or D).imp ((pformOrList xs).or D)).formSize ≤ 100 * (W + 4) := by
            simp only [PForm.formSize, PForm.formSize_or]; omega
          exact Nat.le_trans ha (Nat.mul_le_mul (Nat.le_mul_of_pos_right 100 hsch) hW12)
        have hsum_mon : 20 * schemaMaxTree * (W + 4) ^ 2 + 280 * schemaMaxTree * (W + 4) ^ 2 +
            100 * schemaMaxTree * (W + 4) ^ 2 ≤ 500 * schemaMaxTree * (W + 4) ^ 2 := by
          simp only [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 20 + 280 + 100 ≤ 500))
        have hmon_eq : dMon.treeSize = (dMonS.subst σ).treeSize + dInj.treeSize +
            ((fk.or D).imp ((pformOrList xs).or D)).formSize := rfl
        rw [hmon_eq]; omega
      have hRest : 20 * (PForm.listFormSize G + G.length + 1) *
            (PForm.listFormSize G + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) +
          72 * (PForm.listFormSize G + G.length + 1) *
            (PForm.listFormSize G + G.length + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) +
          (G.length + PForm.listFormSize G + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) * 3 ≤
          100000 * schemaMaxTree * (W + 4) ^ 2 := by
        have hA : PForm.listFormSize G + G.length + 1 ≤ 12 * (W + 4) := by omega
        have hB : PForm.listFormSize G + G.length + (fk.or D).formSize +
            ((pformOrList xs).or D).formSize + 2 ≤ 80 * (W + 4) := by
          simp only [PForm.formSize_or]; omega
        have hB1 : PForm.listFormSize G + (fk.or D).formSize +
            ((pformOrList xs).or D).formSize + 2 ≤ 80 * (W + 4) := by omega
        have hprod1 : (PForm.listFormSize G + G.length + 1) *
            (PForm.listFormSize G + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) ≤
            960 * (W + 4) ^ 2 := by
          have hp := Nat.mul_le_mul hA hB1
          have heq : 12 * (W + 4) * (80 * (W + 4)) = 960 * (W + 4) ^ 2 := by
            calc 12 * (W + 4) * (80 * (W + 4)) = (12 * 80) * ((W + 4) * (W + 4)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = 960 * (W + 4) ^ 2 := by rw [← Nat.pow_two]
          rwa [heq] at hp
        have hprod2 : (PForm.listFormSize G + G.length + 1) *
            (PForm.listFormSize G + G.length + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) ≤
            960 * (W + 4) ^ 2 := by
          have hp := Nat.mul_le_mul hA hB
          have heq : 12 * (W + 4) * (80 * (W + 4)) = 960 * (W + 4) ^ 2 := by
            calc 12 * (W + 4) * (80 * (W + 4)) = (12 * 80) * ((W + 4) * (W + 4)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = 960 * (W + 4) ^ 2 := by rw [← Nat.pow_two]
          rwa [heq] at hp
        have hW12 : W + 4 ≤ (W + 4) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        have h3 : (G.length + PForm.listFormSize G + (fk.or D).formSize +
            ((pformOrList xs).or D).formSize + 2) * 3 ≤ 240 * (W + 4) ^ 2 := by omega
        have h20 : 20 * (PForm.listFormSize G + G.length + 1) *
            (PForm.listFormSize G + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) ≤
            20 * (960 * (W + 4) ^ 2) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20 hprod1
        have h72 : 72 * (PForm.listFormSize G + G.length + 1) *
            (PForm.listFormSize G + G.length + (fk.or D).formSize + ((pformOrList xs).or D).formSize + 2) ≤
            72 * (960 * (W + 4) ^ 2) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 72 hprod2
        have h99 : 20 * (960 * (W + 4) ^ 2) + 72 * (960 * (W + 4) ^ 2) + 240 * (W + 4) ^ 2 ≤
            100000 * schemaMaxTree * (W + 4) ^ 2 := by
          have h1 : 88560 * (W + 4) ^ 2 ≤ 100000 * schemaMaxTree * (W + 4) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 88560 ≤ 100000)
              (Nat.le_mul_of_pos_right 100000 hsch))
          have heq : 20 * (960 * (W + 4) ^ 2) + 72 * (960 * (W + 4) ^ 2) + 240 * (W + 4) ^ 2 =
              88560 * (W + 4) ^ 2 := by
            simp only [← Nat.mul_assoc, ← Nat.add_mul]
          omega
        omega
      have hsum_orR : 500 * schemaMaxTree * (W + 4) ^ 2 + 100000 * schemaMaxTree * (W + 4) ^ 2 =
          100500 * schemaMaxTree * (W + 4) ^ 2 := by
        simp only [← Nat.add_mul]
      have htot := Nat.mul_le_mul (Nat.mul_le_mul_right schemaMaxTree (by decide : 100500 ≤ 10 ^ 12)) hW_pow2
      omega

/-- Compile a full valid `AC0FregeStep` trace `steps` from `prev` into `QEFDerives` for any
derived sequent `T ∈ ac0FregeRun prev steps`. -/
private theorem ac0FregeSteps_to_qefDerives {Φ : PCNF} {W : Nat} (hW : 1 ≤ W) :
    ∀ (steps : List (AC0FregeStep (pcnfVarBound Φ)))
      (prev : List (AC0Sequent (pcnfVarBound Φ))),
      ac0FregeStepsValid (pcnfToCNF Φ) prev steps = true →
      (∀ T ∈ prev, T.size ≤ W) →
      (∀ s ∈ steps, s.sequent.size ≤ W) →
      ∀ T ∈ ac0FregeRun prev steps,
        QEFDerives Φ (pcnfVarBound Φ) [] (prev.map ac0SeqToPForm) (ac0SeqToPForm T)
          (steps.length * (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6))
  | [], prev, _, _, _, T, hT => by
      simp only [ac0FregeRun] at hT
      simp only [List.length_nil, Nat.zero_mul]
      exact QEFDerives.of_avail (List.mem_map_of_mem hT)
  | s :: ss, prev, hv, hprev, hsteps, T, hT => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      have hs_sz : s.sequent.size ≤ W := hsteps s List.mem_cons_self
      have h1 := ac0FregeStep_to_qefDerives s hv.1 hW hs_sz hprev
      have hprev' : ∀ U ∈ prev ++ [s.sequent], U.size ≤ W := by
        intro U hU
        rcases List.mem_append.mp hU with hU1 | hU2
        · exact hprev U hU1
        · rw [List.mem_singleton.mp hU2]; exact hs_sz
      have h2 := ac0FregeSteps_to_qefDerives hW ss (prev ++ [s.sequent]) hv.2 hprev'
        (fun x hx => hsteps x (List.mem_cons_of_mem _ hx)) T hT
      have h2' : QEFDerives Φ (pcnfVarBound Φ) []
          (ac0SeqToPForm s.sequent :: prev.map ac0SeqToPForm) (ac0SeqToPForm T)
          (ss.length * (10 ^ 12 * schemaMaxTree * (W + 4) ^ 6)) :=
        h2.mono (fun x hx => by
          rw [List.map_append, List.map_singleton] at hx
          rcases List.mem_append.mp hx with h1' | h2'
          · exact List.mem_cons_of_mem _ h1'
          · rw [List.mem_singleton.mp h2']; exact List.mem_cons_self) (Nat.le_refl _)
      have hch := QEFDerives.chain h1 h2'
      refine hch.mono (fun _ hx => hx) ?_
      simp only [List.length_cons, Nat.succ_mul]; omega

/-- Compile any empty-premise `BussFregePHP.Derives` proof into `QEFDerives`. -/
theorem bussDerives_nil_to_qefDerives {Φ : PCNF} {avail : List PForm}
    {w K : Nat} {S : AC0Sequent (pcnfVarBound Φ)}
    (hw : 1 ≤ w) (h : Derives (pcnfToCNF Φ) [] w S K) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (ac0SeqToPForm S)
      (K * (10 ^ 12 * schemaMaxTree * (w + 4) ^ 6)) := by
  obtain ⟨ext, hv, hlen, hsz, hmem⟩ := h [] rfl (fun _ hx => by cases hx)
  simp only [List.nil_append] at hv hmem
  have hS_run : S ∈ ac0FregeRun [] ext := by
    have hrun : ac0FregeRun [] ext = ext.map AC0FregeStep.sequent := by
      suffices ∀ (p : List (AC0Sequent (pcnfVarBound Φ)))
          (ss : List (AC0FregeStep (pcnfVarBound Φ))),
          ac0FregeRun p ss = p ++ ss.map AC0FregeStep.sequent by
        simpa using this [] ext
      intro p ss
      induction ss generalizing p with
      | nil => simp [ac0FregeRun]
      | cons s ss ih => simp [ac0FregeRun, ih, List.append_assoc]
    rw [hrun]; exact hmem S List.mem_cons_self
  have hq := ac0FregeSteps_to_qefDerives hw ext [] hv (fun _ hx => by cases hx) hsz S hS_run
  exact hq.mono (fun _ hx => by cases hx) (Nat.mul_le_mul_right _ hlen)


end PNP.QBFFregeAC0Compile
