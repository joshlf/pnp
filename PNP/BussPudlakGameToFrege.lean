/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussPudlakLiarGameCore
import PNP.ExtendedAndSubstitutionFregeCore
import PNP.ParisWilkieAC0FregeCore
import PNP.BussFregePHPCountingCore

/-!
# Buss–Pudlák (`2001`): Formula Bridges, Query Gadgets, & Game → Frege Compilers (`Theorem 2A`)

This module bridges the Buss–Pudlák (`2001`) Prover–Liar game (`PNP.BussPudlakLiarGameCore`) to
the propositional proof systems of `PNP.ExtendedAndSubstitutionFregeCore`,
`PNP.ParisWilkieAC0FregeCore`, and `PNP.BussFregePHPCountingCore`, and proves **Theorem 2A**
(compiling winning Prover strategy trees into explicit Tree-Like Sequent, Hilbert Frege,
bounded-depth `AC⁰`-Frege, and unrestricted Gentzen `PK` refutations). Over `99.4%` of
declarations (`1,518 / 1,527`)—including the entire `TreeLK0` and Hilbert `FDeriv` compilers—are
proved constructively without `Classical.choice` (`[propext, Quot.sound]`).

## Main Results

1. **Formula Bridges & Logarithmic Balanced-Tree Query Gadgets (`Section 1`):**
   - Bidirectional semantics- and size-preserving translations `formToPForm` / `pFormToForm`
     (`ExtendedAndSubstitutionFrege.PForm`) and alternation-depth-preserving translations
     `formToAC02` / `ac02ToForm` (`AC02Formula n`, with `(formToAC02 n φ).depth ≤ φ.altDepth`).
   - Exact integer ceiling logarithm `ceilLog2`, bundled `WinSubtree` combinators, and logarithmic
     balanced-connective query subroutines `andTrueExtract`, `orFalseExtract`, `andFalseFind`, and
     `orTrueFind`.

2. **Theorem 2A — Game → Proof Compilers (`Section 2`):**
   - Tree-like Gentzen sequent calculus `TreeLK0` over `Form`: every winning `ProverTree` `T` of
     leaf count `L` (`L ≤ 2 ^ r`) from `initState hyps` compiles bottom-up (`proverTree_to_treeLK0`,
     `proverTree_to_frege_refutation`, `prover_rounds_upper_bounds_frege_size`) into an explicit
     tree-like refutation of `≤ 7 * L` nodes and active formula symbol size
     `≤ 7 * L * (maxHypAndQuerySize + 1)`, turning immediate lies into `O(1)` axiom/connective
     steps and Prover queries `θ` into `Cut` inferences on `θ`.
   - Compiles winning `ProverTree`s into Hilbert Frege `ExtendedAndSubstitutionFrege.FDeriv`
     (`proverTree_to_hilbert_fDeriv`) and, with zero alternation-depth blowup (`max d 1`), into
     bounded-depth `AC0FregeRefutation cnf (max d 1)` and `FregeRefutation cnf`
     (`proverTree_to_ac0Frege_refutation`, `proverTree_to_cnf_fregeRefutation`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussPudlakLiarGame

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ExtendedAndSubstitutionFrege
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP

/-! ## Section 1: Formula Bridges, Ceiling Logarithm, and Balanced Query Gadgets -/

/-- Computable integer ceiling logarithm `⌈log₂ m⌉` (`0` for `m ≤ 1`). -/
def ceilLog2 : Nat → Nat
  | 0 | 1 => 0
  | k + 2 => 1 + ceilLog2 ((k + 3) / 2)
termination_by m => m
decreasing_by omega

/-- `ceilLog2` is monotone (`a ≤ b → ceilLog2 a ≤ ceilLog2 b`). -/
theorem ceilLog2_mono (a b : Nat) (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  match a, b with
  | 0, _ => rw [ceilLog2]; exact Nat.zero_le _
  | 1, 0 => omega
  | 1, _ + 1 => rw [ceilLog2]; exact Nat.zero_le _
  | _ + 2, 0 | _ + 2, 1 => omega
  | j + 2, k + 2 =>
      rw [ceilLog2, ceilLog2]
      have hdiv : (j + 3) / 2 ≤ (k + 3) / 2 := by omega
      have ih := ceilLog2_mono ((j + 3) / 2) ((k + 3) / 2) hdiv
      omega
termination_by a
decreasing_by omega

/-- Exact identity `ceilLog2 (2 ^ m) = m` for every `m : Nat`. -/
@[simp] theorem ceilLog2_two_pow : ∀ m : Nat, ceilLog2 (2 ^ m) = m
  | 0 => by rw [Nat.pow_zero, ceilLog2]
  | m + 1 => by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have heq : 2 ^ (m + 1) = (2 * 2 ^ m - 2) + 2 := by
        rw [Nat.pow_succ]; omega
      have hhalf : ((2 * 2 ^ m - 2) + 3) / 2 = 2 ^ m := by omega
      rw [heq, ceilLog2, hhalf, ceilLog2_two_pow m]
      omega

/-- Whenever `a ≤ 2 ^ m`, `ceilLog2 a ≤ m`. -/
theorem ceilLog2_le_of_le_two_pow {a m : Nat} (h : a ≤ 2 ^ m) : ceilLog2 a ≤ m := by
  have hm := ceilLog2_mono a (2 ^ m) h
  rwa [ceilLog2_two_pow] at hm

private theorem two_pow_ceilLog2_le_pred (m : Nat) (hm : 2 ≤ m) :
    2 ^ (ceilLog2 m) ≤ 2 * (m - 1) := by
  match m with
  | 0 | 1 => omega
  | 2 => rw [ceilLog2, ceilLog2]; decide
  | k + 3 =>
      have hc : ceilLog2 (k + 3) = 1 + ceilLog2 ((k + 4) / 2) := by
        change ceilLog2 ((k + 1) + 2) = 1 + ceilLog2 ((k + 4) / 2)
        rw [ceilLog2]
      rw [hc, Nat.pow_add, Nat.pow_one]
      have ih := two_pow_ceilLog2_le_pred ((k + 4) / 2) (by omega)
      omega
termination_by m
decreasing_by omega

/-- Upper bound `2 ^ (ceilLog2 m) ≤ 2 * m` for every `m ≥ 1`. -/
theorem two_pow_ceilLog2_le (m : Nat) (hm : 1 ≤ m) : 2 ^ (ceilLog2 m) ≤ 2 * m := by
  rcases Decidable.em (m = 1) with rfl | hne
  · rw [ceilLog2]; decide
  · have h2 := two_pow_ceilLog2_le_pred m (by omega)
    omega

/-- Upper bound `m ≤ 2 ^ (ceilLog2 m)` for every `m ≥ 1`. -/
theorem le_two_pow_ceilLog2 (m : Nat) (hm : 1 ≤ m) : m ≤ 2 ^ (ceilLog2 m) := by
  match m with
  | 0 => omega
  | 1 => rw [ceilLog2]; decide
  | k + 2 =>
      rw [ceilLog2, Nat.pow_add, Nat.pow_one]
      have ih := le_two_pow_ceilLog2 ((k + 3) / 2) (by omega)
      omega
termination_by m
decreasing_by omega

/-- Translate `Form` into `ExtendedAndSubstitutionFrege.PForm` with linear size overhead. -/
def formToPForm : Form → PForm
  | .var v => .var v
  | .bot => .bot
  | .neg φ => (formToPForm φ).neg
  | .and φ ψ => PForm.and (formToPForm φ) (formToPForm ψ)
  | .or φ ψ => PForm.or (formToPForm φ) (formToPForm ψ)
  | .imp φ ψ => .imp (formToPForm φ) (formToPForm ψ)

/-- `formToPForm` preserves Boolean evaluation identically. -/
@[simp] theorem eval_formToPForm (α : Nat → Bool) :
    ∀ φ : Form, (formToPForm φ).eval α = φ.eval α
  | .var _ | .bot => rfl
  | .neg φ => by simp [formToPForm, Form.eval, eval_formToPForm α φ]
  | .and φ ψ => by simp [formToPForm, Form.eval, eval_formToPForm α φ, eval_formToPForm α ψ]
  | .or φ ψ => by simp [formToPForm, Form.eval, eval_formToPForm α φ, eval_formToPForm α ψ]
  | .imp φ ψ => by simp [formToPForm, PForm.eval, Form.eval, eval_formToPForm α φ, eval_formToPForm α ψ]

private theorem formSize_formToPForm_aux :
    ∀ φ : Form, (formToPForm φ).formSize + 4 ≤ 5 * φ.size
  | .var _ | .bot => by simp [formToPForm, PForm.formSize, Form.size]
  | .neg φ => by
      have ih := formSize_formToPForm_aux φ
      simp only [formToPForm, PForm.formSize_neg, Form.size]; omega
  | .and φ ψ => by
      have ih₁ := formSize_formToPForm_aux φ
      have ih₂ := formSize_formToPForm_aux ψ
      simp only [formToPForm, PForm.formSize_and, Form.size]; omega
  | .or φ ψ => by
      have ih₁ := formSize_formToPForm_aux φ
      have ih₂ := formSize_formToPForm_aux ψ
      simp only [formToPForm, PForm.formSize_or, Form.size]; omega
  | .imp φ ψ => by
      have ih₁ := formSize_formToPForm_aux φ
      have ih₂ := formSize_formToPForm_aux ψ
      simp only [formToPForm, PForm.formSize, Form.size]; omega

/-- Linear AST size bound `(formToPForm φ).formSize ≤ 5 * φ.size`. -/
theorem formSize_formToPForm_le (φ : Form) : (formToPForm φ).formSize ≤ 5 * φ.size := by
  have h := formSize_formToPForm_aux φ; omega

/-- Translate `ExtendedAndSubstitutionFrege.PForm` directly into `Form`. -/
def pFormToForm : PForm → Form
  | .var v => .var v
  | .bot => .bot
  | .imp φ ψ => .imp (pFormToForm φ) (pFormToForm ψ)

/-- `pFormToForm` preserves Boolean evaluation identically. -/
@[simp] theorem eval_pFormToForm (α : Nat → Bool) :
    ∀ φ : PForm, (pFormToForm φ).eval α = φ.eval α
  | .var _ | .bot => rfl
  | .imp φ ψ => by simp [pFormToForm, Form.eval, PForm.eval, eval_pFormToForm α φ, eval_pFormToForm α ψ]

/-- `pFormToForm` preserves exact AST node count (`(pFormToForm φ).size = φ.formSize`). -/
@[simp] theorem size_pFormToForm : ∀ φ : PForm, (pFormToForm φ).size = φ.formSize
  | .var _ | .bot => rfl
  | .imp φ ψ => by simp [pFormToForm, Form.size, PForm.formSize, size_pFormToForm φ, size_pFormToForm ψ]

/-- Flatten an outer binary conjunction tree in `Form` into its non-`∧` conjuncts. -/
def collectAndForms : Form → List Form
  | .and φ ψ => collectAndForms φ ++ collectAndForms ψ
  | φ => [φ]

/-- Flatten an outer binary disjunction tree in `Form` into its non-`∨` disjuncts. -/
def collectOrForms : Form → List Form
  | .or φ ψ => collectOrForms φ ++ collectOrForms ψ
  | φ => [φ]

/-- Every member of `collectAndForms φ` has AST size `≤ φ.size`. -/
theorem size_mem_collectAndForms {χ φ : Form} (h : χ ∈ collectAndForms φ) : χ.size ≤ φ.size := by
  induction φ with
  | and α β ih₁ ih₂ =>
      rcases List.mem_append.mp h with h1 | h2
      · have := ih₁ h1; simp only [Form.size]; omega
      · have := ih₂ h2; simp only [Form.size]; omega
  | _ => rw [List.mem_singleton.mp h]

/-- Total size of `collectAndForms φ` never exceeds `φ.size`. -/
theorem formListSize_collectAndForms_le : ∀ φ : Form, formListSize (collectAndForms φ) ≤ φ.size
  | .and α β => by
      have ih₁ := formListSize_collectAndForms_le α
      have ih₂ := formListSize_collectAndForms_le β
      simp only [collectAndForms, formListSize_append, Form.size]; omega
  | .var _ | .bot | .neg _ | .or _ _ | .imp _ _ => by
      simp [collectAndForms, formListSize]

/-- Every member of `collectOrForms φ` has AST size `≤ φ.size`. -/
theorem size_mem_collectOrForms {χ φ : Form} (h : χ ∈ collectOrForms φ) : χ.size ≤ φ.size := by
  induction φ with
  | or α β ih₁ ih₂ =>
      rcases List.mem_append.mp h with h1 | h2
      · have := ih₁ h1; simp only [Form.size]; omega
      · have := ih₂ h2; simp only [Form.size]; omega
  | _ => rw [List.mem_singleton.mp h]

/-- Total size of `collectOrForms φ` never exceeds `φ.size`. -/
theorem formListSize_collectOrForms_le : ∀ φ : Form, formListSize (collectOrForms φ) ≤ φ.size
  | .or α β => by
      have ih₁ := formListSize_collectOrForms_le α
      have ih₂ := formListSize_collectOrForms_le β
      simp only [collectOrForms, formListSize_append, Form.size]; omega
  | .var _ | .bot | .neg _ | .and _ _ | .imp _ _ => by
      simp [collectOrForms, formListSize]

private theorem collectAndForms_altDepth_aux :
    ∀ φ : Form,
      (∀ χ ∈ collectAndForms φ, (Form.altDepthInfo φ).2 = .andG → 1 + χ.altDepth ≤ φ.altDepth) ∧
      (∀ χ ∈ collectAndForms φ, χ.altDepth ≤ φ.altDepth)
  | .var _ | .bot | .neg _ | .or _ _ | .imp _ _ =>
      ⟨fun _ _ hg => by simp [Form.altDepthInfo] at hg,
       fun χ hχ => by rw [List.mem_singleton.mp hχ]⟩
  | .and α β => by
      obtain ⟨ihα1, ihα2⟩ := collectAndForms_altDepth_aux α
      obtain ⟨ihβ1, ihβ2⟩ := collectAndForms_altDepth_aux β
      have hstep : ∀ χ ∈ collectAndForms (Form.and α β),
          1 + χ.altDepth ≤ (Form.and α β).altDepth := by
        intro χ hχ
        rcases List.mem_append.mp hχ with h1 | h2
        · dsimp only [Form.altDepth, Form.altDepthInfo]
          rcases Decidable.em ((Form.altDepthInfo α).2 = .andG) with hg | hg
          · have hb := ihα1 χ h1 hg
            dsimp only [Form.altDepth] at hb
            simp only [hg, beq_self_eq_true, ↓reduceIte]
            exact Nat.le_trans hb (Nat.le_max_left _ _)
          · have hb := ihα2 χ h1
            dsimp only [Form.altDepth] at hb
            have hbeq : ((Form.altDepthInfo α).2 == .andG) = false := beq_eq_false_iff_ne.mpr hg
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            omega
        · dsimp only [Form.altDepth, Form.altDepthInfo]
          rcases Decidable.em ((Form.altDepthInfo β).2 = .andG) with hg | hg
          · have hb := ihβ1 χ h2 hg
            dsimp only [Form.altDepth] at hb
            simp only [hg, beq_self_eq_true, ↓reduceIte]
            exact Nat.le_trans hb (Nat.le_max_right _ _)
          · have hb := ihβ2 χ h2
            dsimp only [Form.altDepth] at hb
            have hbeq : ((Form.altDepthInfo β).2 == .andG) = false := beq_eq_false_iff_ne.mpr hg
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            omega
      exact ⟨fun χ hχ _ => hstep χ hχ, fun χ hχ => by have := hstep χ hχ; omega⟩

/-- Every conjunct in `collectAndForms (Form.and φ ψ)` has `1 + χ.altDepth ≤ (Form.and φ ψ).altDepth`. -/
theorem altDepth_mem_collectAndForms_and {χ φ ψ : Form}
    (h : χ ∈ collectAndForms φ ++ collectAndForms ψ) :
    1 + χ.altDepth ≤ (Form.and φ ψ).altDepth :=
  (collectAndForms_altDepth_aux (Form.and φ ψ)).1 χ h rfl

private theorem collectOrForms_altDepth_aux :
    ∀ φ : Form,
      (∀ χ ∈ collectOrForms φ, (Form.altDepthInfo φ).2 = .orG → 1 + χ.altDepth ≤ φ.altDepth) ∧
      (∀ χ ∈ collectOrForms φ, χ.altDepth ≤ φ.altDepth)
  | .var _ | .bot | .neg _ | .and _ _ | .imp _ _ =>
      ⟨fun _ _ hg => by simp [Form.altDepthInfo] at hg,
       fun χ hχ => by rw [List.mem_singleton.mp hχ]⟩
  | .or α β => by
      obtain ⟨ihα1, ihα2⟩ := collectOrForms_altDepth_aux α
      obtain ⟨ihβ1, ihβ2⟩ := collectOrForms_altDepth_aux β
      have hstep : ∀ χ ∈ collectOrForms (Form.or α β),
          1 + χ.altDepth ≤ (Form.or α β).altDepth := by
        intro χ hχ
        rcases List.mem_append.mp hχ with h1 | h2
        · dsimp only [Form.altDepth, Form.altDepthInfo]
          rcases Decidable.em ((Form.altDepthInfo α).2 = .orG) with hg | hg
          · have hb := ihα1 χ h1 hg
            dsimp only [Form.altDepth] at hb
            simp only [hg, beq_self_eq_true, ↓reduceIte]
            exact Nat.le_trans hb (Nat.le_max_left _ _)
          · have hb := ihα2 χ h1
            dsimp only [Form.altDepth] at hb
            have hbeq : ((Form.altDepthInfo α).2 == .orG) = false := beq_eq_false_iff_ne.mpr hg
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            omega
        · dsimp only [Form.altDepth, Form.altDepthInfo]
          rcases Decidable.em ((Form.altDepthInfo β).2 = .orG) with hg | hg
          · have hb := ihβ1 χ h2 hg
            dsimp only [Form.altDepth] at hb
            simp only [hg, beq_self_eq_true, ↓reduceIte]
            exact Nat.le_trans hb (Nat.le_max_right _ _)
          · have hb := ihβ2 χ h2
            dsimp only [Form.altDepth] at hb
            have hbeq : ((Form.altDepthInfo β).2 == .orG) = false := beq_eq_false_iff_ne.mpr hg
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            omega
      exact ⟨fun χ hχ _ => hstep χ hχ, fun χ hχ => by have := hstep χ hχ; omega⟩

/-- Every disjunct in `collectOrForms (Form.or φ ψ)` has `1 + χ.altDepth ≤ (Form.or φ ψ).altDepth`. -/
theorem altDepth_mem_collectOrForms_or {χ φ ψ : Form}
    (h : χ ∈ collectOrForms φ ++ collectOrForms ψ) :
    1 + χ.altDepth ≤ (Form.or φ ψ).altDepth :=
  (collectOrForms_altDepth_aux (Form.or φ ψ)).1 χ h rfl

/-- Translate `Form` into XOR-free `AC02Formula n`, flattening nested `∧` and `∨` blocks so
alternation depth never increases (`(formToAC02 n φ).depth ≤ φ.altDepth`). -/
def formToAC02 (n : Nat) (φ : Form) : AC02Formula n :=
  match φ with
  | .var v => if hv : v < n then .var ⟨v, hv⟩ else .const false
  | .bot => .const false
  | .neg α => .neg (formToAC02 n α)
  | .and α β =>
      .andList ((collectAndForms α ++ collectAndForms β).attach.map fun ⟨χ, hχ⟩ =>
        have : χ.size < (Form.and α β).size := by
          rcases List.mem_append.mp hχ with h1 | h2
          · have := size_mem_collectAndForms h1; simp only [Form.size]; omega
          · have := size_mem_collectAndForms h2; simp only [Form.size]; omega
        formToAC02 n χ)
  | .or α β =>
      .orList ((collectOrForms α ++ collectOrForms β).attach.map fun ⟨χ, hχ⟩ =>
        have : χ.size < (Form.or α β).size := by
          rcases List.mem_append.mp hχ with h1 | h2
          · have := size_mem_collectOrForms h1; simp only [Form.size]; omega
          · have := size_mem_collectOrForms h2; simp only [Form.size]; omega
        formToAC02 n χ)
  | .imp α β => .orList [.neg (formToAC02 n α), formToAC02 n β]
termination_by φ.size
decreasing_by
  · simp only [Form.size]; omega
  · assumption
  · assumption
  · simp only [Form.size]; omega
  · simp only [Form.size]; omega

private theorem attach_map_formToAC02_and (n : Nat) (α β : Form) :
    ((collectAndForms α ++ collectAndForms β).attach.map fun ⟨χ, _⟩ => formToAC02 n χ) =
      (collectAndForms α ++ collectAndForms β).map (formToAC02 n) :=
  List.attach_map_val

private theorem attach_map_formToAC02_or (n : Nat) (α β : Form) :
    ((collectOrForms α ++ collectOrForms β).attach.map fun ⟨χ, _⟩ => formToAC02 n χ) =
      (collectOrForms α ++ collectOrForms β).map (formToAC02 n) :=
  List.attach_map_val

/-- Unfolding equation for `formToAC02 n (.and α β)`. -/
@[simp] theorem formToAC02_and (n : Nat) (α β : Form) :
    formToAC02 n (.and α β) = .andList ((collectAndForms α ++ collectAndForms β).map (formToAC02 n)) := by
  rw [formToAC02]; exact congrArg AC02Formula.andList (attach_map_formToAC02_and n α β)

/-- Unfolding equation for `formToAC02 n (.or α β)`. -/
@[simp] theorem formToAC02_or (n : Nat) (α β : Form) :
    formToAC02 n (.or α β) = .orList ((collectOrForms α ++ collectOrForms β).map (formToAC02 n)) := by
  rw [formToAC02]; exact congrArg AC02Formula.orList (attach_map_formToAC02_or n α β)

private theorem allNoXor_eq_list_all {n : Nat} :
    ∀ fs : List (AC02Formula n), AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | f :: fs => by simp [AC02Formula.hasNoXor.allNoXor, allNoXor_eq_list_all fs]

private theorem maxDepth_le_of_forall {n d : Nat} :
    ∀ (fs : List (AC02Formula n)), (∀ f ∈ fs, f.depth ≤ d) → AC02Formula.depth.maxDepth fs ≤ d
  | [], _ => Nat.zero_le d
  | f :: fs, h =>
      Nat.max_le.mpr ⟨h f List.mem_cons_self,
        maxDepth_le_of_forall fs (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

private theorem sumSize_map_formToAC02_le (n : Nat) :
    ∀ (xs : List Form),
      (∀ χ ∈ xs, (formToAC02 n χ).size ≤ 2 * χ.size) →
      AC02Formula.size.sumSize (xs.map (formToAC02 n)) ≤ 2 * formListSize xs
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have htl := sumSize_map_formToAC02_le n xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, AC02Formula.size.sumSize, formListSize]
      omega

private theorem formToAC02_metrics (n : Nat) (φ : Form) :
    (formToAC02 n φ).hasNoXor = true ∧
    (formToAC02 n φ).depth ≤ φ.altDepth ∧
    (formToAC02 n φ).size + 1 ≤ 2 * φ.size := by
  match φ with
  | .var v =>
      rw [formToAC02]
      rcases Decidable.em (v < n) with hv | hv
      · rw [dite_eq_left_of_eq_true (eq_true hv)]; exact ⟨rfl, Nat.zero_le _, Nat.le_refl 2⟩
      · rw [dite_eq_right_of_eq_false (eq_false hv)]; exact ⟨rfl, Nat.zero_le _, Nat.le_refl 2⟩
  | .bot => rw [formToAC02]; exact ⟨rfl, Nat.zero_le _, Nat.le_refl 2⟩
  | .neg α =>
      rw [formToAC02]
      obtain ⟨hx, hd, hs⟩ := formToAC02_metrics n α
      exact ⟨hx, hd, by dsimp only [AC02Formula.size, Form.size]; omega⟩
  | .and α β =>
      rw [formToAC02_and]
      have hall : ∀ χ ∈ collectAndForms α ++ collectAndForms β,
          (formToAC02 n χ).hasNoXor = true ∧ (formToAC02 n χ).depth ≤ χ.altDepth ∧
          (formToAC02 n χ).size ≤ 2 * χ.size := fun χ hχ => by
        have hlt : χ.size < (Form.and α β).size := by
          rcases List.mem_append.mp hχ with h1 | h2
          · have := size_mem_collectAndForms h1; simp only [Form.size]; omega
          · have := size_mem_collectAndForms h2; simp only [Form.size]; omega
        obtain ⟨hx, hd, hs⟩ := formToAC02_metrics n χ
        exact ⟨hx, hd, by omega⟩
      have hpos := Form.altDepth_and_pos α β
      have hm : AC02Formula.depth.maxDepth
          ((collectAndForms α ++ collectAndForms β).map (formToAC02 n)) ≤
          (Form.and α β).altDepth - 1 :=
        maxDepth_le_of_forall _ fun f hf => by
          obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hf
          have := (hall χ hχ).2.1; have := altDepth_mem_collectAndForms_and hχ; omega
      have hsum := sumSize_map_formToAC02_le n _ (fun χ hχ => (hall χ hχ).2.2)
      have hcα := formListSize_collectAndForms_le α
      have hcβ := formListSize_collectAndForms_le β
      rw [formListSize_append] at hsum
      refine ⟨?_, by dsimp only [AC02Formula.depth]; omega,
        by dsimp only [AC02Formula.size]; simp only [Form.size]; omega⟩
      dsimp only [AC02Formula.hasNoXor]
      rw [allNoXor_eq_list_all, List.all_map, List.all_eq_true]
      exact fun χ hχ => (hall χ hχ).1
  | .or α β =>
      rw [formToAC02_or]
      have hall : ∀ χ ∈ collectOrForms α ++ collectOrForms β,
          (formToAC02 n χ).hasNoXor = true ∧ (formToAC02 n χ).depth ≤ χ.altDepth ∧
          (formToAC02 n χ).size ≤ 2 * χ.size := fun χ hχ => by
        have hlt : χ.size < (Form.or α β).size := by
          rcases List.mem_append.mp hχ with h1 | h2
          · have := size_mem_collectOrForms h1; simp only [Form.size]; omega
          · have := size_mem_collectOrForms h2; simp only [Form.size]; omega
        obtain ⟨hx, hd, hs⟩ := formToAC02_metrics n χ
        exact ⟨hx, hd, by omega⟩
      have hpos := Form.altDepth_or_pos α β
      have hm : AC02Formula.depth.maxDepth
          ((collectOrForms α ++ collectOrForms β).map (formToAC02 n)) ≤
          (Form.or α β).altDepth - 1 :=
        maxDepth_le_of_forall _ fun f hf => by
          obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hf
          have := (hall χ hχ).2.1; have := altDepth_mem_collectOrForms_or hχ; omega
      have hsum := sumSize_map_formToAC02_le n _ (fun χ hχ => (hall χ hχ).2.2)
      have hcα := formListSize_collectOrForms_le α
      have hcβ := formListSize_collectOrForms_le β
      rw [formListSize_append] at hsum
      refine ⟨?_, by dsimp only [AC02Formula.depth]; omega,
        by dsimp only [AC02Formula.size]; simp only [Form.size]; omega⟩
      dsimp only [AC02Formula.hasNoXor]
      rw [allNoXor_eq_list_all, List.all_map, List.all_eq_true]
      exact fun χ hχ => (hall χ hχ).1
  | .imp α β =>
      rw [formToAC02]
      obtain ⟨hx₁, hd₁, hs₁⟩ := formToAC02_metrics n α
      obtain ⟨hx₂, hd₂, hs₂⟩ := formToAC02_metrics n β
      refine ⟨?_, ?_, by dsimp only [AC02Formula.size, AC02Formula.size.sumSize, Form.size]; omega⟩
      · dsimp only [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]; rw [hx₁, hx₂]; rfl
      · dsimp only [AC02Formula.depth, AC02Formula.depth.maxDepth]
        simp only [Form.altDepth_imp]; omega
termination_by φ.size
decreasing_by
  · simp only [Form.size]; omega
  · exact hlt
  · exact hlt
  · simp only [Form.size]; omega
  · simp only [Form.size]; omega

/-- `formToAC02 n φ` is always XOR-free (`hasNoXor = true`). -/
theorem formToAC02_hasNoXor (n : Nat) (φ : Form) : (formToAC02 n φ).hasNoXor = true :=
  (formToAC02_metrics n φ).1

/-- `formToAC02` never increases alternation depth (`(formToAC02 n φ).depth ≤ φ.altDepth`). -/
theorem formToAC02_depth_le (n : Nat) (φ : Form) : (formToAC02 n φ).depth ≤ φ.altDepth :=
  (formToAC02_metrics n φ).2.1

/-- Linear AST size bound `(formToAC02 n φ).size ≤ 2 * φ.size`. -/
theorem formToAC02_size_le (n : Nat) (φ : Form) : (formToAC02 n φ).size ≤ 2 * φ.size := by
  have h := (formToAC02_metrics n φ).2.2; omega

private theorem evalAnd_eq_list_all {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by simp [AC02Formula.eval.evalAnd, evalAnd_eq_list_all a fs]

private theorem evalOr_eq_list_any {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a)
  | [] => rfl
  | f :: fs => by simp [AC02Formula.eval.evalOr, evalOr_eq_list_any a fs]

private theorem collectAndForms_eval (α : Nat → Bool) :
    ∀ φ : Form, (collectAndForms φ).all (Form.eval α) = φ.eval α
  | .and ψ χ => by
      simp [collectAndForms, List.all_append, collectAndForms_eval α ψ,
        collectAndForms_eval α χ, Form.eval]
  | .var _ | .bot | .neg _ | .or _ _ | .imp _ _ => by simp [collectAndForms]

private theorem collectOrForms_eval (α : Nat → Bool) :
    ∀ φ : Form, (collectOrForms φ).any (Form.eval α) = φ.eval α
  | .or ψ χ => by
      simp [collectOrForms, List.any_append, collectOrForms_eval α ψ,
        collectOrForms_eval α χ, Form.eval]
  | .var _ | .bot | .neg _ | .and _ _ | .imp _ _ => by simp [collectOrForms]

/-- Semantic agreement of `formToAC02 n φ` under assignment `a : Assignment n`. -/
theorem eval_formToAC02 (n : Nat) (a : Assignment n) (φ : Form) :
    (formToAC02 n φ).eval a = φ.eval (fun k => if hk : k < n then a ⟨k, hk⟩ else false) := by
  let α : Nat → Bool := fun k => if hk : k < n then a ⟨k, hk⟩ else false
  match φ with
  | .var v =>
      rw [formToAC02]
      dsimp only [Form.eval, α]
      rcases Decidable.em (v < n) with hv | hv
      · rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv)]; rfl
      · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv)]; rfl
  | .bot => rw [formToAC02]; rfl
  | .neg ψ =>
      rw [formToAC02]
      dsimp only [AC02Formula.eval, Form.eval]
      rw [eval_formToAC02 n a ψ]
  | .and ψ χ =>
      rw [formToAC02_and]
      dsimp only [AC02Formula.eval]
      rw [evalAnd_eq_list_all]
      have hall : ∀ g ∈ collectAndForms ψ ++ collectAndForms χ,
          (formToAC02 n g).eval a = g.eval α := by
        intro g hg
        have hlt : g.size < (Form.and ψ χ).size := by
          rcases List.mem_append.mp hg with h1 | h2
          · have := size_mem_collectAndForms h1; simp only [Form.size]; omega
          · have := size_mem_collectAndForms h2; simp only [Form.size]; omega
        exact eval_formToAC02 n a g
      have hmap : ∀ (xs : List Form),
          (∀ g ∈ xs, (formToAC02 n g).eval a = g.eval α) →
          (xs.map (formToAC02 n)).all (AC02Formula.eval a) = xs.all (Form.eval α) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro h
            simp only [List.map_cons, List.all_cons, h g List.mem_cons_self,
              ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rw [hmap _ hall, List.all_append, collectAndForms_eval α ψ, collectAndForms_eval α χ]; rfl
  | .or ψ χ =>
      rw [formToAC02_or]
      dsimp only [AC02Formula.eval]
      rw [evalOr_eq_list_any]
      have hall : ∀ g ∈ collectOrForms ψ ++ collectOrForms χ,
          (formToAC02 n g).eval a = g.eval α := by
        intro g hg
        have hlt : g.size < (Form.or ψ χ).size := by
          rcases List.mem_append.mp hg with h1 | h2
          · have := size_mem_collectOrForms h1; simp only [Form.size]; omega
          · have := size_mem_collectOrForms h2; simp only [Form.size]; omega
        exact eval_formToAC02 n a g
      have hmap : ∀ (xs : List Form),
          (∀ g ∈ xs, (formToAC02 n g).eval a = g.eval α) →
          (xs.map (formToAC02 n)).any (AC02Formula.eval a) = xs.any (Form.eval α) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro h
            simp only [List.map_cons, List.any_cons, h g List.mem_cons_self,
              ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rw [hmap _ hall, List.any_append, collectOrForms_eval α ψ, collectOrForms_eval α χ]; rfl
  | .imp ψ χ =>
      rw [formToAC02]
      dsimp only [AC02Formula.eval, AC02Formula.eval.evalOr, Form.eval]
      rw [eval_formToAC02 n a ψ, eval_formToAC02 n a χ, Bool.or_false]
termination_by φ.size
decreasing_by
  · simp only [Form.size]; omega
  · exact hlt
  · exact hlt
  · simp only [Form.size]; omega
  · simp only [Form.size]; omega

/-- `formToAC02 n` maps every `litToForm l` (`l : Lit n`) identically to `litToAC02 l`. -/
@[simp] theorem formToAC02_litToForm {n : Nat} (l : Lit n) :
    formToAC02 n (litToForm l) = litToAC02 l := by
  rcases l with ⟨v, (_ | _)⟩
  · simp only [litToForm, litToAC02, Bool.false_eq_true, ↓reduceIte]
    rw [formToAC02, formToAC02, dite_eq_left_of_eq_true (eq_true v.isLt)]
  · simp only [litToForm, litToAC02, ↓reduceIte]
    rw [formToAC02, dite_eq_left_of_eq_true (eq_true v.isLt)]

private theorem collectOrForms_balancedOr_nonOr (xs : List Form) (hne : xs ≠ [])
    (hnon : ∀ x ∈ xs, collectOrForms x = [x]) :
    collectOrForms (balancedOr xs) = xs := by
  match xs with
  | [] => exact absurd rfl hne
  | [φ] => rw [balancedOr]; exact hnon φ List.mem_cons_self
  | φ :: ψ :: rest =>
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      have hneL : all.take mid ≠ [] := by
        have hpos : 0 < (all.take mid).length := by
          simp only [all, mid, List.length_take, List.length_cons]; omega
        intro h; rw [h] at hpos; cases hpos
      have hneR : all.drop mid ≠ [] := by
        have hpos : 0 < (all.drop mid).length := by
          simp only [all, mid, List.length_drop, List.length_cons]; omega
        intro h; rw [h] at hpos; cases hpos
      have htake : ∀ x ∈ all.take mid, collectOrForms x = [x] := fun x hx =>
        hnon x (by change x ∈ all; rw [← List.take_append_drop mid all]; exact List.mem_append_left _ hx)
      have hdrop : ∀ x ∈ all.drop mid, collectOrForms x = [x] := fun x hx =>
        hnon x (by change x ∈ all; rw [← List.take_append_drop mid all]; exact List.mem_append_right _ hx)
      change collectOrForms (balancedOr all) = all
      rw [show balancedOr all = Form.or (balancedOr (all.take mid)) (balancedOr (all.drop mid)) by
        dsimp only [all, mid]; rw [balancedOr]]
      rw [collectOrForms, collectOrForms_balancedOr_nonOr (all.take mid) hneL htake,
        collectOrForms_balancedOr_nonOr (all.drop mid) hneR hdrop, List.take_append_drop]
termination_by xs.length
decreasing_by
  · simp only [all, mid, List.length_take, List.length_cons]; omega
  · simp only [all, mid, List.length_drop, List.length_cons]; omega

/-- For every clause `c : Clause n` with `2 ≤ c.length`, `formToAC02 n (clauseToForm c) = clauseToAC02 c`. -/
theorem formToAC02_clauseToForm {n : Nat} {c : Clause n} (hlen : 2 ≤ c.length) :
    formToAC02 n (clauseToForm c) = clauseToAC02 c := by
  rcases c with _ | ⟨l₁, _ | ⟨l₂, rest⟩⟩
  · dsimp only [List.length_nil] at hlen; omega
  · dsimp only [List.length_cons, List.length_nil] at hlen; omega
  · have hnon : ∀ x ∈ (l₁ :: l₂ :: rest).map litToForm, collectOrForms x = [x] := by
      intro x hx
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      rcases l with ⟨_, (_ | _)⟩ <;> rfl
    have hbal : balancedOr ((l₁ :: l₂ :: rest).map litToForm) =
        Form.or (balancedOr (((l₁ :: l₂ :: rest).map litToForm).take
            (((l₁ :: l₂ :: rest).map litToForm).length / 2)))
          (balancedOr (((l₁ :: l₂ :: rest).map litToForm).drop
            (((l₁ :: l₂ :: rest).map litToForm).length / 2))) := by
      simp only [List.map_cons]
      rw [balancedOr]
    dsimp only [clauseToForm, clauseToAC02]
    rw [hbal, formToAC02_or]
    have hcol : collectOrForms (balancedOr (((l₁ :: l₂ :: rest).map litToForm).take
            (((l₁ :: l₂ :: rest).map litToForm).length / 2))) ++
          collectOrForms (balancedOr (((l₁ :: l₂ :: rest).map litToForm).drop
            (((l₁ :: l₂ :: rest).map litToForm).length / 2))) =
        (l₁ :: l₂ :: rest).map litToForm := by
      rw [← collectOrForms, ← hbal]
      exact collectOrForms_balancedOr_nonOr _ (List.cons_ne_nil _ _) hnon
    rw [hcol, List.map_map]
    exact congrArg AC02Formula.orList (List.map_congr_left fun l _ => formToAC02_litToForm l)

private theorem sumSize_ge_mem {n : Nat} {g : AC02Formula n} :
    ∀ {xs : List (AC02Formula n)}, g ∈ xs → g.size ≤ AC02Formula.size.sumSize xs
  | [], h => by cases h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · dsimp only [AC02Formula.size.sumSize]; omega
      · have := sumSize_ge_mem hm; dsimp only [AC02Formula.size.sumSize]; omega

/-- Translate XOR-free `AC02Formula n` into `Form` using `balancedAnd` and `balancedOr` so
alternation depth never increases (`(ac02ToForm f).altDepth ≤ f.depth`). -/
def ac02ToForm {n : Nat} (f : AC02Formula n) : Form :=
  match f with
  | .var v => .var v.val
  | .const false => .bot
  | .const true => Form.top
  | .neg g => .neg (ac02ToForm g)
  | .andList fs =>
      balancedAnd (fs.attach.map fun ⟨g, hg⟩ =>
        have : g.size < (AC02Formula.andList fs).size := by
          have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
        ac02ToForm g)
  | .orList fs =>
      balancedOr (fs.attach.map fun ⟨g, hg⟩ =>
        have : g.size < (AC02Formula.orList fs).size := by
          have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
        ac02ToForm g)
  | .xorList _ => .bot
termination_by f.size
decreasing_by
  · dsimp only [AC02Formula.size]; omega
  · assumption
  · assumption

/-- Unfolding equation for `ac02ToForm (.andList fs)`. -/
@[simp] theorem ac02ToForm_andList {n : Nat} (fs : List (AC02Formula n)) :
    ac02ToForm (.andList fs) = balancedAnd (fs.map ac02ToForm) := by
  rw [ac02ToForm]; exact congrArg balancedAnd List.attach_map_val

/-- Unfolding equation for `ac02ToForm (.orList fs)`. -/
@[simp] theorem ac02ToForm_orList {n : Nat} (fs : List (AC02Formula n)) :
    ac02ToForm (.orList fs) = balancedOr (fs.map ac02ToForm) := by
  rw [ac02ToForm]; exact congrArg balancedOr List.attach_map_val

private theorem depth_le_maxDepth_of_mem {n : Nat} {g : AC02Formula n} :
    ∀ {fs : List (AC02Formula n)}, g ∈ fs → g.depth ≤ AC02Formula.depth.maxDepth fs
  | [], h => by cases h
  | f :: fs, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (depth_le_maxDepth_of_mem hm) (Nat.le_max_right _ _)

/-- `ac02ToForm` preserves alternation depth (`(ac02ToForm f).altDepth ≤ f.depth`). -/
theorem ac02ToForm_altDepth_le {n : Nat} (f : AC02Formula n) :
    (ac02ToForm f).altDepth ≤ f.depth := by
  match f with
  | .var _ => rw [ac02ToForm]; exact Nat.zero_le _
  | .const false => rw [ac02ToForm]; exact Nat.zero_le _
  | .const true => rw [ac02ToForm]; exact Nat.zero_le _
  | .neg g =>
      rw [ac02ToForm]
      exact ac02ToForm_altDepth_le g
  | .andList fs =>
      rw [ac02ToForm_andList]
      dsimp only [AC02Formula.depth]
      refine altDepth_balancedAnd_le fun φ hφ => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hφ
      have hlt : g.size < (AC02Formula.andList fs).size := by
        have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
      exact Nat.le_trans (ac02ToForm_altDepth_le g) (depth_le_maxDepth_of_mem hg)
  | .orList fs =>
      rw [ac02ToForm_orList]
      dsimp only [AC02Formula.depth]
      refine altDepth_balancedOr_le fun φ hφ => ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hφ
      have hlt : g.size < (AC02Formula.orList fs).size := by
        have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
      exact Nat.le_trans (ac02ToForm_altDepth_le g) (depth_le_maxDepth_of_mem hg)
  | .xorList _ => rw [ac02ToForm]; exact Nat.zero_le _
termination_by f.size
decreasing_by
  · dsimp only [AC02Formula.size]; omega
  · exact hlt
  · exact hlt

private theorem formListSize_map_ac02ToForm_le {n : Nat} :
    ∀ (xs : List (AC02Formula n)),
      (∀ g ∈ xs, (ac02ToForm g).size + 1 ≤ 3 * g.size) →
      formListSize (xs.map ac02ToForm) + xs.length ≤ 3 * AC02Formula.size.sumSize xs
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have htl := formListSize_map_ac02ToForm_le xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, formListSize, List.length_cons, AC02Formula.size.sumSize]; omega

private theorem ac02ToForm_size_aux {n : Nat} (f : AC02Formula n) :
    (ac02ToForm f).size + 1 ≤ 3 * f.size := by
  match f with
  | .var _ => rw [ac02ToForm]; exact Nat.le_succ 2
  | .const false => rw [ac02ToForm]; exact Nat.le_succ 2
  | .const true => rw [ac02ToForm]; exact Nat.le_refl 3
  | .neg g =>
      rw [ac02ToForm]
      have ih := ac02ToForm_size_aux g
      dsimp only [Form.size, AC02Formula.size]; omega
  | .andList fs =>
      rw [ac02ToForm_andList]
      cases fs with
      | nil =>
          rw [List.map_nil, balancedAnd]
          exact Nat.le_refl 3
      | cons g₀ gs =>
          have hne : (g₀ :: gs).map ac02ToForm ≠ [] := List.cons_ne_nil _ _
          have hb := size_balancedAnd_nonempty ((g₀ :: gs).map ac02ToForm) hne
          have hall : ∀ g ∈ g₀ :: gs, (ac02ToForm g).size + 1 ≤ 3 * g.size := by
            intro g hg
            have hlt : g.size < (AC02Formula.andList (g₀ :: gs)).size := by
              have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
            exact ac02ToForm_size_aux g
          have hs := formListSize_map_ac02ToForm_le (g₀ :: gs) hall
          simp only [List.length_map] at hb
          dsimp only [AC02Formula.size]; omega
  | .orList fs =>
      rw [ac02ToForm_orList]
      cases fs with
      | nil =>
          rw [List.map_nil, balancedOr]
          exact Nat.le_succ 2
      | cons g₀ gs =>
          have hne : (g₀ :: gs).map ac02ToForm ≠ [] := List.cons_ne_nil _ _
          have hb := size_balancedOr_nonempty ((g₀ :: gs).map ac02ToForm) hne
          have hall : ∀ g ∈ g₀ :: gs, (ac02ToForm g).size + 1 ≤ 3 * g.size := by
            intro g hg
            have hlt : g.size < (AC02Formula.orList (g₀ :: gs)).size := by
              have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
            exact ac02ToForm_size_aux g
          have hs := formListSize_map_ac02ToForm_le (g₀ :: gs) hall
          simp only [List.length_map] at hb
          dsimp only [AC02Formula.size]; omega
  | .xorList _ => rw [ac02ToForm]; dsimp only [Form.size, AC02Formula.size]; omega
termination_by f.size
decreasing_by
  · dsimp only [AC02Formula.size]; omega
  · exact hlt
  · exact hlt

/-- Linear AST size bound `(ac02ToForm f).size ≤ 3 * f.size`. -/
theorem ac02ToForm_size_le {n : Nat} (f : AC02Formula n) : (ac02ToForm f).size ≤ 3 * f.size := by
  have h := ac02ToForm_size_aux f; omega

/-- On XOR-free formulas, `ac02ToForm` agrees identically with `AC02Formula.eval`. -/
theorem eval_ac02ToForm {n : Nat} (α : Nat → Bool) (f : AC02Formula n)
    (hno : f.hasNoXor = true) :
    (ac02ToForm f).eval α = f.eval (fun i => α i.val) := by
  match f with
  | .var v => rw [ac02ToForm]; rfl
  | .const false => rw [ac02ToForm]; rfl
  | .const true => rw [ac02ToForm]; rfl
  | .neg g =>
      rw [ac02ToForm]
      dsimp only [Form.eval, AC02Formula.eval]
      rw [eval_ac02ToForm α g hno]
  | .andList fs =>
      rw [ac02ToForm_andList, eval_balancedAnd]
      dsimp only [AC02Formula.eval]
      rw [evalAnd_eq_list_all]
      dsimp only [AC02Formula.hasNoXor] at hno
      rw [allNoXor_eq_list_all] at hno
      have hall : ∀ g ∈ fs, (ac02ToForm g).eval α = g.eval (fun i => α i.val) := by
        intro g hg
        have hlt : g.size < (AC02Formula.andList fs).size := by
          have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
        exact eval_ac02ToForm α g (List.all_eq_true.mp hno g hg)
      have hmap : ∀ (xs : List (AC02Formula n)),
          (∀ g ∈ xs, (ac02ToForm g).eval α = g.eval (fun i => α i.val)) →
          (xs.map ac02ToForm).all (Form.eval α) = xs.all (AC02Formula.eval (fun i => α i.val)) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro h
            simp only [List.map_cons, List.all_cons, h g List.mem_cons_self,
              ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      exact hmap fs hall
  | .orList fs =>
      rw [ac02ToForm_orList, eval_balancedOr]
      dsimp only [AC02Formula.eval]
      rw [evalOr_eq_list_any]
      dsimp only [AC02Formula.hasNoXor] at hno
      rw [allNoXor_eq_list_all] at hno
      have hall : ∀ g ∈ fs, (ac02ToForm g).eval α = g.eval (fun i => α i.val) := by
        intro g hg
        have hlt : g.size < (AC02Formula.orList fs).size := by
          have := sumSize_ge_mem hg; dsimp only [AC02Formula.size]; omega
        exact eval_ac02ToForm α g (List.all_eq_true.mp hno g hg)
      have hmap : ∀ (xs : List (AC02Formula n)),
          (∀ g ∈ xs, (ac02ToForm g).eval α = g.eval (fun i => α i.val)) →
          (xs.map ac02ToForm).any (Form.eval α) = xs.any (AC02Formula.eval (fun i => α i.val)) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro h
            simp only [List.map_cons, List.any_cons, h g List.mem_cons_self,
              ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      exact hmap fs hall
  | .xorList _ => cases hno
termination_by f.size
decreasing_by
  · dsimp only [AC02Formula.size]; omega
  · exact hlt
  · exact hlt

/-! ### Bundled `WinSubtree` & Logarithmic Balanced-Tree Query Subroutines -/

/-- Bundled `Type`-valued winning `ProverTree` from `τ` certified within round budget `r`,
alternation depth `d`, and formula AST size `S`. -/
structure WinSubtree (d S r : Nat) (τ : LiarState) where
  tree : ProverTree
  wins : tree.WinsFrom τ
  rounds_le : tree.rounds ≤ r
  queries_ok : tree.AllQueries (DepthBoundedQuery d S)

/-- Immediate-lie leaf packaged as a `WinSubtree`. -/
def WinSubtree.done {d S r : Nat} {τ : LiarState} (h : IsImmediateLie τ) :
    WinSubtree d S r τ where
  tree := .leaf
  wins := h
  rounds_le := Nat.zero_le r
  queries_ok := trivial

/-- Monotone widening of `(d, S, r)` budgets on a `WinSubtree`. -/
def WinSubtree.widen {d₁ d₂ S₁ S₂ r₁ r₂ : Nat} {τ : LiarState}
    (hd : d₁ ≤ d₂) (hS : S₁ ≤ S₂) (hr : r₁ ≤ r₂) (w : WinSubtree d₁ S₁ r₁ τ) :
    WinSubtree d₂ S₂ r₂ τ where
  tree := w.tree
  wins := w.wins
  rounds_le := Nat.le_trans w.rounds_le hr
  queries_ok := by
    have hq := w.queries_ok
    generalize w.tree = T at hq
    induction T with
    | leaf => trivial
    | query θ t₀ t₁ ih₀ ih₁ =>
        exact ⟨⟨Nat.le_trans hq.1.1 hd, Nat.le_trans hq.1.2 hS⟩, ih₀ hq.2.1, ih₁ hq.2.2⟩

/-- Single query combinator combining `false` and `true` continuation `WinSubtree`s. -/
def WinSubtree.ask {d S r : Nat} {τ : LiarState} (θ : Form)
    (hθ : DepthBoundedQuery d S θ)
    (onFalse : WinSubtree d S r ((θ, false) :: τ))
    (onTrue : WinSubtree d S r ((θ, true) :: τ)) :
    WinSubtree d S (r + 1) τ where
  tree := .query θ onFalse.tree onTrue.tree
  wins := ⟨onFalse.wins, onTrue.wins⟩
  rounds_le := by
    have h₀ := onFalse.rounds_le
    have h₁ := onTrue.rounds_le
    simp only [ProverTree.rounds]; omega
  queries_ok := ⟨hθ, onFalse.queries_ok, onTrue.queries_ok⟩

private theorem balancedAnd_sub_bounds {d S : Nat} {xs : List Form}
    (hd : (balancedAnd xs).altDepth ≤ d) (hS : (balancedAnd xs).size ≤ S)
    (φ ψ : Form) (rest : List Form) (heq : xs = φ :: ψ :: rest) :
    DepthBoundedQuery d S (balancedAnd ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2))) ∧
    DepthBoundedQuery d S (balancedAnd ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2))) := by
  subst heq
  rw [balancedAnd] at hd hS
  refine ⟨⟨Nat.le_trans (Form.altDepth_left_le_and _ _) hd,
    by dsimp only [Form.size] at hS; omega⟩,
    ⟨Nat.le_trans (Form.altDepth_right_le_and _ _) hd,
    by dsimp only [Form.size] at hS; omega⟩⟩

private theorem balancedOr_sub_bounds {d S : Nat} {xs : List Form}
    (hd : (balancedOr xs).altDepth ≤ d) (hS : (balancedOr xs).size ≤ S)
    (φ ψ : Form) (rest : List Form) (heq : xs = φ :: ψ :: rest) :
    DepthBoundedQuery d S (balancedOr ((φ :: ψ :: rest).take ((φ :: ψ :: rest).length / 2))) ∧
    DepthBoundedQuery d S (balancedOr ((φ :: ψ :: rest).drop ((φ :: ψ :: rest).length / 2))) := by
  subst heq
  rw [balancedOr] at hd hS
  refine ⟨⟨Nat.le_trans (Form.altDepth_left_le_or _ _) hd,
    by dsimp only [Form.size] at hS; omega⟩,
    ⟨Nat.le_trans (Form.altDepth_right_le_or _ _) hd,
    by dsimp only [Form.size] at hS; omega⟩⟩

private theorem list_getElem_idx_eq {α : Type} (l : List α) {i j : Nat}
    (h : i = j) (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- **Gadget A1 (`andTrueExtract`):** given `(balancedAnd xs, true) ∈ τ` and `i < xs.length`,
extracts `(xs[i], true)` in at most `ceilLog2 xs.length` queries. -/
def andTrueExtract {d S r : Nat} (xs : List Form) (i : Nat) (hi : i < xs.length)
    (τ : LiarState) (ht : (balancedAnd xs, true) ∈ τ)
    (hdb : DepthBoundedQuery d S (balancedAnd xs))
    (cont : (τ' : LiarState) → (∀ p ∈ τ, p ∈ τ') → (xs[i], true) ∈ τ' → WinSubtree d S r τ') :
    WinSubtree d S (ceilLog2 xs.length + r) τ :=
  match xs, hi, ht, hdb, cont with
  | [φ], hi, ht, _, cont => by
      have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi0
      rw [balancedAnd] at ht
      simpa [ceilLog2] using cont τ (fun _ hp => hp) ht
  | φ :: ψ :: rest, hi, ht, hdb, cont => by
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      have hsub := balancedAnd_sub_bounds hdb.1 hdb.2 φ ψ rest rfl
      have hbt : (Form.and (balancedAnd (all.take mid)) (balancedAnd (all.drop mid)), true) ∈ τ := by
        rwa [balancedAnd] at ht
      match Nat.decLt i mid with
      | isTrue hlt =>
        have hiL : i < (all.take mid).length := by
          simp only [all, mid, List.length_take, List.length_cons] at hlt hi ⊢; omega
        let leftHalf := all.take mid
        have heq_elem : leftHalf[i] = all[i] := List.getElem_take
        have hrec : ∀ τ_t : LiarState,
            (balancedAnd leftHalf, true) ∈ τ_t →
            (∀ p ∈ τ, p ∈ τ_t) →
            WinSubtree d S (ceilLog2 leftHalf.length + r) τ_t := fun τ_t htL hinc =>
          andTrueExtract leftHalf i hiL τ_t htL hsub.1 fun τ' hinc' hm =>
            cont τ' (fun p hp => hinc' p (hinc p hp)) (heq_elem ▸ hm)
        have hlog : ceilLog2 leftHalf.length + r + 1 ≤ ceilLog2 all.length + r := by
          have hlenL : leftHalf.length ≤ (rest.length + 3) / 2 := by
            simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
          have hm := ceilLog2_mono _ _ hlenL
          change ceilLog2 leftHalf.length + r + 1 ≤ ceilLog2 (rest.length + 2) + r
          rw [ceilLog2]; omega
        exact (WinSubtree.ask (balancedAnd leftHalf) hsub.1
          (WinSubtree.done (.andTrueLeft _ _ (List.mem_cons_of_mem _ hbt) List.mem_cons_self))
          (hrec _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))).widen
          (Nat.le_refl d) (Nat.le_refl S) hlog
      | isFalse hge =>
        have hiR : i - mid < (all.drop mid).length := by
          simp only [all, mid, List.length_drop, List.length_cons] at hge hi ⊢; omega
        let rightHalf := all.drop mid
        have heq_elem : rightHalf[i - mid] = all[i] := by
          dsimp only [rightHalf]; rw [List.getElem_drop]; exact list_getElem_idx_eq all (by omega) _ _
        have hrec : ∀ τ_t : LiarState,
            (balancedAnd rightHalf, true) ∈ τ_t →
            (∀ p ∈ τ, p ∈ τ_t) →
            WinSubtree d S (ceilLog2 rightHalf.length + r) τ_t := fun τ_t htR hinc =>
          andTrueExtract rightHalf (i - mid) hiR τ_t htR hsub.2 fun τ' hinc' hm =>
            cont τ' (fun p hp => hinc' p (hinc p hp)) (heq_elem ▸ hm)
        have hlog : ceilLog2 rightHalf.length + r + 1 ≤ ceilLog2 all.length + r := by
          have hlenR : rightHalf.length = (rest.length + 3) / 2 := by
            simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega
          change ceilLog2 rightHalf.length + r + 1 ≤ ceilLog2 (rest.length + 2) + r
          rw [ceilLog2, hlenR]; omega
        exact (WinSubtree.ask (balancedAnd rightHalf) hsub.2
          (WinSubtree.done (.andTrueRight _ _ (List.mem_cons_of_mem _ hbt) List.mem_cons_self))
          (hrec _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))).widen
          (Nat.le_refl d) (Nat.le_refl S) hlog
termination_by xs.length
decreasing_by
  · simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
  · simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega

/-- **Gadget O1 (`orFalseExtract`):** given `(balancedOr xs, false) ∈ τ` and `i < xs.length`,
extracts `(xs[i], false)` in at most `ceilLog2 xs.length` queries. -/
def orFalseExtract {d S r : Nat} (xs : List Form) (i : Nat) (hi : i < xs.length)
    (τ : LiarState) (hf : (balancedOr xs, false) ∈ τ)
    (hdb : DepthBoundedQuery d S (balancedOr xs))
    (cont : (τ' : LiarState) → (∀ p ∈ τ, p ∈ τ') → (xs[i], false) ∈ τ' → WinSubtree d S r τ') :
    WinSubtree d S (ceilLog2 xs.length + r) τ :=
  match xs, hi, hf, hdb, cont with
  | [φ], hi, hf, _, cont => by
      have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst hi0
      rw [balancedOr] at hf
      simpa [ceilLog2] using cont τ (fun _ hp => hp) hf
  | φ :: ψ :: rest, hi, hf, hdb, cont => by
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      have hsub := balancedOr_sub_bounds hdb.1 hdb.2 φ ψ rest rfl
      have hbf : (Form.or (balancedOr (all.take mid)) (balancedOr (all.drop mid)), false) ∈ τ := by
        rwa [balancedOr] at hf
      match Nat.decLt i mid with
      | isTrue hlt =>
        have hiL : i < (all.take mid).length := by
          simp only [all, mid, List.length_take, List.length_cons] at hlt hi ⊢; omega
        let leftHalf := all.take mid
        have heq_elem : leftHalf[i] = all[i] := List.getElem_take
        have hrec : ∀ τ_f : LiarState,
            (balancedOr leftHalf, false) ∈ τ_f →
            (∀ p ∈ τ, p ∈ τ_f) →
            WinSubtree d S (ceilLog2 leftHalf.length + r) τ_f := fun τ_f hfL hinc =>
          orFalseExtract leftHalf i hiL τ_f hfL hsub.1 fun τ' hinc' hm =>
            cont τ' (fun p hp => hinc' p (hinc p hp)) (heq_elem ▸ hm)
        have hlog : ceilLog2 leftHalf.length + r + 1 ≤ ceilLog2 all.length + r := by
          have hlenL : leftHalf.length ≤ (rest.length + 3) / 2 := by
            simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
          have hm := ceilLog2_mono _ _ hlenL
          change ceilLog2 leftHalf.length + r + 1 ≤ ceilLog2 (rest.length + 2) + r
          rw [ceilLog2]; omega
        exact (WinSubtree.ask (balancedOr leftHalf) hsub.1
          (hrec _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))
          (WinSubtree.done (.orFalseLeft _ _ (List.mem_cons_of_mem _ hbf) List.mem_cons_self))).widen
          (Nat.le_refl d) (Nat.le_refl S) hlog
      | isFalse hge =>
        have hiR : i - mid < (all.drop mid).length := by
          simp only [all, mid, List.length_drop, List.length_cons] at hge hi ⊢; omega
        let rightHalf := all.drop mid
        have heq_elem : rightHalf[i - mid] = all[i] := by
          dsimp only [rightHalf]; rw [List.getElem_drop]; exact list_getElem_idx_eq all (by omega) _ _
        have hrec : ∀ τ_f : LiarState,
            (balancedOr rightHalf, false) ∈ τ_f →
            (∀ p ∈ τ, p ∈ τ_f) →
            WinSubtree d S (ceilLog2 rightHalf.length + r) τ_f := fun τ_f hfR hinc =>
          orFalseExtract rightHalf (i - mid) hiR τ_f hfR hsub.2 fun τ' hinc' hm =>
            cont τ' (fun p hp => hinc' p (hinc p hp)) (heq_elem ▸ hm)
        have hlog : ceilLog2 rightHalf.length + r + 1 ≤ ceilLog2 all.length + r := by
          have hlenR : rightHalf.length = (rest.length + 3) / 2 := by
            simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega
          change ceilLog2 rightHalf.length + r + 1 ≤ ceilLog2 (rest.length + 2) + r
          rw [ceilLog2, hlenR]; omega
        exact (WinSubtree.ask (balancedOr rightHalf) hsub.2
          (hrec _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))
          (WinSubtree.done (.orFalseRight _ _ (List.mem_cons_of_mem _ hbf) List.mem_cons_self))).widen
          (Nat.le_refl d) (Nat.le_refl S) hlog
termination_by xs.length
decreasing_by
  · simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
  · simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega

/-- **Gadget A2 (`andFalseFind`):** given `(balancedAnd xs, false) ∈ τ` (`1 ≤ S`), locates the
first index `j < xs.length` with `(xs[j], false)` in at most `2 * ceilLog2 xs.length + 1` queries,
together with a continuation gadget extracting `(xs[i], true)` for any `i < j` in at most
`ceilLog2 xs.length` queries. -/
def andFalseFind {d S r : Nat} (xs : List Form) (hS1 : 1 ≤ S)
    (τ : LiarState) (hf : (balancedAnd xs, false) ∈ τ)
    (hdb : DepthBoundedQuery d S (balancedAnd xs))
    (cont : (j : Nat) → (hj : j < xs.length) → (τ' : LiarState) →
      (∀ p ∈ τ, p ∈ τ') → (xs[j], false) ∈ τ' →
      (∀ {r₀ : Nat} (i : Nat) (hi : i < j) (τ'' : LiarState),
        (∀ p ∈ τ', p ∈ τ'') →
        ((τ₃ : LiarState) → (∀ p ∈ τ'', p ∈ τ₃) → (xs[i]'(Nat.lt_trans hi hj), true) ∈ τ₃ →
          WinSubtree d S r₀ τ₃) →
        WinSubtree d S (ceilLog2 xs.length + r₀) τ'') →
      WinSubtree d S r τ') :
    WinSubtree d S (2 * ceilLog2 xs.length + 1 + r) τ :=
  match xs, hf, hdb, cont with
  | [], hf, _, _ => by
      rw [balancedAnd] at hf
      have hbot : DepthBoundedQuery d S .bot := ⟨Nat.zero_le d, hS1⟩
      refine (WinSubtree.ask (r := 0) .bot hbot
        (WinSubtree.done (.negSame .bot false (List.mem_cons_of_mem _ hf) List.mem_cons_self))
        (WinSubtree.done (.botTrue List.mem_cons_self))).widen
        (Nat.le_refl d) (Nat.le_refl S) (by rw [List.length_nil, ceilLog2]; omega)
  | [φ], hf, _, cont => by
      rw [balancedAnd] at hf
      exact (cont 0 Nat.zero_lt_one τ (fun _ hp => hp) hf
        (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).widen
        (Nat.le_refl d) (Nat.le_refl S) (by rw [List.length_singleton, ceilLog2]; omega)
  | φ :: ψ :: rest, hf, hdb, cont => by
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      let leftHalf := all.take mid
      let rightHalf := all.drop mid
      have hsub := balancedAnd_sub_bounds hdb.1 hdb.2 φ ψ rest rfl
      have hbf : (Form.and (balancedAnd leftHalf) (balancedAnd rightHalf), false) ∈ τ := by
        dsimp only [leftHalf, rightHalf]; rwa [balancedAnd] at hf
      have hlenL : leftHalf.length ≤ (rest.length + 3) / 2 := by
        simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
      have hlenR : rightHalf.length = (rest.length + 3) / 2 := by
        simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega
      have hleAllL : ceilLog2 leftHalf.length ≤ ceilLog2 (φ :: ψ :: rest).length :=
        ceilLog2_mono _ _
          (Nat.le_trans (List.length_take_le mid all) (Nat.div_le_self (φ :: ψ :: rest).length 2))
      have hleAllR : ceilLog2 rightHalf.length ≤ ceilLog2 (φ :: ψ :: rest).length :=
        ceilLog2_mono _ _ (by simp only [rightHalf, all, List.length_drop, List.length_cons]; omega)
      have hlogL : 2 * ceilLog2 leftHalf.length + 1 + r ≤
          2 * ceilLog2 ((rest.length + 3) / 2) + 1 + r := by
        have hm := ceilLog2_mono _ _ hlenL; omega
      have hleft : ∀ τ₀ : LiarState, (balancedAnd leftHalf, false) ∈ τ₀ →
          (∀ p ∈ τ, p ∈ τ₀) →
          WinSubtree d S (2 * ceilLog2 ((rest.length + 3) / 2) + 2 + r) τ₀ := fun τ₀ hfL hinc =>
        (andFalseFind leftHalf hS1 τ₀ hfL hsub.1 fun j hj τ' hinc' hm epL =>
          have hjAll : j < all.length := by
            simp only [leftHalf, all, mid, List.length_take, List.length_cons] at hj ⊢; omega
          have heq : leftHalf[j] = all[j] := List.getElem_take
          cont j hjAll τ' (fun p hp => hinc' p (hinc p hp)) (heq ▸ hm)
            fun {r₀} i hi τ'' hinc'' k =>
              have hiEq : leftHalf[i]'(Nat.lt_trans hi hj) = all[i]'(Nat.lt_trans hi hjAll) :=
                List.getElem_take
              (epL i hi τ'' hinc'' fun τ₃ hinc₃ hm₃ => k τ₃ hinc₃ (hiEq ▸ hm₃)).widen
                (Nat.le_refl d) (Nat.le_refl S) (by omega)).widen
          (Nat.le_refl d) (Nat.le_refl S) (by omega)
      have hright : ∀ τ₁ : LiarState, (balancedAnd leftHalf, true) ∈ τ₁ →
          (∀ p ∈ τ, p ∈ τ₁) →
          WinSubtree d S (2 * ceilLog2 ((rest.length + 3) / 2) + 2 + r) τ₁ := fun τ₁ htL hinc =>
        (WinSubtree.ask (balancedAnd rightHalf) hsub.2
          ((andFalseFind rightHalf hS1 _ List.mem_cons_self hsub.2 fun j hj τ' hinc' hm epR =>
            have hjAll : mid + j < all.length := by
              simp only [rightHalf, all, mid, List.length_drop, List.length_cons] at hj ⊢; omega
            have heq : rightHalf[j] = all[mid + j] := List.getElem_drop
            cont (mid + j) hjAll τ' (fun p hp => hinc' p (List.mem_cons_of_mem _ (hinc p hp)))
              (heq ▸ hm) fun {r₀} i hi τ'' hinc'' k =>
                match Nat.decLt i mid with
                | isTrue hlt =>
                  have hiL : i < leftHalf.length := by
                    simp only [leftHalf, all, mid, List.length_take, List.length_cons] at hlt ⊢
                    omega
                  have hiEq : leftHalf[i] = all[i]'(Nat.lt_trans hi hjAll) := List.getElem_take
                  have htL'' : (balancedAnd leftHalf, true) ∈ τ'' :=
                    hinc'' _ (hinc' _ (List.mem_cons_of_mem _ htL))
                  (andTrueExtract leftHalf i hiL τ'' htL'' hsub.1 fun τ₃ hinc₃ hm₃ =>
                    k τ₃ hinc₃ (hiEq ▸ hm₃)).widen
                    (Nat.le_refl d) (Nat.le_refl S) (by omega)
                | isFalse hge =>
                  have hiR : i - mid < j := by omega
                  have hiEq : rightHalf[i - mid]'(Nat.lt_trans hiR hj) =
                      all[i]'(Nat.lt_trans hi hjAll) := by
                    dsimp only [rightHalf]; rw [List.getElem_drop]; exact list_getElem_idx_eq all (by omega) _ _
                  (epR (i - mid) hiR τ'' hinc'' fun τ₃ hinc₃ hm₃ =>
                    k τ₃ hinc₃ (hiEq ▸ hm₃)).widen
                    (Nat.le_refl d) (Nat.le_refl S) (by omega)).widen
            (Nat.le_refl d) (Nat.le_refl S) (by rw [hlenR]))
          (WinSubtree.done (.andFalse _ _
            (List.mem_cons_of_mem _ (hinc _ hbf)) (List.mem_cons_of_mem _ htL) List.mem_cons_self))).widen
          (Nat.le_refl d) (Nat.le_refl S) (by omega)
      have htot : 2 * ceilLog2 ((rest.length + 3) / 2) + 2 + r + 1 =
          2 * ceilLog2 all.length + 1 + r := by
        change _ = 2 * ceilLog2 (rest.length + 2) + 1 + r
        rw [ceilLog2]; omega
      exact (WinSubtree.ask (balancedAnd leftHalf) hsub.1
        (hleft _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))
        (hright _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))).widen
        (Nat.le_refl d) (Nat.le_refl S) (Nat.le_of_eq htot)
termination_by xs.length
decreasing_by
  · simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
  · simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega

/-- **Gadget O2 (`orTrueFind`):** given `(balancedOr xs, true) ∈ τ`, locates some `j < xs.length`
with `(xs[j], true)` in at most `2 * ceilLog2 xs.length` queries (`0` rounds if `xs = []`). -/
def orTrueFind {d S r : Nat} (xs : List Form)
    (τ : LiarState) (ht : (balancedOr xs, true) ∈ τ)
    (hdb : DepthBoundedQuery d S (balancedOr xs))
    (cont : (j : Nat) → (hj : j < xs.length) → (τ' : LiarState) →
      (∀ p ∈ τ, p ∈ τ') → (xs[j], true) ∈ τ' → WinSubtree d S r τ') :
    WinSubtree d S (2 * ceilLog2 xs.length + r) τ :=
  match xs, ht, hdb, cont with
  | [], ht, _, _ => by
      rw [balancedOr] at ht
      exact WinSubtree.done (.botTrue ht)
  | [φ], ht, _, cont => by
      rw [balancedOr] at ht
      simpa [ceilLog2] using cont 0 Nat.zero_lt_one τ (fun _ hp => hp) ht
  | φ :: ψ :: rest, ht, hdb, cont => by
      let all := φ :: ψ :: rest
      let mid := all.length / 2
      let leftHalf := all.take mid
      let rightHalf := all.drop mid
      have hsub := balancedOr_sub_bounds hdb.1 hdb.2 φ ψ rest rfl
      have hbt : (Form.or (balancedOr leftHalf) (balancedOr rightHalf), true) ∈ τ := by
        dsimp only [leftHalf, rightHalf]; rwa [balancedOr] at ht
      have hlenL : leftHalf.length ≤ (rest.length + 3) / 2 := by
        simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
      have hlenR : rightHalf.length = (rest.length + 3) / 2 := by
        simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega
      have hlogL : 2 * ceilLog2 leftHalf.length + r ≤
          2 * ceilLog2 ((rest.length + 3) / 2) + r := by
        have hm := ceilLog2_mono _ _ hlenL; omega
      have htrueL : ∀ τ₁ : LiarState, (balancedOr leftHalf, true) ∈ τ₁ →
          (∀ p ∈ τ, p ∈ τ₁) →
          WinSubtree d S (2 * ceilLog2 ((rest.length + 3) / 2) + 1 + r) τ₁ := fun τ₁ htL hinc =>
        (orTrueFind leftHalf τ₁ htL hsub.1 fun j hj τ' hinc' hm =>
          have hjAll : j < all.length := by
            simp only [leftHalf, all, mid, List.length_take, List.length_cons] at hj ⊢; omega
          have heq : leftHalf[j] = all[j] := List.getElem_take
          cont j hjAll τ' (fun p hp => hinc' p (hinc p hp)) (heq ▸ hm)).widen
          (Nat.le_refl d) (Nat.le_refl S) (by omega)
      have hfalseL : ∀ τ₀ : LiarState, (balancedOr leftHalf, false) ∈ τ₀ →
          (∀ p ∈ τ, p ∈ τ₀) →
          WinSubtree d S (2 * ceilLog2 ((rest.length + 3) / 2) + 1 + r) τ₀ := fun τ₀ hfL hinc =>
        (WinSubtree.ask (balancedOr rightHalf) hsub.2
          (WinSubtree.done (.orTrue _ _
            (List.mem_cons_of_mem _ (hinc _ hbt)) (List.mem_cons_of_mem _ hfL) List.mem_cons_self))
          ((orTrueFind rightHalf _ List.mem_cons_self hsub.2 fun j hj τ' hinc' hm =>
            have hjAll : mid + j < all.length := by
              simp only [rightHalf, all, mid, List.length_drop, List.length_cons] at hj ⊢; omega
            have heq : rightHalf[j] = all[mid + j] := List.getElem_drop
            cont (mid + j) hjAll τ' (fun p hp => hinc' p (List.mem_cons_of_mem _ (hinc p hp)))
              (heq ▸ hm)).widen (Nat.le_refl d) (Nat.le_refl S) (by rw [hlenR]))).widen
          (Nat.le_refl d) (Nat.le_refl S) (by omega)
      have htot : 2 * ceilLog2 ((rest.length + 3) / 2) + 1 + r + 1 =
          2 * ceilLog2 all.length + r := by
        change _ = 2 * ceilLog2 (rest.length + 2) + r
        rw [ceilLog2]; omega
      exact (WinSubtree.ask (balancedOr leftHalf) hsub.1
        (hfalseL _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))
        (htrueL _ List.mem_cons_self (fun p hp => List.mem_cons_of_mem _ hp))).widen
        (Nat.le_refl d) (Nat.le_refl S) (Nat.le_of_eq htot)
termination_by xs.length
decreasing_by
  · simp only [leftHalf, all, mid, List.length_take, List.length_cons]; omega
  · simp only [rightHalf, all, mid, List.length_drop, List.length_cons]; omega

/-! ## Section 2: Theorem 2A — Game → Proof Compiler (`TreeLK0`, `FDeriv`, & `AC0FregeRefutation`) -/

/-- Tree-like propositional Gentzen sequent calculus `TreeLK0 Γ Δ` over `Form`. -/
inductive TreeLK0 : List Form → List Form → Type where
  | ax (φ : Form) : TreeLK0 [φ] [φ]
  | botL : TreeLK0 [.bot] []
  | struct {Γ Δ : List Form} (Γ' Δ' : List Form)
      (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ')
      (sub : TreeLK0 Γ Δ) : TreeLK0 Γ' Δ'
  | cut {Γ Δ : List Form} (θ : Form)
      (onFalse : TreeLK0 Γ (θ :: Δ)) (onTrue : TreeLK0 (θ :: Γ) Δ) : TreeLK0 Γ Δ
  | negL {Γ Δ : List Form} (α : Form) (sub : TreeLK0 Γ (α :: Δ)) : TreeLK0 (.neg α :: Γ) Δ
  | negR {Γ Δ : List Form} (α : Form) (sub : TreeLK0 (α :: Γ) Δ) : TreeLK0 Γ (.neg α :: Δ)
  | andL1 {Γ Δ : List Form} (α β : Form) (sub : TreeLK0 (α :: Γ) Δ) :
      TreeLK0 (.and α β :: Γ) Δ
  | andL2 {Γ Δ : List Form} (α β : Form) (sub : TreeLK0 (β :: Γ) Δ) :
      TreeLK0 (.and α β :: Γ) Δ
  | andR {Γ Δ : List Form} (α β : Form)
      (s₁ : TreeLK0 Γ (α :: Δ)) (s₂ : TreeLK0 Γ (β :: Δ)) : TreeLK0 Γ (.and α β :: Δ)
  | orL {Γ Δ : List Form} (α β : Form)
      (s₁ : TreeLK0 (α :: Γ) Δ) (s₂ : TreeLK0 (β :: Γ) Δ) : TreeLK0 (.or α β :: Γ) Δ
  | orR1 {Γ Δ : List Form} (α β : Form) (sub : TreeLK0 Γ (α :: Δ)) :
      TreeLK0 Γ (.or α β :: Δ)
  | orR2 {Γ Δ : List Form} (α β : Form) (sub : TreeLK0 Γ (β :: Δ)) :
      TreeLK0 Γ (.or α β :: Δ)
  | impL {Γ Δ : List Form} (α β : Form)
      (s₁ : TreeLK0 Γ (α :: Δ)) (s₂ : TreeLK0 (β :: Γ) Δ) : TreeLK0 (.imp α β :: Γ) Δ
  | impR {Γ Δ : List Form} (α β : Form) (sub : TreeLK0 (α :: Γ) (β :: Δ)) :
      TreeLK0 Γ (.imp α β :: Δ)

/-- Total inference-rule node count of a `TreeLK0` derivation tree. -/
def TreeLK0.nodes : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL => 1
  | _, _, .struct _ _ _ _ s
  | _, _, .negL _ s | _, _, .negR _ s
  | _, _, .andL1 _ _ s | _, _, .andL2 _ _ s
  | _, _, .orR1 _ _ s | _, _, .orR2 _ _ s
  | _, _, .impR _ _ s => 1 + s.nodes
  | _, _, .cut _ s₁ s₂
  | _, _, .andR _ _ s₁ s₂
  | _, _, .orL _ _ s₁ s₂
  | _, _, .impL _ _ s₁ s₂ => 1 + s₁.nodes + s₂.nodes

/-- Axiom leaf count of a `TreeLK0` derivation tree. -/
def TreeLK0.leaves : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax _ | _, _, .botL => 1
  | _, _, .struct _ _ _ _ s
  | _, _, .negL _ s | _, _, .negR _ s
  | _, _, .andL1 _ _ s | _, _, .andL2 _ _ s
  | _, _, .orR1 _ _ s | _, _, .orR2 _ _ s
  | _, _, .impR _ _ s => s.leaves
  | _, _, .cut _ s₁ s₂
  | _, _, .andR _ _ s₁ s₂
  | _, _, .orL _ _ s₁ s₂
  | _, _, .impL _ _ s₁ s₂ => s₁.leaves + s₂.leaves

/-- Active formula symbol size of a `TreeLK0` derivation (sum of AST sizes of principal and cut
formulas across all inference nodes, analogous to `FDeriv.treeSize`). -/
def TreeLK0.activeFormSize : {Γ Δ : List Form} → TreeLK0 Γ Δ → Nat
  | _, _, .ax φ => φ.size
  | _, _, .botL => 1
  | _, _, .struct _ _ _ _ s => 1 + s.activeFormSize
  | _, _, .cut θ s₁ s₂ => θ.size + s₁.activeFormSize + s₂.activeFormSize
  | _, _, .negL α s | _, _, .negR α s => (Form.neg α).size + s.activeFormSize
  | _, _, .andL1 α β s | _, _, .andL2 α β s => (Form.and α β).size + s.activeFormSize
  | _, _, .andR α β s₁ s₂ => (Form.and α β).size + s₁.activeFormSize + s₂.activeFormSize
  | _, _, .orL α β s₁ s₂ => (Form.or α β).size + s₁.activeFormSize + s₂.activeFormSize
  | _, _, .orR1 α β s | _, _, .orR2 α β s => (Form.or α β).size + s.activeFormSize
  | _, _, .impL α β s₁ s₂ => (Form.imp α β).size + s₁.activeFormSize + s₂.activeFormSize
  | _, _, .impR α β s => (Form.imp α β).size + s.activeFormSize

/-- Semantic soundness of `TreeLK0`: if all `φ ∈ Γ` evaluate to `true` under `σ`, some `ψ ∈ Δ`
evaluates to `true` under `σ`. -/
theorem treeLK0_sound {Γ Δ : List Form} (π : TreeLK0 Γ Δ) (σ : Nat → Bool)
    (hΓ : ∀ φ ∈ Γ, φ.eval σ = true) : ∃ ψ ∈ Δ, ψ.eval σ = true := by
  induction π with
  | ax φ => exact ⟨φ, List.mem_cons_self, hΓ φ List.mem_cons_self⟩
  | botL => have hb := hΓ .bot List.mem_cons_self; cases hb
  | struct _ _ hL hR _ ih =>
      obtain ⟨ψ, hψ, hev⟩ := ih (fun φ hφ => hΓ φ (hL φ hφ))
      exact ⟨ψ, hR ψ hψ, hev⟩
  | cut θ _ _ ih₀ ih₁ =>
      obtain ⟨ψ, hψ, hev⟩ := ih₀ hΓ
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact ih₁ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | htl
          · exact hev
          · exact hΓ χ htl
      · exact ⟨ψ, hrest, hev⟩
  | negL α _ ih =>
      have hn := hΓ (.neg α) List.mem_cons_self
      obtain ⟨ψ, hψ, hev⟩ := ih fun χ hχ => hΓ χ (List.mem_cons_of_mem _ hχ)
      rcases List.mem_cons.mp hψ with rfl | hrest
      · dsimp only [Form.eval] at hn; rw [hev] at hn; cases hn
      · exact ⟨ψ, hrest, hev⟩
  | negR α _ ih =>
      cases hα : α.eval σ with
      | false => exact ⟨.neg α, List.mem_cons_self, by simp [Form.eval, hα]⟩
      | true =>
          obtain ⟨ψ, hψ, hev⟩ := ih fun χ hχ => by
            rcases List.mem_cons.mp hχ with rfl | htl
            · exact hα
            · exact hΓ χ htl
          exact ⟨ψ, List.mem_cons_of_mem _ hψ, hev⟩
  | andL1 α β _ ih =>
      have hand := hΓ (.and α β) List.mem_cons_self
      dsimp only [Form.eval] at hand
      obtain ⟨hα, _⟩ := Bool.and_eq_true_iff.mp hand
      exact ih fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | htl
        · exact hα
        · exact hΓ χ (List.mem_cons_of_mem _ htl)
  | andL2 α β _ ih =>
      have hand := hΓ (.and α β) List.mem_cons_self
      dsimp only [Form.eval] at hand
      obtain ⟨_, hβ⟩ := Bool.and_eq_true_iff.mp hand
      exact ih fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | htl
        · exact hβ
        · exact hΓ χ (List.mem_cons_of_mem _ htl)
  | andR α β _ _ ih₁ ih₂ =>
      cases hα : α.eval σ with
      | false =>
          obtain ⟨ψ, hψ, hev⟩ := ih₁ hΓ
          rcases List.mem_cons.mp hψ with rfl | htl
          · rw [hα] at hev; cases hev
          · exact ⟨ψ, List.mem_cons_of_mem _ htl, hev⟩
      | true =>
          cases hβ : β.eval σ with
          | false =>
              obtain ⟨ψ, hψ, hev⟩ := ih₂ hΓ
              rcases List.mem_cons.mp hψ with rfl | htl
              · rw [hβ] at hev; cases hev
              · exact ⟨ψ, List.mem_cons_of_mem _ htl, hev⟩
          | true => exact ⟨.and α β, List.mem_cons_self, by simp [Form.eval, hα, hβ]⟩
  | orL α β _ _ ih₁ ih₂ =>
      have hor := hΓ (.or α β) List.mem_cons_self
      dsimp only [Form.eval] at hor
      rcases Bool.or_eq_true_iff.mp hor with hα | hβ
      · exact ih₁ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | htl
          · exact hα
          · exact hΓ χ (List.mem_cons_of_mem _ htl)
      · exact ih₂ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | htl
          · exact hβ
          · exact hΓ χ (List.mem_cons_of_mem _ htl)
  | orR1 α β _ ih =>
      obtain ⟨ψ, hψ, hev⟩ := ih hΓ
      rcases List.mem_cons.mp hψ with heq | htl
      · rw [heq] at hev; exact ⟨.or α β, List.mem_cons_self, by simp [Form.eval, hev]⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ htl, hev⟩
  | orR2 α β _ ih =>
      obtain ⟨ψ, hψ, hev⟩ := ih hΓ
      rcases List.mem_cons.mp hψ with heq | htl
      · rw [heq] at hev; exact ⟨.or α β, List.mem_cons_self, by simp [Form.eval, hev]⟩
      · exact ⟨ψ, List.mem_cons_of_mem _ htl, hev⟩
  | impL α β _ _ ih₁ ih₂ =>
      have himp := hΓ (.imp α β) List.mem_cons_self
      dsimp only [Form.eval] at himp
      cases hα : α.eval σ with
      | false =>
          obtain ⟨ψ, hψ, hev⟩ := ih₁ fun χ hχ => hΓ χ (List.mem_cons_of_mem _ hχ)
          rcases List.mem_cons.mp hψ with heq | htl
          · rw [heq, hα] at hev; cases hev
          · exact ⟨ψ, htl, hev⟩
      | true =>
          simp only [hα, Bool.not_true, Bool.false_or] at himp
          exact ih₂ fun χ hχ => by
            rcases List.mem_cons.mp hχ with heq | htl
            · rw [heq]; exact himp
            · exact hΓ χ (List.mem_cons_of_mem _ htl)
  | impR α β _ ih =>
      cases hα : α.eval σ with
      | false => exact ⟨.imp α β, List.mem_cons_self, by simp [Form.eval, hα]⟩
      | true =>
          obtain ⟨ψ, hψ, hev⟩ := ih fun χ hχ => by
            rcases List.mem_cons.mp hχ with heq | htl
            · rw [heq]; exact hα
            · exact hΓ χ htl
          rcases List.mem_cons.mp hψ with heq | htl
          · rw [heq] at hev; exact ⟨.imp α β, List.mem_cons_self, by simp [Form.eval, hev]⟩
          · exact ⟨ψ, List.mem_cons_of_mem _ htl, hev⟩

/-- Antecedent formulas of a `LiarState` (those claimed `true` by Liar). -/
def trueForms : LiarState → List Form
  | [] => []
  | (ψ, true) :: τ => ψ :: trueForms τ
  | (_, false) :: τ => trueForms τ

/-- Succedent formulas of a `LiarState` (those claimed `false` by Liar). -/
def falseForms : LiarState → List Form
  | [] => []
  | (_, true) :: τ => falseForms τ
  | (ψ, false) :: τ => ψ :: falseForms τ

/-- Maximum AST size among formulas present in `τ`. -/
def stateMaxSize : LiarState → Nat
  | [] => 0
  | (ψ, _) :: τ => max ψ.size (stateMaxSize τ)

/-- Maximum AST size across a list of formulas. -/
def listMaxFormSize : List Form → Nat
  | [] => 0
  | φ :: φs => max φ.size (listMaxFormSize φs)

/-- `trueForms (initState hyps) = hyps` and `falseForms (initState hyps) = []`. -/
@[simp] theorem initState_cedents (hyps : List Form) :
    trueForms (initState hyps) = hyps ∧ falseForms (initState hyps) = [] ∧
    stateMaxSize (initState hyps) = listMaxFormSize hyps := by
  induction hyps with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons φ φs ih =>
      simp only [initState, List.map_cons, trueForms, falseForms, stateMaxSize,
        listMaxFormSize] at ih ⊢
      exact ⟨congrArg (φ :: ·) ih.1, ih.2.1, congrArg (max φ.size) ih.2.2⟩

private theorem mem_trueForms {ψ : Form} {τ : LiarState} (h : (ψ, true) ∈ τ) :
    ψ ∈ trueForms τ := by
  induction τ with
  | nil => cases h
  | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · rcases p with ⟨χ, (_ | _)⟩
        · exact ih hm
        · exact List.mem_cons_of_mem _ (ih hm)

private theorem mem_falseForms {ψ : Form} {τ : LiarState} (h : (ψ, false) ∈ τ) :
    ψ ∈ falseForms τ := by
  induction τ with
  | nil => cases h
  | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · rcases p with ⟨χ, (_ | _)⟩
        · exact List.mem_cons_of_mem _ (ih hm)
        · exact ih hm

private theorem size_le_stateMaxSize {ψ : Form} {b : Bool} {τ : LiarState}
    (h : (ψ, b) ∈ τ) : ψ.size ≤ stateMaxSize τ := by
  induction τ with
  | nil => cases h
  | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- Compile any computable `LieWitness τ` into an `O(1)`-step `TreeLK0 (trueForms τ) (falseForms τ)`. -/
def lieWitness_to_treeLK0 (τ : LiarState) :
    LieWitness τ → TreeLK0 (trueForms τ) (falseForms τ)
  | .clash ψ ht hf =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms ht)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hf) (.ax ψ)
  | .botTrue hb =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms hb)
        (fun _ hx => by cases hx) .botL
  | .negSame α true hn ha =>
      .struct _ _
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h1
          · exact mem_trueForms hn
          · rw [List.mem_singleton.mp h1]; exact mem_trueForms ha)
        (fun _ hx => by cases hx)
        (.negL α (.ax α))
  | .negSame α false hn ha =>
      .struct _ _ (fun _ hx => by cases hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h1
          · exact mem_falseForms hn
          · rw [List.mem_singleton.mp h1]; exact mem_falseForms ha)
        (.negR α (.ax α))
  | .andTrueLeft α β hab ha =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms hab)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms ha)
        (.andL1 α β (.ax α))
  | .andTrueRight α β hab hb =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms hab)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hb)
        (.andL2 α β (.ax β))
  | .andFalse α β hab ha hb =>
      .struct _ _
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h1
          · exact mem_trueForms ha
          · rw [List.mem_singleton.mp h1]; exact mem_trueForms hb)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hab)
        (.andR α β
          (.struct [α, β] [α] (fun _ h => List.mem_cons_self_of_eq (List.mem_singleton.mp h))
            (fun _ h => h) (.ax α))
          (.struct [α, β] [β]
            (fun _ h => List.mem_cons_of_mem _ (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self))
            (fun _ h => h) (.ax β)))
  | .orTrue α β hab ha hb =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms hab)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h1
          · exact mem_falseForms ha
          · rw [List.mem_singleton.mp h1]; exact mem_falseForms hb)
        (.orL α β
          (.struct [α] [α, β] (fun _ h => h)
            (fun _ h => by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (.ax α))
          (.struct [β] [α, β] (fun _ h => h)
            (fun _ h => List.mem_cons_of_mem _ (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self))
            (.ax β)))
  | .orFalseLeft α β hab ha =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms ha)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hab)
        (.orR1 α β (.ax α))
  | .orFalseRight α β hab hb =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms hb)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hab)
        (.orR2 α β (.ax β))
  | .impTrue α β hab ha hb =>
      .struct _ _
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h1
          · exact mem_trueForms hab
          · rw [List.mem_singleton.mp h1]; exact mem_trueForms ha)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hb)
        (.impL α β
          (.struct [α] [α, β] (fun _ h => h)
            (fun _ h => List.mem_cons_self_of_eq (List.mem_singleton.mp h)) (.ax α))
          (.struct [β, α] [β]
            (fun _ h => List.mem_cons_self_of_eq (List.mem_singleton.mp h))
            (fun _ h => h) (.ax β)))
  | .impFalseLeft α β hab ha =>
      .struct _ _ (fun _ hx => by cases hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h1
          · exact mem_falseForms hab
          · rw [List.mem_singleton.mp h1]; exact mem_falseForms ha)
        (.impR α β (.struct [α] [β, α] (fun _ h => h)
          (fun _ h => List.mem_cons_of_mem _ (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self))
          (.ax α)))
  | .impFalseRight α β hab hb =>
      .struct _ _ (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_trueForms hb)
        (fun _ hx => by rw [List.mem_singleton.mp hx]; exact mem_falseForms hab)
        (.impR α β (.struct [α, β] [β]
          (fun _ h => List.mem_cons_of_mem _ (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self))
          (fun _ h => h) (.ax β)))
where
  List.mem_cons_self_of_eq {α₀ : Type} {a b : α₀} {l : List α₀} (h : a = b) : a ∈ b :: l :=
    h ▸ List.mem_cons_self

private theorem lieWitness_to_treeLK0_bounds (τ : LiarState) (w : LieWitness τ) :
    (lieWitness_to_treeLK0 τ w).nodes ≤ 6 ∧
    (lieWitness_to_treeLK0 τ w).leaves ≤ 2 ∧
    (lieWitness_to_treeLK0 τ w).activeFormSize ≤ 6 * (stateMaxSize τ + 1) := by
  cases w with
  | clash ψ ht _ =>
      have hsz := size_le_stateMaxSize ht
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves, TreeLK0.activeFormSize]
      exact ⟨by omega, by omega, by omega⟩
  | botTrue _ =>
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves, TreeLK0.activeFormSize]
      exact ⟨by omega, by omega, by omega⟩
  | negSame α b hn _ =>
      have hsz := size_le_stateMaxSize hn
      cases b <;> (
        dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves,
          TreeLK0.activeFormSize, Form.size] at hsz ⊢
        exact ⟨by omega, by omega, by omega⟩)
  | andTrueLeft α β hab _ | andTrueRight α β hab _ =>
      have hsz := size_le_stateMaxSize hab
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves,
        TreeLK0.activeFormSize, Form.size] at hsz ⊢
      exact ⟨by omega, by omega, by omega⟩
  | andFalse α β hab _ _ | orTrue α β hab _ _ =>
      have hsz := size_le_stateMaxSize hab
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves,
        TreeLK0.activeFormSize, Form.size] at hsz ⊢
      exact ⟨by omega, by omega, by omega⟩
  | orFalseLeft α β hab _ | orFalseRight α β hab _ =>
      have hsz := size_le_stateMaxSize hab
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves,
        TreeLK0.activeFormSize, Form.size] at hsz ⊢
      exact ⟨by omega, by omega, by omega⟩
  | impTrue α β hab _ _ | impFalseLeft α β hab _ | impFalseRight α β hab _ =>
      have hsz := size_le_stateMaxSize hab
      dsimp only [lieWitness_to_treeLK0, TreeLK0.nodes, TreeLK0.leaves,
        TreeLK0.activeFormSize, Form.size] at hsz ⊢
      exact ⟨by omega, by omega, by omega⟩

/-- **Core Bottom-Up Game → `TreeLK0` Compiler (`[propext, Quot.sound]`):**
Compiles any winning `ProverTree` `T` from `τ` into `TreeLK0 (trueForms τ) (falseForms τ)` by
turning leaves into `lieWitness_to_treeLK0` axioms and internal queries `θ` into `TreeLK0.cut θ`. -/
def proverTree_to_treeLK0 :
    ∀ (T : ProverTree) (τ : LiarState), T.WinsFrom τ → TreeLK0 (trueForms τ) (falseForms τ)
  | .leaf, τ, hw => lieWitness_to_treeLK0 τ (extractLieWitness τ hw)
  | .query θ t₀ t₁, τ, hw =>
      .cut θ (proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1)
        (proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2)

private theorem proverTree_to_treeLK0_bounds_aux :
    ∀ (T : ProverTree) (τ : LiarState) (hw : T.WinsFrom τ),
      (proverTree_to_treeLK0 T τ hw).nodes ≤ 7 * T.leaves - 1 ∧
      (proverTree_to_treeLK0 T τ hw).leaves ≤ 2 * T.leaves ∧
      (proverTree_to_treeLK0 T τ hw).activeFormSize ≤
        (7 * T.leaves - 1) * (max (stateMaxSize τ) T.maxFormSize + 1)
  | .leaf, τ, hw => by
      obtain ⟨hn, hl, hs⟩ := lieWitness_to_treeLK0_bounds τ (extractLieWitness τ hw)
      dsimp only [proverTree_to_treeLK0, ProverTree.leaves, ProverTree.maxFormSize]
      have hm : stateMaxSize τ + 1 ≤ max (stateMaxSize τ) 0 + 1 := by omega
      have hmul := Nat.mul_le_mul_left 6 hm
      exact ⟨by omega, by omega, by omega⟩
  | .query θ t₀ t₁, τ, hw => by
      obtain ⟨hn₀, hl₀, hs₀⟩ := proverTree_to_treeLK0_bounds_aux t₀ ((θ, false) :: τ) hw.1
      obtain ⟨hn₁, hl₁, hs₁⟩ := proverTree_to_treeLK0_bounds_aux t₁ ((θ, true) :: τ) hw.2
      let M := max (stateMaxSize τ) (ProverTree.query θ t₀ t₁).maxFormSize + 1
      have hM₀ : max (stateMaxSize ((θ, false) :: τ)) t₀.maxFormSize + 1 ≤ M := by
        dsimp only [M, stateMaxSize, ProverTree.maxFormSize]; omega
      have hM₁ : max (stateMaxSize ((θ, true) :: τ)) t₁.maxFormSize + 1 ≤ M := by
        dsimp only [M, stateMaxSize, ProverTree.maxFormSize]; omega
      have hθM : θ.size ≤ M := by
        dsimp only [M, ProverTree.maxFormSize]; omega
      have hb₀ : (proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1).activeFormSize ≤
          (7 * t₀.leaves - 1) * M :=
        Nat.le_trans hs₀ (Nat.mul_le_mul_left (7 * t₀.leaves - 1) hM₀)
      have hb₁ : (proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2).activeFormSize ≤
          (7 * t₁.leaves - 1) * M :=
        Nat.le_trans hs₁ (Nat.mul_le_mul_left (7 * t₁.leaves - 1) hM₁)
      have hpos₀ := t₀.leaves_pos
      have hpos₁ := t₁.leaves_pos
      have hnd : (proverTree_to_treeLK0 (.query θ t₀ t₁) τ hw).nodes =
          1 + (proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1).nodes +
            (proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2).nodes := rfl
      have hlf : (proverTree_to_treeLK0 (.query θ t₀ t₁) τ hw).leaves =
          (proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1).leaves +
            (proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2).leaves := rfl
      have haf : (proverTree_to_treeLK0 (.query θ t₀ t₁) τ hw).activeFormSize =
          θ.size + (proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1).activeFormSize +
            (proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2).activeFormSize := rfl
      have hlv : (ProverTree.query θ t₀ t₁).leaves = t₀.leaves + t₁.leaves := rfl
      rw [hnd, hlf, haf, hlv]
      refine ⟨by omega, by omega, ?_⟩
      have hsum : 1 + (7 * t₀.leaves - 1) + (7 * t₁.leaves - 1) =
          7 * (t₀.leaves + t₁.leaves) - 1 := by omega
      calc θ.size + (proverTree_to_treeLK0 t₀ ((θ, false) :: τ) hw.1).activeFormSize +
            (proverTree_to_treeLK0 t₁ ((θ, true) :: τ) hw.2).activeFormSize
          ≤ 1 * M + (7 * t₀.leaves - 1) * M + (7 * t₁.leaves - 1) * M := by omega
        _ = (1 + (7 * t₀.leaves - 1) + (7 * t₁.leaves - 1)) * M := by
            rw [Nat.add_mul, Nat.add_mul]
        _ = (7 * (t₀.leaves + t₁.leaves) - 1) * M := by rw [hsum]

/-- Quantitative bounds on `proverTree_to_treeLK0`: `≤ 7 * T.leaves` nodes, `≤ 2 * T.leaves`
axiom leaves, and `≤ 7 * T.leaves * (max (stateMaxSize τ) T.maxFormSize + 1)` active formula size. -/
theorem proverTree_to_treeLK0_bounds (T : ProverTree) (τ : LiarState) (hw : T.WinsFrom τ) :
    (proverTree_to_treeLK0 T τ hw).nodes ≤ 7 * T.leaves ∧
    (proverTree_to_treeLK0 T τ hw).leaves ≤ 2 * T.leaves ∧
    (proverTree_to_treeLK0 T τ hw).activeFormSize ≤
      7 * T.leaves * (max (stateMaxSize τ) T.maxFormSize + 1) := by
  obtain ⟨hn, hl, hs⟩ := proverTree_to_treeLK0_bounds_aux T τ hw
  refine ⟨by omega, hl, Nat.le_trans hs ?_⟩
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Theorem 2A.1 (`proverTree_to_frege_refutation` — Buss–Pudlák 2001 Theorem 2, `[propext, Quot.sound]`):**
Every winning `ProverTree` `T` starting from `initState hyps` compiles into an explicit tree-like
sequent refutation `π : TreeLK0 hyps []` of `≤ 7 * T.leaves` inference nodes and active formula
symbol size `≤ 7 * T.leaves * (max (listMaxFormSize hyps) T.maxFormSize + 1)`. -/
def proverTree_to_frege_refutation (hyps : List Form) (T : ProverTree)
    (hw : T.WinsFrom (initState hyps)) :
    { π : TreeLK0 hyps [] //
      π.nodes ≤ 7 * T.leaves ∧
      π.leaves ≤ 2 * T.leaves ∧
      π.activeFormSize ≤ 7 * T.leaves * (max (listMaxFormSize hyps) T.maxFormSize + 1) } := by
  obtain ⟨hT, hF, hS⟩ := initState_cedents hyps
  let π₀ := proverTree_to_treeLK0 T (initState hyps) hw
  obtain ⟨hn, hl, hs⟩ := proverTree_to_treeLK0_bounds_aux T (initState hyps) hw
  rw [hS] at hs
  have hpos := T.leaves_pos
  let M := max (listMaxFormSize hyps) T.maxFormSize + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  refine ⟨.struct hyps [] (fun _ hx => hT ▸ hx) (fun _ hx => hF ▸ hx) π₀, ?_, hl, ?_⟩
  · dsimp only [TreeLK0.nodes, π₀]; omega
  · dsimp only [TreeLK0.activeFormSize, π₀, M] at hs hM1 ⊢
    have hsum : 1 + (7 * T.leaves - 1) = 7 * T.leaves := by omega
    calc 1 + (proverTree_to_treeLK0 T (initState hyps) hw).activeFormSize
        ≤ 1 * (max (listMaxFormSize hyps) T.maxFormSize + 1) +
            (7 * T.leaves - 1) * (max (listMaxFormSize hyps) T.maxFormSize + 1) := by omega
      _ = (1 + (7 * T.leaves - 1)) * (max (listMaxFormSize hyps) T.maxFormSize + 1) :=
          (Nat.add_mul 1 (7 * T.leaves - 1) _).symm
      _ = 7 * T.leaves * (max (listMaxFormSize hyps) T.maxFormSize + 1) := by rw [hsum]

/-- **Corollary (`prover_rounds_upper_bounds_frege_size`, `[propext, Quot.sound]`):**
Any `r`-round winning `ProverStrategy` from `initState hyps` compiles into a tree-like refutation
`π : TreeLK0 hyps []` of `≤ 7 * 2 ^ r` inference nodes and active formula symbol size
`≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S.toTree.maxFormSize + 1)`. -/
theorem prover_rounds_upper_bounds_frege_size (hyps : List Form) {r : Nat}
    (S : ProverStrategy r (initState hyps)) :
    ∃ π : TreeLK0 hyps [],
      π.nodes ≤ 7 * 2 ^ r ∧
      π.activeFormSize ≤ 7 * 2 ^ r * (max (listMaxFormSize hyps) S.toTree.maxFormSize + 1) := by
  obtain ⟨hw, _, hL⟩ := S.toTree_spec
  obtain ⟨π, hn, _, hs⟩ := proverTree_to_frege_refutation hyps S.toTree hw
  exact ⟨π, Nat.le_trans hn (Nat.mul_le_mul_left 7 hL),
    Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hL))⟩

/-! ### Theorem 2A.2: Game → Hilbert Tree-Frege (`ExtendedAndSubstitutionFrege.FDeriv`) -/

/-- `formToPForm` is a left inverse to `pFormToForm` on all `PForm`s. -/
@[simp] theorem formToPForm_pFormToForm : ∀ φ : PForm, formToPForm (pFormToForm φ) = φ
  | .var _ | .bot => rfl
  | .imp α β => by
      simp [pFormToForm, formToPForm, formToPForm_pFormToForm α, formToPForm_pFormToForm β]

/-- Translate a `LiarState` entry `(ψ, b)` into its corresponding Hilbert `PForm` assumption. -/
def entryPForm (p : Form × Bool) : PForm :=
  if p.2 then formToPForm p.1 else (formToPForm p.1).neg

private theorem entryPForm_formSize_le (p : Form × Bool) :
    (entryPForm p).formSize ≤ 5 * p.1.size + 2 := by
  rcases p with ⟨ψ, (_ | _)⟩ <;> have hb := formSize_formToPForm_le ψ
  · dsimp only [entryPForm]; simp only [Bool.false_eq_true, ↓reduceIte, PForm.formSize_neg]; omega
  · dsimp only [entryPForm]; simp only [↓reduceIte]; omega

private theorem wrapImp_snoc (Δ : List PForm) (X goal : PForm) :
    PForm.wrapImp (Δ ++ [X]) goal = PForm.wrapImp Δ (X.imp goal) := by
  induction Δ with
  | nil => rfl
  | cons H Δ' ih => simp only [List.cons_append, PForm.wrapImp_cons, ih]

private def castFDeriv {Γ : List PForm} {X Y : PForm} (h : X = Y) (d : FDeriv Γ X) : FDeriv Γ Y :=
  h ▸ d

private theorem castFDeriv_treeSize {Γ : List PForm} {X Y : PForm} (h : X = Y) (d : FDeriv Γ X) :
    (castFDeriv h d).treeSize = d.treeSize := by
  subst h; rfl

private abbrev pv0 : PForm := PForm.var 0
private abbrev pv1 : PForm := PForm.var 1

private def fDeriv_absurdImp {Γ : List PForm} {X : PForm} (Y : PForm)
    (d : FDeriv Γ X.neg) : FDeriv Γ (X.imp Y) :=
  fDeriv_comp (fDeriv_efq Γ Y) d

private def fDeriv_dne_intro {Γ : List PForm} {X : PForm} (d : FDeriv Γ X) :
    FDeriv Γ X.neg.neg :=
  .mp (.mp (.axS Γ X.neg X .bot) (fDeriv_id Γ X.neg)) (fDeriv_liftImp X.neg d)

private def hMem0 (Q₁ Q₂ Q₃ : PForm) : FDeriv [Q₁, Q₂, Q₃] Q₁ :=
  .hyp [Q₁, Q₂, Q₃] Q₁ List.mem_cons_self
private def hMem1 (Q₁ Q₂ Q₃ : PForm) : FDeriv [Q₁, Q₂, Q₃] Q₂ :=
  .hyp [Q₁, Q₂, Q₃] Q₂ (List.mem_cons_of_mem _ List.mem_cons_self)
private def hMem2 (Q₁ Q₂ Q₃ : PForm) : FDeriv [Q₁, Q₂, Q₃] Q₃ :=
  .hyp [Q₁, Q₂, Q₃] Q₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private def mkLieSch3 (Q₁ Q₂ Q₃ : PForm) (din : FDeriv [Q₁, Q₂, Q₃] .bot)
    (hQ : (PForm.listFormSize [Q₁, Q₂, Q₃] + 3 + 2) ^ 2 ≤ 1024)
    (hsz : din.treeSize ≤ 2000) :
    { d : FDeriv [] (Q₁.imp (Q₂.imp (Q₃.imp .bot))) // d.treeSize ≤ 900000000 } := by
  refine ⟨fDeriv_multi_deduction [Q₁, Q₂, Q₃] [] din, ?_⟩
  have hb := fDeriv_multi_deduction_treeSize_le [Q₁, Q₂, Q₃] [] din
  have hlen : ([Q₁, Q₂, Q₃] : List PForm).length = 3 := rfl
  rw [hlen] at hb
  have hm1 : 400 * (PForm.listFormSize [Q₁, Q₂, Q₃] + 3 + 2) ^ 2 ≤ 400 * 1024 :=
    Nat.mul_le_mul_left 400 hQ
  have hm2 : 400 * (PForm.listFormSize [Q₁, Q₂, Q₃] + 3 + 2) ^ 2 * din.treeSize ≤
      (400 * 1024) * 2000 :=
    Nat.mul_le_mul hm1 hsz
  exact Nat.le_trans hb (by omega)

private def lieSchClash3 := mkLieSch3 pv0 pv0.neg pv0.neg
  (.mp (hMem1 _ _ _) (hMem0 _ _ _)) (by decide) (by decide)
private def lieSchNegT3 := mkLieSch3 pv0.neg pv0 pv0
  (.mp (hMem0 _ _ _) (hMem1 _ _ _)) (by decide) (by decide)
private def lieSchNegF3 := mkLieSch3 pv0.neg.neg pv0.neg pv0.neg
  (.mp (hMem0 _ _ _) (hMem1 _ _ _)) (by decide) (by decide)
private def lieSchAndTL3 := mkLieSch3 (PForm.and pv0 pv1) pv0.neg pv0.neg
  (.mp (hMem0 _ _ _) (fDeriv_absurdImp pv1.neg (hMem1 _ _ _))) (by decide) (by decide)
private def lieSchAndTR3 := mkLieSch3 (PForm.and pv0 pv1) pv1.neg pv1.neg
  (.mp (hMem0 _ _ _) (fDeriv_liftImp pv0 (hMem1 _ _ _))) (by decide) (by decide)
private def lieSchAndF3 := mkLieSch3 (PForm.and pv0 pv1).neg pv0 pv1
  (.mp (.mp (.mp (.axDN _ (pv0.imp pv1.neg)) (hMem0 _ _ _)) (hMem1 _ _ _)) (hMem2 _ _ _))
  (by decide) (by decide)
private def lieSchOrT3 := mkLieSch3 (PForm.or pv0 pv1) pv0.neg pv1.neg
  (.mp (hMem2 _ _ _) (.mp (hMem0 _ _ _) (hMem1 _ _ _))) (by decide) (by decide)
private def lieSchOrFL3 := mkLieSch3 (PForm.or pv0 pv1).neg pv0 pv0
  (.mp (hMem0 _ _ _) (fDeriv_absurdImp pv1 (fDeriv_dne_intro (hMem1 _ _ _)))) (by decide) (by decide)
private def lieSchOrFR3 := mkLieSch3 (PForm.or pv0 pv1).neg pv1 pv1
  (.mp (hMem0 _ _ _) (fDeriv_liftImp pv0.neg (hMem1 _ _ _))) (by decide) (by decide)
private def lieSchImpT3 := mkLieSch3 (pv0.imp pv1) pv0 pv1.neg
  (.mp (hMem2 _ _ _) (.mp (hMem0 _ _ _) (hMem1 _ _ _))) (by decide) (by decide)
private def lieSchImpFL3 := mkLieSch3 (pv0.imp pv1).neg pv0.neg pv0.neg
  (.mp (hMem0 _ _ _) (fDeriv_absurdImp pv1 (hMem1 _ _ _))) (by decide) (by decide)
private def lieSchImpFR3 := mkLieSch3 (pv0.imp pv1).neg pv1 pv1
  (.mp (hMem0 _ _ _) (fDeriv_liftImp pv0 (hMem1 _ _ _))) (by decide) (by decide)

/-- Closed constant bounding all fixed 2-variable `LieWitness` Hilbert schemas. -/
def lieHilbertSchemaConst : Nat := 8000000000

private def deriveEntryWrap (Γ₀ Δ : List PForm) {X : PForm} (h : X ∈ Δ ∨ X ∈ Γ₀) :
    FDeriv Γ₀ (PForm.wrapImp Δ X) :=
  if hΔ : X ∈ Δ then
    fDeriv_wrapImp_mem Γ₀ Δ X hΔ
  else
    fDeriv_wrapImp_lift Γ₀ Δ (.hyp Γ₀ X (h.resolve_left hΔ))

private theorem deriveEntryWrap_treeSize_le (Γ₀ Δ : List PForm) {X : PForm}
    (h : X ∈ Δ ∨ X ∈ Γ₀) :
    (deriveEntryWrap Γ₀ Δ h).treeSize ≤
      80 * (PForm.listFormSize Δ + Δ.length + X.formSize + 2) ^ 2 := by
  dsimp only [deriveEntryWrap]
  set K := PForm.listFormSize Δ + Δ.length + X.formSize + 2
  have hKsq : K ^ 2 = K * K := Nat.pow_two K
  rcases Decidable.em (X ∈ Δ) with hΔ | hΔ
  · rw [dite_eq_left_of_eq_true (eq_true hΔ)]
    have hb := fDeriv_wrapImp_mem_treeSize_le Γ₀ Δ X hΔ
    simp only [Nat.mul_assoc] at hb
    have hm : (PForm.listFormSize Δ + Δ.length + 1) * (PForm.listFormSize Δ + X.formSize + 1) ≤
        K * K := Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    have hb' := Nat.le_trans hb (Nat.mul_le_mul_left 72 hm)
    rw [hKsq]; omega
  · rw [dite_eq_right_of_eq_false (eq_false hΔ)]
    have hb := fDeriv_wrapImp_lift_treeSize_le Γ₀ Δ (.hyp Γ₀ X (h.resolve_left hΔ))
    dsimp only [FDeriv.treeSize] at hb
    simp only [Nat.mul_assoc] at hb
    have hX : X.formSize ≤ K * K := by
      have h1 : X.formSize ≤ K := by dsimp only [K]; omega
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_left K (by dsimp only [K]; omega))
    have hm : (PForm.listFormSize Δ + Δ.length + 1) * (PForm.listFormSize Δ + X.formSize + 1) ≤
        K * K := Nat.mul_le_mul (by dsimp only [K]; omega) (by dsimp only [K]; omega)
    have hb' := Nat.le_trans hb (Nat.add_le_add hX (Nat.mul_le_mul_left 6 hm))
    rw [hKsq]; omega

private def applyWrapMP (Γ₀ Δ : List PForm) {P Q : PForm}
    (df : FDeriv Γ₀ (PForm.wrapImp Δ (P.imp Q)))
    (dp : FDeriv Γ₀ (PForm.wrapImp Δ P)) :
    FDeriv Γ₀ (PForm.wrapImp Δ Q) :=
  .mp (.mp (fDeriv_wrapImp_mp_schema Γ₀ Δ P Q) df) dp

private theorem applyWrapMP_treeSize_le (Γ₀ Δ : List PForm) {P Q : PForm}
    (df : FDeriv Γ₀ (PForm.wrapImp Δ (P.imp Q)))
    (dp : FDeriv Γ₀ (PForm.wrapImp Δ P)) :
    (applyWrapMP Γ₀ Δ df dp).treeSize ≤
      df.treeSize + dp.treeSize +
        80 * (PForm.listFormSize Δ + Δ.length + P.formSize + Q.formSize + 2) ^ 2 := by
  dsimp only [applyWrapMP, FDeriv.treeSize]
  have hs := fDeriv_wrapImp_mp_schema_treeSize_le Γ₀ Δ P Q
  simp only [Nat.mul_assoc] at hs
  have hwP : (PForm.wrapImp Δ P).formSize = Δ.length + PForm.listFormSize Δ + P.formSize := by
    simpa [PForm.listFormSize] using PForm.formSize_wrapImp Δ P
  have hwQ : (PForm.wrapImp Δ Q).formSize = Δ.length + PForm.listFormSize Δ + Q.formSize := by
    simpa [PForm.listFormSize] using PForm.formSize_wrapImp Δ Q
  set K := PForm.listFormSize Δ + Δ.length + P.formSize + Q.formSize + 2
  have hKsq : K ^ 2 = K * K := Nat.pow_two K
  have hm : (PForm.listFormSize Δ + Δ.length + 1) * K ≤ K * K :=
    Nat.mul_le_mul (by dsimp only [K]; omega) (Nat.le_refl K)
  have hs' : (fDeriv_wrapImp_mp_schema Γ₀ Δ P Q).treeSize ≤ 72 * (K * K) :=
    Nat.le_trans hs (Nat.mul_le_mul_left 72 hm)
  have hmid : ((PForm.wrapImp Δ P).imp (PForm.wrapImp Δ Q)).formSize + (PForm.wrapImp Δ Q).formSize ≤
      4 * (K * K) := by
    dsimp only [PForm.formSize]; rw [hwP, hwQ]
    have hK2 : 2 ≤ K := by dsimp only [K]; omega
    have hmul := Nat.mul_le_mul_right K hK2
    have hlin : 1 + (Δ.length + PForm.listFormSize Δ + P.formSize) +
        2 * (Δ.length + PForm.listFormSize Δ + Q.formSize) ≤ 3 * K := by
      dsimp only [K]; omega
    omega
  rw [hKsq]; omega

private def twoVarSubst (A B : PForm) (v : Nat) : PForm :=
  if v = 0 then A else B

private def instLieSchema3Sub (Γ₀ Δ : List PForm) {Q₁ Q₂ Q₃ : PForm}
    (sch : { d : FDeriv [] (Q₁.imp (Q₂.imp (Q₃.imp .bot))) // d.treeSize ≤ 900000000 })
    (hQ : Q₁.formSize ≤ 9 ∧ Q₂.formSize ≤ 9 ∧ Q₃.formSize ≤ 9)
    {M : Nat} (A B : PForm) (hA : A.formSize ≤ 5 * M) (hB : B.formSize ≤ 5 * M)
    (hp₁ : Q₁.subst (twoVarSubst A B) ∈ Δ ∨ Q₁.subst (twoVarSubst A B) ∈ Γ₀)
    (hp₂ : Q₂.subst (twoVarSubst A B) ∈ Δ ∨ Q₂.subst (twoVarSubst A B) ∈ Γ₀)
    (hp₃ : Q₃.subst (twoVarSubst A B) ∈ Δ ∨ Q₃.subst (twoVarSubst A B) ∈ Γ₀) :
    { d : FDeriv Γ₀ (PForm.wrapImp Δ .bot) //
      d.treeSize ≤ lieHilbertSchemaConst * (PForm.listFormSize Δ + Δ.length + 150 * (M + 1)) ^ 2 } := by
  let ⟨dsch, hsch⟩ := sch
  set σ := twoVarSubst A B
  set U := PForm.listFormSize Δ + Δ.length + 150 * (M + 1)
  have sq_mono : ∀ x : Nat, x ≤ U → x ^ 2 ≤ U ^ 2 := fun x hx => Nat.pow_le_pow_left hx 2
  have hσ5 : ∀ v, (σ v).formSize ≤ 5 * M + 1 := by
    intro v; dsimp only [σ, twoVarSubst]; split <;> omega
  have hQsub : ∀ Q : PForm, Q.formSize ≤ 9 → (Q.subst σ).formSize ≤ 45 * M + 9 := fun Q h9 => by
    have hb := PForm.formSize_subst_le σ Q (5 * M + 1) (by omega) (fun v _ => hσ5 v)
    have hm := Nat.mul_le_mul_right (5 * M + 1) h9
    omega
  have hP₁ := hQsub Q₁ hQ.1; have hP₂ := hQsub Q₂ hQ.2.1; have hP₃ := hQsub Q₃ hQ.2.2
  let d0 : FDeriv Γ₀ (PForm.wrapImp Δ ((Q₁.subst σ).imp ((Q₂.subst σ).imp ((Q₃.subst σ).imp .bot)))) :=
    fDeriv_wrapImp_lift Γ₀ Δ ((dsch.subst σ).weaken (fun _ h => by simp at h))
  let d1 := applyWrapMP Γ₀ Δ d0 (deriveEntryWrap Γ₀ Δ hp₁)
  let d2 := applyWrapMP Γ₀ Δ d1 (deriveEntryWrap Γ₀ Δ hp₂)
  let d3 := applyWrapMP Γ₀ Δ d2 (deriveEntryWrap Γ₀ Δ hp₃)
  refine ⟨d3, ?_⟩
  have hd0 : d0.treeSize ≤ 7000000000 * U ^ 2 := by
    have hKpos : 1 ≤ U := by dsimp only [U]; omega
    have hσAB : ∀ v, (σ v).formSize ≤ A.formSize + B.formSize := by
      intro v; dsimp only [σ, twoVarSubst]; split <;> omega
    have hsub := FDeriv.treeSize_subst_le σ dsch (A.formSize + B.formSize)
      (by have := PForm.formSize_pos A; omega) hσAB
    have hwk := FDeriv.treeSize_weaken (Γ' := Γ₀)
      (fun _ (h : _ ∈ ([] : List PForm).map (PForm.subst σ)) => by simp at h) (dsch.subst σ)
    have hlift := fDeriv_wrapImp_lift_treeSize_le Γ₀ Δ
      ((dsch.subst σ).weaken (fun _ h => by simp at h))
    rw [hwk] at hlift
    simp only [Nat.mul_assoc] at hlift
    have hdU : (dsch.subst σ).treeSize ≤ dsch.treeSize * U :=
      Nat.le_trans hsub (Nat.mul_le_mul_left _ (by dsimp only [U]; omega))
    have hgU : ((Q₁.imp (Q₂.imp (Q₃.imp .bot))).subst σ).formSize ≤ dsch.treeSize * U :=
      Nat.le_trans (dsch.subst σ).goal_formSize_le_treeSize hdU
    have hdUU : dsch.treeSize * U ≤ dsch.treeSize * (U * U) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right U hKpos)
    have ht2 : (PForm.listFormSize Δ + Δ.length + 1) *
        (PForm.listFormSize Δ + ((Q₁.imp (Q₂.imp (Q₃.imp .bot))).subst σ).formSize + 1) ≤
        (dsch.treeSize + 1) * (U * U) := by
      have h1 : PForm.listFormSize Δ + Δ.length + 1 ≤ U := by dsimp only [U]; omega
      have h2 : PForm.listFormSize Δ + ((Q₁.imp (Q₂.imp (Q₃.imp .bot))).subst σ).formSize + 1 ≤
          (dsch.treeSize + 1) * U := by
        rw [Nat.add_mul, Nat.one_mul]
        have : PForm.listFormSize Δ + 1 ≤ U := by dsimp only [U]; omega
        omega
      calc _ ≤ U * ((dsch.treeSize + 1) * U) := Nat.mul_le_mul h1 h2
        _ = (dsch.treeSize + 1) * (U * U) := by rw [← Nat.mul_assoc, Nat.mul_comm U, Nat.mul_assoc]
    have hsumC : dsch.treeSize + 6 * (dsch.treeSize + 1) ≤ 7000000000 := by omega
    have hfin := Nat.mul_le_mul_right (U * U) hsumC
    rw [Nat.add_mul, Nat.mul_assoc] at hfin
    have hlift' : d0.treeSize ≤ dsch.treeSize * (U * U) + 6 * ((dsch.treeSize + 1) * (U * U)) :=
      Nat.le_trans hlift (Nat.add_le_add (Nat.le_trans hdU hdUU) (Nat.mul_le_mul_left 6 ht2))
    rw [Nat.pow_two]; exact Nat.le_trans hlift' hfin
  have he1 := Nat.le_trans (deriveEntryWrap_treeSize_le Γ₀ Δ hp₁)
    (Nat.mul_le_mul_left 80 (sq_mono _ (by dsimp only [U]; omega)))
  have he2 := Nat.le_trans (deriveEntryWrap_treeSize_le Γ₀ Δ hp₂)
    (Nat.mul_le_mul_left 80 (sq_mono _ (by dsimp only [U]; omega)))
  have he3 := Nat.le_trans (deriveEntryWrap_treeSize_le Γ₀ Δ hp₃)
    (Nat.mul_le_mul_left 80 (sq_mono _ (by dsimp only [U]; omega)))
  have hs4 := Nat.mul_le_mul_left 80 (sq_mono _ (by dsimp only [U, PForm.formSize]; omega :
    PForm.listFormSize Δ + Δ.length + (Q₁.subst σ).formSize +
      ((Q₂.subst σ).imp ((Q₃.subst σ).imp .bot)).formSize + 2 ≤ U))
  have hs5 := Nat.mul_le_mul_left 80 (sq_mono _ (by dsimp only [U, PForm.formSize]; omega :
    PForm.listFormSize Δ + Δ.length + (Q₂.subst σ).formSize +
      ((Q₃.subst σ).imp .bot).formSize + 2 ≤ U))
  have hs6 := Nat.mul_le_mul_left 80 (sq_mono _ (by dsimp only [U, PForm.formSize]; omega :
    PForm.listFormSize Δ + Δ.length + (Q₃.subst σ).formSize + PForm.bot.formSize + 2 ≤ U))
  have hm1 := applyWrapMP_treeSize_le Γ₀ Δ d0 (deriveEntryWrap Γ₀ Δ hp₁)
  have hm2 := applyWrapMP_treeSize_le Γ₀ Δ d1 (deriveEntryWrap Γ₀ Δ hp₂)
  have hm3 := applyWrapMP_treeSize_le Γ₀ Δ d2 (deriveEntryWrap Γ₀ Δ hp₃)
  dsimp only [d1, d2, d3, lieHilbertSchemaConst] at hm2 hm3 ⊢
  omega

private def lieWitness_to_hilbertWrapSub (Γ₀ Δ : List PForm) (τ : LiarState)
    (M : Nat) (hτM : stateMaxSize τ ≤ M)
    (hcov : ∀ p ∈ τ, entryPForm p ∈ Δ ∨ entryPForm p ∈ Γ₀) (w : LieWitness τ) :
    { d : FDeriv Γ₀ (PForm.wrapImp Δ .bot) //
      d.treeSize ≤ lieHilbertSchemaConst * (PForm.listFormSize Δ + Δ.length + 150 * (M + 1)) ^ 2 } := by
  have binSz : ∀ {φ α β : Form} {b : Bool}, (φ, b) ∈ τ → 1 + α.size + β.size = φ.size →
      (formToPForm α).formSize ≤ 5 * M ∧ (formToPForm β).formSize ≤ 5 * M := by
    intro φ α β _ hm heq
    have hsz := Nat.le_trans (size_le_stateMaxSize hm) hτM
    exact ⟨Nat.le_trans (formSize_formToPForm_le α) (Nat.mul_le_mul_left 5 (by omega)),
      Nat.le_trans (formSize_formToPForm_le β) (Nat.mul_le_mul_left 5 (by omega))⟩
  cases w with
  | clash ψ ht hf =>
      have hA := Nat.le_trans (formSize_formToPForm_le ψ)
        (Nat.mul_le_mul_left 5 (Nat.le_trans (size_le_stateMaxSize ht) hτM))
      exact instLieSchema3Sub Γ₀ Δ lieSchClash3
        (by decide) (formToPForm ψ) (formToPForm ψ) hA hA
        (hcov (ψ, true) ht) (hcov (ψ, false) hf) (hcov (ψ, false) hf)
  | botTrue hb =>
      refine ⟨deriveEntryWrap Γ₀ Δ (hcov (.bot, true) hb), ?_⟩
      have he := deriveEntryWrap_treeSize_le Γ₀ Δ (hcov (.bot, true) hb)
      have hbf : (entryPForm (.bot, true)).formSize = 1 := rfl
      have hs : (PForm.listFormSize Δ + Δ.length + (entryPForm (.bot, true)).formSize + 2) ^ 2 ≤
          (PForm.listFormSize Δ + Δ.length + 150 * (M + 1)) ^ 2 :=
        Nat.pow_le_pow_left (by rw [hbf]; omega) 2
      have hC : 80 ≤ lieHilbertSchemaConst := by dsimp only [lieHilbertSchemaConst]; omega
      exact Nat.le_trans he (Nat.le_trans (Nat.mul_le_mul_left 80 hs) (Nat.mul_le_mul_right _ hC))
  | negSame α b hn ha =>
      have hα : α.size ≤ M := by
        have := Nat.le_trans (size_le_stateMaxSize hn) hτM; dsimp only [Form.size] at this; omega
      have hA := Nat.le_trans (formSize_formToPForm_le α) (Nat.mul_le_mul_left 5 hα)
      cases b with
      | true =>
          exact instLieSchema3Sub Γ₀ Δ lieSchNegT3
            (by decide) (formToPForm α) (formToPForm α) hA hA
            (hcov (.neg α, true) hn) (hcov (α, true) ha) (hcov (α, true) ha)
      | false =>
          exact instLieSchema3Sub Γ₀ Δ lieSchNegF3
            (by decide) (formToPForm α) (formToPForm α) hA hA
            (hcov (.neg α, false) hn) (hcov (α, false) ha) (hcov (α, false) ha)
  | andTrueLeft α β hab ha =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchAndTL3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.and α β, true) hab) (hcov (α, false) ha) (hcov (α, false) ha)
  | andTrueRight α β hab hb =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchAndTR3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.and α β, true) hab) (hcov (β, false) hb) (hcov (β, false) hb)
  | andFalse α β hab ha hb =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchAndF3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.and α β, false) hab) (hcov (α, true) ha) (hcov (β, true) hb)
  | orTrue α β hab ha hb =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchOrT3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.or α β, true) hab) (hcov (α, false) ha) (hcov (β, false) hb)
  | orFalseLeft α β hab ha =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchOrFL3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.or α β, false) hab) (hcov (α, true) ha) (hcov (α, true) ha)
  | orFalseRight α β hab hb =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchOrFR3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.or α β, false) hab) (hcov (β, true) hb) (hcov (β, true) hb)
  | impTrue α β hab ha hb =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchImpT3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.imp α β, true) hab) (hcov (α, true) ha) (hcov (β, false) hb)
  | impFalseLeft α β hab ha =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchImpFL3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.imp α β, false) hab) (hcov (α, false) ha) (hcov (α, false) ha)
  | impFalseRight α β hab hb =>
      obtain ⟨hA, hB⟩ := binSz hab rfl
      exact instLieSchema3Sub Γ₀ Δ lieSchImpFR3
        (by decide) (formToPForm α) (formToPForm β) hA hB
        (hcov (.imp α β, false) hab) (hcov (β, true) hb) (hcov (β, true) hb)

private theorem listFormSize_linear_bound (Δ : List PForm) (R M : Nat)
    (hΔR : Δ.length ≤ R) (hszΔ : PForm.listFormSize Δ ≤ Δ.length * (5 * M + 2)) :
    PForm.listFormSize Δ + Δ.length + 150 * (M + 1) ≤ 160 * (R + 1) * (M + 1) := by
  have h1 : PForm.listFormSize Δ + Δ.length ≤ R * (5 * M + 3) := by
    calc PForm.listFormSize Δ + Δ.length
        ≤ Δ.length * (5 * M + 2) + Δ.length := Nat.add_le_add_right hszΔ _
      _ = Δ.length * (5 * M + 3) := (Nat.mul_succ _ _).symm
      _ ≤ R * (5 * M + 3) := Nat.mul_le_mul_right _ hΔR
  have h2 : R * (5 * M + 3) + 150 * (M + 1) ≤ 160 * ((R + 1) * (M + 1)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
    have hRM : R * 5 * M = 5 * (R * M) := by rw [Nat.mul_comm R 5, Nat.mul_assoc]
    have h160 : 160 * R * M = 160 * (R * M) := Nat.mul_assoc 160 R M
    rw [hRM, h160]; omega
  rw [Nat.mul_assoc]; omega

private def compileTreeHilbertSub (Γ₀ : List PForm) (R M : Nat) :
    ∀ (T : ProverTree) (Δ : List PForm) (τ : LiarState),
      (∀ p ∈ τ, entryPForm p ∈ Δ ∨ entryPForm p ∈ Γ₀) →
      T.WinsFrom τ →
      Δ.length + T.rounds ≤ R →
      PForm.listFormSize Δ ≤ Δ.length * (5 * M + 2) →
      stateMaxSize τ ≤ M →
      T.maxFormSize ≤ M →
      { d : FDeriv Γ₀ (PForm.wrapImp Δ .bot) //
        d.treeSize ≤ (2 * T.leaves - 1) * (25600 * lieHilbertSchemaConst * (R + 1) ^ 2 * (M + 1) ^ 2) }
  | .leaf, Δ, τ, hcov, hw, hlen, hszΔ, hτM, _ => by
      let ⟨d₀, hleaf⟩ := lieWitness_to_hilbertWrapSub Γ₀ Δ τ M hτM hcov (extractLieWitness τ hw)
      have hΔR : Δ.length ≤ R := by dsimp only [ProverTree.rounds] at hlen; omega
      have hU := listFormSize_linear_bound Δ R M hΔR hszΔ
      have hsq : (PForm.listFormSize Δ + Δ.length + 150 * (M + 1)) ^ 2 ≤
          25600 * ((R + 1) ^ 2 * (M + 1) ^ 2) := by
        calc (PForm.listFormSize Δ + Δ.length + 150 * (M + 1)) ^ 2
            ≤ (160 * (R + 1) * (M + 1)) ^ 2 := Nat.pow_le_pow_left hU 2
          _ = 25600 * ((R + 1) ^ 2 * (M + 1) ^ 2) := by
              rw [Nat.mul_pow, Nat.mul_pow, show 160 ^ 2 = 25600 from rfl, Nat.mul_assoc]
      refine ⟨d₀, ?_⟩
      dsimp only [ProverTree.leaves]
      calc d₀.treeSize
          ≤ lieHilbertSchemaConst * (25600 * ((R + 1) ^ 2 * (M + 1) ^ 2)) :=
            Nat.le_trans hleaf (Nat.mul_le_mul_left _ hsq)
        _ = (2 * 1 - 1) * (25600 * lieHilbertSchemaConst * (R + 1) ^ 2 * (M + 1) ^ 2) := by
            rw [show 2 * 1 - 1 = 1 from rfl, Nat.one_mul]
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
  | .query θ t₀ t₁, Δ, τ, hcov, hw, hlen, hszΔ, hτM, hTM => by
      have hθM : θ.size ≤ M := Nat.le_trans (Nat.le_max_left _ _) hTM
      have ht₀M : t₀.maxFormSize ≤ M :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hTM
      have ht₁M : t₁.maxFormSize ≤ M :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hTM
      have hA : (formToPForm θ).formSize ≤ 5 * M :=
        Nat.le_trans (formSize_formToPForm_le θ) (Nat.mul_le_mul_left 5 hθM)
      have hlen₀ : (Δ ++ [(formToPForm θ).neg]).length + t₀.rounds ≤ R := by
        simp only [List.length_append, List.length_singleton]
        dsimp only [ProverTree.rounds] at hlen; omega
      have hlen₁ : (Δ ++ [formToPForm θ]).length + t₁.rounds ≤ R := by
        simp only [List.length_append, List.length_singleton]
        dsimp only [ProverTree.rounds] at hlen; omega
      have hszΔ₀ : PForm.listFormSize (Δ ++ [(formToPForm θ).neg]) ≤
          (Δ ++ [(formToPForm θ).neg]).length * (5 * M + 2) := by
        rw [PForm.listFormSize_append, List.length_append, List.length_singleton, Nat.add_mul,
          Nat.one_mul]
        have hs1 : PForm.listFormSize [(formToPForm θ).neg] = (formToPForm θ).formSize + 2 := by
          simp [PForm.listFormSize, PForm.formSize_neg]
        rw [hs1]; omega
      have hszΔ₁ : PForm.listFormSize (Δ ++ [formToPForm θ]) ≤
          (Δ ++ [formToPForm θ]).length * (5 * M + 2) := by
        rw [PForm.listFormSize_append, List.length_append, List.length_singleton, Nat.add_mul,
          Nat.one_mul]
        have hs1 : PForm.listFormSize [formToPForm θ] = (formToPForm θ).formSize := by
          simp [PForm.listFormSize]
        rw [hs1]; omega
      let ⟨d₀, ih₀⟩ := compileTreeHilbertSub Γ₀ R M t₀ (Δ ++ [(formToPForm θ).neg])
        ((θ, false) :: τ) (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
          · exact (hcov p hm).elim (fun h1 => Or.inl (List.mem_append_left _ h1)) Or.inr)
        hw.1 hlen₀ hszΔ₀ (by dsimp only [stateMaxSize]; exact Nat.max_le.mpr ⟨hθM, hτM⟩) ht₀M
      let ⟨d₁, ih₁⟩ := compileTreeHilbertSub Γ₀ R M t₁ (Δ ++ [formToPForm θ])
        ((θ, true) :: τ) (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
          · exact (hcov p hm).elim (fun h1 => Or.inl (List.mem_append_left _ h1)) Or.inr)
        hw.2 hlen₁ hszΔ₁ (by dsimp only [stateMaxSize]; exact Nat.max_le.mpr ⟨hθM, hτM⟩) ht₁M
      let e₀ := wrapImp_snoc Δ (formToPForm θ).neg .bot
      let e₁ : PForm.wrapImp (Δ ++ [formToPForm θ]) .bot = PForm.wrapImp Δ (formToPForm θ).neg :=
        wrapImp_snoc Δ (formToPForm θ) .bot
      let dc := applyWrapMP Γ₀ Δ (castFDeriv e₀ d₀) (castFDeriv e₁ d₁)
      refine ⟨dc, ?_⟩
      have hmp := applyWrapMP_treeSize_le Γ₀ Δ (castFDeriv e₀ d₀) (castFDeriv e₁ d₁)
      rw [castFDeriv_treeSize e₀, castFDeriv_treeSize e₁] at hmp
      have hΔR : Δ.length ≤ R := by dsimp only [ProverTree.rounds] at hlen; omega
      have hU := listFormSize_linear_bound Δ R M hΔR hszΔ
      have hK : PForm.listFormSize Δ + Δ.length + (formToPForm θ).neg.formSize +
          PForm.bot.formSize + 2 ≤ 160 * (R + 1) * (M + 1) := by
        simp only [PForm.formSize_neg, PForm.formSize]; omega
      have hsq : 80 * (PForm.listFormSize Δ + Δ.length + (formToPForm θ).neg.formSize +
          PForm.bot.formSize + 2) ^ 2 ≤
          25600 * lieHilbertSchemaConst * (R + 1) ^ 2 * (M + 1) ^ 2 := by
        have hp := Nat.pow_le_pow_left hK 2
        have h160 : (160 * (R + 1) * (M + 1)) ^ 2 = 25600 * ((R + 1) ^ 2 * (M + 1) ^ 2) := by
          rw [Nat.mul_pow, Nat.mul_pow, show 160 ^ 2 = 25600 from rfl, Nat.mul_assoc]
        rw [h160] at hp
        have hC : 80 ≤ lieHilbertSchemaConst := by dsimp only [lieHilbertSchemaConst]; omega
        calc 80 * _
            ≤ 80 * (25600 * ((R + 1) ^ 2 * (M + 1) ^ 2)) := Nat.mul_le_mul_left 80 hp
          _ ≤ lieHilbertSchemaConst * (25600 * ((R + 1) ^ 2 * (M + 1) ^ 2)) :=
              Nat.mul_le_mul_right _ hC
          _ = 25600 * lieHilbertSchemaConst * (R + 1) ^ 2 * (M + 1) ^ 2 := by
              simp only [Nat.mul_left_comm, Nat.mul_assoc]
      set B := 25600 * lieHilbertSchemaConst * (R + 1) ^ 2 * (M + 1) ^ 2
      have hpos₀ := t₀.leaves_pos; have hpos₁ := t₁.leaves_pos
      have hsum : (2 * t₀.leaves - 1) + (2 * t₁.leaves - 1) + 1 =
          2 * (t₀.leaves + t₁.leaves) - 1 := by omega
      dsimp only [ProverTree.leaves]
      have hdc : dc.treeSize ≤ (2 * t₀.leaves - 1) * B + (2 * t₁.leaves - 1) * B + 1 * B := by
        dsimp only [dc, B] at hmp ih₀ ih₁ hsq ⊢; omega
      calc dc.treeSize
          ≤ (2 * t₀.leaves - 1) * B + (2 * t₁.leaves - 1) * B + 1 * B := hdc
        _ = ((2 * t₀.leaves - 1) + (2 * t₁.leaves - 1) + 1) * B := by
            rw [Nat.add_mul, Nat.add_mul]
        _ = (2 * (t₀.leaves + t₁.leaves) - 1) * B := by rw [hsum]

/-- **Theorem 2A.2 (`proverTree_to_hilbert_fDeriv`, `100%` `[propext, Quot.sound]`):**
Compiles any winning `ProverTree` `T` starting from `initState hyps` into a tree-like Hilbert
Frege refutation `d : FDeriv (hyps.map formToPForm) .bot` with tree size bounded by
`51200 * lieHilbertSchemaConst * T.leaves * (T.rounds + 1) ^ 2 * (M + 1) ^ 2` where
`M := max (listMaxFormSize hyps) T.maxFormSize`. -/
def proverTree_to_hilbert_fDeriv (hyps : List Form) (T : ProverTree)
    (hw : T.WinsFrom (initState hyps)) :
    { d : FDeriv (hyps.map formToPForm) .bot //
      d.treeSize ≤ 51200 * lieHilbertSchemaConst * T.leaves * (T.rounds + 1) ^ 2 *
        (max (listMaxFormSize hyps) T.maxFormSize + 1) ^ 2 } := by
  have hcov : ∀ p ∈ initState hyps, entryPForm p ∈ ([] : List PForm) ∨
      entryPForm p ∈ hyps.map formToPForm := by
    intro p hp
    simp only [initState, List.mem_map] at hp
    obtain ⟨φ, hφ, rfl⟩ := hp
    exact Or.inr (List.mem_map_of_mem hφ)
  let ⟨d, hb⟩ := compileTreeHilbertSub (hyps.map formToPForm) T.rounds
    (max (listMaxFormSize hyps) T.maxFormSize) T [] (initState hyps) hcov hw
    (by simp) (by simp [PForm.listFormSize])
    (by rw [(initState_cedents hyps).2.2]; exact Nat.le_max_left _ _) (Nat.le_max_right _ _)
  refine ⟨d, Nat.le_trans hb ?_⟩
  set M1 := (max (listMaxFormSize hyps) T.maxFormSize + 1) ^ 2
  set R1 := (T.rounds + 1) ^ 2
  have h51 : (2 * T.leaves) * (25600 * lieHilbertSchemaConst * R1 * M1) =
      51200 * lieHilbertSchemaConst * T.leaves * R1 * M1 := by
    have h2 : 2 * 25600 = 51200 := rfl
    calc (2 * T.leaves) * (25600 * lieHilbertSchemaConst * R1 * M1)
        = (2 * 25600) * (lieHilbertSchemaConst * T.leaves * R1 * M1) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 51200 * lieHilbertSchemaConst * T.leaves * R1 * M1 := by
            rw [h2]; simp only [Nat.mul_assoc]
  exact h51 ▸ Nat.mul_le_mul_right _ (by omega)

/-! ### Theorem 2A.3: Game → Bounded-Depth `AC0FregeRefutation` -/

/-- Maximum clause literal count across a `CNF n`. -/
def maxClauseLen {n : Nat} : CNF n → Nat
  | [] => 0
  | c :: cs => max c.length (maxClauseLen cs)

private theorem length_le_maxClauseLen {n : Nat} {c : Clause n} :
    ∀ {cnf : CNF n}, c ∈ cnf → c.length ≤ maxClauseLen cnf
  | [], h => by cases h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (length_le_maxClauseLen hm) (Nat.le_max_right _ _)

/-- Depth-and-width-budgeted `AC0Frege` derivability over `cnf` (extending `BussFregePHP.DerivesL`
with explicit alternation-depth tracking `∀ s ∈ ext, s.sequent.depth ≤ d`). -/
def DerivesDepthL {n : Nat} (cnf : CNF n) (d : Nat) (avail : List (AC0Sequent n)) (w : Nat)
    (Ss : List (AC0Sequent n)) (k : Nat) : Prop :=
  ∀ pre : List (AC0FregeStep n), ac0FregeStepsValid cnf [] pre = true →
    (∀ A ∈ avail, A ∈ pre.map AC0FregeStep.sequent) →
    ∃ ext : List (AC0FregeStep n),
      ac0FregeStepsValid cnf [] (pre ++ ext) = true ∧ ext.length ≤ k ∧
      (∀ s ∈ ext, s.sequent.depth ≤ d ∧ s.sequent.size ≤ w) ∧
      ∀ S ∈ Ss, S ∈ (pre ++ ext).map AC0FregeStep.sequent

/-- Single-sequent depth-and-width-budgeted `AC0Frege` derivability. -/
abbrev DerivesDepth {n : Nat} (cnf : CNF n) (d : Nat) (avail : List (AC0Sequent n)) (w : Nat)
    (S : AC0Sequent n) (k : Nat) : Prop :=
  DerivesDepthL cnf d avail w [S] k

private theorem DerivesDepthL.nil {n : Nat} {cnf : CNF n} {d w : Nat}
    {avail : List (AC0Sequent n)} : DerivesDepthL cnf d avail w [] 0 := by
  intro pre hpre _
  refine ⟨[], ?_, Nat.le_refl _, (fun _ hs => nomatch hs), (fun _ hS => nomatch hS)⟩
  rw [List.append_nil]; exact hpre

private theorem DerivesDepthL.steps_le {n : Nat} {cnf : CNF n} {d w k k' : Nat}
    {avail Ss : List (AC0Sequent n)} (h : DerivesDepthL cnf d avail w Ss k) (hk : k ≤ k') :
    DerivesDepthL cnf d avail w Ss k' := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hds, hm⟩ := h pre hpre hav
  exact ⟨ext, hv, Nat.le_trans hl hk, hds, hm⟩

private theorem DerivesDepthL.append {n : Nat} {cnf : CNF n} {d w k₁ k₂ : Nat}
    {avail Ss Ts : List (AC0Sequent n)}
    (h₁ : DerivesDepthL cnf d avail w Ss k₁) (h₂ : DerivesDepthL cnf d avail w Ts k₂) :
    DerivesDepthL cnf d avail w (Ss ++ Ts) (k₁ + k₂) := by
  intro pre hpre hav
  obtain ⟨e₁, hv₁, hl₁, hds₁, hm₁⟩ := h₁ pre hpre hav
  obtain ⟨e₂, hv₂, hl₂, hds₂, hm₂⟩ := h₂ (pre ++ e₁) hv₁ (fun A hA => by
    rw [List.map_append]; exact List.mem_append_left _ (hav A hA))
  refine ⟨e₁ ++ e₂, by rw [← List.append_assoc]; exact hv₂,
    by rw [List.length_append]; omega, fun s hs => ?_, fun S hS => ?_⟩
  · rcases List.mem_append.mp hs with h | h
    · exact hds₁ s h
    · exact hds₂ s h
  · rw [← List.append_assoc]
    rcases List.mem_append.mp hS with h | h
    · rw [List.map_append]; exact List.mem_append_left _ (hm₁ S h)
    · exact hm₂ S h

private theorem DerivesDepthL.cons {n : Nat} {cnf : CNF n} {d w k₁ k₂ : Nat}
    {avail : List (AC0Sequent n)} {S : AC0Sequent n} {Ss : List (AC0Sequent n)}
    (h₁ : DerivesDepth cnf d avail w S k₁) (h₂ : DerivesDepthL cnf d avail w Ss k₂) :
    DerivesDepthL cnf d avail w (S :: Ss) (k₁ + k₂) :=
  DerivesDepthL.append h₁ h₂

private theorem DerivesDepthL.step {n : Nat} {cnf : CNF n} {d w k : Nat}
    {avail Ss : List (AC0Sequent n)} (S : AC0Sequent n)
    (h : DerivesDepthL cnf d avail w Ss k)
    (hstep : ∀ tr : List (AC0Sequent n), (∀ T ∈ Ss, T ∈ tr) →
      ∃ s : AC0FregeStep n, s.isValid cnf tr = true ∧ s.sequent = S)
    (hd : S.depth ≤ d) (hw : S.size ≤ w) : DerivesDepth cnf d avail w S (k + 1) := by
  intro pre hpre hav
  obtain ⟨ext, hv, hl, hds, hm⟩ := h pre hpre hav
  obtain ⟨s, hsv, hseq⟩ := hstep _ hm
  refine ⟨ext ++ [s], ?_, by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · rw [← List.append_assoc, ac0FregeStepsValid_append, hv, Bool.true_and,
      BussFregePHP.ac0FregeRun_nil_eq_map]
    simp only [ac0FregeStepsValid, hsv, Bool.and_self]
  · intro t ht
    rcases List.mem_append.mp ht with h' | h'
    · exact hds t h'
    · rw [List.mem_singleton.mp h', hseq]; exact ⟨hd, hw⟩
  · intro T hT
    rw [List.mem_singleton.mp hT, ← List.append_assoc, List.map_append, List.map_singleton, hseq]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

private theorem DerivesDepth.structRaw {n : Nat} {cnf : CNF n} {d w k : Nat}
    {avail : List (AC0Sequent n)} {S : AC0Sequent n} {Γ' Δ' : List (AC02Formula n)}
    (h : DerivesDepth cnf d avail w S k)
    (hΓ : ∀ x ∈ S.lhs, x ∈ Γ') (hΔ : ∀ x ∈ S.rhs, x ∈ Δ')
    (hxΓ : Γ'.all AC02Formula.hasNoXor = true) (hxΔ : Δ'.all AC02Formula.hasNoXor = true)
    (hd : (⟨Γ', Δ'⟩ : AC0Sequent n).depth ≤ d) (hw : (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ w) :
    DerivesDepth cnf d avail w ⟨Γ', Δ'⟩ (k + 1) := by
  refine DerivesDepthL.step _ h (fun tr htr => ?_) hd hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr S (List.mem_singleton.mpr rfl))
  refine ⟨.struct i Γ' Δ', ?_, rfl⟩
  simp only [AC0FregeStep.isValid, hi, Bool.and_eq_true]
  exact ⟨⟨⟨(listSubsetBool_ac0_eq_true_iff _ _).mpr hΓ,
    (listSubsetBool_ac0_eq_true_iff _ _).mpr hΔ⟩, hxΓ⟩, hxΔ⟩

private theorem DerivesDepth.cutRaw {n : Nat} {cnf : CNF n} {d w k₁ k₂ : Nat}
    {avail : List (AC0Sequent n)} {Γ Δ : List (AC02Formula n)} (φ : AC02Formula n)
    (h₁ : DerivesDepth cnf d avail w ⟨Γ, φ :: Δ⟩ k₁)
    (h₂ : DerivesDepth cnf d avail w ⟨φ :: Γ, Δ⟩ k₂)
    (hd : (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d) (hw : (⟨Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    DerivesDepth cnf d avail w ⟨Γ, Δ⟩ (k₁ + k₂ + 1) := by
  refine DerivesDepthL.step _ (DerivesDepthL.cons h₁ h₂) (fun tr htr => ?_) hd hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem
    (htr _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
  refine ⟨.cut i j φ Γ Δ, ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hi, hj⟩

private theorem DerivesDepth.axRaw {n : Nat} {cnf : CNF n} {d w : Nat}
    {avail : List (AC0Sequent n)} (φ : AC02Formula n) (hx : φ.hasNoXor = true)
    (hd : φ.depth ≤ d) (hw : 2 * φ.size + 1 ≤ w) :
    DerivesDepth cnf d avail w ⟨[φ], [φ]⟩ 1 := by
  refine DerivesDepthL.step _ DerivesDepthL.nil (fun _ _ => ⟨.ax φ, hx, rfl⟩) ?_ ?_
  · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega

private theorem foldl_max_depth_le {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc d : Nat),
      acc ≤ d → (∀ S ∈ l, S.depth ≤ d) → l.foldl (fun a S => max a S.depth) acc ≤ d
  | [], _, _, hacc, _ => hacc
  | S :: ss, acc, d, hacc, hall =>
      foldl_max_depth_le ss (max acc S.depth) d
        (Nat.max_le.mpr ⟨hacc, hall S List.mem_cons_self⟩)
        (fun T hT => hall T (List.mem_cons_of_mem S hT))

private theorem DerivesDepth.toAC0Refutation {n : Nat} {cnf : CNF n} {d w k : Nat}
    (h : DerivesDepth cnf d [] w ⟨[], []⟩ k) :
    ∃ π : AC0FregeRefutation cnf d, π.symbolSize ≤ k * w + 2 := by
  obtain ⟨ext, hv, hl, hds, hm⟩ := h [] rfl (fun _ hA => by cases hA)
  rw [List.nil_append] at hv hm
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (hm _ (List.mem_singleton.mpr rfl))
  have hfin : (AC0FregeStep.struct i [] [] : AC0FregeStep n).isValid cnf
      (ext.map AC0FregeStep.sequent) = true := by
    simp only [AC0FregeStep.isValid, hi, Bool.and_eq_true]
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hvalid : ac0FregeStepsValid cnf [] (ext ++ [AC0FregeStep.struct i [] []]) = true := by
    rw [ac0FregeStepsValid_append, hv, Bool.true_and, BussFregePHP.ac0FregeRun_nil_eq_map]
    simp only [ac0FregeStepsValid, hfin, Bool.and_self]
  have hrun : ac0FregeRun [] (ext ++ [AC0FregeStep.struct i [] []]) =
      ext.map AC0FregeStep.sequent ++ [⟨[], []⟩] := by
    rw [BussFregePHP.ac0FregeRun_nil_eq_map, List.map_append]; rfl
  refine ⟨{
    steps := ext ++ [AC0FregeStep.struct i [] []]
    valid := hvalid
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      rw [hrun, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    depth_le := by
      rw [hrun]
      refine foldl_max_depth_le _ 0 d (Nat.zero_le d) fun S hS => ?_
      rcases List.mem_append.mp hS with h1 | h2
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h1
        exact (hds s hs).1
      · rw [List.mem_singleton.mp h2]; exact Nat.zero_le d
    no_xor := List.all_eq_true.mpr
      (BussFregePHP.stepsValid_hasNoXor cnf _ [] hvalid (fun _ h0 => nomatch h0))
  }, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize]
  rw [hrun, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsz := BussFregePHP.foldl_size_le w (ext.map AC0FregeStep.sequent) 0 fun S hS => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
    exact (hds s hs).2
  rw [List.length_map] at hsz
  have hm := Nat.mul_le_mul_right w hl
  have hempty : (⟨[], []⟩ : AC0Sequent n).size = 1 := rfl
  rw [hempty]; omega

private theorem exists_andR_idxs {n : Nat} (tr : List (AC0Sequent n))
    (Γ Δ : List (AC02Formula n)) :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, (⟨Γ, f :: Δ⟩ : AC0Sequent n) ∈ tr) →
      ∃ idxs : List Nat, idxs.length = fs.length ∧
        ∀ p ∈ idxs.zip fs, tr[p.1]? = some ⟨Γ, p.2 :: Δ⟩
  | [], _ => ⟨[], rfl, fun _ hp => by cases hp⟩
  | f :: fs, h => by
      obtain ⟨idxs, hl, ha⟩ :=
        exists_andR_idxs tr Γ Δ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (h f List.mem_cons_self)
      refine ⟨i :: idxs, by simp only [List.length_cons, hl], fun p hp => ?_⟩
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hi
      · exact ha p hp'

private theorem litToAC02_depth_size {n : Nat} (l : Lit n) :
    (litToAC02 l).depth = 0 ∧ (litToAC02 l).size ≤ 2 ∧ (litToAC02 l).hasNoXor = true := by
  rcases l with ⟨v, (_ | _)⟩ <;> exact ⟨rfl, by dsimp [litToAC02, AC02Formula.size]; omega, rfl⟩

private theorem clauseToAC02_depth_size {n : Nat} (c : Clause n) :
    (clauseToAC02 c).depth = 1 ∧ (clauseToAC02 c).size ≤ 2 * c.length + 1 ∧
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.depth, AC02Formula.size, AC02Formula.hasNoXor]
  have hd : AC02Formula.depth.maxDepth (c.map litToAC02) ≤ 0 :=
    maxDepth_le_of_forall _ fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
      exact Nat.le_of_eq (litToAC02_depth_size l).1
  have hs : ∀ xs : Clause n, AC02Formula.size.sumSize (xs.map litToAC02) ≤ 2 * xs.length := by
    intro xs; induction xs with
    | nil => exact Nat.zero_le _
    | cons l ls ih =>
        have h1 := (litToAC02_depth_size l).2.1
        simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]; omega
  rw [allNoXor_eq_list_all, List.all_map]
  refine ⟨by omega, by have := hs c; omega,
    List.all_eq_true.mpr fun l _ => (litToAC02_depth_size l).2.2⟩

private theorem DerivesDepth.clauseForm {n : Nat} {cnf : CNF n} {d w : Nat}
    {avail : List (AC0Sequent n)} {c : Clause n} (hc : c ∈ cnf)
    (hd : 1 ≤ d) (hw : 6 * c.length + 8 ≤ w) :
    DerivesDepth cnf d avail w ⟨[], [formToAC02 n (clauseToForm c)]⟩ 5 := by
  have hcl := clauseToAC02_depth_size c
  have hhyp : DerivesDepth cnf d avail w ⟨[], [clauseToAC02 c]⟩ 1 := by
    refine DerivesDepthL.step _ DerivesDepthL.nil (fun _ _ => ⟨.hyp c, decide_eq_true hc, rfl⟩) ?_ ?_
    · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
    · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
  rcases c with _ | ⟨l₁, _ | ⟨l₂, rest⟩⟩
  · have hcf : formToAC02 n (clauseToForm ([] : Clause n)) = .const false := by
      simp only [clauseToForm, List.map_nil]; rw [balancedOr, formToAC02]
    have hc0_d : (clauseToAC02 ([] : Clause n)).depth = 1 := rfl
    have hc0_s : (clauseToAC02 ([] : Clause n)).size = 1 := rfl
    rw [hcf]
    have hor : DerivesDepth cnf d avail w ⟨[clauseToAC02 []], [.const false]⟩ 1 := by
      refine DerivesDepthL.step _ DerivesDepthL.nil (fun _ _ =>
        ⟨.orL [] [] [] [.const false], rfl, rfl⟩) ?_ ?_
      · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
        rw [hc0_d]; omega
      · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        rw [hc0_s]; omega
    have hwk : DerivesDepth cnf d avail w ⟨[], [clauseToAC02 [], .const false]⟩ 2 :=
      DerivesDepth.structRaw hhyp (fun _ h => by cases h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) rfl rfl
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
            rw [hc0_d]; omega)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
            rw [hc0_s]; omega)
    exact (DerivesDepth.cutRaw (clauseToAC02 []) hwk hor
      (by dsimp only [AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size, AC02Formula.size.sumSize]; omega)).steps_le
      (by omega)
  · have hcf : formToAC02 n (clauseToForm [l₁]) = litToAC02 l₁ := by
      dsimp only [clauseToForm, List.map_singleton]; rw [balancedOr, formToAC02_litToForm]
    rw [hcf]
    have hl₁ := litToAC02_depth_size l₁
    have hax : DerivesDepth cnf d avail w ⟨[litToAC02 l₁], [litToAC02 l₁]⟩ 1 :=
      DerivesDepth.axRaw (w := w) (litToAC02 l₁) hl₁.2.2 (by omega) (by omega)
    have hor : DerivesDepth cnf d avail w ⟨[clauseToAC02 [l₁]], [litToAC02 l₁]⟩ 2 := by
      refine DerivesDepthL.step _ hax (fun tr htr => ?_) ?_ ?_
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
        exact ⟨.orL [i] [litToAC02 l₁] [] [litToAC02 l₁],
          by simp [AC0FregeStep.isValid, hl₁.2.2, hi], rfl⟩
      · dsimp only [AC0Sequent.depth, clauseToAC02, List.map_singleton, AC02Formula.depth,
          AC02Formula.depth.maxDepth]; omega
      · dsimp only [AC0Sequent.size, clauseToAC02, List.map_singleton, AC02Formula.size,
          AC02Formula.size.sumSize]; omega
    have hwk : DerivesDepth cnf d avail w ⟨[], [clauseToAC02 [l₁], litToAC02 l₁]⟩ 2 :=
      DerivesDepth.structRaw hhyp (fun _ h => by cases h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        rfl (by simp [hcl.2.2, hl₁.2.2])
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            simp only [List.length_singleton] at hcl hw; omega)
    exact DerivesDepth.cutRaw (clauseToAC02 [l₁]) hwk hor
      (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  · rw [formToAC02_clauseToForm (by simp)]
    exact hhyp.steps_le (by omega)

private theorem formToAC02_and_cases (n : Nat) (χ : Form) :
    collectAndForms χ = [χ] ∨
    formToAC02 n χ = .andList ((collectAndForms χ).map (formToAC02 n)) := by
  cases χ with
  | and α β => exact Or.inr (formToAC02_and n α β)
  | _ => exact Or.inl rfl

private theorem formToAC02_or_cases (n : Nat) (χ : Form) :
    collectOrForms χ = [χ] ∨
    formToAC02 n χ = .orList ((collectOrForms χ).map (formToAC02 n)) := by
  cases χ with
  | or α β => exact Or.inr (formToAC02_or n α β)
  | _ => exact Or.inl rfl

private theorem ac0_andL_mem {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    {fs : List (AC02Formula n)} {g : AC02Formula n} (hg : g ∈ fs)
    (hx : fs.all AC02Formula.hasNoXor = true)
    (hd : (AC02Formula.andList fs).depth ≤ d)
    (hw : 2 * (AC02Formula.andList fs).size + 2 ≤ w) :
    DerivesDepth cnf d avail w ⟨[.andList fs], [g]⟩ 2 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgj_sz : fs[j].size ≤ AC02Formula.size.sumSize fs := sumSize_ge_mem (List.getElem_mem hj)
  have hgj_dp : fs[j].depth ≤ d := by
    have := depth_le_maxDepth_of_mem (List.getElem_mem hj)
    dsimp only [AC02Formula.depth] at hd; omega
  have hgj_x : fs[j].hasNoXor = true := List.all_eq_true.mp hx _ (List.getElem_mem hj)
  have hax : DerivesDepth cnf d avail w ⟨[fs[j]], [fs[j]]⟩ 1 :=
    DerivesDepth.axRaw (w := w) fs[j] hgj_x hgj_dp (by dsimp only [AC02Formula.size] at hw; omega)
  refine DerivesDepthL.step _ hax (fun tr htr => ?_) ?_ ?_
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
    refine ⟨.andL i j fs [] [fs[j]], ?_, rfl⟩
    simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hx,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact ⟨⟨hj, trivial⟩, hi⟩
  · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega

private theorem ac0_orR_mem {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    {fs : List (AC02Formula n)} {g : AC02Formula n} (hg : g ∈ fs)
    (hx : fs.all AC02Formula.hasNoXor = true)
    (hd : (AC02Formula.orList fs).depth ≤ d)
    (hw : 2 * (AC02Formula.orList fs).size + 2 ≤ w) :
    DerivesDepth cnf d avail w ⟨[g], [.orList fs]⟩ 2 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgj_sz : fs[j].size ≤ AC02Formula.size.sumSize fs := sumSize_ge_mem (List.getElem_mem hj)
  have hgj_dp : fs[j].depth ≤ d := by
    have := depth_le_maxDepth_of_mem (List.getElem_mem hj)
    dsimp only [AC02Formula.depth] at hd; omega
  have hgj_x : fs[j].hasNoXor = true := List.all_eq_true.mp hx _ (List.getElem_mem hj)
  have hax : DerivesDepth cnf d avail w ⟨[fs[j]], [fs[j]]⟩ 1 :=
    DerivesDepth.axRaw (w := w) fs[j] hgj_x hgj_dp (by dsimp only [AC02Formula.size] at hw; omega)
  refine DerivesDepthL.step _ hax (fun tr htr => ?_) ?_ ?_
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
    refine ⟨.orR i j fs [fs[j]] [], ?_, rfl⟩
    simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hx,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact ⟨⟨hj, trivial⟩, hi⟩
  · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hw ⊢; omega

private theorem derivesDepthL_map {n : Nat} {cnf : CNF n} {d w k₀ : Nat}
    {avail : List (AC0Sequent n)} (f : AC02Formula n → AC0Sequent n) :
    ∀ (xs : List (AC02Formula n)),
      (∀ g ∈ xs, DerivesDepth cnf d avail w (f g) k₀) →
      DerivesDepthL cnf d avail w (xs.map f) (xs.length * k₀)
  | [], _ => by simp only [List.map_nil, List.length_nil, Nat.zero_mul]; exact DerivesDepthL.nil
  | g :: gs, h => by
      have h1 := h g List.mem_cons_self
      have h2 := derivesDepthL_map f gs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simpa only [List.map_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm k₀] using
        DerivesDepthL.cons h1 h2

private theorem ac0_andR_list {n : Nat} {cnf : CNF n} {d w k₀ : Nat}
    {avail : List (AC0Sequent n)} (Γ Δ fs : List (AC02Formula n))
    (hxΓ : Γ.all AC02Formula.hasNoXor = true) (hxΔ : Δ.all AC02Formula.hasNoXor = true)
    (hall : ∀ g ∈ fs, DerivesDepth cnf d avail w ⟨Γ, g :: Δ⟩ k₀)
    (hd : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).size ≤ w) :
    DerivesDepth cnf d avail w ⟨Γ, .andList fs :: Δ⟩ (fs.length * k₀ + 1) := by
  refine DerivesDepthL.step _ (derivesDepthL_map (fun g => ⟨Γ, g :: Δ⟩) fs hall)
    (fun tr htr => ?_) hd hw
  obtain ⟨idxs, hl, ha⟩ := exists_andR_idxs tr Γ Δ fs
    (fun g hg => htr _ (List.mem_map_of_mem hg))
  refine ⟨.andR idxs fs Γ Δ, ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨hl, List.all_eq_true.mp hxΓ⟩, List.all_eq_true.mp hxΔ⟩, ha⟩

private theorem ac0_orL_list {n : Nat} {cnf : CNF n} {d w k₀ : Nat}
    {avail : List (AC0Sequent n)} (Γ Δ fs : List (AC02Formula n))
    (hxΓ : Γ.all AC02Formula.hasNoXor = true) (hxΔ : Δ.all AC02Formula.hasNoXor = true)
    (hall : ∀ g ∈ fs, DerivesDepth cnf d avail w ⟨g :: Γ, Δ⟩ k₀)
    (hd : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).depth ≤ d)
    (hw : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ w) :
    DerivesDepth cnf d avail w ⟨.orList fs :: Γ, Δ⟩ (fs.length * k₀ + 1) := by
  refine DerivesDepthL.step _ (derivesDepthL_map (fun g => ⟨g :: Γ, Δ⟩) fs hall)
    (fun tr htr => ?_) hd hw
  obtain ⟨idxs, hl, ha⟩ := BussFregePHP.exists_premise_idxs tr Γ Δ fs
    (fun g hg => htr _ (List.mem_map_of_mem hg))
  refine ⟨.orL idxs fs Γ Δ, ?_, rfl⟩
  simp only [AC0FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨hl, List.all_eq_true.mp hxΓ⟩, List.all_eq_true.mp hxΔ⟩, ha⟩

private theorem length_collectAndForms_le : ∀ φ : Form, (collectAndForms φ).length ≤ φ.size
  | .and α β => by
      have h1 := length_collectAndForms_le α; have h2 := length_collectAndForms_le β
      simp only [collectAndForms, List.length_append, Form.size]; omega
  | .var _ | .bot | .neg _ | .or _ _ | .imp _ _ => by
      simp only [collectAndForms, Form.size, List.length_singleton]; omega

private theorem length_collectOrForms_le : ∀ φ : Form, (collectOrForms φ).length ≤ φ.size
  | .or α β => by
      have h1 := length_collectOrForms_le α; have h2 := length_collectOrForms_le β
      simp only [collectOrForms, List.length_append, Form.size]; omega
  | .var _ | .bot | .neg _ | .and _ _ | .imp _ _ => by
      simp only [collectOrForms, Form.size, List.length_singleton]; omega

private theorem ac0_and_member {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (src : Form) (g : AC02Formula n) (hg : g ∈ (collectAndForms src).map (formToAC02 n))
    (hd : src.altDepth ≤ d) (hw : 4 * src.size + 2 ≤ w) :
    DerivesDepth cnf d avail w ⟨[formToAC02 n src], [g]⟩ 2 := by
  rcases formToAC02_and_cases n src with h1 | h2
  · rw [h1, List.map_singleton] at hg
    rw [List.mem_singleton.mp hg]
    have hsz := formToAC02_size_le n src
    exact (DerivesDepth.axRaw (w := w) (formToAC02 n src) (formToAC02_hasNoXor n src)
      (Nat.le_trans (formToAC02_depth_le n src) hd) (by omega)).steps_le (by omega)
  · have hxL : ((collectAndForms src).map (formToAC02 n)).all AC02Formula.hasNoXor = true :=
      List.all_eq_true.mpr fun u hu => by
        obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hu; exact formToAC02_hasNoXor n δ
    have hdL : (AC02Formula.andList ((collectAndForms src).map (formToAC02 n))).depth ≤ d := by
      rw [← h2]; exact Nat.le_trans (formToAC02_depth_le n src) hd
    have hsL : (AC02Formula.andList ((collectAndForms src).map (formToAC02 n))).size ≤
        2 * src.size := by rw [← h2]; exact formToAC02_size_le n src
    rw [h2]; exact ac0_andL_mem hg hxL hdL (by omega)

private theorem ac0_or_member {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (dst : Form) (g : AC02Formula n) (hg : g ∈ (collectOrForms dst).map (formToAC02 n))
    (hd : dst.altDepth ≤ d) (hw : 4 * dst.size + 2 ≤ w) :
    DerivesDepth cnf d avail w ⟨[g], [formToAC02 n dst]⟩ 2 := by
  rcases formToAC02_or_cases n dst with h1 | h2
  · rw [h1, List.map_singleton] at hg
    rw [List.mem_singleton.mp hg]
    have hsz := formToAC02_size_le n dst
    exact (DerivesDepth.axRaw (w := w) (formToAC02 n dst) (formToAC02_hasNoXor n dst)
      (Nat.le_trans (formToAC02_depth_le n dst) hd) (by omega)).steps_le (by omega)
  · have hxL : ((collectOrForms dst).map (formToAC02 n)).all AC02Formula.hasNoXor = true :=
      List.all_eq_true.mpr fun u hu => by
        obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hu; exact formToAC02_hasNoXor n δ
    have hdL : (AC02Formula.orList ((collectOrForms dst).map (formToAC02 n))).depth ≤ d := by
      rw [← h2]; exact Nat.le_trans (formToAC02_depth_le n dst) hd
    have hsL : (AC02Formula.orList ((collectOrForms dst).map (formToAC02 n))).size ≤
        2 * dst.size := by rw [← h2]; exact formToAC02_size_le n dst
    rw [h2]; exact ac0_orR_mem hg hxL hdL (by omega)

private theorem ac0_and_elim {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (α β target : Form)
    (hsub : ∀ χ ∈ collectAndForms target, χ ∈ collectAndForms α ++ collectAndForms β)
    (htsz : target.size ≤ (Form.and α β).size)
    (htdp : target.altDepth ≤ d)
    (hd : (Form.and α β).altDepth ≤ d) (hw : 6 * (Form.and α β).size + 4 ≤ w) :
    DerivesDepth cnf d avail w ⟨[formToAC02 n (.and α β)], [formToAC02 n target]⟩
      (2 * target.size + 1) := by
  have hmem : ∀ g ∈ (collectAndForms target).map (formToAC02 n),
      DerivesDepth cnf d avail w ⟨[formToAC02 n (.and α β)], [g]⟩ 2 := fun g hg => by
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hg
    exact ac0_and_member (.and α β) _ (List.mem_map_of_mem (hsub χ hχ)) hd (by omega)
  rcases formToAC02_and_cases n target with h1 | h2
  · have hm : formToAC02 n target ∈ (collectAndForms target).map (formToAC02 n) := by
      rw [h1]; exact List.mem_cons_self
    have hpos := target.size_pos
    exact (hmem _ hm).steps_le (by omega)
  · have hl := length_collectAndForms_le target
    have hsz_ab := formToAC02_size_le n (.and α β)
    have hdp_ab := Nat.le_trans (formToAC02_depth_le n (.and α β)) hd
    have hsz_t : (AC02Formula.andList ((collectAndForms target).map (formToAC02 n))).size ≤
        2 * target.size := by rw [← h2]; exact formToAC02_size_le n target
    have hdp_t : (AC02Formula.andList ((collectAndForms target).map (formToAC02 n))).depth ≤ d := by
      rw [← h2]; exact Nat.le_trans (formToAC02_depth_le n target) htdp
    rw [h2]
    refine (ac0_andR_list [formToAC02 n (.and α β)] [] ((collectAndForms target).map (formToAC02 n))
      (List.all_eq_true.mpr fun x hx => List.mem_singleton.mp hx ▸ formToAC02_hasNoXor n (.and α β))
      rfl hmem ?_ ?_).steps_le ?_
    · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
    · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
    · simp only [List.length_map]; omega

private theorem ac0_or_intro {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (α β src : Form)
    (hsub : ∀ χ ∈ collectOrForms src, χ ∈ collectOrForms α ++ collectOrForms β)
    (hssz : src.size ≤ (Form.or α β).size)
    (hsdp : src.altDepth ≤ d)
    (hd : (Form.or α β).altDepth ≤ d) (hw : 6 * (Form.or α β).size + 4 ≤ w) :
    DerivesDepth cnf d avail w ⟨[formToAC02 n src], [formToAC02 n (.or α β)]⟩
      (2 * src.size + 1) := by
  have hmem : ∀ g ∈ (collectOrForms src).map (formToAC02 n),
      DerivesDepth cnf d avail w ⟨[g], [formToAC02 n (.or α β)]⟩ 2 := fun g hg => by
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hg
    exact ac0_or_member (.or α β) _ (List.mem_map_of_mem (hsub χ hχ)) hd (by omega)
  rcases formToAC02_or_cases n src with h1 | h2
  · have hm : formToAC02 n src ∈ (collectOrForms src).map (formToAC02 n) := by
      rw [h1]; exact List.mem_cons_self
    have hpos := src.size_pos
    exact (hmem _ hm).steps_le (by omega)
  · have hl := length_collectOrForms_le src
    have hsz_ab := formToAC02_size_le n (.or α β)
    have hdp_ab := Nat.le_trans (formToAC02_depth_le n (.or α β)) hd
    have hsz_s : (AC02Formula.orList ((collectOrForms src).map (formToAC02 n))).size ≤
        2 * src.size := by rw [← h2]; exact formToAC02_size_le n src
    have hdp_s : (AC02Formula.orList ((collectOrForms src).map (formToAC02 n))).depth ≤ d := by
      rw [← h2]; exact Nat.le_trans (formToAC02_depth_le n src) hsdp
    rw [h2]
    refine (ac0_orL_list [] [formToAC02 n (.or α β)] ((collectOrForms src).map (formToAC02 n))
      rfl (List.all_eq_true.mpr fun x hx => List.mem_singleton.mp hx ▸ formToAC02_hasNoXor n (.or α β))
      hmem ?_ ?_).steps_le ?_
    · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
    · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
    · simp only [List.length_map]; omega

private theorem ac0_and_intro {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (α β : Form) (hd : (Form.and α β).altDepth ≤ d) (hw : 6 * (Form.and α β).size + 4 ≤ w) :
    DerivesDepth cnf d avail w ⟨[formToAC02 n α, formToAC02 n β], [formToAC02 n (.and α β)]⟩
      (3 * (Form.and α β).size) := by
  set A := formToAC02 n α
  set B := formToAC02 n β
  set fs := (collectAndForms α ++ collectAndForms β).map (formToAC02 n)
  have hα_dp : α.altDepth ≤ d := Nat.le_trans (Form.altDepth_left_le_and α β) hd
  have hβ_dp : β.altDepth ≤ d := Nat.le_trans (Form.altDepth_right_le_and α β) hd
  have hA_dp : A.depth ≤ d := Nat.le_trans (formToAC02_depth_le n α) hα_dp
  have hB_dp : B.depth ≤ d := Nat.le_trans (formToAC02_depth_le n β) hβ_dp
  have hA_sz : A.size ≤ 2 * α.size := formToAC02_size_le n α
  have hB_sz : B.size ≤ 2 * β.size := formToAC02_size_le n β
  have hxAB : ([A, B] : List (AC02Formula n)).all AC02Formula.hasNoXor = true := by
    simp [A, B, formToAC02_hasNoXor]
  have side : ∀ (χ : Form), χ.altDepth ≤ d → χ.size ≤ α.size + β.size →
      formToAC02 n χ ∈ ([A, B] : List (AC02Formula n)) →
      ∀ g ∈ (collectAndForms χ).map (formToAC02 n),
        DerivesDepth cnf d avail w ⟨[A, B], [g]⟩ 3 := fun χ hχd hχs hχm g hg => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hg
    have hγs : (formToAC02 n γ).size ≤ 2 * χ.size :=
      Nat.le_trans (formToAC02_size_le n γ) (Nat.mul_le_mul_left 2 (size_mem_collectAndForms hγ))
    have hγd : (formToAC02 n γ).depth ≤ d :=
      Nat.le_trans (formToAC02_depth_le n γ)
        (Nat.le_trans ((collectAndForms_altDepth_aux χ).2 γ hγ) hχd)
    have h0 : DerivesDepth cnf d avail w ⟨[formToAC02 n χ], [formToAC02 n γ]⟩ 2 :=
      ac0_and_member χ (formToAC02 n γ) hg hχd (by dsimp only [Form.size] at hw; omega)
    exact DerivesDepth.structRaw (S := ⟨[formToAC02 n χ], [formToAC02 n γ]⟩) h0
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hχm) (fun _ hx => hx)
      hxAB (by simp [formToAC02_hasNoXor])
      (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          dsimp only [Form.size] at hw; omega)
  have hall : ∀ g ∈ fs, DerivesDepth cnf d avail w ⟨[A, B], [g]⟩ 3 := fun g hg => by
    dsimp only [fs] at hg; rw [List.map_append] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact side α hα_dp (by omega) List.mem_cons_self g h1
    · exact side β hβ_dp (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) g h2
  have hlα := length_collectAndForms_le α; have hlβ := length_collectAndForms_le β
  have hab_dp : (AC02Formula.andList fs).depth ≤ d := by
    rw [← formToAC02_and n α β]; exact Nat.le_trans (formToAC02_depth_le n (.and α β)) hd
  have hab_sz : (AC02Formula.andList fs).size ≤ 2 * (Form.and α β).size := by
    rw [← formToAC02_and n α β]; exact formToAC02_size_le n (.and α β)
  rw [formToAC02_and n α β]
  refine (ac0_andR_list [A, B] [] fs hxAB rfl hall ?_ ?_).steps_le ?_
  · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    dsimp only [Form.size] at hw hab_sz; omega
  · simp only [fs, List.length_map, List.length_append, Form.size]; omega

private theorem ac0_or_elim {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (α β : Form) (hd : (Form.or α β).altDepth ≤ d) (hw : 6 * (Form.or α β).size + 4 ≤ w) :
    DerivesDepth cnf d avail w ⟨[formToAC02 n (.or α β)], [formToAC02 n α, formToAC02 n β]⟩
      (3 * (Form.or α β).size) := by
  set A := formToAC02 n α
  set B := formToAC02 n β
  set fs := (collectOrForms α ++ collectOrForms β).map (formToAC02 n)
  have hα_dp : α.altDepth ≤ d := Nat.le_trans (Form.altDepth_left_le_or α β) hd
  have hβ_dp : β.altDepth ≤ d := Nat.le_trans (Form.altDepth_right_le_or α β) hd
  have hA_dp : A.depth ≤ d := Nat.le_trans (formToAC02_depth_le n α) hα_dp
  have hB_dp : B.depth ≤ d := Nat.le_trans (formToAC02_depth_le n β) hβ_dp
  have hA_sz : A.size ≤ 2 * α.size := formToAC02_size_le n α
  have hB_sz : B.size ≤ 2 * β.size := formToAC02_size_le n β
  have hxAB : ([A, B] : List (AC02Formula n)).all AC02Formula.hasNoXor = true := by
    simp [A, B, formToAC02_hasNoXor]
  have side : ∀ (χ : Form), χ.altDepth ≤ d → χ.size ≤ α.size + β.size →
      formToAC02 n χ ∈ ([A, B] : List (AC02Formula n)) →
      ∀ g ∈ (collectOrForms χ).map (formToAC02 n),
        DerivesDepth cnf d avail w ⟨[g], [A, B]⟩ 3 := fun χ hχd hχs hχm g hg => by
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hg
    have hγs : (formToAC02 n γ).size ≤ 2 * χ.size :=
      Nat.le_trans (formToAC02_size_le n γ) (Nat.mul_le_mul_left 2 (size_mem_collectOrForms hγ))
    have hγd : (formToAC02 n γ).depth ≤ d :=
      Nat.le_trans (formToAC02_depth_le n γ)
        (Nat.le_trans ((collectOrForms_altDepth_aux χ).2 γ hγ) hχd)
    have h0 : DerivesDepth cnf d avail w ⟨[formToAC02 n γ], [formToAC02 n χ]⟩ 2 :=
      ac0_or_member χ (formToAC02 n γ) hg hχd (by dsimp only [Form.size] at hw; omega)
    exact DerivesDepth.structRaw (S := ⟨[formToAC02 n γ], [formToAC02 n χ]⟩) h0
      (fun _ hx => hx) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hχm)
      (by simp [formToAC02_hasNoXor]) hxAB
      (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          dsimp only [Form.size] at hw; omega)
  have hall : ∀ g ∈ fs, DerivesDepth cnf d avail w ⟨[g], [A, B]⟩ 3 := fun g hg => by
    dsimp only [fs] at hg; rw [List.map_append] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact side α hα_dp (by omega) List.mem_cons_self g h1
    · exact side β hβ_dp (by omega) (List.mem_cons_of_mem _ List.mem_cons_self) g h2
  have hlα := length_collectOrForms_le α; have hlβ := length_collectOrForms_le β
  have hab_dp : (AC02Formula.orList fs).depth ≤ d := by
    rw [← formToAC02_or n α β]; exact Nat.le_trans (formToAC02_depth_le n (.or α β)) hd
  have hab_sz : (AC02Formula.orList fs).size ≤ 2 * (Form.or α β).size := by
    rw [← formToAC02_or n α β]; exact formToAC02_size_le n (.or α β)
  rw [formToAC02_or n α β]
  refine (ac0_orL_list [] [A, B] fs rfl hxAB hall ?_ ?_).steps_le ?_
  · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
    dsimp only [Form.size] at hw hab_sz; omega
  · simp only [fs, List.length_map, List.length_append, Form.size]; omega

private theorem ac0_imp_core {n : Nat} {cnf : CNF n} {d w : Nat} {avail : List (AC0Sequent n)}
    (α β : Form) (hd : (Form.imp α β).altDepth ≤ d) (hw : 6 * (Form.imp α β).size + 4 ≤ w) :
    DerivesDepth cnf d avail w ⟨[formToAC02 n (.imp α β), formToAC02 n α], [formToAC02 n β]⟩ 7 ∧
    DerivesDepth cnf d avail w ⟨[], [formToAC02 n (.imp α β), formToAC02 n α]⟩ 3 ∧
    DerivesDepth cnf d avail w ⟨[formToAC02 n β], [formToAC02 n (.imp α β)]⟩ 2 := by
  set A := formToAC02 n α
  set B := formToAC02 n β
  have h1d : 1 ≤ d := by simp only [Form.altDepth_imp] at hd; omega
  have hA_dp : A.depth ≤ d := by
    have : A.depth ≤ α.altDepth := formToAC02_depth_le n α
    simp only [Form.altDepth_imp] at hd; omega
  have hB_dp : B.depth ≤ d := by
    have : B.depth ≤ β.altDepth := formToAC02_depth_le n β
    simp only [Form.altDepth_imp] at hd; omega
  have hA_sz : A.size ≤ 2 * α.size := formToAC02_size_le n α
  have hB_sz : B.size ≤ 2 * β.size := formToAC02_size_le n β
  have hI_eq : formToAC02 n (.imp α β) = .orList [.neg A, B] := by rw [formToAC02]
  have hI_dp : (AC02Formula.orList [.neg A, B]).depth ≤ d := by
    rw [← hI_eq]; exact Nat.le_trans (formToAC02_depth_le n (.imp α β)) hd
  have hI_sz : (AC02Formula.orList [.neg A, B]).size ≤ 2 * (Form.imp α β).size := by
    rw [← hI_eq]; exact formToAC02_size_le n (.imp α β)
  have hxA : A.hasNoXor = true := formToAC02_hasNoXor n α
  have hxB : B.hasNoXor = true := formToAC02_hasNoXor n β
  have haxA : DerivesDepth cnf d avail w ⟨[A], [A]⟩ 1 :=
    DerivesDepth.axRaw (w := w) A hxA hA_dp (by dsimp only [Form.size] at hw; omega)
  have haxB : DerivesDepth cnf d avail w ⟨[B], [B]⟩ 1 :=
    DerivesDepth.axRaw (w := w) B hxB hB_dp (by dsimp only [Form.size] at hw; omega)
  rw [hI_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hw1 : DerivesDepth cnf d avail w ⟨[A], [A, B]⟩ 2 :=
      DerivesDepth.structRaw (S := ⟨[A], [A]⟩) haxA (fun _ h => h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp [hxA]) (by simp [hxA, hxB])
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; dsimp only [Form.size] at hw; omega)
    have hnL : DerivesDepth cnf d avail w ⟨[.neg A, A], [B]⟩ 3 := by
      refine DerivesDepthL.step _ hw1 (fun tr htr => ?_) ?_ ?_
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
        exact ⟨.negL i A [A] [B], by simp [AC0FregeStep.isValid, hi], rfl⟩
      · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega
      · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        dsimp only [Form.size] at hw; omega
    have hw2 : DerivesDepth cnf d avail w ⟨[B, A], [B]⟩ 3 :=
      (DerivesDepth.structRaw (S := ⟨[B], [B]⟩) haxB
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) (fun _ h => h)
        (by simp [hxA, hxB]) (by simp [hxB])
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            dsimp only [Form.size] at hw; omega)).steps_le (by omega)
    refine (ac0_orL_list (k₀ := 3) [A] [B] [.neg A, B] (by simp [hxA]) (by simp [hxB])
      (fun g hg => ?_) ?_ ?_).steps_le (by simp)
    · rcases List.mem_cons.mp hg with rfl | h1
      · exact hnL
      · rw [List.mem_singleton.mp h1]; exact hw2
    · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
    · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      dsimp only [Form.size] at hI_sz hw; omega
  · have hnR : DerivesDepth cnf d avail w ⟨[], [.neg A, A]⟩ 2 := by
      refine DerivesDepthL.step _ haxA (fun tr htr => ?_) ?_ ?_
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
        exact ⟨.negR i A [] [A], by simp [AC0FregeStep.isValid, hi], rfl⟩
      · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega
      · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
        dsimp only [Form.size] at hw; omega
    refine DerivesDepthL.step _ hnR (fun tr htr => ?_) ?_ ?_
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
      exact ⟨.orR i 0 [.neg A, B] [] [A],
        by simp [AC0FregeStep.isValid, AC02Formula.hasNoXor, hxA, hxB, hi], rfl⟩
    · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
    · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
      dsimp only [Form.size] at hI_sz hw; omega
  · exact ac0_orR_mem (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simp [AC02Formula.hasNoXor, hxA, hxB]) hI_dp
      (by dsimp only [Form.size] at hI_sz hw; omega)

private theorem sumSize_le_of_bound {n : Nat} (B : Nat) :
    ∀ (xs : List (AC02Formula n)), (∀ g ∈ xs, g.size ≤ B) →
      AC02Formula.size.sumSize xs ≤ xs.length * B
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have hx := h x List.mem_cons_self
      have htl := sumSize_le_of_bound B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem width_budget_ge (R M : Nat) :
    6 * M + 8 ≤ 8 * (R + 4) * (M + 2) ∧ (R + 4) * (2 * M) + 1 ≤ 8 * (R + 4) * (M + 2) := by
  constructor
  · calc 6 * M + 8 ≤ 32 * (M + 2) := by omega
      _ ≤ (8 * (R + 4)) * (M + 2) := Nat.mul_le_mul_right (M + 2) (by omega)
  · calc (R + 4) * (2 * M) + 1 ≤ (R + 4) * (2 * M) + (R + 4) * 16 := by omega
      _ = (R + 4) * (2 * M + 16) := (Nat.mul_add _ _ _).symm
      _ ≤ (R + 4) * (8 * (M + 2)) := Nat.mul_le_mul_left (R + 4) (by omega)
      _ = 8 * (R + 4) * (M + 2) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]

private theorem sequent_bounds_of_forall {n : Nat} (d' M R : Nat)
    (Γ' Δ' : List (AC02Formula n)) (hlen : Γ'.length + Δ'.length ≤ R + 4)
    (hΓ : ∀ g ∈ Γ', g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M)
    (hΔ : ∀ g ∈ Δ', g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M) :
    Γ'.all AC02Formula.hasNoXor = true ∧
    Δ'.all AC02Formula.hasNoXor = true ∧
    (⟨Γ', Δ'⟩ : AC0Sequent n).depth ≤ d' ∧
    (⟨Γ', Δ'⟩ : AC0Sequent n).size ≤ 8 * (R + 4) * (M + 2) := by
  refine ⟨List.all_eq_true.mpr (fun g hg => (hΓ g hg).1),
    List.all_eq_true.mpr (fun g hg => (hΔ g hg).1),
    Nat.max_le.mpr ⟨maxDepth_le_of_forall Γ' (fun g hg => (hΓ g hg).2.1),
      maxDepth_le_of_forall Δ' (fun g hg => (hΔ g hg).2.1)⟩, ?_⟩
  have hs1 := sumSize_le_of_bound (2 * M) Γ' (fun g hg => (hΓ g hg).2.2)
  have hs2 := sumSize_le_of_bound (2 * M) Δ' (fun g hg => (hΔ g hg).2.2)
  have hsum : Γ'.length * (2 * M) + Δ'.length * (2 * M) ≤ (R + 4) * (2 * M) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (2 * M) hlen
  have hwb := (width_budget_ge R M).2
  dsimp only [AC0Sequent.size]; omega

private theorem dischargeLieCore {n : Nat} {cnf : CNF n} {d' M R k₀ : Nat}
    (h1d : 1 ≤ d') (hMc : 3 * maxClauseLen cnf + 2 ≤ M)
    (Γ Δ : List (AC02Formula n)) (hlen : Γ.length + Δ.length ≤ R)
    (hΓ : ∀ g ∈ Γ, g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M)
    (hΔ : ∀ g ∈ Δ, g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M)
    (ps qs : List Form) (hps_len : ps.length ≤ 2)
    (hps : ∀ p ∈ ps, p.altDepth ≤ d' ∧ p.size ≤ M ∧
      (formToAC02 n p ∈ Γ ∨ ∃ c ∈ cnf, p = clauseToForm c))
    (hqs : ∀ q ∈ qs, formToAC02 n q ∈ Δ)
    (hcore : DerivesDepth cnf d' [] (8 * (R + 4) * (M + 2))
      ⟨ps.map (formToAC02 n), qs.map (formToAC02 n)⟩ k₀) :
    DerivesDepth cnf d' [] (8 * (R + 4) * (M + 2)) ⟨Γ, Δ⟩ (k₀ + 1 + 7 * ps.length) := by
  set w := 8 * (R + 4) * (M + 2)
  have hp_f : ∀ p ∈ ps, (formToAC02 n p).hasNoXor = true ∧
      (formToAC02 n p).depth ≤ d' ∧ (formToAC02 n p).size ≤ 2 * M := fun p hp =>
    ⟨formToAC02_hasNoXor n p, Nat.le_trans (formToAC02_depth_le n p) (hps p hp).1,
      Nat.le_trans (formToAC02_size_le n p) (Nat.mul_le_mul_left 2 (hps p hp).2.1)⟩
  have hwk0 : DerivesDepth cnf d' [] w ⟨ps.map (formToAC02 n) ++ Γ, Δ⟩ (k₀ + 1) := by
    have hb := sequent_bounds_of_forall d' M R (ps.map (formToAC02 n) ++ Γ) Δ
      (by simp only [List.length_append, List.length_map]; omega)
      (fun g hg => by
        rcases List.mem_append.mp hg with h1 | h2
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1; exact hp_f p hp
        · exact hΓ g h2) hΔ
    exact DerivesDepth.structRaw hcore (fun g hg => List.mem_append_left _ hg)
      (fun g hg => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg; exact hqs q hq)
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have elimLoop : ∀ (xs : List Form) (k : Nat), xs.length ≤ 2 →
      (∀ p ∈ xs, p.altDepth ≤ d' ∧ p.size ≤ M ∧
        (formToAC02 n p ∈ Γ ∨ ∃ c ∈ cnf, p = clauseToForm c)) →
      DerivesDepth cnf d' [] w ⟨xs.map (formToAC02 n) ++ Γ, Δ⟩ k →
      DerivesDepth cnf d' [] w ⟨Γ, Δ⟩ (k + 7 * xs.length) := by
    intro xs; induction xs with
    | nil => intro k _ _ hd; simpa using hd
    | cons p xs' ih =>
        intro k hxl hxs hd
        have hp_i := hxs p List.mem_cons_self
        have hfp : (formToAC02 n p).hasNoXor = true ∧
            (formToAC02 n p).depth ≤ d' ∧ (formToAC02 n p).size ≤ 2 * M :=
          ⟨formToAC02_hasNoXor n p, Nat.le_trans (formToAC02_depth_le n p) hp_i.1,
            Nat.le_trans (formToAC02_size_le n p) (Nat.mul_le_mul_left 2 hp_i.2.1)⟩
        let Γ' := xs'.map (formToAC02 n) ++ Γ
        have hΓ'_inv : ∀ g ∈ Γ', g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M := fun g hg => by
          rcases List.mem_append.mp hg with h1 | h2
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
            have hqi := hxs q (List.mem_cons_of_mem _ hq)
            exact ⟨formToAC02_hasNoXor n q, Nat.le_trans (formToAC02_depth_le n q) hqi.1,
              Nat.le_trans (formToAC02_size_le n q) (Nat.mul_le_mul_left 2 hqi.2.1)⟩
          · exact hΓ g h2
        have hbR := sequent_bounds_of_forall d' M R Γ' (formToAC02 n p :: Δ)
          (by simp only [Γ', List.length_append, List.length_map, List.length_cons]
              simp only [List.length_cons] at hxl; omega)
          hΓ'_inv (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hm
            · exact hfp
            · exact hΔ g hm)
        have htrueP : DerivesDepth cnf d' [] w ⟨Γ', formToAC02 n p :: Δ⟩ 6 := by
          have hwb6 := (width_budget_ge R M).1
          rcases hp_i.2.2 with hinΓ | ⟨c, hc, rfl⟩
          · have hax : DerivesDepth cnf d' [] w ⟨[formToAC02 n p], [formToAC02 n p]⟩ 1 :=
              DerivesDepth.axRaw (w := w) (formToAC02 n p)
                hfp.1 hfp.2.1 (by have := hfp.2.2; dsimp only [w]; omega)
            exact (DerivesDepth.structRaw (S := ⟨[formToAC02 n p], [formToAC02 n p]⟩) hax
              (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_append_right _ hinΓ)
              (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self)
              hbR.1 hbR.2.1 hbR.2.2.1 hbR.2.2.2).steps_le (by omega)
          · have hcl_len := length_le_maxClauseLen hc
            have hcf := DerivesDepth.clauseForm (w := w) (avail := []) hc h1d
              (by dsimp only [w]; omega)
            exact DerivesDepth.structRaw hcf (fun _ h => by cases h)
              (fun g hg => by rw [List.mem_singleton.mp hg]; exact List.mem_cons_self)
              hbR.1 hbR.2.1 hbR.2.2.1 hbR.2.2.2
        have hbC := sequent_bounds_of_forall d' M R Γ' Δ
          (by simp only [Γ', List.length_append, List.length_map]
              simp only [List.length_cons] at hxl; omega)
          hΓ'_inv hΔ
        have hcut : DerivesDepth cnf d' [] w ⟨Γ', Δ⟩ (k + 7) := by
          have hc0 := DerivesDepth.cutRaw (formToAC02 n p) htrueP hd hbC.2.2.1 hbC.2.2.2
          exact hc0.steps_le (by omega)
        have hnext := ih (k + 7) (by simp only [List.length_cons] at hxl; omega)
          (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hcut
        exact hnext.steps_le (by simp only [List.length_cons]; omega)
  exact elimLoop ps (k₀ + 1) hps_len hps hwk0

private theorem lieWitness_to_derivesDepth {n : Nat} {cnf : CNF n} {d' M R : Nat}
    (h1d : 1 ≤ d') (hMc : 3 * maxClauseLen cnf + 2 ≤ M)
    (Γ Δ : List (AC02Formula n)) (τ : LiarState) (hlen : Γ.length + Δ.length ≤ R)
    (hΓ : ∀ g ∈ Γ, g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M)
    (hΔ : ∀ g ∈ Δ, g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M)
    (hτ : ∀ ψ b, (ψ, b) ∈ τ → ψ.altDepth ≤ d' ∧ ψ.size ≤ M ∧
      (if b then formToAC02 n ψ ∈ Γ ∨ ∃ c ∈ cnf, ψ = clauseToForm c else formToAC02 n ψ ∈ Δ))
    (w_lie : LieWitness τ) :
    DerivesDepth cnf d' [] (8 * (R + 4) * (M + 2)) ⟨Γ, Δ⟩ (3 * M + 24) := by
  set w := 8 * (R + 4) * (M + 2)
  have hwM : ∀ φ : Form, φ.size ≤ M → 6 * φ.size + 4 ≤ w := fun φ hφ => by
    have hwb := (width_budget_ge R M).1; dsimp only [w]; omega
  have htI : ∀ {ψ}, (ψ, true) ∈ τ →
      ψ.altDepth ≤ d' ∧ ψ.size ≤ M ∧ (formToAC02 n ψ ∈ Γ ∨ ∃ c ∈ cnf, ψ = clauseToForm c) :=
    fun h => hτ _ true h
  have hfI : ∀ {ψ}, (ψ, false) ∈ τ → formToAC02 n ψ ∈ Δ := fun h => (hτ _ false h).2.2
  have dis : ∀ (ps qs : List Form) (k₀ : Nat), ps.length ≤ 2 → k₀ ≤ 3 * M + 8 →
      (∀ p ∈ ps, (p, true) ∈ τ) → (∀ q ∈ qs, (q, false) ∈ τ) →
      DerivesDepth cnf d' [] w ⟨ps.map (formToAC02 n), qs.map (formToAC02 n)⟩ k₀ →
      DerivesDepth cnf d' [] w ⟨Γ, Δ⟩ (3 * M + 24) := fun ps qs k₀ hpl hk hp hq hc =>
    (dischargeLieCore h1d hMc Γ Δ hlen hΓ hΔ ps qs hpl (fun p m => htI (hp p m))
      (fun q m => hfI (hq q m)) hc).steps_le (by omega)
  have mem1 : ∀ {x : Form} {b : Bool}, (x, b) ∈ τ → ∀ y ∈ [x], (y, b) ∈ τ :=
    fun hx _ hy => (List.mem_singleton.mp hy) ▸ hx
  have mem2 : ∀ {x z : Form} {b : Bool}, (x, b) ∈ τ → (z, b) ∈ τ → ∀ y ∈ [x, z], (y, b) ∈ τ :=
    fun hx hz _ hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx)
      (fun m => (List.mem_singleton.mp m) ▸ hz)
  cases w_lie with
  | clash ψ ht hf =>
      have hψ := htI ht
      exact dis [ψ] [ψ] 1 (by simp) (by omega) (mem1 ht) (mem1 hf)
        (DerivesDepth.axRaw (w := w) (formToAC02 n ψ) (formToAC02_hasNoXor n ψ)
          (Nat.le_trans (formToAC02_depth_le n ψ) hψ.1)
          (by have := formToAC02_size_le n ψ; have := hwM ψ hψ.2.1; omega))
  | botTrue hb =>
      have hc0 : DerivesDepth cnf d' [] w ⟨[formToAC02 n .bot], []⟩ 1 := by
        rw [formToAC02]
        refine DerivesDepthL.step _ DerivesDepthL.nil (fun _ _ => ⟨.constFalseL, rfl, rfl⟩)
          (Nat.zero_le d') ?_
        have hwb := (width_budget_ge R M).1
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, w]; omega
      exact dis [.bot] [] 1 (by simp) (by omega) (mem1 hb) (fun _ m => nomatch m) hc0
  | negSame α b hn ha =>
      have hα_dp : α.altDepth ≤ d' := (hτ (.neg α) b hn).1
      have hα_sz : α.size ≤ M := by have := (hτ (.neg α) b hn).2.1; dsimp only [Form.size] at this; omega
      have hax : DerivesDepth cnf d' [] w ⟨[formToAC02 n α], [formToAC02 n α]⟩ 1 :=
        DerivesDepth.axRaw (w := w) (formToAC02 n α)
          (formToAC02_hasNoXor n α) (Nat.le_trans (formToAC02_depth_le n α) hα_dp)
          (by have := formToAC02_size_le n α; have := hwM α hα_sz; omega)
      cases b with
      | true =>
          have hnL : DerivesDepth cnf d' [] w ⟨[formToAC02 n (.neg α), formToAC02 n α], []⟩ 2 := by
            rw [formToAC02]
            refine DerivesDepthL.step _ hax (fun tr htr => ?_) ?_ ?_
            · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
              exact ⟨.negL i (formToAC02 n α) [formToAC02 n α] [], by simp [AC0FregeStep.isValid, hi], rfl⟩
            · have := formToAC02_depth_le n α
              dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega
            · have := formToAC02_size_le n α; have := hwM α hα_sz
              dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega
          exact dis [.neg α, α] [] 2 (by simp) (by omega) (mem2 hn ha) (fun _ m => nomatch m) hnL
      | false =>
          have hnR : DerivesDepth cnf d' [] w ⟨[], [formToAC02 n (.neg α), formToAC02 n α]⟩ 2 := by
            rw [formToAC02]
            refine DerivesDepthL.step _ hax (fun tr htr => ?_) ?_ ?_
            · obtain ⟨i, hi⟩ := List.getElem?_of_mem (htr _ List.mem_cons_self)
              exact ⟨.negR i (formToAC02 n α) [] [formToAC02 n α], by simp [AC0FregeStep.isValid, hi], rfl⟩
            · have := formToAC02_depth_le n α
              dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; omega
            · have := formToAC02_size_le n α; have := hwM α hα_sz
              dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega
          exact dis [] [.neg α, α] 2 (by simp) (by omega) (fun _ m => nomatch m) (mem2 hn ha) hnR
  | andTrueLeft α β hab ha =>
      have hi := htI hab; have hαs : α.size ≤ M := by have := hi.2.1; dsimp only [Form.size] at this; omega
      exact dis [.and α β] [α] (2 * α.size + 1) (by simp) (by omega) (mem1 hab) (mem1 ha)
        (ac0_and_elim (w := w) α β α (fun _ m => List.mem_append_left _ m)
          (by dsimp only [Form.size]; omega) (Nat.le_trans (Form.altDepth_left_le_and α β) hi.1)
          hi.1 (hwM _ hi.2.1))
  | andTrueRight α β hab hb =>
      have hi := htI hab; have hβs : β.size ≤ M := by have := hi.2.1; dsimp only [Form.size] at this; omega
      exact dis [.and α β] [β] (2 * β.size + 1) (by simp) (by omega) (mem1 hab) (mem1 hb)
        (ac0_and_elim (w := w) α β β (fun _ m => List.mem_append_right _ m)
          (by dsimp only [Form.size]; omega) (Nat.le_trans (Form.altDepth_right_le_and α β) hi.1)
          hi.1 (hwM _ hi.2.1))
  | andFalse α β hab ha hb =>
      have hi := hτ (.and α β) false hab
      exact dis [α, β] [.and α β] (3 * (Form.and α β).size) (by simp) (by have := hi.2.1; omega)
        (mem2 ha hb) (mem1 hab) (ac0_and_intro (w := w) α β hi.1 (hwM _ hi.2.1))
  | orTrue α β hab ha hb =>
      have hi := htI hab
      exact dis [.or α β] [α, β] (3 * (Form.or α β).size) (by simp) (by have := hi.2.1; omega)
        (mem1 hab) (mem2 ha hb) (ac0_or_elim (w := w) α β hi.1 (hwM _ hi.2.1))
  | orFalseLeft α β hab ha =>
      have hi := hτ (.or α β) false hab
      have hαs : α.size ≤ M := by have := hi.2.1; dsimp only [Form.size] at this; omega
      exact dis [α] [.or α β] (2 * α.size + 1) (by simp) (by omega) (mem1 ha) (mem1 hab)
        (ac0_or_intro (w := w) α β α (fun _ m => List.mem_append_left _ m)
          (by dsimp only [Form.size]; omega) (Nat.le_trans (Form.altDepth_left_le_or α β) hi.1)
          hi.1 (hwM _ hi.2.1))
  | orFalseRight α β hab hb =>
      have hi := hτ (.or α β) false hab
      have hβs : β.size ≤ M := by have := hi.2.1; dsimp only [Form.size] at this; omega
      exact dis [β] [.or α β] (2 * β.size + 1) (by simp) (by omega) (mem1 hb) (mem1 hab)
        (ac0_or_intro (w := w) α β β (fun _ m => List.mem_append_right _ m)
          (by dsimp only [Form.size]; omega) (Nat.le_trans (Form.altDepth_right_le_or α β) hi.1)
          hi.1 (hwM _ hi.2.1))
  | impTrue α β hab ha hb =>
      have hi := htI hab
      exact dis [.imp α β, α] [β] 7 (by simp) (by omega) (mem2 hab ha) (mem1 hb)
        (ac0_imp_core (w := w) α β hi.1 (hwM _ hi.2.1)).1
  | impFalseLeft α β hab ha =>
      have hi := hτ (.imp α β) false hab
      exact dis [] [.imp α β, α] 3 (by simp) (by omega) (fun _ m => nomatch m) (mem2 hab ha)
        (ac0_imp_core (w := w) α β hi.1 (hwM _ hi.2.1)).2.1
  | impFalseRight α β hab hb =>
      have hi := hτ (.imp α β) false hab
      exact dis [β] [.imp α β] 2 (by simp) (by omega) (mem1 hb) (mem1 hab)
        (ac0_imp_core (w := w) α β hi.1 (hwM _ hi.2.1)).2.2

private theorem compileTreeAC0Aux {n : Nat} {cnf : CNF n} {d' M : Nat} (R : Nat)
    (h1d : 1 ≤ d') (hMc : 3 * maxClauseLen cnf + 2 ≤ M) :
    ∀ (T : ProverTree) (Γ Δ : List (AC02Formula n)) (τ : LiarState),
      T.WinsFrom τ →
      T.AllQueries (DepthBoundedQuery d' M) →
      Γ.length + Δ.length + T.rounds ≤ R →
      (∀ g ∈ Γ, g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M) →
      (∀ g ∈ Δ, g.hasNoXor = true ∧ g.depth ≤ d' ∧ g.size ≤ 2 * M) →
      (∀ ψ b, (ψ, b) ∈ τ → ψ.altDepth ≤ d' ∧ ψ.size ≤ M ∧
        (if b then formToAC02 n ψ ∈ Γ ∨ ∃ c ∈ cnf, ψ = clauseToForm c else formToAC02 n ψ ∈ Δ)) →
      DerivesDepth cnf d' [] (8 * (R + 4) * (M + 2)) ⟨Γ, Δ⟩ ((2 * T.leaves - 1) * (3 * M + 24))
  | .leaf, Γ, Δ, τ, hw, _, hlen, hΓ, hΔ, hτ => by
      dsimp only [ProverTree.leaves, ProverTree.rounds] at hlen ⊢
      simpa using lieWitness_to_derivesDepth h1d hMc Γ Δ τ (by omega) hΓ hΔ hτ
        (extractLieWitness τ hw)
  | .query θ t₀ t₁, Γ, Δ, τ, ⟨hw₀, hw₁⟩, ⟨⟨hθd, hθs⟩, hq₀, hq₁⟩, hlen, hΓ, hΔ, hτ => by
      have hfθ : (formToAC02 n θ).hasNoXor = true ∧
          (formToAC02 n θ).depth ≤ d' ∧ (formToAC02 n θ).size ≤ 2 * M :=
        ⟨formToAC02_hasNoXor n θ, Nat.le_trans (formToAC02_depth_le n θ) hθd,
          Nat.le_trans (formToAC02_size_le n θ) (Nat.mul_le_mul_left 2 hθs)⟩
      have ih₀ := compileTreeAC0Aux R h1d hMc t₀ Γ (formToAC02 n θ :: Δ) ((θ, false) :: τ) hw₀ hq₀
        (by simp only [List.length_cons]; dsimp only [ProverTree.rounds] at hlen; omega) hΓ
        (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact hfθ; exact hΔ g hm)
        (fun ψ b hp => by
          rcases List.mem_cons.mp hp with ⟨rfl, rfl⟩ | hm
          · exact ⟨hθd, hθs, List.mem_cons_self⟩
          · obtain ⟨hd', hs', hc'⟩ := hτ ψ b hm
            refine ⟨hd', hs', ?_⟩
            cases b
            · exact List.mem_cons_of_mem _ hc'
            · exact hc')
      have ih₁ := compileTreeAC0Aux R h1d hMc t₁ (formToAC02 n θ :: Γ) Δ ((θ, true) :: τ) hw₁ hq₁
        (by simp only [List.length_cons]; dsimp only [ProverTree.rounds] at hlen; omega)
        (fun g hg => by rcases List.mem_cons.mp hg with rfl | hm; exact hfθ; exact hΓ g hm) hΔ
        (fun ψ b hp => by
          rcases List.mem_cons.mp hp with ⟨rfl, rfl⟩ | hm
          · exact ⟨hθd, hθs, Or.inl List.mem_cons_self⟩
          · obtain ⟨hd', hs', hc'⟩ := hτ ψ b hm
            refine ⟨hd', hs', ?_⟩
            cases b
            · exact hc'
            · exact hc'.elim (fun h1 => Or.inl (List.mem_cons_of_mem _ h1)) Or.inr)
      have hbR := sequent_bounds_of_forall d' M R Γ Δ
        (by dsimp only [ProverTree.rounds] at hlen; omega) hΓ hΔ
      have hcut := DerivesDepth.cutRaw (formToAC02 n θ) ih₀ ih₁ hbR.2.2.1 hbR.2.2.2
      have hpos₀ := t₀.leaves_pos; have hpos₁ := t₁.leaves_pos
      have hstep : (2 * t₀.leaves - 1) * (3 * M + 24) + (2 * t₁.leaves - 1) * (3 * M + 24) + 1 ≤
          (2 * (t₀.leaves + t₁.leaves) - 1) * (3 * M + 24) := by
        have h1 : (2 * t₀.leaves - 1) + (2 * t₁.leaves - 1) + 1 =
            2 * (t₀.leaves + t₁.leaves) - 1 := by omega
        calc (2 * t₀.leaves - 1) * (3 * M + 24) + (2 * t₁.leaves - 1) * (3 * M + 24) + 1
            ≤ (2 * t₀.leaves - 1) * (3 * M + 24) + (2 * t₁.leaves - 1) * (3 * M + 24) +
                1 * (3 * M + 24) := by omega
          _ = ((2 * t₀.leaves - 1) + (2 * t₁.leaves - 1) + 1) * (3 * M + 24) := by
                rw [Nat.add_mul, Nat.add_mul]
          _ = (2 * (t₀.leaves + t₁.leaves) - 1) * (3 * M + 24) := by rw [h1]
      exact hcut.steps_le hstep

/-- **Theorem 2A.3 (`proverTree_to_ac0Frege_refutation`):**
Every winning `ProverTree` `T` starting from `cnfInitState cnf` whose queries satisfy
`DepthBoundedQuery d S` compiles into a pure `AC⁰`-Frege refutation
`π : AC0FregeRefutation cnf (max d 1)` of symbol size
`≤ 64 * T.leaves * (T.rounds + 4) * (max S (3 * maxClauseLen cnf + 2) + 8) ^ 2`. -/
theorem proverTree_to_ac0Frege_refutation {n : Nat} (cnf : CNF n) (d S : Nat)
    (T : ProverTree) (hq : T.AllQueries (DepthBoundedQuery d S))
    (hw : T.WinsFrom (cnfInitState cnf)) :
    ∃ π : AC0FregeRefutation cnf (max d 1),
      π.symbolSize ≤
        64 * T.leaves * (T.rounds + 4) * (max S (3 * maxClauseLen cnf + 2) + 8) ^ 2 := by
  let d' := max d 1
  let M := max S (3 * maxClauseLen cnf + 2)
  have h1d : 1 ≤ d' := Nat.le_max_right d 1
  have hMc : 3 * maxClauseLen cnf + 2 ≤ M := Nat.le_max_right _ _
  have hq' : T.AllQueries (DepthBoundedQuery d' M) := by
    clear hw
    induction T with
    | leaf => trivial
    | query θ t₀ t₁ ih₀ ih₁ =>
        exact ⟨⟨Nat.le_trans hq.1.1 (Nat.le_max_left d 1),
          Nat.le_trans hq.1.2 (Nat.le_max_left S _)⟩, ih₀ hq.2.1, ih₁ hq.2.2⟩
  have hτ₀ : ∀ ψ b, (ψ, b) ∈ cnfInitState cnf → ψ.altDepth ≤ d' ∧ ψ.size ≤ M ∧
      (if b then formToAC02 n ψ ∈ ([] : List (AC02Formula n)) ∨ ∃ c ∈ cnf, ψ = clauseToForm c
       else formToAC02 n ψ ∈ ([] : List (AC02Formula n))) := by
    intro ψ b hp
    simp only [cnfInitState, initState, List.mem_map] at hp
    obtain ⟨_, ⟨c, hc, rfl⟩, rfl, rfl⟩ := hp
    have hcl := length_le_maxClauseLen hc
    have hsz := size_clauseToForm_le c
    exact ⟨Nat.le_trans (altDepth_clauseToForm_le c) h1d, by omega, Or.inr ⟨c, hc, rfl⟩⟩
  have hder := compileTreeAC0Aux T.rounds h1d hMc T [] [] (cnfInitState cnf) hw hq'
    (by simp) (fun _ h => by cases h) (fun _ h => by cases h) hτ₀
  obtain ⟨π, hπ⟩ := DerivesDepth.toAC0Refutation hder
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have hpos := T.leaves_pos
  have hk_le : (2 * T.leaves - 1) * (3 * M + 24) ≤ 6 * T.leaves * (M + 8) := by
    calc (2 * T.leaves - 1) * (3 * M + 24)
        ≤ (2 * T.leaves) * (3 * (M + 8)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * T.leaves * (M + 8) := by
          have h23 : 2 * 3 = 6 := rfl
          calc (2 * T.leaves) * (3 * (M + 8))
              = (2 * 3) * (T.leaves * (M + 8)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = 6 * T.leaves * (M + 8) := by rw [h23, Nat.mul_assoc]
  have hw_le : 8 * (T.rounds + 4) * (M + 2) ≤ 8 * (T.rounds + 4) * (M + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  have hprod : (6 * T.leaves * (M + 8)) * (8 * (T.rounds + 4) * (M + 8)) + 2 ≤
      64 * T.leaves * (T.rounds + 4) * (M + 8) ^ 2 := by
    have heq : (6 * T.leaves * (M + 8)) * (8 * (T.rounds + 4) * (M + 8)) =
        48 * (T.leaves * (T.rounds + 4) * (M + 8) ^ 2) := by
      have h68 : 6 * 8 = 48 := rfl
      calc (6 * T.leaves * (M + 8)) * (8 * (T.rounds + 4) * (M + 8))
          = (6 * 8) * (T.leaves * (T.rounds + 4) * ((M + 8) * (M + 8))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 48 * (T.leaves * (T.rounds + 4) * (M + 8) ^ 2) := by rw [h68, Nat.pow_two]
    have hge1 : 1 ≤ T.leaves * (T.rounds + 4) * (M + 8) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hpos (by omega)) (Nat.pow_pos (by omega))
    rw [heq]
    calc 48 * (T.leaves * (T.rounds + 4) * (M + 8) ^ 2) + 2
        ≤ 64 * (T.leaves * (T.rounds + 4) * (M + 8) ^ 2) := by omega
      _ = 64 * T.leaves * (T.rounds + 4) * (M + 8) ^ 2 := by simp only [Nat.mul_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul hk_le hw_le) 2) hprod

/-- Corollary (`proverTree_to_cnf_fregeRefutation`): every winning
`ProverTree` `T` starting from `cnfInitState cnf` compiles into an unrestricted Gentzen `PK`
refutation `π : FregeRefutation cnf` of size
`≤ 64 * T.leaves * (T.rounds + 4) * (max T.maxFormSize (3 * maxClauseLen cnf + 2) + 8) ^ 2`. -/
theorem proverTree_to_cnf_fregeRefutation {n : Nat} (cnf : CNF n)
    (T : ProverTree) (hw : T.WinsFrom (cnfInitState cnf)) :
    ∃ π : FregeRefutation cnf,
      π.symbolSize ≤
        64 * T.leaves * (T.rounds + 4) *
          (max T.maxFormSize (3 * maxClauseLen cnf + 2) + 8) ^ 2 := by
  have hq : T.AllQueries (DepthBoundedQuery T.maxAltDepth T.maxFormSize) := by
    clear hw
    let D0 := T.maxAltDepth; let S0 := T.maxFormSize
    have go : ∀ (U : ProverTree), U.maxAltDepth ≤ D0 → U.maxFormSize ≤ S0 →
        U.AllQueries (DepthBoundedQuery D0 S0) := by
      intro U; induction U with
      | leaf => intro _ _; trivial
      | query θ t₀ t₁ ih₀ ih₁ =>
          intro hd hs
          dsimp only [ProverTree.maxAltDepth, ProverTree.maxFormSize] at hd hs
          exact ⟨⟨Nat.le_trans (Nat.le_max_left _ _) hd, Nat.le_trans (Nat.le_max_left _ _) hs⟩,
            ih₀ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hd))
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hs)),
            ih₁ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hd))
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hs))⟩
    exact go T (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨π₀, hπ₀⟩ := proverTree_to_ac0Frege_refutation cnf T.maxAltDepth T.maxFormSize T hq hw
  exact ⟨ac0FregeDerivation_to_frege π₀, hπ₀⟩

end PNP.BussPudlakLiarGame

