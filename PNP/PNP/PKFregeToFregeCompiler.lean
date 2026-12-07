/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussFregePHPPolyProof
import PNP.ExtendedFregeTFNPWitnessing
import PNP.ExtendedResEquivEF

/-!
# Polynomial Compilation from Sequent-Calculus `PK`-Frege to Hilbert `Frege` and `EF`

This module compiles unrestricted XOR-free Gentzen `PK`-Frege refutations (`pkFregeSystem`,
measured by total sequent symbol size `FregeRefutation.symbolSize`) into Hilbert-style
implicational `FregeProof` refutations (`fregeSystem`, measured by line count) with polynomial
step count AND polynomial formula AST symbol size, yielding polynomial simulations:

- `pkFrege_to_frege`: explicit compiler with polynomial step-count and formula-size bounds;
- `frege_p_simulates_pkFrege`: `PSimulates fregeSystem pkFregeSystem`;
- `ef_p_simulates_pkFrege`: `PSimulates efSymbolSystem pkFregeSystem` (via `fregeToEF`);
- `er_p_simulates_pkFrege`: `PSimulates erSystem pkFregeSystem` (via `er_p_simulates_ef`).

## References

- Stephen A. Cook and Robert A. Reckhow, *The relative efficiency of propositional proof systems*,
  J. Symbolic Logic 44(1):36–50, 1979.
- Pavel Hrubeš and Pavel Pudlák, *Random formulas, monotone circuits, and interpolation*, in
  Proc. 58th IEEE FOCS, pp. 121–131, 2017 (`ECCC TR17-042`).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PKFregeToFregeCompiler

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier
open PNP.ExtendedResAndPR
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 3: Polynomial Compilation `pkFregeSystem ≤_p fregeSystem ≤_p efSymbolSystem` -/

private theorem fregeRun_append_local {n : Nat} (prev : List (FregeFormula n))
    (s₁ s₂ : List (FregeStep n)) :
    fregeRun prev (s₁ ++ s₂) = fregeRun (fregeRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, fregeRun, ih]

private theorem fregeStepsValid_append_local {n : Nat} (cnf : CNF n) (prev : List (FregeFormula n))
    (s₁ s₂ : List (FregeStep n)) :
    fregeStepsValid cnf prev (s₁ ++ s₂) =
      (fregeStepsValid cnf prev s₁ && fregeStepsValid cnf (fregeRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, fregeStepsValid, fregeRun, Bool.true_and]
  | cons s ss ih => simp only [List.cons_append, fregeStepsValid, fregeRun, ih, Bool.and_assoc]

private theorem list_getD_append_self_frege {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private structure FregeBuilder {n : Nat} (cnf : CNF n) where
  steps : List (FregeStep n)
  lines : List (FregeFormula n)
  valid : fregeStepsValid cnf [] steps = true
  lines_eq : lines = fregeRun [] steps

private def FregeBuilder.empty {n : Nat} (cnf : CNF n) : FregeBuilder cnf where
  steps := []
  lines := []
  valid := rfl
  lines_eq := rfl

private theorem FregeBuilder.lines_length {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf) :
    b.lines.length = b.steps.length := by
  rw [b.lines_eq, fregeRun_length, List.length_nil, Nat.zero_add]

private def FregeBuilder.HasLine {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    (i : Nat) (φ : FregeFormula n) : Prop :=
  i < b.lines.length ∧ b.lines.getD i .falsum = φ

private def FregeBuilder.MaxForm {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf) (B : Nat) : Prop :=
  ∀ ψ ∈ b.lines, ψ.formSize ≤ B

private def FregeBuilder.push {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    (s : FregeStep n) (hs : s.isValid cnf b.lines = true) : FregeBuilder cnf where
  steps := b.steps ++ [s]
  lines := b.lines ++ [s.formula b.lines]
  valid := by
    rw [fregeStepsValid_append_local, b.valid, Bool.true_and, ← b.lines_eq]
    simp only [fregeStepsValid, hs, Bool.and_true]
  lines_eq := by
    rw [fregeRun_append_local, ← b.lines_eq]
    rfl

private theorem FregeBuilder.hasLine_push_self {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    (s : FregeStep n) (hs : s.isValid cnf b.lines = true) :
    (b.push s hs).HasLine b.lines.length (s.formula b.lines) :=
  ⟨by simp [FregeBuilder.push], by simp [FregeBuilder.push, list_getD_append_self_frege]⟩

private theorem FregeBuilder.hasLine_push_old {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    (s : FregeStep n) (hs : s.isValid cnf b.lines = true) {i : Nat} {φ : FregeFormula n}
    (hi : b.HasLine i φ) :
    (b.push s hs).HasLine i φ :=
  ⟨by simp only [FregeBuilder.push, List.length_append, List.length_singleton]; have := hi.1; omega,
   by simp only [FregeBuilder.push, List.getD_eq_getElem?_getD, List.getElem?_append_left hi.1]; exact hi.2⟩

private theorem FregeBuilder.push_maxForm {n : Nat} {cnf : CNF n} {b : FregeBuilder cnf} {B : Nat}
    (hb : b.MaxForm B) (s : FregeStep n) (hs : s.isValid cnf b.lines = true)
    (hf : (s.formula b.lines).formSize ≤ B) :
    (b.push s hs).MaxForm B := by
  intro ψ hψ
  dsimp only [FregeBuilder.push] at hψ
  rcases List.mem_append.mp hψ with h1 | h2
  · exact hb ψ h1
  · obtain rfl := List.mem_singleton.mp h2; exact hf

private def FregeBuilder.appendSteps {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    (ss : List (FregeStep n)) (hss : fregeStepsValid cnf b.lines ss = true) : FregeBuilder cnf where
  steps := b.steps ++ ss
  lines := fregeRun b.lines ss
  valid := by
    rw [fregeStepsValid_append_local, b.valid, Bool.true_and, ← b.lines_eq]
    exact hss
  lines_eq := by
    rw [fregeRun_append_local, ← b.lines_eq]

private theorem FregeBuilder.hasLine_appendSteps_old {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    (ss : List (FregeStep n)) (hss : fregeStepsValid cnf b.lines ss = true)
    {i : Nat} {φ : FregeFormula n} (hi : b.HasLine i φ) :
    (b.appendSteps ss hss).HasLine i φ := by
  induction ss generalizing b with
  | nil => exact hi
  | cons s ss ih =>
      simp only [fregeStepsValid, Bool.and_eq_true] at hss
      have hsub := ih (b.push s hss.1) hss.2 (b.hasLine_push_old s hss.1 hi)
      simpa only [FregeBuilder.appendSteps, FregeBuilder.push, List.append_assoc,
        List.singleton_append, fregeRun] using hsub

private theorem substFormula_formSize_le {k n : Nat} (σ : Fin k → FregeFormula n)
    (B : Nat) (hσ : ∀ i, (σ i).formSize ≤ B) (φ : FregeFormula k) :
    (substFormula σ φ).formSize ≤ φ.formSize * (1 + B) := by
  induction φ with
  | var i =>
      simp only [substFormula, FregeFormula.formSize, Nat.one_mul]
      exact le_trans (hσ i) (Nat.le_add_left B 1)
  | falsum =>
      simp only [substFormula, FregeFormula.formSize, Nat.one_mul]
      exact Nat.le_add_right 1 B
  | imp α β ih1 ih2 =>
      simp only [substFormula, FregeFormula.formSize, Nat.add_mul, Nat.one_mul]
      have h1 : 1 ≤ 1 + B := Nat.le_add_right 1 B
      omega

private def closedSchemaMaxForm {k : Nat} {φ : FregeFormula k} (sch : ClosedFregeSchema k φ) : Nat :=
  (efRun ([] : List (FregeFormula (k + 0))) [] sch.steps).foldl (fun acc ψ => max acc ψ.formSize) 1

private theorem foldl_max_formSize_le {N : Nat} (fs : List (FregeFormula N)) (init : Nat) :
    (∀ ψ ∈ fs, ψ.formSize ≤ fs.foldl (fun acc ψ => max acc ψ.formSize) init) ∧
    init ≤ fs.foldl (fun acc ψ => max acc ψ.formSize) init := by
  induction fs generalizing init with
  | nil => exact ⟨(fun _ h => by cases h), le_rfl⟩
  | cons x xs ih =>
      have h1 := ih (max init x.formSize)
      refine ⟨fun ψ hψ => ?_, le_trans (le_max_left _ _) h1.2⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact le_trans (le_max_right _ _) h1.2
      · exact h1.1 ψ hrest

private theorem efRun_mem_mono {N : Nat} (extDefs : List (FregeFormula (N + 0)))
    (steps : List (EFStep N 0)) (acc : List (FregeFormula (N + 0)))
    {x : FregeFormula (N + 0)} (hx : x ∈ acc) : x ∈ efRun extDefs acc steps := by
  induction steps generalizing acc with
  | nil => exact hx
  | cons s ss ih =>
      dsimp only [efRun]
      exact ih _ (List.mem_append_left _ hx)

private def substClosedToFregeStep {k n : Nat} (base : Nat) (σ : Fin k → FregeFormula n) :
    EFStep k 0 → FregeStep n
  | .hyp _ => .axK .falsum .falsum
  | .extFwd _ => .axK .falsum .falsum
  | .extBwd _ => .axK .falsum .falsum
  | .axK α β => .axK (substFormula σ α) (substFormula σ β)
  | .axS α β γ => .axS (substFormula σ α) (substFormula σ β) (substFormula σ γ)
  | .axDN α => .axDN (substFormula σ α)
  | .mp i j => .mp (base + i) (base + j)

private theorem substClosedToFregeSteps_spec {k n : Nat} (cnf : CNF n) (base : Nat)
    (σ : Fin k → FregeFormula n) :
    ∀ (steps : List (EFStep k 0)) (acc : List (FregeFormula k)) (prev : List (FregeFormula n)),
      prev.length = base + acc.length →
      (∀ t < acc.length, prev.getD (base + t) .falsum = substFormula σ (acc.getD t .falsum)) →
      efStepsValid ([] : List (FregeFormula k)) ([] : List (FregeFormula (k + 0))) acc steps = true →
      fregeStepsValid cnf prev (steps.map (substClosedToFregeStep base σ)) = true ∧
      (fregeRun prev (steps.map (substClosedToFregeStep base σ))).length = prev.length + steps.length ∧
      (∀ t < (efRun ([] : List (FregeFormula (k + 0))) acc steps).length,
        (fregeRun prev (steps.map (substClosedToFregeStep base σ))).getD (base + t) .falsum =
          substFormula σ ((efRun ([] : List (FregeFormula (k + 0))) acc steps).getD t .falsum)) ∧
      (∀ ψ ∈ fregeRun prev (steps.map (substClosedToFregeStep base σ)),
        (∃ ψ0 ∈ prev, ψ = ψ0) ∨
        ∃ χ ∈ efRun ([] : List (FregeFormula (k + 0))) acc steps, ψ = substFormula σ χ)
  | [], acc, prev, _, hagree, _ => by
      refine ⟨rfl, rfl, (fun t ht => hagree t ht), fun ψ hψ => Or.inl ⟨ψ, hψ, rfl⟩⟩
  | s :: rest, acc, prev, hlen, hagree, hval => by
      dsimp only [efStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hsVal : FregeStep.isValid cnf prev (substClosedToFregeStep base σ s) = true := by
        cases s with
        | hyp _ =>
            exact False.elim (List.not_mem_nil
              (of_decide_eq_true (by dsimp only [EFStep.isValid] at hval; exact hval.1)))
        | extFwd _ =>
            dsimp only [EFStep.isValid] at hval; rw [Bool.and_eq_true] at hval
            exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true hval.1.1))
        | extBwd _ =>
            dsimp only [EFStep.isValid] at hval; rw [Bool.and_eq_true] at hval
            exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true hval.1.1))
        | axK _ _ => rfl
        | axS _ _ _ => rfl
        | axDN _ => rfl
        | mp i j =>
            have hv := hval.1
            dsimp only [EFStep.isValid] at hv
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
            rcases hv with ⟨⟨hi, hj⟩, heq⟩
            cases hdj : acc.getD j .falsum with
            | imp α β =>
                rw [hdj, decide_eq_true_eq] at heq
                dsimp only [substClosedToFregeStep, FregeStep.isValid]
                rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                refine ⟨⟨by omega, by omega⟩, ?_⟩
                rw [hagree i hi, hagree j hj, hdj, heq]
                simp only [substFormula, decide_eq_true_eq]
            | var _ => rw [hdj] at heq; cases heq
            | falsum => rw [hdj] at heq; cases heq
      have hsForm : (substClosedToFregeStep base σ s).formula prev =
          substFormula σ (s.formula ([] : List (FregeFormula (k + 0))) acc) := by
        cases s with
        | hyp _ =>
            exact False.elim (List.not_mem_nil
              (of_decide_eq_true (by dsimp only [EFStep.isValid] at hval; exact hval.1)))
        | extFwd _ =>
            dsimp only [EFStep.isValid] at hval; rw [Bool.and_eq_true] at hval
            exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true hval.1.1))
        | extBwd _ =>
            dsimp only [EFStep.isValid] at hval; rw [Bool.and_eq_true] at hval
            exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true hval.1.1))
        | axK α β => rfl
        | axS α β γ => rfl
        | axDN α =>
            simp only [substClosedToFregeStep, FregeStep.formula, EFStep.formula,
              FregeFormula.neg, substFormula]
        | mp i j =>
            have hv := hval.1
            dsimp only [EFStep.isValid] at hv
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
            rcases hv with ⟨⟨hi, hj⟩, heq⟩
            cases hdj : acc.getD j .falsum with
            | imp α β =>
                dsimp only [substClosedToFregeStep, FregeStep.formula, EFStep.formula]
                rw [hagree j hj, hdj]; rfl
            | var _ => rw [hdj] at heq; cases heq
            | falsum => rw [hdj] at heq; cases heq
      let f' := s.formula ([] : List (FregeFormula (k + 0))) acc
      let acc' := acc ++ [f']
      let prev' := prev ++ [(substClosedToFregeStep base σ s).formula prev]
      have hlen' : prev'.length = base + acc'.length := by
        simp only [prev', acc', List.length_append, List.length_singleton, hlen]; omega
      have hagree' : ∀ t < acc'.length,
          prev'.getD (base + t) .falsum = substFormula σ (acc'.getD t .falsum) := by
        intro t ht
        simp only [acc', List.length_append, List.length_singleton] at ht
        by_cases hlt : t < acc.length
        · have hp1 : prev'.getD (base + t) .falsum = prev.getD (base + t) .falsum := by
            have hbt : base + t < prev.length := by rw [hlen]; exact Nat.add_lt_add_left hlt base
            simp only [prev', List.getD_eq_getElem?_getD, List.getElem?_append_left hbt]
          have ha1 : acc'.getD t .falsum = acc.getD t .falsum := by
            simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hp1, ha1, hagree t hlt]
        · have hteq : t = acc.length := by omega
          subst hteq
          have hp2 : prev'.getD (base + acc.length) .falsum =
              (substClosedToFregeStep base σ s).formula prev := by
            simp only [prev', List.getD_eq_getElem?_getD, ← hlen,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          have ha2 : acc'.getD acc.length .falsum = f' := by
            simp only [acc', List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          rw [hp2, ha2, hsForm]
      have ih := substClosedToFregeSteps_spec cnf base σ rest acc' prev' hlen' hagree' hval.2
      simp only [List.map_cons, fregeStepsValid, fregeRun, Bool.and_eq_true]
      refine ⟨⟨hsVal, ih.1⟩, ?_, ih.2.2.1, ?_⟩
      · rw [ih.2.1]; dsimp only [prev']
        rw [List.length_append, List.length_singleton, List.length_cons]; omega
      · intro ψ hψ
        rcases ih.2.2.2 ψ hψ with ⟨ψ0, hψ0, hψ_eq⟩ | hrec
        · subst hψ_eq
          rcases List.mem_append.mp hψ0 with hp | hs1
          · exact Or.inl ⟨ψ, hp, rfl⟩
          · obtain h_eq := List.mem_singleton.mp hs1
            refine Or.inr ⟨f', ?_, h_eq.trans hsForm⟩
            have hstep : f' ∈ acc' := List.mem_append_right _ List.mem_cons_self
            exact efRun_mem_mono ([] : List (FregeFormula (k + 0))) rest acc' hstep
        · exact Or.inr hrec

private theorem substClosedToFregeSteps_mem {k n : Nat} (cnf : CNF n) (base : Nat)
    (σ : Fin k → FregeFormula n) (steps : List (EFStep k 0)) (prev : List (FregeFormula n))
    (hlen : prev.length = base)
    (hval : efStepsValid ([] : List (FregeFormula k)) ([] : List (FregeFormula (k + 0))) [] steps = true) :
    ∀ ψ ∈ fregeRun prev (steps.map (substClosedToFregeStep base σ)),
      (∃ ψ0 ∈ prev, ψ = ψ0) ∨
      ∃ χ ∈ efRun ([] : List (FregeFormula (k + 0))) [] steps, ψ = substFormula σ χ := by
  -- Re-use `substClosedToFregeSteps_spec` directly with `acc = []`!
  have hspec := substClosedToFregeSteps_spec cnf base σ steps [] prev (by simpa using hlen)
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) hval
  exact hspec.2.2.2

private def emitFregeSchema {k n : Nat} {cnf : CNF n} {φ : FregeFormula k}
    (b : FregeBuilder cnf) (sch : ClosedFregeSchema k φ) (σ : Fin k → FregeFormula n) :
    { p : FregeBuilder cnf × Nat //
      p.1.HasLine p.2 (substFormula σ φ) ∧
      p.1.lines.length = b.lines.length + sch.steps.length ∧
      (∀ i ψ, b.HasLine i ψ → p.1.HasLine i ψ) ∧
      (∀ {B Bσ : Nat}, b.MaxForm B → (∀ i, (σ i).formSize ≤ Bσ) →
        closedSchemaMaxForm sch * (1 + Bσ) ≤ B → p.1.MaxForm B) } := by
  let ss := sch.steps.map (substClosedToFregeStep b.lines.length σ)
  have hspec := substClosedToFregeSteps_spec cnf b.lines.length σ sch.steps [] b.lines
    (by simp) (fun _ h => False.elim (Nat.not_lt_zero _ h)) sch.valid
  let b' := b.appendSteps ss hspec.1
  let idx := b.lines.length + sch.steps.length - 1
  have hpos : 0 < sch.steps.length := List.length_pos_iff.mpr sch.nonempty
  have hlen_run : (efRun ([] : List (FregeFormula (k + 0))) [] sch.steps).length = sch.steps.length := by
    have h := efRun_length ([] : List (FregeFormula (k + 0))) [] sch.steps
    simpa only [List.length_nil, Nat.zero_add] using h
  have hlines_len : b'.lines.length = b.lines.length + sch.steps.length := hspec.2.1
  have hline : b'.HasLine idx (substFormula σ φ) := by
    refine ⟨by rw [hlines_len]; omega, ?_⟩
    have hget := hspec.2.2.1 (sch.steps.length - 1) (by omega)
    rw [sch.last] at hget
    have hidx : b.lines.length + (sch.steps.length - 1) = idx := by dsimp only [idx]; omega
    rwa [hidx] at hget
  refine ⟨(b', idx), hline, hlines_len,
    (fun i ψ hi => b.hasLine_appendSteps_old ss hspec.1 hi), ?_⟩
  intro B Bσ hb hσ hB ψ hψ
  dsimp only [b', FregeBuilder.appendSteps] at hψ
  rcases hspec.2.2.2 ψ hψ with ⟨ψ0, hψ0, hψ_eq⟩ | ⟨χ, hχ, hψ_eq⟩
  · subst hψ_eq; exact hb ψ hψ0
  · subst hψ_eq
    have hχ_le : χ.formSize ≤ closedSchemaMaxForm sch :=
      (foldl_max_formSize_le (efRun ([] : List (FregeFormula (k + 0))) [] sch.steps) 1).1 χ hχ
    have hsub_le := substFormula_formSize_le σ Bσ hσ χ
    exact le_trans hsub_le (le_trans (Nat.mul_le_mul_right _ hχ_le) hB)

private def emitFregeMP {n : Nat} {cnf : CNF n} (b : FregeBuilder cnf)
    {i j : Nat} {φ ψ : FregeFormula n}
    (hi : b.HasLine i φ) (hj : b.HasLine j (.imp φ ψ)) :
    { p : FregeBuilder cnf × Nat //
      p.1.HasLine p.2 ψ ∧
      p.1.lines.length = b.lines.length + 1 ∧
      (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
      (∀ {B : Nat}, b.MaxForm B → ψ.formSize ≤ B → p.1.MaxForm B) } := by
  have hv : (FregeStep.mp i j).isValid cnf b.lines = true := by
    simp only [FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hi.1, hj.1⟩, ?_⟩
    rw [hj.2, hi.2]
    exact decide_eq_true rfl
  have hf : (FregeStep.mp i j).formula b.lines = ψ := by
    simp only [FregeStep.formula, hj.2]
  let b' := b.push (.mp i j) hv
  refine ⟨(b', b.lines.length), ?_, ?_, ?_, ?_⟩
  · have h := b.hasLine_push_self (.mp i j) hv
    rwa [hf] at h
  · simp [b', FregeBuilder.push]
  · intro k χ hk; exact b.hasLine_push_old _ hv hk
  · intro B hb hψ
    apply b.push_maxForm hb _ hv
    rwa [hf]

private structure ZeroEFDeriv {n : Nat} (hyps : List (FregeFormula n)) (goal : FregeFormula n) where
  deriv : EFDeriv hyps goal
  ext0 : deriv.extCount = 0

private def ZeroEFDeriv.hyp {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n)
    (hmem : φ ∈ hyps) : ZeroEFDeriv hyps φ :=
  ⟨efDeriv_hyp hyps φ hmem, rfl⟩

private def ZeroEFDeriv.id {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    ZeroEFDeriv hyps (φ.imp φ) :=
  ⟨efDeriv_id hyps φ, by dsimp [efDeriv_id, EFBuilder.toDeriv]⟩

private def ZeroEFDeriv.axK {n : Nat} (hyps : List (FregeFormula n)) (φ ψ : FregeFormula n) :
    ZeroEFDeriv hyps (.imp φ (.imp ψ φ)) :=
  ⟨efDeriv_axK hyps φ ψ, rfl⟩

private def ZeroEFDeriv.axDN {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    ZeroEFDeriv hyps (.imp φ.neg.neg φ) :=
  ⟨efDeriv_axDN hyps φ, rfl⟩

private def ZeroEFDeriv.exFalso {n : Nat} (hyps : List (FregeFormula n)) (φ : FregeFormula n) :
    ZeroEFDeriv hyps (.imp .falsum φ) :=
  ⟨efDeriv_exFalso hyps φ, by dsimp [efDeriv_exFalso, EFBuilder.toDeriv]⟩

private def ZeroEFDeriv.mp {n : Nat} {hyps : List (FregeFormula n)} {φ ψ : FregeFormula n}
    (d₁ : ZeroEFDeriv hyps φ) (d₂ : ZeroEFDeriv hyps (.imp φ ψ)) : ZeroEFDeriv hyps ψ :=
  ⟨efDeriv_mp d₁.deriv d₂.deriv, by dsimp [efDeriv_mp]; rw [d₁.ext0, d₂.ext0]⟩

private def ZeroEFDeriv.deduct {n : Nat} {φ : FregeFormula n} {hyps : List (FregeFormula n)}
    {goal : FregeFormula n} (d : ZeroEFDeriv (φ :: hyps) goal) : ZeroEFDeriv hyps (.imp φ goal) :=
  ⟨ef_deduction d.deriv, by dsimp [ef_deduction]; exact d.ext0⟩

private def ZeroEFDeriv.weaken {n : Nat} {hyps₁ hyps₂ : List (FregeFormula n)} {goal : FregeFormula n}
    (hsub : ∀ φ ∈ hyps₁, φ ∈ hyps₂) (d : ZeroEFDeriv hyps₁ goal) : ZeroEFDeriv hyps₂ goal :=
  ⟨efDeriv_weaken hsub d.deriv, by dsimp [efDeriv_weaken]; exact d.ext0⟩

private def ZeroEFDeriv.conjElimL {n : Nat} (hyps : List (FregeFormula n)) (φ ψ : FregeFormula n) :
    ZeroEFDeriv hyps (.imp (fregeAnd φ ψ) φ) :=
  ⟨efDeriv_conj_elimL hyps φ ψ, rfl⟩

private def ZeroEFDeriv.conjElimR {n : Nat} (hyps : List (FregeFormula n)) (φ ψ : FregeFormula n) :
    ZeroEFDeriv hyps (.imp (fregeAnd φ ψ) ψ) :=
  ⟨efDeriv_conj_elimR hyps φ ψ, rfl⟩

private def ZeroEFDeriv.conjIntro {n : Nat} (hyps : List (FregeFormula n)) (φ ψ : FregeFormula n) :
    ZeroEFDeriv hyps (.imp φ (.imp ψ (fregeAnd φ ψ))) :=
  ⟨efDeriv_conj_intro hyps φ ψ, rfl⟩

private def ZeroEFDeriv.toClosed {k : Nat} {φ : FregeFormula k} (d : ZeroEFDeriv [] φ) :
    ClosedFregeSchema k φ :=
  ClosedFregeSchema.ofEFDeriv d.deriv d.ext0

private def schAx :
    ClosedFregeSchema 1 (.imp (fregeAnd (.var 0) fregeTop) (fregeOr (.var 0) .falsum)) :=
  let v0 : FregeFormula 1 := .var 0
  let hyps : List (FregeFormula 1) := [v0.neg, fregeAnd v0 fregeTop]
  let hnv0 := ZeroEFDeriv.hyp hyps v0.neg List.mem_cons_self
  let hand := ZeroEFDeriv.hyp hyps (fregeAnd v0 fregeTop) (List.mem_cons_of_mem _ List.mem_cons_self)
  let hv0 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimL hyps v0 fregeTop)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hv0 hnv0)))

private def schHyp :
    ClosedFregeSchema 1 (.imp (.var 0) (.imp fregeTop (fregeOr (.var 0) .falsum))) :=
  let v0 : FregeFormula 1 := .var 0
  let hyps : List (FregeFormula 1) := [v0.neg, fregeTop, v0]
  let hnv0 := ZeroEFDeriv.hyp hyps v0.neg List.mem_cons_self
  let hv0 := ZeroEFDeriv.hyp hyps v0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hv0 hnv0))))

private def schBotL : ClosedFregeSchema 0 (.imp (fregeAnd .falsum fregeTop) .falsum) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.conjElimL [] .falsum fregeTop)

private def schTopR : ClosedFregeSchema 0 (.imp fregeTop (fregeOr fregeTop .falsum)) :=
  let hyps : List (FregeFormula 0) := [fregeTop.neg, fregeTop]
  let hnt := ZeroEFDeriv.hyp hyps fregeTop.neg List.mem_cons_self
  let ht := ZeroEFDeriv.hyp hyps fregeTop (List.mem_cons_of_mem _ List.mem_cons_self)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp ht hnt)))

private def schId1 : ClosedFregeSchema 1 (.imp (.var 0) (.var 0)) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.id [] (.var 0))

private def schConjElimL : ClosedFregeSchema 2 (.imp (fregeAnd (.var 0) (.var 1)) (.var 0)) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.conjElimL [] (.var 0) (.var 1))

private def schConjElimR : ClosedFregeSchema 2 (.imp (fregeAnd (.var 0) (.var 1)) (.var 1)) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.conjElimR [] (.var 0) (.var 1))

private def schTopIntro : ClosedFregeSchema 1 (.imp (.var 0) fregeTop) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.mp (ZeroEFDeriv.id [] .falsum) (ZeroEFDeriv.axK [] fregeTop (.var 0)))

private def schPairImp :
    ClosedFregeSchema 3 (.imp (.imp (.var 0) (.var 1))
      (.imp (.imp (.var 0) (.var 2)) (.imp (.var 0) (fregeAnd (.var 1) (.var 2))))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [v0, v0.imp v2, v0.imp v1]
  let hv0 := ZeroEFDeriv.hyp hyps v0 List.mem_cons_self
  let h02 := ZeroEFDeriv.hyp hyps (v0.imp v2) (List.mem_cons_of_mem _ List.mem_cons_self)
  let h01 := ZeroEFDeriv.hyp hyps (v0.imp v1)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hv1 := ZeroEFDeriv.mp hv0 h01
  let hv2 := ZeroEFDeriv.mp hv0 h02
  let hand := ZeroEFDeriv.mp hv2 (ZeroEFDeriv.mp hv1 (ZeroEFDeriv.conjIntro hyps v1 v2))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hand)))

private def schExFalso1 : ClosedFregeSchema 1 (.imp .falsum (.var 0)) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.exFalso [] (.var 0))

private def schDisjHere : ClosedFregeSchema 2 (.imp (.var 0) (fregeOr (.var 0) (.var 1))) :=
  let v0 : FregeFormula 2 := .var 0
  let v1 : FregeFormula 2 := .var 1
  let hyps : List (FregeFormula 2) := [v0.neg, v0]
  let hbot := ZeroEFDeriv.mp (ZeroEFDeriv.hyp hyps v0 (List.mem_cons_of_mem _ List.mem_cons_self))
    (ZeroEFDeriv.hyp hyps v0.neg List.mem_cons_self)
  let hv1 := ZeroEFDeriv.mp hbot (ZeroEFDeriv.exFalso hyps v1)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv1))

private def schDisjThere : ClosedFregeSchema 2 (.imp (.var 1) (fregeOr (.var 0) (.var 1))) :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.axK [] (.var 1) (FregeFormula.var 0).neg)

private def schOrElim :
    ClosedFregeSchema 3 (.imp (.imp (.var 0) (.var 2))
      (.imp (.imp (.var 1) (.var 2)) (.imp (fregeOr (.var 0) (.var 1)) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let outer : List (FregeFormula 3) := [fregeOr v0 v1, v1.imp v2, v0.imp v2]
  let inner : List (FregeFormula 3) := v2.neg :: outer
  let sub : List (FregeFormula 3) := v0 :: inner
  let h02s := ZeroEFDeriv.hyp sub (v0.imp v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let hv0s := ZeroEFDeriv.hyp sub v0 List.mem_cons_self
  let hn2s := ZeroEFDeriv.hyp sub v2.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hn0 := ZeroEFDeriv.deduct (ZeroEFDeriv.mp (ZeroEFDeriv.mp hv0s h02s) hn2s)
  let hor := ZeroEFDeriv.hyp inner (fregeOr v0 v1) (List.mem_cons_of_mem _ List.mem_cons_self)
  let hv1 := ZeroEFDeriv.mp hn0 hor
  let h12 := ZeroEFDeriv.hyp inner (v1.imp v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hv2 := ZeroEFDeriv.mp hv1 h12
  let hn2 := ZeroEFDeriv.hyp inner v2.neg List.mem_cons_self
  let hdn := ZeroEFDeriv.deduct (ZeroEFDeriv.mp hv2 hn2)
  let hv2o := ZeroEFDeriv.mp hdn (ZeroEFDeriv.axDN outer v2)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv2o)))

private def schSyl :
    ClosedFregeSchema 3 (.imp (.imp (.var 0) (.var 1)) (.imp (.imp (.var 1) (.var 2)) (.imp (.var 0) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [v0, v1.imp v2, v0.imp v1]
  let hv0 := ZeroEFDeriv.hyp hyps v0 List.mem_cons_self
  let h01 := ZeroEFDeriv.hyp hyps (v0.imp v1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let h12 := ZeroEFDeriv.hyp hyps (v1.imp v2) (List.mem_cons_of_mem _ List.mem_cons_self)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct
    (ZeroEFDeriv.mp (ZeroEFDeriv.mp hv0 h01) h12))))

private def schCut :
    ClosedFregeSchema 3 (.imp (.imp (.var 1) (fregeOr (.var 0) (.var 2)))
      (.imp (.imp (fregeAnd (.var 0) (.var 1)) (.var 2)) (.imp (.var 1) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let outer : List (FregeFormula 3) := [v1, (fregeAnd v0 v1).imp v2, v1.imp (fregeOr v0 v2)]
  let inner : List (FregeFormula 3) := v2.neg :: outer
  let hv1i := ZeroEFDeriv.hyp inner v1 (List.mem_cons_of_mem _ List.mem_cons_self)
  let h02i := ZeroEFDeriv.hyp inner (v1.imp (fregeOr v0 v2))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hori := ZeroEFDeriv.mp hv1i h02i
  let sub : List (FregeFormula 3) := v0 :: inner
  let hv0s := ZeroEFDeriv.hyp sub v0 List.mem_cons_self
  let hv1s := ZeroEFDeriv.hyp sub v1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hands := ZeroEFDeriv.mp hv1s (ZeroEFDeriv.mp hv0s (ZeroEFDeriv.conjIntro sub v0 v1))
  let h12s := ZeroEFDeriv.hyp sub ((fregeAnd v0 v1).imp v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hn2s := ZeroEFDeriv.hyp sub v2.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hn0i := ZeroEFDeriv.deduct (ZeroEFDeriv.mp (ZeroEFDeriv.mp hands h12s) hn2s)
  let hv2i := ZeroEFDeriv.mp hn0i hori
  let hn2i := ZeroEFDeriv.hyp inner v2.neg List.mem_cons_self
  let hdno := ZeroEFDeriv.deduct (ZeroEFDeriv.mp hv2i hn2i)
  let hv2o := ZeroEFDeriv.mp hdno (ZeroEFDeriv.axDN outer v2)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv2o)))

private def schNegL :
    ClosedFregeSchema 3 (.imp (.imp (.var 1) (fregeOr (.var 0) (.var 2)))
      (.imp (fregeAnd (FregeFormula.var 0).neg (.var 1)) (.var 2))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [fregeAnd v0.neg v1, v1.imp (fregeOr v0 v2)]
  let hand := ZeroEFDeriv.hyp hyps (fregeAnd v0.neg v1) List.mem_cons_self
  let hn0 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimL hyps v0.neg v1)
  let hv1 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimR hyps v0.neg v1)
  let h1o := ZeroEFDeriv.hyp hyps (v1.imp (fregeOr v0 v2)) (List.mem_cons_of_mem _ List.mem_cons_self)
  let hv2 := ZeroEFDeriv.mp hn0 (ZeroEFDeriv.mp hv1 h1o)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv2))

private def schNegR :
    ClosedFregeSchema 3 (.imp (.imp (fregeAnd (.var 0) (.var 1)) (.var 2))
      (.imp (.var 1) (fregeOr (FregeFormula.var 0).neg (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [v0.neg.neg, v1, (fregeAnd v0 v1).imp v2]
  let hv0 := ZeroEFDeriv.mp (ZeroEFDeriv.hyp hyps v0.neg.neg List.mem_cons_self) (ZeroEFDeriv.axDN hyps v0)
  let hv1 := ZeroEFDeriv.hyp hyps v1 (List.mem_cons_of_mem _ List.mem_cons_self)
  let hand := ZeroEFDeriv.mp hv1 (ZeroEFDeriv.mp hv0 (ZeroEFDeriv.conjIntro hyps v0 v1))
  let himp := ZeroEFDeriv.hyp hyps ((fregeAnd v0 v1).imp v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hand himp))))

private def schAndCongrL :
    ClosedFregeSchema 3
      (.imp (.imp (.var 0) (.var 1)) (.imp (fregeAnd (.var 0) (.var 2)) (fregeAnd (.var 1) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [fregeAnd v0 v2, v0.imp v1]
  let hand := ZeroEFDeriv.hyp hyps (fregeAnd v0 v2) List.mem_cons_self
  let hv0 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimL hyps v0 v2)
  let hv2 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimR hyps v0 v2)
  let hv1 := ZeroEFDeriv.mp hv0 (ZeroEFDeriv.hyp hyps (v0.imp v1) (List.mem_cons_of_mem _ List.mem_cons_self))
  let hres := ZeroEFDeriv.mp hv2 (ZeroEFDeriv.mp hv1 (ZeroEFDeriv.conjIntro hyps v1 v2))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hres))

private def schOrCongrL :
    ClosedFregeSchema 3
      (.imp (.imp (.var 0) (.var 1)) (.imp (fregeOr (.var 0) (.var 2)) (fregeOr (.var 1) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let outer : List (FregeFormula 3) := [v1.neg, fregeOr v0 v2, v0.imp v1]
  let sub : List (FregeFormula 3) := v0 :: outer
  let hn1s := ZeroEFDeriv.hyp sub v1.neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hv0s := ZeroEFDeriv.hyp sub v0 List.mem_cons_self
  let h01s := ZeroEFDeriv.hyp sub (v0.imp v1)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hn0 := ZeroEFDeriv.deduct (ZeroEFDeriv.mp (ZeroEFDeriv.mp hv0s h01s) hn1s)
  let hor := ZeroEFDeriv.hyp outer (fregeOr v0 v2) (List.mem_cons_of_mem _ List.mem_cons_self)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hn0 hor))))

private def schTopOr : ClosedFregeSchema 2 (.imp (.var 0) (fregeOr fregeTop (.var 1))) :=
  let v0 : FregeFormula 2 := .var 0
  let v1 : FregeFormula 2 := .var 1
  let hyps : List (FregeFormula 2) := [fregeTop.neg, v0]
  let hbot := ZeroEFDeriv.mp (ZeroEFDeriv.id hyps .falsum) (ZeroEFDeriv.hyp hyps fregeTop.neg List.mem_cons_self)
  let hv1 := ZeroEFDeriv.mp hbot (ZeroEFDeriv.exFalso hyps v1)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv1))

private def schBotAndL : ClosedFregeSchema 2 (.imp (fregeAnd .falsum (.var 0)) (.var 1)) :=
  let v0 : FregeFormula 2 := .var 0
  let v1 : FregeFormula 2 := .var 1
  let hyps : List (FregeFormula 2) := [fregeAnd .falsum v0]
  let hbot := ZeroEFDeriv.mp (ZeroEFDeriv.hyp hyps (fregeAnd .falsum v0) List.mem_cons_self)
    (ZeroEFDeriv.conjElimL hyps .falsum v0)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hbot (ZeroEFDeriv.exFalso hyps v1)))

private def schAndRCombine :
    ClosedFregeSchema 3 (.imp (fregeOr (.var 0) (.var 2))
      (.imp (fregeOr (.var 1) (.var 2)) (fregeOr (fregeAnd (.var 0) (.var 1)) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hmid : List (FregeFormula 3) := [(fregeAnd v0 v1).neg, fregeOr v1 v2, fregeOr v0 v2]
  let hsub : List (FregeFormula 3) := v2.neg :: hmid
  let contra : ∀ (x : FregeFormula 3),
      ZeroEFDeriv hsub (.imp (fregeOr x v2) x) := fun x =>
    let hs2 : List (FregeFormula 3) := x.neg :: (fregeOr x v2) :: hsub
    let hnxs := ZeroEFDeriv.hyp hs2 x.neg List.mem_cons_self
    let hors := ZeroEFDeriv.hyp hs2 (fregeOr x v2) (List.mem_cons_of_mem _ List.mem_cons_self)
    let hn2s := ZeroEFDeriv.hyp hs2 v2.neg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    let hbot := ZeroEFDeriv.mp (ZeroEFDeriv.mp hnxs hors) hn2s
    let h1 := ZeroEFDeriv.deduct hbot
    let hdn := ZeroEFDeriv.axDN ((fregeOr x v2) :: hsub) x
    ZeroEFDeriv.deduct (ZeroEFDeriv.mp h1 hdn)
  let hv0 := ZeroEFDeriv.mp (ZeroEFDeriv.hyp hsub (fregeOr v0 v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (contra v0)
  let hv1 := ZeroEFDeriv.mp (ZeroEFDeriv.hyp hsub (fregeOr v1 v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (contra v1)
  let hand := ZeroEFDeriv.mp hv1 (ZeroEFDeriv.mp hv0 (ZeroEFDeriv.conjIntro hsub v0 v1))
  let hn12 := ZeroEFDeriv.hyp hsub (fregeAnd v0 v1).neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hdn2 := ZeroEFDeriv.deduct (ZeroEFDeriv.mp hand hn12)
  let hv2 := ZeroEFDeriv.mp hdn2 (ZeroEFDeriv.axDN hmid v2)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv2)))

private def schDistImp :
    ClosedFregeSchema 3 (.imp (.imp (.var 1) (.var 2)) (.imp (.imp (.var 0) (.var 1)) (.imp (.var 0) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [v0, v0.imp v1, v1.imp v2]
  let hv0 := ZeroEFDeriv.hyp hyps v0 List.mem_cons_self
  let h01 := ZeroEFDeriv.hyp hyps (v0.imp v1) (List.mem_cons_of_mem _ List.mem_cons_self)
  let h12 := ZeroEFDeriv.hyp hyps (v1.imp v2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct
    (ZeroEFDeriv.mp (ZeroEFDeriv.mp hv0 h01) h12))))

private def schTop : ClosedFregeSchema 0 fregeTop :=
  ZeroEFDeriv.toClosed (ZeroEFDeriv.id [] .falsum)

private def schClauseStep :
    ClosedFregeSchema 3 (.imp (.imp (.var 1) (.var 2))
      (.imp (.imp (FregeFormula.var 0).neg (.var 1)) (fregeOr (.var 0) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [v0.neg, v0.neg.imp v1, v1.imp v2]
  let hn0 := ZeroEFDeriv.hyp hyps v0.neg List.mem_cons_self
  let h01 := ZeroEFDeriv.hyp hyps (v0.neg.imp v1) (List.mem_cons_of_mem _ List.mem_cons_self)
  let h12 := ZeroEFDeriv.hyp hyps (v1.imp v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct
    (ZeroEFDeriv.mp (ZeroEFDeriv.mp hn0 h01) h12))))

private def schOrLComb2 :
    ClosedFregeSchema 3 (.imp (.imp (.var 0) (.imp (.var 1) (.var 2)))
      (.imp (fregeAnd (.var 0) (.var 1)) (.var 2))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [fregeAnd v0 v1, v0.imp (v1.imp v2)]
  let hand := ZeroEFDeriv.hyp hyps (fregeAnd v0 v1) List.mem_cons_self
  let hv0 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimL hyps v0 v1)
  let hv1 := ZeroEFDeriv.mp hand (ZeroEFDeriv.conjElimR hyps v0 v1)
  let himp := ZeroEFDeriv.hyp hyps (v0.imp (v1.imp v2)) (List.mem_cons_of_mem _ List.mem_cons_self)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hv1 (ZeroEFDeriv.mp hv0 himp))))

private def schCurryAnd :
    ClosedFregeSchema 3 (.imp (.imp (fregeAnd (.var 0) (.var 1)) (.var 2))
      (.imp (.var 0) (.imp (.var 1) (.var 2)))) :=
  let v0 : FregeFormula 3 := .var 0
  let v1 : FregeFormula 3 := .var 1
  let v2 : FregeFormula 3 := .var 2
  let hyps : List (FregeFormula 3) := [v1, v0, (fregeAnd v0 v1).imp v2]
  let hv0 := ZeroEFDeriv.hyp hyps v0 (List.mem_cons_of_mem _ List.mem_cons_self)
  let hv1 := ZeroEFDeriv.hyp hyps v1 List.mem_cons_self
  let hand := ZeroEFDeriv.mp hv1 (ZeroEFDeriv.mp hv0 (ZeroEFDeriv.conjIntro hyps v0 v1))
  let himp := ZeroEFDeriv.hyp hyps ((fregeAnd v0 v1).imp v2)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hand himp))))

private def schAndR4 :
    ClosedFregeSchema 4 (.imp (.imp (.var 3) (fregeOr (.var 0) (.var 2)))
      (.imp (.imp (.var 3) (fregeOr (.var 1) (.var 2)))
        (.imp (.var 3) (fregeOr (fregeAnd (.var 0) (.var 1)) (.var 2))))) :=
  let v0 : FregeFormula 4 := .var 0
  let v1 : FregeFormula 4 := .var 1
  let v2 : FregeFormula 4 := .var 2
  let v3 : FregeFormula 4 := .var 3
  let hmid : List (FregeFormula 4) :=
    [(fregeAnd v0 v1).neg, v3, v3.imp (fregeOr v1 v2), v3.imp (fregeOr v0 v2)]
  let hsub : List (FregeFormula 4) := v2.neg :: hmid
  let hv3s := ZeroEFDeriv.hyp hsub v3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let h02s := ZeroEFDeriv.hyp hsub (v3.imp (fregeOr v0 v2))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  let h12s := ZeroEFDeriv.hyp hsub (v3.imp (fregeOr v1 v2))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let contra : ∀ (x : FregeFormula 4), ZeroEFDeriv hsub (fregeOr x v2) → ZeroEFDeriv hsub x :=
    fun x hx =>
      let hs2 : List (FregeFormula 4) := x.neg :: hsub
      let hnxs := ZeroEFDeriv.hyp hs2 x.neg List.mem_cons_self
      let hxs := ZeroEFDeriv.weaken (fun _ h => List.mem_cons_of_mem _ h) hx
      let hv2s := ZeroEFDeriv.mp hnxs hxs
      let hn2s := ZeroEFDeriv.hyp hs2 v2.neg (List.mem_cons_of_mem _ List.mem_cons_self)
      ZeroEFDeriv.mp (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hv2s hn2s)) (ZeroEFDeriv.axDN hsub x)
  let hv0 := contra v0 (ZeroEFDeriv.mp hv3s h02s)
  let hv1 := contra v1 (ZeroEFDeriv.mp hv3s h12s)
  let hand := ZeroEFDeriv.mp hv1 (ZeroEFDeriv.mp hv0 (ZeroEFDeriv.conjIntro hsub v0 v1))
  let hn12 := ZeroEFDeriv.hyp hsub (fregeAnd v0 v1).neg (List.mem_cons_of_mem _ List.mem_cons_self)
  let hv2 := ZeroEFDeriv.mp (ZeroEFDeriv.deduct (ZeroEFDeriv.mp hand hn12)) (ZeroEFDeriv.axDN hmid v2)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv2))))

private def schOrL4 :
    ClosedFregeSchema 4 (.imp (.imp (fregeAnd (.var 0) (.var 2)) (.var 3))
      (.imp (.imp (fregeAnd (.var 1) (.var 2)) (.var 3))
        (.imp (fregeAnd (fregeOr (.var 0) (.var 1)) (.var 2)) (.var 3)))) :=
  let v0 : FregeFormula 4 := .var 0
  let v1 : FregeFormula 4 := .var 1
  let v2 : FregeFormula 4 := .var 2
  let v3 : FregeFormula 4 := .var 3
  let outer : List (FregeFormula 4) :=
    [fregeAnd (fregeOr v0 v1) v2, (fregeAnd v1 v2).imp v3, (fregeAnd v0 v2).imp v3]
  let inner : List (FregeFormula 4) := v3.neg :: outer
  let hand_i := ZeroEFDeriv.hyp inner (fregeAnd (fregeOr v0 v1) v2)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  let hor_i := ZeroEFDeriv.mp hand_i (ZeroEFDeriv.conjElimL inner (fregeOr v0 v1) v2)
  let hv2_i := ZeroEFDeriv.mp hand_i (ZeroEFDeriv.conjElimR inner (fregeOr v0 v1) v2)
  let hn3_i := ZeroEFDeriv.hyp inner v3.neg List.mem_cons_self
  let h13_i := ZeroEFDeriv.hyp inner ((fregeAnd v1 v2).imp v3)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let h03_i := ZeroEFDeriv.hyp inner ((fregeAnd v0 v2).imp v3)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let sub : List (FregeFormula 4) := v0 :: inner
  let hv2_s := ZeroEFDeriv.weaken (fun _ h => List.mem_cons_of_mem _ h) hv2_i
  let hn3_s := ZeroEFDeriv.weaken (fun _ h => List.mem_cons_of_mem _ h) hn3_i
  let h03_s := ZeroEFDeriv.weaken (fun _ h => List.mem_cons_of_mem _ h) h03_i
  let hand0_s := ZeroEFDeriv.mp hv2_s (ZeroEFDeriv.mp (ZeroEFDeriv.hyp sub v0 List.mem_cons_self)
    (ZeroEFDeriv.conjIntro sub v0 v2))
  let hn0_i := ZeroEFDeriv.deduct (ZeroEFDeriv.mp (ZeroEFDeriv.mp hand0_s h03_s) hn3_s)
  let hv1_i := ZeroEFDeriv.mp hn0_i hor_i
  let hand1_i := ZeroEFDeriv.mp hv2_i (ZeroEFDeriv.mp hv1_i (ZeroEFDeriv.conjIntro inner v1 v2))
  let hv3_o := ZeroEFDeriv.mp (ZeroEFDeriv.deduct (ZeroEFDeriv.mp (ZeroEFDeriv.mp hand1_i h13_i) hn3_i))
    (ZeroEFDeriv.axDN outer v3)
  ZeroEFDeriv.toClosed (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct (ZeroEFDeriv.deduct hv3_o)))

private def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxNatList xs)

private theorem mem_le_maxNatList {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ maxNatList xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact le_max_left _ _
      · exact le_trans (ih hy) (le_max_right _ _)

private theorem le_maxNatList_add {x c : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ maxNatList xs + c :=
  Nat.le_trans (mem_le_maxNatList hx) (Nat.le_add_right _ _)

private def max4 (a b c d : Nat) : Nat := max (max a b) (max c d)

private theorem max4_1 (a b c d : Nat) : a ≤ max4 a b c d :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private theorem max4_2 (a b c d : Nat) : b ≤ max4 a b c d :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private theorem max4_3 (a b c d : Nat) : c ≤ max4 a b c d :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private theorem max4_4 (a b c d : Nat) : d ≤ max4 a b c d :=
  le_trans (le_max_right _ _) (le_max_right _ _)

attribute [irreducible] schAx schHyp schBotL schTopR schId1 schConjElimL schConjElimR
  schTopIntro schPairImp schExFalso1 schDisjHere schDisjThere schOrElim schSyl schCut
  schNegL schNegR schAndCongrL schOrCongrL schTopOr schBotAndL schAndRCombine schOrLComb2
  schCurryAnd schTop schAndR4 schOrL4 closedSchemaMaxForm

private def schSG0 : Nat := max4 schAx.steps.length schHyp.steps.length schBotL.steps.length schTopR.steps.length
private def schSG1 : Nat :=
  max4 schId1.steps.length schConjElimL.steps.length schConjElimR.steps.length schTopIntro.steps.length
private def schSG2 : Nat :=
  max4 schPairImp.steps.length schExFalso1.steps.length schDisjHere.steps.length schDisjThere.steps.length
private def schSG3 : Nat := max4 schOrElim.steps.length schSyl.steps.length schCut.steps.length schNegL.steps.length
private def schSG4 : Nat :=
  max4 schNegR.steps.length schAndCongrL.steps.length schOrCongrL.steps.length schTopOr.steps.length
private def schSG5 : Nat :=
  max4 schBotAndL.steps.length schAndRCombine.steps.length schOrLComb2.steps.length schCurryAnd.steps.length
private def schSG6 : Nat := max4 schTop.steps.length schAndR4.steps.length schOrL4.steps.length 10
private def schSGB : Nat := max4 schSG0 schSG1 schSG2 schSG3

private def schS3Max : Nat := max4 schSGB schSG4 schSG5 schSG6

private theorem opaque_add2_le_twice_add4 {a m : Nat} (h : a ≤ m) :
    a + 2 ≤ m + m + 4 := by omega

private theorem opaque_add_m2_le_twice_add4 {a m : Nat} (h : a ≤ m) :
    a + (m + 2) ≤ m + m + 4 := by omega

private theorem opaque_le_twice_add4 (m : Nat) : m ≤ m + m + 4 := by omega

private def schFG0 : Nat :=
  max4 (closedSchemaMaxForm schAx) (closedSchemaMaxForm schHyp)
    (closedSchemaMaxForm schBotL) (closedSchemaMaxForm schTopR)
private def schFG1 : Nat :=
  max4 (closedSchemaMaxForm schId1) (closedSchemaMaxForm schConjElimL)
    (closedSchemaMaxForm schConjElimR) (closedSchemaMaxForm schTopIntro)
private def schFG2 : Nat :=
  max4 (closedSchemaMaxForm schPairImp) (closedSchemaMaxForm schExFalso1)
    (closedSchemaMaxForm schDisjHere) (closedSchemaMaxForm schDisjThere)
private def schFG3 : Nat :=
  max4 (closedSchemaMaxForm schOrElim) (closedSchemaMaxForm schSyl)
    (closedSchemaMaxForm schCut) (closedSchemaMaxForm schNegL)
private def schFG4 : Nat :=
  max4 (closedSchemaMaxForm schNegR) (closedSchemaMaxForm schAndCongrL)
    (closedSchemaMaxForm schOrCongrL) (closedSchemaMaxForm schTopOr)
private def schFG5 : Nat :=
  max4 (closedSchemaMaxForm schBotAndL) (closedSchemaMaxForm schAndRCombine)
    (closedSchemaMaxForm schOrLComb2) (closedSchemaMaxForm schCurryAnd)
private def schFG6 : Nat :=
  max4 (closedSchemaMaxForm schTop) (closedSchemaMaxForm schAndR4)
    (closedSchemaMaxForm schOrL4) 40
private def schFGB : Nat := max4 schFG0 schFG1 schFG2 schFG3

private def schF3Max : Nat := max4 schFGB schFG4 schFG5 schFG6

private def sub0 {n : Nat} : Fin 0 → FregeFormula n := Fin.elim0

private def sub1 {n : Nat} (a : FregeFormula n) : Fin 1 → FregeFormula n := fun _ => a

private def sub2 {n : Nat} (a b : FregeFormula n) : Fin 2 → FregeFormula n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def sub3 {n : Nat} (a b c : FregeFormula n) : Fin 3 → FregeFormula n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def sub4 {n : Nat} (a b c d : FregeFormula n) : Fin 4 → FregeFormula n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private theorem substFormula_top {k n : Nat} (σ : Fin k → FregeFormula n) :
    substFormula σ fregeTop = fregeTop := rfl

private theorem substFormula_and {k n : Nat} (σ : Fin k → FregeFormula n) (φ ψ : FregeFormula k) :
    substFormula σ (fregeAnd φ ψ) = fregeAnd (substFormula σ φ) (substFormula σ ψ) := rfl

private theorem substFormula_or {k n : Nat} (σ : Fin k → FregeFormula n) (φ ψ : FregeFormula k) :
    substFormula σ (fregeOr φ ψ) = fregeOr (substFormula σ φ) (substFormula σ ψ) := rfl

private theorem substFormula_neg {k n : Nat} (σ : Fin k → FregeFormula n) (φ : FregeFormula k) :
    substFormula σ φ.neg = (substFormula σ φ).neg := rfl

private def ac0ToFrege {n : Nat} : AC02Formula n → FregeFormula n
  | .var v => .var v
  | .const false => .falsum
  | .const true => fregeTop
  | .neg φ => (ac0ToFrege φ).neg
  | .andList fs => fregeConj (fs.map ac0ToFrege)
  | .orList fs => fregeDisj (fs.map ac0ToFrege)
  | .xorList _ => .falsum

private def seqToFrege {n : Nat} (S : AC0Sequent n) : FregeFormula n :=
  .imp (fregeConj (S.lhs.map ac0ToFrege)) (fregeDisj (S.rhs.map ac0ToFrege))

private theorem ac0ToFrege_clause {n : Nat} (c : Clause n) :
    ac0ToFrege (clauseToAC02 c) = clauseToFrege c := by
  induction c with
  | nil => simp [clauseToAC02, ac0ToFrege, fregeDisj, clauseToFrege]
  | cons l ls ih =>
      have hmap : clauseToAC02 (l :: ls) = .orList (litToAC02 l :: ls.map litToAC02) := rfl
      rw [hmap]
      simp only [ac0ToFrege, List.map_cons, fregeDisj]
      have hsub : fregeDisj (List.map ac0ToFrege (List.map litToAC02 ls)) = clauseToFrege ls := by
        simpa [clauseToAC02, ac0ToFrege] using ih
      rw [hsub]
      dsimp only [clauseToFrege, fregeOr]
      have hlit : ac0ToFrege (litToAC02 l) = litToFrege l := by
        dsimp only [litToAC02, litToFrege]
        cases h : l.sign <;> simp [h, ac0ToFrege]
      rw [hlit]

private theorem fregeConj_formSize_le {n : Nat} (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs, (ac0ToFrege f).formSize + 5 ≤ 10 * f.size) :
    (fregeConj (fs.map ac0ToFrege)).formSize ≤ 10 * AC02Formula.size.sumSize fs + 3 := by
  induction fs with
  | nil =>
      simp only [List.map_nil, fregeConj, fregeTop, FregeFormula.formSize,
        AC02Formula.size.sumSize, Nat.mul_zero, Nat.zero_add, le_refl]
  | cons f rest hrec =>
      simp only [List.map_cons, fregeConj, fregeAnd, FregeFormula.neg, FregeFormula.formSize,
        AC02Formula.size.sumSize]
      have hf := ih f List.mem_cons_self
      have hr := hrec (fun g hg => ih g (List.mem_cons_of_mem f hg))
      omega

private theorem fregeDisj_formSize_le {n : Nat} (fs : List (AC02Formula n))
    (ih : ∀ f ∈ fs, (ac0ToFrege f).formSize + 5 ≤ 10 * f.size) :
    (fregeDisj (fs.map ac0ToFrege)).formSize ≤ 10 * AC02Formula.size.sumSize fs + 1 := by
  induction fs with
  | nil =>
      simp only [List.map_nil, fregeDisj, FregeFormula.formSize,
        AC02Formula.size.sumSize, Nat.mul_zero, Nat.zero_add, le_refl]
  | cons f rest hrec =>
      simp only [List.map_cons, fregeDisj, fregeOr, FregeFormula.neg, FregeFormula.formSize,
        AC02Formula.size.sumSize]
      have hf := ih f List.mem_cons_self
      have hr := hrec (fun g hg => ih g (List.mem_cons_of_mem f hg))
      omega

private theorem ac0ToFrege_formSize_add5_le {n : Nat} :
    ∀ (φ : AC02Formula n), (ac0ToFrege φ).formSize + 5 ≤ 10 * φ.size
  | .var _ => by simp [ac0ToFrege, FregeFormula.formSize, AC02Formula.size]
  | .const b => by cases b <;> simp [ac0ToFrege, fregeTop, FregeFormula.formSize, AC02Formula.size]
  | .neg φ => by
      have ih := ac0ToFrege_formSize_add5_le φ
      simp only [ac0ToFrege, FregeFormula.neg, FregeFormula.formSize, AC02Formula.size]
      omega
  | .andList fs => by
      have h : (fregeConj (fs.map ac0ToFrege)).formSize ≤ 10 * AC02Formula.size.sumSize fs + 3 :=
        fregeConj_formSize_le fs (fun f hf => ac0ToFrege_formSize_add5_le f)
      simp only [ac0ToFrege, AC02Formula.size]
      omega
  | .orList fs => by
      have h : (fregeDisj (fs.map ac0ToFrege)).formSize ≤ 10 * AC02Formula.size.sumSize fs + 1 :=
        fregeDisj_formSize_le fs (fun f hf => ac0ToFrege_formSize_add5_le f)
      simp only [ac0ToFrege, AC02Formula.size]
      omega
  | .xorList _ => by
      simp only [ac0ToFrege, FregeFormula.formSize, AC02Formula.size]
      omega

private theorem ac0ToFrege_formSize_le {n : Nat} (φ : AC02Formula n) :
    (ac0ToFrege φ).formSize ≤ 10 * φ.size := by
  have h := ac0ToFrege_formSize_add5_le φ
  omega

private theorem seqToFrege_formSize_le {n : Nat} (S : AC0Sequent n) :
    (seqToFrege S).formSize ≤ 10 * S.size := by
  have hc := fregeConj_formSize_le S.lhs (fun f _ => ac0ToFrege_formSize_add5_le f)
  have hd := fregeDisj_formSize_le S.rhs (fun f _ => ac0ToFrege_formSize_add5_le f)
  simp only [seqToFrege, FregeFormula.formSize, AC0Sequent.size]
  omega

private theorem fregeConj_formSize_sub_le {n : Nat} :
    ∀ (xs : List (AC02Formula n)),
      (fregeConj (xs.map ac0ToFrege)).formSize ≤ 10 * AC02Formula.size.sumSize xs + 3 :=
  fun xs => fregeConj_formSize_le xs (fun f _ => ac0ToFrege_formSize_add5_le f)

private theorem fregeDisj_formSize_sub_le {n : Nat} :
    ∀ (xs : List (AC02Formula n)),
      (fregeDisj (xs.map ac0ToFrege)).formSize ≤ 10 * AC02Formula.size.sumSize xs + 1 :=
  fun xs => fregeDisj_formSize_le xs (fun f _ => ac0ToFrege_formSize_add5_le f)

private theorem ac0Size_pos {n : Nat} (φ : AC02Formula n) : 1 ≤ φ.size := by
  cases φ <;> simp [AC02Formula.size]

private theorem ac0_mem_fregeConj_formSize_le {n : Nat} :
    ∀ {xs : List (AC02Formula n)} {x : AC02Formula n}, x ∈ xs →
      (ac0ToFrege x).formSize ≤ (fregeConj (xs.map ac0ToFrege)).formSize
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | z :: zs, x, hx => by
      simp only [List.map_cons, fregeConj, fregeAnd, FregeFormula.neg, FregeFormula.formSize]
      rcases List.mem_cons.mp hx with rfl | hzs
      · omega
      · have := ac0_mem_fregeConj_formSize_le hzs; omega

private theorem ac0_mem_fregeDisj_formSize_le {n : Nat} :
    ∀ {xs : List (AC02Formula n)} {x : AC02Formula n}, x ∈ xs →
      (ac0ToFrege x).formSize ≤ (fregeDisj (xs.map ac0ToFrege)).formSize
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | z :: zs, x, hx => by
      simp only [List.map_cons, fregeDisj, fregeOr, FregeFormula.neg, FregeFormula.formSize]
      rcases List.mem_cons.mp hx with rfl | hzs
      · omega
      · have := ac0_mem_fregeDisj_formSize_le hzs; omega

private theorem ac0_length_le_sumSize {n : Nat} (xs : List (AC02Formula n)) :
    xs.length ≤ AC02Formula.size.sumSize xs := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
      have hx := ac0Size_pos x
      simp only [List.length_cons, AC02Formula.size.sumSize]
      omega

private theorem ac0_mem_size_le_sumSize {n : Nat} {x : AC02Formula n} {xs : List (AC02Formula n)}
    (hx : x ∈ xs) : x.size ≤ AC02Formula.size.sumSize xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [AC02Formula.size.sumSize]
      rcases List.mem_cons.mp hx with rfl | hy
      · omega
      · have := ih hy; omega

private theorem ac0_sumSize_sublist_le {n : Nat} (xs : List (AC02Formula n)) (k : Nat)
    (hk : k < xs.length) : (xs.getD k (.const false)).size ≤ AC02Formula.size.sumSize xs := by
  have hm : xs.getD k (.const false) ∈ xs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  exact ac0_mem_size_le_sumSize hm

private theorem schAx_steps_le : schAx.steps.length ≤ schS3Max :=
  le_trans (max4_1 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schHyp_steps_le : schHyp.steps.length ≤ schS3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schBotL_steps_le : schBotL.steps.length ≤ schS3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schTopR_steps_le : schTopR.steps.length ≤ schS3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schConjElimL_steps_le : schConjElimL.steps.length ≤ schS3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_2 _ _ _ _) (max4_1 _ _ _ _))
private theorem schConjElimR_steps_le : schConjElimR.steps.length ≤ schS3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_2 _ _ _ _) (max4_1 _ _ _ _))
private theorem schTopIntro_steps_le : schTopIntro.steps.length ≤ schS3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_2 _ _ _ _) (max4_1 _ _ _ _))
private theorem schPairImp_steps_le : schPairImp.steps.length ≤ schS3Max :=
  le_trans (max4_1 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schExFalso1_steps_le : schExFalso1.steps.length ≤ schS3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schDisjHere_steps_le : schDisjHere.steps.length ≤ schS3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schDisjThere_steps_le : schDisjThere.steps.length ≤ schS3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schOrElim_steps_le : schOrElim.steps.length ≤ schS3Max :=
  le_trans (max4_1 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schSyl_steps_le : schSyl.steps.length ≤ schS3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schCut_steps_le : schCut.steps.length ≤ schS3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schNegL_steps_le : schNegL.steps.length ≤ schS3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schNegR_steps_le : schNegR.steps.length ≤ schS3Max :=
  le_trans (max4_1 _ _ _ _) (max4_2 _ _ _ _)
private theorem schAndCongrL_steps_le : schAndCongrL.steps.length ≤ schS3Max :=
  le_trans (max4_2 _ _ _ _) (max4_2 _ _ _ _)
private theorem schOrCongrL_steps_le : schOrCongrL.steps.length ≤ schS3Max :=
  le_trans (max4_3 _ _ _ _) (max4_2 _ _ _ _)
private theorem schTopOr_steps_le : schTopOr.steps.length ≤ schS3Max :=
  le_trans (max4_4 _ _ _ _) (max4_2 _ _ _ _)
private theorem schBotAndL_steps_le : schBotAndL.steps.length ≤ schS3Max :=
  le_trans (max4_1 _ _ _ _) (max4_3 _ _ _ _)
private theorem schTop_steps_le : schTop.steps.length ≤ schS3Max :=
  le_trans (max4_1 _ _ _ _) (max4_4 _ _ _ _)
private theorem schAndR4_steps_le : schAndR4.steps.length ≤ schS3Max :=
  le_trans (max4_2 _ _ _ _) (max4_4 _ _ _ _)
private theorem schOrL4_steps_le : schOrL4.steps.length ≤ schS3Max :=
  le_trans (max4_3 _ _ _ _) (max4_4 _ _ _ _)
private theorem ten_le_schS3Max : 10 ≤ schS3Max :=
  le_trans (max4_4 _ _ _ _) (max4_4 _ _ _ _)

private theorem schAx_forms_le : closedSchemaMaxForm schAx ≤ schF3Max :=
  le_trans (max4_1 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schHyp_forms_le : closedSchemaMaxForm schHyp ≤ schF3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schBotL_forms_le : closedSchemaMaxForm schBotL ≤ schF3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schTopR_forms_le : closedSchemaMaxForm schTopR ≤ schF3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_1 _ _ _ _) (max4_1 _ _ _ _))
private theorem schConjElimL_forms_le : closedSchemaMaxForm schConjElimL ≤ schF3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_2 _ _ _ _) (max4_1 _ _ _ _))
private theorem schConjElimR_forms_le : closedSchemaMaxForm schConjElimR ≤ schF3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_2 _ _ _ _) (max4_1 _ _ _ _))
private theorem schTopIntro_forms_le : closedSchemaMaxForm schTopIntro ≤ schF3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_2 _ _ _ _) (max4_1 _ _ _ _))
private theorem schPairImp_forms_le : closedSchemaMaxForm schPairImp ≤ schF3Max :=
  le_trans (max4_1 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schExFalso1_forms_le : closedSchemaMaxForm schExFalso1 ≤ schF3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schDisjHere_forms_le : closedSchemaMaxForm schDisjHere ≤ schF3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schDisjThere_forms_le : closedSchemaMaxForm schDisjThere ≤ schF3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_3 _ _ _ _) (max4_1 _ _ _ _))
private theorem schOrElim_forms_le : closedSchemaMaxForm schOrElim ≤ schF3Max :=
  le_trans (max4_1 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schSyl_forms_le : closedSchemaMaxForm schSyl ≤ schF3Max :=
  le_trans (max4_2 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schCut_forms_le : closedSchemaMaxForm schCut ≤ schF3Max :=
  le_trans (max4_3 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schNegL_forms_le : closedSchemaMaxForm schNegL ≤ schF3Max :=
  le_trans (max4_4 _ _ _ _) (le_trans (max4_4 _ _ _ _) (max4_1 _ _ _ _))
private theorem schNegR_forms_le : closedSchemaMaxForm schNegR ≤ schF3Max :=
  le_trans (max4_1 _ _ _ _) (max4_2 _ _ _ _)
private theorem schAndCongrL_forms_le : closedSchemaMaxForm schAndCongrL ≤ schF3Max :=
  le_trans (max4_2 _ _ _ _) (max4_2 _ _ _ _)
private theorem schOrCongrL_forms_le : closedSchemaMaxForm schOrCongrL ≤ schF3Max :=
  le_trans (max4_3 _ _ _ _) (max4_2 _ _ _ _)
private theorem schTopOr_forms_le : closedSchemaMaxForm schTopOr ≤ schF3Max :=
  le_trans (max4_4 _ _ _ _) (max4_2 _ _ _ _)
private theorem schBotAndL_forms_le : closedSchemaMaxForm schBotAndL ≤ schF3Max :=
  le_trans (max4_1 _ _ _ _) (max4_3 _ _ _ _)
private theorem schTop_forms_le : closedSchemaMaxForm schTop ≤ schF3Max :=
  le_trans (max4_1 _ _ _ _) (max4_4 _ _ _ _)
private theorem schAndR4_forms_le : closedSchemaMaxForm schAndR4 ≤ schF3Max :=
  le_trans (max4_2 _ _ _ _) (max4_4 _ _ _ _)
private theorem schOrL4_forms_le : closedSchemaMaxForm schOrL4 ≤ schF3Max :=
  le_trans (max4_3 _ _ _ _) (max4_4 _ _ _ _)
private theorem forty_le_schF3Max : 40 ≤ schF3Max :=
  le_trans (max4_4 _ _ _ _) (max4_4 _ _ _ _)

private structure SchStepBounds (S : Nat) : Prop where
  ax_le : schAx.steps.length ≤ S
  hyp_le : schHyp.steps.length ≤ S
  botL_le : schBotL.steps.length ≤ S
  topR_le : schTopR.steps.length ≤ S
  conjElimL_le : schConjElimL.steps.length ≤ S
  conjElimR_le : schConjElimR.steps.length ≤ S
  topIntro_le : schTopIntro.steps.length ≤ S
  pairImp_le : schPairImp.steps.length ≤ S
  exFalso1_le : schExFalso1.steps.length ≤ S
  disjHere_le : schDisjHere.steps.length ≤ S
  disjThere_le : schDisjThere.steps.length ≤ S
  orElim_le : schOrElim.steps.length ≤ S
  syl_le : schSyl.steps.length ≤ S
  cut_le : schCut.steps.length ≤ S
  negL_le : schNegL.steps.length ≤ S
  negR_le : schNegR.steps.length ≤ S
  andCongrL_le : schAndCongrL.steps.length ≤ S
  orCongrL_le : schOrCongrL.steps.length ≤ S
  topOr_le : schTopOr.steps.length ≤ S
  botAndL_le : schBotAndL.steps.length ≤ S
  top_le : schTop.steps.length ≤ S
  andR4_le : schAndR4.steps.length ≤ S
  orL4_le : schOrL4.steps.length ≤ S
  ten_le : 10 ≤ S

private structure SchFormBounds (F : Nat) : Prop where
  ax_le : closedSchemaMaxForm schAx ≤ F
  hyp_le : closedSchemaMaxForm schHyp ≤ F
  botL_le : closedSchemaMaxForm schBotL ≤ F
  topR_le : closedSchemaMaxForm schTopR ≤ F
  conjElimL_le : closedSchemaMaxForm schConjElimL ≤ F
  conjElimR_le : closedSchemaMaxForm schConjElimR ≤ F
  topIntro_le : closedSchemaMaxForm schTopIntro ≤ F
  pairImp_le : closedSchemaMaxForm schPairImp ≤ F
  exFalso1_le : closedSchemaMaxForm schExFalso1 ≤ F
  disjHere_le : closedSchemaMaxForm schDisjHere ≤ F
  disjThere_le : closedSchemaMaxForm schDisjThere ≤ F
  orElim_le : closedSchemaMaxForm schOrElim ≤ F
  syl_le : closedSchemaMaxForm schSyl ≤ F
  cut_le : closedSchemaMaxForm schCut ≤ F
  negL_le : closedSchemaMaxForm schNegL ≤ F
  negR_le : closedSchemaMaxForm schNegR ≤ F
  andCongrL_le : closedSchemaMaxForm schAndCongrL ≤ F
  orCongrL_le : closedSchemaMaxForm schOrCongrL ≤ F
  topOr_le : closedSchemaMaxForm schTopOr ≤ F
  botAndL_le : closedSchemaMaxForm schBotAndL ≤ F
  top_le : closedSchemaMaxForm schTop ≤ F
  andR4_le : closedSchemaMaxForm schAndR4 ≤ F
  orL4_le : closedSchemaMaxForm schOrL4 ≤ F
  forty_le : 40 ≤ F

private theorem mkSchStepBounds : SchStepBounds schS3Max :=
  ⟨schAx_steps_le, schHyp_steps_le, schBotL_steps_le, schTopR_steps_le,
   schConjElimL_steps_le, schConjElimR_steps_le, schTopIntro_steps_le, schPairImp_steps_le,
   schExFalso1_steps_le, schDisjHere_steps_le, schDisjThere_steps_le, schOrElim_steps_le,
   schSyl_steps_le, schCut_steps_le, schNegL_steps_le, schNegR_steps_le,
   schAndCongrL_steps_le, schOrCongrL_steps_le, schTopOr_steps_le, schBotAndL_steps_le,
   schTop_steps_le, schAndR4_steps_le, schOrL4_steps_le, ten_le_schS3Max⟩

private theorem mkSchFormBounds : SchFormBounds schF3Max :=
  ⟨schAx_forms_le, schHyp_forms_le, schBotL_forms_le, schTopR_forms_le,
   schConjElimL_forms_le, schConjElimR_forms_le, schTopIntro_forms_le, schPairImp_forms_le,
   schExFalso1_forms_le, schDisjHere_forms_le, schDisjThere_forms_le, schOrElim_forms_le,
   schSyl_forms_le, schCut_forms_le, schNegL_forms_le, schNegR_forms_le,
   schAndCongrL_forms_le, schOrCongrL_forms_le, schTopOr_forms_le, schBotAndL_forms_le,
   schTop_forms_le, schAndR4_forms_le, schOrL4_forms_le, forty_le_schF3Max⟩

private theorem maxForm_of_imp {n : Nat} {a b : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp a b).formSize ≤ B := by
  simp only [FregeFormula.formSize]; omega

private theorem maxForm_of_imp_imp {n : Nat} {a b c : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (.imp b c) (.imp a c)).formSize ≤ B := by
  simp only [FregeFormula.formSize]; omega

private theorem maxForm_of_imp_imp_conj {n : Nat} {a b c : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (.imp a c) (.imp a (fregeAnd b c))).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeAnd, FregeFormula.neg]; omega

private theorem maxForm_of_imp_imp_disj {n : Nat} {a b c : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (.imp b c) (.imp (fregeOr a b) c)).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeOr, FregeFormula.neg]; omega

private theorem fregeConj_cons_left {n : Nat} {y : AC02Formula n} {ys : List (AC02Formula n)} {M : Nat}
    (h : (fregeConj ((y :: ys).map ac0ToFrege)).formSize ≤ M) : (ac0ToFrege y).formSize ≤ M := by
  simp only [List.map_cons, fregeConj, fregeAnd, FregeFormula.neg, FregeFormula.formSize] at h; omega

private theorem fregeConj_cons_right {n : Nat} {y : AC02Formula n} {ys : List (AC02Formula n)} {M : Nat}
    (h : (fregeConj ((y :: ys).map ac0ToFrege)).formSize ≤ M) :
    (fregeConj (ys.map ac0ToFrege)).formSize ≤ M := by
  simp only [List.map_cons, fregeConj, fregeAnd, FregeFormula.neg, FregeFormula.formSize] at h; omega

private theorem fregeDisj_cons_left {n : Nat} {y : AC02Formula n} {ys : List (AC02Formula n)} {M : Nat}
    (h : (fregeDisj ((y :: ys).map ac0ToFrege)).formSize ≤ M) : (ac0ToFrege y).formSize ≤ M := by
  simp only [List.map_cons, fregeDisj, fregeOr, FregeFormula.neg, FregeFormula.formSize] at h; omega

private theorem fregeDisj_cons_right {n : Nat} {y : AC02Formula n} {ys : List (AC02Formula n)} {M : Nat}
    (h : (fregeDisj ((y :: ys).map ac0ToFrege)).formSize ≤ M) :
    (fregeDisj (ys.map ac0ToFrege)).formSize ≤ M := by
  simp only [List.map_cons, fregeDisj, fregeOr, FregeFormula.neg, FregeFormula.formSize] at h; omega

private theorem mul_add_succ_le_add2 (a b : Nat) :
    a * (b + 1) + (a + 1) ≤ (a + 2) * (b + 2) := by
  have : (a + 2) * (b + 2) = a * (b + 1) + a + 2 * b + 4 := by ring
  omega

private theorem step_le_unit_mul {S U b0 b1 steps k : Nat}
    (hSU : S ≤ U) (hlen : b1 = b0 + steps) (hsteps : steps ≤ S) :
    b1 ≤ b0 + U * (k + 1) := by
  have h1 : steps ≤ U := le_trans hsteps hSU
  have h2 : U ≤ U * (k + 1) := Nat.le_mul_of_pos_right U (Nat.succ_pos _)
  omega

private theorem step_rec_syl_le {S U b0 b1 b2 b3 steps k : Nat}
    (hSU : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (h1 : b1 = b0 + steps) (h2 : b2 ≤ b1 + U * (k + 1))
    (h3 : b3 ≤ b2 + S + 2) (hsteps : steps ≤ S) :
    b3 ≤ b0 + U * (k + 1 + 1) := by
  have hu : steps + (S + 2) ≤ U := hSU hsteps
  have hmul : U * (k + 1 + 1) = U * (k + 1) + U := by rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem rec_inj_syl_le {S U b0 b1 b2 b3 steps k : Nat}
    (hSU : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (h1 : b1 ≤ b0 + U * (k + 1)) (h2 : b2 = b1 + steps)
    (h3 : b3 ≤ b2 + S + 2) (hsteps : steps ≤ S) :
    b3 ≤ b0 + U * (k + 1 + 1) := by
  have hu : steps + (S + 2) ≤ U := hSU hsteps
  have hmul : U * (k + 1 + 1) = U * (k + 1) + U := by rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem rec_step_two_le {S U b0 b1 b2 b3 b4 steps k : Nat}
    (hSU : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (h1 : b1 ≤ b0 + U * (k + 1)) (h2 : b2 = b1 + steps)
    (h3 : b3 = b2 + 1) (h4 : b4 = b3 + 1) (hsteps : steps ≤ S) :
    b4 ≤ b0 + U * (k + 1 + 1) := by
  have hu : steps + 2 ≤ U := hSU hsteps
  have hmul : U * (k + 1 + 1) = U * (k + 1) + U := by rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem rec_cons_mul_unit_le {U b0 b1 b2 m k : Nat}
    (h1 : b1 ≤ b0 + U * m) (h2 : b2 ≤ b1 + U * (k * m)) :
    b2 ≤ b0 + U * ((k + 1) * m) := by
  have hmul : U * ((k + 1) * m) = U * m + U * (k * m) := by
    rw [Nat.add_mul k 1 m, Nat.one_mul, Nat.add_comm (k * m) m, Nat.mul_add]
  omega

private def emitFregeSyl {n : Nat} {cnf : CNF n} {S F M B : Nat}
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (b : FregeBuilder cnf) {i j : Nat} {α β γ : FregeFormula n}
    (hi : b.HasLine i (.imp α β)) (hj : b.HasLine j (.imp β γ))
    (ha : α.formSize ≤ M) (hb : β.formSize ≤ M) (hc : γ.formSize ≤ M)
    (hB : F * (1 + M) ≤ B) (hBM : 10 * M + 30 ≤ B) :
    { p : FregeBuilder cnf × Nat //
      p.1.HasLine p.2 (.imp α γ) ∧
      p.1.lines.length ≤ b.lines.length + S + 2 ∧
      (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
      (b.MaxForm B → p.1.MaxForm B) } := by
  obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
    emitFregeSchema b schSyl (sub3 α β γ)
  have hi1 := h1_old i (.imp α β) hi
  have hj1 := h1_old j (.imp β γ) hj
  have h1_sub : ∀ (t : Fin 3), (sub3 α β γ t).formSize ≤ M := by
    intro t; fin_cases t <;> assumption
  have h1_line' : b1.HasLine idx1 (.imp (.imp α β) (.imp (.imp β γ) (.imp α γ))) := h1_line
  obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ := emitFregeMP b1 hi1 h1_line'
  have hj2 := h2_old j (.imp β γ) hj1
  obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 hj2 h2_line
  refine ⟨(b3, idx3), h3_line, ?_, (fun k χ hk => h3_old _ _ (h2_old _ _ (h1_old _ _ hk))), ?_⟩
  · calc b3.lines.length = b2.lines.length + 1 := h3_len
      _ = (b1.lines.length + 1) + 1 := by rw [h2_len]
      _ = (b.lines.length + schSyl.steps.length) + 2 := by rw [h1_len]
      _ ≤ (b.lines.length + S) + 2 :=
          Nat.add_le_add_right (Nat.add_le_add_left hS.syl_le _) 2
  · intro hb_max
    have hb1 : b1.MaxForm B :=
      h1_max hb_max h1_sub (le_trans (Nat.mul_le_mul_right _ hF.syl_le) hB)
    have hb2 : b2.MaxForm B := h2_max hb1 (maxForm_of_imp_imp ha hb hc hBM)
    exact h3_max hb2 (maxForm_of_imp ha hc hBM)

private def emitConjProj {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B) :
    ∀ (xs : List (AC02Formula n)) (x : AC02Formula n),
      x ∈ xs →
      (fregeConj (xs.map ac0ToFrege)).formSize ≤ M →
      ∀ (b : FregeBuilder cnf),
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (.imp (fregeConj (xs.map ac0ToFrege)) (ac0ToFrege x)) ∧
        p.1.lines.length ≤ b.lines.length + U * (xs.length + 1) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) }
  | [], _, hx, _, _ => False.elim (List.not_mem_nil hx)
  | y :: ys, x, hx, hM, b => by
      have hyM : (ac0ToFrege y).formSize ≤ M := fregeConj_cons_left hM
      have hysM : (fregeConj (ys.map ac0ToFrege)).formSize ≤ M := fregeConj_cons_right hM
      by_cases heq : x = y
      · subst heq
        obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
          emitFregeSchema b schConjElimL (sub2 (ac0ToFrege x) (fregeConj (ys.map ac0ToFrege)))
        refine ⟨(b1, idx1), h1_line, step_le_unit_mul hSU h1_len hS.conjElimL_le, h1_old, fun hb_max => ?_⟩
        have hsub : ∀ t : Fin 2, (sub2 (ac0ToFrege x) (fregeConj (ys.map ac0ToFrege)) t).formSize ≤ M := by
          intro t; fin_cases t; exact hyM; exact hysM
        exact h1_max hb_max hsub (le_trans (Nat.mul_le_mul_right _ hF.conjElimL_le) hB)
      · have hmem : x ∈ ys := (List.mem_cons.mp hx).resolve_left heq
        obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
          emitFregeSchema b schConjElimR (sub2 (ac0ToFrege y) (fregeConj (ys.map ac0ToFrege)))
        obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
          emitConjProj S U F M B hSU hSU2 hS hF hBM hB ys x hmem hysM b1
        have h1_line2 := h2_old idx1 _ h1_line
        have hxM : (ac0ToFrege x).formSize ≤ M :=
          le_trans (ac0_mem_fregeConj_formSize_le hmem) hysM
        obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ :=
          emitFregeSyl hS hF b2 h1_line2 h2_line hM hysM hxM hB hBM
        refine ⟨(b3, idx3), h3_line, ?_, (fun k χ hk => h3_old _ _ (h2_old _ _ (h1_old _ _ hk))), ?_⟩
        · change b3.lines.length ≤ b.lines.length + U * ((y :: ys).length + 1)
          rw [List.length_cons]
          exact step_rec_syl_le hSU2 h1_len h2_len h3_len hS.conjElimR_le
        · intro hb_max
          have hsub : ∀ t : Fin 2, (sub2 (ac0ToFrege y) (fregeConj (ys.map ac0ToFrege)) t).formSize ≤ M := by
            intro t; fin_cases t; exact hyM; exact hysM
          have hb1 := h1_max hb_max hsub (le_trans (Nat.mul_le_mul_right _ hF.conjElimR_le) hB)
          exact h3_max (h2_max hb1)

private def emitConjFromList {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (A : FregeFormula n) (hAM : A.formSize ≤ M) :
    ∀ (ys : List (AC02Formula n)) (b : FregeBuilder cnf),
      (∀ y ∈ ys, { j : Nat // b.HasLine j (.imp A (ac0ToFrege y)) }) →
      (fregeConj (ys.map ac0ToFrege)).formSize ≤ M →
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (.imp A (fregeConj (ys.map ac0ToFrege))) ∧
        p.1.lines.length ≤ b.lines.length + U * (ys.length + 1) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) }
  | [], b, _, _ => by
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schTopIntro (sub1 A)
      refine ⟨(b1, idx1), h1_line, step_le_unit_mul hSU h1_len hS.topIntro_le, h1_old, fun hb_max => ?_⟩
      exact h1_max hb_max (fun _ => hAM) (le_trans (Nat.mul_le_mul_right _ hF.topIntro_le) hB)
  | y :: ys, b, hmem, hysM => by
      have hyM : (ac0ToFrege y).formSize ≤ M := fregeConj_cons_left hysM
      have hrestM : (fregeConj (ys.map ac0ToFrege)).formSize ≤ M := fregeConj_cons_right hysM
      obtain ⟨jy, hjy⟩ := hmem y List.mem_cons_self
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitConjFromList S U F M B hSU hS2 hS hF hBM hB A hAM ys b
          (fun z hz => hmem z (List.mem_cons_of_mem y hz)) hrestM
      have hjy1 := h1_old jy (.imp A (ac0ToFrege y)) hjy
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schPairImp (sub3 A (ac0ToFrege y) (fregeConj (ys.map ac0ToFrege)))
      have hjy2 := h2_old jy _ hjy1
      have h1_line2 := h2_old idx1 _ h1_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 hjy2 h2_line
      have h1_line3 := h3_old idx1 _ h1_line2
      obtain ⟨⟨b4, idx4⟩, h4_line, h4_len, h4_old, h4_max⟩ := emitFregeMP b3 h1_line3 h3_line
      refine ⟨(b4, idx4), h4_line, ?_,
        (fun k χ hk => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hk)))), ?_⟩
      · change b4.lines.length ≤ b.lines.length + U * ((y :: ys).length + 1)
        rw [List.length_cons]
        exact rec_step_two_le hS2 h1_len h2_len h3_len h4_len hS.pairImp_le
      · intro hb_max
        have hb1 := h1_max hb_max
        have hsub : ∀ t : Fin 3, (sub3 A (ac0ToFrege y) (fregeConj (ys.map ac0ToFrege)) t).formSize ≤ M := by
          intro t; fin_cases t; exact hAM; exact hyM; exact hrestM
        have hb2 := h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.pairImp_le) hB)
        have hb3 := h3_max hb2 (maxForm_of_imp_imp_conj hAM hyM hrestM hBM)
        exact h4_max hb3 (maxForm_of_imp hAM hysM hBM)

private def emitDisjInj {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B) :
    ∀ (xs : List (AC02Formula n)) (x : AC02Formula n),
      x ∈ xs →
      (fregeDisj (xs.map ac0ToFrege)).formSize ≤ M →
      ∀ (b : FregeBuilder cnf),
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (.imp (ac0ToFrege x) (fregeDisj (xs.map ac0ToFrege))) ∧
        p.1.lines.length ≤ b.lines.length + U * (xs.length + 1) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) }
  | [], _, hx, _, _ => False.elim (List.not_mem_nil hx)
  | y :: ys, x, hx, hM, b => by
      have hyM : (ac0ToFrege y).formSize ≤ M := fregeDisj_cons_left hM
      have hysM : (fregeDisj (ys.map ac0ToFrege)).formSize ≤ M := fregeDisj_cons_right hM
      by_cases heq : x = y
      · subst heq
        obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
          emitFregeSchema b schDisjHere (sub2 (ac0ToFrege x) (fregeDisj (ys.map ac0ToFrege)))
        refine ⟨(b1, idx1), h1_line, step_le_unit_mul hSU h1_len hS.disjHere_le, h1_old, fun hb_max => ?_⟩
        have hsub : ∀ t : Fin 2, (sub2 (ac0ToFrege x) (fregeDisj (ys.map ac0ToFrege)) t).formSize ≤ M := by
          intro t; fin_cases t; exact hyM; exact hysM
        exact h1_max hb_max hsub (le_trans (Nat.mul_le_mul_right _ hF.disjHere_le) hB)
      · have hmem : x ∈ ys := (List.mem_cons.mp hx).resolve_left heq
        obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
          emitDisjInj S U F M B hSU hSU2 hS hF hBM hB ys x hmem hysM b
        obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
          emitFregeSchema b1 schDisjThere (sub2 (ac0ToFrege y) (fregeDisj (ys.map ac0ToFrege)))
        have h1_line2 := h2_old idx1 _ h1_line
        have hxM : (ac0ToFrege x).formSize ≤ M :=
          le_trans (ac0_mem_fregeDisj_formSize_le hmem) hysM
        obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ :=
          emitFregeSyl hS hF b2 h1_line2 h2_line hxM hysM hM hB hBM
        refine ⟨(b3, idx3), h3_line, ?_, (fun k χ hk => h3_old _ _ (h2_old _ _ (h1_old _ _ hk))), ?_⟩
        · change b3.lines.length ≤ b.lines.length + U * ((y :: ys).length + 1)
          rw [List.length_cons]
          exact rec_inj_syl_le hSU2 h1_len h2_len h3_len hS.disjThere_le
        · intro hb_max
          have hb1 := h1_max hb_max
          have hsub : ∀ t : Fin 2, (sub2 (ac0ToFrege y) (fregeDisj (ys.map ac0ToFrege)) t).formSize ≤ M := by
            intro t; fin_cases t; exact hyM; exact hysM
          exact h3_max (h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.disjThere_le) hB))

private def emitDisjToTarget {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (C : FregeFormula n) (hCM : C.formSize ≤ M) :
    ∀ (ys : List (AC02Formula n)) (b : FregeBuilder cnf),
      (∀ y ∈ ys, { j : Nat // b.HasLine j (.imp (ac0ToFrege y) C) }) →
      (fregeDisj (ys.map ac0ToFrege)).formSize ≤ M →
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (.imp (fregeDisj (ys.map ac0ToFrege)) C) ∧
        p.1.lines.length ≤ b.lines.length + U * (ys.length + 1) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) }
  | [], b, _, _ => by
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schExFalso1 (sub1 C)
      refine ⟨(b1, idx1), h1_line, step_le_unit_mul hSU h1_len hS.exFalso1_le, h1_old, fun hb_max => ?_⟩
      exact h1_max hb_max (fun _ => hCM) (le_trans (Nat.mul_le_mul_right _ hF.exFalso1_le) hB)
  | y :: ys, b, hmem, hysM => by
      have hyM : (ac0ToFrege y).formSize ≤ M := fregeDisj_cons_left hysM
      have hrestM : (fregeDisj (ys.map ac0ToFrege)).formSize ≤ M := fregeDisj_cons_right hysM
      obtain ⟨jy, hjy⟩ := hmem y List.mem_cons_self
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitDisjToTarget S U F M B hSU hS2 hS hF hBM hB C hCM ys b
          (fun z hz => hmem z (List.mem_cons_of_mem y hz)) hrestM
      have hjy1 := h1_old jy (.imp (ac0ToFrege y) C) hjy
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schOrElim (sub3 (ac0ToFrege y) (fregeDisj (ys.map ac0ToFrege)) C)
      have hjy2 := h2_old jy _ hjy1
      have h1_line2 := h2_old idx1 _ h1_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 hjy2 h2_line
      have h1_line3 := h3_old idx1 _ h1_line2
      obtain ⟨⟨b4, idx4⟩, h4_line, h4_len, h4_old, h4_max⟩ := emitFregeMP b3 h1_line3 h3_line
      refine ⟨(b4, idx4), h4_line, ?_,
        (fun k χ hk => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hk)))), ?_⟩
      · change b4.lines.length ≤ b.lines.length + U * ((y :: ys).length + 1)
        rw [List.length_cons]
        exact rec_step_two_le hS2 h1_len h2_len h3_len h4_len hS.orElim_le
      · intro hb_max
        have hb1 := h1_max hb_max
        have hsub : ∀ t : Fin 3, (sub3 (ac0ToFrege y) (fregeDisj (ys.map ac0ToFrege)) C t).formSize ≤ M := by
          intro t; fin_cases t; exact hyM; exact hrestM; exact hCM
        have hb2 := h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.orElim_le) hB)
        have hb3 := h3_max hb2 (maxForm_of_imp_imp_disj hyM hrestM hCM hBM)
        exact h4_max hb3 (maxForm_of_imp hysM hCM hBM)

private def lookupLineZip {n : Nat} {cnf : CNF n} {b : FregeBuilder cnf}
    {F : AC02Formula n → FregeFormula n} :
    ∀ (js : List Nat) (zs : List (AC02Formula n)), js.length = zs.length →
      (∀ q ∈ js.zip zs, b.HasLine q.1 (F q.2)) →
      ∀ z ∈ zs, { j : Nat // b.HasLine j (F z) }
  | _, [], _, _, z, hz => False.elim (List.not_mem_nil hz)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | j :: jrest, w :: wrest, hlen, hzip, z, hz =>
      if heq : z = w then ⟨j, heq ▸ hzip (j, w) (by simp)⟩
      else lookupLineZip jrest wrest (by simp at hlen; exact hlen)
        (fun q hq => hzip q (by simp [hq])) z ((List.mem_cons.mp hz).resolve_left heq)

private def emitConjWeaken {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (xs : List (AC02Formula n)) (hxsM : (fregeConj (xs.map ac0ToFrege)).formSize ≤ M) :
    ∀ (ys : List (AC02Formula n)), (∀ y ∈ ys, y ∈ xs) →
      (fregeConj (ys.map ac0ToFrege)).formSize ≤ M →
      ∀ (b : FregeBuilder cnf),
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (.imp (fregeConj (xs.map ac0ToFrege)) (fregeConj (ys.map ac0ToFrege))) ∧
        p.1.lines.length ≤ b.lines.length + U * ((ys.length + 2) * (xs.length + 2)) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) } := by
  intro ys hsub hysM b
  have hgo : ∀ (zs : List (AC02Formula n)), (∀ z ∈ zs, z ∈ xs) →
      ∀ (b0 : FregeBuilder cnf),
      { p : FregeBuilder cnf × List Nat //
        p.2.length = zs.length ∧
        (∀ q ∈ p.2.zip zs, p.1.HasLine q.1 (.imp (fregeConj (xs.map ac0ToFrege)) (ac0ToFrege q.2))) ∧
        p.1.lines.length ≤ b0.lines.length + U * (zs.length * (xs.length + 1)) ∧
        (∀ k χ, b0.HasLine k χ → p.1.HasLine k χ) ∧
        (b0.MaxForm B → p.1.MaxForm B) } := by
    intro zs
    induction zs with
    | nil =>
        intro _ b0
        refine ⟨(b0, []), rfl, (fun _ h => by cases h), by simp, (fun _ _ h => h), (fun h => h)⟩
    | cons z rest ih =>
        intro hz b0
        obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
          emitConjProj S U F M B hSU hSU2 hS hF hBM hB xs z (hz z List.mem_cons_self) hxsM b0
        obtain ⟨⟨b2, js2⟩, hjs_len, h2_zip, h2_len, h2_old, h2_max⟩ :=
          ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) b1
        refine ⟨(b2, idx1 :: js2), by simp [hjs_len], ?_, ?_,
          (fun k χ hk => h2_old _ _ (h1_old _ _ hk)), (fun hb0 => h2_max (h1_max hb0))⟩
        · intro q hq
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hqr
          · exact h2_old idx1 _ h1_line
          · exact h2_zip q hqr
        · change b2.lines.length ≤ b0.lines.length + U * ((z :: rest).length * (xs.length + 1))
          rw [List.length_cons]
          exact rec_cons_mul_unit_le h1_len h2_len
  obtain ⟨⟨b1, js1⟩, hjs_len, h1_zip, h1_len, h1_old, h1_max⟩ := hgo ys hsub b
  have hjs_len' : js1.length = ys.length := hjs_len
  have h1_zip' : ∀ q ∈ js1.zip ys,
      b1.HasLine q.1 (.imp (fregeConj (xs.map ac0ToFrege)) (ac0ToFrege q.2)) := h1_zip
  have h1_all := @lookupLineZip n cnf b1 (fun q => (fregeConj (xs.map ac0ToFrege)).imp (ac0ToFrege q))
    js1 ys hjs_len' h1_zip'
  obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
    emitConjFromList S U F M B hSU hS2 hS hF hBM hB (fregeConj (xs.map ac0ToFrege)) hxsM ys b1 h1_all hysM
  refine ⟨(b2, idx2), h2_line, ?_, (fun k χ hk => h2_old _ _ (h1_old _ _ hk)),
    (fun hb => h2_max (h1_max hb))⟩
  have h1 : ys.length * (xs.length + 1) + (ys.length + 1) ≤ (ys.length + 2) * (xs.length + 2) :=
    mul_add_succ_le_add2 ys.length xs.length
  have h12 : b2.lines.length ≤ b.lines.length + (U * (ys.length * (xs.length + 1)) +
      U * (ys.length + 1)) := by
    rw [← Nat.add_assoc]
    exact le_trans h2_len (Nat.add_le_add_right h1_len _)
  have heq : U * (ys.length * (xs.length + 1)) + U * (ys.length + 1) =
      U * (ys.length * (xs.length + 1) + (ys.length + 1)) :=
    (Nat.mul_add U _ _).symm
  rw [heq] at h12
  exact le_trans h12 (Nat.add_le_add_left (Nat.mul_le_mul_left U h1) _)

private def emitDisjWeaken {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (ys : List (AC02Formula n)) (hysM : (fregeDisj (ys.map ac0ToFrege)).formSize ≤ M) :
    ∀ (xs : List (AC02Formula n)), (∀ x ∈ xs, x ∈ ys) →
      (fregeDisj (xs.map ac0ToFrege)).formSize ≤ M →
      ∀ (b : FregeBuilder cnf),
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (.imp (fregeDisj (xs.map ac0ToFrege)) (fregeDisj (ys.map ac0ToFrege))) ∧
        p.1.lines.length ≤ b.lines.length + U * ((xs.length + 2) * (ys.length + 2)) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) } := by
  intro xs hsub hxsM b
  have hgo : ∀ (zs : List (AC02Formula n)), (∀ z ∈ zs, z ∈ ys) →
      ∀ (b0 : FregeBuilder cnf),
      { p : FregeBuilder cnf × List Nat //
        p.2.length = zs.length ∧
        (∀ q ∈ p.2.zip zs, p.1.HasLine q.1 (.imp (ac0ToFrege q.2) (fregeDisj (ys.map ac0ToFrege)))) ∧
        p.1.lines.length ≤ b0.lines.length + U * (zs.length * (ys.length + 1)) ∧
        (∀ k χ, b0.HasLine k χ → p.1.HasLine k χ) ∧
        (b0.MaxForm B → p.1.MaxForm B) } := by
    intro zs
    induction zs with
    | nil =>
        intro _ b0
        refine ⟨(b0, []), rfl, (fun _ h => by cases h), by simp, (fun _ _ h => h), (fun h => h)⟩
    | cons z rest ih =>
        intro hz b0
        obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
          emitDisjInj S U F M B hSU hSU2 hS hF hBM hB ys z (hz z List.mem_cons_self) hysM b0
        obtain ⟨⟨b2, js2⟩, hjs_len, h2_zip, h2_len, h2_old, h2_max⟩ :=
          ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) b1
        refine ⟨(b2, idx1 :: js2), by simp [hjs_len], ?_, ?_,
          (fun k χ hk => h2_old _ _ (h1_old _ _ hk)), (fun hb0 => h2_max (h1_max hb0))⟩
        · intro q hq
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hqr
          · exact h2_old idx1 _ h1_line
          · exact h2_zip q hqr
        · change b2.lines.length ≤ b0.lines.length + U * ((z :: rest).length * (ys.length + 1))
          rw [List.length_cons]
          exact rec_cons_mul_unit_le h1_len h2_len
  obtain ⟨⟨b1, js1⟩, hjs_len, h1_zip, h1_len, h1_old, h1_max⟩ := hgo xs hsub b
  have hjs_len' : js1.length = xs.length := hjs_len
  have h1_zip' : ∀ q ∈ js1.zip xs,
      b1.HasLine q.1 (.imp (ac0ToFrege q.2) (fregeDisj (ys.map ac0ToFrege))) := h1_zip
  have h1_all := @lookupLineZip n cnf b1 (fun q => (ac0ToFrege q).imp (fregeDisj (ys.map ac0ToFrege)))
    js1 xs hjs_len' h1_zip'
  obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
    emitDisjToTarget S U F M B hSU hS2 hS hF hBM hB (fregeDisj (ys.map ac0ToFrege)) hysM xs b1 h1_all hxsM
  refine ⟨(b2, idx2), h2_line, ?_, (fun k χ hk => h2_old _ _ (h1_old _ _ hk)),
    (fun hb => h2_max (h1_max hb))⟩
  have h1 : xs.length * (ys.length + 1) + (xs.length + 1) ≤ (xs.length + 2) * (ys.length + 2) :=
    mul_add_succ_le_add2 xs.length ys.length
  have h12 : b2.lines.length ≤ b.lines.length + (U * (xs.length * (ys.length + 1)) +
      U * (xs.length + 1)) := by
    rw [← Nat.add_assoc]
    exact le_trans h2_len (Nat.add_le_add_right h1_len _)
  have heq : U * (xs.length * (ys.length + 1)) + U * (xs.length + 1) =
      U * (xs.length * (ys.length + 1) + (xs.length + 1)) :=
    (Nat.mul_add U _ _).symm
  rw [heq] at h12
  exact le_trans h12 (Nat.add_le_add_left (Nat.mul_le_mul_left U h1) _)

private theorem getElem?_some_lt_mem {α : Type*} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length ∧ a ∈ xs := by
  have hlt : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h
  exact h ▸ List.getElem_mem hlt

private theorem ac0_mem_of_getD {n : Nat} (xs : List (AC02Formula n)) (k : Nat)
    (hk : k < xs.length) : xs.getD k (.const false) ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

private def seqMaxSize {n : Nat} (ss : List (AC0Sequent n)) : Nat :=
  ss.foldl (fun acc S => max acc S.size) 1

private theorem foldl_max_seqSize_le {n : Nat} (ss : List (AC0Sequent n)) (init : Nat) :
    (∀ S ∈ ss, S.size ≤ ss.foldl (fun acc S => max acc S.size) init) ∧
    init ≤ ss.foldl (fun acc S => max acc S.size) init := by
  induction ss generalizing init with
  | nil => exact ⟨(fun _ h => by cases h), le_rfl⟩
  | cons x xs ih =>
      have h1 := ih (max init x.size)
      refine ⟨fun S hS => ?_, le_trans (le_max_left _ _) h1.2⟩
      rcases List.mem_cons.mp hS with rfl | hrest
      · exact le_trans (le_max_right _ _) h1.2
      · exact h1.1 S hrest

private theorem seqMaxSize_le_foldl_add {n : Nat} (ss : List (AC0Sequent n)) :
    seqMaxSize ss ≤ ss.foldl (fun acc S => acc + S.size) 0 + 1 := by
  have go : ∀ (l : List (AC0Sequent n)) (m a : Nat), m ≤ a + 1 →
      l.foldl (fun acc S => max acc S.size) m ≤ l.foldl (fun acc S => acc + S.size) a + 1 := by
    intro l
    induction l with
    | nil => intro m a h; exact h
    | cons S rest ih =>
        intro m a h
        simp only [List.foldl_cons]
        apply ih
        have hs : 1 ≤ S.size := by dsimp only [AC0Sequent.size]; omega
        omega
  exact go ss 1 0 le_rfl

private theorem seqLength_le_foldl_add {n : Nat} (ss : List (AC0Sequent n)) :
    ss.length ≤ ss.foldl (fun acc S => acc + S.size) 0 := by
  have go : ∀ (l : List (AC0Sequent n)) (a : Nat),
      a + l.length ≤ l.foldl (fun acc S => acc + S.size) a := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons S rest ih =>
        intro a
        have hs : 1 ≤ S.size := by dsimp only [AC0Sequent.size]; omega
        have ih' := ih (a + S.size)
        simp only [List.foldl_cons, List.length_cons]
        omega
  simpa using go ss 0

private theorem seqConj_le_M {n : Nat} {S : AC0Sequent n} {Smax M : Nat}
    (hS : S.size ≤ Smax) (hM : 10 * Smax + 10 ≤ M) :
    (fregeConj (S.lhs.map ac0ToFrege)).formSize ≤ M := by
  have hc := fregeConj_formSize_sub_le S.lhs
  dsimp only [AC0Sequent.size] at hS
  omega

private theorem seqDisj_le_M {n : Nat} {S : AC0Sequent n} {Smax M : Nat}
    (hS : S.size ≤ Smax) (hM : 10 * Smax + 10 ≤ M) :
    (fregeDisj (S.rhs.map ac0ToFrege)).formSize ≤ M := by
  have hd := fregeDisj_formSize_sub_le S.rhs
  dsimp only [AC0Sequent.size] at hS
  omega

private theorem seqToFrege_le_M {n : Nat} {S : AC0Sequent n} {Smax M : Nat}
    (hS : S.size ≤ Smax) (hM : 10 * Smax + 10 ≤ M) :
    (seqToFrege S).formSize ≤ M := by
  have hf := seqToFrege_formSize_le S
  omega

private theorem seqLhs_len_le {n : Nat} {S : AC0Sequent n} {Smax : Nat}
    (hS : S.size ≤ Smax) : S.lhs.length ≤ Smax := by
  have h1 := ac0_length_le_sumSize S.lhs
  dsimp only [AC0Sequent.size] at hS
  omega

private theorem seqRhs_len_le {n : Nat} {S : AC0Sequent n} {Smax : Nat}
    (hS : S.size ≤ Smax) : S.rhs.length ≤ Smax := by
  have h1 := ac0_length_le_sumSize S.rhs
  dsimp only [AC0Sequent.size] at hS
  omega

private theorem seqAndList_le_M {n : Nat} {fs Γ Δ : List (AC02Formula n)} {Smax M : Nat}
    (hS : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ Smax) (hM : 10 * Smax + 10 ≤ M) :
    (fregeConj (fs.map ac0ToFrege)).formSize ≤ M := by
  have h1 := ac0_mem_fregeConj_formSize_le (xs := .andList fs :: Γ) (x := .andList fs) List.mem_cons_self
  simp only [ac0ToFrege] at h1
  exact le_trans h1 (seqConj_le_M hS hM)

private theorem seqOrList_le_M {n : Nat} {fs Γ Δ : List (AC02Formula n)} {Smax M : Nat}
    (hS : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent n).size ≤ Smax) (hM : 10 * Smax + 10 ≤ M) :
    (fregeDisj (fs.map ac0ToFrege)).formSize ≤ M := by
  have h1 := ac0_mem_fregeDisj_formSize_le (xs := .orList fs :: Δ) (x := .orList fs) List.mem_cons_self
  simp only [ac0ToFrege] at h1
  exact le_trans h1 (seqDisj_le_M hS hM)

private theorem seqAndList_len_le {n : Nat} {fs Γ Δ : List (AC02Formula n)} {Smax : Nat}
    (hS : (⟨.andList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ Smax) : fs.length ≤ Smax := by
  have hlen := ac0_length_le_sumSize fs
  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hS
  omega

private theorem seqOrList_len_le {n : Nat} {fs Γ Δ : List (AC02Formula n)} {Smax : Nat}
    (hS : (⟨Γ, .orList fs :: Δ⟩ : AC0Sequent n).size ≤ Smax) : fs.length ≤ Smax := by
  have hlen := ac0_length_le_sumSize fs
  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hS
  omega

private theorem seqAndR_len_le {n : Nat} {fs Γ Δ : List (AC02Formula n)} {Smax : Nat}
    (hS : (⟨Γ, .andList fs :: Δ⟩ : AC0Sequent n).size ≤ Smax) : fs.length ≤ Smax := by
  have hlen := ac0_length_le_sumSize fs
  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hS
  omega

private theorem seqOrL_len_le {n : Nat} {fs Γ Δ : List (AC02Formula n)} {Smax : Nat}
    (hS : (⟨.orList fs :: Γ, Δ⟩ : AC0Sequent n).size ≤ Smax) : fs.length ≤ Smax := by
  have hlen := ac0_length_le_sumSize fs
  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size] at hS
  omega

private theorem maxForm_cut_mp {n : Nat} {a b c : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (.imp (fregeAnd a b) c) (.imp b c)).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeAnd, FregeFormula.neg]; omega

private theorem maxForm_andR4_mp {n : Nat} {a b c d : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hd : d.formSize ≤ M)
    (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (.imp d (fregeOr b c)) (.imp d (fregeOr (fregeAnd a b) c))).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeAnd, fregeOr, FregeFormula.neg]; omega

private theorem maxForm_orL4_mp {n : Nat} {a b c d : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hd : d.formSize ≤ M)
    (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (.imp (fregeAnd b c) d) (.imp (fregeAnd (fregeOr a b) c) d)).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeAnd, fregeOr, FregeFormula.neg]; omega

private theorem maxForm_andCongr_mp {n : Nat} {a b c : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (fregeAnd a c) (fregeAnd b c)).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeAnd, FregeFormula.neg]; omega

private theorem maxForm_orCongr_mp {n : Nat} {a b c : FregeFormula n} {M B : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) (hc : c.formSize ≤ M) (hB : 10 * M + 30 ≤ B) :
    (FregeFormula.imp (fregeOr a c) (fregeOr b c)).formSize ≤ B := by
  simp only [FregeFormula.formSize, fregeOr, FregeFormula.neg]; omega

private theorem one_le_M {Smax M : Nat} (hM : 10 * Smax + 10 ≤ M) : 1 ≤ M := by omega

private theorem M_le_B {M B : Nat} (hBM : 10 * M + 30 ≤ B) : M ≤ B := by omega

private theorem poly_step_budget_struct (k1 k2 k3 k4 Smax : Nat)
    (h1 : k1 ≤ Smax) (h2 : k2 ≤ Smax) (h3 : k3 ≤ Smax) (h4 : k4 ≤ Smax) :
    (k1 + 2) * (k2 + 2) + (k3 + 2) * (k4 + 2) + 2 ≤ 3 * (Smax + 3) * (Smax + 3) := by
  have hm1 : (k1 + 2) * (k2 + 2) ≤ (Smax + 3) * (Smax + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (k3 + 2) * (k4 + 2) ≤ (Smax + 3) * (Smax + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm3 : 2 ≤ (Smax + 3) * (Smax + 3) :=
    le_trans (by decide : 2 ≤ 3 * 3) (Nat.mul_le_mul (by omega) (by omega))
  have hsum : (Smax + 3) * (Smax + 3) + (Smax + 3) * (Smax + 3) + (Smax + 3) * (Smax + 3) =
      3 * (Smax + 3) * (Smax + 3) := by ring
  omega

private theorem poly_step_budget_add3 (k Smax : Nat) (hk : k ≤ Smax) :
    k + 3 ≤ 3 * (Smax + 3) * (Smax + 3) := by
  have h1 : k + 3 ≤ Smax + 3 := by omega
  have h2 : Smax + 3 ≤ (Smax + 3) * (Smax + 3) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : (Smax + 3) * (Smax + 3) ≤ 3 * (Smax + 3) * (Smax + 3) := by
    have : 3 * (Smax + 3) * (Smax + 3) = 3 * ((Smax + 3) * (Smax + 3)) := Nat.mul_assoc _ _ _
    omega
  omega

private theorem poly_step_budget_one (Smax : Nat) : 1 ≤ 3 * (Smax + 3) * (Smax + 3) := by
  have h := poly_step_budget_add3 0 Smax (Nat.zero_le _)
  omega

private theorem step_add_budget_le {U b0 b1 steps K : Nat}
    (hU : steps ≤ U) (h1 : b1 = b0 + steps) (hK : 1 ≤ K) :
    b1 ≤ b0 + U * K := by
  have hmul : U ≤ U * K := Nat.le_mul_of_pos_right U hK
  rw [h1]
  exact Nat.add_le_add_left (le_trans hU hmul) _

private theorem step_add_two_budget_le {S U b0 b1 b2 steps K : Nat}
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U) (hs : steps ≤ S)
    (h1 : b1 = b0 + steps) (h2 : b2 = b1 + 1) (hK : 1 ≤ K) :
    b2 ≤ b0 + U * K := by
  have hu : steps + 2 ≤ U := hS2 hs
  have hmul : U ≤ U * K := Nat.le_mul_of_pos_right U hK
  have hb2 : b2 ≤ b0 + (steps + 2) := by omega
  exact le_trans hb2 (Nat.add_le_add_left (le_trans hu hmul) _)

private theorem step_add_three_budget_le {S U b0 b1 b2 b3 steps K : Nat}
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U) (hs : steps ≤ S)
    (h1 : b1 = b0 + 1) (h2 : b2 = b1 + steps) (h3 : b3 = b2 + 1) (hK : 1 ≤ K) :
    b3 ≤ b0 + U * K := by
  have hu : steps + 2 ≤ U := hS2 hs
  have hmul : U ≤ U * K := Nat.le_mul_of_pos_right U hK
  have hb3 : b3 = b0 + (steps + 2) := by omega
  rw [hb3]
  exact Nat.add_le_add_left (le_trans hu hmul) _

private theorem step_add_three_mp2_budget_le {S U b0 b1 b2 b3 steps K : Nat}
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U) (hs : steps ≤ S)
    (h1 : b1 = b0 + steps) (h2 : b2 = b1 + 1) (h3 : b3 = b2 + 1) (hK : 1 ≤ K) :
    b3 ≤ b0 + U * K := by
  have hu : steps + 2 ≤ U := hS2 hs
  have hmul : U ≤ U * K := Nat.le_mul_of_pos_right U hK
  have hb3 : b3 = b0 + (steps + 2) := by omega
  rw [hb3]
  exact Nat.add_le_add_left (le_trans hu hmul) _

private theorem step_weaken_syl2_budget_le {S U b0 b1 b2 b3 b4 k12 k34 K : Nat}
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (h1 : b1 ≤ b0 + U * k12) (h2 : b2 ≤ b1 + U * k34)
    (h3 : b3 ≤ b2 + S + 2) (h4 : b4 ≤ b3 + S + 2)
    (hK : k12 + k34 + 2 ≤ K) :
    b4 ≤ b0 + U * K := by
  have hu : S + 2 ≤ U := hS2 (le_refl S)
  have h34 : b4 ≤ b2 + U + U := by omega
  have h14 : b4 ≤ b0 + (U * k12 + U * k34 + (U + U)) := by omega
  have heq : U * k12 + U * k34 + (U + U) = U * (k12 + k34 + 2) := by
    rw [Nat.mul_add U (k12 + k34) 2, Nat.mul_add U k12 k34, Nat.mul_two]
  rw [heq] at h14
  exact le_trans h14 (Nat.add_le_add_left (Nat.mul_le_mul_left U hK) _)

private theorem step_proj_congr_syl_budget_le {S U b0 b1 b2 b3 b4 schSteps k K : Nat}
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (h1 : b1 ≤ b0 + U * k) (h2 : b2 = b1 + schSteps) (hsch : schSteps ≤ S)
    (h3 : b3 = b2 + 1) (h4 : b4 ≤ b3 + S + 2) (hK : k + 2 ≤ K) :
    b4 ≤ b0 + U * K := by
  have hu1 : schSteps + 1 ≤ U := le_trans (Nat.le_succ _) (hS2 hsch)
  have hu2 : S + 2 ≤ U := hS2 (le_refl S)
  have h14 : b4 ≤ b0 + (U * k + (U + U)) := by omega
  have heq : U * k + (U + U) = U * (k + 2) := by
    rw [Nat.mul_add U k 2, Nat.mul_two]
  rw [heq] at h14
  exact le_trans h14 (Nat.add_le_add_left (Nat.mul_le_mul_left U hK) _)

private def emitAndRLoop {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (Γ Δ : List (AC02Formula n))
    (hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M)
    (hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M)
    (idxMap : Nat → Nat) :
    ∀ (js : List Nat) (ys : List (AC02Formula n)),
      js.length = ys.length →
      (fregeConj (ys.map ac0ToFrege)).formSize ≤ M →
      ∀ (b : FregeBuilder cnf),
      (∀ p ∈ js.zip ys, b.HasLine (idxMap p.1) (seqToFrege ⟨Γ, p.2 :: Δ⟩)) →
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (seqToFrege ⟨Γ, .andList ys :: Δ⟩) ∧
        p.1.lines.length ≤ b.lines.length + U * (ys.length + 1) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) }
  | [], [], _, _, b, _ => by
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schTopOr (sub2 (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have h1_line' : b1.HasLine idx1 (seqToFrege ⟨Γ, .andList [] :: Δ⟩) := by
        simpa only [seqToFrege, List.map_cons, List.map_nil, ac0ToFrege, fregeConj, fregeDisj,
          substFormula_or, substFormula_top, substFormula, sub2] using h1_line
      refine ⟨(b1, idx1), h1_line', step_le_unit_mul hSU h1_len hS.topOr_le, h1_old, fun hb_max => ?_⟩
      have hsub : ∀ t : Fin 2, (sub2 (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hΓM; exact hΔM
      exact h1_max hb_max hsub (le_trans (Nat.mul_le_mul_right _ hF.topOr_le) hB)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | j :: jrest, y :: yrest, hlen, hysM, b, hmem => by
      have hyM : (ac0ToFrege y).formSize ≤ M := fregeConj_cons_left hysM
      have hrestM : (fregeConj (yrest.map ac0ToFrege)).formSize ≤ M := fregeConj_cons_right hysM
      have hmem_rest : ∀ p ∈ jrest.zip yrest, b.HasLine (idxMap p.1) (seqToFrege ⟨Γ, p.2 :: Δ⟩) :=
        fun p hp => hmem p (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hp)
      have hj : b.HasLine (idxMap j) (seqToFrege ⟨Γ, y :: Δ⟩) :=
        hmem (j, y) (by simp only [List.zip_cons_cons, List.mem_cons_self])
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitAndRLoop S U F M B hSU hS2 hS hF hBM hB Γ Δ hΓM hΔM idxMap
          jrest yrest (by simp at hlen; exact hlen) hrestM b hmem_rest
      have hj1 := h1_old (idxMap j) _ hj
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schAndR4
          (sub4 (ac0ToFrege y) (fregeConj (yrest.map ac0ToFrege))
            (fregeDisj (Δ.map ac0ToFrege)) (fregeConj (Γ.map ac0ToFrege)))
      have hj2 := h2_old (idxMap j) _ hj1
      have h1_line2 := h2_old idx1 _ h1_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 hj2 h2_line
      have h1_line3 := h3_old idx1 _ h1_line2
      have h3_line' : b3.HasLine idx3
          (.imp (seqToFrege ⟨Γ, .andList yrest :: Δ⟩) (seqToFrege ⟨Γ, .andList (y :: yrest) :: Δ⟩)) := by
        simpa only [seqToFrege, List.map_cons, ac0ToFrege, fregeConj, fregeDisj,
          substFormula_or, substFormula_and, substFormula, sub4] using h3_line
      obtain ⟨⟨b4, idx4⟩, h4_line, h4_len, h4_old, h4_max⟩ := emitFregeMP b3 h1_line3 h3_line'
      have h4_line' : b4.HasLine idx4 (seqToFrege ⟨Γ, .andList (y :: yrest) :: Δ⟩) := h4_line
      refine ⟨(b4, idx4), h4_line', ?_,
        (fun k χ hk => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hk)))), ?_⟩
      · change b4.lines.length ≤ b.lines.length + U * ((y :: yrest).length + 1)
        rw [List.length_cons]
        exact rec_step_two_le hS2 h1_len h2_len h3_len h4_len hS.andR4_le
      · intro hb_max
        have hb1 := h1_max hb_max
        have hsub : ∀ t : Fin 4, (sub4 (ac0ToFrege y) (fregeConj (yrest.map ac0ToFrege))
            (fregeDisj (Δ.map ac0ToFrege)) (fregeConj (Γ.map ac0ToFrege)) t).formSize ≤ M := by
          intro t; fin_cases t; exact hyM; exact hrestM; exact hΔM; exact hΓM
        have hb2 := h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.andR4_le) hB)
        have hb3 := h3_max hb2 (maxForm_andR4_mp hyM hrestM hΔM hΓM hBM)
        have horM : (fregeOr (fregeConj ((y :: yrest).map ac0ToFrege))
            (fregeDisj (Δ.map ac0ToFrege))).formSize ≤ 2 * M + 4 := by
          simp only [fregeOr, FregeFormula.neg, FregeFormula.formSize]; omega
        have hgoal : (seqToFrege ⟨Γ, .andList (y :: yrest) :: Δ⟩).formSize ≤ B := by
          simp only [List.map_cons] at horM
          simp only [seqToFrege, List.map_cons, ac0ToFrege, fregeDisj, FregeFormula.formSize]
          omega
        exact h4_max hb3 hgoal

private theorem fregeAnd_le_two_M_add6 {n : Nat} {a b : FregeFormula n} {M : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) : (fregeAnd a b).formSize ≤ 2 * M + 6 := by
  simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega

private theorem fregeOr_le_two_M_add4 {n : Nat} {a b : FregeFormula n} {M : Nat}
    (ha : a.formSize ≤ M) (hb : b.formSize ≤ M) : (fregeOr a b).formSize ≤ 2 * M + 4 := by
  simp only [fregeOr, FregeFormula.neg, FregeFormula.formSize]; omega

private def emitOrLLoop {n : Nat} {cnf : CNF n} (S U F M B : Nat)
    (hSU : S ≤ U) (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (Γ Δ : List (AC02Formula n))
    (hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M)
    (hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M)
    (idxMap : Nat → Nat) :
    ∀ (js : List Nat) (ys : List (AC02Formula n)),
      js.length = ys.length →
      (fregeDisj (ys.map ac0ToFrege)).formSize ≤ M →
      ∀ (b : FregeBuilder cnf),
      (∀ p ∈ js.zip ys, b.HasLine (idxMap p.1) (seqToFrege ⟨p.2 :: Γ, Δ⟩)) →
      { p : FregeBuilder cnf × Nat //
        p.1.HasLine p.2 (seqToFrege ⟨.orList ys :: Γ, Δ⟩) ∧
        p.1.lines.length ≤ b.lines.length + U * (ys.length + 1) ∧
        (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
        (b.MaxForm B → p.1.MaxForm B) }
  | [], [], _, _, b, _ => by
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schBotAndL (sub2 (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have h1_line' : b1.HasLine idx1 (seqToFrege ⟨.orList [] :: Γ, Δ⟩) := by
        simpa only [seqToFrege, List.map_cons, List.map_nil, ac0ToFrege, fregeConj, fregeDisj,
          substFormula_and, substFormula, sub2] using h1_line
      refine ⟨(b1, idx1), h1_line', step_le_unit_mul hSU h1_len hS.botAndL_le, h1_old, fun hb_max => ?_⟩
      have hsub : ∀ t : Fin 2, (sub2 (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hΓM; exact hΔM
      exact h1_max hb_max hsub (le_trans (Nat.mul_le_mul_right _ hF.botAndL_le) hB)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | j :: jrest, y :: yrest, hlen, hysM, b, hmem => by
      have hyM : (ac0ToFrege y).formSize ≤ M := fregeDisj_cons_left hysM
      have hrestM : (fregeDisj (yrest.map ac0ToFrege)).formSize ≤ M := fregeDisj_cons_right hysM
      have hmem_rest : ∀ p ∈ jrest.zip yrest, b.HasLine (idxMap p.1) (seqToFrege ⟨p.2 :: Γ, Δ⟩) :=
        fun p hp => hmem p (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hp)
      have hj : b.HasLine (idxMap j) (seqToFrege ⟨y :: Γ, Δ⟩) :=
        hmem (j, y) (by simp only [List.zip_cons_cons, List.mem_cons_self])
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitOrLLoop S U F M B hSU hS2 hS hF hBM hB Γ Δ hΓM hΔM idxMap
          jrest yrest (by simp at hlen; exact hlen) hrestM b hmem_rest
      have hj1 := h1_old (idxMap j) _ hj
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schOrL4
          (sub4 (ac0ToFrege y) (fregeDisj (yrest.map ac0ToFrege))
            (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have hj2 := h2_old (idxMap j) _ hj1
      have h1_line2 := h2_old idx1 _ h1_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 hj2 h2_line
      have h1_line3 := h3_old idx1 _ h1_line2
      have h3_line' : b3.HasLine idx3
          (.imp (seqToFrege ⟨.orList yrest :: Γ, Δ⟩) (seqToFrege ⟨.orList (y :: yrest) :: Γ, Δ⟩)) := by
        simpa only [seqToFrege, List.map_cons, ac0ToFrege, fregeConj, fregeDisj,
          substFormula_and, substFormula_or, substFormula, sub4] using h3_line
      obtain ⟨⟨b4, idx4⟩, h4_line, h4_len, h4_old, h4_max⟩ := emitFregeMP b3 h1_line3 h3_line'
      have h4_line' : b4.HasLine idx4 (seqToFrege ⟨.orList (y :: yrest) :: Γ, Δ⟩) := h4_line
      refine ⟨(b4, idx4), h4_line', ?_,
        (fun k χ hk => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hk)))), ?_⟩
      · change b4.lines.length ≤ b.lines.length + U * ((y :: yrest).length + 1)
        rw [List.length_cons]
        exact rec_step_two_le hS2 h1_len h2_len h3_len h4_len hS.orL4_le
      · intro hb_max
        have hb1 := h1_max hb_max
        have hsub : ∀ t : Fin 4, (sub4 (ac0ToFrege y) (fregeDisj (yrest.map ac0ToFrege))
            (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
          intro t; fin_cases t; exact hyM; exact hrestM; exact hΓM; exact hΔM
        have hb2 := h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.orL4_le) hB)
        have hb3 := h3_max hb2 (maxForm_orL4_mp hyM hrestM hΓM hΔM hBM)
        have handM : (fregeAnd (fregeDisj ((y :: yrest).map ac0ToFrege))
            (fregeConj (Γ.map ac0ToFrege))).formSize ≤ 2 * M + 6 :=
          fregeAnd_le_two_M_add6 hysM hΓM
        have hgoal : (seqToFrege ⟨.orList (y :: yrest) :: Γ, Δ⟩).formSize ≤ B := by
          simp only [List.map_cons] at handM
          simp only [seqToFrege, List.map_cons, ac0ToFrege, fregeConj, FregeFormula.formSize]
          omega
        exact h4_max hb3 hgoal

private theorem hmap_line_of_eq {n : Nat} {cnf : CNF n} {prev : List (AC0Sequent n)}
    {idxMap : Nat → Nat} {b : FregeBuilder cnf}
    (hmap : ∀ k < prev.length, ∃ seq, prev[k]? = some seq ∧ b.HasLine (idxMap k) (seqToFrege seq))
    {i : Nat} {seq : AC0Sequent n} (hprev : prev[i]? = some seq) :
    b.HasLine (idxMap i) (seqToFrege seq) := by
  obtain ⟨hi, _⟩ := getElem?_some_lt_mem hprev
  obtain ⟨seq0, hseq0, hline0⟩ := hmap i hi
  rw [hprev] at hseq0
  injection hseq0 with h
  exact h ▸ hline0

private def compileAC0Step {n : Nat} {cnf : CNF n} (S U F Smax M B : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hM : 10 * Smax + 10 ≤ M) (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B)
    (prev : List (AC0Sequent n)) (idxMap : Nat → Nat) (b : FregeBuilder cnf)
    (hmap : ∀ k < prev.length, ∃ seq, prev[k]? = some seq ∧ b.HasLine (idxMap k) (seqToFrege seq))
    (hprevMax : ∀ seq ∈ prev, seq.size ≤ Smax)
    (s : AC0FregeStep n) (hs : s.isValid cnf prev = true) (hsMax : s.sequent.size ≤ Smax) :
    { p : FregeBuilder cnf × Nat //
      p.1.HasLine p.2 (seqToFrege s.sequent) ∧
      p.1.lines.length ≤ b.lines.length + U * (3 * (Smax + 3) * (Smax + 3)) ∧
      (∀ k χ, b.HasLine k χ → p.1.HasLine k χ) ∧
      (b.MaxForm B → p.1.MaxForm B) } := by
  have h1K : 1 ≤ 3 * (Smax + 3) * (Smax + 3) := poly_step_budget_one Smax
  cases s with
  | ax φ =>
      have hφM : (ac0ToFrege φ).formSize ≤ M := fregeConj_cons_left (seqConj_le_M hsMax hM)
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schAx (sub1 (ac0ToFrege φ))
      have h1_line' : b1.HasLine idx1 (seqToFrege (AC0FregeStep.ax φ).sequent) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, List.map_nil, ac0ToFrege,
          fregeConj, fregeDisj, substFormula_and, substFormula_or, substFormula_top,
          substFormula, sub1] using h1_line
      refine ⟨(b1, idx1), h1_line', step_add_budget_le (le_trans hS.ax_le hSU) h1_len h1K, h1_old, fun hb => ?_⟩
      exact h1_max hb (fun _ => hφM) (le_trans (Nat.mul_le_mul_right _ hF.ax_le) hB)
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true (by dsimp only [AC0FregeStep.isValid] at hs; exact hs)
      have hv_hyp : (FregeStep.hyp c).isValid cnf b.lines = true := decide_eq_true hc
      let b1 := b.push (.hyp c) hv_hyp
      have h1_line : b1.HasLine b.lines.length (clauseToFrege c) := b.hasLine_push_self (.hyp c) hv_hyp
      have h1_old : ∀ k χ, b.HasLine k χ → b1.HasLine k χ := fun k χ hk => b.hasLine_push_old _ hv_hyp hk
      have h1_len : b1.lines.length = b.lines.length + 1 := by simp [b1, FregeBuilder.push]
      have hclM : (clauseToFrege c).formSize ≤ M := by
        rw [← ac0ToFrege_clause c]
        exact fregeDisj_cons_left (seqDisj_le_M hsMax hM)
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schHyp (sub1 (clauseToFrege c))
      have h1_line2 := h2_old b.lines.length _ h1_line
      have h2_line' : b2.HasLine idx2 (.imp (clauseToFrege c) (seqToFrege (AC0FregeStep.hyp c).sequent)) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_nil, List.map_cons,
          fregeConj, fregeDisj, substFormula_or, substFormula_top, substFormula,
          sub1, ac0ToFrege_clause] using h2_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 h1_line2 h2_line'
      refine ⟨(b3, idx3), h3_line,
        step_add_three_budget_le hS2 hS.hyp_le h1_len h2_len h3_len h1K,
        (fun k χ hk => h3_old _ _ (h2_old _ _ (h1_old _ _ hk))), ?_⟩
      intro hb
      have hb1 : b1.MaxForm B := b.push_maxForm hb _ hv_hyp (le_trans hclM (M_le_B hBM))
      have hb2 : b2.MaxForm B :=
        h2_max hb1 (fun _ => hclM) (le_trans (Nat.mul_le_mul_right _ hF.hyp_le) hB)
      exact h3_max hb2 (le_trans (seqToFrege_le_M hsMax hM) (M_le_B hBM))
  | constFalseL =>
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ := emitFregeSchema b schBotL sub0
      have h1_line' : b1.HasLine idx1 (seqToFrege AC0FregeStep.constFalseL.sequent) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, List.map_nil, ac0ToFrege,
          fregeConj, fregeDisj, substFormula_and, substFormula_top, substFormula] using h1_line
      refine ⟨(b1, idx1), h1_line', step_add_budget_le (le_trans hS.botL_le hSU) h1_len h1K, h1_old, fun hb => ?_⟩
      exact h1_max hb (fun i => Fin.elim0 i) (le_trans (Nat.mul_le_mul_right _ hF.botL_le) hB)
  | constTrueR =>
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ := emitFregeSchema b schTopR sub0
      have h1_line' : b1.HasLine idx1 (seqToFrege AC0FregeStep.constTrueR.sequent) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, List.map_nil, ac0ToFrege,
          fregeConj, fregeDisj, substFormula_or, substFormula_top, substFormula] using h1_line
      refine ⟨(b1, idx1), h1_line', step_add_budget_le (le_trans hS.topR_le hSU) h1_len h1K, h1_old, fun hb => ?_⟩
      exact h1_max hb (fun i => Fin.elim0 i) (le_trans (Nat.mul_le_mul_right _ hF.topR_le) hB)
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hs
      cases hprev : prev[i]? with
      | none => rw [hprev] at hs; cases hs
      | some seq =>
          rw [hprev] at hs
          simp only [Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff] at hs
          have hsubL : seq.lhs ⊆ Γ' := hs.1.1.1
          have hsubR : seq.rhs ⊆ Δ' := hs.1.1.2
          have hseq_mem : seq ∈ prev := (getElem?_some_lt_mem hprev).2
          have hline0 : b.HasLine (idxMap i) (seqToFrege seq) := hmap_line_of_eq hmap hprev
          have hseqMax : seq.size ≤ Smax := hprevMax seq hseq_mem
          have hΓM : (fregeConj (Γ'.map ac0ToFrege)).formSize ≤ M := seqConj_le_M hsMax hM
          have hseqLM : (fregeConj (seq.lhs.map ac0ToFrege)).formSize ≤ M := seqConj_le_M hseqMax hM
          have hseqRM : (fregeDisj (seq.rhs.map ac0ToFrege)).formSize ≤ M := seqDisj_le_M hseqMax hM
          have hΔM : (fregeDisj (Δ'.map ac0ToFrege)).formSize ≤ M := seqDisj_le_M hsMax hM
          obtain ⟨⟨b1, j1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
            emitConjWeaken S U F M B hSU hSU2 hS2 hS hF hBM hB Γ' hΓM seq.lhs hsubL hseqLM b
          obtain ⟨⟨b2, j2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
            emitDisjWeaken S U F M B hSU hSU2 hS2 hS hF hBM hB Δ' hΔM seq.rhs hsubR hseqRM b1
          have h1_line2 := h2_old j1 _ h1_line
          have hline2 := h2_old (idxMap i) _ (h1_old (idxMap i) _ hline0)
          obtain ⟨⟨b3, j3⟩, h3_line, h3_len, h3_old, h3_max⟩ :=
            emitFregeSyl hS hF b2 h1_line2 hline2 hΓM hseqLM hseqRM hB hBM
          have h2_line3 := h3_old j2 _ h2_line
          obtain ⟨⟨b4, j4⟩, h4_line, h4_len, h4_old, h4_max⟩ :=
            emitFregeSyl hS hF b3 h3_line h2_line3 hΓM hseqRM hΔM hB hBM
          have h4_line' : b4.HasLine j4 (seqToFrege (AC0FregeStep.struct i Γ' Δ').sequent) := h4_line
          have hK : (seq.lhs.length + 2) * (Γ'.length + 2) + (seq.rhs.length + 2) * (Δ'.length + 2) + 2 ≤
              3 * (Smax + 3) * (Smax + 3) :=
            poly_step_budget_struct _ _ _ _ Smax (seqLhs_len_le hseqMax) (seqLhs_len_le hsMax)
              (seqRhs_len_le hseqMax) (seqRhs_len_le hsMax)
          refine ⟨(b4, j4), h4_line',
            step_weaken_syl2_budget_le hS2 h1_len h2_len h3_len h4_len hK,
            (fun k χ hk => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hk)))), ?_⟩
          intro hb
          exact h4_max (h3_max (h2_max (h1_max hb)))
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
      obtain ⟨hprev_i, hprev_j⟩ := hs
      have hmem_i : (⟨Γ, φ :: Δ⟩ : AC0Sequent n) ∈ prev := (getElem?_some_lt_mem hprev_i).2
      have hline_i : b.HasLine (idxMap i) (seqToFrege ⟨Γ, φ :: Δ⟩) := hmap_line_of_eq hmap hprev_i
      have hline_j : b.HasLine (idxMap j) (seqToFrege ⟨φ :: Γ, Δ⟩) := hmap_line_of_eq hmap hprev_j
      have hsiMax : (⟨Γ, φ :: Δ⟩ : AC0Sequent n).size ≤ Smax := hprevMax _ hmem_i
      have hφM : (ac0ToFrege φ).formSize ≤ M := fregeDisj_cons_left (seqDisj_le_M hsiMax hM)
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := seqConj_le_M hsMax hM
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := seqDisj_le_M hsMax hM
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schCut (sub3 (ac0ToFrege φ) (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have hi1 := h1_old (idxMap i) _ hline_i
      have hj1 := h1_old (idxMap j) _ hline_j
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ := emitFregeMP b1 hi1 h1_line
      have hj2 := h2_old (idxMap j) _ hj1
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 hj2 h2_line
      have h3_line' : b3.HasLine idx3 (seqToFrege (AC0FregeStep.cut i j φ Γ Δ).sequent) := h3_line
      refine ⟨(b3, idx3), h3_line',
        step_add_three_mp2_budget_le hS2 hS.cut_le h1_len h2_len h3_len h1K,
        (fun k χ hk => h3_old _ _ (h2_old _ _ (h1_old _ _ hk))), ?_⟩
      intro hb
      have hsub : ∀ t : Fin 3, (sub3 (ac0ToFrege φ) (fregeConj (Γ.map ac0ToFrege))
          (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hφM; exact hΓM; exact hΔM
      have hb1 := h1_max hb hsub (le_trans (Nat.mul_le_mul_right _ hF.cut_le) hB)
      have hb2 := h2_max hb1 (maxForm_cut_mp hφM hΓM hΔM hBM)
      exact h3_max hb2 (le_trans (seqToFrege_le_M hsMax hM) (M_le_B hBM))
  | negL i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [decide_eq_true_eq] at hs
      have hmem_i : (⟨Γ, φ :: Δ⟩ : AC0Sequent n) ∈ prev := (getElem?_some_lt_mem hs).2
      have hline_i : b.HasLine (idxMap i) (seqToFrege ⟨Γ, φ :: Δ⟩) := hmap_line_of_eq hmap hs
      have hsiMax : (⟨Γ, φ :: Δ⟩ : AC0Sequent n).size ≤ Smax := hprevMax _ hmem_i
      have hφM : (ac0ToFrege φ).formSize ≤ M := fregeDisj_cons_left (seqDisj_le_M hsiMax hM)
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := seqConj_le_M hsiMax hM
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := fregeDisj_cons_right (seqDisj_le_M hsiMax hM)
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schNegL (sub3 (ac0ToFrege φ) (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have hi1 := h1_old (idxMap i) _ hline_i
      have h1_line' : b1.HasLine idx1
          (.imp (seqToFrege ⟨Γ, φ :: Δ⟩) (seqToFrege (AC0FregeStep.negL i φ Γ Δ).sequent)) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, ac0ToFrege, fregeConj,
          fregeDisj, substFormula, substFormula_or, substFormula_and, substFormula_neg,
          sub3] using h1_line
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ := emitFregeMP b1 hi1 h1_line'
      refine ⟨(b2, idx2), h2_line,
        step_add_two_budget_le hS2 hS.negL_le h1_len h2_len h1K,
        (fun k χ hk => h2_old _ _ (h1_old _ _ hk)), ?_⟩
      intro hb
      have hsub : ∀ t : Fin 3, (sub3 (ac0ToFrege φ) (fregeConj (Γ.map ac0ToFrege))
          (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hφM; exact hΓM; exact hΔM
      have hb1 := h1_max hb hsub (le_trans (Nat.mul_le_mul_right _ hF.negL_le) hB)
      exact h2_max hb1 (le_trans (seqToFrege_le_M hsMax hM) (M_le_B hBM))
  | negR i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [decide_eq_true_eq] at hs
      have hmem_i : (⟨φ :: Γ, Δ⟩ : AC0Sequent n) ∈ prev := (getElem?_some_lt_mem hs).2
      have hline_i : b.HasLine (idxMap i) (seqToFrege ⟨φ :: Γ, Δ⟩) := hmap_line_of_eq hmap hs
      have hsiMax : (⟨φ :: Γ, Δ⟩ : AC0Sequent n).size ≤ Smax := hprevMax _ hmem_i
      have hφM : (ac0ToFrege φ).formSize ≤ M := fregeConj_cons_left (seqConj_le_M hsiMax hM)
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := fregeConj_cons_right (seqConj_le_M hsiMax hM)
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := seqDisj_le_M hsiMax hM
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitFregeSchema b schNegR (sub3 (ac0ToFrege φ) (fregeConj (Γ.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have hi1 := h1_old (idxMap i) _ hline_i
      have h1_line' : b1.HasLine idx1
          (.imp (seqToFrege ⟨φ :: Γ, Δ⟩) (seqToFrege (AC0FregeStep.negR i φ Γ Δ).sequent)) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, ac0ToFrege, fregeConj,
          fregeDisj, substFormula, substFormula_and, substFormula_or, substFormula_neg,
          sub3] using h1_line
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ := emitFregeMP b1 hi1 h1_line'
      refine ⟨(b2, idx2), h2_line,
        step_add_two_budget_le hS2 hS.negR_le h1_len h2_len h1K,
        (fun k χ hk => h2_old _ _ (h1_old _ _ hk)), ?_⟩
      intro hb
      have hsub : ∀ t : Fin 3, (sub3 (ac0ToFrege φ) (fregeConj (Γ.map ac0ToFrege))
          (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hφM; exact hΓM; exact hΔM
      have hb1 := h1_max hb hsub (le_trans (Nat.mul_le_mul_right _ hF.negR_le) hB)
      exact h2_max hb1 (le_trans (seqToFrege_le_M hsMax hM) (M_le_B hBM))
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
      obtain ⟨⟨hk_lt, _⟩, hprev_i⟩ := hs
      let fk := fs.getD k (.const false)
      have hfk_mem : fk ∈ fs := ac0_mem_of_getD fs k hk_lt
      have hmem_i : (⟨fk :: Γ, Δ⟩ : AC0Sequent n) ∈ prev := (getElem?_some_lt_mem hprev_i).2
      have hline_i : b.HasLine (idxMap i) (seqToFrege ⟨fk :: Γ, Δ⟩) := hmap_line_of_eq hmap hprev_i
      have hsiMax : (⟨fk :: Γ, Δ⟩ : AC0Sequent n).size ≤ Smax := hprevMax _ hmem_i
      have hfsM : (fregeConj (fs.map ac0ToFrege)).formSize ≤ M := seqAndList_le_M hsMax hM
      have hfkM : (ac0ToFrege fk).formSize ≤ M := fregeConj_cons_left (seqConj_le_M hsiMax hM)
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := fregeConj_cons_right (seqConj_le_M hsiMax hM)
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := seqDisj_le_M hsMax hM
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitConjProj S U F M B hSU hSU2 hS hF hBM hB fs fk hfk_mem hfsM b
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schAndCongrL
          (sub3 (fregeConj (fs.map ac0ToFrege)) (ac0ToFrege fk) (fregeConj (Γ.map ac0ToFrege)))
      have h1_line2 := h2_old idx1 _ h1_line
      have h2_line' : b2.HasLine idx2
          (.imp (.imp (fregeConj (fs.map ac0ToFrege)) (ac0ToFrege fk))
            (.imp (fregeAnd (fregeConj (fs.map ac0ToFrege)) (fregeConj (Γ.map ac0ToFrege)))
              (fregeAnd (ac0ToFrege fk) (fregeConj (Γ.map ac0ToFrege))))) := by
        simpa only [substFormula, substFormula_and, sub3] using h2_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 h1_line2 h2_line'
      have hi3 := h3_old (idxMap i) _ (h2_old (idxMap i) _ (h1_old (idxMap i) _ hline_i))
      have haM : (fregeAnd (fregeConj (fs.map ac0ToFrege)) (fregeConj (Γ.map ac0ToFrege))).formSize ≤ M := by
        have h := seqConj_le_M hsMax hM
        simp only [AC0FregeStep.sequent, List.map_cons, fregeConj, ac0ToFrege] at h
        exact h
      have hbM : (fregeAnd (ac0ToFrege fk) (fregeConj (Γ.map ac0ToFrege))).formSize ≤ M :=
        seqConj_le_M hsiMax hM
      obtain ⟨⟨b4, idx4⟩, h4_line, h4_len, h4_old, h4_max⟩ :=
        emitFregeSyl hS hF b3 h3_line hi3 haM hbM hΔM hB hBM
      have h4_line' : b4.HasLine idx4 (seqToFrege (AC0FregeStep.andL i k fs Γ Δ).sequent) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, fregeConj, ac0ToFrege] using h4_line
      have hK : (fs.length + 1) + 2 ≤ 3 * (Smax + 3) * (Smax + 3) :=
        poly_step_budget_add3 fs.length Smax (seqAndList_len_le hsMax)
      refine ⟨(b4, idx4), h4_line',
        step_proj_congr_syl_budget_le hS2 h1_len h2_len hS.andCongrL_le h3_len h4_len hK,
        (fun m χ hm => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hm)))), ?_⟩
      intro hb
      have hb1 := h1_max hb
      have hsub : ∀ t : Fin 3, (sub3 (fregeConj (fs.map ac0ToFrege)) (ac0ToFrege fk)
          (fregeConj (Γ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hfsM; exact hfkM; exact hΓM
      have hb2 := h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.andCongrL_le) hB)
      have hb3 := h3_max hb2 (maxForm_andCongr_mp hfsM hfkM hΓM hBM)
      exact h4_max hb3
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
      obtain ⟨⟨hk_lt, _⟩, hprev_i⟩ := hs
      let fk := fs.getD k (.const false)
      have hfk_mem : fk ∈ fs := ac0_mem_of_getD fs k hk_lt
      have hmem_i : (⟨Γ, fk :: Δ⟩ : AC0Sequent n) ∈ prev := (getElem?_some_lt_mem hprev_i).2
      have hline_i : b.HasLine (idxMap i) (seqToFrege ⟨Γ, fk :: Δ⟩) := hmap_line_of_eq hmap hprev_i
      have hsiMax : (⟨Γ, fk :: Δ⟩ : AC0Sequent n).size ≤ Smax := hprevMax _ hmem_i
      have hfsM : (fregeDisj (fs.map ac0ToFrege)).formSize ≤ M := seqOrList_le_M hsMax hM
      have hfkM : (ac0ToFrege fk).formSize ≤ M := fregeDisj_cons_left (seqDisj_le_M hsiMax hM)
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := seqConj_le_M hsMax hM
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := fregeDisj_cons_right (seqDisj_le_M hsiMax hM)
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitDisjInj S U F M B hSU hSU2 hS hF hBM hB fs fk hfk_mem hfsM b
      obtain ⟨⟨b2, idx2⟩, h2_line, h2_len, h2_old, h2_max⟩ :=
        emitFregeSchema b1 schOrCongrL
          (sub3 (ac0ToFrege fk) (fregeDisj (fs.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege)))
      have h1_line2 := h2_old idx1 _ h1_line
      have h2_line' : b2.HasLine idx2
          (.imp (.imp (ac0ToFrege fk) (fregeDisj (fs.map ac0ToFrege)))
            (.imp (fregeOr (ac0ToFrege fk) (fregeDisj (Δ.map ac0ToFrege)))
              (fregeOr (fregeDisj (fs.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege))))) := by
        simpa only [substFormula, substFormula_or, sub3] using h2_line
      obtain ⟨⟨b3, idx3⟩, h3_line, h3_len, h3_old, h3_max⟩ := emitFregeMP b2 h1_line2 h2_line'
      have hi3 := h3_old (idxMap i) _ (h2_old (idxMap i) _ (h1_old (idxMap i) _ hline_i))
      have haM : (fregeOr (ac0ToFrege fk) (fregeDisj (Δ.map ac0ToFrege))).formSize ≤ M :=
        seqDisj_le_M hsiMax hM
      have hbM : (fregeOr (fregeDisj (fs.map ac0ToFrege)) (fregeDisj (Δ.map ac0ToFrege))).formSize ≤ M := by
        have h := seqDisj_le_M hsMax hM
        simp only [AC0FregeStep.sequent, List.map_cons, fregeDisj, ac0ToFrege] at h
        exact h
      obtain ⟨⟨b4, idx4⟩, h4_line, h4_len, h4_old, h4_max⟩ :=
        emitFregeSyl hS hF b3 hi3 h3_line hΓM haM hbM hB hBM
      have h4_line' : b4.HasLine idx4 (seqToFrege (AC0FregeStep.orR i k fs Γ Δ).sequent) := by
        simpa only [AC0FregeStep.sequent, seqToFrege, List.map_cons, fregeDisj, ac0ToFrege] using h4_line
      have hK : (fs.length + 1) + 2 ≤ 3 * (Smax + 3) * (Smax + 3) :=
        poly_step_budget_add3 fs.length Smax (seqOrList_len_le hsMax)
      refine ⟨(b4, idx4), h4_line',
        step_proj_congr_syl_budget_le hS2 h1_len h2_len hS.orCongrL_le h3_len h4_len hK,
        (fun m χ hm => h4_old _ _ (h3_old _ _ (h2_old _ _ (h1_old _ _ hm)))), ?_⟩
      intro hb
      have hb1 := h1_max hb
      have hsub : ∀ t : Fin 3, (sub3 (ac0ToFrege fk) (fregeDisj (fs.map ac0ToFrege))
          (fregeDisj (Δ.map ac0ToFrege)) t).formSize ≤ M := by
        intro t; fin_cases t; exact hfkM; exact hfsM; exact hΔM
      have hb2 := h2_max hb1 hsub (le_trans (Nat.mul_le_mul_right _ hF.orCongrL_le) hB)
      have hb3 := h3_max hb2 (maxForm_orCongr_mp hfkM hfsM hΔM hBM)
      exact h4_max hb3
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hlen, _⟩, _⟩, hzip⟩ := hs
      have hzip' := List.all_eq_true.mp hzip
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := seqConj_le_M hsMax hM
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := fregeDisj_cons_right (seqDisj_le_M hsMax hM)
      have hfsM : (fregeConj (fs.map ac0ToFrege)).formSize ≤ M := by
        have h1 := ac0_mem_fregeDisj_formSize_le (xs := .andList fs :: Δ) (x := .andList fs) List.mem_cons_self
        simp only [ac0ToFrege] at h1
        exact le_trans h1 (seqDisj_le_M hsMax hM)
      have hmem : ∀ p ∈ idxs.zip fs, b.HasLine (idxMap p.1) (seqToFrege ⟨Γ, p.2 :: Δ⟩) := fun p hp =>
        hmap_line_of_eq hmap (of_decide_eq_true (hzip' p hp))
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitAndRLoop S U F M B hSU hS2 hS hF hBM hB Γ Δ hΓM hΔM idxMap idxs fs hlen hfsM b hmem
      have hK : fs.length + 1 ≤ 3 * (Smax + 3) * (Smax + 3) :=
        le_trans (Nat.le_add_right _ 2) (poly_step_budget_add3 fs.length Smax (seqAndR_len_le hsMax))
      refine ⟨(b1, idx1), h1_line, le_trans h1_len (Nat.add_le_add_left (Nat.mul_le_mul_left U hK) _),
        h1_old, h1_max⟩
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hs
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨hlen, _⟩, _⟩, hzip⟩ := hs
      have hzip' := List.all_eq_true.mp hzip
      have hΓM : (fregeConj (Γ.map ac0ToFrege)).formSize ≤ M := fregeConj_cons_right (seqConj_le_M hsMax hM)
      have hΔM : (fregeDisj (Δ.map ac0ToFrege)).formSize ≤ M := seqDisj_le_M hsMax hM
      have hfsM : (fregeDisj (fs.map ac0ToFrege)).formSize ≤ M := by
        have h1 := ac0_mem_fregeConj_formSize_le (xs := .orList fs :: Γ) (x := .orList fs) List.mem_cons_self
        simp only [ac0ToFrege] at h1
        exact le_trans h1 (seqConj_le_M hsMax hM)
      have hmem : ∀ p ∈ idxs.zip fs, b.HasLine (idxMap p.1) (seqToFrege ⟨p.2 :: Γ, Δ⟩) := fun p hp =>
        hmap_line_of_eq hmap (of_decide_eq_true (hzip' p hp))
      obtain ⟨⟨b1, idx1⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        emitOrLLoop S U F M B hSU hS2 hS hF hBM hB Γ Δ hΓM hΔM idxMap idxs fs hlen hfsM b hmem
      have hK : fs.length + 1 ≤ 3 * (Smax + 3) * (Smax + 3) :=
        le_trans (Nat.le_add_right _ 2) (poly_step_budget_add3 fs.length Smax (seqOrL_len_le hsMax))
      refine ⟨(b1, idx1), h1_line, le_trans h1_len (Nat.add_le_add_left (Nat.mul_le_mul_left U hK) _),
        h1_old, h1_max⟩

private theorem ac0FregeRun_mem_prev {n : Nat} (prev : List (AC0Sequent n))
    (ss : List (AC0FregeStep n)) {S : AC0Sequent n} (hS : S ∈ prev) :
    S ∈ ac0FregeRun prev ss := by
  induction ss generalizing prev with
  | nil => exact hS
  | cons s rest ih =>
      dsimp only [ac0FregeRun]
      exact ih _ (List.mem_append_left _ hS)

private def compileAC0Steps {n : Nat} {cnf : CNF n} (S U F Smax M B : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (hM : 10 * Smax + 10 ≤ M) (hBM : 10 * M + 30 ≤ B) (hB : F * (1 + M) ≤ B) :
    ∀ (todo : List (AC0FregeStep n)) (prev : List (AC0Sequent n))
      (idxMap : Nat → Nat) (b : FregeBuilder cnf),
      ac0FregeStepsValid cnf prev todo = true →
      (∀ seq ∈ ac0FregeRun prev todo, seq.size ≤ Smax) →
      (∀ k < prev.length, ∃ seq, prev[k]? = some seq ∧ b.HasLine (idxMap k) (seqToFrege seq)) →
      b.MaxForm B →
      { p : FregeBuilder cnf × (Nat → Nat) //
        let tr := ac0FregeRun prev todo
        (∀ k < tr.length, ∃ seq, tr[k]? = some seq ∧ p.1.HasLine (p.2 k) (seqToFrege seq)) ∧
        p.1.lines.length ≤ b.lines.length + todo.length * (U * (3 * (Smax + 3) * (Smax + 3))) ∧
        p.1.MaxForm B }
  | [], prev, idxMap, b, _, _, hmap, hb =>
      ⟨(b, idxMap), hmap, by simp, hb⟩
  | s :: rest, prev, idxMap, b, hval, hrunMax, hmap, hb => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hval
      have hprevMax : ∀ seq ∈ prev, seq.size ≤ Smax :=
        fun seq hseq => hrunMax seq (ac0FregeRun_mem_prev prev (s :: rest) hseq)
      have hsMax : s.sequent.size ≤ Smax := by
        apply hrunMax s.sequent
        dsimp only [ac0FregeRun]
        exact ac0FregeRun_mem_prev (prev ++ [s.sequent]) rest (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨⟨b1, outIdx⟩, h1_line, h1_len, h1_old, h1_max⟩ :=
        compileAC0Step S U F Smax M B hSU hSU2 hS2 hS hF hM hBM hB prev idxMap b hmap hprevMax s hval.1 hsMax
      let prev1 := prev ++ [s.sequent]
      let idxMap1 : Nat → Nat := fun k => if k < prev.length then idxMap k else outIdx
      have hmap1 : ∀ k < prev1.length, ∃ seq, prev1[k]? = some seq ∧ b1.HasLine (idxMap1 k) (seqToFrege seq) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · obtain ⟨seq, hseq, hline⟩ := hmap k hlt
          refine ⟨seq, ?_, ?_⟩
          · dsimp only [prev1]; rw [List.getElem?_append_left hlt]; exact hseq
          · dsimp only [idxMap1]; simp only [hlt, ↓reduceIte]; exact h1_old _ _ hline
        · have hkeq : k = prev.length := by omega
          subst hkeq
          refine ⟨s.sequent, ?_, ?_⟩
          · dsimp only [prev1]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · dsimp only [idxMap1]; simp only [hlt, ↓reduceIte]; exact h1_line
      obtain ⟨⟨b2, idxMap2⟩, h2_map, h2_len, h2_max⟩ :=
        compileAC0Steps S U F Smax M B hSU hSU2 hS2 hS hF hM hBM hB rest prev1 idxMap1 b1
          hval.2 hrunMax hmap1 (h1_max hb)
      refine ⟨(b2, idxMap2), h2_map, ?_, h2_max⟩
      let stepB := U * (3 * (Smax + 3) * (Smax + 3))
      have hb1 : b1.lines.length ≤ b.lines.length + stepB := h1_len
      have hb2 : b2.lines.length ≤ b1.lines.length + rest.length * stepB := h2_len
      change b2.lines.length ≤ b.lines.length + (s :: rest).length * stepB
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private def compilePKToFregeRaw {n : Nat} {cnf : CNF n} (S U F : Nat)
    (hSU : S ≤ U) (hSU2 : ∀ {x : Nat}, x ≤ S → x + (S + 2) ≤ U)
    (hS2 : ∀ {x : Nat}, x ≤ S → x + 2 ≤ U)
    (hS : SchStepBounds S) (hF : SchFormBounds F)
    (π : FregeRefutation cnf) :
    { p : FregeProof cnf × Nat //
      let Smax := seqMaxSize (ac0FregeRun [] π.steps)
      let M := 10 * Smax + 10
      let B := F * (1 + M) + 10 * M + 30
      p.2 = B ∧
      p.1.size ≤ π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) + U ∧
      (∀ φ ∈ fregeRun [] p.1.steps, φ.formSize ≤ B) } := by
  let tr := ac0FregeRun [] π.steps
  let Smax := seqMaxSize tr
  let M := 10 * Smax + 10
  let B := F * (1 + M) + 10 * M + 30
  have hM : 10 * Smax + 10 ≤ M := le_rfl
  have hBM : 10 * M + 30 ≤ B := Nat.le_add_left _ _
  have hB : F * (1 + M) ≤ B := by dsimp only [B]; omega
  have hrunMax : ∀ seq ∈ tr, seq.size ≤ Smax :=
    fun seq hseq => (foldl_max_seqSize_le tr 1).1 seq hseq
  have hb0_max : (FregeBuilder.empty cnf).MaxForm B := fun _ h => by cases h
  obtain ⟨⟨b1, idxMap1⟩, h1_map, h1_len, h1_max⟩ :=
    compileAC0Steps S U F Smax M B hSU hSU2 hS2 hS hF hM hBM hB π.steps [] (fun _ => 0)
      (FregeBuilder.empty cnf) π.valid hrunMax (fun _ hk => False.elim (Nat.not_lt_zero _ hk)) hb0_max
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen_trace : tr.length = π.steps.length := by
    dsimp only [tr]; rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
  have hlast_lt : π.steps.length - 1 < tr.length := by rw [hlen_trace]; omega
  have hlast_seq : tr[π.steps.length - 1]? = some ⟨[], []⟩ := by
    rw [List.getElem?_eq_getElem hlast_lt]
    congr 1
    have hgetLast : tr.getD (π.steps.length - 1) ⟨[], []⟩ = tr[π.steps.length - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some]
    exact hgetLast.symm.trans π.last_eq
  have hlineLast : b1.HasLine (idxMap1 (π.steps.length - 1)) (seqToFrege ⟨[], []⟩) :=
    hmap_line_of_eq h1_map hlast_seq
  have hlineLast' : b1.HasLine (idxMap1 (π.steps.length - 1)) (.imp fregeTop .falsum) := hlineLast
  obtain ⟨⟨b2, idxTop⟩, h2_line, h2_len, h2_old, h2_max⟩ := emitFregeSchema b1 schTop sub0
  have hlineLast2 := h2_old (idxMap1 (π.steps.length - 1)) _ hlineLast'
  have hv_mp : (FregeStep.mp idxTop (idxMap1 (π.steps.length - 1))).isValid cnf b2.lines = true := by
    simp only [FregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h2_line.1, hlineLast2.1⟩, ?_⟩
    rw [hlineLast2.2, h2_line.2]
    exact decide_eq_true rfl
  let b3 := b2.push (.mp idxTop (idxMap1 (π.steps.length - 1))) hv_mp
  have h3_line : b3.HasLine b2.lines.length .falsum := by
    have hf : (FregeStep.mp idxTop (idxMap1 (π.steps.length - 1))).formula b2.lines = .falsum := by
      simp only [FregeStep.formula, hlineLast2.2]
    have hs := b2.hasLine_push_self (.mp idxTop (idxMap1 (π.steps.length - 1))) hv_mp
    rwa [hf] at hs
  have h3_len : b3.lines.length = b2.lines.length + 1 := by simp [b3, FregeBuilder.push]
  have h3_maxForm : b3.MaxForm B := by
    have hb2 := h2_max h1_max (fun i => Fin.elim0 i) (le_trans (Nat.mul_le_mul_right _ hF.top_le) hB)
    have hf : ((FregeStep.mp idxTop (idxMap1 (π.steps.length - 1))).formula b2.lines).formSize ≤ B := by
      simp only [FregeStep.formula, hlineLast2.2, FregeFormula.formSize]; omega
    exact b2.push_maxForm hb2 _ hv_mp hf
  have h3_len_le : b3.lines.length ≤ π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) + U := by
    have hu : schTop.steps.length + 1 ≤ U := le_trans (Nat.le_succ _) (hS2 hS.top_le)
    have hb1_len : b1.lines.length ≤ π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) := by
      simpa [FregeBuilder.empty] using h1_len
    rw [h3_len, h2_len]
    omega
  have hne : b3.steps ≠ [] := by
    intro hemp
    have hz : b3.lines.length = 0 := by rw [b3.lines_length, hemp]; rfl
    rw [h3_len] at hz
    cases hz
  have hlast_idx : b3.steps.length - 1 = b2.lines.length := by
    have heq := b3.lines_length
    rw [h3_len] at heq
    omega
  let π' : FregeProof cnf :=
    { steps := b3.steps
      valid := b3.valid
      nonempty := hne
      last_falsum := by
        rw [← b3.lines_eq, hlast_idx]
        exact h3_line.2 }
  refine ⟨(π', B), rfl, ?_, ?_⟩
  · dsimp only [π', FregeProof.size]
    rw [← b3.lines_length]
    exact h3_len_le
  · intro φ hφ
    rw [← b3.lines_eq] at hφ
    exact h3_maxForm φ hφ

private theorem compilePKToFregeRaw_size_bound (U F : Nat) {n : Nat} {cnf : CNF n}
    (π : FregeRefutation cnf) :
    let trace := ac0FregeRun [] π.steps
    let Smax := seqMaxSize trace
    let M := 10 * Smax + 10
    let B := F * (1 + M) + 10 * M + 30
    π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) + U ≤
      (49 * U) * π.symbolSize ^ 3 ∧
    B ≤ (21 * F + 230) * π.symbolSize := by
  intro trace Smax M B
  have hlen : π.steps.length ≤ π.symbolSize := by
    have h1 := seqLength_le_foldl_add trace
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add] at h1
    dsimp only [FregeDerivation.symbolSize, trace] at h1 ⊢
    omega
  have hsmax : Smax ≤ π.symbolSize := by
    have h1 := seqMaxSize_le_foldl_add trace
    dsimp only [Smax, trace, FregeDerivation.symbolSize] at h1 ⊢
    exact h1
  have hpos : 1 ≤ π.symbolSize := by
    dsimp only [FregeDerivation.symbolSize]; omega
  have hS3 : Smax + 3 ≤ 4 * π.symbolSize := by omega
  have hsq : 3 * (Smax + 3) * (Smax + 3) ≤ 48 * π.symbolSize ^ 2 := by
    have hm : (Smax + 3) * (Smax + 3) ≤ (4 * π.symbolSize) * (4 * π.symbolSize) :=
      Nat.mul_le_mul hS3 hS3
    calc 3 * (Smax + 3) * (Smax + 3)
        = 3 * ((Smax + 3) * (Smax + 3)) := Nat.mul_assoc _ _ _
      _ ≤ 3 * ((4 * π.symbolSize) * (4 * π.symbolSize)) := Nat.mul_le_mul_left 3 hm
      _ = 48 * π.symbolSize ^ 2 := by ring
  have hstep1 : π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) ≤
      (48 * U) * π.symbolSize ^ 3 := by
    calc π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3)))
        ≤ π.symbolSize * (U * (48 * π.symbolSize ^ 2)) :=
            Nat.mul_le_mul hlen (Nat.mul_le_mul_left U hsq)
      _ = (48 * U) * π.symbolSize ^ 3 := by ring
  have hcube : 1 ≤ π.symbolSize ^ 3 := Nat.one_le_pow 3 π.symbolSize hpos
  have hstep2 : U ≤ U * π.symbolSize ^ 3 := Nat.le_mul_of_pos_right U hcube
  have hsteps_tot : π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) + U ≤
      (49 * U) * π.symbolSize ^ 3 := by
    calc π.steps.length * (U * (3 * (Smax + 3) * (Smax + 3))) + U
        ≤ (48 * U) * π.symbolSize ^ 3 + U * π.symbolSize ^ 3 := Nat.add_le_add hstep1 hstep2
      _ = (49 * U) * π.symbolSize ^ 3 := by ring
  have h1M : 1 + M ≤ 21 * π.symbolSize := by
    dsimp only [M]; omega
  have hB_le : B ≤ (21 * F + 230) * π.symbolSize := by
    have hF1 : F * (1 + M) ≤ F * (21 * π.symbolSize) := Nat.mul_le_mul_left F h1M
    have hrest : 10 * M + 30 ≤ 230 * π.symbolSize := by
      calc 10 * M + 30 = 100 * Smax + 130 := by dsimp only [M]; ring
        _ ≤ 100 * π.symbolSize + 130 * π.symbolSize := by omega
        _ = 230 * π.symbolSize := by ring
    calc B = F * (1 + M) + (10 * M + 30) := by dsimp only [B]; omega
      _ ≤ F * (21 * π.symbolSize) + 230 * π.symbolSize := Nat.add_le_add hF1 hrest
      _ = (21 * F + 230) * π.symbolSize := by ring
  exact ⟨hsteps_tot, hB_le⟩

/-- Constructive polynomial-time compiler translating any Gentzen `PK`-Frege refutation
(`FregeRefutation cnf`) into a Hilbert-style `FregeProof cnf`. -/
def pkFregeToFrege {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf) : FregeProof cnf :=
  (compilePKToFregeRaw schS3Max (schS3Max + schS3Max + 4) schF3Max
    (opaque_le_twice_add4 schS3Max) opaque_add_m2_le_twice_add4 opaque_add2_le_twice_add4
    mkSchStepBounds mkSchFormBounds π).1.1

/-- Explicit polynomial step-count (`O(symbolSize^3)`) and per-line formula AST symbol-size
(`O(symbolSize)`) guarantees for `pkFregeToFrege`. -/
theorem pkFregeToFrege_bounds :
    ∃ c_s c_f : Nat, ∀ {n : Nat} {cnf : CNF n} (π : FregeRefutation cnf),
      (pkFregeToFrege π).size ≤ c_s * π.symbolSize ^ 3 ∧
      ∀ φ ∈ fregeRun [] (pkFregeToFrege π).steps, φ.formSize ≤ c_f * π.symbolSize := by
  refine ⟨49 * (schS3Max + schS3Max + 4), 21 * schF3Max + 230, fun {n cnf} π => ?_⟩
  let r := compilePKToFregeRaw schS3Max (schS3Max + schS3Max + 4) schF3Max
    (opaque_le_twice_add4 schS3Max) opaque_add_m2_le_twice_add4 opaque_add2_le_twice_add4
    mkSchStepBounds mkSchFormBounds π
  have hraw := r.2
  have hbnd := compilePKToFregeRaw_size_bound (schS3Max + schS3Max + 4) schF3Max π
  refine ⟨le_trans hraw.2.1 hbnd.1, fun φ hφ => ?_⟩
  exact le_trans (hraw.2.2 φ hφ) (hraw.1 ▸ hbnd.2)

/-- **`Frege` `p`-simulates `PK`-Frege (`frege_p_simulates_pkFrege`, `[propext, Quot.sound]`):**
Hilbert-style `FregeProof` (measured by step count) polynomially simulates unrestricted Gentzen
`PK`-Frege (measured by total symbol size). -/
theorem frege_p_simulates_pkFrege : PSimulates fregeSystem pkFregeSystem := by
  obtain ⟨c_s, _, hpk⟩ := pkFregeToFrege_bounds
  refine ⟨c_s, 3, fun {n cnf} π => ⟨pkFregeToFrege π, ?_⟩⟩
  have h1 := (hpk π).1
  have hpow : π.symbolSize ^ 3 ≤ (π.symbolSize + cnfSize cnf + n + 2) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact le_trans h1 (Nat.mul_le_mul_left c_s hpow)

private def stepToEF {n : Nat} : FregeStep n → EFStep n 0
  | .hyp c => .hyp (clauseToFrege c)
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j

private theorem stepToEF_formula {n : Nat} (prev : List (FregeFormula (n + 0))) (s : FregeStep n) :
    @EFStep.formula n 0 [] prev (stepToEF s) = s.formula prev := by
  cases s with
  | hyp c => simp [stepToEF, EFStep.formula, FregeStep.formula, liftFormula_zero]
  | axK φ ψ => rfl
  | axS φ ψ χ => rfl
  | axDN φ => rfl
  | mp i j =>
      simp only [stepToEF, EFStep.formula, FregeStep.formula]
      cases prev.getD j .falsum <;> rfl

private theorem stepsToEF_valid {n : Nat} (cnf : CNF n) (prev : List (FregeFormula (n + 0)))
    (steps : List (FregeStep n)) (hv : fregeStepsValid cnf prev steps = true) :
    @efStepsValid n 0 (cnf.map clauseToFrege) [] prev (steps.map stepToEF) = true ∧
    @efRun n 0 [] prev (steps.map stepToEF) = fregeRun prev steps := by
  induction steps generalizing prev with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      simp only [fregeStepsValid, Bool.and_eq_true] at hv
      have hs_val : @EFStep.isValid n 0 (cnf.map clauseToFrege) [] prev (stepToEF s) = true := by
        cases s with
        | hyp c => exact decide_eq_true (List.mem_map.mpr ⟨c, of_decide_eq_true hv.1, rfl⟩)
        | axK _ _ => rfl
        | axS _ _ _ => rfl
        | axDN _ => rfl
        | mp i j =>
            have hmp := hv.1
            simp only [FregeStep.isValid, Bool.and_eq_true] at hmp
            simp only [stepToEF, EFStep.isValid, Bool.and_eq_true]
            refine ⟨hmp.1, ?_⟩
            have hm := hmp.2
            cases hprev : prev.getD j .falsum with
            | var _ => rw [hprev] at hm; exact hm
            | falsum => rw [hprev] at hm; exact hm
            | imp φ ψ => rw [hprev] at hm; exact decide_eq_true (of_decide_eq_true hm)
      have hih := ih (prev ++ [s.formula prev]) hv.2
      simp only [List.map_cons, efStepsValid, Bool.and_eq_true, efRun, stepToEF_formula]
      exact ⟨⟨hs_val, hih.1⟩, hih.2⟩

private def compileFregeProofToEF {n : Nat} {cnf : CNF n} (π : FregeProof cnf) : EFProof cnf :=
  have hv := stepsToEF_valid cnf ([] : List (FregeFormula (n + 0))) π.steps π.valid
  { extCount := 0
    extDefs := ([] : List (FregeFormula (n + 0)))
    extLen := rfl
    extValid := rfl
    steps := π.steps.map stepToEF
    valid := hv.1
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    last_eq := by rw [hv.2, List.length_map, π.last_falsum]; rfl }

/-- **`EF` `p`-simulates `PK`-Frege (`ef_p_simulates_pkFrege`, `[propext, Quot.sound]`):**
Cook–Reckhow symbol-measured Extended Frege (`efSymbolSystem`) polynomially simulates unrestricted
Gentzen `PK`-Frege (`pkFregeSystem`) via `compileFregeProofToEF ∘ pkFregeToFrege`. -/
theorem ef_p_simulates_pkFrege : PSimulates efSymbolSystem pkFregeSystem := by
  obtain ⟨c_s, c_f, hpk⟩ := pkFregeToFrege_bounds
  refine ⟨c_s * c_f + 1, 4, fun {n cnf} π => ⟨compileFregeProofToEF (pkFregeToFrege π), ?_⟩⟩
  have hsteps := (hpk π).1
  have hforms := (hpk π).2
  have hv := stepsToEF_valid cnf ([] : List (FregeFormula (n + 0)))
    (pkFregeToFrege π).steps (pkFregeToFrege π).valid
  have hrun_len : (fregeRun [] (pkFregeToFrege π).steps).length = (pkFregeToFrege π).size := by
    dsimp only [FregeProof.size]
    rw [fregeRun_length, List.length_nil, Nat.zero_add]
  have hfold_mul : ∀ {m : Nat} (fs : List (FregeFormula m)) (init B : Nat),
      (∀ φ ∈ fs, φ.formSize ≤ B) →
      fs.foldl (fun acc φ => acc + φ.formSize) init ≤ init + fs.length * B := by
    intro m fs
    induction fs with
    | nil => intro init B _; simp
    | cons φ rest ih =>
        intro init B hmem
        simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hmem φ List.mem_cons_self
        have h2 := ih (init + φ.formSize) B (fun ψ hψ => hmem ψ (List.mem_cons_of_mem _ hψ))
        omega
  have hsym : efSymbolSystem.size (compileFregeProofToEF (pkFregeToFrege π)) ≤
      (pkFregeToFrege π).size * (c_f * π.symbolSize) := by
    dsimp only [efSymbolSystem, EFProof.symbolSize, EFDeriv.symbolSize, compileFregeProofToEF]
    have hext : fregeListFormSize ([] : List (FregeFormula (n + 0))) = 0 := rfl
    rw [hext, Nat.zero_add]
    have hmul := hfold_mul
      (efRun ([] : List (FregeFormula (n + 0))) [] ((pkFregeToFrege π).steps.map stepToEF))
      0 (c_f * π.symbolSize) (fun φ hφ => by rw [hv.2] at hφ; exact hforms φ hφ)
    have hlen' : (efRun ([] : List (FregeFormula (n + 0))) []
        ((pkFregeToFrege π).steps.map stepToEF)).length = (pkFregeToFrege π).size := by
      rw [hv.2, hrun_len]
    dsimp only [fregeListFormSize]
    rw [hlen', Nat.zero_add] at hmul
    exact hmul
  have hZ : π.symbolSize ≤ π.symbolSize + cnfSize cnf + n + 2 := by omega
  have hZ4 : π.symbolSize ^ 4 ≤ (π.symbolSize + cnfSize cnf + n + 2) ^ 4 :=
    Nat.pow_le_pow_left hZ 4
  have hpow : π.symbolSize ^ 3 * π.symbolSize = π.symbolSize ^ 4 := by ring
  calc efSymbolSystem.size (compileFregeProofToEF (pkFregeToFrege π))
      ≤ (pkFregeToFrege π).size * (c_f * π.symbolSize) := hsym
    _ ≤ (c_s * π.symbolSize ^ 3) * (c_f * π.symbolSize) :=
          Nat.mul_le_mul_right _ hsteps
    _ = (c_s * c_f) * (π.symbolSize ^ 3 * π.symbolSize) := by ring
    _ = (c_s * c_f) * π.symbolSize ^ 4 := by rw [hpow]
    _ ≤ (c_s * c_f + 1) * (π.symbolSize + cnfSize cnf + n + 2) ^ 4 :=
          Nat.mul_le_mul (Nat.le_succ _) hZ4

private theorem psimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c2, k2, h2⟩ := hST
  obtain ⟨c1, k1, h1⟩ := hTU
  let k := (k1 + 1) * k2
  refine ⟨c2 * (c1 + 2) ^ k2, k, fun {n cnf} π => ?_⟩
  obtain ⟨π_mid, hmid⟩ := h1 π
  obtain ⟨π_fin, hfin⟩ := h2 π_mid
  refine ⟨π_fin, ?_⟩
  let Z := U.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hk1 : Z ≤ Z ^ (k1 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) Z
  have hk1_le : Z ^ k1 ≤ Z ^ (k1 + 1) := Nat.pow_le_pow_right hZ1 (Nat.le_succ _)
  have hA : T.size π_mid + cnfSize cnf + n + 2 ≤ (c1 + 2) * Z ^ (k1 + 1) := by
    have hrest : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    calc T.size π_mid + cnfSize cnf + n + 2
        = T.size π_mid + (cnfSize cnf + n + 2) := by omega
      _ ≤ c1 * Z ^ k1 + Z := Nat.add_le_add hmid hrest
      _ ≤ c1 * Z ^ (k1 + 1) + Z ^ (k1 + 1) := Nat.add_le_add (Nat.mul_le_mul_left c1 hk1_le) hk1
      _ ≤ c1 * Z ^ (k1 + 1) + 2 * Z ^ (k1 + 1) := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _
      _ = (c1 + 2) * Z ^ (k1 + 1) := by ring
  have hAk2 : (T.size π_mid + cnfSize cnf + n + 2) ^ k2 ≤ ((c1 + 2) * Z ^ (k1 + 1)) ^ k2 :=
    Nat.pow_le_pow_left hA k2
  have hmul_pow : ((c1 + 2) * Z ^ (k1 + 1)) ^ k2 = (c1 + 2) ^ k2 * Z ^ k := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  calc S.size π_fin
      ≤ c2 * (T.size π_mid + cnfSize cnf + n + 2) ^ k2 := hfin
    _ ≤ c2 * ((c1 + 2) ^ k2 * Z ^ k) := Nat.mul_le_mul_left c2 (hmul_pow ▸ hAk2)
    _ = (c2 * (c1 + 2) ^ k2) * Z ^ k := (Nat.mul_assoc _ _ _).symm

/-- **`ER` `p`-simulates `PK`-Frege (`er_p_simulates_pkFrege`, `[propext, Quot.sound]`):**
Tseitin Extended Resolution (`erSystem`) polynomially simulates unrestricted Gentzen `PK`-Frege
(`pkFregeSystem`) via `er_p_simulates_ef ∘ ef_p_simulates_pkFrege`. -/
theorem er_p_simulates_pkFrege : PSimulates erSystem pkFregeSystem :=
  psimulates_trans er_p_simulates_ef ef_p_simulates_pkFrege

end PNP.PKFregeToFregeCompiler
