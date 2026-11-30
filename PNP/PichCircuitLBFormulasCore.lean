/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithCore
import PNP.SecondOrderBoundedArithCalculi
import PNP.SecondOrderBoundedArithWitnessing

/-!
# Second-Order Circuit Lower-Bound Formulas in `V⁰` / `VTC⁰` / `VNC¹`

This module formalizes second-order bounded formulas (`SOForm`), concrete topological Boolean
circuits (`BoolCircuitDAG`), a canonical `Σ^B_0`-decidable one-hot circuit encoding and
evaluation-transcript predicate (`circuitWellFormedForm`, `validEvalTraceForm`), and explicit
(`circuitLBForm`, `circuitLBWitnessedForm`) circuit lower-bound sentences inside two-sorted bounded
arithmetic (`V⁰`, `VTC⁰`, `VNC¹`, `V¹`), proving exact standard-model equivalences against genuine
Boolean circuit non-computability (`eval_circuitLBForm_iff`, `eval_circuitLBWitnessedForm_iff`).
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word

/-! ## Section 1: Second-Order Bounded Formulas (`SOForm`) & Hierarchy Classes -/

/-- General second-order bounded formulas over the two-sorted language `(NumTerm, SigmaB0Form)`,
closing `SigmaB0Form` under Boolean connectives, bounded first-order quantifiers (`∀x < t`,
`∃x < t`), and bounded second-order string quantifiers (`∀X ≤ t`, `∃X ≤ t`, ranging over binary
words of exact length `t`). -/
inductive SOForm : Type where
  | s0 (φ : SigmaB0Form) : SOForm
  | neg (φ : SOForm) : SOForm
  | and (φ ψ : SOForm) : SOForm
  | or (φ ψ : SOForm) : SOForm
  | imp (φ ψ : SOForm) : SOForm
  | bAll (x : Nat) (bound : NumTerm) (φ : SOForm) : SOForm
  | bEx (x : Nat) (bound : NumTerm) (φ : SOForm) : SOForm
  | bAllStr (X : Nat) (lenTerm : NumTerm) (φ : SOForm) : SOForm
  | bExStr (X : Nat) (lenTerm : NumTerm) (φ : SOForm) : SOForm
  deriving DecidableEq, Repr

/-- Standard two-sorted semantics `SOSat ρ σ φ` of a second-order bounded formula. -/
def SOSat (ρ : Nat → Nat) (σ : Nat → Word) : SOForm → Prop
  | .s0 φ => satSigmaB0 ρ σ φ = true
  | .neg φ => ¬ SOSat ρ σ φ
  | .and φ ψ => SOSat ρ σ φ ∧ SOSat ρ σ ψ
  | .or φ ψ => SOSat ρ σ φ ∨ SOSat ρ σ ψ
  | .imp φ ψ => SOSat ρ σ φ → SOSat ρ σ ψ
  | .bAll x bound φ => ∀ i : Nat, i < bound.eval ρ σ → SOSat (updateEnv ρ x i) σ φ
  | .bEx x bound φ => ∃ i : Nat, i < bound.eval ρ σ ∧ SOSat (updateEnv ρ x i) σ φ
  | .bAllStr X lenTerm φ =>
      ∀ w : Word, w.length = lenTerm.eval ρ σ → SOSat ρ (updateEnv σ X w) φ
  | .bExStr X lenTerm φ =>
      ∃ w : Word, w.length = lenTerm.eval ρ σ ∧ SOSat ρ (updateEnv σ X w) φ

/-- Embeds a `SigmaB1Form` into `SOForm`. -/
def sigmaB1ToSOForm : SigmaB1Form → SOForm
  | .s0 φ => .s0 φ
  | .bExStr Y t φ => .bExStr Y t (.s0 φ)

/-- Exact semantic agreement between `SOSat` on `sigmaB1ToSOForm δ` and `satSigmaB1`. -/
theorem soSat_sigmaB1_iff (ρ : Nat → Nat) (σ : Nat → Word) (δ : SigmaB1Form) :
    SOSat ρ σ (sigmaB1ToSOForm δ) ↔ satSigmaB1 ρ σ δ := by
  cases δ <;> rfl

/-- Checks whether `φ : SOForm` has no second-order string quantifiers (`Σ^B_0`). -/
def SOForm.isSigmaB0 : SOForm → Bool
  | .s0 _ => true
  | .neg φ => φ.isSigmaB0
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.isSigmaB0 && ψ.isSigmaB0
  | .bAll _ _ φ | .bEx _ _ φ => φ.isSigmaB0
  | .bAllStr _ _ _ | .bExStr _ _ _ => false

/-- Checks whether `φ : SOForm` is a bounded existential string formula (`Σ^B_1`, positive polarity
only). -/
def SOForm.isSigmaB1 : SOForm → Bool
  | .s0 _ => true
  | .neg φ => φ.isSigmaB0
  | .and φ ψ | .or φ ψ => φ.isSigmaB1 && ψ.isSigmaB1
  | .imp φ ψ => φ.isSigmaB0 && ψ.isSigmaB1
  | .bAll _ _ φ | .bEx _ _ φ | .bExStr _ _ φ => φ.isSigmaB1
  | .bAllStr _ _ _ => false

/-- Checks whether `φ : SOForm` is a bounded universal string formula (`Π^B_1`, positive polarity). -/
def SOForm.isPiB1 : SOForm → Bool
  | .s0 _ => true
  | .neg φ => φ.isSigmaB0
  | .and φ ψ | .or φ ψ => φ.isPiB1 && ψ.isPiB1
  | .imp φ ψ => φ.isSigmaB1 && ψ.isPiB1
  | .bAll _ _ φ | .bEx _ _ φ | .bAllStr _ _ φ => φ.isPiB1
  | .bExStr _ _ _ => false

/-- Checks whether `φ : SOForm` is a bounded `Σ^B_2` (`∃X ∀Y`) formula. -/
def SOForm.isSigmaB2 : SOForm → Bool
  | .s0 _ => true
  | .neg φ => φ.isPiB1
  | .and φ ψ | .or φ ψ => φ.isSigmaB2 && ψ.isSigmaB2
  | .imp φ ψ => φ.isPiB1 && ψ.isSigmaB2
  | .bAll _ _ φ | .bEx _ _ φ | .bExStr _ _ φ => φ.isSigmaB2
  | .bAllStr _ _ φ => φ.isPiB1

/-- Checks whether `φ : SOForm` is a bounded `Π^B_2` (`∀X ∃Y`) or `∀∃∀` (`∀C ∃x ∀W`) formula. -/
def SOForm.isPiB2 : SOForm → Bool
  | .s0 _ => true
  | .neg φ => φ.isSigmaB1
  | .and φ ψ | .or φ ψ => φ.isPiB2 && ψ.isPiB2
  | .imp φ ψ => φ.isSigmaB2 && ψ.isPiB2
  | .bAll _ _ φ | .bEx _ _ φ | .bAllStr _ _ φ => φ.isPiB2
  | .bExStr _ _ φ => φ.isSigmaB2

/-- Maximum numeric variable index occurring in an `SOForm`. -/
def SOForm.maxVar : SOForm → Nat
  | .s0 φ => φ.maxVar
  | .neg φ => φ.maxVar
  | .and φ ψ | .or φ ψ | .imp φ ψ => max φ.maxVar ψ.maxVar
  | .bAll x b φ | .bEx x b φ => max x (max b.maxVar φ.maxVar)
  | .bAllStr _ t φ | .bExStr _ t φ => max t.maxVar φ.maxVar

/-- Checks whether string variable `Z` occurs free or bound inside an `SOForm`. -/
def SOForm.hasStrVar (Z : Nat) : SOForm → Bool
  | .s0 φ => φ.hasStrVar Z
  | .neg φ => φ.hasStrVar Z
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.hasStrVar Z || ψ.hasStrVar Z
  | .bAll _ b φ | .bEx _ b φ => b.hasStrVar Z || φ.hasStrVar Z
  | .bAllStr X t φ | .bExStr X t φ => decide (X = Z) || t.hasStrVar Z || φ.hasStrVar Z

private theorem updateEnv_swap_nat {α : Type} (f : Nat → α) {a b : Nat} (hne : a ≠ b)
    (va vb : α) :
    updateEnv (updateEnv f a va) b vb = updateEnv (updateEnv f b vb) a va := by
  funext k
  by_cases ha : k = a
  · subst ha; rw [updateEnv_ne _ _ hne, updateEnv_same, updateEnv_same]
  · by_cases hb : k = b
    · subst hb; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hne), updateEnv_same]
    · rw [updateEnv_ne _ _ hb, updateEnv_ne _ _ ha, updateEnv_ne _ _ ha, updateEnv_ne _ _ hb]

/-- Updating an unused string variable `Z` preserves `NumTerm.eval`. -/
theorem numTerm_eval_updateStr_unused_here (Z : Nat) (w : Word) (ρ : Nat → Nat)
    (σ : Nat → Word) (t : NumTerm) (ht : t.hasStrVar Z = false) :
    t.eval ρ (updateEnv σ Z w) = t.eval ρ σ := by
  have hL : (fun U => (updateEnv σ Z w U).length) = updateEnv (fun U => (σ U).length) Z w.length := by
    funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
  dsimp only [NumTerm.eval]
  rw [hL]
  exact evalLen_updateStr_unused Z w.length ρ _ t ht

/-- Updating an unused string variable `Z` leaves `SOSat` invariant. -/
theorem soSat_updateStr_unused (Z : Nat) (u : Word) :
    ∀ (φ : SOForm) (ρ : Nat → Nat) (σ : Nat → Word),
      φ.hasStrVar Z = false → (SOSat ρ (updateEnv σ Z u) φ ↔ SOSat ρ σ φ)
  | .s0 φ, ρ, σ, h => by
      dsimp only [SOSat]
      rw [satSigmaB0_updateStr_unused Z u σ φ ρ h]
  | .neg φ, ρ, σ, h => not_congr (soSat_updateStr_unused Z u φ ρ σ h)
  | .and φ ψ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff] at h
      exact and_congr (soSat_updateStr_unused Z u φ ρ σ h.1)
        (soSat_updateStr_unused Z u ψ ρ σ h.2)
  | .or φ ψ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff] at h
      exact or_congr (soSat_updateStr_unused Z u φ ρ σ h.1)
        (soSat_updateStr_unused Z u ψ ρ σ h.2)
  | .imp φ ψ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff] at h
      exact imp_congr (soSat_updateStr_unused Z u φ ρ σ h.1)
        (soSat_updateStr_unused Z u ψ ρ σ h.2)
  | .bAll x b φ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOSat]
      rw [numTerm_eval_updateStr_unused_here Z u ρ σ b h.1]
      exact forall_congr' fun _ => imp_congr_right fun _ =>
        soSat_updateStr_unused Z u φ _ σ h.2
  | .bEx x b φ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOSat]
      rw [numTerm_eval_updateStr_unused_here Z u ρ σ b h.1]
      exact exists_congr fun _ => and_congr_right fun _ =>
        soSat_updateStr_unused Z u φ _ σ h.2
  | .bAllStr X t φ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [SOSat]
      rw [numTerm_eval_updateStr_unused_here Z u ρ σ t h.1.2]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      have hsw := updateEnv_swap_nat σ (Ne.symm h.1.1) u w
      rw [hsw]
      exact soSat_updateStr_unused Z u φ ρ (updateEnv σ X w) h.2
  | .bExStr X t φ, ρ, σ, h => by
      simp only [SOForm.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [SOSat]
      rw [numTerm_eval_updateStr_unused_here Z u ρ σ t h.1.2]
      refine exists_congr fun w => and_congr_right fun _ => ?_
      have hsw := updateEnv_swap_nat σ (Ne.symm h.1.1) u w
      rw [hsw]
      exact soSat_updateStr_unused Z u φ ρ (updateEnv σ X w) h.2

private theorem numTerm_evalLen_congr_here (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var y, h => h y (Nat.le_refl y)
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr_here ρ₁ ρ₂ L t₁ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)),
        numTerm_evalLen_congr_here ρ₁ ρ₂ L t₂ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr_here ρ₁ ρ₂ L t₁ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)),
        numTerm_evalLen_congr_here ρ₁ ρ₂ L t₂ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _))]

/-- Numeric-environment congruence for `SOSat`. -/
theorem soSat_congr_num :
    ∀ (φ : SOForm) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word),
      (∀ y ≤ φ.maxVar, ρ₁ y = ρ₂ y) → (SOSat ρ₁ σ φ ↔ SOSat ρ₂ σ φ)
  | .s0 φ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOSat]
      rw [satSigmaB0_congr_env σ φ ρ₁ ρ₂ h]
  | .neg φ, ρ₁, ρ₂, σ, h => not_congr (soSat_congr_num φ ρ₁ ρ₂ σ h)
  | .and φ ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      exact and_congr
        (soSat_congr_num φ ρ₁ ρ₂ σ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (soSat_congr_num ψ ρ₁ ρ₂ σ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .or φ ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      exact or_congr
        (soSat_congr_num φ ρ₁ ρ₂ σ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (soSat_congr_num ψ ρ₁ ρ₂ σ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .imp φ ψ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      exact imp_congr
        (soSat_congr_num φ ρ₁ ρ₂ σ fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (soSat_congr_num ψ ρ₁ ρ₂ σ fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .bAll x b φ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      dsimp only [SOSat]
      have hb : b.eval ρ₁ σ = b.eval ρ₂ σ :=
        numTerm_evalLen_congr_here ρ₁ ρ₂ _ b fun y hy =>
          h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]
      refine forall_congr' fun i => imp_congr_right fun _ =>
        soSat_congr_num φ _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [updateEnv_ne _ _ hyx]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      dsimp only [SOSat]
      have hb : b.eval ρ₁ σ = b.eval ρ₂ σ :=
        numTerm_evalLen_congr_here ρ₁ ρ₂ _ b fun y hy =>
          h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]
      refine exists_congr fun i => and_congr_right fun _ =>
        soSat_congr_num φ _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [updateEnv_ne _ _ hyx]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bAllStr X t φ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      dsimp only [SOSat]
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        numTerm_evalLen_congr_here ρ₁ ρ₂ _ t fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))
      rw [ht]
      exact forall_congr' fun w => imp_congr_right fun _ =>
        soSat_congr_num φ ρ₁ ρ₂ (updateEnv σ X w) fun y hy =>
          h y (Nat.le_trans hy (Nat.le_max_right _ _))
  | .bExStr X t φ, ρ₁, ρ₂, σ, h => by
      dsimp only [SOForm.maxVar] at h
      dsimp only [SOSat]
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        numTerm_evalLen_congr_here ρ₁ ρ₂ _ t fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))
      rw [ht]
      exact exists_congr fun w => and_congr_right fun _ =>
        soSat_congr_num φ ρ₁ ρ₂ (updateEnv σ X w) fun y hy =>
          h y (Nat.le_trans hy (Nat.le_max_right _ _))


/-! ## Section 2: Topological Boolean Circuits (`BoolCircuitDAG`) & Bridges -/

/-- Boolean gate operation in a topological fan-in-2 DAG circuit. -/
inductive BoolGateOp : Type where
  | const0 : BoolGateOp
  | const1 : BoolGateOp
  | input (idx : Nat) : BoolGateOp
  | not (d : Nat) : BoolGateOp
  | and (d₁ d₂ : Nat) : BoolGateOp
  | or (d₁ d₂ : Nat) : BoolGateOp
  deriving DecidableEq, Repr

/-- Decidable local well-formedness of a gate appearing at topological index `pos` with `vc` input
variables. -/
def BoolGateOp.valid (vc pos : Nat) : BoolGateOp → Bool
  | .const0 | .const1 => true
  | .input idx => decide (idx < vc)
  | .not d => decide (d < pos)
  | .and d₁ d₂ | .or d₁ d₂ => decide (d₁ < pos) && decide (d₂ < pos)

/-- Topological fan-in-2 Boolean DAG circuit with `varCount` inputs and output at the final gate
`gates.length - 1`. -/
structure BoolCircuitDAG : Type where
  varCount : Nat
  gates : List BoolGateOp
  deriving DecidableEq, Repr

/-- Structural well-formedness of a `BoolCircuitDAG`: non-empty gate list and topological/input
bounds on every gate. -/
def BoolCircuitDAG.WellFormed (C : BoolCircuitDAG) : Prop :=
  0 < C.gates.length ∧ ∀ g : Fin C.gates.length, (C.gates[g.val]).valid C.varCount g.val = true

instance (C : BoolCircuitDAG) : Decidable C.WellFormed :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Gate count (`size`) of a `BoolCircuitDAG`. -/
abbrev BoolCircuitDAG.size (C : BoolCircuitDAG) : Nat := C.gates.length

/-- Evaluates a single `BoolGateOp` on input word `x` and prior gate-value trace `trace`. -/
def BoolGateOp.eval (x trace : Word) : BoolGateOp → Bool
  | .const0 => false
  | .const1 => true
  | .input idx => OracleCircuit.lookup x idx
  | .not d => !(OracleCircuit.lookup trace d)
  | .and d₁ d₂ => OracleCircuit.lookup trace d₁ && OracleCircuit.lookup trace d₂
  | .or d₁ d₂ => OracleCircuit.lookup trace d₁ || OracleCircuit.lookup trace d₂

/-- Evaluates a sequence of topological `BoolGateOp`s, appending each gate's Boolean output onto
`acc`. -/
def evalBoolGates (x : Word) : List BoolGateOp → Word → Word
  | [], acc => acc
  | op :: ops, acc => evalBoolGates x ops (acc ++ [op.eval x acc])

/-- Exact length of `evalBoolGates x ops acc`. -/
@[simp] theorem evalBoolGates_length (x : Word) :
    ∀ (ops : List BoolGateOp) (acc : Word),
      (evalBoolGates x ops acc).length = acc.length + ops.length
  | [], _ => by simp [evalBoolGates]
  | op :: ops, acc => by
      simp only [evalBoolGates, evalBoolGates_length x ops, List.length_append,
        List.length_cons, List.length_nil]
      omega

/-- Append distributivity for `evalBoolGates`. -/
theorem evalBoolGates_append (x : Word) :
    ∀ (ops₁ ops₂ : List BoolGateOp) (acc : Word),
      evalBoolGates x (ops₁ ++ ops₂) acc = evalBoolGates x ops₂ (evalBoolGates x ops₁ acc)
  | [], _, _ => rfl
  | op :: ops₁, ops₂, acc => evalBoolGates_append x ops₁ ops₂ (acc ++ [op.eval x acc])

/-- Earlier entries of `acc` remain unchanged when evaluating subsequent gates. -/
theorem evalBoolGates_lookup_lt (x : Word) :
    ∀ (ops : List BoolGateOp) (acc : Word) {i : Nat}, i < acc.length →
      OracleCircuit.lookup (evalBoolGates x ops acc) i = OracleCircuit.lookup acc i
  | [], _, _, _ => rfl
  | op :: ops, acc, i, hi => by
      have hi' : i < (acc ++ [op.eval x acc]).length := by simp; omega
      rw [evalBoolGates, evalBoolGates_lookup_lt x ops (acc ++ [op.eval x acc]) hi']
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_append_left hi]

/-- Complete gate-value transcript (`evalTrace`) of length `C.gates.length`. -/
def BoolCircuitDAG.evalTrace (C : BoolCircuitDAG) (x : Word) : Word :=
  evalBoolGates x C.gates []

/-- Exact length of `C.evalTrace x`. -/
@[simp] theorem BoolCircuitDAG.evalTrace_length (C : BoolCircuitDAG) (x : Word) :
    (C.evalTrace x).length = C.gates.length := by
  simp [BoolCircuitDAG.evalTrace]

/-- Boolean output value `C.eval x` at the final gate `C.gates.length - 1`. -/
def BoolCircuitDAG.eval (C : BoolCircuitDAG) (x : Word) : Bool :=
  OracleCircuit.lookup (C.evalTrace x) (C.gates.length - 1)

/-- Pointwise gate invariant for `C.evalTrace x` at any gate `g < C.gates.length`. -/
theorem BoolCircuitDAG.evalTrace_lookup_eq (C : BoolCircuitDAG) (x : Word)
    (g : Nat) (hg : g < C.gates.length) :
    OracleCircuit.lookup (C.evalTrace x) g =
      (C.gates[g]).eval x (evalBoolGates x (C.gates.take g) []) := by
  have hsplit : C.gates = C.gates.take g ++ C.gates[g] :: C.gates.drop (g + 1) := by
    have ht := List.take_append_drop g C.gates
    have hd : C.gates.drop g = C.gates[g] :: C.gates.drop (g + 1) :=
      List.drop_eq_getElem_cons hg
    rw [← hd]; exact ht.symm
  have hpre_len : (evalBoolGates x (C.gates.take g) []).length = g := by
    simp [List.length_take]; omega
  dsimp only [BoolCircuitDAG.evalTrace]
  conv_lhs => rw [hsplit, evalBoolGates_append]
  dsimp only [evalBoolGates]
  rw [evalBoolGates_lookup_lt x (C.gates.drop (g + 1)) _ (by simp [hpre_len])]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (Nat.le_of_eq hpre_len), hpre_len, Nat.sub_self]
  rfl

/-- Well-formedness implies every gate `g < C.gates.length` evaluates directly from `C.evalTrace x`. -/
theorem BoolCircuitDAG.evalTrace_gate_eq (C : BoolCircuitDAG) (hC : C.WellFormed) (x : Word)
    (g : Nat) (hg : g < C.gates.length) :
    OracleCircuit.lookup (C.evalTrace x) g = (C.gates[g]).eval x (C.evalTrace x) := by
  rw [C.evalTrace_lookup_eq x g hg]
  have hval := hC.2 ⟨g, hg⟩
  have hsub : ∀ d < g,
      OracleCircuit.lookup (evalBoolGates x (C.gates.take g) []) d =
        OracleCircuit.lookup (C.evalTrace x) d := by
    intro d hd
    have hsplit : C.gates = C.gates.take g ++ C.gates.drop g :=
      (List.take_append_drop g C.gates).symm
    have hpre_len : (evalBoolGates x (C.gates.take g) []).length = g := by
      simp [List.length_take]; omega
    conv_rhs => dsimp only [BoolCircuitDAG.evalTrace]; rw [hsplit, evalBoolGates_append]
    rw [evalBoolGates_lookup_lt x (C.gates.drop g) _ (by omega)]
  cases hop : C.gates[g] with
  | const0 | const1 | input _ => rfl
  | not d =>
      rw [hop] at hval
      simp only [BoolGateOp.valid, decide_eq_true_eq] at hval
      simp only [BoolGateOp.eval, hsub d hval]
  | and d₁ d₂ =>
      rw [hop] at hval
      simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      simp only [BoolGateOp.eval, hsub d₁ hval.1, hsub d₂ hval.2]
  | or d₁ d₂ =>
      rw [hop] at hval
      simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
      simp only [BoolGateOp.eval, hsub d₁ hval.1, hsub d₂ hval.2]

/-- Pads a well-formed `BoolCircuitDAG` up to exact gate count `max C.gates.length s` by repeating
idempotent `.and (C.gates.length - 1) (C.gates.length - 1)` identity gates pointing to the original
output gate, preserving `WellFormed`, `varCount`, and `eval` identically. -/
def BoolCircuitDAG.padToSize (C : BoolCircuitDAG) (s : Nat) : BoolCircuitDAG :=
  { varCount := C.varCount
    gates := C.gates ++ List.replicate (s - C.gates.length)
      (.and (C.gates.length - 1) (C.gates.length - 1)) }

/-- Exact gate count of `C.padToSize s` when `C.gates.length ≤ s`. -/
theorem BoolCircuitDAG.padToSize_length (C : BoolCircuitDAG) {s : Nat} (hle : C.gates.length ≤ s) :
    (C.padToSize s).gates.length = s := by
  simp only [BoolCircuitDAG.padToSize, List.length_append, List.length_replicate]
  omega

/-- `C.padToSize s` preserves `WellFormed` for every well-formed `C`. -/
theorem BoolCircuitDAG.padToSize_wellFormed (C : BoolCircuitDAG) (hC : C.WellFormed) (s : Nat) :
    (C.padToSize s).WellFormed := by
  refine ⟨?_, fun ⟨g, hg⟩ => ?_⟩
  · simp only [BoolCircuitDAG.padToSize, List.length_append, List.length_replicate]
    exact Nat.lt_of_lt_of_le hC.1 (Nat.le_add_right _ _)
  · simp only [BoolCircuitDAG.padToSize] at hg ⊢
    rcases Nat.lt_or_ge g C.gates.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      exact hC.2 ⟨g, hlt⟩
    · rw [List.getElem_append_right hge, List.getElem_replicate]
      simp only [BoolGateOp.valid, Bool.and_self, decide_eq_true_eq]
      have hpos := hC.1
      omega

/-- Evaluating `C.padToSize s` produces the exact same Boolean value as `C.eval`. -/
theorem BoolCircuitDAG.padToSize_eval (C : BoolCircuitDAG) (hC : C.WellFormed) (s : Nat)
    (x : Word) : (C.padToSize s).eval x = C.eval x := by
  have hpos := hC.1
  let outIdx := C.gates.length - 1
  let k := s - C.gates.length
  have hout : outIdx < C.gates.length := by omega
  have hrep : ∀ (m : Nat) (acc : Word), C.gates.length ≤ acc.length →
      OracleCircuit.lookup acc outIdx = C.eval x →
      evalBoolGates x (List.replicate m (.and outIdx outIdx)) acc =
        acc ++ List.replicate m (C.eval x) := by
    intro m
    induction m with
    | zero => intro acc _ _; simp [evalBoolGates]
    | succ m ih =>
        intro acc hlen hluk
        dsimp only [List.replicate, evalBoolGates]
        have hev : (BoolGateOp.and outIdx outIdx).eval x acc = C.eval x := by
          simp only [BoolGateOp.eval, hluk, Bool.and_self]
        rw [hev, ih (acc ++ [C.eval x]) (by simp; omega) (by
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left (by omega)]
          exact hluk)]
        simp [List.append_assoc]
  have htrace : (C.padToSize s).evalTrace x = C.evalTrace x ++ List.replicate k (C.eval x) := by
    dsimp only [BoolCircuitDAG.evalTrace, BoolCircuitDAG.padToSize]
    rw [evalBoolGates_append]
    exact hrep k (C.evalTrace x) (by simp) rfl
  dsimp only [BoolCircuitDAG.eval]
  rw [htrace]
  have hlen : (C.padToSize s).gates.length = C.gates.length + k := by
    simp [BoolCircuitDAG.padToSize, k]
  rw [hlen]
  by_cases hk : k = 0
  · simp [hk, BoolCircuitDAG.eval]
  · have hidx : C.gates.length + k - 1 = C.gates.length + (k - 1) := by omega
    rw [hidx]
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [C.evalTrace_length]; omega),
      C.evalTrace_length x, Nat.add_sub_cancel_left, List.getElem?_replicate]
    simp only [show k - 1 < k by omega, ↓reduceIte, Option.getD_some]
    rfl

/-- Translates one `BoolGateOp` at gate index `g` into a 4-gate `OracleCircuit.Gate` block (so gate
`g`'s semantic output sits at wire index `4 * g + 3` in the compiled `OracleCircuit.Circuit`). -/
def boolGateToOracleBlock (g : Nat) : BoolGateOp → List OracleCircuit.Gate
  | .const0 => [.falsum, .falsum, .falsum, .falsum]
  | .const1 => [.verum, .verum, .verum, .verum]
  | .input idx => [.input idx, .input idx, .input idx, .input idx]
  | .not d => [.neg (4 * d + 3), .neg (4 * d + 3), .neg (4 * d + 3), .neg (4 * d + 3)]
  | .and d₁ d₂ =>
      [.conj (4 * d₁ + 3) (4 * d₂ + 3), .conj (4 * d₁ + 3) (4 * d₂ + 3),
       .conj (4 * d₁ + 3) (4 * d₂ + 3), .conj (4 * d₁ + 3) (4 * d₂ + 3)]
  | .or d₁ d₂ =>
      [.neg (4 * d₁ + 3), .neg (4 * d₂ + 3), .conj (4 * g) (4 * g + 1), .neg (4 * g + 2)]

/-- Compiles a `BoolCircuitDAG` into a pure `OracleCircuit.Circuit` of `4 * C.gates.length` gates
computing the identical Boolean function on all inputs. -/
def BoolCircuitDAG.toOracleCircuit (C : BoolCircuitDAG) : OracleCircuit.Circuit where
  varCount := C.varCount
  gates := ((List.range C.gates.length).zip C.gates).flatMap fun p =>
    boolGateToOracleBlock p.1 p.2
  output := 4 * (C.gates.length - 1) + 3

private theorem boolGateToOracleBlock_length (g : Nat) (op : BoolGateOp) :
    (boolGateToOracleBlock g op).length = 4 := by
  cases op <;> rfl

private theorem boolGateToOracleBlock_valid (vc g : Nat) (op : BoolGateOp)
    (hop : op.valid vc g = true) (j : Fin 4) :
    let blk := boolGateToOracleBlock g op
    (blk[j.val]'(by dsimp only [blk]; rw [boolGateToOracleBlock_length]; exact j.isLt)).valid
      vc (4 * g + j.val) = true := by
  rcases j with ⟨jv, hjv⟩
  rcases (show jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 by omega) with rfl | rfl | rfl | rfl <;>
    cases op with
    | const0 | const1 => rfl
    | input idx => exact hop
    | not d =>
        simp only [BoolGateOp.valid, decide_eq_true_eq] at hop
        simp only [boolGateToOracleBlock, List.getElem_cons_zero, List.getElem_cons_succ,
          OracleCircuit.Gate.valid, decide_eq_true_eq]
        omega
    | and d₁ d₂ | or d₁ d₂ =>
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hop
        simp [boolGateToOracleBlock, OracleCircuit.Gate.valid]
        try omega

private theorem flatMap_boolBlock_length :
    ∀ (ps : List (Nat × BoolGateOp)),
      (ps.flatMap fun p => boolGateToOracleBlock p.1 p.2).length = 4 * ps.length
  | [] => rfl
  | p :: ps => by
      simp only [List.flatMap_cons, List.length_append, boolGateToOracleBlock_length,
        flatMap_boolBlock_length ps, List.length_cons]
      omega

/-- Exact gate count of `C.toOracleCircuit` is `4 * C.gates.length`. -/
theorem BoolCircuitDAG.toOracleCircuit_gates_length (C : BoolCircuitDAG) :
    C.toOracleCircuit.gates.length = 4 * C.gates.length := by
  dsimp only [BoolCircuitDAG.toOracleCircuit]
  rw [flatMap_boolBlock_length, List.length_zip, List.length_range, Nat.min_self]

private theorem zip_range_getElem (ops : List BoolGateOp) (g : Nat) (hg : g < ops.length) :
    let zs := (List.range ops.length).zip ops
    zs[g]'(by dsimp only [zs]; simp [hg]) = (g, ops[g]) := by
  simp [List.getElem_zip]

private theorem flatMap_const4_length {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 4) :
    ∀ xs : List α, (xs.flatMap f).length = 4 * xs.length
  | [] => rfl
  | a :: as => by
      simp only [List.flatMap_cons, List.length_append, hf a, flatMap_const4_length f hf as,
        List.length_cons]
      omega

private theorem flatMap_const4_getElem {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 4) :
    ∀ (xs : List α) (g j : Nat) (hg : g < xs.length) (hj : j < 4),
      let fm := xs.flatMap f
      let fg := f (xs[g]'hg)
      fm[4 * g + j]'(by rw [flatMap_const4_length f hf xs]; omega) =
        fg[j]'(by dsimp only [fg]; rw [hf]; exact hj)
  | [], g, _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | a :: as, 0, j, _, hj => by
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hf]; exact hj)
  | a :: as, g + 1, j, hg, hj => by
      have hg' : g < as.length := Nat.lt_of_succ_lt_succ hg
      have hlen_a : (f a).length ≤ 4 * (g + 1) + j := by rw [hf]; omega
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right hlen_a]
      have hsub : 4 * (g + 1) + j - (f a).length = 4 * g + j := by rw [hf]; omega
      simp only [hsub, List.getElem_cons_succ]
      exact flatMap_const4_getElem f hf as g j hg' hj

/-- `C.toOracleCircuit` is well-formed whenever `C.WellFormed`. -/
theorem BoolCircuitDAG.toOracleCircuit_wellFormed (C : BoolCircuitDAG) (hC : C.WellFormed) :
    C.toOracleCircuit.WellFormed := by
  have hlen : C.toOracleCircuit.gates.length = 4 * C.gates.length := C.toOracleCircuit_gates_length
  refine ⟨?_, fun ⟨idx, hidx⟩ => ?_⟩
  · dsimp only [BoolCircuitDAG.toOracleCircuit] at hlen ⊢
    rw [hlen]; have hpos := hC.1; omega
  · have hidx' : idx < 4 * C.gates.length := hlen ▸ hidx
    let g := idx / 4
    let j := idx % 4
    have hg : g < C.gates.length := Nat.div_lt_of_lt_mul hidx'
    have hj : j < 4 := Nat.mod_lt idx (by decide)
    have hidx_eq : idx = 4 * g + j := (Nat.div_add_mod idx 4).symm
    have hget : C.toOracleCircuit.gates[idx]'hidx =
        (let blk := boolGateToOracleBlock g (C.gates[g]'hg)
         blk[j]'(by dsimp only [blk]; rw [boolGateToOracleBlock_length]; exact hj)) := by
      have hcast : ∀ {l : List OracleCircuit.Gate} {a b : Nat}
          (ha : a < l.length) (hb : b < l.length), a = b → l[a]'ha = l[b]'hb := by
        rintro _ _ _ ha hb rfl; rfl
      have hfg := flatMap_const4_getElem (fun p : Nat × BoolGateOp => boolGateToOracleBlock p.1 p.2)
        (fun p => boolGateToOracleBlock_length p.1 p.2) ((List.range C.gates.length).zip C.gates)
        g j (by simp [hg]) hj
      have hcast1 := hcast hidx
        (by
          dsimp only [BoolCircuitDAG.toOracleCircuit]
          rw [flatMap_const4_length (fun p : Nat × BoolGateOp => boolGateToOracleBlock p.1 p.2)
            (fun p => boolGateToOracleBlock_length p.1 p.2)]
          simp; omega)
        hidx_eq
      have hzip : (let zs := (List.range C.gates.length).zip C.gates
          zs[g]'(by dsimp only [zs]; simp [hg])) = (g, C.gates[g]'hg) :=
        zip_range_getElem C.gates g hg
      have hres := hcast1.trans hfg
      rw [hzip] at hres
      exact hres
    rw [hget]
    have hv := boolGateToOracleBlock_valid C.varCount g C.gates[g] (hC.2 ⟨g, hg⟩) ⟨j, hj⟩
    have hvar : C.toOracleCircuit.varCount = C.varCount := rfl
    dsimp only
    rw [hvar, hidx_eq]
    exact hv

private theorem evalGates_oracle_append (o : Word → Bool) (x : Word) :
    ∀ (gs₁ gs₂ : List OracleCircuit.Gate) (acc : Word),
      OracleCircuit.evalGates o x (gs₁ ++ gs₂) acc =
        OracleCircuit.evalGates o x gs₂ (OracleCircuit.evalGates o x gs₁ acc)
  | [], _, _ => rfl
  | g :: gs₁, gs₂, acc =>
      evalGates_oracle_append o x gs₁ gs₂ (acc ++ [g.eval o x acc])

private theorem evalGates_oracle_length (o : Word → Bool) (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (OracleCircuit.evalGates o x gs acc).length = acc.length + gs.length
  | [], _ => by simp [OracleCircuit.evalGates]
  | g :: gs, acc => by
      simp only [OracleCircuit.evalGates, evalGates_oracle_length o x gs, List.length_append,
        List.length_cons, List.length_nil]
      omega

private theorem evalGates_oracle_lookup_lt (o : Word → Bool) (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word) {i : Nat}, i < acc.length →
      OracleCircuit.lookup (OracleCircuit.evalGates o x gs acc) i = OracleCircuit.lookup acc i
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.eval o x acc]).length := by simp; omega
      rw [OracleCircuit.evalGates, evalGates_oracle_lookup_lt o x gs (acc ++ [g.eval o x acc]) hi']
      dsimp only [OracleCircuit.lookup]
      rw [List.getElem?_append_left hi]

/-- `C.toOracleCircuit` evaluates identically to `C.eval` on every input `x`. -/
theorem BoolCircuitDAG.toOracleCircuit_eval (C : BoolCircuitDAG) (hC : C.WellFormed) (x : Word) :
    PNP.ConstructiveKarpLipton.evalPure C.toOracleCircuit x = C.eval x := by
  let emptyO := PNP.ConstructiveKarpLipton.emptyOracle
  have hpref : ∀ k ≤ C.gates.length,
      (OracleCircuit.evalGates emptyO x
        (((List.range k).zip (C.gates.take k)).flatMap fun p => boolGateToOracleBlock p.1 p.2)
        []).length = 4 * k ∧
      ∀ g < k,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyO x
          (((List.range k).zip (C.gates.take k)).flatMap fun p => boolGateToOracleBlock p.1 p.2)
          []) (4 * g + 3) = OracleCircuit.lookup (C.evalTrace x) g := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
        have hk_le : k ≤ C.gates.length := Nat.le_of_succ_le hk
        obtain ⟨ih_len, ih_lk⟩ := ih hk_le
        have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk] :=
          List.take_succ_eq_append_getElem hk
        have hzip : (List.range (k + 1)).zip (C.gates.take (k + 1)) =
            (List.range k).zip (C.gates.take k) ++ [(k, C.gates[k]'hk)] := by
          rw [List.range_succ, htake]
          rw [List.zip_append (by simp [List.length_take]; omega)]
          rfl
        rw [hzip, List.flatMap_append, List.flatMap_singleton, evalGates_oracle_append]
        set pre := OracleCircuit.evalGates emptyO x
          (((List.range k).zip (C.gates.take k)).flatMap fun p => boolGateToOracleBlock p.1 p.2) []
        have hpre_len : pre.length = 4 * k := ih_len
        have hblk_len : (boolGateToOracleBlock k C.gates[k]).length = 4 :=
          boolGateToOracleBlock_length k _
        refine ⟨by rw [evalGates_oracle_length, hpre_len, hblk_len]; omega, fun g hg => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hg) with hlt | hgk
        · rw [evalGates_oracle_lookup_lt emptyO x _ pre (by rw [hpre_len]; omega)]
          exact ih_lk g hlt
        · suffices OracleCircuit.lookup
              (OracleCircuit.evalGates emptyO x (boolGateToOracleBlock k C.gates[k]) pre) (4 * k + 3) =
              OracleCircuit.lookup (C.evalTrace x) k by
            simpa [hgk]
          have hgate := C.evalTrace_gate_eq hC x k hk
          have hval := hC.2 ⟨k, hk⟩
          have hluk_prev : ∀ d < k, OracleCircuit.lookup pre (4 * d + 3) =
              OracleCircuit.lookup (C.evalTrace x) d := ih_lk
          cases hop : C.gates[k] with
          | const0 =>
              rw [hop] at hgate
              simp only [boolGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval,
                OracleCircuit.lookup]
              rw [List.getElem?_append_right (by simp [hpre_len])]
              simp only [List.length_append, List.length_singleton, hpre_len]
              rw [show 4 * k + 3 - (4 * k + 1 + 1 + 1) = 0 by omega]
              simp only [List.getElem?_cons_zero, Option.getD_some]
              simp only [BoolGateOp.eval] at hgate
              dsimp only [OracleCircuit.lookup] at hgate
              exact hgate.symm
          | const1 =>
              rw [hop] at hgate
              simp only [boolGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval,
                OracleCircuit.lookup]
              rw [List.getElem?_append_right (by simp [hpre_len])]
              simp only [List.length_append, List.length_singleton, hpre_len]
              rw [show 4 * k + 3 - (4 * k + 1 + 1 + 1) = 0 by omega]
              simp only [List.getElem?_cons_zero, Option.getD_some]
              simp only [BoolGateOp.eval] at hgate
              dsimp only [OracleCircuit.lookup] at hgate
              exact hgate.symm
          | input idx =>
              rw [hop] at hgate
              simp only [boolGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
              dsimp only [OracleCircuit.lookup]
              rw [List.getElem?_append_right (by simp [hpre_len])]
              simp only [List.length_append, List.length_singleton, hpre_len]
              rw [show 4 * k + 3 - (4 * k + 1 + 1 + 1) = 0 by omega]
              simp only [List.getElem?_cons_zero, Option.getD_some]
              simp only [BoolGateOp.eval] at hgate
              dsimp only [OracleCircuit.lookup] at hgate
              exact hgate.symm
          | not d =>
              rw [hop] at hval hgate
              have hd : d < k := of_decide_eq_true hval
              have hpre_d : OracleCircuit.lookup pre (4 * d + 3) =
                  OracleCircuit.lookup (C.evalTrace x) d := hluk_prev d hd
              simp only [boolGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
              have hstep0 : OracleCircuit.lookup (pre ++
                  [!(OracleCircuit.lookup pre (4 * d + 3))]) (4 * d + 3) =
                  OracleCircuit.lookup pre (4 * d + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hstep1 : OracleCircuit.lookup ((pre ++
                  [!(OracleCircuit.lookup pre (4 * d + 3))]) ++
                  [!(OracleCircuit.lookup pre (4 * d + 3))]) (4 * d + 3) =
                  OracleCircuit.lookup pre (4 * d + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hstep2 : OracleCircuit.lookup (((pre ++
                  [!(OracleCircuit.lookup pre (4 * d + 3))]) ++
                  [!(OracleCircuit.lookup pre (4 * d + 3))]) ++
                  [!(OracleCircuit.lookup pre (4 * d + 3))]) (4 * d + 3) =
                  OracleCircuit.lookup pre (4 * d + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by rw [hpre_len]; omega)]
              rw [hstep0, hstep1, hstep2]
              dsimp only [OracleCircuit.lookup] at hpre_d ⊢
              rw [List.getElem?_append_right (by simp [hpre_len])]
              simp only [List.length_append, List.length_singleton, hpre_len]
              rw [show 4 * k + 3 - (4 * k + 1 + 1 + 1) = 0 by omega]
              simp only [List.getElem?_cons_zero, Option.getD_some, hpre_d]
              dsimp only [BoolGateOp.eval, OracleCircuit.lookup] at hgate
              exact hgate.symm
          | and d₁ d₂ =>
              rw [hop] at hval hgate
              simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
              have h1 := hluk_prev d₁ hval.1
              have h2 := hluk_prev d₂ hval.2
              have hl1 : ∀ (a b c : Bool),
                  OracleCircuit.lookup (pre ++ [a]) (4 * d₁ + 3) = OracleCircuit.lookup pre (4 * d₁ + 3) :=
                fun a _ _ => by
                  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hl2 : ∀ (a b c : Bool),
                  OracleCircuit.lookup (pre ++ [a]) (4 * d₂ + 3) = OracleCircuit.lookup pre (4 * d₂ + 3) :=
                fun a _ _ => by
                  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left (by rw [hpre_len]; omega)]
              simp only [boolGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
              have hr1 : OracleCircuit.lookup (pre ++ [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                  OracleCircuit.lookup pre (4 * d₂ + 3)]) (4 * d₁ + 3) =
                  OracleCircuit.lookup pre (4 * d₁ + 3) := by
                dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hr2 : OracleCircuit.lookup (pre ++ [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                  OracleCircuit.lookup pre (4 * d₂ + 3)]) (4 * d₂ + 3) =
                  OracleCircuit.lookup pre (4 * d₂ + 3) := by
                dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hr1' : OracleCircuit.lookup ((pre ++ [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                  OracleCircuit.lookup pre (4 * d₂ + 3)]) ++
                  [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                    OracleCircuit.lookup pre (4 * d₂ + 3)]) (4 * d₁ + 3) =
                  OracleCircuit.lookup pre (4 * d₁ + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hr2' : OracleCircuit.lookup ((pre ++ [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                  OracleCircuit.lookup pre (4 * d₂ + 3)]) ++
                  [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                    OracleCircuit.lookup pre (4 * d₂ + 3)]) (4 * d₂ + 3) =
                  OracleCircuit.lookup pre (4 * d₂ + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hr1'' : OracleCircuit.lookup (((pre ++ [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                  OracleCircuit.lookup pre (4 * d₂ + 3)]) ++
                  [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                    OracleCircuit.lookup pre (4 * d₂ + 3)]) ++
                  [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                    OracleCircuit.lookup pre (4 * d₂ + 3)]) (4 * d₁ + 3) =
                  OracleCircuit.lookup pre (4 * d₁ + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by rw [hpre_len]; omega)]
              have hr2'' : OracleCircuit.lookup (((pre ++ [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                  OracleCircuit.lookup pre (4 * d₂ + 3)]) ++
                  [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                    OracleCircuit.lookup pre (4 * d₂ + 3)]) ++
                  [OracleCircuit.lookup pre (4 * d₁ + 3) &&
                    OracleCircuit.lookup pre (4 * d₂ + 3)]) (4 * d₂ + 3) =
                  OracleCircuit.lookup pre (4 * d₂ + 3) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by simp [hpre_len]; omega),
                  List.getElem?_append_left (by rw [hpre_len]; omega)]
              rw [hr1, hr2, hr1', hr2', hr1'', hr2'']
              dsimp only [OracleCircuit.lookup, BoolGateOp.eval] at h1 h2 hgate ⊢
              rw [List.getElem?_append_right (by simp [hpre_len])]
              simp only [List.length_append, List.length_singleton, hpre_len]
              rw [show 4 * k + 3 - (4 * k + 1 + 1 + 1) = 0 by omega]
              simp only [List.getElem?_cons_zero, Option.getD_some]
              rw [h1, h2, hgate]
          | or d₁ d₂ =>
              rw [hop] at hval hgate
              simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
              have h1 := hluk_prev d₁ hval.1
              have h2 := hluk_prev d₂ hval.2
              simp only [boolGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
              have hr2 : OracleCircuit.lookup (pre ++ [!(OracleCircuit.lookup pre (4 * d₁ + 3))])
                  (4 * d₂ + 3) = OracleCircuit.lookup pre (4 * d₂ + 3) := by
                dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left (by rw [hpre_len]; omega)]
              rw [hr2]
              set b1 := OracleCircuit.lookup pre (4 * d₁ + 3)
              set b2 := OracleCircuit.lookup pre (4 * d₂ + 3)
              have hk0 : OracleCircuit.lookup ((pre ++ [!b1]) ++ [!b2]) (4 * k) = !b1 := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_left (by simp [hpre_len])]
                rw [List.getElem?_append_right (by rw [hpre_len])]
                simp [hpre_len]
              have hk1 : OracleCircuit.lookup ((pre ++ [!b1]) ++ [!b2]) (4 * k + 1) = !b2 := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_right (by simp [hpre_len])]
                simp only [List.length_append, List.length_singleton, hpre_len, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              have hk2 : OracleCircuit.lookup (((pre ++ [!b1]) ++ [!b2]) ++ [!b1 && !b2])
                  (4 * k + 2) = (!b1 && !b2) := by
                dsimp only [OracleCircuit.lookup]
                rw [List.getElem?_append_right (by simp [hpre_len])]
                simp only [List.length_append, List.length_singleton, hpre_len]
                rw [show 4 * k + 2 - (4 * k + 1 + 1) = 0 by omega]
                rfl
              rw [hk0, hk1, hk2]
              dsimp only [OracleCircuit.lookup, BoolGateOp.eval] at h1 h2 hgate ⊢
              rw [List.getElem?_append_right (by simp [hpre_len])]
              simp only [List.length_append, List.length_singleton, hpre_len]
              rw [show 4 * k + 3 - (4 * k + 1 + 1 + 1) = 0 by omega]
              simp only [List.getElem?_cons_zero, Option.getD_some]
              have hdemorgan : (!(!b1 && !b2)) = (b1 || b2) := by cases b1 <;> cases b2 <;> rfl
              rw [hdemorgan]
              rw [h1, h2, hgate]
  have hfull := (hpref C.gates.length (Nat.le_refl _)).2 (C.gates.length - 1) (by have := hC.1; omega)
  simp only [List.take_length] at hfull
  dsimp only [PNP.ConstructiveKarpLipton.evalPure, OracleCircuit.evaluate,
    BoolCircuitDAG.toOracleCircuit, BoolCircuitDAG.eval]
  rw [← hfull]

/-- Translates a pure `OracleCircuit.Gate` (treating `.oracle` gates as `.const0`) to `BoolGateOp`. -/
def oracleGateToBool : OracleCircuit.Gate → BoolGateOp
  | .falsum => .const0
  | .verum => .const1
  | .input i => .input i
  | .neg d => .not d
  | .conj d₁ d₂ => .and d₁ d₂
  | .oracle _ => .const0

/-- Compiles a pure `OracleCircuit.Circuit` (without `.oracle` gates) into a `BoolCircuitDAG`
of `C.gates.length + 1` gates computing the same Boolean function. -/
def oracleCircuitToBoolDAG (C : OracleCircuit.Circuit) : BoolCircuitDAG where
  varCount := C.varCount
  gates := C.gates.map oracleGateToBool ++ [.and C.output C.output]

/-- Exact gate count of `oracleCircuitToBoolDAG C`. -/
theorem oracleCircuitToBoolDAG_size (C : OracleCircuit.Circuit) :
    (oracleCircuitToBoolDAG C).gates.length = C.gates.length + 1 := by
  simp [oracleCircuitToBoolDAG]

/-- `oracleCircuitToBoolDAG C` is well-formed whenever `C.WellFormed`. -/
theorem oracleCircuitToBoolDAG_wellFormed (C : OracleCircuit.Circuit) (hC : C.WellFormed) :
    (oracleCircuitToBoolDAG C).WellFormed := by
  refine ⟨by simp [oracleCircuitToBoolDAG], fun ⟨g, hg⟩ => ?_⟩
  dsimp only [BoolCircuitDAG.WellFormed, oracleCircuitToBoolDAG] at hg ⊢
  rcases Nat.lt_or_ge g C.gates.length with hlt | hge
  · have hg' : g < (C.gates.map oracleGateToBool).length := by simp [hlt]
    let gs := C.gates.map oracleGateToBool ++ [BoolGateOp.and C.output C.output]
    have hget : gs[g]'hg = oracleGateToBool C.gates[g] := by
      dsimp only [gs]; simp [List.getElem_append_left hg']
    change BoolGateOp.valid C.varCount g (gs[g]'hg) = true
    rw [hget]
    have hv := hC.2 ⟨g, hlt⟩
    cases hop : C.gates[g] with
    | falsum | verum | oracle _ => simp [oracleGateToBool, BoolGateOp.valid]
    | input i => rw [hop] at hv; simpa [oracleGateToBool, BoolGateOp.valid, OracleCircuit.Gate.valid] using hv
    | neg d => rw [hop] at hv; simpa [oracleGateToBool, BoolGateOp.valid, OracleCircuit.Gate.valid] using hv
    | conj d₁ d₂ => rw [hop] at hv; simpa [oracleGateToBool, BoolGateOp.valid, OracleCircuit.Gate.valid] using hv
  · have hge' : g = C.gates.length := by simp at hg; omega
    subst hge'
    have hge_len : (C.gates.map oracleGateToBool).length ≤ C.gates.length := by simp
    let gs := C.gates.map oracleGateToBool ++ [BoolGateOp.and C.output C.output]
    have hget : gs[C.gates.length]'hg = BoolGateOp.and C.output C.output := by
      dsimp only [gs]; simp [List.getElem_append_right hge_len]
    change BoolGateOp.valid C.varCount C.gates.length (gs[C.gates.length]'hg) = true
    rw [hget]
    simp only [BoolGateOp.valid, Bool.and_self, decide_eq_true_eq]
    exact hC.1

/-- `oracleCircuitToBoolDAG C` evaluates identically to `evalPure C` on every input `x` when `C` has
no `.oracle` gates. -/
theorem oracleCircuitToBoolDAG_eval (C : OracleCircuit.Circuit) (_hC : C.WellFormed)
    (hPure : ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True) (x : Word) :
    (oracleCircuitToBoolDAG C).eval x = PNP.ConstructiveKarpLipton.evalPure C x := by
  have hmap : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (∀ g ∈ gs, match g with | .oracle _ => False | _ => True) →
      evalBoolGates x (gs.map oracleGateToBool) acc =
        OracleCircuit.evalGates PNP.ConstructiveKarpLipton.emptyOracle x gs acc := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
        intro acc hgs
        have hg := hgs g List.mem_cons_self
        have heq : (oracleGateToBool g).eval x acc =
            g.eval PNP.ConstructiveKarpLipton.emptyOracle x acc := by
          cases g with
          | falsum | verum | input _ | neg _ | conj _ _ => rfl
          | oracle _ => exact hg.elim
        simp only [List.map_cons, evalBoolGates, OracleCircuit.evalGates, heq]
        exact ih _ fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
  dsimp only [BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace, oracleCircuitToBoolDAG]
  rw [evalBoolGates_append, hmap C.gates [] hPure]
  dsimp only [evalBoolGates, BoolGateOp.eval]
  simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_sub_cancel]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (by rw [evalGates_oracle_length, List.length_nil]; omega),
    evalGates_oracle_length, List.length_nil, Nat.zero_add,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Bool.and_self]
  rfl

/-- Compiles an `NC1Formula` over `n` variables into a `BoolCircuitDAG` of gate count `≤ f.size`
computing the identical Boolean function on `n`-bit inputs. -/
def nc1FormulaToBoolDAG (n : Nat) : NC1Formula → BoolCircuitDAG
  | .const false => { varCount := n, gates := [.const0] }
  | .const true => { varCount := n, gates := [.const1] }
  | .input idx => { varCount := n, gates := [.input idx] }
  | .neg f =>
      let C := nc1FormulaToBoolDAG n f
      { varCount := n, gates := C.gates ++ [.not (C.gates.length - 1)] }
  | .and f₁ f₂ =>
      let C₁ := nc1FormulaToBoolDAG n f₁
      let C₂ := nc1FormulaToBoolDAG n f₂
      let off := C₁.gates.length
      let shifted := C₂.gates.map fun op => match op with
        | .not d => .not (d + off)
        | .and d₁ d₂ => .and (d₁ + off) (d₂ + off)
        | .or d₁ d₂ => .or (d₁ + off) (d₂ + off)
        | x => x
      { varCount := n, gates := C₁.gates ++ shifted ++ [.and (off - 1) (off + C₂.gates.length - 1)] }
  | .or f₁ f₂ =>
      let C₁ := nc1FormulaToBoolDAG n f₁
      let C₂ := nc1FormulaToBoolDAG n f₂
      let off := C₁.gates.length
      let shifted := C₂.gates.map fun op => match op with
        | .not d => .not (d + off)
        | .and d₁ d₂ => .and (d₁ + off) (d₂ + off)
        | .or d₁ d₂ => .or (d₁ + off) (d₂ + off)
        | x => x
      { varCount := n, gates := C₁.gates ++ shifted ++ [.or (off - 1) (off + C₂.gates.length - 1)] }

private def shiftBoolGateOp (off : Nat) : BoolGateOp → BoolGateOp
  | .not d => .not (d + off)
  | .and d₁ d₂ => .and (d₁ + off) (d₂ + off)
  | .or d₁ d₂ => .or (d₁ + off) (d₂ + off)
  | op => op

private theorem evalBoolGates_shift (x base : Word) :
    ∀ (ops : List BoolGateOp) (acc : Word),
      (∀ i < acc.length, i < base.length → True) →
      evalBoolGates x (ops.map (shiftBoolGateOp base.length)) (base ++ acc) =
        base ++ evalBoolGates x ops acc
  | [], acc, _ => rfl
  | op :: ops, acc, _ => by
      have hev : (shiftBoolGateOp base.length op).eval x (base ++ acc) = op.eval x acc := by
        cases op with
        | const0 | const1 | input _ => rfl
        | not d =>
            simp only [shiftBoolGateOp, BoolGateOp.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (Nat.le_add_left _ _),
              Nat.add_comm d base.length, Nat.add_sub_cancel_left]
        | and d₁ d₂ =>
            simp only [shiftBoolGateOp, BoolGateOp.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (Nat.le_add_left _ _),
              List.getElem?_append_right (Nat.le_add_left _ _),
              Nat.add_comm d₁ base.length, Nat.add_sub_cancel_left,
              Nat.add_comm d₂ base.length, Nat.add_sub_cancel_left]
        | or d₁ d₂ =>
            simp only [shiftBoolGateOp, BoolGateOp.eval, OracleCircuit.lookup]
            rw [List.getElem?_append_right (Nat.le_add_left _ _),
              List.getElem?_append_right (Nat.le_add_left _ _),
              Nat.add_comm d₁ base.length, Nat.add_sub_cancel_left,
              Nat.add_comm d₂ base.length, Nat.add_sub_cancel_left]
      simp only [List.map_cons, evalBoolGates, hev, List.append_assoc]
      exact evalBoolGates_shift x base ops (acc ++ [op.eval x acc]) (fun _ _ _ => trivial)

/-- Structural well-formedness, size `≤ f.size`, and exact evaluation preservation for
`nc1FormulaToBoolDAG`. -/
theorem nc1FormulaToBoolDAG_spec (n : Nat) :
    ∀ f : NC1Formula, f.WellFormed n →
      (nc1FormulaToBoolDAG n f).WellFormed ∧
      (nc1FormulaToBoolDAG n f).varCount = n ∧
      (nc1FormulaToBoolDAG n f).gates.length ≤ f.size ∧
      ∀ x : Word, (nc1FormulaToBoolDAG n f).eval x = f.eval x
  | .const false, _ => by
      refine ⟨⟨by simp [nc1FormulaToBoolDAG], fun ⟨g, hg⟩ => ?_⟩,
        rfl, le_rfl, fun _ => rfl⟩
      have hg0 : g = 0 := by simp [nc1FormulaToBoolDAG] at hg; exact hg
      subst hg0; rfl
  | .const true, _ => by
      refine ⟨⟨by simp [nc1FormulaToBoolDAG], fun ⟨g, hg⟩ => ?_⟩,
        rfl, le_rfl, fun _ => rfl⟩
      have hg0 : g = 0 := by simp [nc1FormulaToBoolDAG] at hg; exact hg
      subst hg0; rfl
  | .input idx, hf => by
      refine ⟨⟨by simp [nc1FormulaToBoolDAG], fun ⟨g, hg⟩ => ?_⟩,
        rfl, le_rfl, fun _ => rfl⟩
      have hg0 : g = 0 := by simp [nc1FormulaToBoolDAG] at hg; exact hg
      subst hg0; exact hf
  | .neg f, hf => by
      obtain ⟨hwf, hvc, hsz, hev⟩ := nc1FormulaToBoolDAG_spec n f hf
      refine ⟨⟨by simp [nc1FormulaToBoolDAG], fun ⟨g, hg⟩ => ?_⟩, rfl, ?_, fun x => ?_⟩
      · dsimp only [BoolCircuitDAG.WellFormed, nc1FormulaToBoolDAG] at hg ⊢
        let C := nc1FormulaToBoolDAG n f
        let gs := C.gates ++ [BoolGateOp.not (C.gates.length - 1)]
        rcases Nat.lt_or_ge g C.gates.length with hlt | hge
        · have hget : gs[g]'hg = C.gates[g]'hlt := by
            dsimp only [gs]; simp [List.getElem_append_left hlt]
          change BoolGateOp.valid n g (gs[g]'hg) = true
          rw [hget]; exact hvc ▸ hwf.2 ⟨g, hlt⟩
        · have hge' : g = C.gates.length := by
            dsimp only [gs, C] at hge hg ⊢; simp at hg; omega
          subst hge'
          have hget : gs[C.gates.length]'hg = BoolGateOp.not (C.gates.length - 1) := by
            dsimp only [gs]; simp
          change BoolGateOp.valid n C.gates.length (gs[C.gates.length]'hg) = true
          rw [hget]; dsimp only [BoolGateOp.valid]
          exact decide_eq_true (Nat.sub_lt hwf.1 Nat.one_pos)
      · simp only [nc1FormulaToBoolDAG, NC1Formula.size, List.length_append, List.length_singleton]
        omega
      · dsimp only [BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace, nc1FormulaToBoolDAG]
        rw [evalBoolGates_append]
        dsimp only [evalBoolGates, BoolGateOp.eval]
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        dsimp only [OracleCircuit.lookup]
        have htlen : (evalBoolGates x (nc1FormulaToBoolDAG n f).gates []).length =
            (nc1FormulaToBoolDAG n f).gates.length := by
          rw [evalBoolGates_length, List.length_nil, Nat.zero_add]
        rw [List.getElem?_append_right (le_of_eq htlen), htlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact congrArg Bool.not (hev x)
  | .and f₁ f₂, hf => by
      simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true] at hf
      obtain ⟨hwf1, hvc1, hsz1, hev1⟩ := nc1FormulaToBoolDAG_spec n f₁ hf.1
      obtain ⟨hwf2, hvc2, hsz2, hev2⟩ := nc1FormulaToBoolDAG_spec n f₂ hf.2
      let C₁ := nc1FormulaToBoolDAG n f₁
      let C₂ := nc1FormulaToBoolDAG n f₂
      let off := C₁.gates.length
      refine ⟨⟨by simp [nc1FormulaToBoolDAG], fun ⟨g, hg⟩ => ?_⟩, rfl, ?_, fun x => ?_⟩
      · dsimp only [BoolCircuitDAG.WellFormed, nc1FormulaToBoolDAG] at hg ⊢
        let shifted := C₂.gates.map fun (op : BoolGateOp) => match op with
          | .not d => BoolGateOp.not (d + off)
          | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
          | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
          | x => x
        let mid := C₁.gates ++ shifted
        let gs := mid ++ [BoolGateOp.and (off - 1) (off + C₂.gates.length - 1)]
        rcases Nat.lt_or_ge g (off + C₂.gates.length) with hlt | hge
        · have hlt1 : g < mid.length := by
            dsimp only [mid, shifted, off, C₁, C₂]
            simp only [List.length_append, List.length_map]; exact hlt
          have hget1 : gs[g]'hg = mid[g]'hlt1 := by
            dsimp only [gs]; simp [List.getElem_append_left hlt1]
          change BoolGateOp.valid n g (gs[g]'hg) = true
          rw [hget1]
          rcases Nat.lt_or_ge g off with h1 | h2
          · have hget_l : mid[g]'hlt1 = C₁.gates[g]'h1 := by
              dsimp only [mid]; simp [List.getElem_append_left h1]
            rw [hget_l]; exact hvc1 ▸ hwf1.2 ⟨g, h1⟩
          · have hg2 : g - off < C₂.gates.length := by dsimp only [off, C₁, C₂] at *; omega
            have hget_r : mid[g]'hlt1 =
                (match C₂.gates[g - off]'hg2 with
                | .not d => BoolGateOp.not (d + off)
                | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
                | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
                | x => x) := by
              dsimp only [mid, shifted, off]; simp [List.getElem_append_right h2]
            dsimp only [off] at hget_r
            rw [hget_r]
            have hv2 := hvc2 ▸ hwf2.2 ⟨g - off, hg2⟩
            cases hop : C₂.gates[g - off] with
            | const0 | const1 => simp [BoolGateOp.valid]
            | input idx => rw [hop] at hv2; exact hv2
            | not d =>
                rw [hop] at hv2; simp only [BoolGateOp.valid, decide_eq_true_eq] at hv2 ⊢; omega
            | and d₁ d₂ =>
                rw [hop] at hv2
                simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv2 ⊢; omega
            | or d₁ d₂ =>
                rw [hop] at hv2
                simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv2 ⊢; omega
        · have hge' : g = off + C₂.gates.length := by
            dsimp only [gs, mid, shifted, off, C₁, C₂] at hge hg ⊢
            simp only [List.length_append, List.length_map, List.length_singleton] at hg
            omega
          subst hge'
          have hle_tot : mid.length ≤ off + C₂.gates.length := by
            dsimp only [mid, shifted, off, C₁, C₂]; simp
          have hget3 : gs[off + C₂.gates.length]'hg =
              BoolGateOp.and (off - 1) (off + C₂.gates.length - 1) := by
            dsimp only [gs]; simp [List.getElem_append_right hle_tot]
          change BoolGateOp.valid n (off + C₂.gates.length) (gs[off + C₂.gates.length]'hg) = true
          rw [hget3]
          simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq]
          have h1 := hwf1.1; have h2 := hwf2.1; dsimp only [off, C₁, C₂] at *; omega
      · simp only [nc1FormulaToBoolDAG, NC1Formula.size, List.length_append, List.length_map,
          List.length_singleton]
        omega
      · dsimp only [BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace, nc1FormulaToBoolDAG]
        rw [evalBoolGates_append, evalBoolGates_append]
        have hsh : evalBoolGates x (C₂.gates.map fun (op : BoolGateOp) => match op with
              | .not d => BoolGateOp.not (d + off)
              | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
              | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
              | x => x) (evalBoolGates x C₁.gates []) =
            C₁.evalTrace x ++ C₂.evalTrace x := by
          have heqfun : (fun (op : BoolGateOp) => match op with
              | .not d => BoolGateOp.not (d + off)
              | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
              | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
              | x => x) = shiftBoolGateOp off := by
            funext op; cases op <;> rfl
          rw [heqfun]
          have hsh' := evalBoolGates_shift x (C₁.evalTrace x) C₂.gates [] (fun _ _ _ => trivial)
          simp only [C₁.evalTrace_length, List.append_nil] at hsh'
          exact hsh'
        rw [hsh]
        dsimp only [evalBoolGates, BoolGateOp.eval]
        simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_sub_cancel]
        dsimp only [OracleCircuit.lookup]
        have hlen12 : (C₁.evalTrace x ++ C₂.evalTrace x).length ≤ C₁.gates.length + C₂.gates.length := by
          rw [List.length_append, C₁.evalTrace_length, C₂.evalTrace_length]
        have hlt1 : C₁.gates.length - 1 < (C₁.evalTrace x).length := by
          rw [C₁.evalTrace_length]; have := hwf1.1; dsimp only [C₁] at *; omega
        have hle2 : (C₁.evalTrace x).length ≤ C₁.gates.length + C₂.gates.length - 1 := by
          rw [C₁.evalTrace_length]; have := hwf2.1; dsimp only [C₂] at *; omega
        rw [List.getElem?_append_right hlen12,
          List.length_append, C₁.evalTrace_length, C₂.evalTrace_length,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
          List.getElem?_append_left hlt1, List.getElem?_append_right hle2, C₁.evalTrace_length]
        have hsub2 : off + C₂.gates.length - 1 - C₁.gates.length = C₂.gates.length - 1 := by
          have := hwf2.1; dsimp only [off, C₁, C₂] at *; omega
        rw [show C₁.gates.length - 1 = off - 1 from rfl, hsub2]
        let t₁ := C₁.evalTrace x
        let t₂ := C₂.evalTrace x
        have hce1 : t₁[off - 1]?.getD false = C₁.eval x := rfl
        have hce2 : t₂[C₂.gates.length - 1]?.getD false = C₂.eval x := rfl
        change (t₁[off - 1]?.getD false && t₂[C₂.gates.length - 1]?.getD false) = (f₁.eval x && f₂.eval x)
        rw [hce1, hce2, hev1 x, hev2 x]
  | .or f₁ f₂, hf => by
      simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true] at hf
      obtain ⟨hwf1, hvc1, hsz1, hev1⟩ := nc1FormulaToBoolDAG_spec n f₁ hf.1
      obtain ⟨hwf2, hvc2, hsz2, hev2⟩ := nc1FormulaToBoolDAG_spec n f₂ hf.2
      let C₁ := nc1FormulaToBoolDAG n f₁
      let C₂ := nc1FormulaToBoolDAG n f₂
      let off := C₁.gates.length
      refine ⟨⟨by simp [nc1FormulaToBoolDAG], fun ⟨g, hg⟩ => ?_⟩, rfl, ?_, fun x => ?_⟩
      · dsimp only [BoolCircuitDAG.WellFormed, nc1FormulaToBoolDAG] at hg ⊢
        let shifted := C₂.gates.map fun (op : BoolGateOp) => match op with
          | .not d => BoolGateOp.not (d + off)
          | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
          | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
          | x => x
        let mid := C₁.gates ++ shifted
        let gs := mid ++ [BoolGateOp.or (off - 1) (off + C₂.gates.length - 1)]
        rcases Nat.lt_or_ge g (off + C₂.gates.length) with hlt | hge
        · have hlt1 : g < mid.length := by
            dsimp only [mid, shifted, off, C₁, C₂]
            simp only [List.length_append, List.length_map]; exact hlt
          have hget1 : gs[g]'hg = mid[g]'hlt1 := by
            dsimp only [gs]; simp [List.getElem_append_left hlt1]
          change BoolGateOp.valid n g (gs[g]'hg) = true
          rw [hget1]
          rcases Nat.lt_or_ge g off with h1 | h2
          · have hget_l : mid[g]'hlt1 = C₁.gates[g]'h1 := by
              dsimp only [mid]; simp [List.getElem_append_left h1]
            rw [hget_l]; exact hvc1 ▸ hwf1.2 ⟨g, h1⟩
          · have hg2 : g - off < C₂.gates.length := by dsimp only [off, C₁, C₂] at *; omega
            have hget_r : mid[g]'hlt1 =
                (match C₂.gates[g - off]'hg2 with
                | .not d => BoolGateOp.not (d + off)
                | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
                | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
                | x => x) := by
              dsimp only [mid, shifted, off]; simp [List.getElem_append_right h2]
            dsimp only [off] at hget_r
            rw [hget_r]
            have hv2 := hvc2 ▸ hwf2.2 ⟨g - off, hg2⟩
            cases hop : C₂.gates[g - off] with
            | const0 | const1 => simp [BoolGateOp.valid]
            | input idx => rw [hop] at hv2; exact hv2
            | not d =>
                rw [hop] at hv2; simp only [BoolGateOp.valid, decide_eq_true_eq] at hv2 ⊢; omega
            | and d₁ d₂ =>
                rw [hop] at hv2
                simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv2 ⊢; omega
            | or d₁ d₂ =>
                rw [hop] at hv2
                simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hv2 ⊢; omega
        · have hge' : g = off + C₂.gates.length := by
            dsimp only [gs, mid, shifted, off, C₁, C₂] at hge hg ⊢
            simp only [List.length_append, List.length_map, List.length_singleton] at hg
            omega
          subst hge'
          have hle_tot : mid.length ≤ off + C₂.gates.length := by
            dsimp only [mid, shifted, off, C₁, C₂]; simp
          have hget3 : gs[off + C₂.gates.length]'hg =
              BoolGateOp.or (off - 1) (off + C₂.gates.length - 1) := by
            dsimp only [gs]; simp [List.getElem_append_right hle_tot]
          change BoolGateOp.valid n (off + C₂.gates.length) (gs[off + C₂.gates.length]'hg) = true
          rw [hget3]
          simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq]
          have h1 := hwf1.1; have h2 := hwf2.1; dsimp only [off, C₁, C₂] at *; omega
      · simp only [nc1FormulaToBoolDAG, NC1Formula.size, List.length_append, List.length_map,
          List.length_singleton]
        omega
      · dsimp only [BoolCircuitDAG.eval, BoolCircuitDAG.evalTrace, nc1FormulaToBoolDAG]
        rw [evalBoolGates_append, evalBoolGates_append]
        have hsh : evalBoolGates x (C₂.gates.map fun (op : BoolGateOp) => match op with
              | .not d => BoolGateOp.not (d + off)
              | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
              | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
              | x => x) (evalBoolGates x C₁.gates []) =
            C₁.evalTrace x ++ C₂.evalTrace x := by
          have heqfun : (fun (op : BoolGateOp) => match op with
              | .not d => BoolGateOp.not (d + off)
              | .and d₁ d₂ => BoolGateOp.and (d₁ + off) (d₂ + off)
              | .or d₁ d₂ => BoolGateOp.or (d₁ + off) (d₂ + off)
              | x => x) = shiftBoolGateOp off := by
            funext op; cases op <;> rfl
          rw [heqfun]
          have hsh' := evalBoolGates_shift x (C₁.evalTrace x) C₂.gates [] (fun _ _ _ => trivial)
          simp only [C₁.evalTrace_length, List.append_nil] at hsh'
          exact hsh'
        rw [hsh]
        dsimp only [evalBoolGates, BoolGateOp.eval]
        simp only [List.length_append, List.length_map, List.length_singleton, Nat.add_sub_cancel]
        dsimp only [OracleCircuit.lookup]
        have hlen12 : (C₁.evalTrace x ++ C₂.evalTrace x).length ≤ C₁.gates.length + C₂.gates.length := by
          rw [List.length_append, C₁.evalTrace_length, C₂.evalTrace_length]
        have hlt1 : C₁.gates.length - 1 < (C₁.evalTrace x).length := by
          rw [C₁.evalTrace_length]; have := hwf1.1; dsimp only [C₁] at *; omega
        have hle2 : (C₁.evalTrace x).length ≤ C₁.gates.length + C₂.gates.length - 1 := by
          rw [C₁.evalTrace_length]; have := hwf2.1; dsimp only [C₂] at *; omega
        rw [List.getElem?_append_right hlen12,
          List.length_append, C₁.evalTrace_length, C₂.evalTrace_length,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
          List.getElem?_append_left hlt1, List.getElem?_append_right hle2, C₁.evalTrace_length]
        have hsub2 : off + C₂.gates.length - 1 - C₁.gates.length = C₂.gates.length - 1 := by
          have := hwf2.1; dsimp only [off, C₁, C₂] at *; omega
        rw [show C₁.gates.length - 1 = off - 1 from rfl, hsub2]
        let t₁ := C₁.evalTrace x
        let t₂ := C₂.evalTrace x
        have hce1 : t₁[off - 1]?.getD false = C₁.eval x := rfl
        have hce2 : t₂[C₂.gates.length - 1]?.getD false = C₂.eval x := rfl
        change (t₁[off - 1]?.getD false || t₂[C₂.gates.length - 1]?.getD false) = (f₁.eval x || f₂.eval x)
        rw [hce1, hce2, hev1 x, hev2 x]


/-! ## Section 3: Canonical One-Hot Circuit Encoding & `Σ^B_0` Evaluation Transcript -/

/-- Stride `3 + n + 2 * s` per gate in the one-hot second-order encoding of `BoolCircuitDAG`. -/
def circuitGateStride (n s : Nat) : Nat := 3 + n + 2 * s

/-- Total bit length `s * (3 + n + 2 * s)` of the one-hot encoding of an `s`-gate, `n`-input
circuit. -/
def circuitEncLen (n s : Nat) : Nat := s * circuitGateStride n s

/-- `NumTerm` expression for `circuitGateStride n s`. -/
def circuitStrideTerm (nTerm sTerm : NumTerm) : NumTerm :=
  .add (.add (numConst 3) nTerm) (.add sTerm sTerm)

/-- `NumTerm` expression for `circuitEncLen n s`. -/
def circuitEncLenTerm (nTerm sTerm : NumTerm) : NumTerm :=
  .mul sTerm (circuitStrideTerm nTerm sTerm)

/-- Evaluation of `circuitStrideTerm` equals `circuitGateStride`. -/
@[simp] theorem circuitStrideTerm_eval (ρ : Nat → Nat) (σ : Nat → Word) (nTerm sTerm : NumTerm) :
    (circuitStrideTerm nTerm sTerm).eval ρ σ =
      circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) := by
  simp only [circuitStrideTerm, circuitGateStride, NumTerm.eval, NumTerm.evalLen, numConst_evalLen]
  omega

/-- Evaluation of `circuitEncLenTerm` equals `circuitEncLen`. -/
@[simp] theorem circuitEncLenTerm_eval (ρ : Nat → Nat) (σ : Nat → Word) (nTerm sTerm : NumTerm) :
    (circuitEncLenTerm nTerm sTerm).eval ρ σ =
      circuitEncLen (nTerm.eval ρ σ) (sTerm.eval ρ σ) := by
  change (sTerm.eval ρ σ) * (circuitStrideTerm nTerm sTerm).eval ρ σ =
    (sTerm.eval ρ σ) * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ)
  rw [circuitStrideTerm_eval]

/-- Encodes a single `BoolGateOp` into a fixed-length `(3 + n + 2 * s)`-bit slot: 3 opcode bits,
followed by one-hot `input`, `left`, and `right` selector bit-vectors. -/
def encodeBoolGateSlot (n s : Nat) (op : BoolGateOp) : Word :=
  let opBits : Word := match op with
    | .const0 => [false, false, false]
    | .const1 => [false, false, true]
    | .input _ => [false, true, false]
    | .not _ => [false, true, true]
    | .and _ _ => [true, false, false]
    | .or _ _ => [true, false, true]
  let inBits : Word := (List.range n).map fun i =>
    match op with | .input idx => decide (i = idx) | _ => false
  let leftBits : Word := (List.range s).map fun d =>
    match op with
    | .not d0 | .and d0 _ | .or d0 _ => decide (d = d0)
    | _ => false
  let rightBits : Word := (List.range s).map fun d =>
    match op with
    | .and _ d1 | .or _ d1 => decide (d = d1)
    | _ => false
  opBits ++ inBits ++ leftBits ++ rightBits

/-- Exact bit length of `encodeBoolGateSlot n s op` is `circuitGateStride n s`. -/
@[simp] theorem encodeBoolGateSlot_length (n s : Nat) (op : BoolGateOp) :
    (encodeBoolGateSlot n s op).length = circuitGateStride n s := by
  dsimp only [encodeBoolGateSlot, circuitGateStride]
  have hop : (match op with
    | .const0 => [false, false, false]
    | .const1 => [false, false, true]
    | .input _ => [false, true, false]
    | .not _ => [false, true, true]
    | .and _ _ => [true, false, false]
    | .or _ _ => [true, false, true]).length = 3 := by
    cases op <;> rfl
  simp only [List.length_append, hop, List.length_map, List.length_range]
  omega

/-- Canonical one-hot encoding of a `BoolCircuitDAG` as a bit string of length
`circuitEncLen C.varCount C.gates.length`. -/
def encodeBoolCircuit (C : BoolCircuitDAG) : Word :=
  C.gates.flatMap (encodeBoolGateSlot C.varCount C.gates.length)

/-- Length of `xs.flatMap f` when every `f a` has constant length `k`. -/
theorem flatMap_constLen_length {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) : ∀ xs : List α, (xs.flatMap f).length = xs.length * k
  | [] => by simp
  | a :: as => by
      simp only [List.flatMap_cons, List.length_append, hf a, flatMap_constLen_length f k hf as,
        List.length_cons, Nat.succ_mul]
      omega

/-- Exact bit length of `encodeBoolCircuit C`. -/
@[simp] theorem encodeBoolCircuit_length (C : BoolCircuitDAG) :
    (encodeBoolCircuit C).length = circuitEncLen C.varCount C.gates.length := by
  dsimp only [encodeBoolCircuit, circuitEncLen]
  exact flatMap_constLen_length _ _ (encodeBoolGateSlot_length C.varCount C.gates.length) C.gates

/-- Element lookup in `xs.flatMap f` at offset `g * k + off` when `f` has constant length `k`. -/
theorem flatMap_constLen_getElem {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) :
    ∀ (xs : List α) (g off : Nat) (hg : g < xs.length) (hoff : off < k),
      (let fm := xs.flatMap f
       fm[g * k + off]'(by
        rw [flatMap_constLen_length f k hf xs]
        have : g * k + off < (g + 1) * k := by rw [Nat.succ_mul]; omega
        exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right k hg))) =
      (let fg := f (xs[g]'hg)
       fg[off]'(by rw [hf]; exact hoff))
  | [], g, _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | a :: as, 0, off, _, hoff => by
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hf]; exact hoff)
  | a :: as, g + 1, off, hg, hoff => by
      have hg' : g < as.length := Nat.lt_of_succ_lt_succ hg
      have hge : (f a).length ≤ (g + 1) * k + off := by rw [hf, Nat.succ_mul]; omega
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right hge]
      have hsub : (g + 1) * k + off - (f a).length = g * k + off := by
        rw [hf, Nat.succ_mul]; omega
      simp only [hsub, List.getElem_cons_succ]
      exact flatMap_constLen_getElem f k hf as g off hg' hoff

/-- Slot-level lookup identity for `encodeBoolCircuit C`. -/
theorem encodeBoolCircuit_lookup (C : BoolCircuitDAG) {g off : Nat}
    (hg : g < C.gates.length) (hoff : off < circuitGateStride C.varCount C.gates.length) :
    OracleCircuit.lookup (encodeBoolCircuit C) (g * circuitGateStride C.varCount C.gates.length + off) =
      OracleCircuit.lookup (encodeBoolGateSlot C.varCount C.gates.length C.gates[g]) off := by
  dsimp only [encodeBoolCircuit, OracleCircuit.lookup]
  have h1 : g * circuitGateStride C.varCount C.gates.length + off <
      (C.gates.flatMap (encodeBoolGateSlot C.varCount C.gates.length)).length := by
    rw [flatMap_constLen_length _ _ (encodeBoolGateSlot_length C.varCount C.gates.length)]
    have hmul : g * circuitGateStride C.varCount C.gates.length + off <
        (g + 1) * circuitGateStride C.varCount C.gates.length := by
      rw [Nat.succ_mul]; omega
    exact Nat.lt_of_lt_of_le hmul (Nat.mul_le_mul_right _ hg)
  have h2 : off < (encodeBoolGateSlot C.varCount C.gates.length C.gates[g]).length := by
    rw [encodeBoolGateSlot_length]; exact hoff
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some]
  exact flatMap_constLen_getElem _ _ (encodeBoolGateSlot_length C.varCount C.gates.length)
    C.gates g off hg hoff

/-- Finds the first index `< m` satisfying Boolean predicate `p` (or `m` if none). -/
def findFirstTrue (p : Nat → Bool) (m : Nat) : Nat :=
  ((List.range m).find? p).getD m

private theorem findFirstTrue_eq_unique (p : Nat → Bool) (m k : Nat)
    (hk : k < m) (hp : p k = true) (huniq : ∀ k' < m, p k' = true → k' = k) :
    findFirstTrue p m = k := by
  dsimp only [findFirstTrue]
  cases hf : (List.range m).find? p with
  | none =>
      have hnone := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
      simp [hp] at hnone
  | some k' =>
      have hmem := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      exact huniq k' (List.mem_range.mp hmem) hp'

/-- Decodes a length-`circuitEncLen n s` word into a `BoolCircuitDAG` with `varCount = n` and
`gates.length = s`. -/
def decodeBoolCircuit (n s : Nat) (wC : Word) : BoolCircuitDAG :=
  let stride := circuitGateStride n s
  let decGate (g : Nat) : BoolGateOp :=
    let base := g * stride
    let b0 := OracleCircuit.lookup wC base
    let b1 := OracleCircuit.lookup wC (base + 1)
    let b2 := OracleCircuit.lookup wC (base + 2)
    let inIdx := findFirstTrue (fun i => OracleCircuit.lookup wC (base + 3 + i)) n
    let lIdx := findFirstTrue (fun d => OracleCircuit.lookup wC (base + 3 + n + d)) s
    let rIdx := findFirstTrue (fun d => OracleCircuit.lookup wC (base + 3 + n + s + d)) s
    match b0, b1, b2 with
    | false, false, false => .const0
    | false, false, true => .const1
    | false, true, false => .input inIdx
    | false, true, true => .not lIdx
    | true, false, false => .and lIdx rIdx
    | true, false, true => .or lIdx rIdx
    | _, _, _ => .const0
  { varCount := n, gates := (List.range s).map decGate }

/-- `decodeBoolCircuit n s wC` always has `varCount = n` and `gates.length = s`. -/
@[simp] theorem decodeBoolCircuit_dims (n s : Nat) (wC : Word) :
    (decodeBoolCircuit n s wC).varCount = n ∧ (decodeBoolCircuit n s wC).gates.length = s :=
  ⟨rfl, by simp [decodeBoolCircuit]⟩

/-- `Σ^B_0` predicate reading gate-slot bit `offTerm` of gate `gTerm` in encoded circuit `cVar`. -/
def gateBitForm (cVar : Nat) (nTerm sTerm gTerm offTerm : NumTerm) : SigmaB0Form :=
  .mem (.add (.mul gTerm (circuitStrideTerm nTerm sTerm)) offTerm) cVar

/-- `Σ^B_0` predicate reading one-hot input selector bit `uTerm` of gate `gTerm` in `cVar`. -/
def inSelForm (cVar : Nat) (nTerm sTerm gTerm uTerm : NumTerm) : SigmaB0Form :=
  gateBitForm cVar nTerm sTerm gTerm (.add (numConst 3) uTerm)

/-- `Σ^B_0` predicate reading left-child selector bit `uTerm` of gate `gTerm` in `cVar`. -/
def leftSelForm (cVar : Nat) (nTerm sTerm gTerm uTerm : NumTerm) : SigmaB0Form :=
  gateBitForm cVar nTerm sTerm gTerm (.add (.add (numConst 3) nTerm) uTerm)

/-- `Σ^B_0` predicate reading right-child selector bit `uTerm` of gate `gTerm` in `cVar`. -/
def rightSelForm (cVar : Nat) (nTerm sTerm gTerm uTerm : NumTerm) : SigmaB0Form :=
  gateBitForm cVar nTerm sTerm gTerm (.add (.add (.add (numConst 3) nTerm) sTerm) uTerm)

private def allFalseForm (uVar : Nat) (bd : NumTerm) (p : NumTerm → SigmaB0Form) : SigmaB0Form :=
  .bAll uVar bd (.neg (p (.var uVar)))

private def uniqueLtForm (uVar vVar : Nat) (ltBd allBd : NumTerm) (p : NumTerm → SigmaB0Form) :
    SigmaB0Form :=
  .and (.bEx uVar ltBd (p (.var uVar)))
    (.bAll uVar allBd (.bAll vVar allBd
      (.imp (.and (p (.var uVar)) (p (.var vVar))) (.eq (.var uVar) (.var vVar)))))

/-- Pure `Σ^B_0` formula asserting that string `cVar` is a canonical, well-formed encoding of an
`sTerm`-gate, `nTerm`-input `BoolCircuitDAG` (including length `|cVar| = circuitEncLen nTerm sTerm`
and `1 ≤ sTerm`). -/
def circuitWellFormedForm (cVar : Nat) (nTerm sTerm : NumTerm) (vBase : Nat) : SigmaB0Form :=
  let gVar := vBase
  let uVar := vBase + 1
  let vVar := vBase + 2
  let gT := NumTerm.var gVar
  let b0 := gateBitForm cVar nTerm sTerm gT .zero
  let b1 := gateBitForm cVar nTerm sTerm gT .one
  let b2 := gateBitForm cVar nTerm sTerm gT (numConst 2)
  let tag000 := .and (.neg b0) (.and (.neg b1) (.neg b2))
  let tag001 := .and (.neg b0) (.and (.neg b1) b2)
  let tag010 := .and (.neg b0) (.and b1 (.neg b2))
  let tag011 := .and (.neg b0) (.and b1 b2)
  let tag100 := .and b0 (.and (.neg b1) (.neg b2))
  let tag101 := .and b0 (.and (.neg b1) b2)
  let inZero := allFalseForm uVar nTerm (inSelForm cVar nTerm sTerm gT)
  let lZero := allFalseForm uVar sTerm (leftSelForm cVar nTerm sTerm gT)
  let rZero := allFalseForm uVar sTerm (rightSelForm cVar nTerm sTerm gT)
  let inOne := uniqueLtForm uVar vVar nTerm nTerm (inSelForm cVar nTerm sTerm gT)
  let lOneLtG := uniqueLtForm uVar vVar gT sTerm (leftSelForm cVar nTerm sTerm gT)
  let rOneLtG := uniqueLtForm uVar vVar gT sTerm (rightSelForm cVar nTerm sTerm gT)
  .and (.eq (.len cVar) (circuitEncLenTerm nTerm sTerm))
    (.and (.le .one sTerm)
      (.bAll gVar sTerm
        (.and (.neg (.and b0 b1))
          (.and (.imp (.or tag000 tag001) (.and inZero (.and lZero rZero)))
            (.and (.imp tag010 (.and inOne (.and lZero rZero)))
              (.and (.imp tag011 (.and inZero (.and lOneLtG rZero)))
                (.imp (.or tag100 tag101) (.and inZero (.and lOneLtG rOneLtG)))))))))

/-- Exact check that `circuitWellFormedForm` only references string variable `cVar` (plus any
string vars inside `nTerm`, `sTerm`). -/
theorem circuitWellFormedForm_hasStrVar {cVar Z : Nat} {nTerm sTerm : NumTerm} {vBase : Nat}
    (hne : Z ≠ cVar) (hn : nTerm.hasStrVar Z = false) (hs : sTerm.hasStrVar Z = false) :
    (circuitWellFormedForm cVar nTerm sTerm vBase).hasStrVar Z = false := by
  simp [circuitWellFormedForm, SigmaB0Form.imp, allFalseForm, uniqueLtForm, gateBitForm,
    inSelForm, leftSelForm, rightSelForm, circuitEncLenTerm, circuitStrideTerm,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar, numConst_hasStrVar, hn, hs, hne.symm]

/-- Pure `Σ^B_0` formula asserting that string `wVar` of length `sTerm` is the valid topological
gate-evaluation transcript of encoded circuit `cVar` on input string `xVar`. -/
def validEvalTraceForm (cVar xVar wVar : Nat) (nTerm sTerm : NumTerm) (vBase : Nat) :
    SigmaB0Form :=
  let gVar := vBase
  let uVar := vBase + 1
  let vVar := vBase + 2
  let gT := NumTerm.var gVar
  let b0 := gateBitForm cVar nTerm sTerm gT .zero
  let b1 := gateBitForm cVar nTerm sTerm gT .one
  let b2 := gateBitForm cVar nTerm sTerm gT (numConst 2)
  let tag000 := .and (.neg b0) (.and (.neg b1) (.neg b2))
  let tag001 := .and (.neg b0) (.and (.neg b1) b2)
  let tag010 := .and (.neg b0) (.and b1 (.neg b2))
  let tag011 := .and (.neg b0) (.and b1 b2)
  let tag100 := .and b0 (.and (.neg b1) (.neg b2))
  let tag101 := .and b0 (.and (.neg b1) b2)
  let wg := SigmaB0Form.mem gT wVar
  let wu := SigmaB0Form.mem (.var uVar) wVar
  let wv := SigmaB0Form.mem (.var vVar) wVar
  let xu := SigmaB0Form.mem (.var uVar) xVar
  .and (.eq (.len wVar) sTerm)
    (.bAll gVar sTerm
      (.and (.imp tag000 (.neg wg))
        (.and (.imp tag001 wg)
          (.and (.imp tag010 (.bAll uVar nTerm (.imp (inSelForm cVar nTerm sTerm gT (.var uVar))
              (wg.iff xu))))
            (.and (.imp tag011 (.bAll uVar gT (.imp (leftSelForm cVar nTerm sTerm gT (.var uVar))
                (wg.iff (.neg wu)))))
              (.and (.imp tag100 (.bAll uVar gT (.bAll vVar gT
                  (.imp (.and (leftSelForm cVar nTerm sTerm gT (.var uVar))
                              (rightSelForm cVar nTerm sTerm gT (.var vVar)))
                    (wg.iff (.and wu wv))))))
                (.imp tag101 (.bAll uVar gT (.bAll vVar gT
                  (.imp (.and (leftSelForm cVar nTerm sTerm gT (.var uVar))
                              (rightSelForm cVar nTerm sTerm gT (.var vVar)))
                    (wg.iff (.or wu wv))))))))))))

/-- Output-bit access formula `W[sTerm - 1]` written purely with `+ 1` (`∃ o < sTerm, o + 1 = sTerm ∧ o ∈ W`). -/
def outputBitForm (wVar : Nat) (sTerm : NumTerm) (vBase : Nat) : SigmaB0Form :=
  .bEx vBase sTerm (.and (.eq (.add (.var vBase) .one) sTerm) (.mem (.var vBase) wVar))

/-- Semantics of `outputBitForm wVar sTerm vBase` when `1 ≤ sTerm.eval ρ σ` and `vBase` is fresh
(`sTerm.maxVar < vBase`). -/
theorem sat_outputBitForm_iff {wVar vBase : Nat} {sTerm : NumTerm}
    (hf : sTerm.maxVar < vBase) (ρ : Nat → Nat) (σ : Nat → Word) (hs : 1 ≤ sTerm.eval ρ σ) :
    satSigmaB0 ρ σ (outputBitForm wVar sTerm vBase) = OracleCircuit.lookup (σ wVar) (sTerm.eval ρ σ - 1) := by
  dsimp only [outputBitForm, satSigmaB0]
  have hs_eq : ∀ i, sTerm.eval (updateEnv ρ vBase i) σ = sTerm.eval ρ σ := fun i =>
    evalLen_update_above sTerm ρ _ vBase i hf
  dsimp only [NumTerm.eval] at hs hs_eq ⊢
  cases hlk : OracleCircuit.lookup (σ wVar) (sTerm.evalLen ρ (fun X => (σ X).length) - 1) with
  | true =>
      rw [List.any_eq_true]
      refine ⟨sTerm.evalLen ρ (fun X => (σ X).length) - 1, List.mem_range.mpr (by omega), ?_⟩
      simp only [NumTerm.evalLen, updateEnv_same,
        hs_eq (sTerm.evalLen ρ (fun X => (σ X).length) - 1), Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hlk⟩
  | false =>
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨i, hi, hit⟩
      simp only [NumTerm.evalLen, updateEnv_same, hs_eq i,
        Bool.and_eq_true, decide_eq_true_eq] at hit
      have heq : i = sTerm.evalLen ρ (fun X => (σ X).length) - 1 := by omega
      subst heq
      rw [hlk] at hit
      cases hit.2

private theorem lookup_encodeBoolGateSlot_opBits (n s : Nat) (op : BoolGateOp) :
    (OracleCircuit.lookup (encodeBoolGateSlot n s op) 0,
     OracleCircuit.lookup (encodeBoolGateSlot n s op) 1,
     OracleCircuit.lookup (encodeBoolGateSlot n s op) 2) =
    match op with
    | .const0 => (false, false, false)
    | .const1 => (false, false, true)
    | .input _ => (false, true, false)
    | .not _ => (false, true, true)
    | .and _ _ => (true, false, false)
    | .or _ _ => (true, false, true) := by
  cases op <;> rfl

private theorem lookup_encodeBoolGateSlot_in (n s : Nat) (op : BoolGateOp) {u : Nat} (hu : u < n) :
    OracleCircuit.lookup (encodeBoolGateSlot n s op) (3 + u) =
      match op with | .input idx => decide (u = idx) | _ => false := by
  dsimp only [encodeBoolGateSlot, OracleCircuit.lookup]
  have hop : (match op with
    | .const0 => [false, false, false]
    | .const1 => [false, false, true]
    | .input _ => [false, true, false]
    | .not _ => [false, true, true]
    | .and _ _ => [true, false, false]
    | .or _ _ => [true, false, true]).length = 3 := by cases op <;> rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [hop]; omega), hop, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hu]), List.getElem?_map, List.getElem?_range hu]
  cases op <;> simp

private theorem lookup_encodeBoolGateSlot_left (n s : Nat) (op : BoolGateOp) {d : Nat} (hd : d < s) :
    OracleCircuit.lookup (encodeBoolGateSlot n s op) (3 + n + d) =
      match op with | .not d0 | .and d0 _ | .or d0 _ => decide (d = d0) | _ => false := by
  dsimp only [encodeBoolGateSlot, OracleCircuit.lookup]
  have hop : (match op with
    | .const0 => [false, false, false]
    | .const1 => [false, false, true]
    | .input _ => [false, true, false]
    | .not _ => [false, true, true]
    | .and _ _ => [true, false, false]
    | .or _ _ => [true, false, true]).length = 3 := by cases op <;> rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [hop]; omega), hop,
    List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
    show 3 + n + d - 3 - n = d by omega,
    List.getElem?_append_left (by simp [hd]), List.getElem?_map, List.getElem?_range hd]
  cases op <;> simp

private theorem lookup_encodeBoolGateSlot_right (n s : Nat) (op : BoolGateOp) {d : Nat} (hd : d < s) :
    OracleCircuit.lookup (encodeBoolGateSlot n s op) (3 + n + s + d) =
      match op with | .and _ d1 | .or _ d1 => decide (d = d1) | _ => false := by
  dsimp only [encodeBoolGateSlot, OracleCircuit.lookup]
  have hop : (match op with
    | .const0 => [false, false, false]
    | .const1 => [false, false, true]
    | .input _ => [false, true, false]
    | .not _ => [false, true, true]
    | .and _ _ => [true, false, false]
    | .or _ _ => [true, false, true]).length = 3 := by cases op <;> rfl
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [hop]; omega), hop,
    List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
    List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
    show 3 + n + s + d - 3 - n - s = d by omega,
    List.getElem?_map, List.getElem?_range hd]
  cases op <;> simp

private theorem gateBitForm_eval_const {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (g off : Nat) :
    satSigmaB0 (updateEnv ρ vBase g) σ (gateBitForm cVar nTerm sTerm (.var vBase) (numConst off)) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) + off) := by
  have hn' : nTerm.eval (updateEnv ρ vBase g) σ = nTerm.eval ρ σ :=
    evalLen_update_above nTerm ρ _ vBase g hn
  have hs' : sTerm.eval (updateEnv ρ vBase g) σ = sTerm.eval ρ σ :=
    evalLen_update_above sTerm ρ _ vBase g hs
  dsimp only [gateBitForm, circuitStrideTerm, satSigmaB0, NumTerm.eval]
  simp only [NumTerm.evalLen, updateEnv_same, numConst_evalLen]
  dsimp only [NumTerm.eval] at hn' hs'
  rw [hn', hs']
  simp only [circuitGateStride]
  congr 1; ring

private theorem gateBitForm_eval_zero {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (g : Nat) :
    satSigmaB0 (updateEnv ρ vBase g) σ (gateBitForm cVar nTerm sTerm (.var vBase) .zero) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) + 0) := by
  have hn' : nTerm.eval (updateEnv ρ vBase g) σ = nTerm.eval ρ σ :=
    evalLen_update_above nTerm ρ _ vBase g hn
  have hs' : sTerm.eval (updateEnv ρ vBase g) σ = sTerm.eval ρ σ :=
    evalLen_update_above sTerm ρ _ vBase g hs
  dsimp only [gateBitForm, circuitStrideTerm, satSigmaB0, NumTerm.eval]
  simp only [NumTerm.evalLen, numConst_evalLen, updateEnv_same]
  dsimp only [NumTerm.eval] at hn' hs'
  rw [hn', hs']
  simp only [circuitGateStride]
  congr 1; ring

private theorem gateBitForm_eval_one {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (g : Nat) :
    satSigmaB0 (updateEnv ρ vBase g) σ (gateBitForm cVar nTerm sTerm (.var vBase) .one) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) + 1) := by
  have hn' : nTerm.eval (updateEnv ρ vBase g) σ = nTerm.eval ρ σ :=
    evalLen_update_above nTerm ρ _ vBase g hn
  have hs' : sTerm.eval (updateEnv ρ vBase g) σ = sTerm.eval ρ σ :=
    evalLen_update_above sTerm ρ _ vBase g hs
  dsimp only [gateBitForm, circuitStrideTerm, satSigmaB0, NumTerm.eval]
  simp only [NumTerm.evalLen, numConst_evalLen, updateEnv_same]
  dsimp only [NumTerm.eval] at hn' hs'
  rw [hn', hs']
  simp only [circuitGateStride]
  congr 1; ring

private theorem gateBitForm_eval_var1 {cVar vBase idxVar : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase) (hne : idxVar ≠ vBase)
    (hni : nTerm.maxVar < idxVar) (hsi : sTerm.maxVar < idxVar)
    (ρ : Nat → Nat) (σ : Nat → Word) (g u : Nat) (prefixT : NumTerm)
    (hp_val : prefixT.eval (updateEnv (updateEnv ρ vBase g) idxVar u) σ = prefixT.eval ρ σ) :
    satSigmaB0 (updateEnv (updateEnv ρ vBase g) idxVar u) σ
      (gateBitForm cVar nTerm sTerm (.var vBase) (.add prefixT (.var idxVar))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) +
        (prefixT.eval ρ σ + u)) := by
  have hn1 : nTerm.eval (updateEnv (updateEnv ρ vBase g) idxVar u) σ = nTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above nTerm _ _ idxVar u hni, evalLen_update_above nTerm _ _ vBase g hn]
  have hs1 : sTerm.eval (updateEnv (updateEnv ρ vBase g) idxVar u) σ = sTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above sTerm _ _ idxVar u hsi, evalLen_update_above sTerm _ _ vBase g hs]
  dsimp only [gateBitForm, circuitStrideTerm, satSigmaB0, NumTerm.eval]
  simp only [NumTerm.evalLen, numConst_evalLen, updateEnv_same, updateEnv_ne _ _ hne.symm]
  dsimp only [NumTerm.eval] at hp_val hn1 hs1
  rw [hp_val, hn1, hs1]
  simp only [circuitGateStride]
  congr 1; ring

private theorem gateBitForm_eval_var2 {cVar vBase idxVar1 idxVar2 : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (hne1 : idxVar1 ≠ vBase) (hne2 : idxVar2 ≠ vBase) (hne12 : idxVar1 ≠ idxVar2)
    (hni1 : nTerm.maxVar < idxVar1) (hsi1 : sTerm.maxVar < idxVar1)
    (hni2 : nTerm.maxVar < idxVar2) (hsi2 : sTerm.maxVar < idxVar2)
    (ρ : Nat → Nat) (σ : Nat → Word) (g u v : Nat) (prefixT : NumTerm)
    (hp_val : prefixT.eval (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) σ =
      prefixT.eval ρ σ) :
    satSigmaB0 (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) σ
      (gateBitForm cVar nTerm sTerm (.var vBase) (.add prefixT (.var idxVar1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) +
        (prefixT.eval ρ σ + u)) ∧
    satSigmaB0 (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) σ
      (gateBitForm cVar nTerm sTerm (.var vBase) (.add prefixT (.var idxVar2))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) +
        (prefixT.eval ρ σ + v)) := by
  have hn2 : nTerm.eval (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) σ =
      nTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above nTerm _ _ idxVar2 v hni2,
      evalLen_update_above nTerm _ _ idxVar1 u hni1, evalLen_update_above nTerm _ _ vBase g hn]
  have hs2 : sTerm.eval (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) σ =
      sTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above sTerm _ _ idxVar2 v hsi2,
      evalLen_update_above sTerm _ _ idxVar1 u hsi1, evalLen_update_above sTerm _ _ vBase g hs]
  have heval : ∀ (varIdx val : Nat),
      (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) varIdx = val →
      satSigmaB0 (updateEnv (updateEnv (updateEnv ρ vBase g) idxVar1 u) idxVar2 v) σ
        (gateBitForm cVar nTerm sTerm (.var vBase) (.add prefixT (.var varIdx))) =
        OracleCircuit.lookup (σ cVar) (g * circuitGateStride (nTerm.eval ρ σ) (sTerm.eval ρ σ) +
          (prefixT.eval ρ σ + val)) := by
    intro varIdx val hval
    dsimp only [gateBitForm, circuitStrideTerm, satSigmaB0, NumTerm.eval]
    simp only [NumTerm.evalLen, numConst_evalLen, updateEnv_ne _ _ hne2.symm,
      updateEnv_ne _ _ hne1.symm, updateEnv_same, hval]
    dsimp only [NumTerm.eval] at hp_val hn2 hs2
    rw [hp_val, hn2, hs2]
    simp only [circuitGateStride]
    congr 1; ring
  exact ⟨heval idxVar1 u (by rw [updateEnv_ne _ _ hne12, updateEnv_same]),
    heval idxVar2 v (updateEnv_same _ _ _)⟩

private theorem selForm_eval1 {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (g u : Nat) :
    let n := nTerm.eval ρ σ
    let s := sTerm.eval ρ σ
    let ρ1 := updateEnv (updateEnv ρ vBase g) (vBase + 1) u
    satSigmaB0 ρ1 σ (inSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + u) ∧
    satSigmaB0 ρ1 σ (leftSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + n + u) ∧
    satSigmaB0 ρ1 σ (rightSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + n + s + u) := by
  have hn1 : nTerm.eval (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ = nTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above nTerm _ _ (vBase + 1) u (by omega), evalLen_update_above nTerm _ _ vBase g hn]
  have hs1 : sTerm.eval (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ = sTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above sTerm _ _ (vBase + 1) u (by omega), evalLen_update_above sTerm _ _ vBase g hs]
  refine ⟨?_, ?_, ?_⟩
  · have h := gateBitForm_eval_var1 (cVar := cVar) (idxVar := vBase + 1)
      hn hs (by omega) (by omega) (by omega) ρ σ g u (numConst 3) (numConst_eval _ _ 3)
    dsimp only [inSelForm]; rw [h, numConst_eval]; congr 1; ring
  · have h := gateBitForm_eval_var1 (cVar := cVar) (idxVar := vBase + 1)
      hn hs (by omega) (by omega) (by omega) ρ σ g u (.add (numConst 3) nTerm) (by
        dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [numConst_evalLen]; exact congrArg (3 + ·) hn1)
    dsimp only [leftSelForm]; rw [h]; dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [numConst_evalLen]; congr 1; ring
  · have h := gateBitForm_eval_var1 (cVar := cVar) (idxVar := vBase + 1)
      hn hs (by omega) (by omega) (by omega) ρ σ g u (.add (.add (numConst 3) nTerm) sTerm) (by
        simp only [NumTerm.eval, NumTerm.evalLen, numConst_evalLen]; dsimp only [NumTerm.eval] at hn1 hs1
        rw [hn1, hs1])
    dsimp only [rightSelForm]; rw [h]; simp only [NumTerm.eval, NumTerm.evalLen, numConst_evalLen]
    congr 1; ring

private theorem selForm_eval2 {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (g u v : Nat) :
    let n := nTerm.eval ρ σ
    let s := sTerm.eval ρ σ
    let ρ2 := updateEnv (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (vBase + 2) v
    (satSigmaB0 ρ2 σ (inSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + u) ∧
     satSigmaB0 ρ2 σ (inSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 2))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + v)) ∧
    (satSigmaB0 ρ2 σ (leftSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + n + u) ∧
     satSigmaB0 ρ2 σ (leftSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 2))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + n + v)) ∧
    (satSigmaB0 ρ2 σ (rightSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 1))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + n + s + u) ∧
     satSigmaB0 ρ2 σ (rightSelForm cVar nTerm sTerm (.var vBase) (.var (vBase + 2))) =
      OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 3 + n + s + v)) := by
  have hn2 : nTerm.eval (updateEnv (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (vBase + 2) v) σ =
      nTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above nTerm _ _ (vBase + 2) v (by omega),
      evalLen_update_above nTerm _ _ (vBase + 1) u (by omega), evalLen_update_above nTerm _ _ vBase g hn]
  have hs2 : sTerm.eval (updateEnv (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (vBase + 2) v) σ =
      sTerm.eval ρ σ := by
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above sTerm _ _ (vBase + 2) v (by omega),
      evalLen_update_above sTerm _ _ (vBase + 1) u (by omega), evalLen_update_above sTerm _ _ vBase g hs]
  refine ⟨?_, ?_, ?_⟩
  · have h := gateBitForm_eval_var2 (cVar := cVar) (idxVar1 := vBase + 1) (idxVar2 := vBase + 2)
      hn hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ρ σ g u v (numConst 3) (numConst_eval _ _ 3)
    dsimp only [inSelForm]; rw [h.1, h.2, numConst_eval]; exact ⟨by congr 1; ring, by congr 1; ring⟩
  · have h := gateBitForm_eval_var2 (cVar := cVar) (idxVar1 := vBase + 1) (idxVar2 := vBase + 2)
      hn hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ρ σ g u v (.add (numConst 3) nTerm) (by
        simp only [NumTerm.eval, NumTerm.evalLen, numConst_evalLen]; dsimp only [NumTerm.eval] at hn2
        rw [hn2])
    dsimp only [leftSelForm]; rw [h.1, h.2]; simp only [NumTerm.eval, NumTerm.evalLen, numConst_evalLen]
    exact ⟨by congr 1; ring, by congr 1; ring⟩
  · have h := gateBitForm_eval_var2 (cVar := cVar) (idxVar1 := vBase + 1) (idxVar2 := vBase + 2)
      hn hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ρ σ g u v (.add (.add (numConst 3) nTerm) sTerm) (by
        simp only [NumTerm.eval, NumTerm.evalLen, numConst_evalLen]
        dsimp only [NumTerm.eval] at hn2 hs2; rw [hn2, hs2])
    dsimp only [rightSelForm]; rw [h.1, h.2]; simp only [NumTerm.eval, NumTerm.evalLen, numConst_evalLen]
    exact ⟨by congr 1; ring, by congr 1; ring⟩

private theorem satSigmaB0_and (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.and φ ψ) = true ↔ satSigmaB0 ρ σ φ = true ∧ satSigmaB0 ρ σ ψ = true := by
  simp [satSigmaB0]

private theorem satSigmaB0_bAll (ρ : Nat → Nat) (σ : Nat → Word) (x : Nat)
    (b : NumTerm) (φ : SigmaB0Form) :
    satSigmaB0 ρ σ (.bAll x b φ) = true ↔
      ∀ v < b.eval ρ σ, satSigmaB0 (updateEnv ρ x v) σ φ = true := by
  simp [satSigmaB0]

private theorem bool_imp_iff {a : Bool} {P : Prop} :
    (a = false ∨ P) ↔ (a = true → P) := by
  cases a <;> simp

/-- Soundness & canonical round-trip of `circuitWellFormedForm`: any string satisfying
`circuitWellFormedForm` decodes to a well-formed `BoolCircuitDAG` whose `encodeBoolCircuit` equals
the original string, and conversely `encodeBoolCircuit C` satisfies `circuitWellFormedForm`. -/
theorem sat_circuitWellFormedForm_iff {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (circuitWellFormedForm cVar nTerm sTerm vBase) = true ↔
      ∃ C : BoolCircuitDAG, C.WellFormed ∧ C.varCount = nTerm.eval ρ σ ∧
        C.gates.length = sTerm.eval ρ σ ∧ σ cVar = encodeBoolCircuit C := by
  let n := nTerm.eval ρ σ
  let s := sTerm.eval ρ σ
  let stride := circuitGateStride n s
  have hbd : ∀ (g : Nat) (t : NumTerm), t.maxVar < vBase →
      t.evalLen (updateEnv ρ vBase g) (fun X => (σ X).length) = t.eval ρ σ := fun g t ht =>
    evalLen_update_above t ρ _ vBase g ht
  have hbd2 : ∀ (g u : Nat) (t : NumTerm), t.maxVar < vBase →
      t.evalLen (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (fun X => (σ X).length) =
        t.eval ρ σ := fun g u t ht => by
    change t.eval (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ = t.eval ρ σ
    dsimp only [NumTerm.eval]
    rw [evalLen_update_above t _ _ (vBase + 1) u (by omega), evalLen_update_above t _ _ vBase g ht]
  have hgate_iff : ∀ g < s,
      (let ρg := updateEnv ρ vBase g
       let b0 := OracleCircuit.lookup (σ cVar) (g * stride)
       let b1 := OracleCircuit.lookup (σ cVar) (g * stride + 1)
       let b2 := OracleCircuit.lookup (σ cVar) (g * stride + 2)
       let inZ := ∀ u < n, OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = false
       let lZ := ∀ u < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = false
       let rZ := ∀ u < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = false
       let inU := (∃ u < n, OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = true) ∧
         (∀ u < n, ∀ v < n, OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = true →
           OracleCircuit.lookup (σ cVar) (g * stride + 3 + v) = true → u = v)
       let lU := (∃ u < g, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = true) ∧
         (∀ u < s, ∀ v < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = true →
           OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + v) = true → u = v)
       let rU := (∃ u < g, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = true) ∧
         (∀ u < s, ∀ v < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = true →
           OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + v) = true → u = v)
       satSigmaB0 ρg σ (.and (.neg (.and (gateBitForm cVar nTerm sTerm (.var vBase) .zero)
         (gateBitForm cVar nTerm sTerm (.var vBase) .one)))
         (.and (.imp (.or (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .zero))
           (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .one))
             (.neg (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2)))))
           (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .zero))
             (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .one))
               (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2)))))
           (.and (allFalseForm (vBase + 1) nTerm (inSelForm cVar nTerm sTerm (.var vBase)))
             (.and (allFalseForm (vBase + 1) sTerm (leftSelForm cVar nTerm sTerm (.var vBase)))
               (allFalseForm (vBase + 1) sTerm (rightSelForm cVar nTerm sTerm (.var vBase))))))
         (.and (.imp (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .zero))
           (.and (gateBitForm cVar nTerm sTerm (.var vBase) .one)
             (.neg (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2)))))
           (.and (uniqueLtForm (vBase + 1) (vBase + 2) nTerm nTerm
             (inSelForm cVar nTerm sTerm (.var vBase)))
             (.and (allFalseForm (vBase + 1) sTerm (leftSelForm cVar nTerm sTerm (.var vBase)))
               (allFalseForm (vBase + 1) sTerm (rightSelForm cVar nTerm sTerm (.var vBase))))))
         (.and (.imp (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .zero))
           (.and (gateBitForm cVar nTerm sTerm (.var vBase) .one)
             (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2))))
           (.and (allFalseForm (vBase + 1) nTerm (inSelForm cVar nTerm sTerm (.var vBase)))
             (.and (uniqueLtForm (vBase + 1) (vBase + 2) (.var vBase) sTerm
               (leftSelForm cVar nTerm sTerm (.var vBase)))
               (allFalseForm (vBase + 1) sTerm (rightSelForm cVar nTerm sTerm (.var vBase))))))
         (.imp (.or (.and (gateBitForm cVar nTerm sTerm (.var vBase) .zero)
           (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .one))
             (.neg (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2)))))
           (.and (gateBitForm cVar nTerm sTerm (.var vBase) .zero)
             (.and (.neg (gateBitForm cVar nTerm sTerm (.var vBase) .one))
               (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2)))))
           (.and (allFalseForm (vBase + 1) nTerm (inSelForm cVar nTerm sTerm (.var vBase)))
             (.and (uniqueLtForm (vBase + 1) (vBase + 2) (.var vBase) sTerm
               (leftSelForm cVar nTerm sTerm (.var vBase)))
               (uniqueLtForm (vBase + 1) (vBase + 2) (.var vBase) sTerm
                 (rightSelForm cVar nTerm sTerm (.var vBase)))))))))) = true ↔
       (!(b0 && b1) = true ∧
        (((!b0 && (!b1 && !b2)) || (!b0 && (!b1 && b2))) = true → inZ ∧ lZ ∧ rZ) ∧
        ((!b0 && (b1 && !b2)) = true → inU ∧ lZ ∧ rZ) ∧
        ((!b0 && (b1 && b2)) = true → inZ ∧ lU ∧ rZ) ∧
        (((b0 && (!b1 && !b2)) || (b0 && (!b1 && b2))) = true → inZ ∧ lU ∧ rU))) := by
    intro g _
    have hb0 := gateBitForm_eval_zero (cVar := cVar) hn hs ρ σ g
    have hb1 := gateBitForm_eval_one (cVar := cVar) hn hs ρ σ g
    have hb2 := gateBitForm_eval_const (cVar := cVar) hn hs ρ σ g 2
    rw [Nat.add_zero] at hb0
    have h_inZ : satSigmaB0 (updateEnv ρ vBase g) σ
        (allFalseForm (vBase + 1) nTerm (inSelForm cVar nTerm sTerm (.var vBase))) = true ↔
        ∀ u < n, OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = false := by
      dsimp only [allFalseForm, satSigmaB0, NumTerm.eval]
      rw [hbd g nTerm hn, List.all_eq_true]
      exact forall_congr' fun u => by
        rw [List.mem_range]; refine imp_congr_right fun _ => ?_
        rw [(selForm_eval1 (cVar := cVar) hn hs ρ σ g u).1, Bool.not_eq_true']
    have h_lZ : satSigmaB0 (updateEnv ρ vBase g) σ
        (allFalseForm (vBase + 1) sTerm (leftSelForm cVar nTerm sTerm (.var vBase))) = true ↔
        ∀ u < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = false := by
      dsimp only [allFalseForm, satSigmaB0, NumTerm.eval]
      rw [hbd g sTerm hs, List.all_eq_true]
      exact forall_congr' fun u => by
        rw [List.mem_range]; refine imp_congr_right fun _ => ?_
        rw [(selForm_eval1 (cVar := cVar) hn hs ρ σ g u).2.1, Bool.not_eq_true']
    have h_rZ : satSigmaB0 (updateEnv ρ vBase g) σ
        (allFalseForm (vBase + 1) sTerm (rightSelForm cVar nTerm sTerm (.var vBase))) = true ↔
        ∀ u < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = false := by
      dsimp only [allFalseForm, satSigmaB0, NumTerm.eval]
      rw [hbd g sTerm hs, List.all_eq_true]
      exact forall_congr' fun u => by
        rw [List.mem_range]; refine imp_congr_right fun _ => ?_
        rw [(selForm_eval1 (cVar := cVar) hn hs ρ σ g u).2.2, Bool.not_eq_true']
    have h_inU : satSigmaB0 (updateEnv ρ vBase g) σ
        (uniqueLtForm (vBase + 1) (vBase + 2) nTerm nTerm
          (inSelForm cVar nTerm sTerm (.var vBase))) = true ↔
        (∃ u < n, OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = true) ∧
        (∀ u < n, ∀ v < n, OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = true →
          OracleCircuit.lookup (σ cVar) (g * stride + 3 + v) = true → u = v) := by
      dsimp only [uniqueLtForm, satSigmaB0, NumTerm.eval]
      rw [Bool.and_eq_true, hbd g nTerm hn, List.any_eq_true, List.all_eq_true]
      refine and_congr (exists_congr fun u => by
        rw [List.mem_range]; exact and_congr_right fun _ => by
          rw [(selForm_eval1 (cVar := cVar) hn hs ρ σ g u).1]) ?_
      refine forall_congr' fun u => ?_
      rw [List.mem_range]; refine imp_congr_right fun _ => ?_
      simp only [hbd2 g u nTerm hn, List.all_eq_true]
      refine forall_congr' fun v => ?_
      rw [List.mem_range]; refine imp_congr_right fun _ => ?_
      have h2 := (selForm_eval2 (cVar := cVar) hn hs ρ σ g u v).1
      have hne12 : vBase + 1 ≠ vBase + 2 := by omega
      simp only [satSigmaB0_imp, satSigmaB0, h2.1, h2.2, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hne12,
        updateEnv_same, decide_eq_true_eq]
      constructor
      · intro h h1 h2; rcases h with h | rfl
        · cases h with
          | inl h => dsimp only [stride, n, s, NumTerm.eval] at h1; rw [h] at h1; cases h1
          | inr h => dsimp only [stride, n, s, NumTerm.eval] at h2; rw [h] at h2; cases h2
        · rfl
      · intro h; by_cases h1 : OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = true
        · by_cases h2 : OracleCircuit.lookup (σ cVar) (g * stride + 3 + v) = true
          · exact Or.inr (h h1 h2)
          · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr h2))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr h1))
    have h_lU : satSigmaB0 (updateEnv ρ vBase g) σ
        (uniqueLtForm (vBase + 1) (vBase + 2) (.var vBase) sTerm
          (leftSelForm cVar nTerm sTerm (.var vBase))) = true ↔
        (∃ u < g, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = true) ∧
        (∀ u < s, ∀ v < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = true →
          OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + v) = true → u = v) := by
      dsimp only [uniqueLtForm, satSigmaB0, NumTerm.eval]
      rw [Bool.and_eq_true, hbd g sTerm hs, List.any_eq_true, List.all_eq_true]
      simp only [NumTerm.evalLen, updateEnv_same]
      refine and_congr (exists_congr fun u => by
        rw [List.mem_range]; exact and_congr_right fun _ => by
          rw [(selForm_eval1 (cVar := cVar) hn hs ρ σ g u).2.1]) ?_
      refine forall_congr' fun u => ?_
      rw [List.mem_range]; refine imp_congr_right fun _ => ?_
      simp only [hbd2 g u sTerm hs, List.all_eq_true]
      refine forall_congr' fun v => ?_
      rw [List.mem_range]; refine imp_congr_right fun _ => ?_
      have h2 := (selForm_eval2 (cVar := cVar) hn hs ρ σ g u v).2.1
      have hne12 : vBase + 1 ≠ vBase + 2 := by omega
      simp only [satSigmaB0_imp, satSigmaB0, h2.1, h2.2, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hne12,
        updateEnv_same, decide_eq_true_eq]
      constructor
      · intro h h1 h2; rcases h with h | rfl
        · cases h with
          | inl h => dsimp only [stride, n, s, NumTerm.eval] at h1; rw [h] at h1; cases h1
          | inr h => dsimp only [stride, n, s, NumTerm.eval] at h2; rw [h] at h2; cases h2
        · rfl
      · intro h; by_cases h1 : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = true
        · by_cases h2 : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + v) = true
          · exact Or.inr (h h1 h2)
          · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr h2))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr h1))
    have h_rU : satSigmaB0 (updateEnv ρ vBase g) σ
        (uniqueLtForm (vBase + 1) (vBase + 2) (.var vBase) sTerm
          (rightSelForm cVar nTerm sTerm (.var vBase))) = true ↔
        (∃ u < g, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = true) ∧
        (∀ u < s, ∀ v < s, OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = true →
          OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + v) = true → u = v) := by
      dsimp only [uniqueLtForm, satSigmaB0, NumTerm.eval]
      rw [Bool.and_eq_true, hbd g sTerm hs, List.any_eq_true, List.all_eq_true]
      simp only [NumTerm.evalLen, updateEnv_same]
      refine and_congr (exists_congr fun u => by
        rw [List.mem_range]; exact and_congr_right fun _ => by
          rw [(selForm_eval1 (cVar := cVar) hn hs ρ σ g u).2.2]) ?_
      refine forall_congr' fun u => ?_
      rw [List.mem_range]; refine imp_congr_right fun _ => ?_
      simp only [hbd2 g u sTerm hs, List.all_eq_true]
      refine forall_congr' fun v => ?_
      rw [List.mem_range]; refine imp_congr_right fun _ => ?_
      have h2 := (selForm_eval2 (cVar := cVar) hn hs ρ σ g u v).2.2
      have hne12 : vBase + 1 ≠ vBase + 2 := by omega
      simp only [satSigmaB0_imp, satSigmaB0, h2.1, h2.2, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hne12,
        updateEnv_same, decide_eq_true_eq]
      constructor
      · intro h h1 h2; rcases h with h | rfl
        · cases h with
          | inl h => dsimp only [stride, n, s, NumTerm.eval] at h1; rw [h] at h1; cases h1
          | inr h => dsimp only [stride, n, s, NumTerm.eval] at h2; rw [h] at h2; cases h2
        · rfl
      · intro h; by_cases h1 : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = true
        · by_cases h2 : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + v) = true
          · exact Or.inr (h h1 h2)
          · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr h2))
        · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr h1))
    dsimp only
    rw [satSigmaB0_and, satSigmaB0_and, satSigmaB0_and, satSigmaB0_and]
    refine and_congr (by simp [satSigmaB0, hb0, hb1, stride, n, s]) ?_
    simp only [satSigmaB0_imp, h_inZ, h_lZ, h_rZ, h_inU, h_lU, h_rU, satSigmaB0,
      hb0, hb1, hb2, stride, n, s, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, bool_imp_iff, iff_self]
  constructor
  · intro hwf
    dsimp only [circuitWellFormedForm] at hwf
    rw [satSigmaB0_and, satSigmaB0_and] at hwf
    rcases hwf with ⟨hlen, h1s, hgates⟩
    dsimp only [satSigmaB0] at hlen h1s
    replace hlen := of_decide_eq_true hlen
    replace h1s := of_decide_eq_true h1s
    rw [satSigmaB0_bAll] at hgates
    dsimp only [NumTerm.eval] at hgates
    change (σ cVar).length = (circuitEncLenTerm nTerm sTerm).eval ρ σ at hlen
    change 1 ≤ sTerm.eval ρ σ at h1s
    rw [circuitEncLenTerm_eval] at hlen
    let C := decodeBoolCircuit n s (σ cVar)
    have hCdim := decodeBoolCircuit_dims n s (σ cVar)
    have hCwf : C.WellFormed := by
      refine ⟨by rw [hCdim.2]; exact h1s, fun ⟨g, hg⟩ => ?_⟩
      have hgs : g < s := hCdim.2 ▸ hg
      obtain ⟨hnb, h1, h2, h3, h4⟩ := (hgate_iff g hgs).mp (hgates g hgs)
      have hget : C.gates[g]'hg =
          (match OracleCircuit.lookup (σ cVar) (g * stride),
                 OracleCircuit.lookup (σ cVar) (g * stride + 1),
                 OracleCircuit.lookup (σ cVar) (g * stride + 2) with
          | false, false, false => .const0
          | false, false, true => .const1
          | false, true, false =>
              .input (findFirstTrue (fun i => OracleCircuit.lookup (σ cVar) (g * stride + 3 + i)) n)
          | false, true, true =>
              .not (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s)
          | true, false, false =>
              .and (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s)
                   (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s)
          | true, false, true =>
              .or (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s)
                  (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s)
          | _, _, _ => .const0) := by
        have hg_map : g < ((List.range s).map fun g =>
            match OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s),
                   OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 1),
                   OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 2) with
            | false, false, false => BoolGateOp.const0
            | false, false, true => BoolGateOp.const1
            | false, true, false =>
                BoolGateOp.input (findFirstTrue (fun i => OracleCircuit.lookup (σ cVar)
                  (g * circuitGateStride n s + 3 + i)) n)
            | false, true, true =>
                BoolGateOp.not (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                  (g * circuitGateStride n s + 3 + n + d)) s)
            | true, false, false =>
                BoolGateOp.and (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + d)) s)
                  (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + s + d)) s)
            | true, false, true =>
                BoolGateOp.or (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + d)) s)
                  (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + s + d)) s)
            | _, _, _ => BoolGateOp.const0).length := by simp [hgs]
        change (decodeBoolCircuit n s (σ cVar)).gates[g]'hg_map = _
        dsimp only [decodeBoolCircuit]
        rw [List.getElem_map, List.getElem_range]
      rw [hget]
      cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
        cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
        cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2)
      · rfl
      · rfl
      · obtain ⟨⟨⟨u, hu, htu⟩, huniq⟩, _, _⟩ := h2 (by rw [hb0, hb1, hb2]; rfl)
        have hf : findFirstTrue (fun i => OracleCircuit.lookup (σ cVar) (g * stride + 3 + i)) n = u :=
          findFirstTrue_eq_unique _ n u hu htu fun v hv htv => huniq v hv u hu htv htu
        rw [hf]; exact decide_eq_true hu
      · obtain ⟨_, ⟨⟨u, hu, htu⟩, huniq⟩, _⟩ := h3 (by rw [hb0, hb1, hb2]; rfl)
        have hus : u < s := Nat.lt_trans hu hgs
        have hf : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s = u :=
          findFirstTrue_eq_unique _ s u hus htu fun v hv htv => huniq v hv u hus htv htu
        rw [hf]; exact decide_eq_true hu
      · obtain ⟨_, ⟨⟨u, hu, htu⟩, huniql⟩, ⟨⟨v, hv, htv⟩, huniqr⟩⟩ := h4 (by rw [hb0, hb1, hb2]; rfl)
        have hus : u < s := Nat.lt_trans hu hgs
        have hvs : v < s := Nat.lt_trans hv hgs
        have hfl : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s = u :=
          findFirstTrue_eq_unique _ s u hus htu fun w hw htw => huniql w hw u hus htw htu
        have hfr : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s = v :=
          findFirstTrue_eq_unique _ s v hvs htv fun w hw htw => huniqr w hw v hvs htw htv
        rw [hfl, hfr]; simp [BoolGateOp.valid, hu, hv]
      · obtain ⟨_, ⟨⟨u, hu, htu⟩, huniql⟩, ⟨⟨v, hv, htv⟩, huniqr⟩⟩ := h4 (by rw [hb0, hb1, hb2]; rfl)
        have hus : u < s := Nat.lt_trans hu hgs
        have hvs : v < s := Nat.lt_trans hv hgs
        have hfl : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s = u :=
          findFirstTrue_eq_unique _ s u hus htu fun w hw htw => huniql w hw u hus htw htu
        have hfr : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s = v :=
          findFirstTrue_eq_unique _ s v hvs htv fun w hw htw => huniqr w hw v hvs htw htv
        rw [hfl, hfr]; simp [BoolGateOp.valid, hu, hv]
      · dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb
      · dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb
    have henc : σ cVar = encodeBoolCircuit C := by
      have hlen_eq : (σ cVar).length = (encodeBoolCircuit C).length := by
        rw [encodeBoolCircuit_length, hCdim.1, hCdim.2]; exact hlen
      apply List.ext_getElem hlen_eq
      intro k hk1 hk2
      have hk_enc : k < s * stride := by rw [hlen] at hk1; exact hk1
      have hstr_pos : 0 < stride := by dsimp only [stride, circuitGateStride]; omega
      let g := k / stride
      let off := k % stride
      have hg : g < s := by rw [Nat.mul_comm] at hk_enc; exact Nat.div_lt_of_lt_mul hk_enc
      have hoff : off < stride := Nat.mod_lt k hstr_pos
      have hk_eq : k = g * stride + off := by
        rw [Nat.mul_comm g stride]; exact (Nat.div_add_mod k stride).symm
      have hgC : g < C.gates.length := hCdim.2 ▸ hg
      have hlk_enc : OracleCircuit.lookup (encodeBoolCircuit C) k =
          OracleCircuit.lookup (encodeBoolGateSlot n s (C.gates[g]'hgC)) off := by
        have hoff' : off < circuitGateStride C.varCount C.gates.length := by
          rw [hCdim.1, hCdim.2]; exact hoff
        conv_lhs => rw [hk_eq]
        have henc' := encodeBoolCircuit_lookup C hgC hoff'
        rw [hCdim.1, hCdim.2] at henc'
        exact henc'
      have hlk_w : OracleCircuit.lookup (σ cVar) k = let wc := σ cVar; wc[k]'hk1 := by
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hk1, Option.getD_some]
      have hlk_c : OracleCircuit.lookup (encodeBoolCircuit C) k =
          let ec := encodeBoolCircuit C; ec[k]'hk2 := by
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hk2, Option.getD_some]
      rw [← hlk_w, ← hlk_c, hlk_enc, hk_eq]
      obtain ⟨hnb, h1, h2, h3, h4⟩ := (hgate_iff g hg).mp (hgates g hg)
      have hget : C.gates[g]'hgC =
          (match OracleCircuit.lookup (σ cVar) (g * stride),
                 OracleCircuit.lookup (σ cVar) (g * stride + 1),
                 OracleCircuit.lookup (σ cVar) (g * stride + 2) with
          | false, false, false => .const0
          | false, false, true => .const1
          | false, true, false =>
              .input (findFirstTrue (fun i => OracleCircuit.lookup (σ cVar) (g * stride + 3 + i)) n)
          | false, true, true =>
              .not (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s)
          | true, false, false =>
              .and (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s)
                   (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s)
          | true, false, true =>
              .or (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s)
                  (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s)
          | _, _, _ => .const0) := by
        have hg_map : g < ((List.range s).map fun g =>
            match OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s),
                   OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 1),
                   OracleCircuit.lookup (σ cVar) (g * circuitGateStride n s + 2) with
            | false, false, false => BoolGateOp.const0
            | false, false, true => BoolGateOp.const1
            | false, true, false =>
                BoolGateOp.input (findFirstTrue (fun i => OracleCircuit.lookup (σ cVar)
                  (g * circuitGateStride n s + 3 + i)) n)
            | false, true, true =>
                BoolGateOp.not (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                  (g * circuitGateStride n s + 3 + n + d)) s)
            | true, false, false =>
                BoolGateOp.and (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + d)) s)
                  (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + s + d)) s)
            | true, false, true =>
                BoolGateOp.or (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + d)) s)
                  (findFirstTrue (fun d => OracleCircuit.lookup (σ cVar)
                    (g * circuitGateStride n s + 3 + n + s + d)) s)
            | _, _, _ => BoolGateOp.const0).length := by simp [hg]
        change (decodeBoolCircuit n s (σ cVar)).gates[g]'hg_map = _
        dsimp only [decodeBoolCircuit]
        rw [List.getElem_map, List.getElem_range]
      rw [hget]
      rcases (show off = 0 ∨ off = 1 ∨ off = 2 ∨
          (3 ≤ off ∧ off < 3 + n) ∨
          (3 + n ≤ off ∧ off < 3 + n + s) ∨
          (3 + n + s ≤ off ∧ off < 3 + n + 2 * s) by
            dsimp only [stride, circuitGateStride] at hoff; omega) with
        h0 | h1 | h2 | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
      · rw [h0]; simp only [Nat.add_zero]
        cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
          cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
          cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2) <;>
          try (dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb)
        all_goals rfl
      · rw [h1]
        cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
          cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
          cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2) <;>
          try (dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb)
        all_goals rfl
      · rw [h2]
        cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
          cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
          cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2) <;>
          try (dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb)
        all_goals rfl
      · let u := off - 3
        have hu : u < n := by omega
        have hoff_eq : off = 3 + u := by omega
        rw [hoff_eq, ← Nat.add_assoc]
        cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
          cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
          cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2) <;>
          try (dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb)
        · rw [lookup_encodeBoolGateSlot_in n s _ hu]
          exact (h1 (by rw [hb0, hb1, hb2]; rfl)).1 u hu
        · rw [lookup_encodeBoolGateSlot_in n s _ hu]
          exact (h1 (by rw [hb0, hb1, hb2]; rfl)).1 u hu
        · obtain ⟨⟨⟨u₀, hu₀, htu₀⟩, huniq⟩, _, _⟩ := h2 (by rw [hb0, hb1, hb2]; rfl)
          have hf : findFirstTrue (fun i => OracleCircuit.lookup (σ cVar) (g * stride + 3 + i)) n = u₀ :=
            findFirstTrue_eq_unique _ n u₀ hu₀ htu₀ fun v hv htv => huniq v hv u₀ hu₀ htv htu₀
          rw [hf, lookup_encodeBoolGateSlot_in n s _ hu]
          by_cases he : u = u₀
          · subst he; simp [htu₀]
          · have hff : OracleCircuit.lookup (σ cVar) (g * stride + 3 + u) = false := by
              cases hval : OracleCircuit.lookup (σ cVar) (g * stride + 3 + u)
              · rfl
              · exact absurd (huniq u hu u₀ hu₀ hval htu₀) he
            simp [he, hff]
        · rw [lookup_encodeBoolGateSlot_in n s _ hu]
          exact (h3 (by rw [hb0, hb1, hb2]; rfl)).1 u hu
        · rw [lookup_encodeBoolGateSlot_in n s _ hu]
          exact (h4 (by rw [hb0, hb1, hb2]; rfl)).1 u hu
        · rw [lookup_encodeBoolGateSlot_in n s _ hu]
          exact (h4 (by rw [hb0, hb1, hb2]; rfl)).1 u hu
      · let u := off - (3 + n)
        have hu : u < s := by omega
        have hoff_eq : off = 3 + n + u := by omega
        rw [hoff_eq, ← Nat.add_assoc, ← Nat.add_assoc]
        cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
          cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
          cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2) <;>
          try (dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb)
        · rw [lookup_encodeBoolGateSlot_left n s _ hu]
          exact (h1 (by rw [hb0, hb1, hb2]; rfl)).2.1 u hu
        · rw [lookup_encodeBoolGateSlot_left n s _ hu]
          exact (h1 (by rw [hb0, hb1, hb2]; rfl)).2.1 u hu
        · rw [lookup_encodeBoolGateSlot_left n s _ hu]
          exact (h2 (by rw [hb0, hb1, hb2]; rfl)).2.1 u hu
        · obtain ⟨⟨u₀, hu₀, htu₀⟩, huniq⟩ := (h3 (by rw [hb0, hb1, hb2]; rfl)).2.1
          have hus : u₀ < s := Nat.lt_trans hu₀ hg
          have hf : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s = u₀ :=
            findFirstTrue_eq_unique _ s u₀ hus htu₀ fun v hv htv => huniq v hv u₀ hus htv htu₀
          rw [hf, lookup_encodeBoolGateSlot_left n s _ hu]
          by_cases he : u = u₀
          · subst he; simp [htu₀]
          · have hff : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = false := by
              cases hval : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u)
              · rfl
              · exact absurd (huniq u hu u₀ hus hval htu₀) he
            simp [he, hff]
        · obtain ⟨_, ⟨⟨u₀, hu₀, htu₀⟩, huniq⟩, _⟩ := h4 (by rw [hb0, hb1, hb2]; rfl)
          have hus : u₀ < s := Nat.lt_trans hu₀ hg
          have hf : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s = u₀ :=
            findFirstTrue_eq_unique _ s u₀ hus htu₀ fun v hv htv => huniq v hv u₀ hus htv htu₀
          rw [hf, lookup_encodeBoolGateSlot_left n s _ hu]
          by_cases he : u = u₀
          · subst he; simp [htu₀]
          · have hff : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = false := by
              cases hval : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u)
              · rfl
              · exact absurd (huniq u hu u₀ hus hval htu₀) he
            simp [he, hff]
        · obtain ⟨_, ⟨⟨u₀, hu₀, htu₀⟩, huniq⟩, _⟩ := h4 (by rw [hb0, hb1, hb2]; rfl)
          have hus : u₀ < s := Nat.lt_trans hu₀ hg
          have hf : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + d)) s = u₀ :=
            findFirstTrue_eq_unique _ s u₀ hus htu₀ fun v hv htv => huniq v hv u₀ hus htv htu₀
          rw [hf, lookup_encodeBoolGateSlot_left n s _ hu]
          by_cases he : u = u₀
          · subst he; simp [htu₀]
          · have hff : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u) = false := by
              cases hval : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + u)
              · rfl
              · exact absurd (huniq u hu u₀ hus hval htu₀) he
            simp [he, hff]
      · let u := off - (3 + n + s)
        have hu : u < s := by omega
        have hoff_eq : off = 3 + n + s + u := by omega
        rw [hoff_eq, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
        cases hb0 : OracleCircuit.lookup (σ cVar) (g * stride) <;>
          cases hb1 : OracleCircuit.lookup (σ cVar) (g * stride + 1) <;>
          cases hb2 : OracleCircuit.lookup (σ cVar) (g * stride + 2) <;>
          try (dsimp only [stride, n, s] at hnb; rw [hb0, hb1] at hnb; cases hnb)
        · rw [lookup_encodeBoolGateSlot_right n s _ hu]
          exact (h1 (by rw [hb0, hb1, hb2]; rfl)).2.2 u hu
        · rw [lookup_encodeBoolGateSlot_right n s _ hu]
          exact (h1 (by rw [hb0, hb1, hb2]; rfl)).2.2 u hu
        · rw [lookup_encodeBoolGateSlot_right n s _ hu]
          exact (h2 (by rw [hb0, hb1, hb2]; rfl)).2.2 u hu
        · rw [lookup_encodeBoolGateSlot_right n s _ hu]
          exact (h3 (by rw [hb0, hb1, hb2]; rfl)).2.2 u hu
        · obtain ⟨_, _, ⟨⟨u₀, hu₀, htu₀⟩, huniq⟩⟩ := h4 (by rw [hb0, hb1, hb2]; rfl)
          have hus : u₀ < s := Nat.lt_trans hu₀ hg
          have hf : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s = u₀ :=
            findFirstTrue_eq_unique _ s u₀ hus htu₀ fun v hv htv => huniq v hv u₀ hus htv htu₀
          rw [hf, lookup_encodeBoolGateSlot_right n s _ hu]
          by_cases he : u = u₀
          · subst he; simp [htu₀]
          · have hff : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = false := by
              cases hval : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u)
              · rfl
              · exact absurd (huniq u hu u₀ hus hval htu₀) he
            simp [he, hff]
        · obtain ⟨_, _, ⟨⟨u₀, hu₀, htu₀⟩, huniq⟩⟩ := h4 (by rw [hb0, hb1, hb2]; rfl)
          have hus : u₀ < s := Nat.lt_trans hu₀ hg
          have hf : findFirstTrue (fun d => OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + d)) s = u₀ :=
            findFirstTrue_eq_unique _ s u₀ hus htu₀ fun v hv htv => huniq v hv u₀ hus htv htu₀
          rw [hf, lookup_encodeBoolGateSlot_right n s _ hu]
          by_cases he : u = u₀
          · subst he; simp [htu₀]
          · have hff : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u) = false := by
              cases hval : OracleCircuit.lookup (σ cVar) (g * stride + 3 + n + s + u)
              · rfl
              · exact absurd (huniq u hu u₀ hus hval htu₀) he
            simp [he, hff]
    exact ⟨C, hCwf, hCdim.1, hCdim.2, henc⟩
  · rintro ⟨C, hCwf, hvc, hsz, hσ⟩
    dsimp only [circuitWellFormedForm]
    rw [satSigmaB0_and, satSigmaB0_and]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [satSigmaB0]
      apply decide_eq_true
      change (σ cVar).length = NumTerm.eval ρ σ (circuitEncLenTerm nTerm sTerm)
      rw [hσ, encodeBoolCircuit_length, hvc, hsz, circuitEncLenTerm_eval]
    · dsimp only [satSigmaB0]
      apply decide_eq_true
      exact hsz ▸ hCwf.1
    rw [satSigmaB0_bAll]
    intro g hg
    dsimp only [NumTerm.eval] at hg
    have hgC : g < C.gates.length := hsz ▸ hg
    have hval := hCwf.2 ⟨g, hgC⟩
    have hstr : 3 ≤ stride := by dsimp only [stride, circuitGateStride]; omega
    have hlk : ∀ off < stride,
        OracleCircuit.lookup (σ cVar) (g * stride + off) =
          OracleCircuit.lookup (encodeBoolGateSlot n s (C.gates[g]'hgC)) off := fun off hoff => by
      have hoff' : off < circuitGateStride C.varCount C.gates.length := by
        dsimp only [stride, n, s] at hoff; rw [hvc, hsz]; exact hoff
      dsimp only [stride, n, s]
      rw [hσ, ← hvc, ← hsz]
      exact encodeBoolCircuit_lookup C hgC hoff'
    refine (hgate_iff g hg).mpr ?_
    have hop := lookup_encodeBoolGateSlot_opBits n s (C.gates[g]'hgC)
    have hlk0 := hlk 0 (by omega)
    rw [Nat.add_zero] at hlk0
    rw [hlk0, hlk 1 (by omega), hlk 2 (by omega)]
    cases hgate : C.gates[g]'hgC with
    | const0 =>
        rw [hgate] at hop
        have h0 : OracleCircuit.lookup (encodeBoolGateSlot n s .const0) 0 = false :=
          congrArg Prod.fst hop
        have h1 : OracleCircuit.lookup (encodeBoolGateSlot n s .const0) 1 = false :=
          congrArg (fun t => t.2.1) hop
        have h2 : OracleCircuit.lookup (encodeBoolGateSlot n s .const0) 2 = false :=
          congrArg (fun t => t.2.2) hop
        simp [h0, h1, h2]
        refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · rw [show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate]
        · rw [show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hu, hgate]
        · rw [show g * stride + 3 + n + s + u = g * stride + (3 + n + s + u) by omega,
            hlk (3 + n + s + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hu, hgate]
    | const1 =>
        rw [hgate] at hop
        have h0 : OracleCircuit.lookup (encodeBoolGateSlot n s .const1) 0 = false :=
          congrArg Prod.fst hop
        have h1 : OracleCircuit.lookup (encodeBoolGateSlot n s .const1) 1 = false :=
          congrArg (fun t => t.2.1) hop
        have h2 : OracleCircuit.lookup (encodeBoolGateSlot n s .const1) 2 = true :=
          congrArg (fun t => t.2.2) hop
        simp [h0, h1, h2]
        refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · rw [show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate]
        · rw [show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hu, hgate]
        · rw [show g * stride + 3 + n + s + u = g * stride + (3 + n + s + u) by omega,
            hlk (3 + n + s + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hu, hgate]
    | input idx =>
        rw [hgate] at hval hop
        have hidx : idx < n := by dsimp only [n]; rw [← hvc]; exact of_decide_eq_true hval
        have h0 : OracleCircuit.lookup (encodeBoolGateSlot n s (.input idx)) 0 = false :=
          congrArg Prod.fst hop
        have h1 : OracleCircuit.lookup (encodeBoolGateSlot n s (.input idx)) 1 = true :=
          congrArg (fun t => t.2.1) hop
        have h2 : OracleCircuit.lookup (encodeBoolGateSlot n s (.input idx)) 2 = false :=
          congrArg (fun t => t.2.2) hop
        simp [h0, h1, h2]
        refine ⟨⟨⟨idx, hidx, ?_⟩, fun u hu v hv htu htv => ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
        · rw [show g * stride + 3 + idx = g * stride + (3 + idx) by omega,
            hlk (3 + idx) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hidx, hgate]; simp
        · rw [show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate] at htu
          rw [show g * stride + 3 + v = g * stride + (3 + v) by omega,
            hlk (3 + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hv, hgate] at htv
          rw [of_decide_eq_true htu, of_decide_eq_true htv]
        · rw [show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hu, hgate]
        · rw [show g * stride + 3 + n + s + u = g * stride + (3 + n + s + u) by omega,
            hlk (3 + n + s + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hu, hgate]
    | not d =>
        rw [hgate] at hval hop
        have hd : d < g := of_decide_eq_true hval
        have hds : d < s := Nat.lt_trans hd hg
        have h0 : OracleCircuit.lookup (encodeBoolGateSlot n s (.not d)) 0 = false :=
          congrArg Prod.fst hop
        have h1 : OracleCircuit.lookup (encodeBoolGateSlot n s (.not d)) 1 = true :=
          congrArg (fun t => t.2.1) hop
        have h2 : OracleCircuit.lookup (encodeBoolGateSlot n s (.not d)) 2 = true :=
          congrArg (fun t => t.2.2) hop
        simp [h0, h1, h2]
        refine ⟨fun u hu => ?_, ⟨⟨d, hd, ?_⟩, fun u hu v hv htu htv => ?_⟩, fun u hu => ?_⟩
        · rw [show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate]
        · rw [show g * stride + 3 + n + d = g * stride + (3 + n + d) by omega,
            hlk (3 + n + d) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hds, hgate]; simp
        · rw [show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hu, hgate] at htu
          rw [show g * stride + 3 + n + v = g * stride + (3 + n + v) by omega,
            hlk (3 + n + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hv, hgate] at htv
          rw [of_decide_eq_true htu, of_decide_eq_true htv]
        · rw [show g * stride + 3 + n + s + u = g * stride + (3 + n + s + u) by omega,
            hlk (3 + n + s + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hu, hgate]
    | and d₁ d₂ =>
        rw [hgate] at hval hop
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        have hd1 : d₁ < g := hval.1; have hd2 : d₂ < g := hval.2
        have hd1s : d₁ < s := Nat.lt_trans hd1 hg; have hd2s : d₂ < s := Nat.lt_trans hd2 hg
        have h0 : OracleCircuit.lookup (encodeBoolGateSlot n s (.and d₁ d₂)) 0 = true :=
          congrArg Prod.fst hop
        have h1 : OracleCircuit.lookup (encodeBoolGateSlot n s (.and d₁ d₂)) 1 = false :=
          congrArg (fun t => t.2.1) hop
        have h2 : OracleCircuit.lookup (encodeBoolGateSlot n s (.and d₁ d₂)) 2 = false :=
          congrArg (fun t => t.2.2) hop
        simp [h0, h1, h2]
        refine ⟨fun u hu => ?_, ⟨⟨d₁, hd1, ?_⟩, fun u hu v hv htu htv => ?_⟩,
          ⟨⟨d₂, hd2, ?_⟩, fun u hu v hv htu htv => ?_⟩⟩
        · rw [show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate]
        · rw [show g * stride + 3 + n + d₁ = g * stride + (3 + n + d₁) by omega,
            hlk (3 + n + d₁) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hd1s, hgate]; simp
        · rw [show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hu, hgate] at htu
          rw [show g * stride + 3 + n + v = g * stride + (3 + n + v) by omega,
            hlk (3 + n + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hv, hgate] at htv
          rw [of_decide_eq_true htu, of_decide_eq_true htv]
        · rw [show g * stride + 3 + n + s + d₂ = g * stride + (3 + n + s + d₂) by omega,
            hlk (3 + n + s + d₂) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hd2s, hgate]; simp
        · rw [show g * stride + 3 + n + s + u = g * stride + (3 + n + s + u) by omega,
            hlk (3 + n + s + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hu, hgate] at htu
          rw [show g * stride + 3 + n + s + v = g * stride + (3 + n + s + v) by omega,
            hlk (3 + n + s + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hv, hgate] at htv
          rw [of_decide_eq_true htu, of_decide_eq_true htv]
    | or d₁ d₂ =>
        rw [hgate] at hval hop
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        have hd1 : d₁ < g := hval.1; have hd2 : d₂ < g := hval.2
        have hd1s : d₁ < s := Nat.lt_trans hd1 hg; have hd2s : d₂ < s := Nat.lt_trans hd2 hg
        have h0 : OracleCircuit.lookup (encodeBoolGateSlot n s (.or d₁ d₂)) 0 = true :=
          congrArg Prod.fst hop
        have h1 : OracleCircuit.lookup (encodeBoolGateSlot n s (.or d₁ d₂)) 1 = false :=
          congrArg (fun t => t.2.1) hop
        have h2 : OracleCircuit.lookup (encodeBoolGateSlot n s (.or d₁ d₂)) 2 = true :=
          congrArg (fun t => t.2.2) hop
        simp [h0, h1, h2]
        refine ⟨fun u hu => ?_, ⟨⟨d₁, hd1, ?_⟩, fun u hu v hv htu htv => ?_⟩,
          ⟨⟨d₂, hd2, ?_⟩, fun u hu v hv htu htv => ?_⟩⟩
        · rw [show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate]
        · rw [show g * stride + 3 + n + d₁ = g * stride + (3 + n + d₁) by omega,
            hlk (3 + n + d₁) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hd1s, hgate]; simp
        · rw [show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hu, hgate] at htu
          rw [show g * stride + 3 + n + v = g * stride + (3 + n + v) by omega,
            hlk (3 + n + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hv, hgate] at htv
          rw [of_decide_eq_true htu, of_decide_eq_true htv]
        · rw [show g * stride + 3 + n + s + d₂ = g * stride + (3 + n + s + d₂) by omega,
            hlk (3 + n + s + d₂) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hd2s, hgate]; simp
        · rw [show g * stride + 3 + n + s + u = g * stride + (3 + n + s + u) by omega,
            hlk (3 + n + s + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hu, hgate] at htu
          rw [show g * stride + 3 + n + s + v = g * stride + (3 + n + s + v) by omega,
            hlk (3 + n + s + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_right n s _ hv, hgate] at htv
          rw [of_decide_eq_true htu, of_decide_eq_true htv]

/-- Completeness of `circuitWellFormedForm`: every well-formed `BoolCircuitDAG` encoded via
`encodeBoolCircuit` satisfies `circuitWellFormedForm`. -/
theorem sat_circuitWellFormedForm_of_encode {cVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (C : BoolCircuitDAG)
    (hC : C.WellFormed) (hvc : C.varCount = nTerm.eval ρ σ)
    (hsz : C.gates.length = sTerm.eval ρ σ) (hσ : σ cVar = encodeBoolCircuit C) :
    satSigmaB0 ρ σ (circuitWellFormedForm cVar nTerm sTerm vBase) = true :=
  (sat_circuitWellFormedForm_iff hn hs ρ σ).mpr ⟨C, hC, hvc, hsz, hσ⟩

/-- Exact semantic characterization of `validEvalTraceForm`: for any well-formed encoded circuit `C`
and input `x`, a string `w` satisfies `validEvalTraceForm` iff `w = C.evalTrace x`. -/
theorem sat_validEvalTraceForm_iff {cVar xVar wVar vBase : Nat} {nTerm sTerm : NumTerm}
    (hn : nTerm.maxVar < vBase) (hs : sTerm.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word) (C : BoolCircuitDAG) (hC : C.WellFormed)
    (hvc : C.varCount = nTerm.eval ρ σ) (hsz : C.gates.length = sTerm.eval ρ σ)
    (hc : σ cVar = encodeBoolCircuit C) :
    satSigmaB0 ρ σ (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase) = true ↔
      σ wVar = C.evalTrace (σ xVar) := by
  let n := nTerm.eval ρ σ
  let s := sTerm.eval ρ σ
  let stride := circuitGateStride n s
  have hbd : ∀ (g : Nat) (t : NumTerm), t.maxVar < vBase →
      t.eval (updateEnv ρ vBase g) σ = t.eval ρ σ := fun g t ht =>
    evalLen_update_above t ρ _ vBase g ht
  have hgate_step : ∀ (g : Nat) (hg : g < s),
      (satSigmaB0 (updateEnv ρ vBase g) σ
        (let gT := NumTerm.var vBase
         let b0 := gateBitForm cVar nTerm sTerm gT .zero
         let b1 := gateBitForm cVar nTerm sTerm gT .one
         let b2 := gateBitForm cVar nTerm sTerm gT (numConst 2)
         let tag000 := SigmaB0Form.and (.neg b0) (.and (.neg b1) (.neg b2))
         let tag001 := SigmaB0Form.and (.neg b0) (.and (.neg b1) b2)
         let tag010 := SigmaB0Form.and (.neg b0) (.and b1 (.neg b2))
         let tag011 := SigmaB0Form.and (.neg b0) (.and b1 b2)
         let tag100 := SigmaB0Form.and b0 (.and (.neg b1) (.neg b2))
         let tag101 := SigmaB0Form.and b0 (.and (.neg b1) b2)
         let wg := SigmaB0Form.mem gT wVar
         let wu := SigmaB0Form.mem (.var (vBase + 1)) wVar
         let wv := SigmaB0Form.mem (.var (vBase + 2)) wVar
         let xu := SigmaB0Form.mem (.var (vBase + 1)) xVar
         .and (.imp tag000 (.neg wg))
           (.and (.imp tag001 wg)
             (.and (.imp tag010 (.bAll (vBase + 1) nTerm
                 (.imp (inSelForm cVar nTerm sTerm gT (.var (vBase + 1))) (wg.iff xu))))
               (.and (.imp tag011 (.bAll (vBase + 1) gT
                   (.imp (leftSelForm cVar nTerm sTerm gT (.var (vBase + 1))) (wg.iff (.neg wu)))))
                 (.and (.imp tag100 (.bAll (vBase + 1) gT (.bAll (vBase + 2) gT
                     (.imp (.and (leftSelForm cVar nTerm sTerm gT (.var (vBase + 1)))
                                 (rightSelForm cVar nTerm sTerm gT (.var (vBase + 2))))
                       (wg.iff (.and wu wv))))))
                   (.imp tag101 (.bAll (vBase + 1) gT (.bAll (vBase + 2) gT
                     (.imp (.and (leftSelForm cVar nTerm sTerm gT (.var (vBase + 1)))
                                 (rightSelForm cVar nTerm sTerm gT (.var (vBase + 2))))
                       (wg.iff (.or wu wv))))))))))) = true ↔
       OracleCircuit.lookup (σ wVar) g = (C.gates[g]'(hsz ▸ hg)).eval (σ xVar) (σ wVar)) := by
    intro g hg
    have hgC : g < C.gates.length := hsz ▸ hg
    have hval := hC.2 ⟨g, hgC⟩
    have hstr : 3 ≤ stride := by dsimp only [stride, circuitGateStride]; omega
    have hlk : ∀ off < stride,
        OracleCircuit.lookup (σ cVar) (g * stride + off) =
          OracleCircuit.lookup (encodeBoolGateSlot n s (C.gates[g]'hgC)) off := fun off hoff => by
      have hoff' : off < circuitGateStride C.varCount C.gates.length := by
        dsimp only [stride, n, s] at hoff; rw [hvc, hsz]; exact hoff
      dsimp only [stride, n, s]
      rw [hc, ← hvc, ← hsz]
      exact encodeBoolCircuit_lookup C hgC hoff'
    have hb0 : satSigmaB0 (updateEnv ρ vBase g) σ
        (gateBitForm cVar nTerm sTerm (.var vBase) .zero) =
        OracleCircuit.lookup (σ cVar) (g * stride + 0) :=
      gateBitForm_eval_zero (cVar := cVar) hn hs ρ σ g
    have hb1 : satSigmaB0 (updateEnv ρ vBase g) σ
        (gateBitForm cVar nTerm sTerm (.var vBase) .one) =
        OracleCircuit.lookup (σ cVar) (g * stride + 1) :=
      gateBitForm_eval_one (cVar := cVar) hn hs ρ σ g
    have hb2 : satSigmaB0 (updateEnv ρ vBase g) σ
        (gateBitForm cVar nTerm sTerm (.var vBase) (numConst 2)) =
        OracleCircuit.lookup (σ cVar) (g * stride + 2) :=
      gateBitForm_eval_const (cVar := cVar) hn hs ρ σ g 2
    have hop := lookup_encodeBoolGateSlot_opBits n s (C.gates[g]'hgC)
    have hb0_eq := congrArg Prod.fst hop
    have hb1_eq := congrArg (fun t => t.2.1) hop
    have hb2_eq := congrArg (fun t => t.2.2) hop
    have hev_g1 : NumTerm.eval (updateEnv ρ vBase g) σ (.var vBase) = g := by
      dsimp only [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_same ρ vBase g
    have hev_g2 : ∀ u, NumTerm.eval (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ (.var vBase) = g :=
      fun u => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (show vBase ≠ vBase + 1 by omega), updateEnv_same]
    have hev_u2 : ∀ u, NumTerm.eval (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) σ (.var (vBase + 1)) = u :=
      fun u => by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_same _ _ u
    have hev_g3 : ∀ u v, NumTerm.eval
        (updateEnv (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (vBase + 2) v) σ (.var vBase) = g :=
      fun u v => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (show vBase ≠ vBase + 2 by omega),
          updateEnv_ne _ _ (show vBase ≠ vBase + 1 by omega), updateEnv_same]
    have hev_u3 : ∀ u v, NumTerm.eval
        (updateEnv (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (vBase + 2) v) σ (.var (vBase + 1)) = u :=
      fun u v => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (show vBase + 1 ≠ vBase + 2 by omega), updateEnv_same]
    have hev_v3 : ∀ u v, NumTerm.eval
        (updateEnv (updateEnv (updateEnv ρ vBase g) (vBase + 1) u) (vBase + 2) v) σ (.var (vBase + 2)) = v :=
      fun u v => by dsimp only [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_same _ _ v
    simp only [satSigmaB0, satSigmaB0_imp, satSigmaB0_iff, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.mem_range, hb0, hb1, hb2,
      hlk 0 (by omega), hlk 1 (by omega), hlk 2 (by omega), hbd g nTerm hn]
    cases hgate : C.gates[g]'hgC with
    | const0 =>
        rw [hgate] at hb0_eq hb1_eq hb2_eq
        dsimp only at hb0_eq hb1_eq hb2_eq
        rw [hev_g1]
        simp [hb0_eq, hb1_eq, hb2_eq, BoolGateOp.eval]
    | const1 =>
        rw [hgate] at hb0_eq hb1_eq hb2_eq
        dsimp only at hb0_eq hb1_eq hb2_eq
        rw [hev_g1]
        simp [hb0_eq, hb1_eq, hb2_eq, BoolGateOp.eval]
    | input idx =>
        rw [hgate] at hval hb0_eq hb1_eq hb2_eq
        dsimp only at hb0_eq hb1_eq hb2_eq
        have hidx : idx < n := by dsimp only [n]; rw [← hvc]; exact of_decide_eq_true hval
        simp [hb0_eq, hb1_eq, hb2_eq, BoolGateOp.eval]
        constructor
        · intro h
          have hi := h idx hidx
          rw [(selForm_eval1 hn hs ρ σ g idx).1,
            show g * stride + 3 + idx = g * stride + (3 + idx) by omega,
            hlk (3 + idx) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hidx, hgate, hev_g2, hev_u2] at hi
          simp at hi
          exact hi
        · intro heq u hu
          rw [(selForm_eval1 hn hs ρ σ g u).1,
            show g * stride + 3 + u = g * stride + (3 + u) by omega,
            hlk (3 + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_in n s _ hu, hgate, hev_g2, hev_u2]
          by_cases he : u = idx
          · subst he; simp [heq]
          · simp [he]
    | not d =>
        rw [hgate] at hval hb0_eq hb1_eq hb2_eq
        dsimp only at hb0_eq hb1_eq hb2_eq
        have hd : d < g := of_decide_eq_true hval
        have hds : d < s := Nat.lt_trans hd hg
        simp [hb0_eq, hb1_eq, hb2_eq, BoolGateOp.eval]
        rw [hev_g1]
        constructor
        · intro h
          have hi := h d hd
          rw [(selForm_eval1 hn hs ρ σ g d).2.1,
            show g * stride + 3 + n + d = g * stride + (3 + n + d) by omega,
            hlk (3 + n + d) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hds, hgate, hev_g2, hev_u2] at hi
          simp at hi
          exact hi
        · intro heq u hu
          have hus : u < s := Nat.lt_trans hu hg
          rw [(selForm_eval1 hn hs ρ σ g u).2.1,
            show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hus, hgate, hev_g2, hev_u2]
          by_cases he : u = d
          · subst he; simp [heq]
          · simp [he]
    | and d₁ d₂ =>
        rw [hgate] at hval hb0_eq hb1_eq hb2_eq
        dsimp only at hb0_eq hb1_eq hb2_eq
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        have hd1 : d₁ < g := hval.1; have hd2 : d₂ < g := hval.2
        have hd1s : d₁ < s := Nat.lt_trans hd1 hg; have hd2s : d₂ < s := Nat.lt_trans hd2 hg
        simp [hb0_eq, hb1_eq, hb2_eq, BoolGateOp.eval]
        simp only [hev_g1, hev_g2]
        constructor
        · intro h
          have hi := h d₁ hd1 d₂ hd2
          have h2 := selForm_eval2 (cVar := cVar) hn hs ρ σ g d₁ d₂
          rw [h2.2.1.1, h2.2.2.2,
            show g * stride + 3 + n + d₁ = g * stride + (3 + n + d₁) by omega,
            show g * stride + 3 + n + s + d₂ = g * stride + (3 + n + s + d₂) by omega,
            hlk (3 + n + d₁) (by dsimp only [stride, circuitGateStride]; omega),
            hlk (3 + n + s + d₂) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hd1s,
            lookup_encodeBoolGateSlot_right n s _ hd2s, hgate, hev_g3, hev_u3, hev_v3] at hi
          simp at hi
          exact hi
        · intro heq u hu v hv
          have hus : u < s := Nat.lt_trans hu hg; have hvs : v < s := Nat.lt_trans hv hg
          have h2 := selForm_eval2 (cVar := cVar) hn hs ρ σ g u v
          rw [h2.2.1.1, h2.2.2.2,
            show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            show g * stride + 3 + n + s + v = g * stride + (3 + n + s + v) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            hlk (3 + n + s + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hus,
            lookup_encodeBoolGateSlot_right n s _ hvs, hgate, hev_g3, hev_u3, hev_v3]
          by_cases he : u = d₁ ∧ v = d₂
          · rcases he with ⟨rfl, rfl⟩; simp [heq]
          · by_cases h1 : u = d₁
            · subst h1; simp [show v ≠ d₂ from fun hv => he ⟨rfl, hv⟩]
            · simp [h1]
    | or d₁ d₂ =>
        rw [hgate] at hval hb0_eq hb1_eq hb2_eq
        dsimp only at hb0_eq hb1_eq hb2_eq
        simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
        have hd1 : d₁ < g := hval.1; have hd2 : d₂ < g := hval.2
        have hd1s : d₁ < s := Nat.lt_trans hd1 hg; have hd2s : d₂ < s := Nat.lt_trans hd2 hg
        simp [hb0_eq, hb1_eq, hb2_eq, BoolGateOp.eval]
        simp only [hev_g1, hev_g2]
        constructor
        · intro h
          have hi := h d₁ hd1 d₂ hd2
          have h2 := selForm_eval2 (cVar := cVar) hn hs ρ σ g d₁ d₂
          rw [h2.2.1.1, h2.2.2.2,
            show g * stride + 3 + n + d₁ = g * stride + (3 + n + d₁) by omega,
            show g * stride + 3 + n + s + d₂ = g * stride + (3 + n + s + d₂) by omega,
            hlk (3 + n + d₁) (by dsimp only [stride, circuitGateStride]; omega),
            hlk (3 + n + s + d₂) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hd1s,
            lookup_encodeBoolGateSlot_right n s _ hd2s, hgate, hev_g3, hev_u3, hev_v3] at hi
          simp at hi
          exact hi
        · intro heq u hu v hv
          have hus : u < s := Nat.lt_trans hu hg; have hvs : v < s := Nat.lt_trans hv hg
          have h2 := selForm_eval2 (cVar := cVar) hn hs ρ σ g u v
          rw [h2.2.1.1, h2.2.2.2,
            show g * stride + 3 + n + u = g * stride + (3 + n + u) by omega,
            show g * stride + 3 + n + s + v = g * stride + (3 + n + s + v) by omega,
            hlk (3 + n + u) (by dsimp only [stride, circuitGateStride]; omega),
            hlk (3 + n + s + v) (by dsimp only [stride, circuitGateStride]; omega),
            lookup_encodeBoolGateSlot_left n s _ hus,
            lookup_encodeBoolGateSlot_right n s _ hvs, hgate, hev_g3, hev_u3, hev_v3]
          by_cases he : u = d₁ ∧ v = d₂
          · rcases he with ⟨rfl, rfl⟩; simp [heq]
          · by_cases h1 : u = d₁
            · subst h1; simp [show v ≠ d₂ from fun hv => he ⟨rfl, hv⟩]
            · simp [h1]
  constructor
  · intro hsat
    dsimp only [validEvalTraceForm] at hsat
    rw [satSigmaB0_and] at hsat
    rcases hsat with ⟨hwlen, hgates⟩
    dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hwlen
    replace hwlen := of_decide_eq_true hwlen
    rw [satSigmaB0_bAll] at hgates
    dsimp only [NumTerm.eval] at hgates
    have hpt : ∀ g : Nat, g < s →
        OracleCircuit.lookup (σ wVar) g = OracleCircuit.lookup (C.evalTrace (σ xVar)) g := by
      intro g
      induction g using Nat.strong_induction_on with
      | h g ih =>
          intro hg
          have hgC : g < C.gates.length := hsz ▸ hg
          have hstep := (hgate_step g hg).mp (hgates g hg)
          rw [hstep, C.evalTrace_gate_eq hC (σ xVar) g hgC]
          have hval := hC.2 ⟨g, hgC⟩
          cases hgate : C.gates[g]'hgC with
          | const0 | const1 | input _ => rfl
          | not d =>
              rw [hgate] at hval
              have hd : d < g := of_decide_eq_true hval
              simp only [BoolGateOp.eval, ih d hd (Nat.lt_trans hd hg)]
          | and d₁ d₂ =>
              rw [hgate] at hval
              simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
              simp only [BoolGateOp.eval, ih d₁ hval.1 (Nat.lt_trans hval.1 hg),
                ih d₂ hval.2 (Nat.lt_trans hval.2 hg)]
          | or d₁ d₂ =>
              rw [hgate] at hval
              simp only [BoolGateOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
              simp only [BoolGateOp.eval, ih d₁ hval.1 (Nat.lt_trans hval.1 hg),
                ih d₂ hval.2 (Nat.lt_trans hval.2 hg)]
    apply List.ext_getElem (by rw [hwlen, C.evalTrace_length, hsz]; rfl)
    intro g hg1 hg2
    have hgs : g < s := by rw [hwlen] at hg1; exact hg1
    have hlk1 : OracleCircuit.lookup (σ wVar) g = let ww := σ wVar; ww[g]'hg1 := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hg1, Option.getD_some]
    have hlk2 : OracleCircuit.lookup (C.evalTrace (σ xVar)) g =
        let wt := C.evalTrace (σ xVar); wt[g]'hg2 := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hg2, Option.getD_some]
    rw [← hlk1, ← hlk2]
    exact hpt g hgs
  · intro heq
    dsimp only [validEvalTraceForm]
    rw [satSigmaB0_and, satSigmaB0_bAll]
    refine ⟨?_, ?_⟩
    · dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
      exact decide_eq_true (by rw [heq, C.evalTrace_length, hsz]; rfl)
    · intro g hg
      dsimp only [NumTerm.eval] at hg
      rw [hgate_step g hg, heq]
      exact C.evalTrace_gate_eq hC (σ xVar) g (hsz ▸ hg)

/-! ## Section 4: Explicit & Truth-Table Circuit Lower-Bound Sentences in `SOForm` -/

/-- Explicit / succinct universal-existential circuit lower-bound sentence `CircuitLBForm`:
`∀ C` (of encoded length `circuitEncLen nTerm sTerm`), if `WellFormed(C)`, then `∃ X` (of length
`nTerm`), `∀ W` (of length `sTerm`), `ValidEval(C, X, W) → W[sTerm - 1] ≠ fBit(X)`. -/
def circuitLBForm (cVar xVar wVar : Nat) (nTerm sTerm : NumTerm) (fBit : SigmaB0Form) : SOForm :=
  let vBase := max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1
  .bAllStr cVar (circuitEncLenTerm nTerm sTerm)
    (.imp (.s0 (circuitWellFormedForm cVar nTerm sTerm vBase))
      (.bExStr xVar nTerm
        (.bAllStr wVar sTerm
          (.imp (.s0 (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase))
            (.s0 (.neg (.iff (outputBitForm wVar sTerm vBase) fBit)))))))

/-- Witnessed `Σ^B_1`-matrix circuit lower-bound sentence (`LB₂` in Pich 2015):
`∀ C` (`WellFormed(C)`), `∃ X` (`|X| = nTerm`), `∃ W` (`|W| = sTerm`),
`ValidEval(C, X, W) ∧ W[sTerm - 1] ≠ fBit(X)`. -/
def circuitLBWitnessedForm (cVar xVar wVar : Nat) (nTerm sTerm : NumTerm) (fBit : SigmaB0Form) :
    SOForm :=
  let vBase := max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1
  .bAllStr cVar (circuitEncLenTerm nTerm sTerm)
    (.imp (.s0 (circuitWellFormedForm cVar nTerm sTerm vBase))
      (.bExStr xVar nTerm
        (.bExStr wVar sTerm
          (.s0 (.and (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase)
            (.neg (.iff (outputBitForm wVar sTerm vBase) fBit)))))))

/-- Exact standard-model equivalence for `circuitLBForm`: `SOSat` holds iff no well-formed
`BoolCircuitDAG` of `varCount = n` and `size ≤ s` computes `f` on all `n`-bit inputs. -/
theorem eval_circuitLBForm_iff {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar)
    (hxw : xVar ≠ wVar) {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (ρ : Nat → Nat) (σ : Nat → Word) (hs_pos : 1 ≤ sTerm.eval ρ σ)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (hf_eval : ∀ x : Word, x.length = nTerm.eval ρ σ →
      satSigmaB0 ρ (updateEnv σ xVar x) fBit = f x) :
    SOSat ρ σ (circuitLBForm cVar xVar wVar nTerm sTerm fBit) ↔
      ¬ ∃ C : BoolCircuitDAG, C.WellFormed ∧ C.varCount = nTerm.eval ρ σ ∧
        C.gates.length ≤ sTerm.eval ρ σ ∧
        ∀ x : Word, x.length = nTerm.eval ρ σ → C.eval x = f x := by
  let n := nTerm.eval ρ σ
  let s := sTerm.eval ρ σ
  let vBase := max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1
  have hnB : nTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hsB : sTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hnc : ∀ wC, nTerm.eval ρ (updateEnv σ cVar wC) = n := fun wC =>
    numTerm_eval_updateStr_unused_here cVar wC ρ σ nTerm hc_n
  have hsc : ∀ wC, sTerm.eval ρ (updateEnv σ cVar wC) = s := fun wC =>
    numTerm_eval_updateStr_unused_here cVar wC ρ σ sTerm hc_s
  have hsx : ∀ wC x, sTerm.eval ρ (updateEnv (updateEnv σ cVar wC) xVar x) = s := fun wC x => by
    rw [numTerm_eval_updateStr_unused_here xVar x ρ _ sTerm hx_s, hsc wC]
  have hf_env : ∀ wC x w, x.length = n →
      satSigmaB0 ρ (updateEnv (updateEnv (updateEnv σ cVar wC) xVar x) wVar w) fBit = f x := by
    intro wC x w hx
    rw [satSigmaB0_updateStr_unused wVar w _ fBit ρ hfw,
      updateEnv_swap_nat σ hcx wC x,
      satSigmaB0_updateStr_unused cVar wC _ fBit ρ hfc]
    exact hf_eval x hx
  constructor
  · rintro hsat ⟨C, hCwf, hCvc, hCsz, hCeval⟩
    let C' := C.padToSize s
    have hC'wf : C'.WellFormed := C.padToSize_wellFormed hCwf s
    have hC'vc : C'.varCount = n := hCvc
    have hC'sz : C'.gates.length = s := C.padToSize_length hCsz
    have hC'ev : ∀ x, x.length = n → C'.eval x = f x := fun x hx => by
      rw [C.padToSize_eval hCwf s x]; exact hCeval x hx
    let wC := encodeBoolCircuit C'
    have hwC_len : wC.length = (circuitEncLenTerm nTerm sTerm).eval ρ σ := by
      rw [encodeBoolCircuit_length, hC'vc, hC'sz, circuitEncLenTerm_eval]
    have hwf_sat : satSigmaB0 ρ (updateEnv σ cVar wC)
        (circuitWellFormedForm cVar nTerm sTerm vBase) = true :=
      (sat_circuitWellFormedForm_iff hnB hsB ρ (updateEnv σ cVar wC)).mpr
        ⟨C', hC'wf, hC'vc.trans (hnc wC).symm, hC'sz.trans (hsc wC).symm, updateEnv_same σ cVar wC⟩
    obtain ⟨x, hxlen, hx⟩ := hsat wC hwC_len hwf_sat
    have hxlen' : x.length = n := hxlen.trans (hnc wC)
    let w := C'.evalTrace x
    have hw_len : w.length = sTerm.eval ρ (updateEnv (updateEnv σ cVar wC) xVar x) := by
      rw [BoolCircuitDAG.evalTrace_length, hC'sz, hsx wC x]
    have hval_sat : satSigmaB0 ρ (updateEnv (updateEnv (updateEnv σ cVar wC) xVar x) wVar w)
        (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase) = true := by
      apply (sat_validEvalTraceForm_iff hnB hsB ρ _ C' hC'wf
        (hC'vc.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ nTerm hw_n,
            numTerm_eval_updateStr_unused_here xVar x ρ _ nTerm hx_n, hnc wC]))
        (hC'sz.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x]))
        (by rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx, updateEnv_same])).mpr
      rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same]
    have hdiff := hx w hw_len hval_sat
    dsimp only [SOSat] at hdiff
    simp only [satSigmaB0, satSigmaB0_iff, Bool.not_eq_true', beq_eq_false_iff_ne] at hdiff
    have hout : satSigmaB0 ρ (updateEnv (updateEnv (updateEnv σ cVar wC) xVar x) wVar w)
        (outputBitForm wVar sTerm vBase) = C'.eval x := by
      rw [sat_outputBitForm_iff hsB ρ _ (by
        rw [numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x]; exact hs_pos),
        numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x, updateEnv_same]
      dsimp only [w, BoolCircuitDAG.eval]; rw [hC'sz]
    rw [hout, hf_env wC x w hxlen'] at hdiff
    exact hdiff (hC'ev x hxlen')
  · intro hno wC _ hwf
    obtain ⟨C, hCwf, hCvc, hCsz, hc⟩ :=
      (sat_circuitWellFormedForm_iff hnB hsB ρ (updateEnv σ cVar wC)).mp hwf
    rw [hnc wC] at hCvc
    rw [hsc wC] at hCsz
    have hex : ∃ x : Word, x.length = n ∧ C.eval x ≠ f x := by
      by_contra hnone
      apply hno
      refine ⟨C, hCwf, hCvc, Nat.le_of_eq hCsz, fun x hx => ?_⟩
      by_contra hne
      exact hnone ⟨x, hx, hne⟩
    obtain ⟨x, hxlen, hdiff⟩ := hex
    refine ⟨x, hxlen.trans (hnc wC).symm, fun w hwlen hval => ?_⟩
    have htr : w = C.evalTrace x := by
      have ht := (sat_validEvalTraceForm_iff hnB hsB ρ
        (updateEnv (updateEnv (updateEnv σ cVar wC) xVar x) wVar w) C hCwf
        (hCvc.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ nTerm hw_n,
            numTerm_eval_updateStr_unused_here xVar x ρ _ nTerm hx_n, hnc wC]))
        (hCsz.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x]))
        (by rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx]; exact hc)).mp hval
      rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same] at ht
      exact ht
    dsimp only [SOSat]
    simp only [satSigmaB0, satSigmaB0_iff, Bool.not_eq_true', beq_eq_false_iff_ne]
    have hout : satSigmaB0 ρ (updateEnv (updateEnv (updateEnv σ cVar wC) xVar x) wVar w)
        (outputBitForm wVar sTerm vBase) = C.eval x := by
      rw [sat_outputBitForm_iff hsB ρ _ (by
        rw [numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x]; exact hs_pos),
        numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x, updateEnv_same, htr]
      dsimp only [BoolCircuitDAG.eval]; rw [hCsz]
    rw [hout, hf_env wC x w hxlen]
    exact hdiff

/-- Exact standard-model equivalence between `circuitLBWitnessedForm` (`LB₂`) and genuine Boolean
circuit non-computability. -/
theorem eval_circuitLBWitnessedForm_iff {cVar xVar wVar : Nat} (hcx : cVar ≠ xVar)
    (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar) {nTerm sTerm : NumTerm}
    (hc_n : nTerm.hasStrVar cVar = false) (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_s : sTerm.hasStrVar wVar = false)
    (ρ : Nat → Nat) (σ : Nat → Word) (hs_pos : 1 ≤ sTerm.eval ρ σ)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (hf_eval : ∀ x : Word, x.length = nTerm.eval ρ σ →
      satSigmaB0 ρ (updateEnv σ xVar x) fBit = f x) :
    SOSat ρ σ (circuitLBWitnessedForm cVar xVar wVar nTerm sTerm fBit) ↔
      ¬ ∃ C : BoolCircuitDAG, C.WellFormed ∧ C.varCount = nTerm.eval ρ σ ∧
        C.gates.length ≤ sTerm.eval ρ σ ∧
        ∀ x : Word, x.length = nTerm.eval ρ σ → C.eval x = f x := by
  let n := nTerm.eval ρ σ
  let s := sTerm.eval ρ σ
  let vBase := max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1
  have hnB : nTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hsB : sTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hnc : ∀ wC, nTerm.eval ρ (updateEnv σ cVar wC) = n := fun wC =>
    numTerm_eval_updateStr_unused_here cVar wC ρ σ nTerm hc_n
  have hsc : ∀ wC, sTerm.eval ρ (updateEnv σ cVar wC) = s := fun wC =>
    numTerm_eval_updateStr_unused_here cVar wC ρ σ sTerm hc_s
  have hsx : ∀ wC x, sTerm.eval ρ (updateEnv (updateEnv σ cVar wC) xVar x) = s := fun wC x => by
    rw [numTerm_eval_updateStr_unused_here xVar x ρ _ sTerm hx_s, hsc wC]
  rw [← eval_circuitLBForm_iff hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s ρ σ hs_pos f fBit hfc hfw hf_eval]
  constructor
  · intro h wC hwC hwf
    obtain ⟨x', hx', w', hw', hsat⟩ := h wC hwC hwf
    obtain ⟨C, hCwf, hCvc, hCsz, hc⟩ :=
      (sat_circuitWellFormedForm_iff hnB hsB ρ (updateEnv σ cVar wC)).mp hwf
    rw [hnc wC] at hCvc; rw [hsc wC] at hCsz
    dsimp only [SOSat] at hsat
    rw [satSigmaB0, Bool.and_eq_true] at hsat
    have htr' : w' = C.evalTrace x' := by
      have ht := (sat_validEvalTraceForm_iff hnB hsB ρ _ C hCwf
        (hCvc.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w' ρ _ nTerm hw_n,
            numTerm_eval_updateStr_unused_here xVar x' ρ _ nTerm hx_n, hnc wC]))
        (hCsz.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w' ρ _ sTerm hw_s, hsx wC x']))
        (by rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx]; exact hc)).mp hsat.1
      rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same] at ht
      exact ht
    refine ⟨x', hx', ?_⟩
    intro w hw hval
    have htr : w = C.evalTrace x' := by
      have ht := (sat_validEvalTraceForm_iff hnB hsB ρ _ C hCwf
        (hCvc.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ nTerm hw_n,
            numTerm_eval_updateStr_unused_here xVar x' ρ _ nTerm hx_n, hnc wC]))
        (hCsz.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x']))
        (by rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx]; exact hc)).mp hval
      rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same] at ht
      exact ht
    have hww' : w = w' := htr.trans htr'.symm
    dsimp only [SOSat]
    rw [hww']
    exact hsat.2
  · intro h wC hwC hwf
    obtain ⟨x, hx, hall⟩ := h wC hwC hwf
    obtain ⟨C, hCwf, hCvc, hCsz, hc⟩ :=
      (sat_circuitWellFormedForm_iff hnB hsB ρ (updateEnv σ cVar wC)).mp hwf
    rw [hnc wC] at hCvc; rw [hsc wC] at hCsz
    let w := C.evalTrace x
    have hw_len : w.length = sTerm.eval ρ (updateEnv (updateEnv σ cVar wC) xVar x) := by
      rw [BoolCircuitDAG.evalTrace_length, hCsz, hsx wC x]
    have hval : satSigmaB0 ρ (updateEnv (updateEnv (updateEnv σ cVar wC) xVar x) wVar w)
        (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase) = true := by
      apply (sat_validEvalTraceForm_iff hnB hsB ρ _ C hCwf
        (hCvc.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ nTerm hw_n,
            numTerm_eval_updateStr_unused_here xVar x ρ _ nTerm hx_n, hnc wC]))
        (hCsz.trans (by
          rw [numTerm_eval_updateStr_unused_here wVar w ρ _ sTerm hw_s, hsx wC x]))
        (by rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx]; exact hc)).mpr
      rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same]
    refine ⟨x, hx, w, hw_len, ?_⟩
    dsimp only [SOSat]
    rw [satSigmaB0, Bool.and_eq_true]
    exact ⟨hval, hall w hw_len hval⟩

end PNP.SecondOrderBoundedArith
