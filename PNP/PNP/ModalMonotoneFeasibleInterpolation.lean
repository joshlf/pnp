/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ModalFregeCalculiCore
import PNP.DisjunctionFreeMonotoneInterpolation

/-!
# Monotone Feasible Interpolation for Modal Frege Systems (`K`, `K4`, `GL`)

This module formalizes Pavel Hrubeš's monotone feasible interpolation theorem for normal modal
Frege proof systems (`K`, `K4`, and Gödel–Löb provability logic `GL`), yielding polynomial-size
monotone circuit interpolants and feasible disjunction extraction directly from modal Frege
derivations even when propositional tautology schemata cost `1` proof line.

## Main Components

1. **Modal Box-Rule Extraction (`modalPiRules`, `modalPiUniv`):**
   Every `ModalFrege .GL [] goal` derivation projects to a rule system `modalPiRules π` over
   boxed formulas (`□φ` via necessitation, `(□(α → β), □α) / □β` via `K`, `□α / □□α` via
   `4`, and `□(□α → α) / □α` via `GL`), padded so that `U.length ≤ rules.length`.
2. **Dual Soundness & Skeleton Realizability (`modalPiRules_fin_sound`,
   `glFrege_evalWithAtomVal_clPi`):**
   * On any finite irreflexive transitive `GL` Kripke model `M`, every rule preserves truth at
     any world `w₀`.
   * Conversely, setting `ρ (□α) = clPiMem (modalPiRules π) P₀ (□α)` and `ρ (var v) = false`
     makes every line of `π` evaluate to `true` under `evalWithAtomVal ρ`, completely bypassing
     the `1`-line classical propositional tautology rule.
3. **Cubic Monotone Feasible Interpolation (`glFrege_monotone_interpolation`,
   `k4Frege_monotone_interpolation`, `kFrege_monotone_interpolation`):**
   Any `t`-line `GL-Frege`, `K4-Frege`, or `K-Frege` derivation of the split tautology
   `⋀ᵢ (□pᵢ ∨ □qᵢ) → (□A(p, r) ∨ □B(q, s))` (with `A, B` box-free) yields a well-formed
   `MonotoneCircuit m` of at most `32 * (t + 1) ^ 3 + 4` gates separating `A = false` from
   `B = false`.
4. **Effective Modal Disjunction Property (`glFrege_feasible_disjunction`,
   `k4Frege_feasible_disjunction`, `kFrege_feasible_disjunction`):**
   From a `t`-line `GL-Frege` (or `K4-Frege`, `K-Frege`) proof of `□A ∨ □B`, constructively
   extracts a proof of `□A` or `□B` of quadratic line bound `≤ 6 * t ^ 2 + 4 * t + 2`, together
   with universal finite-frame validity of the chosen disjunct.

## Main References

* Pavel Hrubeš (2007), "Lower bounds for modal logics", *J. Symbolic Logic* 72(3):941–958,
  `doi:10.2178/jsl/1191333849`.
* Emil Jeřábek (2009), "Substitution formulas and lengths of proofs", *Ann. Pure Appl. Logic*
  160(1):116–129.
-/

set_option maxHeartbeats 1600000

namespace PNP.Modal

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.IntuitionisticFrege

/-! ## Section 1: Tagged Modal Box-Rule Extraction -/

/-- Tagged representation of an extracted boxed inference rule from one step of a
`ModalFrege .GL` proof trace, retaining exact constructor provenance for replay. -/
private inductive ModalTaggedRule where
  | necRule (inner : ModalForm)
  | kRule (α β : ModalForm)
  | fourRule (α : ModalForm)
  | lobRule (α : ModalForm)
  | botRule
  deriving DecidableEq

private def ModalTaggedRule.toRule : ModalTaggedRule → ClPiRule ModalForm
  | .necRule inner => ⟨.box inner, []⟩
  | .kRule α β => ⟨.box β, [.box (.imp α β), .box α]⟩
  | .fourRule α => ⟨.box (.box α), [.box α]⟩
  | .lobRule α => ⟨.box α, [.box (.imp (.box α) α)]⟩
  | .botRule => ⟨.bot, [.bot]⟩

private theorem ModalTaggedRule.toRule_hyps_length_le_two (tr : ModalTaggedRule) :
    tr.toRule.hyps.length ≤ 2 := by
  cases tr <;> simp [ModalTaggedRule.toRule]

private def modalStepTag (prev : List ModalFregeNode) : ModalFregeStep → ModalTaggedRule
  | .nec u => .necRule (prev.getD u (.bot, false)).1
  | .ax (.k α β) => .kRule α β
  | .ax (.four α) => .fourRule α
  | .ax (.lob α) => .lobRule α
  | .ax (.t _) => .botRule
  | .hyp _ => .botRule
  | .propTaut _ => .botRule
  | .mp _ _ => .botRule

/-- Convert a single step of a `ModalFrege` trace (given prefix `prev`) into a `ClPiRule`. -/
def modalStepRule (prev : List ModalFregeNode) (s : ModalFregeStep) : ClPiRule ModalForm :=
  (modalStepTag prev s).toRule

private def modalTaggedAux (prev : List ModalFregeNode) :
    List ModalFregeStep → List ModalTaggedRule
  | [] => []
  | s :: ss => modalStepTag prev s :: modalTaggedAux (prev ++ [s.node prev]) ss

private theorem modalTaggedAux_length (prev : List ModalFregeNode) (ss : List ModalFregeStep) :
    (modalTaggedAux prev ss).length = ss.length := by
  induction ss generalizing prev with
  | nil => rfl
  | cons _ ss ih => simp [modalTaggedAux, ih]

/-- Convert a sequence of `ModalFregeStep`s starting from `prev` to its core list of `ClPiRule`s. -/
def modalCoreRulesAux (prev : List ModalFregeNode) (ss : List ModalFregeStep) :
    List (ClPiRule ModalForm) :=
  (modalTaggedAux prev ss).map ModalTaggedRule.toRule

/-- Length of `modalCoreRulesAux prev ss` equals `ss.length`. -/
theorem modalCoreRulesAux_length (prev : List ModalFregeNode) (ss : List ModalFregeStep) :
    (modalCoreRulesAux prev ss).length = ss.length := by
  simp [modalCoreRulesAux, modalTaggedAux_length]

private def botLoopRule : ClPiRule ModalForm := ⟨.bot, [.bot]⟩

/-- Padded list of `ClPiRule ModalForm` rules extracted from a `ModalFrege` derivation `π`,
containing all boxed `nec`/`K`/`4`/`GL` rules plus dummy `⊥ / ⊥` rules so `U.length ≤ rules.length`. -/
def modalPiRules {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) : List (ClPiRule ModalForm) :=
  let core := modalCoreRulesAux [] π.steps
  core ++ List.replicate (π.steps.length + 1) botLoopRule

/-- Exact rule count of `modalPiRules π` (`2 * π.lines + 1`). -/
theorem modalPiRules_length {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) :
    (modalPiRules π).length = 2 * π.lines + 1 := by
  simp only [modalPiRules, List.length_append, modalCoreRulesAux_length,
    List.length_replicate, ModalFrege.lines]
  omega

/-- Explicit hypothesis universe `modalPiUniv π` for `clPiCircuit`. -/
def modalPiUniv {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) : List ModalForm :=
  .bot :: (modalCoreRulesAux [] π.steps).flatMap ClPiRule.hyps

/-- Every rule hypothesis in `modalPiRules π` belongs to `modalPiUniv π`. -/
theorem modalPiRules_hyps_in_univ {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) :
    ∀ r ∈ modalPiRules π, ∀ θ ∈ r.hyps, θ ∈ modalPiUniv π := by
  intro r hr θ hθ
  simp only [modalPiRules, List.mem_append, List.mem_replicate] at hr
  rcases hr with hrCore | ⟨_, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hrCore, hθ⟩)
  · obtain rfl := List.mem_singleton.mp hθ
    exact List.mem_cons_self

private theorem flatMap_hyps_length_le (ts : List ModalTaggedRule) :
    ((ts.map ModalTaggedRule.toRule).flatMap ClPiRule.hyps).length ≤ 2 * ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      have ht := t.toRule_hyps_length_le_two
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      omega

/-- Size invariant required by `clPiCircuit_size_le`: `(modalPiUniv π).length ≤ (modalPiRules π).length`. -/
theorem modalPiUniv_length_le {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) :
    (modalPiUniv π).length ≤ (modalPiRules π).length := by
  have hfm := flatMap_hyps_length_le (modalTaggedAux [] π.steps)
  rw [modalTaggedAux_length] at hfm
  simp only [modalPiUniv, List.length_cons, modalCoreRulesAux, modalPiRules_length, ModalFrege.lines]
  omega

private theorem modalCoreRulesAux_sub_modalPiRules {L : ModalLogic} {Γ : List ModalForm}
    {goal : ModalForm} (π : ModalFrege L Γ goal) :
    ∀ r ∈ modalCoreRulesAux [] π.steps, r ∈ modalPiRules π := by
  intro r hr
  exact List.mem_append_left _ hr

/-! ## Section 2: Finite-`GL` Rule Soundness & Skeleton Realizability -/

private theorem evalModalBool_imp_iff (M : FinKripkeModel) (w : Fin M.frame.numWorlds)
    (α β : ModalForm) :
    evalModalBool M w (.imp α β) = true ↔
      (evalModalBool M w α = true → evalModalBool M w β = true) := by
  simp only [evalModalBool, Bool.or_eq_true, Bool.not_eq_true']
  cases evalModalBool M w α <;> cases evalModalBool M w β <;> simp

private theorem modalCoreRulesAux_fin_sound_inv (M : FinKripkeModel)
    (hirr : M.frame.IsIrreflexive) (htr : M.frame.IsTransitive)
    (w₀ : Fin M.frame.numWorlds) :
    ∀ (ss : List ModalFregeStep) (prev : List ModalFregeNode),
      modalFregeStepsValid .GL [] prev ss = true →
      (∀ i < prev.length, ∀ w : Fin M.frame.numWorlds,
        evalModalBool M w (prev.getD i (.bot, false)).1 = true) →
      ∀ r ∈ modalCoreRulesAux prev ss,
        (∀ θ ∈ r.hyps, evalModalBool M w₀ θ = true) → evalModalBool M w₀ r.conc = true := by
  intro ss
  induction ss with
  | nil =>
      intro prev _ _ r hr
      simp [modalCoreRulesAux, modalTaggedAux] at hr
  | cons s ss ih =>
      intro prev hv hprev r hr hhyps
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      have hnext : ∀ i < (prev ++ [s.node prev]).length, ∀ w : Fin M.frame.numWorlds,
          evalModalBool M w ((prev ++ [s.node prev]).getD i (.bot, false)).1 = true := by
        intro i hi w
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hprev i hlt w
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          cases s with
          | hyp α => simp [ModalFregeStep.isValid] at hv
          | propTaut φ => exact evalModalBool_propTaut M w hv.1
          | ax a => exact ModalAxiom.fin_sound hv.1 M ⟨hirr, htr⟩ w
          | mp u₀ u₁ =>
              have hs := hv.1
              simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
              rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
              dsimp only [ModalFregeStep.node]
              cases heq : (prev.getD u₀ (.bot, false)).1 with
              | var _ => rw [heq] at hm; cases hm
              | bot => rw [heq] at hm; cases hm
              | and _ _ => rw [heq] at hm; cases hm
              | or _ _ => rw [heq] at hm; cases hm
              | box _ => rw [heq] at hm; cases hm
              | imp α β =>
                  rw [heq] at hm
                  have hα_eq : (prev.getD u₁ (.bot, false)).1 = α := of_decide_eq_true hm
                  have h0w := hprev u₀ hu₀ w
                  have h1w := hprev u₁ hu₁ w
                  rw [heq] at h0w
                  rw [hα_eq] at h1w
                  exact (evalModalBool_imp_iff M w α β).mp h0w h1w
          | nec u =>
              have hs := hv.1
              simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
              dsimp only [ModalFregeStep.node]
              rw [evalModalBool_box_iff]
              intro v _
              exact hprev u hs.1 v
      simp only [modalCoreRulesAux, modalTaggedAux, List.map_cons, List.mem_cons] at hr
      rcases hr with rfl | hrTail
      · cases s with
        | hyp _ => exact hhyps _ List.mem_cons_self
        | propTaut _ => exact hhyps _ List.mem_cons_self
        | mp _ _ => exact hhyps _ List.mem_cons_self
        | nec u =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            dsimp only [modalStepTag, ModalTaggedRule.toRule]
            rw [evalModalBool_box_iff]
            intro v _
            exact hprev u hs.1 v
        | ax a =>
            cases a with
            | k α β =>
                have hax := ModalAxiom.fin_sound (L := .GL) (a := .k α β) rfl M ⟨hirr, htr⟩ w₀
                dsimp only [ModalAxiom.formula] at hax
                have h0 := hhyps (.box (.imp α β)) List.mem_cons_self
                have h1 := hhyps (.box α) (List.mem_cons_of_mem _ List.mem_cons_self)
                exact (evalModalBool_imp_iff M w₀ (.box α) (.box β)).mp
                  ((evalModalBool_imp_iff M w₀ (.box (.imp α β)) _).mp hax h0) h1
            | four α =>
                have hax := ModalAxiom.fin_sound (L := .GL) (a := .four α) rfl M ⟨hirr, htr⟩ w₀
                dsimp only [ModalAxiom.formula] at hax
                exact (evalModalBool_imp_iff M w₀ (.box α) (.box (.box α))).mp hax
                  (hhyps (.box α) List.mem_cons_self)
            | lob α =>
                have hax := ModalAxiom.fin_sound (L := .GL) (a := .lob α) rfl M ⟨hirr, htr⟩ w₀
                dsimp only [ModalAxiom.formula] at hax
                exact (evalModalBool_imp_iff M w₀ (.box (.imp (.box α) α)) (.box α)).mp hax
                  (hhyps (.box (.imp (.box α) α)) List.mem_cons_self)
            | t _ => exact hhyps _ List.mem_cons_self
      · exact ih (prev ++ [s.node prev]) hv.2 hnext r hrTail hhyps

/-- Every rule in `modalPiRules π` preserves truth at any world `w₀` of any finite
irreflexive transitive `GL` Kripke model `M`. -/
theorem modalPiRules_fin_sound {goal : ModalForm} (π : GLFrege [] goal)
    (M : FinKripkeModel) (hirr : M.frame.IsIrreflexive) (htr : M.frame.IsTransitive)
    (w₀ : Fin M.frame.numWorlds) :
    ∀ r ∈ modalPiRules π,
      (∀ θ ∈ r.hyps, evalModalBool M w₀ θ = true) → evalModalBool M w₀ r.conc = true := by
  intro r hr hhyps
  simp only [modalPiRules, List.mem_append, List.mem_replicate] at hr
  rcases hr with hrCore | ⟨_, rfl⟩
  · exact modalCoreRulesAux_fin_sound_inv M hirr htr w₀ π.steps [] π.valid
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) r hrCore hhyps
  · exact hhyps _ List.mem_cons_self

/-- Atom valuation mapping every `.box α` to `clPiMem rules P₀ (.box α)` and every
propositional variable `.var v` to `false`. -/
def modalPiAtomVal (rules : List (ClPiRule ModalForm)) (P₀ : ModalForm → Bool) :
    ModalForm → Bool
  | .box α => clPiMem rules P₀ (.box α)
  | _ => false

private theorem clPiMem_of_base {α : Type} [DecidableEq α] (rules : List (ClPiRule α))
    (P₀ : α → Bool) {θ : α} (h : P₀ θ = true) : clPiMem rules P₀ θ = true := by
  simp only [clPiMem, clPiInSet, h, Bool.true_or]

private theorem modalCoreRules_evalWithAtomVal_inv (rules : List (ClPiRule ModalForm))
    (P₀ : ModalForm → Bool) :
    ∀ (ss : List ModalFregeStep) (prev : List ModalFregeNode),
      modalFregeStepsValid .GL [] prev ss = true →
      (∀ r ∈ modalCoreRulesAux prev ss, r ∈ rules) →
      (∀ i < prev.length,
        (prev.getD i (.bot, false)).1.evalWithAtomVal (modalPiAtomVal rules P₀) = true) →
      ∀ i < (modalFregeRun prev ss).length,
        ((modalFregeRun prev ss).getD i (.bot, false)).1.evalWithAtomVal
          (modalPiAtomVal rules P₀) = true := by
  intro ss
  induction ss with
  | nil =>
      intro prev _ _ hprev i hi
      exact hprev i hi
  | cons s ss ih =>
      intro prev hv hsub hprev i hi
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      simp only [modalCoreRulesAux, modalTaggedAux, List.map_cons] at hsub
      have hsIn : (modalStepTag prev s).toRule ∈ rules := hsub _ List.mem_cons_self
      have htailSub : ∀ r ∈ modalCoreRulesAux (prev ++ [s.node prev]) ss, r ∈ rules :=
        fun r hr => hsub r (List.mem_cons_of_mem _ hr)
      apply ih (prev ++ [s.node prev]) hv.2 htailSub ?_ i hi
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        let ρ := modalPiAtomVal rules P₀
        cases s with
        | hyp _ => simp [ModalFregeStep.isValid] at hv
        | propTaut φ =>
            exact (ModalForm.isPropTaut_iff φ).mp hv.1 ρ
        | ax a =>
            cases a with
            | k α β =>
                dsimp only [ModalFregeStep.node, ModalAxiom.formula, ModalForm.evalWithAtomVal, ρ,
                  modalPiAtomVal]
                simp only [Bool.or_eq_true, Bool.not_eq_true']
                cases h0 : clPiMem rules P₀ (.box (.imp α β)) with
                | false => exact Or.inl rfl
                | true =>
                    right
                    cases h1 : clPiMem rules P₀ (.box α) with
                    | false => exact Or.inl rfl
                    | true =>
                        right
                        dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
                        refine clPiMem_closed rules P₀ ⟨.box β, [.box (.imp α β), .box α]⟩ hsIn
                          (fun θ hθ => ?_)
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
                        rcases hθ with rfl | rfl
                        · exact h0
                        · exact h1
            | four α =>
                dsimp only [ModalFregeStep.node, ModalAxiom.formula, ModalForm.evalWithAtomVal, ρ,
                  modalPiAtomVal]
                simp only [Bool.or_eq_true, Bool.not_eq_true']
                cases h0 : clPiMem rules P₀ (.box α) with
                | false => exact Or.inl rfl
                | true =>
                    right
                    dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
                    refine clPiMem_closed rules P₀ ⟨.box (.box α), [.box α]⟩ hsIn
                      (fun θ hθ => ?_)
                    obtain rfl := List.mem_singleton.mp hθ
                    exact h0
            | lob α =>
                dsimp only [ModalFregeStep.node, ModalAxiom.formula, ModalForm.evalWithAtomVal, ρ,
                  modalPiAtomVal]
                simp only [Bool.or_eq_true, Bool.not_eq_true']
                cases h0 : clPiMem rules P₀ (.box (.imp (.box α) α)) with
                | false => exact Or.inl rfl
                | true =>
                    right
                    dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
                    refine clPiMem_closed rules P₀ ⟨.box α, [.box (.imp (.box α) α)]⟩ hsIn
                      (fun θ hθ => ?_)
                    obtain rfl := List.mem_singleton.mp hθ
                    exact h0
            | t _ => simp [ModalFregeStep.isValid, ModalAxiom.allowed] at hv
        | mp u₀ u₁ =>
            have hs := hv.1
            simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
            dsimp only [ModalFregeStep.node]
            cases heq : (prev.getD u₀ (.bot, false)).1 with
            | var _ => rw [heq] at hm; cases hm
            | bot => rw [heq] at hm; cases hm
            | and _ _ => rw [heq] at hm; cases hm
            | or _ _ => rw [heq] at hm; cases hm
            | box _ => rw [heq] at hm; cases hm
            | imp α β =>
                rw [heq] at hm
                have hα_eq : (prev.getD u₁ (.bot, false)).1 = α := of_decide_eq_true hm
                have h0 := hprev u₀ hu₀
                have h1 := hprev u₁ hu₁
                rw [heq] at h0
                rw [hα_eq] at h1
                simp only [ModalForm.evalWithAtomVal, Bool.or_eq_true, Bool.not_eq_true'] at h0
                rcases h0 with hf | ht
                · rw [h1] at hf; cases hf
                · exact ht
        | nec u =>
            dsimp only [ModalFregeStep.node, ModalForm.evalWithAtomVal, ρ, modalPiAtomVal]
            dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
            exact clPiMem_closed rules P₀ ⟨.box (prev.getD u (.bot, false)).1, []⟩ hsIn
              (fun _ h => False.elim (List.not_mem_nil h))

/-- Every derived goal of `π : GLFrege [] goal` evaluates to `true` under the propositional
skeleton atom valuation `modalPiAtomVal (modalPiRules π) P₀` for every base set `P₀`. -/
theorem glFrege_evalWithAtomVal_clPi {goal : ModalForm} (π : GLFrege [] goal)
    (P₀ : ModalForm → Bool) :
    goal.evalWithAtomVal (modalPiAtomVal (modalPiRules π) P₀) = true := by
  have hlen : (modalFregeRun [] π.steps).length = π.steps.length := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hrun := modalCoreRules_evalWithAtomVal_inv (modalPiRules π) P₀ π.steps [] π.valid
    (modalCoreRulesAux_sub_modalPiRules π) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (π.steps.length - 1) (by rw [hlen]; omega)
  rwa [π.last_form] at hrun

/-! ## Section 3: Cubic Monotone Feasible Interpolation for `GL`, `K4`, and `K` -/

/-- Split modal antecedent list `[□p₀ ∨ □q₀, ..., □p_{m-1} ∨ □q_{m-1}]` for Hrubeš's
modal monotone feasible interpolation theorem. -/
def modalSplitHyps {m : Nat} (p q : Fin m → Nat) : List ModalForm :=
  List.ofFn (fun i : Fin m => ModalForm.or (.box (.var (p i))) (.box (.var (q i))))

/-- Split modal implication `⋀ᵢ (□pᵢ ∨ □qᵢ) → (□A ∨ □B)` used in Hrubeš (2007). -/
def modalSplitGoal {m : Nat} (p q : Fin m → Nat) (A B : ModalForm) : ModalForm :=
  ModalForm.impChain (modalSplitHyps p q) (.or (.box A) (.box B))

private def modalInterpBaseWire {m : Nat} (p q : Fin m → Nat) (φ : ModalForm) : MonoWire m :=
  match (List.finRange m).find? (fun i => decide (ModalForm.box (.var (p i)) = φ)) with
  | some i => .var i
  | none =>
      if (List.finRange m).any (fun j => decide (ModalForm.box (.var (q j)) = φ)) then
        .const true
      else
        .const false

private theorem modalInterpBaseWire_valid {m : Nat} (p q : Fin m → Nat) (φ : ModalForm) :
    (modalInterpBaseWire p q φ).valid 0 = true := by
  dsimp only [modalInterpBaseWire]
  cases (List.finRange m).find? (fun i => decide (ModalForm.box (.var (p i)) = φ)) with
  | some _ => rfl
  | none =>
      cases (List.finRange m).any (fun j => decide (ModalForm.box (.var (q j)) = φ)) <;> rfl

private def modalInterpSide1Base {m : Nat} (p q : Fin m → Nat) (a : Assignment m)
    (φ : ModalForm) : Bool :=
  match (List.finRange m).find? (fun i => decide (ModalForm.box (.var (p i)) = φ)) with
  | some i => a i
  | none =>
      match (List.finRange m).find? (fun j => decide (ModalForm.box (.var (q j)) = φ)) with
      | some j => !(a j)
      | none => false

private theorem modalInterpSide1_le_base {m : Nat} (p q : Fin m → Nat) (a : Assignment m) :
    ∀ θ : ModalForm,
      modalInterpSide1Base p q a θ = true →
      (modalInterpBaseWire p q θ).eval a [] = true := by
  intro θ hθ
  dsimp only [modalInterpSide1Base] at hθ
  dsimp only [modalInterpBaseWire]
  cases hfp : (List.finRange m).find? (fun i => decide (ModalForm.box (.var (p i)) = θ)) with
  | some i =>
      rw [hfp] at hθ
      exact hθ
  | none =>
      rw [hfp] at hθ
      cases hfq : (List.finRange m).find? (fun j => decide (ModalForm.box (.var (q j)) = θ)) with
      | none => rw [hfq] at hθ; cases hθ
      | some j =>
          have hmem := List.find?_some (p := fun j => decide (ModalForm.box (.var (q j)) = θ)) hfq
          have hany : (List.finRange m).any (fun k => decide (ModalForm.box (.var (q k)) = θ)) =
              true :=
            List.any_eq_true.mpr ⟨j, List.mem_finRange j, hmem⟩
          simp [hany, MonoWire.eval]

private abbrev modalTwoWorldFrame : FinKripkeFrame where
  numWorlds := 2
  rel := fun w₁ w₂ => decide (w₁.val = 0 ∧ w₂.val = 1)

private theorem modalTwoWorldFrame_isIrreflexive : modalTwoWorldFrame.IsIrreflexive := by
  intro w
  rcases w with ⟨_ | _ | _, hw⟩ <;> simp

private theorem modalTwoWorldFrame_isTransitive : modalTwoWorldFrame.IsTransitive := by
  intro w₁ w₂ w₃ h₁₂ h₂₃
  simp only [decide_eq_true_eq] at h₁₂ h₂₃
  omega

private abbrev modalInterpSide0Model {m : Nat} (q : Fin m → Nat) (v : Nat → Bool) :
    FinKripkeModel where
  frame := modalTwoWorldFrame
  val := fun _ u =>
    if (List.finRange m).any (fun j => decide (q j = u)) then true else v u

private abbrev modalInterpSide1Model {m : Nat} (p : Fin m → Nat) (a : Assignment m)
    (v : Nat → Bool) : FinKripkeModel where
  frame := modalTwoWorldFrame
  val := fun _ u =>
    match (List.finRange m).find? (fun i => decide (p i = u)) with
    | some i => a i
    | none => v u

private theorem modalInterpSide0_base_sound {m : Nat} (p q : Fin m → Nat)
    (_hp_inj : Function.Injective p) (hpq : ∀ i j : Fin m, p i ≠ q j)
    (a : Assignment m) (v : Nat → Bool) (hv : ∀ i : Fin m, v (p i) = a i) :
    ∀ θ : ModalForm,
      (modalInterpBaseWire p q θ).eval a [] = true →
      evalModalBool (modalInterpSide0Model q v) 0 θ = true := by
  intro θ hθ
  dsimp only [modalInterpBaseWire] at hθ
  cases hfp : (List.finRange m).find? (fun i => decide (ModalForm.box (.var (p i)) = θ)) with
  | some i =>
      rw [hfp] at hθ
      dsimp only [MonoWire.eval] at hθ
      have hfs := List.find?_some (p := fun k => decide (ModalForm.box (.var (p k)) = θ)) hfp
      have hi : ModalForm.box (.var (p i)) = θ := of_decide_eq_true hfs
      subst hi
      rw [evalModalBool_box_iff]
      intro w _
      dsimp only [evalModalBool, modalInterpSide0Model]
      have hnone : (List.finRange m).any (fun j => decide (q j = p i)) = false := by
        rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨j, _, hj⟩
        exact hpq i j (of_decide_eq_true hj).symm
      simp [hnone, hv i, hθ]
  | none =>
      rw [hfp] at hθ
      cases hany : (List.finRange m).any (fun j => decide (ModalForm.box (.var (q j)) = θ)) with
      | false => rw [hany] at hθ; cases hθ
      | true =>
          obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hany
          have hjeq : ModalForm.box (.var (q j)) = θ := of_decide_eq_true hj
          subst hjeq
          rw [evalModalBool_box_iff]
          intro w _
          dsimp only [evalModalBool, modalInterpSide0Model]
          have hqany : (List.finRange m).any (fun k => decide (q k = q j)) = true :=
            List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true rfl⟩
          simp [hqany]

private theorem modalInterpSide1_base_sound {m : Nat} (p q : Fin m → Nat)
    (hp_inj : Function.Injective p) (hpq : ∀ i j : Fin m, p i ≠ q j)
    (a : Assignment m) (v : Nat → Bool) (hv : ∀ j : Fin m, v (q j) = !(a j)) :
    ∀ θ : ModalForm,
      modalInterpSide1Base p q a θ = true →
      evalModalBool (modalInterpSide1Model p a v) 0 θ = true := by
  intro θ hθ
  dsimp only [modalInterpSide1Base] at hθ
  cases hfp : (List.finRange m).find? (fun i => decide (ModalForm.box (.var (p i)) = θ)) with
  | some i =>
      rw [hfp] at hθ
      have hfs := List.find?_some (p := fun k => decide (ModalForm.box (.var (p k)) = θ)) hfp
      have hi : ModalForm.box (.var (p i)) = θ := of_decide_eq_true hfs
      subst hi
      rw [evalModalBool_box_iff]
      intro w _
      dsimp only [evalModalBool, modalInterpSide1Model]
      cases hfp2 : (List.finRange m).find? (fun k => decide (p k = p i)) with
      | none =>
          have hmem := List.find?_eq_none.mp hfp2 i (List.mem_finRange i)
          simp at hmem
      | some k =>
          have hfs2 := List.find?_some (p := fun r => decide (p r = p i)) hfp2
          have hk : k = i := hp_inj (of_decide_eq_true hfs2)
          subst hk
          exact hθ
  | none =>
      rw [hfp] at hθ
      cases hfq : (List.finRange m).find? (fun j => decide (ModalForm.box (.var (q j)) = θ)) with
      | none => rw [hfq] at hθ; cases hθ
      | some j =>
          rw [hfq] at hθ
          have hfs := List.find?_some (p := fun k => decide (ModalForm.box (.var (q k)) = θ)) hfq
          have hj : ModalForm.box (.var (q j)) = θ := of_decide_eq_true hfs
          subst hj
          rw [evalModalBool_box_iff]
          intro w _
          dsimp only [evalModalBool, modalInterpSide1Model]
          have hnone : (List.finRange m).find? (fun i => decide (p i = q j)) = none := by
            rw [List.find?_eq_none]
            intro i _ hi
            exact hpq i j (of_decide_eq_true hi)
          rw [hnone, hv j]
          exact hθ

private theorem modalInterpSide1_hyps_active {m : Nat} (p q : Fin m → Nat)
    (hp_inj : Function.Injective p) (hpq : ∀ i j : Fin m, p i ≠ q j)
    (rules : List (ClPiRule ModalForm)) (a : Assignment m) (v : Nat → Bool)
    (hv : ∀ j : Fin m, v (q j) = !(a j)) :
    ∀ δ ∈ modalSplitHyps p q,
      δ.evalWithAtomVal (modalPiAtomVal rules (modalInterpSide1Base p q a)) = true := by
  intro δ hδ
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hδ
  simp only [ModalForm.evalWithAtomVal, modalPiAtomVal, Bool.or_eq_true]
  cases hai : a i with
  | true =>
      left
      refine clPiMem_of_base rules _ ?_
      dsimp only [modalInterpSide1Base]
      cases hfp : (List.finRange m).find? (fun k => decide (ModalForm.box (.var (p k)) =
          ModalForm.box (.var (p i)))) with
      | none =>
          have hmem := List.find?_eq_none.mp hfp i (List.mem_finRange i)
          simp at hmem
      | some k =>
          have hfs := List.find?_some
            (p := fun r => decide (ModalForm.box (.var (p r)) = ModalForm.box (.var (p i)))) hfp
          have hki : ModalForm.box (.var (p k)) = ModalForm.box (.var (p i)) :=
            of_decide_eq_true hfs
          have hk : k = i := hp_inj (ModalForm.var.inj (ModalForm.box.inj hki))
          subst hk
          exact hai
  | false =>
      right
      refine clPiMem_of_base rules _ ?_
      dsimp only [modalInterpSide1Base]
      have hfp : (List.finRange m).find? (fun k => decide (ModalForm.box (.var (p k)) =
          ModalForm.box (.var (q i)))) = none := by
        rw [List.find?_eq_none]
        intro k _ hk
        have hbox := ModalForm.box.inj (of_decide_eq_true hk)
        exact hpq k i (ModalForm.var.inj hbox)
      rw [hfp]
      cases hfq : (List.finRange m).find? (fun j => decide (ModalForm.box (.var (q j)) =
          ModalForm.box (.var (q i)))) with
      | none =>
          have hmem := List.find?_eq_none.mp hfq i (List.mem_finRange i)
          simp at hmem
      | some j =>
          have hfs := List.find?_some
            (p := fun r => decide (ModalForm.box (.var (q r)) = ModalForm.box (.var (q i)))) hfq
          have hj : q j = q i := ModalForm.var.inj (ModalForm.box.inj (of_decide_eq_true hfs))
          have hvj : (!a j) = (!a i) := (hv j).symm.trans ((congrArg v hj).trans (hv i))
          dsimp only
          rw [hvj, hai]
          rfl

private theorem modalInterpSide0_boxA_false {m : Nat} (q : Fin m → Nat)
    (A : ModalForm) (hA_bf : A.isBoxFree = true) (hqA : ∀ j : Fin m, q j ∉ A.vars)
    (v : Nat → Bool) (hAv : A.classicalEval v = false) :
    evalModalBool (modalInterpSide0Model q v) 0 (.box A) = false := by
  have hrel01 : modalTwoWorldFrame.rel (0 : Fin 2) (1 : Fin 2) = true := by
    simp
  have h1val : evalModalBool (modalInterpSide0Model q v) (1 : Fin 2) A = false := by
    rw [evalModalBool_of_isBoxFree _ _ hA_bf]
    rw [ModalForm.classicalEval_eq_of_vars (ρ₂ := v) (fun u hu => ?_), hAv]
    dsimp only [modalInterpSide0Model]
    have hnone : (List.finRange m).any (fun j => decide (q j = u)) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨j, _, hj⟩
      exact hqA j ((of_decide_eq_true hj) ▸ hu)
    simp [hnone]
  cases hbox : evalModalBool (modalInterpSide0Model q v) (0 : Fin 2) (.box A) with
  | false => rfl
  | true =>
      have h1t := (evalModalBool_box_iff (modalInterpSide0Model q v) (0 : Fin 2) A).mp hbox
        (1 : Fin 2) hrel01
      rw [h1val] at h1t
      cases h1t

private theorem modalInterpSide1_boxB_false {m : Nat} (p : Fin m → Nat)
    (B : ModalForm) (hB_bf : B.isBoxFree = true) (hpB : ∀ i : Fin m, p i ∉ B.vars)
    (a : Assignment m) (v : Nat → Bool) (hBv : B.classicalEval v = false) :
    evalModalBool (modalInterpSide1Model p a v) 0 (.box B) = false := by
  have hrel01 : modalTwoWorldFrame.rel (0 : Fin 2) (1 : Fin 2) = true := by
    simp
  have h1val : evalModalBool (modalInterpSide1Model p a v) (1 : Fin 2) B = false := by
    rw [evalModalBool_of_isBoxFree _ _ hB_bf]
    rw [ModalForm.classicalEval_eq_of_vars (ρ₂ := v) (fun u hu => ?_), hBv]
    dsimp only [modalInterpSide1Model]
    have hnone : (List.finRange m).find? (fun i => decide (p i = u)) = none := by
      rw [List.find?_eq_none]
      intro i _ hi
      exact hpB i ((of_decide_eq_true hi) ▸ hu)
    rw [hnone]
  cases hbox : evalModalBool (modalInterpSide1Model p a v) (0 : Fin 2) (.box B) with
  | false => rfl
  | true =>
      have h1t := (evalModalBool_box_iff (modalInterpSide1Model p a v) (0 : Fin 2) B).mp hbox
        (1 : Fin 2) hrel01
      rw [h1val] at h1t
      cases h1t

/-- **Hrubeš's Modal Monotone Feasible Interpolation (`GL-Frege`):**
From any `t`-line `GLFrege [] (modalSplitGoal p q A B)` derivation (where `p` is injective,
`p, q` are disjoint, `A, B` are box-free, `q_j ∉ A.vars`, and `p_i ∉ B.vars`), constructs a
well-formed negation-free `MonotoneCircuit m` of size at most `32 * (t + 1) ^ 3 + 4`
separating `A(p, r) = false` from `B(q, s) = false`. -/
theorem glFrege_monotone_interpolation {m : Nat} (p q : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hpq : ∀ i j : Fin m, p i ≠ q j)
    (A B : ModalForm)
    (hA_bf : A.isBoxFree = true)
    (hB_bf : B.isBoxFree = true)
    (hqA : ∀ j : Fin m, q j ∉ A.vars)
    (hpB : ∀ i : Fin m, p i ∉ B.vars)
    (π : GLFrege [] (modalSplitGoal p q A B)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true) := by
  let rules := modalPiRules π
  let U := modalPiUniv π
  let P₀_wire := modalInterpBaseWire p q
  let C := clPiCircuit rules U (modalPiRules_hyps_in_univ π) P₀_wire
    (modalInterpBaseWire_valid p q) (.box A)
  refine ⟨C, clPiCircuit_wellFormed _ _ _ _ _ _, ?_, ?_, ?_⟩
  · have hsz := clPiCircuit_size_le rules U (modalPiRules_hyps_in_univ π)
      (modalPiUniv_length_le π) P₀_wire (modalInterpBaseWire_valid p q) (.box A)
    have hlen : rules.length = 2 * π.lines + 1 := modalPiRules_length π
    have hcalc : 4 * (rules.length + 1) ^ 3 + 4 = 32 * (π.lines + 1) ^ 3 + 4 := by
      rw [hlen]
      ring
    rwa [hcalc] at hsz
  · intro a v hv hAv
    cases hCe : C.eval a with
    | false => rfl
    | true =>
        exfalso
        rw [clPiCircuit_eval] at hCe
        let M₀ := modalInterpSide0Model q v
        have hsound := clPiMem_sound_prop rules (fun θ => (P₀_wire θ).eval a [])
          (fun φ => evalModalBool M₀ 0 φ = true)
          (modalInterpSide0_base_sound p q hp_inj hpq a v hv)
          (modalPiRules_fin_sound π M₀ modalTwoWorldFrame_isIrreflexive
            modalTwoWorldFrame_isTransitive 0)
          (.box A) hCe
        have hbf := modalInterpSide0_boxA_false q A hA_bf hqA v hAv
        rw [hbf] at hsound
        cases hsound
  · intro a v hv hBv
    rw [clPiCircuit_eval]
    let P_IJ := modalInterpSide1Base p q a
    have hgoal := glFrege_evalWithAtomVal_clPi π P_IJ
    dsimp only [modalSplitGoal] at hgoal
    rw [ModalForm.evalWithAtomVal_impChain] at hgoal
    have hdisj := hgoal (modalInterpSide1_hyps_active p q hp_inj hpq rules a v hv)
    simp only [ModalForm.evalWithAtomVal, modalPiAtomVal, Bool.or_eq_true] at hdisj
    rcases hdisj with hA_mem | hB_mem
    · exact clPiMem_mono rules (modalInterpSide1_le_base p q a) (.box A) hA_mem
    · exfalso
      let M₁ := modalInterpSide1Model p a v
      have hsound := clPiMem_sound_prop rules P_IJ
        (fun φ => evalModalBool M₁ 0 φ = true)
        (modalInterpSide1_base_sound p q hp_inj hpq a v hv)
        (modalPiRules_fin_sound π M₁ modalTwoWorldFrame_isIrreflexive
          modalTwoWorldFrame_isTransitive 0)
        (.box B) hB_mem
      have hbf := modalInterpSide1_boxB_false p B hB_bf hpB a v hBv
      rw [hbf] at hsound
      cases hsound

/-- **Hrubeš's Modal Monotone Feasible Interpolation (`K4-Frege`):**
Every `t`-line `K4Frege [] (modalSplitGoal p q A B)` derivation lifts via `k4Frege_to_glFrege`
to a well-formed `MonotoneCircuit m` of size at most `32 * (t + 1) ^ 3 + 4`. -/
theorem k4Frege_monotone_interpolation {m : Nat} (p q : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hpq : ∀ i j : Fin m, p i ≠ q j)
    (A B : ModalForm)
    (hA_bf : A.isBoxFree = true)
    (hB_bf : B.isBoxFree = true)
    (hqA : ∀ j : Fin m, q j ∉ A.vars)
    (hpB : ∀ i : Fin m, p i ∉ B.vars)
    (π : K4Frege [] (modalSplitGoal p q A B)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true) :=
  glFrege_monotone_interpolation p q hp_inj hpq A B hA_bf hB_bf hqA hpB
    (k4Frege_to_glFrege π)

/-- **Hrubeš's Modal Monotone Feasible Interpolation (`K-Frege`):**
Every `t`-line `KFrege [] (modalSplitGoal p q A B)` derivation lifts via `kFrege_to_glFrege`
to a well-formed `MonotoneCircuit m` of size at most `32 * (t + 1) ^ 3 + 4`. -/
theorem kFrege_monotone_interpolation {m : Nat} (p q : Fin m → Nat)
    (hp_inj : Function.Injective p)
    (hpq : ∀ i j : Fin m, p i ≠ q j)
    (A B : ModalForm)
    (hA_bf : A.isBoxFree = true)
    (hB_bf : B.isBoxFree = true)
    (hqA : ∀ j : Fin m, q j ∉ A.vars)
    (hpB : ∀ i : Fin m, p i ∉ B.vars)
    (π : KFrege [] (modalSplitGoal p q A B)) :
    ∃ C : MonotoneCircuit m,
      C.WellFormed ∧
      C.size ≤ 32 * (π.lines + 1) ^ 3 + 4 ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ i : Fin m, v (p i) = a i) → A.classicalEval v = false → C.eval a = false) ∧
      (∀ (a : Assignment m) (v : Nat → Bool),
        (∀ j : Fin m, v (q j) = !(a j)) → B.classicalEval v = false → C.eval a = true) :=
  glFrege_monotone_interpolation p q hp_inj hpq A B hA_bf hB_bf hqA hpB
    (kFrege_to_glFrege π)

/-! ## Section 4: Effective Modal Disjunction Property (`GL`, `K4`, `K`) -/

private def findFormIdxAux (φ : ModalForm) (idx : Nat) : List ModalFregeNode → Option Nat
  | [] => none
  | nd :: nds => if nd.1 = φ then some idx else findFormIdxAux φ (idx + 1) nds

private def findFormIdx (nodes : List ModalFregeNode) (φ : ModalForm) : Option Nat :=
  findFormIdxAux φ 0 nodes

private theorem findFormIdxAux_spec (φ : ModalForm) :
    ∀ (nodes : List ModalFregeNode) (idx j : Nat),
      findFormIdxAux φ idx nodes = some j →
      idx ≤ j ∧ j - idx < nodes.length ∧ (nodes.getD (j - idx) (.bot, false)).1 = φ
  | [], _, _, h => by simp [findFormIdxAux] at h
  | nd :: nds, idx, j, h => by
      dsimp only [findFormIdxAux] at h
      by_cases heq : nd.1 = φ
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [heq]
      · simp only [heq, ↓reduceIte] at h
        obtain ⟨hle, hlt, hnd⟩ := findFormIdxAux_spec φ nds (idx + 1) j h
        have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [hsub]
        simpa [List.getD_eq_getElem?_getD] using hnd

private theorem findFormIdxAux_complete (φ : ModalForm) :
    ∀ (nodes : List ModalFregeNode) (idx i : Nat),
      i < nodes.length → (nodes.getD i (.bot, false)).1 = φ →
      ∃ j, findFormIdxAux φ idx nodes = some j
  | [], _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | nd :: nds, idx, i, hi, heq => by
      dsimp only [findFormIdxAux]
      by_cases h0 : nd.1 = φ
      · exact ⟨idx, by simp [h0]⟩
      · simp only [h0, ↓reduceIte]
        cases i with
        | zero => simp at heq; exact absurd heq h0
        | succ i' =>
            simp only [List.length_cons] at hi
            exact findFormIdxAux_complete φ nds (idx + 1) i' (by omega)
              (by simpa [List.getD_eq_getElem?_getD] using heq)

private theorem findFormIdx_lt_some {nodes : List ModalFregeNode} {φ : ModalForm} {i : Nat}
    (h : findFormIdx nodes φ = some i) :
    i < nodes.length ∧ (nodes.getD i (.bot, false)).1 = φ := by
  obtain ⟨_, hlt, heq⟩ := findFormIdxAux_spec φ nodes 0 i h
  simpa using And.intro hlt heq

private theorem findFormIdx_eq_none_of_not_mem {nodes : List ModalFregeNode} {φ : ModalForm}
    (hmem : ∃ i < nodes.length, (nodes.getD i (.bot, false)).1 = φ) :
    ∃ idx, findFormIdx nodes φ = some idx := by
  rcases hmem with ⟨i, hi, heq⟩
  exact findFormIdxAux_complete φ nodes 0 i hi heq

private theorem getD_append_left_fst (xs ys : List ModalFregeNode) {i : Nat}
    (hi : i < xs.length) :
    ((xs ++ ys).getD i (.bot, false)).1 = (xs.getD i (.bot, false)).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_singleton_last_fst (xs : List ModalFregeNode) (x : ModalFregeNode) :
    ((xs ++ [x]).getD xs.length (.bot, false)).1 = x.1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem mp_node_fst (prev : List ModalFregeNode) (u₀ u₁ : Nat) {α β : ModalForm}
    (h0 : (prev.getD u₀ (.bot, false)).1 = .imp α β) :
    ((ModalFregeStep.mp u₀ u₁).node prev).1 = β := by
  dsimp only [ModalFregeStep.node]
  rw [h0]

private theorem mp_isValid_of_forms (L : ModalLogic) (Γ : List ModalForm)
    (prev : List ModalFregeNode) {u₀ u₁ : Nat} {α β : ModalForm}
    (hu₀ : u₀ < prev.length) (hu₁ : u₁ < prev.length)
    (h0 : (prev.getD u₀ (.bot, false)).1 = .imp α β)
    (h1 : (prev.getD u₁ (.bot, false)).1 = α) :
    (ModalFregeStep.mp u₀ u₁).isValid L Γ prev = true := by
  dsimp only [ModalFregeStep.isValid]
  rw [h0, h1]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hu₀, hu₁⟩, trivial⟩

private def ModalTaggedRule.allowedIn (L : ModalLogic) : ModalTaggedRule → Bool
  | .necRule _ => true
  | .kRule α β => ModalAxiom.allowed L (.k α β)
  | .fourRule α => ModalAxiom.allowed L (.four α)
  | .lobRule α => ModalAxiom.allowed L (.lob α)
  | .botRule => true

private def replayTaggedRule (L : ModalLogic) (acc : List ModalFregeStep) :
    ModalTaggedRule → List ModalFregeStep
  | .necRule _ => acc
  | .botRule => acc
  | .kRule α β =>
      let nodes := modalFregeRun [] acc
      match findFormIdx nodes (.box (.imp α β)), findFormIdx nodes (.box α) with
      | some i0, some i1 =>
          let c := nodes.length
          acc ++ [.ax (.k α β), .mp c i0, .mp (c + 1) i1]
      | _, _ => acc
  | .fourRule α =>
      match ModalAxiom.allowed L (.four α) with
      | false => acc
      | true =>
          let nodes := modalFregeRun [] acc
          match findFormIdx nodes (.box α) with
          | some i0 =>
              let c := nodes.length
              acc ++ [.ax (.four α), .mp c i0]
          | none => acc
  | .lobRule α =>
      match ModalAxiom.allowed L (.lob α) with
      | false => acc
      | true =>
          let nodes := modalFregeRun [] acc
          match findFormIdx nodes (.box (.imp (.box α) α)) with
          | some i0 =>
              let c := nodes.length
              acc ++ [.ax (.lob α), .mp c i0]
          | none => acc

private theorem replayTaggedRule_length_le (L : ModalLogic) (acc : List ModalFregeStep)
    (tr : ModalTaggedRule) : acc.length ≤ (replayTaggedRule L acc tr).length := by
  cases tr with
  | necRule _ => exact Nat.le_refl _
  | botRule => exact Nat.le_refl _
  | kRule α β =>
      dsimp only [replayTaggedRule]
      split <;> simp
  | fourRule α =>
      dsimp only [replayTaggedRule]
      cases ModalAxiom.allowed L (.four α) with
      | false => exact Nat.le_refl _
      | true => dsimp only; split <;> simp
  | lobRule α =>
      dsimp only [replayTaggedRule]
      cases ModalAxiom.allowed L (.lob α) with
      | false => exact Nat.le_refl _
      | true => dsimp only; split <;> simp

private theorem replayTaggedRule_spec (L : ModalLogic) (π_nodes : List ModalFregeNode)
    (acc : List ModalFregeStep)
    (hv : modalFregeStepsValid L [] [] acc = true)
    (hne : acc ≠ [])
    (hpre : ∀ nd ∈ π_nodes, ∃ i < (modalFregeRun [] acc).length,
      ((modalFregeRun [] acc).getD i (.bot, false)).1 = nd.1)
    (tr : ModalTaggedRule)
    (hall : tr.allowedIn L = true)
    (htr_nec : ∀ inner, tr = .necRule inner → ∃ nd ∈ π_nodes, nd.1 = .box inner) :
    let acc' := replayTaggedRule L acc tr
    modalFregeStepsValid L [] [] acc' = true ∧
    acc' ≠ [] ∧
    acc'.length ≤ acc.length + 3 ∧
    (∀ i < (modalFregeRun [] acc).length,
      (modalFregeRun [] acc').getD i (.bot, false) =
        (modalFregeRun [] acc).getD i (.bot, false)) ∧
    ((∀ θ ∈ tr.toRule.hyps, ∃ i < (modalFregeRun [] acc).length,
        ((modalFregeRun [] acc).getD i (.bot, false)).1 = θ) →
      ∃ j < (modalFregeRun [] acc').length,
        ((modalFregeRun [] acc').getD j (.bot, false)).1 = tr.toRule.conc) := by
  cases tr with
  | necRule c =>
      dsimp only [replayTaggedRule]
      refine ⟨hv, hne, by omega, fun _ _ => rfl, fun _ => ?_⟩
      obtain ⟨nd, hnd, hndc⟩ := htr_nec c rfl
      obtain ⟨i, hi, hieq⟩ := hpre nd hnd
      exact ⟨i, hi, hieq.trans hndc⟩
  | botRule =>
      dsimp only [replayTaggedRule]
      refine ⟨hv, hne, by omega, fun _ _ => rfl, fun hhyps => ?_⟩
      exact hhyps .bot List.mem_cons_self
  | fourRule α =>
      have haL : ModalAxiom.allowed L (.four α) = true := hall
      dsimp only [replayTaggedRule]
      rw [haL]
      dsimp only
      cases hf : findFormIdx (modalFregeRun [] acc) (.box α) with
      | none =>
          dsimp only
          refine ⟨hv, hne, by omega, fun _ _ => rfl, fun hhyps => ?_⟩
          exfalso
          obtain ⟨idx, hidx⟩ := findFormIdx_eq_none_of_not_mem (hhyps (.box α) List.mem_cons_self)
          rw [hf] at hidx; cases hidx
      | some i0 =>
          dsimp only
          obtain ⟨hi0, h0eq⟩ := findFormIdx_lt_some hf
          let nodes := modalFregeRun [] acc
          let c := nodes.length
          let s0 : ModalFregeStep := .ax (.four α)
          let s1 : ModalFregeStep := .mp c i0
          let p1 := nodes ++ [s0.node nodes]
          let p2 := p1 ++ [s1.node p1]
          have hv0 : s0.isValid L [] nodes = true := haL
          have hp1_len : p1.length = c + 1 := by simp [p1, c]
          have hg1_c : (p1.getD c (.bot, false)).1 = .imp (.box α) (.box (.box α)) :=
            getD_append_singleton_last_fst nodes (s0.node nodes)
          have hg1_i0 : (p1.getD i0 (.bot, false)).1 = .box α :=
            (getD_append_left_fst nodes [s0.node nodes] hi0).trans h0eq
          have hv1 : s1.isValid L [] p1 = true :=
            mp_isValid_of_forms L [] p1 (by rw [hp1_len]; omega)
              (by rw [hp1_len]; have : i0 < c := hi0; omega) hg1_c hg1_i0
          have hv' : modalFregeStepsValid L [] [] (acc ++ [s0, s1]) = true := by
            rw [modalFregeStepsValid_append, hv, Bool.true_and, modalFregeStepsValid,
              modalFregeStepsValid, modalFregeStepsValid]
            simp only [Bool.and_eq_true, Bool.and_true]
            exact ⟨hv0, hv1⟩
          have hrun' : modalFregeRun [] (acc ++ [s0, s1]) = p2 := by
            rw [modalFregeRun_append]
            rfl
          refine ⟨hv', by intro h; simp at h, by simp, fun i hi => ?_, fun _ => ?_⟩
          · rw [modalFregeRun_append]
            exact modalFregeRun_getD_prefix (modalFregeRun [] acc) [s0, s1] hi
          · refine ⟨c + 1, ?_, ?_⟩
            · rw [hrun']; simp [p2, hp1_len]
            · rw [hrun']
              have hs1_eq : p2 = p1 ++ [s1.node p1] := rfl
              rw [hs1_eq, ← hp1_len, getD_append_singleton_last_fst p1 (s1.node p1)]
              exact mp_node_fst p1 c i0 hg1_c
  | lobRule α =>
      have haL : ModalAxiom.allowed L (.lob α) = true := hall
      dsimp only [replayTaggedRule]
      rw [haL]
      dsimp only
      cases hf : findFormIdx (modalFregeRun [] acc) (.box (.imp (.box α) α)) with
      | none =>
          dsimp only
          refine ⟨hv, hne, by omega, fun _ _ => rfl, fun hhyps => ?_⟩
          exfalso
          obtain ⟨idx, hidx⟩ := findFormIdx_eq_none_of_not_mem
            (hhyps (.box (.imp (.box α) α)) List.mem_cons_self)
          rw [hf] at hidx; cases hidx
      | some i0 =>
          dsimp only
          obtain ⟨hi0, h0eq⟩ := findFormIdx_lt_some hf
          let nodes := modalFregeRun [] acc
          let c := nodes.length
          let s0 : ModalFregeStep := .ax (.lob α)
          let s1 : ModalFregeStep := .mp c i0
          let p1 := nodes ++ [s0.node nodes]
          let p2 := p1 ++ [s1.node p1]
          have hv0 : s0.isValid L [] nodes = true := haL
          have hp1_len : p1.length = c + 1 := by simp [p1, c]
          have hg1_c : (p1.getD c (.bot, false)).1 = .imp (.box (.imp (.box α) α)) (.box α) :=
            getD_append_singleton_last_fst nodes (s0.node nodes)
          have hg1_i0 : (p1.getD i0 (.bot, false)).1 = .box (.imp (.box α) α) :=
            (getD_append_left_fst nodes [s0.node nodes] hi0).trans h0eq
          have hv1 : s1.isValid L [] p1 = true :=
            mp_isValid_of_forms L [] p1 (by rw [hp1_len]; omega)
              (by rw [hp1_len]; have : i0 < c := hi0; omega) hg1_c hg1_i0
          have hv' : modalFregeStepsValid L [] [] (acc ++ [s0, s1]) = true := by
            rw [modalFregeStepsValid_append, hv, Bool.true_and, modalFregeStepsValid,
              modalFregeStepsValid, modalFregeStepsValid]
            simp only [Bool.and_eq_true, Bool.and_true]
            exact ⟨hv0, hv1⟩
          have hrun' : modalFregeRun [] (acc ++ [s0, s1]) = p2 := by
            rw [modalFregeRun_append]
            rfl
          refine ⟨hv', by intro h; simp at h, by simp, fun i hi => ?_, fun _ => ?_⟩
          · rw [modalFregeRun_append]
            exact modalFregeRun_getD_prefix (modalFregeRun [] acc) [s0, s1] hi
          · refine ⟨c + 1, ?_, ?_⟩
            · rw [hrun']; simp [p2, hp1_len]
            · rw [hrun']
              have hs1_eq : p2 = p1 ++ [s1.node p1] := rfl
              rw [hs1_eq, ← hp1_len, getD_append_singleton_last_fst p1 (s1.node p1)]
              exact mp_node_fst p1 c i0 hg1_c
  | kRule α β =>
      have haL : ModalAxiom.allowed L (.k α β) = true := hall
      dsimp only [replayTaggedRule]
      cases hf0 : findFormIdx (modalFregeRun [] acc) (.box (.imp α β)) with
      | none =>
          dsimp only
          refine ⟨hv, hne, by omega, fun _ _ => rfl, fun hhyps => ?_⟩
          exfalso
          obtain ⟨idx, hidx⟩ := findFormIdx_eq_none_of_not_mem
            (hhyps (.box (.imp α β)) List.mem_cons_self)
          rw [hf0] at hidx; cases hidx
      | some i0 =>
          cases hf1 : findFormIdx (modalFregeRun [] acc) (.box α) with
          | none =>
              dsimp only
              refine ⟨hv, hne, by omega, fun _ _ => rfl, fun hhyps => ?_⟩
              exfalso
              obtain ⟨idx, hidx⟩ := findFormIdx_eq_none_of_not_mem
                (hhyps (.box α) (List.mem_cons_of_mem _ List.mem_cons_self))
              rw [hf1] at hidx; cases hidx
          | some i1 =>
              dsimp only
              obtain ⟨hi0, h0eq⟩ := findFormIdx_lt_some hf0
              obtain ⟨hi1, h1eq⟩ := findFormIdx_lt_some hf1
              let nodes := modalFregeRun [] acc
              let c := nodes.length
              let s0 : ModalFregeStep := .ax (.k α β)
              let s1 : ModalFregeStep := .mp c i0
              let s2 : ModalFregeStep := .mp (c + 1) i1
              let p1 := nodes ++ [s0.node nodes]
              let p2 := p1 ++ [s1.node p1]
              let p3 := p2 ++ [s2.node p2]
              have hv0 : s0.isValid L [] nodes = true := haL
              have hp1_len : p1.length = c + 1 := by simp [p1, c]
              have hp2_len : p2.length = c + 2 := by simp [p2, hp1_len]
              have hg1_c : (p1.getD c (.bot, false)).1 =
                  .imp (.box (.imp α β)) (.imp (.box α) (.box β)) :=
                getD_append_singleton_last_fst nodes (s0.node nodes)
              have hg1_i0 : (p1.getD i0 (.bot, false)).1 = .box (.imp α β) :=
                (getD_append_left_fst nodes [s0.node nodes] hi0).trans h0eq
              have hv1 : s1.isValid L [] p1 = true :=
                mp_isValid_of_forms L [] p1 (by rw [hp1_len]; omega)
                  (by rw [hp1_len]; have : i0 < c := hi0; omega) hg1_c hg1_i0
              have hg2_c1 : (p2.getD (c + 1) (.bot, false)).1 = .imp (.box α) (.box β) := by
                have hlast := getD_append_singleton_last_fst p1 (s1.node p1)
                rw [hp1_len] at hlast
                exact hlast.trans (mp_node_fst p1 c i0 hg1_c)
              have hg2_i1 : (p2.getD i1 (.bot, false)).1 = .box α := by
                have hi1_p1 : i1 < p1.length := by rw [hp1_len]; have : i1 < c := hi1; omega
                exact (getD_append_left_fst p1 [s1.node p1] hi1_p1).trans
                  ((getD_append_left_fst nodes [s0.node nodes] hi1).trans h1eq)
              have hv2 : s2.isValid L [] p2 = true :=
                mp_isValid_of_forms L [] p2 (by rw [hp2_len]; omega)
                  (by rw [hp2_len]; have : i1 < c := hi1; omega) hg2_c1 hg2_i1
              have hv' : modalFregeStepsValid L [] [] (acc ++ [s0, s1, s2]) = true := by
                rw [modalFregeStepsValid_append, hv, Bool.true_and, modalFregeStepsValid,
                  modalFregeStepsValid, modalFregeStepsValid, modalFregeStepsValid]
                simp only [Bool.and_eq_true, Bool.and_true]
                exact ⟨hv0, hv1, hv2⟩
              have hrun' : modalFregeRun [] (acc ++ [s0, s1, s2]) = p3 := by
                rw [modalFregeRun_append]
                rfl
              refine ⟨hv', by intro h; simp at h, by simp, fun i hi => ?_, fun _ => ?_⟩
              · rw [modalFregeRun_append]
                exact modalFregeRun_getD_prefix (modalFregeRun [] acc) [s0, s1, s2] hi
              · refine ⟨c + 2, ?_, ?_⟩
                · rw [hrun']; simp [p3, hp2_len]
                · rw [hrun']
                  have hs2_eq : p3 = p2 ++ [s2.node p2] := rfl
                  rw [hs2_eq, ← hp2_len, getD_append_singleton_last_fst p2 (s2.node p2)]
                  exact mp_node_fst p2 (c + 1) i1 hg2_c1

private def replayRound (L : ModalLogic) (acc : List ModalFregeStep) :
    List ModalTaggedRule → List ModalFregeStep
  | [] => acc
  | tr :: trs => replayRound L (replayTaggedRule L acc tr) trs

private theorem replayRound_length_le (L : ModalLogic) (ts : List ModalTaggedRule) :
    ∀ acc : List ModalFregeStep, acc.length ≤ (replayRound L acc ts).length := by
  induction ts with
  | nil => intro acc; exact Nat.le_refl _
  | cons tr trs ih =>
      intro acc
      exact Nat.le_trans (replayTaggedRule_length_le L acc tr) (ih _)

private def replayRounds (L : ModalLogic) (tagged : List ModalTaggedRule)
    (acc : List ModalFregeStep) : Nat → List ModalFregeStep
  | 0 => acc
  | k + 1 => replayRound L (replayRounds L tagged acc k) tagged

private theorem modalPiRules_getD_core {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) {v : Nat} (hv_core : v < (modalTaggedAux [] π.steps).length) :
    (modalPiRules π).getD v botLoopRule =
      ((modalTaggedAux [] π.steps).getD v .botRule).toRule := by
  have hlen1 : v < (List.map ModalTaggedRule.toRule (modalTaggedAux [] π.steps)).length := by
    simpa using hv_core
  simp only [modalPiRules, modalCoreRulesAux, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlen1, List.getElem?_map, List.getElem?_eq_getElem hv_core,
    Option.map_some, Option.getD_some]
  rfl

private theorem modalPiRules_getD_bot {L : ModalLogic} {Γ : List ModalForm} {goal : ModalForm}
    (π : ModalFrege L Γ goal) {v : Nat} (hv : v < (modalPiRules π).length)
    (hv_ge : (modalTaggedAux [] π.steps).length ≤ v) :
    (modalPiRules π).getD v botLoopRule = botLoopRule := by
  have hlen1 : (List.map ModalTaggedRule.toRule (modalTaggedAux [] π.steps)).length ≤ v := by
    simpa using hv_ge
  have hrep : v - (List.map ModalTaggedRule.toRule (modalTaggedAux [] π.steps)).length <
      π.steps.length + 1 := by
    rw [modalPiRules_length, ModalFrege.lines] at hv
    rw [List.length_map, modalTaggedAux_length]
    omega
  simp only [modalPiRules, modalCoreRulesAux, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hlen1, List.getElem?_replicate]
  simp only [hrep, ↓reduceIte, Option.getD_some]

private theorem modalTaggedAux_nec_mem (ss : List ModalFregeStep) (prev : List ModalFregeNode)
    (inner : ModalForm) (hc : ModalTaggedRule.necRule inner ∈ modalTaggedAux prev ss) :
    ∃ nd ∈ modalFregeRun prev ss, nd.1 = .box inner := by
  induction ss generalizing prev with
  | nil => simp [modalTaggedAux] at hc
  | cons s ss ih =>
      simp only [modalTaggedAux, List.mem_cons] at hc
      rcases hc with hhd | htl
      · cases s with
        | nec u =>
            injection hhd with hc_eq
            refine ⟨(ModalFregeStep.nec u).node prev, ?_, ?_⟩
            · have hlen : prev.length < (modalFregeRun (prev ++ [(ModalFregeStep.nec u).node prev])
                  ss).length := by
                rw [modalFregeRun_length, List.length_append, List.length_singleton]; omega
              have hget := modalFregeRun_getD_prefix (prev ++ [(ModalFregeStep.nec u).node prev]) ss
                (k := prev.length) (by simp)
              have heq_nd : (prev ++ [(ModalFregeStep.nec u).node prev]).getD prev.length
                  (.bot, false) = (ModalFregeStep.nec u).node prev := by
                simp [List.getD_eq_getElem?_getD]
              rw [← heq_nd, ← hget]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
              exact List.getElem_mem hlen
            · dsimp only [ModalFregeStep.node]; rw [hc_eq]
        | hyp _ => cases hhd
        | propTaut _ => cases hhd
        | ax a => cases a <;> cases hhd
        | mp _ _ => cases hhd
      · exact ih (prev ++ [s.node prev]) htl

private theorem modalTaggedAux_allowedIn (L : ModalLogic) (ss : List ModalFregeStep)
    (prev : List ModalFregeNode) (hv : modalFregeStepsValid L [] prev ss = true) :
    ∀ tr ∈ modalTaggedAux prev ss, tr.allowedIn L = true := by
  induction ss generalizing prev with
  | nil =>
      intro tr htr
      simp [modalTaggedAux] at htr
  | cons s ss ih =>
      rw [modalFregeStepsValid, Bool.and_eq_true] at hv
      intro tr htr
      simp only [modalTaggedAux, List.mem_cons] at htr
      rcases htr with rfl | htl
      · cases s with
        | hyp _ => rfl
        | propTaut _ => rfl
        | nec _ => rfl
        | mp _ _ => rfl
        | ax a =>
            cases a with
            | k _ _ => exact hv.1
            | four _ => exact hv.1
            | lob _ => exact hv.1
            | t _ => rfl
      · exact ih (prev ++ [s.node prev]) hv.2 tr htl

private theorem replayRound_spec (L : ModalLogic) (π_nodes : List ModalFregeNode) :
    ∀ (sub : List ModalTaggedRule) (acc : List ModalFregeStep),
      (∀ tr ∈ sub, tr.allowedIn L = true) →
      (∀ tr ∈ sub, ∀ inner, tr = .necRule inner → ∃ nd ∈ π_nodes, nd.1 = .box inner) →
      modalFregeStepsValid L [] [] acc = true →
      acc ≠ [] →
      (∀ nd ∈ π_nodes, ∃ i < (modalFregeRun [] acc).length,
        ((modalFregeRun [] acc).getD i (.bot, false)).1 = nd.1) →
      let acc' := replayRound L acc sub
      modalFregeStepsValid L [] [] acc' = true ∧
      acc' ≠ [] ∧
      acc'.length ≤ acc.length + 3 * sub.length ∧
      (∀ i < (modalFregeRun [] acc).length,
        (modalFregeRun [] acc').getD i (.bot, false) =
          (modalFregeRun [] acc).getD i (.bot, false)) ∧
      (∀ tr ∈ sub,
        (∀ θ ∈ tr.toRule.hyps, ∃ i < (modalFregeRun [] acc).length,
          ((modalFregeRun [] acc).getD i (.bot, false)).1 = θ) →
        ∃ j < (modalFregeRun [] acc').length,
          ((modalFregeRun [] acc').getD j (.bot, false)).1 = tr.toRule.conc) := by
  intro sub
  induction sub with
  | nil =>
      intro acc _ _ hv hne _
      exact ⟨hv, hne, by simp [replayRound], fun _ _ => rfl,
        fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons tr sub ih =>
      intro acc hall hnec hv hne hpre
      have h1 := replayTaggedRule_spec L π_nodes acc hv hne hpre tr
        (hall tr List.mem_cons_self) (fun c hc => hnec tr List.mem_cons_self c hc)
      rcases h1 with ⟨hv1, hne1, hlen1, hpref1, hconc1⟩
      have hacc1_le : acc.length ≤ (replayTaggedRule L acc tr).length :=
        replayTaggedRule_length_le L acc tr
      have hrun_le1 : (modalFregeRun [] acc).length ≤
          (modalFregeRun [] (replayTaggedRule L acc tr)).length := by
        rw [modalFregeRun_length, modalFregeRun_length, List.length_nil, Nat.zero_add, Nat.zero_add]
        exact hacc1_le
      have hpre1 : ∀ nd ∈ π_nodes, ∃ i < (modalFregeRun [] (replayTaggedRule L acc tr)).length,
          ((modalFregeRun [] (replayTaggedRule L acc tr)).getD i (.bot, false)).1 = nd.1 := by
        intro nd hnd
        obtain ⟨i, hi, heq⟩ := hpre nd hnd
        refine ⟨i, Nat.lt_of_lt_of_le hi hrun_le1, ?_⟩
        rw [hpref1 i hi, heq]
      have h2 := ih (replayTaggedRule L acc tr)
        (fun t ht => hall t (List.mem_cons_of_mem _ ht))
        (fun t ht c hc => hnec t (List.mem_cons_of_mem _ ht) c hc) hv1 hne1 hpre1
      rcases h2 with ⟨hv2, hne2, hlen2, hpref2, hconc2⟩
      have hrun_le2 : (modalFregeRun [] (replayTaggedRule L acc tr)).length ≤
          (modalFregeRun [] (replayRound L (replayTaggedRule L acc tr) sub)).length := by
        rw [modalFregeRun_length, modalFregeRun_length, List.length_nil, Nat.zero_add, Nat.zero_add]
        exact replayRound_length_le L sub (replayTaggedRule L acc tr)
      refine ⟨hv2, hne2, by simp only [replayRound, List.length_cons] at hlen2 ⊢; omega,
        fun i hi => ?_, fun t ht hhyps => ?_⟩
      · have hi1 : i < (modalFregeRun [] (replayTaggedRule L acc tr)).length :=
          Nat.lt_of_lt_of_le hi hrun_le1
        change (modalFregeRun [] (replayRound L (replayTaggedRule L acc tr) sub)).getD i
            (.bot, false) = (modalFregeRun [] acc).getD i (.bot, false)
        rw [hpref2 i hi1, hpref1 i hi]
      · simp only [replayRound]
        rcases List.mem_cons.mp ht with rfl | htsub
        · obtain ⟨j, hj, hjeq⟩ := hconc1 hhyps
          refine ⟨j, Nat.lt_of_lt_of_le hj hrun_le2, ?_⟩
          rw [hpref2 j hj, hjeq]
        · refine hconc2 t htsub (fun θ hθ => ?_)
          obtain ⟨i, hi, hieq⟩ := hhyps θ hθ
          exact ⟨i, Nat.lt_of_lt_of_le hi hrun_le1, (hpref1 i hi).symm ▸ hieq⟩

private theorem replayRounds_length_ge (L : ModalLogic) (tagged : List ModalTaggedRule)
    (base : List ModalFregeStep) : ∀ k, base.length ≤ (replayRounds L tagged base k).length
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (replayRounds_length_ge L tagged base k) (replayRound_length_le L tagged _)

private theorem replayRounds_spec {L : ModalLogic} {goal : ModalForm}
    (π : ModalFrege L [] goal) (k : Nat) :
    let tagged := modalTaggedAux [] π.steps
    let rules := modalPiRules π
    let acc := replayRounds L tagged π.steps k
    modalFregeStepsValid L [] [] acc = true ∧
    acc ≠ [] ∧
    acc.length ≤ π.steps.length + 3 * k * π.steps.length ∧
    (∀ i < (modalFregeRun [] π.steps).length,
      (modalFregeRun [] acc).getD i (.bot, false) =
        (modalFregeRun [] π.steps).getD i (.bot, false)) ∧
    (∀ v : Nat, v < tagged.length →
      (clPiIter rules (fun _ => false) k).getD v false = true →
      ∃ j < (modalFregeRun [] acc).length,
        ((modalFregeRun [] acc).getD j (.bot, false)).1 =
          (rules.getD v botLoopRule).conc) := by
  induction k with
  | zero =>
      refine ⟨π.valid, π.nonempty, by simp [replayRounds], fun _ _ => rfl, fun v _ hact => ?_⟩
      simp [clPiIter] at hact
  | succ k ih =>
      rcases ih with ⟨hv, hne, hlen, hpref_π, hinv⟩
      let tagged := modalTaggedAux [] π.steps
      let rules := modalPiRules π
      have htag_len : tagged.length = π.steps.length := modalTaggedAux_length [] π.steps
      have hrules_len : rules.length = 2 * π.lines + 1 := modalPiRules_length π
      have hall : ∀ tr ∈ tagged, tr.allowedIn L = true :=
        modalTaggedAux_allowedIn L π.steps [] π.valid
      have hnec : ∀ tr ∈ tagged, ∀ inner, tr = .necRule inner →
          ∃ nd ∈ modalFregeRun [] π.steps, nd.1 = .box inner :=
        fun tr htr inner hc => modalTaggedAux_nec_mem π.steps [] inner (hc ▸ htr)
      have hpre : ∀ nd ∈ modalFregeRun [] π.steps,
          ∃ i < (modalFregeRun [] (replayRounds L tagged π.steps k)).length,
            ((modalFregeRun [] (replayRounds L tagged π.steps k)).getD i (.bot, false)).1 =
              nd.1 := by
        intro nd hnd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
        have hrun_le_π : (modalFregeRun [] π.steps).length ≤
            (modalFregeRun [] (replayRounds L tagged π.steps k)).length := by
          simp only [modalFregeRun_length, List.length_nil, Nat.zero_add]
          exact replayRounds_length_ge L tagged π.steps k
        refine ⟨i, Nat.lt_of_lt_of_le hi hrun_le_π, ?_⟩
        rw [hpref_π i hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hr := replayRound_spec L (modalFregeRun [] π.steps) tagged
        (replayRounds L tagged π.steps k) hall hnec hv hne hpre
      rcases hr with ⟨hv', hne', hlen', hpref', hconc'⟩
      have hrun_le' : (modalFregeRun [] (replayRounds L tagged π.steps k)).length ≤
          (modalFregeRun [] (replayRound L (replayRounds L tagged π.steps k) tagged)).length := by
        simp only [modalFregeRun_length, List.length_nil, Nat.zero_add]
        exact replayRound_length_le L tagged _
      have hpref_π' : ∀ i < (modalFregeRun [] π.steps).length,
          (modalFregeRun [] (replayRounds L tagged π.steps (k + 1))).getD i (.bot, false) =
            (modalFregeRun [] π.steps).getD i (.bot, false) := by
        intro i hi
        have hi_k : i < (modalFregeRun [] (replayRounds L tagged π.steps k)).length := by
          simp only [modalFregeRun_length, List.length_nil, Nat.zero_add] at hi ⊢
          exact Nat.lt_of_lt_of_le hi (replayRounds_length_ge L tagged π.steps k)
        change (modalFregeRun [] (replayRound L (replayRounds L tagged π.steps k) tagged)).getD i
            (.bot, false) = (modalFregeRun [] π.steps).getD i (.bot, false)
        rw [hpref' i hi_k, hpref_π i hi]
      have hlen_bound : (replayRounds L tagged π.steps (k + 1)).length ≤
          π.steps.length + 3 * (k + 1) * π.steps.length := by
        have hlen_d : (replayRounds L tagged π.steps k).length ≤
            π.steps.length + 3 * k * π.steps.length := hlen
        change (replayRound L (replayRounds L tagged π.steps k) tagged).length ≤ _
        rw [htag_len] at hlen'
        have hmul : 3 * (k + 1) * π.steps.length =
            3 * k * π.steps.length + 3 * π.steps.length := by
          ring
        omega
      refine ⟨hv', hne', hlen_bound, hpref_π', fun v hv_lt hact => ?_⟩
      change (clPiStep rules (fun _ => false)
        (clPiIter rules (fun _ => false) k)).getD v false = true at hact
      have hv_pi : v < rules.length := by
        rw [hrules_len, ModalFrege.lines, htag_len] at *; omega
      simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hv_pi, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem hv_pi, Bool.or_eq_true, List.all_eq_true] at hact
      have hget_pi : rules.getD v botLoopRule = rules[v]'hv_pi := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_pi]
      rw [hget_pi]
      rcases hact with hprev_act | hhyps_act
      · obtain ⟨j, hj, hjeq⟩ := hinv v hv_lt
          (by rw [List.getD_eq_getElem?_getD]; exact hprev_act)
        refine ⟨j, Nat.lt_of_lt_of_le hj hrun_le', ?_⟩
        change ((modalFregeRun []
          (replayRound L (replayRounds L tagged π.steps k) tagged)).getD j (.bot, false)).1 = _
        rw [hpref' j hj, hjeq]
        exact congrArg ClPiRule.conc hget_pi
      · have hpi_eq : rules[v]'hv_pi = (tagged[v]'hv_lt).toRule := by
          have hv1 : rules[v]'hv_pi = (modalPiRules π).getD v botLoopRule := by
            simp [rules, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_pi]
          have hv2 : tagged[v]'hv_lt = (modalTaggedAux [] π.steps).getD v .botRule := by
            simp [tagged, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt]
          rw [hv1, hv2]
          exact modalPiRules_getD_core π hv_lt
        have hconc_r := hconc' (tagged[v]'hv_lt) (List.getElem_mem hv_lt) (fun θ hθ => ?_)
        · rw [hpi_eq]
          exact hconc_r
        · have hin := hhyps_act θ (hpi_eq ▸ hθ)
          simp only [clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at hin
          rcases hin with hfalse | ⟨u, hu, hu_and⟩
          · cases hfalse
          · rw [List.getElem?_eq_getElem hu, Bool.and_eq_true, decide_eq_true_eq] at hu_and
            have hu_act : (clPiIter rules (fun _ => false) k).getD u false = true :=
              hu_and.1
            have hu_conc : (rules[u]'hu).conc = θ := hu_and.2
            by_cases hu_tag : u < tagged.length
            · obtain ⟨j, hj, hjeq⟩ := hinv u hu_tag hu_act
              have hget_u : rules.getD u botLoopRule = rules[u]'hu := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
              rw [hget_u] at hjeq
              exact ⟨j, hj, hjeq.trans hu_conc⟩
            · exfalso
              have hnot_bot : ∀ m (w : Nat) (hw : w < rules.length),
                  (clPiIter rules (fun _ => false) m).getD w false = true →
                  (rules[w]'hw).conc ≠ .bot := by
                intro m
                induction m with
                | zero => intro w hw hm; simp [clPiIter] at hm
                | succ m ihm =>
                    intro w hw hm
                    dsimp only [clPiIter] at hm
                    simp only [clPiStep, List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_range hw, Option.map_some, Option.getD_some,
                      List.getElem?_eq_getElem hw, Bool.or_eq_true, List.all_eq_true] at hm
                    rcases hm with hm_prev | hm_hyps
                    · exact ihm w hw (by rw [List.getD_eq_getElem?_getD]; exact hm_prev)
                    · intro hbot
                      by_cases hw_tag : w < tagged.length
                      · have heq_w : rules[w]'hw = (tagged[w]'hw_tag).toRule := by
                          have hw1 : rules[w]'hw = (modalPiRules π).getD w botLoopRule := by
                            simp [rules, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
                          have hw2 : tagged[w]'hw_tag =
                              (modalTaggedAux [] π.steps).getD w .botRule := by
                            simp [tagged, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw_tag]
                          rw [hw1, hw2]
                          exact modalPiRules_getD_core π hw_tag
                        rw [heq_w] at hbot
                        cases hwt : tagged[w]'hw_tag with
                        | necRule _ => simp [hwt, ModalTaggedRule.toRule] at hbot
                        | kRule _ _ => simp [hwt, ModalTaggedRule.toRule] at hbot
                        | fourRule _ => simp [hwt, ModalTaggedRule.toRule] at hbot
                        | lobRule _ => simp [hwt, ModalTaggedRule.toRule] at hbot
                        | botRule =>
                            have hin_bot := hm_hyps .bot (by
                              rw [heq_w, hwt]; exact List.mem_cons_self)
                            simp only [clPiInSet, Bool.or_eq_true, List.any_eq_true,
                              List.mem_range] at hin_bot
                            rcases hin_bot with hf | ⟨z, hz, hz_and⟩
                            · cases hf
                            · rw [List.getElem?_eq_getElem hz, Bool.and_eq_true,
                                decide_eq_true_eq] at hz_and
                              exact ihm z hz hz_and.1 hz_and.2
                      · have heq_bot : rules[w]'hw = botLoopRule := by
                          have hw1 : rules[w]'hw = (modalPiRules π).getD w botLoopRule := by
                            simp [rules, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
                          rw [hw1]
                          exact modalPiRules_getD_bot π hw (Nat.le_of_not_lt hw_tag)
                        have hin_bot := hm_hyps .bot (by
                          rw [heq_bot]; exact List.mem_cons_self)
                        simp only [clPiInSet, Bool.or_eq_true, List.any_eq_true,
                          List.mem_range] at hin_bot
                        rcases hin_bot with hf | ⟨z, hz, hz_and⟩
                        · cases hf
                        · rw [List.getElem?_eq_getElem hz, Bool.and_eq_true,
                            decide_eq_true_eq] at hz_and
                          exact ihm z hz hz_and.1 hz_and.2
              have hu_ge : tagged.length ≤ u := Nat.le_of_not_lt hu_tag
              have hconc_bot : (rules[u]'hu).conc = .bot := by
                have hu1 : rules[u]'hu = (modalPiRules π).getD u botLoopRule := by
                  simp [rules, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
                rw [hu1, modalPiRules_getD_bot π hu hu_ge]; rfl
              exact hnot_bot k u hu hu_act hconc_bot

private theorem modalFrege_evalWithAtomVal_clPi {L : ModalLogic} (hL : L ≠ .S4)
    {goal : ModalForm} (π : ModalFrege L [] goal) (P₀ : ModalForm → Bool) :
    goal.evalWithAtomVal (modalPiAtomVal (modalPiRules π) P₀) = true := by
  have hinv : ∀ (ss : List ModalFregeStep) (prev : List ModalFregeNode),
      modalFregeStepsValid L [] prev ss = true →
      (∀ r ∈ modalCoreRulesAux prev ss, r ∈ modalPiRules π) →
      (∀ i < prev.length,
        (prev.getD i (.bot, false)).1.evalWithAtomVal
          (modalPiAtomVal (modalPiRules π) P₀) = true) →
      ∀ i < (modalFregeRun prev ss).length,
        ((modalFregeRun prev ss).getD i (.bot, false)).1.evalWithAtomVal
          (modalPiAtomVal (modalPiRules π) P₀) = true := by
    intro ss
    induction ss with
    | nil => intro prev _ _ hprev i hi; exact hprev i hi
    | cons s ss ih =>
        intro prev hv hsub hprev i hi
        rw [modalFregeStepsValid, Bool.and_eq_true] at hv
        simp only [modalCoreRulesAux, modalTaggedAux, List.map_cons] at hsub
        have hsIn := hsub _ List.mem_cons_self
        apply ih (prev ++ [s.node prev]) hv.2 (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
          ?_ i hi
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hprev k hlt
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          cases s with
          | hyp _ => simp [ModalFregeStep.isValid] at hv
          | propTaut φ => exact (ModalForm.isPropTaut_iff φ).mp hv.1 _
          | ax a =>
              cases a with
              | t _ =>
                  cases L <;> simp [ModalFregeStep.isValid, ModalAxiom.allowed] at hv
                  exact absurd rfl hL
              | k α β =>
                  dsimp only [ModalFregeStep.node, ModalAxiom.formula, ModalForm.evalWithAtomVal,
                    modalPiAtomVal]
                  simp only [Bool.or_eq_true, Bool.not_eq_true']
                  cases h0 : clPiMem (modalPiRules π) P₀ (.box (.imp α β)) with
                  | false => exact Or.inl rfl
                  | true =>
                      right
                      cases h1 : clPiMem (modalPiRules π) P₀ (.box α) with
                      | false => exact Or.inl rfl
                      | true =>
                          right
                          dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
                          refine clPiMem_closed _ _
                            (⟨ModalForm.box β, [ModalForm.box (.imp α β), ModalForm.box α]⟩ :
                              ClPiRule ModalForm)
                            hsIn (fun θ hθ => ?_)
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
                          rcases hθ with rfl | rfl <;> assumption
              | four α =>
                  dsimp only [ModalFregeStep.node, ModalAxiom.formula, ModalForm.evalWithAtomVal,
                    modalPiAtomVal]
                  simp only [Bool.or_eq_true, Bool.not_eq_true']
                  cases h0 : clPiMem (modalPiRules π) P₀ (.box α) with
                  | false => exact Or.inl rfl
                  | true =>
                      right
                      dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
                      refine clPiMem_closed _ _
                        (⟨ModalForm.box (.box α), [ModalForm.box α]⟩ : ClPiRule ModalForm)
                        hsIn (fun θ hθ => ?_)
                      obtain rfl := List.mem_singleton.mp hθ
                      exact h0
              | lob α =>
                  dsimp only [ModalFregeStep.node, ModalAxiom.formula, ModalForm.evalWithAtomVal,
                    modalPiAtomVal]
                  simp only [Bool.or_eq_true, Bool.not_eq_true']
                  cases h0 : clPiMem (modalPiRules π) P₀ (.box (.imp (.box α) α)) with
                  | false => exact Or.inl rfl
                  | true =>
                      right
                      dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
                      refine clPiMem_closed _ _
                        (⟨ModalForm.box α, [ModalForm.box (.imp (.box α) α)]⟩ :
                          ClPiRule ModalForm)
                        hsIn (fun θ hθ => ?_)
                      obtain rfl := List.mem_singleton.mp hθ
                      exact h0
          | mp u₀ u₁ =>
              have hs := hv.1
              simp only [ModalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
              rcases hs with ⟨⟨hu₀, hu₁⟩, hm⟩
              dsimp only [ModalFregeStep.node]
              cases heq : (prev.getD u₀ (.bot, false)).1 with
              | var _ => rw [heq] at hm; cases hm
              | bot => rw [heq] at hm; cases hm
              | and _ _ => rw [heq] at hm; cases hm
              | or _ _ => rw [heq] at hm; cases hm
              | box _ => rw [heq] at hm; cases hm
              | imp α β =>
                  rw [heq] at hm
                  have hα_eq : (prev.getD u₁ (.bot, false)).1 = α := of_decide_eq_true hm
                  have h0 := hprev u₀ hu₀
                  have h1 := hprev u₁ hu₁
                  rw [heq] at h0
                  rw [hα_eq] at h1
                  simp only [ModalForm.evalWithAtomVal, Bool.or_eq_true, Bool.not_eq_true'] at h0
                  rcases h0 with hf | ht
                  · rw [h1] at hf; cases hf
                  · exact ht
          | nec u =>
              dsimp only [ModalFregeStep.node, ModalForm.evalWithAtomVal, modalPiAtomVal]
              dsimp only [modalStepTag, ModalTaggedRule.toRule] at hsIn
              exact clPiMem_closed _ _
                (⟨ModalForm.box (prev.getD u (.bot, false)).1, []⟩ : ClPiRule ModalForm)
                hsIn (fun _ h => False.elim (List.not_mem_nil h))
  have hlen : (modalFregeRun [] π.steps).length = π.steps.length := by
    rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hrun := hinv π.steps [] π.valid (modalCoreRulesAux_sub_modalPiRules π)
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) (by rw [hlen]; omega)
  rwa [π.last_form] at hrun

private def finishReplayProof {L : ModalLogic} {goal : ModalForm}
    (acc : List ModalFregeStep) (hv : modalFregeStepsValid L [] [] acc = true)
    (j : Nat) (hj : j < (modalFregeRun [] acc).length)
    (hjeq : ((modalFregeRun [] acc).getD j (.bot, false)).1 = goal) :
    { σ : ModalFrege L [] goal // σ.lines = acc.length + 2 } :=
  let nodes := modalFregeRun [] acc
  let c := nodes.length
  let s0 : ModalFregeStep := .propTaut (.imp goal goal)
  let s1 : ModalFregeStep := .mp c j
  have ht : (ModalForm.imp goal goal).isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    simp only [ModalForm.evalWithAtomVal, Bool.or_eq_true, Bool.not_eq_true']
    cases goal.evalWithAtomVal ρ <;> simp
  let p1 := nodes ++ [s0.node nodes]
  let p2 := p1 ++ [s1.node p1]
  have hp1_len : p1.length = c + 1 := by simp [p1, c]
  have hg1_c : (p1.getD c (.bot, false)).1 = .imp goal goal :=
    getD_append_singleton_last_fst nodes (s0.node nodes)
  have hg1_j : (p1.getD j (.bot, false)).1 = goal :=
    (getD_append_left_fst nodes [s0.node nodes] hj).trans hjeq
  have hv1 : s1.isValid L [] p1 = true :=
    mp_isValid_of_forms L [] p1 (by rw [hp1_len]; omega)
      (by rw [hp1_len]; have : j < c := hj; omega) hg1_c hg1_j
  ⟨{ steps := acc ++ [s0, s1]
     valid := by
       rw [modalFregeStepsValid_append, hv, Bool.true_and, modalFregeStepsValid,
         modalFregeStepsValid, modalFregeStepsValid]
       simp only [Bool.and_eq_true, Bool.and_true]
       exact ⟨ht, hv1⟩
     nonempty := by intro h; simp at h
     last_form := by
       have hlen : (acc ++ [s0, s1]).length = c + 2 := by
         have hrun_len : c = acc.length := by
           dsimp only [c, nodes]; rw [modalFregeRun_length, List.length_nil, Nat.zero_add]
         simp [hrun_len]
       have hrun' : modalFregeRun [] (acc ++ [s0, s1]) = p2 := by
         rw [modalFregeRun_append]
         rfl
       rw [hlen, hrun']
       have hs1_eq : p2 = p1 ++ [s1.node p1] := rfl
       have hsub1 : c + 2 - 1 = c + 1 := rfl
       rw [hs1_eq, hsub1, ← hp1_len, getD_append_singleton_last_fst p1 (s1.node p1)]
       exact mp_node_fst p1 c j hg1_c }, by simp [ModalFrege.lines]⟩

private theorem modalFrege_feasible_disjunction_core {L : ModalLogic} (hL : L ≠ .S4)
    {A B : ModalForm} (π : ModalFrege L [] (.or (.box A) (.box B))) :
    Nonempty { σ : ModalFrege L [] (.box A) // σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 } ∨
    Nonempty { σ : ModalFrege L [] (.box B) // σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 } := by
  let rules := modalPiRules π
  have hgoal := modalFrege_evalWithAtomVal_clPi hL π (fun _ => false)
  simp only [ModalForm.evalWithAtomVal, modalPiAtomVal, Bool.or_eq_true] at hgoal
  let tagged := modalTaggedAux [] π.steps
  have htag_len : tagged.length = π.steps.length := modalTaggedAux_length [] π.steps
  let rounds := rules.length
  let acc := replayRounds L tagged π.steps rounds
  obtain ⟨hv, _, hlen, _, hinv⟩ := replayRounds_spec π rounds
  have hrounds : rounds = 2 * π.lines + 1 := modalPiRules_length π
  have hcalc : π.steps.length + 3 * rounds * π.steps.length =
      6 * π.lines ^ 2 + 4 * π.lines := by
    rw [hrounds]
    dsimp only [ModalFrege.lines]
    ring
  rw [hcalc] at hlen
  have hbound : acc.length + 2 ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 :=
    Nat.add_le_add_right hlen 2
  have extractSide : ∀ φ : ModalForm,
      clPiMem rules (fun _ => false) (.box φ) = true →
      Nonempty { σ : ModalFrege L [] (.box φ) // σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 } := by
    intro φ hmem
    simp only [clPiMem, clPiInSet, Bool.or_eq_true, List.any_eq_true, List.mem_range] at hmem
    rcases hmem with hf | ⟨v, hv_lt, hu⟩
    · cases hf
    · rw [List.getElem?_eq_getElem hv_lt, Bool.and_eq_true, decide_eq_true_eq] at hu
      have hv_tag : v < tagged.length := by
        by_contra hge
        have hconc_bot : (rules[v]'hv_lt).conc = .bot := by
          have hv1 : rules[v]'hv_lt = (modalPiRules π).getD v botLoopRule := by
            simp [rules, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt]
          rw [hv1, modalPiRules_getD_bot π hv_lt (Nat.le_of_not_lt hge)]; rfl
        rw [hconc_bot] at hu
        cases hu.2
      obtain ⟨j, hj, hjeq⟩ := hinv v hv_tag hu.1
      have hget_pi : rules.getD v botLoopRule = rules[v]'hv_lt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt]
      rw [hget_pi] at hjeq
      have hconc : (rules[v]'hv_lt).conc = .box φ := hu.2
      obtain ⟨σ, hσ⟩ := finishReplayProof acc hv j hj (hjeq.trans hconc)
      exact ⟨⟨σ, by omega⟩⟩
  rcases hgoal with hA | hB
  · exact Or.inl (extractSide A hA)
  · exact Or.inr (extractSide B hB)

/-- **Effective Modal Disjunction Property (`GL-Frege`):**
From any `t`-line empty-context `GL-Frege` derivation of `□A ∨ □B`, constructively extracts a
`GL-Frege` derivation of `□A` or `□B` using at most `6 * t^2 + 4 * t + 2` lines (together with
finite `GL` Kripke frame validity). -/
theorem glFrege_feasible_disjunction {A B : ModalForm} (π : GLFrege [] (.or (.box A) (.box B))) :
    (∃ σ : GLFrege [] (.box A), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
      (∀ (M : FinKripkeModel), M.frame.IsIrreflexive → M.frame.IsTransitive →
        ∀ w, evalModalBool M w (.box A) = true)) ∨
    (∃ σ : GLFrege [] (.box B), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
      (∀ (M : FinKripkeModel), M.frame.IsIrreflexive → M.frame.IsTransitive →
        ∀ w, evalModalBool M w (.box B) = true)) := by
  rcases modalFrege_feasible_disjunction_core (fun h => by cases h) π with
    ⟨⟨σ, hσ⟩⟩ | ⟨⟨σ, hσ⟩⟩
  · exact Or.inl ⟨σ, hσ, fun M hirr htr w => glFrege_fin_sound σ M hirr htr w (fun _ h => by cases h)⟩
  · exact Or.inr ⟨σ, hσ, fun M hirr htr w => glFrege_fin_sound σ M hirr htr w (fun _ h => by cases h)⟩

/-- **Effective Modal Disjunction Property (`K4-Frege`):**
From any `t`-line empty-context `K4-Frege` derivation of `□A ∨ □B`, constructively extracts a
`K4-Frege` derivation of `□A` or `□B` using at most `6 * t^2 + 4 * t + 2` lines. -/
theorem k4Frege_feasible_disjunction {A B : ModalForm} (π : K4Frege [] (.or (.box A) (.box B))) :
    (∃ σ : K4Frege [] (.box A), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
      (∀ (M : FinKripkeModel), M.frame.IsTransitive → ∀ w, evalModalBool M w (.box A) = true)) ∨
    (∃ σ : K4Frege [] (.box B), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
      (∀ (M : FinKripkeModel), M.frame.IsTransitive → ∀ w, evalModalBool M w (.box B) = true)) := by
  rcases modalFrege_feasible_disjunction_core (fun h => by cases h) π with
    ⟨⟨σ, hσ⟩⟩ | ⟨⟨σ, hσ⟩⟩
  · exact Or.inl ⟨σ, hσ, fun M htr w => k4Frege_fin_sound σ M htr w (fun _ h => by cases h)⟩
  · exact Or.inr ⟨σ, hσ, fun M htr w => k4Frege_fin_sound σ M htr w (fun _ h => by cases h)⟩

/-- **Effective Modal Disjunction Property (`K-Frege`):**
From any `t`-line empty-context `K-Frege` derivation of `□A ∨ □B`, constructively extracts a
`K-Frege` derivation of `□A` or `□B` using at most `6 * t^2 + 4 * t + 2` lines. -/
theorem kFrege_feasible_disjunction {A B : ModalForm} (π : KFrege [] (.or (.box A) (.box B))) :
    (∃ σ : KFrege [] (.box A), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
      (∀ (M : FinKripkeModel) (w : Fin M.frame.numWorlds), evalModalBool M w (.box A) = true)) ∨
    (∃ σ : KFrege [] (.box B), σ.lines ≤ 6 * π.lines ^ 2 + 4 * π.lines + 2 ∧
      (∀ (M : FinKripkeModel) (w : Fin M.frame.numWorlds), evalModalBool M w (.box B) = true)) := by
  rcases modalFrege_feasible_disjunction_core (fun h => by cases h) π with
    ⟨⟨σ, hσ⟩⟩ | ⟨⟨σ, hσ⟩⟩
  · exact Or.inl ⟨σ, hσ, fun M w => kFrege_fin_sound σ M w (fun _ h => by cases h)⟩
  · exact Or.inr ⟨σ, hσ, fun M w => kFrege_fin_sound σ M w (fun _ h => by cases h)⟩

end PNP.Modal
