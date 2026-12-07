/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemanticVsSyntacticCuttingPlanes

/-!
# Separation Between Semantic and Syntactic Cutting Planes (`CP ⊊_p SemCP`)

This module completes the formalization of Filmus, Hrubeš, and Lauria
(*Proc. 33rd STACS*, LIPIcs Vol. 47, 35:1–35:13, 2016), Sections 4–5:

## Main Results

1. **Slack Elimination (FHL16 Proposition 8):**
   - `prop8_batch_slack_elim` and `prop8_single_slack_elim`: replacing inequalities
     `u_j · x ≥ b_j` (each possessing an `O(s)`-line syntactic derivation of `u_j · x ≤ b_j + 1`)
     by slack equalities `u_j · x - σ_j = b_j` alters syntactic Cutting Planes refutation length
     by at most `O(s)` via the explicit syntactic substitution `σ_j ↦ u_j · x - b_j`.

2. **Formula Families `T(A)`, `S(A)`, & `F(A)`, Claim 11, & Lemma 10:**
   - Defines `fhl16T A`, `fhl16S A`, and `fhl16F A` for any `A : CNF N`.
   - Proves Claim 11 (`fhl16_claim11_sum_le_one` and `fhl16_claim11_pairs_of_sum`) via
     the `O(m^2)` interval dynamic-programming derivation of `∑ x_i ≤ 1` from pairwise clauses.
   - Proves Lemma 10 (`fhl16_lemma10_F_to_S` and `fhl16_lemma10_S_to_F`): `fhl16S A` and
     `fhl16F A` mutually deduce each other in syntactic Cutting Planes in `O(∑ |c|^2 + P)` lines.

3. **Interface for `PNP.FHL16SeparationAndKSemCP`:**
   - Exposes `prop8_batch_slack_elim`, `fhl16T`, `fhl16S`, `fhl16F`, `fhl16_claim11_*`, and
     `fhl16_lemma10_*` for Lemma 9, Theorem 12 (`CP ⊊_p SemCP`), Corollary 13, and `KSemCPProof`
     in `PNP.FHL16SeparationAndKSemCP`.

## References

- Yuval Filmus, Pavel Hrubeš, and Massimo Lauria, *Semantic versus syntactic cutting planes*,
  in Proc. 33rd STACS, LIPIcs Vol. 47, pp. 35:1–35:13, 2016.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SemanticVsSyntacticCPSeparation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakCuttingPlanesLowerBound
open PNP.BussFregePHP
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Base Weakening & Slack Elimination (FHL16 Proposition 8) -/

private theorem list_getD_map_eq {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem intSum_zero_sep {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_congr h

private theorem intSum_single_sep {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs := intSum_zero_sep (l := xs) (f := f) fun w hw =>
          hz w (List.mem_cons_of_mem _ hw) (fun heq => hnot (heq ▸ hw))
        rw [hxs, Int.add_zero]
      · have hx0 := hz x List.mem_cons_self (fun heq => hnot (heq ▸ hmem))
        rw [hx0, Int.zero_add, ih hnd' hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)]

private theorem list_getD_append_eq_sep {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem cpLineq_scale_one_sep {n : Nat} (l : CPLineq n) : l.scale 1 = l := by
  cases l
  refine cpLineq_ext (funext fun v => ?_) ?_ <;> dsimp only [CPLineq.scale] <;> omega

private theorem list_getD_append_right_sep {α : Type} (a b : List α) (k : Nat) (d : α) :
    (a ++ b).getD (a.length + k) d = b.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- Base inclusion preserves syntactic step validity (`cpLineqStepsValid`). -/
theorem cpLineqStepsValid_mono {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (hsub : ∀ l ∈ b₁, l ∈ b₂) :
    ∀ (steps : List (CPLineqStep n)) (prev : List (CPLineq n)),
      cpLineqStepsValid b₁ prev steps = true →
      cpLineqStepsValid b₂ prev steps = true := by
  intro steps
  induction steps with
  | nil => intro _ hv; exact hv
  | cons s ss ih =>
      intro prev hv
      simp only [cpLineqStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ih (prev ++ [s.ineq prev]) hv.2⟩
      cases s with
      | axiomNonneg _ => exact hv.1
      | axiomUpper _ => exact hv.1
      | axiomIneq l =>
          dsimp only [CPLineqStep.isValid] at hv ⊢
          exact decide_eq_true (hsub l (of_decide_eq_true hv.1))
      | add _ _ => exact hv.1
      | scale _ _ => exact hv.1
      | div _ _ => exact hv.1

/-- Transport a `SyntacticCPLineqProof` to any superset inequality list with equal size. -/
def cpLineqProof_weaken {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (hsub : ∀ l ∈ b₁, l ∈ b₂) (π : SyntacticCPLineqProof b₁) : SyntacticCPLineqProof b₂ :=
  { steps := π.steps
    valid := cpLineqStepsValid_mono hsub π.steps [] π.valid
    nonempty := π.nonempty
    last_contra := π.last_contra }

/-- `cpLineqProof_weaken` preserves proof size exactly. -/
theorem cpLineqProof_weaken_size {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (hsub : ∀ l ∈ b₁, l ∈ b₂) (π : SyntacticCPLineqProof b₁) :
    (cpLineqProof_weaken hsub π).size = π.size := rfl

/-- Base inclusion preserves semantic step validity (`semCPStepsValid`). -/
theorem semCPStepsValid_mono {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (hsub : ∀ l ∈ b₁, l ∈ b₂) :
    ∀ (steps : List (SemCPStep n)) (prev : List (CPLineq n)),
      semCPStepsValid b₁ prev steps →
      semCPStepsValid b₂ prev steps := by
  intro steps
  induction steps with
  | nil => intro _ _; trivial
  | cons s ss ih =>
      intro prev hv
      dsimp only [semCPStepsValid] at hv ⊢
      refine ⟨?_, ih (prev ++ [s.ineq]) hv.2⟩
      cases s with
      | axiomNonneg _ => trivial
      | axiomUpper _ => trivial
      | axiomIneq l => exact hsub l hv.1
      | semInfer _ _ _ => exact hv.1

/-- Transport a `SemCPLineqProof` to any superset inequality list with equal size. -/
def semCPLineqProof_weaken {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (hsub : ∀ l ∈ b₁, l ∈ b₂) (π : SemCPLineqProof b₁) : SemCPLineqProof b₂ :=
  { steps := π.steps
    valid := semCPStepsValid_mono hsub π.steps [] π.valid
    nonempty := π.nonempty
    last_contra := π.last_contra }

/-- `semCPLineqProof_weaken` preserves proof size exactly. -/
theorem semCPLineqProof_weaken_size {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (hsub : ∀ l ∈ b₁, l ∈ b₂) (π : SemCPLineqProof b₁) :
    (semCPLineqProof_weaken hsub π).size = π.size := rfl

/-- Embed original variable `i : Fin n` into extended variable space `Fin (n + t)`. -/
def prop8EmbedBase (n t : Nat) (i : Fin n) : Fin (n + t) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n t)⟩

/-- Embed slack variable `j : Fin t` into extended variable space `Fin (n + t)`. -/
def prop8EmbedSlack (n t : Nat) (j : Fin t) : Fin (n + t) :=
  ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩

/-- Lift a `CPLineq n` onto `Fin (n + t)` by setting all slack-variable coefficients to `0`. -/
def prop8LiftBaseIneq (n t : Nat) (l : CPLineq n) : CPLineq (n + t) :=
  ⟨fun v => if h : v.val < n then l.coeffs ⟨v.val, h⟩ else 0, l.rhs⟩

/-- Slack equality `u_j · x - σ_j = b_j` over `Fin (n + t)` for `u j = ⟨u_j, b_j⟩`. -/
def prop8SlackEq (n t : Nat) (u : Fin t → CPLineq n) (j : Fin t) : CPLineq (n + t) :=
  ⟨fun v =>
    if h : v.val < n then (u j).coeffs ⟨v.val, h⟩
    else if v.val == n + j.val then -1 else 0,
   (u j).rhs⟩

/-- Original inequality system `L₀ ∪ { u_j · x ≥ b_j : j < t }` over `Fin n`. -/
def prop8TargetSystem {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n) :
    List (CPLineq n) :=
  L₀ ++ (List.finRange t).map u

/-- Slack inequality system `L₀ ∪ { u_j · x - σ_j = b_j : j < t }` over `Fin (n + t)`. -/
def prop8SlackSystem {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n) :
    List (CPLineq (n + t)) :=
  L₀.map (prop8LiftBaseIneq n t) ++ eqsToIneqs ((List.finRange t).map (prop8SlackEq n t u))

/-- Upper-bound inequality `u · x ≤ b + 1` written in canonical form `-u · x ≥ -(b + 1)`. -/
def prop8UpperBoundIneq {n : Nat} (l : CPLineq n) : CPLineq n :=
  ⟨fun v => -l.coeffs v, -(l.rhs + 1)⟩

@[simp] private theorem prop8LiftBaseIneq_zero (n t : Nat) :
    prop8LiftBaseIneq n t (.zero n) = .zero (n + t) := by
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [prop8LiftBaseIneq, CPLineq.zero]
  split_ifs <;> rfl

private theorem prop8LiftBaseIneq_add {n t : Nat} (l₁ l₂ : CPLineq n) :
    prop8LiftBaseIneq n t (l₁.add l₂) =
      (prop8LiftBaseIneq n t l₁).add (prop8LiftBaseIneq n t l₂) := by
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [prop8LiftBaseIneq, CPLineq.add]
  split_ifs <;> omega

private theorem prop8LiftBaseIneq_scale {n t : Nat} (k : Nat) (l : CPLineq n) :
    prop8LiftBaseIneq n t (l.scale k) = (prop8LiftBaseIneq n t l).scale k := by
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [prop8LiftBaseIneq, CPLineq.scale]
  split_ifs <;> simp

private theorem prop8LiftBaseIneq_div {n t : Nat} (d : Nat) (l : CPLineq n) :
    prop8LiftBaseIneq n t (l.div d) = (prop8LiftBaseIneq n t l).div d := by
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [prop8LiftBaseIneq, CPLineq.div]
  split_ifs
  · rfl
  · simp

private theorem prop8LiftBaseIneq_isContradiction {n t : Nat} {l : CPLineq n}
    (hc : l.isContradiction = true) : (prop8LiftBaseIneq n t l).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, prop8LiftBaseIneq] at hc ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
  refine ⟨fun v _ => ?_, hc.2⟩
  split_ifs with h
  · exact hc.1 ⟨v.val, h⟩ (List.mem_finRange _)
  · rfl

private theorem prop8_slackEq_add_nonneg {n t : Nat} (u : Fin t → CPLineq n) (j : Fin t) :
    (prop8SlackEq n t u j).add (CPLineqStep.ineq [] (.axiomNonneg (prop8EmbedSlack n t j))) =
      prop8LiftBaseIneq n t (u j) := by
  refine cpLineq_ext (funext fun v => ?_) (by simp [prop8SlackEq, prop8LiftBaseIneq,
    CPLineq.add, CPLineqStep.ineq])
  dsimp only [prop8SlackEq, prop8LiftBaseIneq, CPLineq.add, CPLineqStep.ineq, prop8EmbedSlack]
  by_cases h1 : v.val < n
  · have hne : (v == ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = false :=
      decide_eq_false (by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)
    simp only [h1, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
  · by_cases h2 : v.val = n + j.val
    · have hb : (v.val == n + j.val) = true := decide_eq_true h2
      have hvb : (v == ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = true :=
        decide_eq_true (Fin.ext h2)
      simp only [h1, ↓reduceDIte, hb, hvb, ↓reduceIte]
      omega
    · have hb : (v.val == n + j.val) = false := decide_eq_false h2
      have hvb : (v == ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩) = false :=
        decide_eq_false (fun heq => h2 (congrArg Fin.val heq))
      simp only [h1, ↓reduceDIte, hb, hvb, Bool.false_eq_true, ↓reduceIte]
      rfl

private def prop8ElimPreSteps {n t : Nat} (u : Fin t → CPLineq n) :
    List (Fin t) → Nat → List (CPLineqStep (n + t))
  | [], _ => []
  | j :: js, off =>
      [.axiomIneq (prop8SlackEq n t u j),
       .axiomNonneg (prop8EmbedSlack n t j),
       .add off (off + 1)] ++ prop8ElimPreSteps u js (off + 3)

private theorem prop8ElimPreSteps_length {n t : Nat} (u : Fin t → CPLineq n) :
    ∀ (js : List (Fin t)) (off : Nat), (prop8ElimPreSteps u js off).length = 3 * js.length
  | [], _ => rfl
  | j :: js, off => by
      dsimp only [prop8ElimPreSteps]
      rw [List.length_append, List.length_cons, List.length_cons, List.length_singleton,
        prop8ElimPreSteps_length u js (off + 3), List.length_cons]
      omega

private theorem prop8ElimPreSteps_spec {n t : Nat} (L₀ : List (CPLineq n))
    (u : Fin t → CPLineq n) :
    ∀ (js : List (Fin t)) (prev : List (CPLineq (n + t))),
      cpLineqStepsValid (prop8SlackSystem L₀ u) prev
        (prop8ElimPreSteps u js prev.length) = true ∧
      ∀ (k : Nat) (hk : k < js.length),
        prev.length + 3 * k + 2 <
          (cpLineqRun prev (prop8ElimPreSteps u js prev.length)).length ∧
        (cpLineqRun prev (prop8ElimPreSteps u js prev.length)).getD
            (prev.length + 3 * k + 2) (.zero (n + t)) =
          prop8LiftBaseIneq n t (u (js[k]'hk)) := by
  intro js
  induction js with
  | nil =>
      intro prev
      exact ⟨rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | cons j js ih =>
      intro prev
      let s1 : CPLineqStep (n + t) := .axiomIneq (prop8SlackEq n t u j)
      let s2 : CPLineqStep (n + t) := .axiomNonneg (prop8EmbedSlack n t j)
      let s3 : CPLineqStep (n + t) := .add prev.length (prev.length + 1)
      let l1 := prop8SlackEq n t u j
      let l2 := CPLineqStep.ineq [] (.axiomNonneg (prop8EmbedSlack n t j))
      let l3 := prop8LiftBaseIneq n t (u j)
      have hl1_mem : l1 ∈ prop8SlackSystem L₀ u :=
        List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
      let p1 := prev ++ [l1]
      let p2 := p1 ++ [l2]
      let p3 := p2 ++ [l3]
      have hp1_len : p1.length = prev.length + 1 := by
        dsimp only [p1]; rw [List.length_append, List.length_singleton]
      have hp2_len : p2.length = prev.length + 2 := by
        dsimp only [p2]; rw [List.length_append, List.length_singleton, hp1_len]
      have hp3_len : p3.length = prev.length + 3 := by
        dsimp only [p3]; rw [List.length_append, List.length_singleton, hp2_len]
      have hadd_eq : (p2.getD prev.length (.zero (n + t))).add
          (p2.getD (prev.length + 1) (.zero (n + t))) = l3 := by
        have hg1 : p2.getD prev.length (.zero (n + t)) = l1 := by
          dsimp only [p2, p1]
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        have hg2 : p2.getD (prev.length + 1) (.zero (n + t)) = l2 := by
          have h := list_getD_append_eq_sep p1 l2 (.zero (n + t))
          rwa [hp1_len] at h
        rw [hg1, hg2]
        exact prop8_slackEq_add_nonneg u j
      have hrun3 : cpLineqRun prev [s1, s2, s3] = p3 := by
        dsimp only [cpLineqRun, CPLineqStep.ineq, s1, s2, s3]
        change cpLineqRun p2 [s3] = p3
        dsimp only [cpLineqRun, CPLineqStep.ineq, s3]
        rw [hadd_eq]
      have hval3 : cpLineqStepsValid (prop8SlackSystem L₀ u) prev [s1, s2, s3] = true := by
        simp only [cpLineqStepsValid, CPLineqStep.isValid, s1, s2, s3, cpLineqRun,
          CPLineqStep.ineq, decide_eq_true hl1_mem, Bool.true_and, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_singleton]
        exact ⟨by omega, by omega⟩
      have hih := ih p3
      rw [hp3_len] at hih
      dsimp only [prop8ElimPreSteps]
      change cpLineqStepsValid (prop8SlackSystem L₀ u) prev
          ([s1, s2, s3] ++ prop8ElimPreSteps u js (prev.length + 3)) = true ∧ _
      rw [cpLineqStepsValid_append, cpLineqRun_append, hrun3, hval3, Bool.true_and]
      refine ⟨hih.1, fun k hk => ?_⟩
      cases k with
      | zero =>
          refine ⟨?_, ?_⟩
          · rw [cpLineqRun_length, prop8ElimPreSteps_length, hp3_len]; omega
          · rw [cpLineqRun_prefix_getD p3 _ (by rw [hp3_len]; omega)]
            have h := list_getD_append_eq_sep p2 l3 (.zero (n + t))
            rw [hp2_len] at h
            exact h
      | succ k' =>
          have hk' : k' < js.length := Nat.lt_of_succ_lt_succ hk
          have hr := hih.2 k' hk'
          have hidx_eq : prev.length + 3 * (k' + 1) + 2 = prev.length + 3 + 3 * k' + 2 := by omega
          rw [hidx_eq]
          exact hr

private def prop8LiftStep {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (off : Nat) : CPLineqStep n → CPLineqStep (n + t)
  | .axiomNonneg i => .axiomNonneg (prop8EmbedBase n t i)
  | .axiomUpper i => .axiomUpper (prop8EmbedBase n t i)
  | .axiomIneq l =>
      if l ∈ L₀ then .axiomIneq (prop8LiftBaseIneq n t l)
      else
        match (List.finRange t).find? (fun j => decide (u j == l)) with
        | some j => .scale 1 (3 * j.val + 2)
        | none => .axiomIneq (prop8LiftBaseIneq n t l)
  | .add i j => .add (off + i) (off + j)
  | .scale k i => .scale k (off + i)
  | .div d i => .div d (off + i)

private theorem prop8LiftStep_axiomNonneg_ineq {n t : Nat} (i : Fin n) :
    CPLineqStep.ineq [] (.axiomNonneg (prop8EmbedBase n t i)) =
      prop8LiftBaseIneq n t (CPLineqStep.ineq [] (.axiomNonneg i)) := by
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [CPLineqStep.ineq, prop8LiftBaseIneq, prop8EmbedBase]
  by_cases h1 : v.val < n
  · have hb : (v == ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n t)⟩) =
        ((⟨v.val, h1⟩ : Fin n) == i) := by
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff]
    simp only [h1, ↓reduceDIte, hb]
  · have hne : (v == ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n t)⟩) = false :=
      decide_eq_false (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)
    simp only [h1, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]

private theorem prop8LiftStep_axiomUpper_ineq {n t : Nat} (i : Fin n) :
    CPLineqStep.ineq [] (.axiomUpper (prop8EmbedBase n t i)) =
      prop8LiftBaseIneq n t (CPLineqStep.ineq [] (.axiomUpper i)) := by
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [CPLineqStep.ineq, prop8LiftBaseIneq, prop8EmbedBase]
  by_cases h1 : v.val < n
  · have hb : (v == ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n t)⟩) =
        ((⟨v.val, h1⟩ : Fin n) == i) := by
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff]
    simp only [h1, ↓reduceDIte, hb]
  · have hne : (v == ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n t)⟩) = false :=
      decide_eq_false (by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega)
    simp only [h1, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]

private theorem prop8LiftRun_spec {n t : Nat} (L₀ : List (CPLineq n))
    (u : Fin t → CPLineq n) (pre : List (CPLineq (n + t)))
    (hpre_len : pre.length = 3 * t)
    (hpre_u : ∀ j : Fin t, 3 * j.val + 2 < pre.length ∧
      pre.getD (3 * j.val + 2) (.zero (n + t)) = prop8LiftBaseIneq n t (u j)) :
    ∀ (steps : List (CPLineqStep n)) (prev : List (CPLineq n)),
      cpLineqStepsValid (prop8TargetSystem L₀ u) prev steps = true →
      cpLineqStepsValid (prop8SlackSystem L₀ u) (pre ++ prev.map (prop8LiftBaseIneq n t))
        (steps.map (prop8LiftStep L₀ u pre.length)) = true ∧
      cpLineqRun (pre ++ prev.map (prop8LiftBaseIneq n t))
          (steps.map (prop8LiftStep L₀ u pre.length)) =
        pre ++ (cpLineqRun prev steps).map (prop8LiftBaseIneq n t) := by
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [cpLineqStepsValid, Bool.and_eq_true] at hv
      have hs_eq : (prop8LiftStep L₀ u pre.length s).ineq (pre ++ prev.map (prop8LiftBaseIneq n t)) =
          prop8LiftBaseIneq n t (s.ineq prev) := by
        cases s with
        | axiomNonneg i => exact prop8LiftStep_axiomNonneg_ineq i
        | axiomUpper i => exact prop8LiftStep_axiomUpper_ineq i
        | axiomIneq l =>
            dsimp only [prop8LiftStep]
            by_cases hl : l ∈ L₀
            · simp only [hl, ↓reduceIte]; rfl
            · have hm := of_decide_eq_true hv.1
              have hmu : l ∈ (List.finRange t).map u := (List.mem_append.mp hm).resolve_left hl
              cases hf : (List.finRange t).find? (fun j => decide (u j == l)) with
              | none =>
                  exfalso
                  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmu
                  have hn := List.find?_eq_none.mp hf j hj
                  simp at hn
              | some j =>
                  have hpred := List.find?_some hf
                  have huj : u j = l := by simpa using hpred
                  dsimp only [CPLineqStep.ineq]
                  simp only [hl, Bool.false_eq_true, ↓reduceIte]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hpre_u j).1,
                    ← List.getD_eq_getElem?_getD, (hpre_u j).2, huj]
                  exact cpLineq_scale_one_sep _
        | add i j =>
            dsimp only [prop8LiftStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, list_getD_append_right_sep,
              ← prop8LiftBaseIneq_zero n t, list_getD_map_eq, list_getD_map_eq]
            exact (prop8LiftBaseIneq_add _ _).symm
        | scale k i =>
            dsimp only [prop8LiftStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, ← prop8LiftBaseIneq_zero n t, list_getD_map_eq]
            exact (prop8LiftBaseIneq_scale k _).symm
        | div d i =>
            dsimp only [prop8LiftStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, ← prop8LiftBaseIneq_zero n t, list_getD_map_eq]
            exact (prop8LiftBaseIneq_div d _).symm
      have hs_val : (prop8LiftStep L₀ u pre.length s).isValid (prop8SlackSystem L₀ u)
          (pre ++ prev.map (prop8LiftBaseIneq n t)) = true := by
        cases s with
        | axiomNonneg _ => rfl
        | axiomUpper _ => rfl
        | axiomIneq l =>
            dsimp only [prop8LiftStep]
            by_cases hl : l ∈ L₀
            · simp only [hl, ↓reduceIte, CPLineqStep.isValid, decide_eq_true_eq]
              exact List.mem_append_left _ (List.mem_map_of_mem hl)
            · have hm := of_decide_eq_true hv.1
              have hmu : l ∈ (List.finRange t).map u := (List.mem_append.mp hm).resolve_left hl
              cases hf : (List.finRange t).find? (fun j => decide (u j == l)) with
              | none =>
                  exfalso
                  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmu
                  have hn := List.find?_eq_none.mp hf j hj
                  simp at hn
              | some j =>
                  simp only [hl, Bool.false_eq_true, ↓reduceIte, CPLineqStep.isValid,
                    decide_eq_true_eq, List.length_append]
                  have := (hpre_u j).1
                  omega
        | add i j =>
            dsimp only [prop8LiftStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.length_append, List.length_map] at hv ⊢
            exact ⟨by omega, by omega⟩
        | scale k i =>
            dsimp only [prop8LiftStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, decide_eq_true_eq, List.length_append,
              List.length_map] at hv ⊢
            omega
        | div d i =>
            dsimp only [prop8LiftStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq, List.length_append, List.length_map] at hv ⊢
            refine ⟨⟨by omega, hv.1.1.2⟩, fun v _ => ?_⟩
            rw [list_getD_append_right_sep, ← prop8LiftBaseIneq_zero n t, list_getD_map_eq]
            dsimp only [prop8LiftBaseIneq]
            split_ifs with hlt
            · exact hv.1.2 ⟨v.val, hlt⟩ (List.mem_finRange _)
            · simp
      have hih := ih (prev ++ [s.ineq prev]) hv.2
      have hmap : prev.map (prop8LiftBaseIneq n t) ++ [prop8LiftBaseIneq n t (s.ineq prev)] =
          (prev ++ [s.ineq prev]).map (prop8LiftBaseIneq n t) := by simp
      simp only [List.map_cons, cpLineqStepsValid, cpLineqRun, hs_eq, Bool.and_eq_true,
        hs_val, true_and]
      rw [List.append_assoc, hmap]
      exact hih

/-- **Proposition 8 (Forward Direction `T → S`):**
Every `SyntacticCPLineqProof (prop8TargetSystem L₀ u)` yields a `SyntacticCPLineqProof (prop8SlackSystem L₀ u)`
of size `3 * t + π.size`. -/
def prop8_target_to_slack {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (π : SyntacticCPLineqProof (prop8TargetSystem L₀ u)) :
    SyntacticCPLineqProof (prop8SlackSystem L₀ u) :=
  let preSteps := prop8ElimPreSteps u (List.finRange t) 0
  let pre := cpLineqRun [] preSteps
  have hpre_spec := prop8ElimPreSteps_spec L₀ u (List.finRange t) []
  have hpre_len : pre.length = 3 * t := by
    dsimp only [pre, preSteps]
    rw [cpLineqRun_length, List.length_nil, Nat.zero_add, prop8ElimPreSteps_length,
      List.length_finRange]
  have hpre_u : ∀ j : Fin t, 3 * j.val + 2 < pre.length ∧
      pre.getD (3 * j.val + 2) (.zero (n + t)) = prop8LiftBaseIneq n t (u j) := by
    intro j
    have hj_lt : j.val < (List.finRange t).length := by rw [List.length_finRange]; exact j.isLt
    have hsp := hpre_spec.2 j.val hj_lt
    simp only [List.length_nil, Nat.zero_add, List.getElem_finRange, Fin.eta] at hsp
    exact hsp
  have hpre_v : cpLineqStepsValid (prop8SlackSystem L₀ u) [] preSteps = true := hpre_spec.1
  let shifted := π.steps.map (prop8LiftStep L₀ u pre.length)
  have hrun := prop8LiftRun_spec L₀ u pre hpre_len hpre_u π.steps [] π.valid
  { steps := preSteps ++ shifted
    valid := by
      rw [List.map_nil, List.append_nil] at hrun
      rw [cpLineqStepsValid_append, hpre_v, Bool.true_and]
      exact hrun.1
    nonempty := fun h => π.nonempty (by
      have hm := List.append_eq_nil_iff.mp h
      exact List.eq_nil_of_map_eq_nil hm.2)
    last_contra := by
      rw [List.map_nil, List.append_nil] at hrun
      rw [cpLineqRun_append, hrun.2]
      have hlen_pre : pre.length = preSteps.length := by
        dsimp only [pre]; rw [cpLineqRun_length, List.length_nil, Nat.zero_add]
      have hlen_sh : shifted.length = π.steps.length := List.length_map _
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      rw [List.length_append, hlen_sh, ← hlen_pre]
      have hsub : pre.length + π.steps.length - 1 = pre.length + (π.steps.length - 1) := by omega
      rw [hsub, list_getD_append_right_sep, ← prop8LiftBaseIneq_zero n t, list_getD_map_eq]
      exact prop8LiftBaseIneq_isContradiction π.last_contra }

/-- Exact size of `prop8_target_to_slack π` is `3 * t + π.size`. -/
theorem prop8_target_to_slack_size {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (π : SyntacticCPLineqProof (prop8TargetSystem L₀ u)) :
    (prop8_target_to_slack L₀ u π).size = 3 * t + π.size := by
  dsimp only [prop8_target_to_slack, SyntacticCPLineqProof.size]
  rw [List.length_append, List.length_map, prop8ElimPreSteps_length, List.length_finRange]

/-- Substitute `σ_j ↦ u_j · x - b_j` throughout a `CPLineq (n + t)`, eliminating all slack
variables `embedSlack n t j`. -/
def prop8SubstSlackIneq {n t : Nat} (u : Fin t → CPLineq n) (l : CPLineq (n + t)) : CPLineq n :=
  ⟨fun i => l.coeffs (prop8EmbedBase n t i) +
      intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i),
   l.rhs + intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).rhs)⟩

@[simp] private theorem prop8SubstSlackIneq_zero {n t : Nat} (u : Fin t → CPLineq n) :
    prop8SubstSlackIneq u (.zero (n + t)) = .zero n := by
  refine cpLineq_ext (funext fun i => ?_) ?_ <;>
    dsimp only [prop8SubstSlackIneq, CPLineq.zero] <;>
    rw [intSum_zero_sep (fun _ _ => by simp), Int.zero_add]

private theorem prop8SubstSlackIneq_add {n t : Nat} (u : Fin t → CPLineq n)
    (l₁ l₂ : CPLineq (n + t)) :
    prop8SubstSlackIneq u (l₁.add l₂) =
      (prop8SubstSlackIneq u l₁).add (prop8SubstSlackIneq u l₂) := by
  refine cpLineq_ext (funext fun i => ?_) ?_
  · dsimp only [prop8SubstSlackIneq, CPLineq.add]
    have hs : intSum (List.finRange t) (fun j =>
        (l₁.coeffs (prop8EmbedSlack n t j) + l₂.coeffs (prop8EmbedSlack n t j)) * (u j).coeffs i) =
        intSum (List.finRange t) (fun j => l₁.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) +
        intSum (List.finRange t) (fun j => l₂.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) := by
      rw [← intSum_add]
      exact intSum_congr fun j _ => Int.add_mul _ _ _
    rw [hs]; omega
  · dsimp only [prop8SubstSlackIneq, CPLineq.add]
    have hs : intSum (List.finRange t) (fun j =>
        (l₁.coeffs (prop8EmbedSlack n t j) + l₂.coeffs (prop8EmbedSlack n t j)) * (u j).rhs) =
        intSum (List.finRange t) (fun j => l₁.coeffs (prop8EmbedSlack n t j) * (u j).rhs) +
        intSum (List.finRange t) (fun j => l₂.coeffs (prop8EmbedSlack n t j) * (u j).rhs) := by
      rw [← intSum_add]
      exact intSum_congr fun j _ => Int.add_mul _ _ _
    rw [hs]; omega

private theorem prop8SubstSlackIneq_scale {n t : Nat} (u : Fin t → CPLineq n)
    (k : Nat) (l : CPLineq (n + t)) :
    prop8SubstSlackIneq u (l.scale k) = (prop8SubstSlackIneq u l).scale k := by
  refine cpLineq_ext (funext fun i => ?_) ?_
  · dsimp only [prop8SubstSlackIneq, CPLineq.scale]
    have hs : intSum (List.finRange t) (fun j =>
        ((k : Int) * l.coeffs (prop8EmbedSlack n t j)) * (u j).coeffs i) =
        (k : Int) * intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) := by
      rw [intSum_mul_left]
      exact intSum_congr fun j _ => Int.mul_assoc _ _ _
    rw [hs, Int.mul_add]
  · dsimp only [prop8SubstSlackIneq, CPLineq.scale]
    have hs : intSum (List.finRange t) (fun j =>
        ((k : Int) * l.coeffs (prop8EmbedSlack n t j)) * (u j).rhs) =
        (k : Int) * intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).rhs) := by
      rw [intSum_mul_left]
      exact intSum_congr fun j _ => Int.mul_assoc _ _ _
    rw [hs, Int.mul_add]

private theorem ceilDiv_add_mul (b : Int) {d : Nat} (hd : 0 < d) (k : Int) :
    ceilDiv (b + (d : Int) * k) d = ceilDiv b d + k := by
  dsimp only [ceilDiv]
  have hnum : -(b + (d : Int) * k) = -b + (-k) * (d : Int) := by ring
  have hd0 : (d : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [hnum, Int.add_mul_ediv_right (-b) (-k) hd0]
  ring

private theorem intSum_emod_eq_zero {α : Type} (xs : List α) {d : Int} (f : α → Int)
    (h : ∀ x ∈ xs, f x % d = 0) : intSum xs f % d = 0 := by
  induction xs with
  | nil => simp [intSum_nil]
  | cons x xs ih =>
      rw [intSum_cons, Int.add_emod, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      simp

private theorem prop8SubstSlackIneq_div_dvd {n t : Nat} (u : Fin t → CPLineq n)
    {d : Nat} (l : CPLineq (n + t))
    (hdvd : ∀ v : Fin (n + t), l.coeffs v % (d : Int) = 0) :
    ∀ i : Fin n, (prop8SubstSlackIneq u l).coeffs i % (d : Int) = 0 := by
  intro i
  dsimp only [prop8SubstSlackIneq]
  have h1 : l.coeffs (prop8EmbedBase n t i) % (d : Int) = 0 := hdvd _
  have h2 : intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) %
      (d : Int) = 0 :=
    intSum_emod_eq_zero _ _ fun j _ => by
      rw [Int.mul_emod, hdvd _, Int.zero_mul, Int.zero_emod]
  rw [Int.add_emod, h1, h2]
  simp

private theorem prop8SubstSlackIneq_div {n t : Nat} (u : Fin t → CPLineq n)
    {d : Nat} (hd : 0 < d) (l : CPLineq (n + t))
    (hdvd : ∀ v : Fin (n + t), l.coeffs v % (d : Int) = 0) :
    prop8SubstSlackIneq u (l.div d) = (prop8SubstSlackIneq u l).div d := by
  have hd0 : (d : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd)
  have hfac : ∀ v : Fin (n + t), l.coeffs v = (d : Int) * (l.coeffs v / (d : Int)) := fun v => by
    have h := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
    rw [hdvd v, Int.add_zero] at h
    exact h.symm
  refine cpLineq_ext (funext fun i => ?_) ?_
  · dsimp only [prop8SubstSlackIneq, CPLineq.div]
    have hsum : intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) =
        (d : Int) * intSum (List.finRange t)
          (fun j => (l.coeffs (prop8EmbedSlack n t j) / (d : Int)) * (u j).coeffs i) := by
      rw [intSum_mul_left]
      refine intSum_congr fun j _ => ?_
      conv_lhs => rw [hfac (prop8EmbedSlack n t j), Int.mul_assoc]
    have heq : l.coeffs (prop8EmbedBase n t i) +
          intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) =
        (l.coeffs (prop8EmbedBase n t i) / (d : Int) +
          intSum (List.finRange t)
            (fun j => (l.coeffs (prop8EmbedSlack n t j) / (d : Int)) * (u j).coeffs i)) * (d : Int) := by
      conv_lhs => rw [hfac (prop8EmbedBase n t i), hsum]
      ring
    rw [heq, Int.mul_ediv_cancel _ hd0]
  · dsimp only [prop8SubstSlackIneq, CPLineq.div]
    have hsum : intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).rhs) =
        (d : Int) * intSum (List.finRange t)
          (fun j => (l.coeffs (prop8EmbedSlack n t j) / (d : Int)) * (u j).rhs) := by
      rw [intSum_mul_left]
      refine intSum_congr fun j _ => ?_
      conv_lhs => rw [hfac (prop8EmbedSlack n t j), Int.mul_assoc]
    rw [hsum, ceilDiv_add_mul l.rhs hd _]

private theorem prop8SubstSlackIneq_isContradiction {n t : Nat} (u : Fin t → CPLineq n)
    {l : CPLineq (n + t)} (hc : l.isContradiction = true) :
    (prop8SubstSlackIneq u l).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, prop8SubstSlackIneq] at hc ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
  refine ⟨fun i _ => ?_, ?_⟩
  · have h1 : l.coeffs (prop8EmbedBase n t i) = 0 := hc.1 _ (List.mem_finRange _)
    have h2 : intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) = 0 :=
      intSum_zero_sep fun j _ => by rw [hc.1 _ (List.mem_finRange _), Int.zero_mul]
    rw [h1, h2, Int.add_zero]
  · have h2 : intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).rhs) = 0 :=
      intSum_zero_sep fun j _ => by rw [hc.1 _ (List.mem_finRange _), Int.zero_mul]
    rw [h2, Int.add_zero]
    exact hc.2

private theorem prop8SubstSlackIneq_liftBase {n t : Nat} (u : Fin t → CPLineq n) (l : CPLineq n) :
    prop8SubstSlackIneq u (prop8LiftBaseIneq n t l) = l := by
  refine cpLineq_ext (funext fun i => ?_) ?_
  · dsimp only [prop8SubstSlackIneq, prop8LiftBaseIneq, prop8EmbedBase, prop8EmbedSlack]
    simp only [i.isLt, ↓reduceDIte]
    have h0 : intSum (List.finRange t) (fun j =>
        (if h : n + j.val < n then l.coeffs ⟨n + j.val, h⟩ else 0) * (u j).coeffs i) = 0 :=
      intSum_zero_sep fun j _ => by
        have hn : ¬(n + j.val < n) := by omega
        simp only [hn, ↓reduceDIte, Int.zero_mul]
    rw [h0, Int.add_zero]
  · dsimp only [prop8SubstSlackIneq, prop8LiftBaseIneq, prop8EmbedSlack]
    have h0 : intSum (List.finRange t) (fun j =>
        (if h : n + j.val < n then l.coeffs ⟨n + j.val, h⟩ else 0) * (u j).rhs) = 0 :=
      intSum_zero_sep fun j _ => by
        have hn : ¬(n + j.val < n) := by omega
        simp only [hn, ↓reduceDIte, Int.zero_mul]
    rw [h0, Int.add_zero]

private theorem prop8SubstSlackIneq_slackEq {n t : Nat} (u : Fin t → CPLineq n) (j : Fin t) :
    prop8SubstSlackIneq u (prop8SlackEq n t u j) = .zero n := by
  refine cpLineq_ext (funext fun i => ?_) ?_
  · dsimp only [prop8SubstSlackIneq, prop8SlackEq, prop8EmbedBase, prop8EmbedSlack, CPLineq.zero]
    simp only [i.isLt, ↓reduceDIte]
    have hs := intSum_single_sep (List.nodup_finRange t) (List.mem_finRange j)
      (f := fun j' => (if h : n + j'.val < n then (u j).coeffs ⟨n + j'.val, h⟩
          else if n + j'.val == n + j.val then (-1 : Int) else 0) * (u j').coeffs i)
      fun j' _ hne => by
        have h1 : ¬(n + j'.val < n) := by omega
        have h2 : (n + j'.val == n + j.val) = false :=
          decide_eq_false (by intro h; apply hne; exact Fin.ext (by omega))
        simp only [h1, ↓reduceDIte, h2, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
    rw [hs]
    have h1 : ¬(n + j.val < n) := by omega
    have h2 : (n + j.val == n + j.val) = true := decide_eq_true rfl
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Fin.eta]
    omega
  · dsimp only [prop8SubstSlackIneq, prop8SlackEq, prop8EmbedSlack, CPLineq.zero]
    have hs := intSum_single_sep (List.nodup_finRange t) (List.mem_finRange j)
      (f := fun j' => (if h : n + j'.val < n then (u j).coeffs ⟨n + j'.val, h⟩
          else if n + j'.val == n + j.val then (-1 : Int) else 0) * (u j').rhs)
      fun j' _ hne => by
        have h1 : ¬(n + j'.val < n) := by omega
        have h2 : (n + j'.val == n + j.val) = false :=
          decide_eq_false (by intro h; apply hne; exact Fin.ext (by omega))
        simp only [h1, ↓reduceDIte, h2, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
    rw [hs]
    have h1 : ¬(n + j.val < n) := by omega
    have h2 : (n + j.val == n + j.val) = true := decide_eq_true rfl
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Fin.eta]
    omega

private theorem prop8SubstSlackIneq_negSlackEq {n t : Nat} (u : Fin t → CPLineq n) (j : Fin t) :
    prop8SubstSlackIneq u (cpNegate (prop8SlackEq n t u j)) = .zero n := by
  have hneg : ∀ l : CPLineq (n + t),
      prop8SubstSlackIneq u (cpNegate l) = cpNegate (prop8SubstSlackIneq u l) := by
    intro l
    refine cpLineq_ext (funext fun i => ?_) ?_
    · dsimp only [prop8SubstSlackIneq, cpNegate]
      have hs : intSum (List.finRange t) (fun j => -l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) =
          -intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).coeffs i) := by
        rw [← intSum_neg]
        exact intSum_congr fun j _ => Int.neg_mul _ _
      rw [hs]; omega
    · dsimp only [prop8SubstSlackIneq, cpNegate]
      have hs : intSum (List.finRange t) (fun j => -l.coeffs (prop8EmbedSlack n t j) * (u j).rhs) =
          -intSum (List.finRange t) (fun j => l.coeffs (prop8EmbedSlack n t j) * (u j).rhs) := by
        rw [← intSum_neg]
        exact intSum_congr fun j _ => Int.neg_mul _ _
      rw [hs]; omega
  rw [hneg, prop8SubstSlackIneq_slackEq]
  refine cpLineq_ext (funext fun _ => by simp [cpNegate, CPLineq.zero]) (by simp [cpNegate, CPLineq.zero])

private theorem prop8SubstSlackIneq_axiomNonneg {n t : Nat} (u : Fin t → CPLineq n)
    (v : Fin (n + t)) :
    prop8SubstSlackIneq u (CPLineqStep.ineq [] (.axiomNonneg v)) =
      if h : v.val < n then CPLineqStep.ineq [] (.axiomNonneg ⟨v.val, h⟩)
      else u ⟨v.val - n, by omega⟩ := by
  by_cases h1 : v.val < n
  · simp only [h1, ↓reduceDIte]
    refine cpLineq_ext (funext fun i => ?_) ?_
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq]
      have h0 : intSum (List.finRange t) (fun j =>
          (if prop8EmbedSlack n t j == v then (1 : Int) else 0) * (u j).coeffs i) = 0 :=
        intSum_zero_sep fun j _ => by
          have hne : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rw [h0, Int.add_zero]
      by_cases hi : i = ⟨v.val, h1⟩
      · have hbi : (i == ⟨v.val, h1⟩) = true := decide_eq_true hi
        have hbv : (prop8EmbedBase n t i == v) = true :=
          decide_eq_true (Fin.ext (by dsimp only [prop8EmbedBase]; rw [hi]))
        simp only [hbi, hbv, ↓reduceIte]
      · have hbi : (i == ⟨v.val, h1⟩) = false := decide_eq_false hi
        have hbv : (prop8EmbedBase n t i == v) = false :=
          decide_eq_false (fun heq => hi (Fin.ext (by
            have := congrArg Fin.val heq; dsimp only [prop8EmbedBase] at this; exact this)))
        simp only [hbi, hbv, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq]
      have h0 : intSum (List.finRange t) (fun j =>
          (if prop8EmbedSlack n t j == v then (1 : Int) else 0) * (u j).rhs) = 0 :=
        intSum_zero_sep fun j _ => by
          have hne : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rw [h0, Int.add_zero]
  · simp only [h1, ↓reduceDIte]
    let j0 : Fin t := ⟨v.val - n, by omega⟩
    refine cpLineq_ext (funext fun i => ?_) ?_
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq]
      have hbi : (prop8EmbedBase n t i == v) = false :=
        decide_eq_false (by intro heq; have := congrArg Fin.val heq; dsimp only [prop8EmbedBase] at this; omega)
      have hs := intSum_single_sep (List.nodup_finRange t) (List.mem_finRange j0)
        (f := fun j => (if prop8EmbedSlack n t j == v then (1 : Int) else 0) * (u j).coeffs i)
        fun j _ hne => by
          have hb : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; apply hne; apply Fin.ext
            have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; dsimp only [j0]; omega)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      have hb0 : (prop8EmbedSlack n t j0 == v) = true :=
        decide_eq_true (Fin.ext (by dsimp only [prop8EmbedSlack, j0]; omega))
      rw [hbi, hs, hb0]
      simp [j0]
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq]
      have hs := intSum_single_sep (List.nodup_finRange t) (List.mem_finRange j0)
        (f := fun j => (if prop8EmbedSlack n t j == v then (1 : Int) else 0) * (u j).rhs)
        fun j _ hne => by
          have hb : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; apply hne; apply Fin.ext
            have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; dsimp only [j0]; omega)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      have hb0 : (prop8EmbedSlack n t j0 == v) = true :=
        decide_eq_true (Fin.ext (by dsimp only [prop8EmbedSlack, j0]; omega))
      rw [hs, hb0]
      simp [j0]

private theorem prop8SubstSlackIneq_axiomUpper {n t : Nat} (u : Fin t → CPLineq n)
    (v : Fin (n + t)) :
    prop8SubstSlackIneq u (CPLineqStep.ineq [] (.axiomUpper v)) =
      if h : v.val < n then CPLineqStep.ineq [] (.axiomUpper ⟨v.val, h⟩)
      else prop8UpperBoundIneq (u ⟨v.val - n, by omega⟩) := by
  by_cases h1 : v.val < n
  · simp only [h1, ↓reduceDIte]
    refine cpLineq_ext (funext fun i => ?_) ?_
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq]
      have h0 : intSum (List.finRange t) (fun j =>
          (if prop8EmbedSlack n t j == v then (-1 : Int) else 0) * (u j).coeffs i) = 0 :=
        intSum_zero_sep fun j _ => by
          have hne : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rw [h0, Int.add_zero]
      by_cases hi : i = ⟨v.val, h1⟩
      · have hbi : (i == ⟨v.val, h1⟩) = true := decide_eq_true hi
        have hbv : (prop8EmbedBase n t i == v) = true :=
          decide_eq_true (Fin.ext (by dsimp only [prop8EmbedBase]; rw [hi]))
        simp only [hbi, hbv, ↓reduceIte]
      · have hbi : (i == ⟨v.val, h1⟩) = false := decide_eq_false hi
        have hbv : (prop8EmbedBase n t i == v) = false :=
          decide_eq_false (fun heq => hi (Fin.ext (by
            have := congrArg Fin.val heq; dsimp only [prop8EmbedBase] at this; exact this)))
        simp only [hbi, hbv, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq]
      have h0 : intSum (List.finRange t) (fun j =>
          (if prop8EmbedSlack n t j == v then (-1 : Int) else 0) * (u j).rhs) = 0 :=
        intSum_zero_sep fun j _ => by
          have hne : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rw [h0, Int.add_zero]
  · simp only [h1, ↓reduceDIte]
    let j0 : Fin t := ⟨v.val - n, by omega⟩
    refine cpLineq_ext (funext fun i => ?_) ?_
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq, prop8UpperBoundIneq]
      have hbi : (prop8EmbedBase n t i == v) = false :=
        decide_eq_false (by intro heq; have := congrArg Fin.val heq; dsimp only [prop8EmbedBase] at this; omega)
      have hs := intSum_single_sep (List.nodup_finRange t) (List.mem_finRange j0)
        (f := fun j => (if prop8EmbedSlack n t j == v then (-1 : Int) else 0) * (u j).coeffs i)
        fun j _ hne => by
          have hb : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; apply hne; apply Fin.ext
            have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; dsimp only [j0]; omega)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      have hb0 : (prop8EmbedSlack n t j0 == v) = true :=
        decide_eq_true (Fin.ext (by dsimp only [prop8EmbedSlack, j0]; omega))
      rw [hbi, hs, hb0]
      simp [j0]
    · dsimp only [prop8SubstSlackIneq, CPLineqStep.ineq, prop8UpperBoundIneq]
      have hs := intSum_single_sep (List.nodup_finRange t) (List.mem_finRange j0)
        (f := fun j => (if prop8EmbedSlack n t j == v then (-1 : Int) else 0) * (u j).rhs)
        fun j _ hne => by
          have hb : (prop8EmbedSlack n t j == v) = false := decide_eq_false (by
            intro heq; apply hne; apply Fin.ext
            have := congrArg Fin.val heq; dsimp only [prop8EmbedSlack] at this; dsimp only [j0]; omega)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      have hb0 : (prop8EmbedSlack n t j0 == v) = true :=
        decide_eq_true (Fin.ext (by dsimp only [prop8EmbedSlack, j0]; omega))
      rw [hs, hb0]
      simp only [↓reduceIte]
      change -1 + -1 * (u j0).rhs = -((u j0).rhs + 1)
      omega

private def prop8SubstStep {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (ubIdx : Fin t → Nat) (zeroIdx off : Nat) : CPLineqStep (n + t) → CPLineqStep n
  | .axiomNonneg v =>
      if h : v.val < n then .axiomNonneg ⟨v.val, h⟩
      else .axiomIneq (u ⟨v.val - n, by omega⟩)
  | .axiomUpper v =>
      if h : v.val < n then .axiomUpper ⟨v.val, h⟩
      else .scale 1 (ubIdx ⟨v.val - n, by omega⟩)
  | .axiomIneq l =>
      if l ∈ L₀.map (prop8LiftBaseIneq n t) then .axiomIneq (prop8SubstSlackIneq u l)
      else .scale 1 zeroIdx
  | .add i j => .add (off + i) (off + j)
  | .scale k i => .scale k (off + i)
  | .div d i => .div d (off + i)

private theorem prop8SubstRun_spec {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (pre : List (CPLineq n)) (ubIdx : Fin t → Nat) (zeroIdx : Nat)
    (hub : ∀ j : Fin t, ubIdx j < pre.length ∧
      pre.getD (ubIdx j) (.zero n) = prop8UpperBoundIneq (u j))
    (hzero : 0 < t → zeroIdx < pre.length ∧ pre.getD zeroIdx (.zero n) = .zero n) :
    ∀ (steps : List (CPLineqStep (n + t))) (prev : List (CPLineq (n + t))),
      cpLineqStepsValid (prop8SlackSystem L₀ u) prev steps = true →
      cpLineqStepsValid (prop8TargetSystem L₀ u) (pre ++ prev.map (prop8SubstSlackIneq u))
        (steps.map (prop8SubstStep L₀ u ubIdx zeroIdx pre.length)) = true ∧
      cpLineqRun (pre ++ prev.map (prop8SubstSlackIneq u))
          (steps.map (prop8SubstStep L₀ u ubIdx zeroIdx pre.length)) =
        pre ++ (cpLineqRun prev steps).map (prop8SubstSlackIneq u) := by
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [cpLineqStepsValid, Bool.and_eq_true] at hv
      have hs_eq : (prop8SubstStep L₀ u ubIdx zeroIdx pre.length s).ineq
          (pre ++ prev.map (prop8SubstSlackIneq u)) =
          prop8SubstSlackIneq u (s.ineq prev) := by
        cases s with
        | axiomNonneg v =>
            dsimp only [prop8SubstStep]
            change _ = prop8SubstSlackIneq u (CPLineqStep.ineq [] (.axiomNonneg v))
            rw [prop8SubstSlackIneq_axiomNonneg u v]
            split_ifs <;> rfl
        | axiomUpper v =>
            dsimp only [prop8SubstStep]
            change _ = prop8SubstSlackIneq u (CPLineqStep.ineq [] (.axiomUpper v))
            rw [prop8SubstSlackIneq_axiomUpper u v]
            by_cases h1 : v.val < n
            · simp only [h1, ↓reduceDIte]; rfl
            · simp only [h1, ↓reduceDIte, CPLineqStep.ineq]
              let j : Fin t := ⟨v.val - n, by omega⟩
              have hj := hub j
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj.1,
                ← List.getD_eq_getElem?_getD, hj.2, cpLineq_scale_one_sep]
        | axiomIneq l =>
            dsimp only [prop8SubstStep]
            by_cases hl : l ∈ L₀.map (prop8LiftBaseIneq n t)
            · simp only [hl, ↓reduceIte]; rfl
            · simp only [hl, Bool.false_eq_true, ↓reduceIte, CPLineqStep.ineq]
              have hm := of_decide_eq_true hv.1
              have hms : l ∈ eqsToIneqs ((List.finRange t).map (prop8SlackEq n t u)) :=
                (List.mem_append.mp hm).resolve_left hl
              have hsubst0 : prop8SubstSlackIneq u l = .zero n := by
                rcases List.mem_append.mp hms with hpos | hneg
                · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpos
                  exact prop8SubstSlackIneq_slackEq u j
                · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hneg
                  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
                  exact prop8SubstSlackIneq_negSlackEq u j
              have ht_pos : 0 < t := by
                rcases List.mem_append.mp hms with hpos | hneg
                · obtain ⟨j, _, _⟩ := List.mem_map.mp hpos; exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
                · obtain ⟨e, he, _⟩ := List.mem_map.mp hneg
                  obtain ⟨j, _, _⟩ := List.mem_map.mp he
                  exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
              have hz := hzero ht_pos
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hz.1,
                ← List.getD_eq_getElem?_getD, hz.2, cpLineq_scale_one_sep, hsubst0]
        | add i j =>
            dsimp only [prop8SubstStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, list_getD_append_right_sep,
              ← prop8SubstSlackIneq_zero u, list_getD_map_eq, list_getD_map_eq]
            exact (prop8SubstSlackIneq_add u _ _).symm
        | scale k i =>
            dsimp only [prop8SubstStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, ← prop8SubstSlackIneq_zero u, list_getD_map_eq]
            exact (prop8SubstSlackIneq_scale u k _).symm
        | div d i =>
            dsimp only [prop8SubstStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, ← prop8SubstSlackIneq_zero u, list_getD_map_eq]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hv
            exact (prop8SubstSlackIneq_div u hv.1.1.2 _
              (fun v => hv.1.2 v (List.mem_finRange v))).symm
      have hs_val : (prop8SubstStep L₀ u ubIdx zeroIdx pre.length s).isValid (prop8TargetSystem L₀ u)
          (pre ++ prev.map (prop8SubstSlackIneq u)) = true := by
        cases s with
        | axiomNonneg v =>
            dsimp only [prop8SubstStep]
            by_cases h1 : v.val < n
            · simp only [h1, ↓reduceDIte]; rfl
            · simp only [h1, ↓reduceDIte, CPLineqStep.isValid, decide_eq_true_eq]
              exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))
        | axiomUpper v =>
            dsimp only [prop8SubstStep]
            by_cases h1 : v.val < n
            · simp only [h1, ↓reduceDIte]; rfl
            · simp only [h1, ↓reduceDIte, CPLineqStep.isValid, decide_eq_true_eq, List.length_append]
              have := (hub ⟨v.val - n, by omega⟩).1
              omega
        | axiomIneq l =>
            dsimp only [prop8SubstStep]
            by_cases hl : l ∈ L₀.map (prop8LiftBaseIneq n t)
            · simp only [hl, ↓reduceIte, CPLineqStep.isValid, decide_eq_true_eq]
              obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
              rw [prop8SubstSlackIneq_liftBase]
              exact List.mem_append_left _ hl₀
            · simp only [hl, Bool.false_eq_true, ↓reduceIte, CPLineqStep.isValid,
                decide_eq_true_eq, List.length_append]
              have hm := of_decide_eq_true hv.1
              have hms : l ∈ eqsToIneqs ((List.finRange t).map (prop8SlackEq n t u)) :=
                (List.mem_append.mp hm).resolve_left hl
              have ht_pos : 0 < t := by
                rcases List.mem_append.mp hms with hpos | hneg
                · obtain ⟨j, _, _⟩ := List.mem_map.mp hpos; exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
                · obtain ⟨e, he, _⟩ := List.mem_map.mp hneg
                  obtain ⟨j, _, _⟩ := List.mem_map.mp he
                  exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
              have := (hzero ht_pos).1
              omega
        | add i j =>
            dsimp only [prop8SubstStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.length_append, List.length_map] at hv ⊢
            exact ⟨by omega, by omega⟩
        | scale k i =>
            dsimp only [prop8SubstStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, decide_eq_true_eq, List.length_append,
              List.length_map] at hv ⊢
            omega
        | div d i =>
            dsimp only [prop8SubstStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq, List.length_append, List.length_map] at hv ⊢
            refine ⟨⟨by omega, hv.1.1.2⟩, fun i' _ => ?_⟩
            rw [list_getD_append_right_sep, ← prop8SubstSlackIneq_zero u, list_getD_map_eq]
            exact prop8SubstSlackIneq_div_dvd u _ (fun v => hv.1.2 v (List.mem_finRange v)) i'
      have hih := ih (prev ++ [s.ineq prev]) hv.2
      have hmap : prev.map (prop8SubstSlackIneq u) ++ [prop8SubstSlackIneq u (s.ineq prev)] =
          (prev ++ [s.ineq prev]).map (prop8SubstSlackIneq u) := by simp
      simp only [List.map_cons, cpLineqStepsValid, cpLineqRun, hs_eq, Bool.and_eq_true,
        hs_val, true_and]
      rw [List.append_assoc, hmap]
      exact hih

/-- **Filmus–Hrubeš–Lauria (2016) Proposition 8 — Batch Slack Elimination
(`prop8_batch_slack_elim`):**
Given a syntactic derivation `ubSteps` of `u_j · x ≤ b_j + 1` (`prop8UpperBoundIneq (u j)`) for
all `j : Fin t` from `prop8TargetSystem L₀ u`, any syntactic refutation
`π : SyntacticCPLineqProof (prop8SlackSystem L₀ u)` yields a `SyntacticCPLineqProof (prop8TargetSystem L₀ u)`
of size at most `ubSteps.length + 2 + π.size`. -/
def prop8_batch_slack_elim {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (ubSteps : List (CPLineqStep n))
    (hub_valid : cpLineqStepsValid (prop8TargetSystem L₀ u) [] ubSteps = true)
    (ubIdx : Fin t → Nat)
    (hub_idx : ∀ j : Fin t, ubIdx j < (cpLineqRun [] ubSteps).length ∧
      (cpLineqRun [] ubSteps).getD (ubIdx j) (.zero n) = prop8UpperBoundIneq (u j))
    (π : SyntacticCPLineqProof (prop8SlackSystem L₀ u)) :
    SyntacticCPLineqProof (prop8TargetSystem L₀ u) :=
  let zeroTail : List (CPLineqStep n) :=
    if ht : 0 < t then [.axiomIneq (u ⟨0, ht⟩), .scale 0 ubSteps.length] else []
  let preSteps := ubSteps ++ zeroTail
  let pre := cpLineqRun [] preSteps
  let zeroIdx := ubSteps.length + 1
  have hpre_val : cpLineqStepsValid (prop8TargetSystem L₀ u) [] preSteps = true := by
    rw [cpLineqStepsValid_append, hub_valid, Bool.true_and]
    by_cases ht : 0 < t
    · dsimp only [zeroTail]
      simp only [ht, ↓reduceDIte, cpLineqStepsValid, CPLineqStep.isValid, cpLineqRun]
      have humem : u ⟨0, ht⟩ ∈ prop8TargetSystem L₀ u :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))
      have hlen_ub : (cpLineqRun [] ubSteps).length = ubSteps.length := by
        rw [cpLineqRun_length, List.length_nil, Nat.zero_add]
      rw [decide_eq_true humem, Bool.true_and, Bool.and_true, List.length_append,
        List.length_singleton, hlen_ub]
      exact decide_eq_true (Nat.lt_succ_self _)
    · dsimp only [zeroTail]
      simp only [ht, ↓reduceDIte]; rfl
  have hub_pre : ∀ j : Fin t, ubIdx j < pre.length ∧
      pre.getD (ubIdx j) (.zero n) = prop8UpperBoundIneq (u j) := fun j => by
    have hj := hub_idx j
    dsimp only [pre, preSteps]
    rw [cpLineqRun_append, cpLineqRun_length, cpLineqRun_prefix_getD _ _ hj.1]
    exact ⟨by omega, hj.2⟩
  have hzero_pre : 0 < t → zeroIdx < pre.length ∧ pre.getD zeroIdx (.zero n) = .zero n := by
    intro ht
    dsimp only [pre, preSteps, zeroTail, zeroIdx]
    simp only [ht, ↓reduceDIte]
    have hlen_ub : (cpLineqRun [] ubSteps).length = ubSteps.length := by
      rw [cpLineqRun_length, List.length_nil, Nat.zero_add]
    rw [cpLineqRun_append]
    let p0 := cpLineqRun [] ubSteps
    have h0_eq : (u ⟨0, ht⟩).scale 0 = CPLineq.zero n := by
      refine cpLineq_ext (funext fun _ => by simp [CPLineq.scale, CPLineq.zero])
        (by simp [CPLineq.scale, CPLineq.zero])
    have hg : (p0 ++ [u ⟨0, ht⟩]).getD ubSteps.length (.zero n) = u ⟨0, ht⟩ := by
      have h := list_getD_append_eq_sep p0 (u ⟨0, ht⟩) (.zero n)
      rwa [hlen_ub] at h
    have hrun_z : cpLineqRun p0 [.axiomIneq (u ⟨0, ht⟩), .scale 0 ubSteps.length] =
        p0 ++ [u ⟨0, ht⟩, .zero n] := by
      dsimp only [cpLineqRun, CPLineqStep.ineq]
      change cpLineqRun (p0 ++ [u ⟨0, ht⟩]) [.scale 0 ubSteps.length] = p0 ++ [u ⟨0, ht⟩, .zero n]
      dsimp only [cpLineqRun, CPLineqStep.ineq]
      rw [hg, h0_eq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hrun_z, List.length_append, List.length_cons, List.length_singleton, hlen_ub]
    refine ⟨by omega, ?_⟩
    rw [← hlen_ub, list_getD_append_right_sep]
    rfl
  let shifted := π.steps.map (prop8SubstStep L₀ u ubIdx zeroIdx pre.length)
  have hrun := prop8SubstRun_spec L₀ u pre ubIdx zeroIdx hub_pre hzero_pre π.steps [] π.valid
  { steps := preSteps ++ shifted
    valid := by
      rw [List.map_nil, List.append_nil] at hrun
      rw [cpLineqStepsValid_append, hpre_val, Bool.true_and]
      exact hrun.1
    nonempty := fun h => π.nonempty (by
      have hm := List.append_eq_nil_iff.mp h
      exact List.eq_nil_of_map_eq_nil hm.2)
    last_contra := by
      rw [List.map_nil, List.append_nil] at hrun
      rw [cpLineqRun_append, hrun.2]
      have hlen_pre : pre.length = preSteps.length := by
        dsimp only [pre]; rw [cpLineqRun_length, List.length_nil, Nat.zero_add]
      have hlen_sh : shifted.length = π.steps.length := List.length_map _
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      rw [List.length_append, hlen_sh, ← hlen_pre]
      have hsub : pre.length + π.steps.length - 1 = pre.length + (π.steps.length - 1) := by omega
      rw [hsub, list_getD_append_right_sep, ← prop8SubstSlackIneq_zero u, list_getD_map_eq]
      exact prop8SubstSlackIneq_isContradiction u π.last_contra }

/-- Exact size bound of `prop8_batch_slack_elim`: at most `ubSteps.length + 2 + π.size`. -/
theorem prop8_batch_slack_elim_size {n t : Nat} (L₀ : List (CPLineq n)) (u : Fin t → CPLineq n)
    (ubSteps : List (CPLineqStep n))
    (hub_valid : cpLineqStepsValid (prop8TargetSystem L₀ u) [] ubSteps = true)
    (ubIdx : Fin t → Nat)
    (hub_idx : ∀ j : Fin t, ubIdx j < (cpLineqRun [] ubSteps).length ∧
      (cpLineqRun [] ubSteps).getD (ubIdx j) (.zero n) = prop8UpperBoundIneq (u j))
    (π : SyntacticCPLineqProof (prop8SlackSystem L₀ u)) :
    (prop8_batch_slack_elim L₀ u ubSteps hub_valid ubIdx hub_idx π).size ≤
      ubSteps.length + 2 + π.size := by
  dsimp only [prop8_batch_slack_elim, SyntacticCPLineqProof.size]
  rw [List.length_append, List.length_append, List.length_map]
  split_ifs <;> simp

/-- **Proposition 8 (Single-Variable Specialization `prop8_single_slack_elim`):**
Replacing one inequality `u₀ · x ≥ b` (for which `u₀ · x ≤ b + 1` has an `s`-step syntactic
proof) with `u₀ · x - σ = b` changes syntactic Cutting Planes length by at most `s + 2` (`O(s)`). -/
def prop8_single_slack_elim {n : Nat} (L₀ : List (CPLineq n)) (u₀ : CPLineq n)
    (ubSteps : List (CPLineqStep n))
    (hub_valid : cpLineqStepsValid (prop8TargetSystem L₀ (fun _ : Fin 1 => u₀)) [] ubSteps = true)
    {ubIdx : Nat} (hub_lt : ubIdx < (cpLineqRun [] ubSteps).length)
    (hub_eq : (cpLineqRun [] ubSteps).getD ubIdx (.zero n) = prop8UpperBoundIneq u₀)
    (π : SyntacticCPLineqProof (prop8SlackSystem L₀ (fun _ : Fin 1 => u₀))) :
    SyntacticCPLineqProof (prop8TargetSystem L₀ (fun _ : Fin 1 => u₀)) :=
  prop8_batch_slack_elim L₀ (fun _ : Fin 1 => u₀) ubSteps hub_valid (fun _ => ubIdx)
    (fun _ => ⟨hub_lt, hub_eq⟩) π

/-- Size bound for single-variable Proposition 8 (`prop8_single_slack_elim_size`). -/
theorem prop8_single_slack_elim_size {n : Nat} (L₀ : List (CPLineq n)) (u₀ : CPLineq n)
    (ubSteps : List (CPLineqStep n))
    (hub_valid : cpLineqStepsValid (prop8TargetSystem L₀ (fun _ : Fin 1 => u₀)) [] ubSteps = true)
    {ubIdx : Nat} (hub_lt : ubIdx < (cpLineqRun [] ubSteps).length)
    (hub_eq : (cpLineqRun [] ubSteps).getD ubIdx (.zero n) = prop8UpperBoundIneq u₀)
    (π : SyntacticCPLineqProof (prop8SlackSystem L₀ (fun _ : Fin 1 => u₀))) :
    (prop8_single_slack_elim L₀ u₀ ubSteps hub_valid hub_lt hub_eq π).size ≤
      ubSteps.length + 2 + π.size :=
  prop8_batch_slack_elim_size L₀ _ ubSteps hub_valid _ _ π


/-! ## Section 2: Formula Encodings `T(A)`, `S(A)`, & `F(A)`, Claim 11, & Lemma 10 -/

/-- Total number of literal occurrences `P = ∑_i m_i` in a CNF `A`. -/
def fhl16TotalLits {N : Nat} (A : CNF N) : Nat :=
  (A.map List.length).sum

/-- Flattened list of all literal occurrences in `A`, in clause-major order. -/
def fhl16Lits {N : Nat} : CNF N → List (Lit N)
  | [] => []
  | c :: cs => c ++ fhl16Lits cs

/-- Length of `fhl16Lits A` equals `fhl16TotalLits A`. -/
theorem fhl16Lits_length {N : Nat} (A : CNF N) :
    (fhl16Lits A).length = fhl16TotalLits A := by
  induction A with
  | nil => rfl
  | cons c cs ih =>
      simp only [fhl16Lits, fhl16TotalLits, List.map_cons, List.sum_cons, List.length_append, ih]

/-- Lookup the `j`-th literal occurrence (`j : Fin (fhl16TotalLits A)`) in `A`. -/
def fhl16LitAt {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A)) : Lit N :=
  let lits := fhl16Lits A
  lits[j.val]'(by rw [fhl16Lits_length]; exact j.isLt)

/-- Enumerate `(c_i, etas_i)` for every clause `c_i` of `cs`, assigning consecutive selector
indices `etas_i : List (Fin P)` starting at offset `off`. -/
def fhl16ClauseSlots {N : Nat} (P : Nat) :
    (cs : CNF N) → (off : Nat) → off + fhl16TotalLits cs ≤ P → List (Clause N × List (Fin P))
  | [], _, _ => []
  | c :: cs, off, h =>
      have htot : c.length + fhl16TotalLits cs = fhl16TotalLits (c :: cs) := by
        simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
      let etas : List (Fin P) := (List.finRange c.length).map fun k =>
        ⟨off + k.val, by omega⟩
      (c, etas) :: fhl16ClauseSlots P cs (off + c.length) (by omega)

private theorem fhl16ClauseSlots_length {N : Nat} (P : Nat) :
    ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P),
      (fhl16ClauseSlots P cs off h).length = cs.length
  | [], _, _ => rfl
  | c :: cs, off, h => by
      simp only [fhl16ClauseSlots, List.length_cons, fhl16ClauseSlots_length]

private theorem fhl16ClauseSlots_props {N : Nat} (A : CNF N) :
    ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ fhl16TotalLits A),
      (∀ r (hr : r < fhl16TotalLits cs),
        (fhl16Lits A).get ⟨off + r, by rw [fhl16Lits_length]; omega⟩ =
          (fhl16Lits cs).get ⟨r, by rw [fhl16Lits_length]; exact hr⟩) →
      ∀ p ∈ fhl16ClauseSlots (fhl16TotalLits A) cs off h,
        p.1 ∈ cs ∧
        p.2.Nodup ∧
        p.2.length = p.1.length ∧
        ∀ (k : Nat) (hk : k < p.1.length) (hpk : k < p.2.length),
          fhl16LitAt A (p.2[k]'hpk) = p.1[k]'hk := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hp; cases hp
  | cons c cs ih =>
      intro off h hpre p hp
      dsimp only [fhl16ClauseSlots] at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · refine ⟨List.mem_cons_self, ?_, ?_, fun k hk hpk => ?_⟩
        · refine List.Nodup.map ?_ (List.nodup_finRange c.length)
          intro a b heq
          exact Fin.ext (by have hv := congrArg Fin.val heq; simp only at hv; omega)
        · simp only [List.length_map, List.length_finRange]
        · have htot : c.length + fhl16TotalLits cs = fhl16TotalLits (c :: cs) := by
            simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
          dsimp only at hk hpk
          have hr : k < fhl16TotalLits (c :: cs) := by rw [← htot]; omega
          have hpre_k := hpre k hr
          have hc_eq : (fhl16Lits (c :: cs)).get ⟨k, by rw [fhl16Lits_length]; exact hr⟩ = c[k]'hk := by
            dsimp only [fhl16Lits]
            simp only [List.get_eq_getElem, List.getElem_append_left hk]
          let lits := fhl16Lits A
          let etas : List (Fin (fhl16TotalLits A)) :=
            (List.finRange c.length).map fun m =>
              ⟨off + m.val, by have := m.isLt; rw [← htot] at h; omega⟩
          have heta_val : (etas[k]'hpk).val = off + k := by
            dsimp only [etas]
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
          dsimp only [fhl16LitAt]
          simp only [List.get_eq_getElem] at hpre_k hc_eq
          change lits[(etas[k]'hpk).val]'(by rw [fhl16Lits_length]; exact (etas[k]'hpk).isLt) = c[k]'hk
          simp only [heta_val]
          exact (hpre_k.trans hc_eq)
      · have htot : c.length + fhl16TotalLits cs = fhl16TotalLits (c :: cs) := by
          simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
        have hpre' : ∀ r (hr : r < fhl16TotalLits cs),
            (fhl16Lits A).get ⟨(off + c.length) + r, by rw [fhl16Lits_length]; omega⟩ =
              (fhl16Lits cs).get ⟨r, by rw [fhl16Lits_length]; exact hr⟩ := by
          intro r hr
          have h1 := hpre (c.length + r) (by omega)
          have h2 : (fhl16Lits (c :: cs)).get ⟨c.length + r, by rw [fhl16Lits_length]; omega⟩ =
              (fhl16Lits cs).get ⟨r, by rw [fhl16Lits_length]; exact hr⟩ := by
            dsimp only [fhl16Lits]
            simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
          simp only [List.get_eq_getElem] at h1 h2 ⊢
          have hadd : off + c.length + r = off + (c.length + r) := Nat.add_assoc _ _ _
          simp only [hadd]
          rw [h1, h2]
        have hih := ih (off + c.length) (by omega) hpre' p hrest
        exact ⟨List.mem_cons_of_mem _ hih.1, hih.2⟩

/-- Embed original variable `i : Fin N` into `Fin (N + P + P)` (`S(A)` / `F(A)`). -/
def fhl16BaseVar (N P : Nat) (i : Fin N) : Fin (N + P + P) :=
  prop8EmbedBase (N + P) P (prop8EmbedBase N P i)

/-- Embed clause-selector variable `η_j` (`j : Fin P`) into `Fin (N + P + P)`. -/
def fhl16EtaVar (N P : Nat) (j : Fin P) : Fin (N + P + P) :=
  prop8EmbedBase (N + P) P (prop8EmbedSlack N P j)

/-- Embed slack variable `σ_j` (`j : Fin P`) into `Fin (N + P + P)`. -/
def fhl16SigmaVar (N P : Nat) (j : Fin P) : Fin (N + P + P) :=
  prop8EmbedSlack (N + P) P j

/-- Lift a literal over `Fin N` into `Fin (N + P + P)`. -/
def fhl16LiftLit (N P : Nat) (lt : Lit N) : Lit (N + P + P) :=
  ⟨fhl16BaseVar N P lt.var, lt.sign⟩

/-- Selector sum equation `∑_{η ∈ etas} η = 1` in `Fin (N + P)`. -/
def fhl16SumEq (N P : Nat) (etas : List (Fin P)) : CPLineq (N + P) :=
  ⟨fun v => if h : N ≤ v.val then
      if (⟨v.val - N, by omega⟩ : Fin P) ∈ etas then 1 else 0
    else 0, 1⟩

/-- Literal-selector inequality `u_j - η_j ≥ 0` over `Fin (N + P)`. -/
def fhl16LitU {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A)) :
    CPLineq (N + fhl16TotalLits A) :=
  let lt := fhl16LitAt A j
  ⟨fun v =>
    if h : v.val < N then
      if lt.var == ⟨v.val, h⟩ then (if lt.sign then 1 else -1) else 0
    else if v.val == N + j.val then -1 else 0,
   if lt.sign then 0 else -1⟩

/-- Canonical `(c, etas)` slot enumeration of `A` starting at offset `0`. -/
def fhl16Slots {N : Nat} (A : CNF N) : List (Clause N × List (Fin (fhl16TotalLits A))) :=
  fhl16ClauseSlots (fhl16TotalLits A) A 0 (Nat.zero_add _).le

/-- List of all clause selector-sum equations `(4)` in `T(A)`. -/
def fhl16ClauseSumEqs {N : Nat} (A : CNF N) : List (CPLineq (N + fhl16TotalLits A)) :=
  (fhl16Slots A).map fun p => fhl16SumEq N (fhl16TotalLits A) p.2

/-- **Filmus–Hrubeš–Lauria (2016) System `T(A)`:** equations `(4)` `∑_j η_{i,j} = 1`
together with inequalities `(5)` `u_{i,j} - η_{i,j} ≥ 0`. -/
def fhl16T {N : Nat} (A : CNF N) : List (CPLineq (N + fhl16TotalLits A)) :=
  prop8TargetSystem (eqsToIneqs (fhl16ClauseSumEqs A)) (fhl16LitU A)

/-- List of slack equations `(6)` `u_{i,j} - η_{i,j} - σ_{i,j} = 0` over `Fin (N + P + P)`. -/
def fhl16SlackEqs {N : Nat} (A : CNF N) :
    List (CPLineq (N + fhl16TotalLits A + fhl16TotalLits A)) :=
  (List.finRange (fhl16TotalLits A)).map
    (prop8SlackEq (N + fhl16TotalLits A) (fhl16TotalLits A) (fhl16LitU A))

/-- **Filmus–Hrubeš–Lauria (2016) Equation System `S(A)`:** equations `(4)` and `(6)`. -/
def fhl16SEqs {N : Nat} (A : CNF N) :
    List (CPLineq (N + fhl16TotalLits A + fhl16TotalLits A)) :=
  (fhl16ClauseSumEqs A).map (prop8LiftBaseIneq (N + fhl16TotalLits A) (fhl16TotalLits A)) ++
    fhl16SlackEqs A

/-- Inequality encoding `eqsToIneqs (fhl16SEqs A)` of `S(A)`. -/
def fhl16S {N : Nat} (A : CNF N) :
    List (CPLineq (N + fhl16TotalLits A + fhl16TotalLits A)) :=
  eqsToIneqs (fhl16SEqs A)

/-- Pairwise negative clauses `¬v₁ ∨ ¬v₂` for all distinct ordered pairs in `vs`. -/
def pairNegClauses {n : Nat} : List (Fin n) → CNF n
  | [] => []
  | v :: vs => (vs.map fun w => [⟨v, false⟩, ⟨w, false⟩]) ++ pairNegClauses vs

private theorem pairNegClauses_length {n : Nat} (vs : List (Fin n)) :
    (pairNegClauses vs).length ≤ vs.length * vs.length := by
  induction vs with
  | nil => simp [pairNegClauses]
  | cons v vs ih =>
      simp only [pairNegClauses, List.length_append, List.length_map, List.length_cons]
      nlinarith

private theorem pairNegClauses_clause_len {n : Nat} {vs : List (Fin n)} {c : Clause n}
    (hc : c ∈ pairNegClauses vs) : c.length = 2 := by
  induction vs with
  | nil => cases hc
  | cons v vs ih =>
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h1; rfl
      · exact ih h2

private theorem mem_pairNegClauses_of_lt {n : Nat} :
    ∀ (vs : List (Fin n)) {a b : Nat} (ha : a < vs.length) (hb : b < vs.length) (_hab : a < b),
      [⟨vs[a]'ha, false⟩, ⟨vs[b]'hb, false⟩] ∈ pairNegClauses vs
  | [], _, _, ha, _, _ => False.elim (Nat.not_lt_zero _ ha)
  | v :: vs, a, b, ha, hb, hab => by
      dsimp only [pairNegClauses]
      cases a with
      | zero =>
          cases b with
          | zero => omega
          | succ b' =>
              refine List.mem_append_left _ (List.mem_map.mpr ?_)
              have hb' : b' < vs.length := Nat.lt_of_succ_lt_succ hb
              exact ⟨vs[b']'hb', List.getElem_mem hb', rfl⟩
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              exact List.mem_append_right _
                (mem_pairNegClauses_of_lt vs (Nat.lt_of_succ_lt_succ ha)
                  (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hab))

/-- The 4-clause CNF `Γ(u, η, σ)` encoding `u - η = σ` (`F(A)` equations `(8)`). -/
def fhl16GammaClauses (N P : Nat) (lt : Lit N) (j : Fin P) : CNF (N + P + P) :=
  let u := fhl16LiftLit N P lt
  let η := fhl16EtaVar N P j
  let σ := fhl16SigmaVar N P j
  [ [u, ⟨η, false⟩],
    [u, ⟨σ, false⟩],
    [⟨η, false⟩, ⟨σ, false⟩],
    [⟨u.var, !u.sign⟩, ⟨η, true⟩, ⟨σ, true⟩] ]

/-- Positive selector clauses `(7)` of `F(A)`. -/
def fhl16F_pos {N : Nat} (A : CNF N) :
    CNF (N + fhl16TotalLits A + fhl16TotalLits A) :=
  (fhl16Slots A).map fun p =>
    p.2.map fun η => ⟨fhl16EtaVar N (fhl16TotalLits A) η, true⟩

/-- Pairwise negative selector clauses `(7)` of `F(A)`. -/
def fhl16F_pairs {N : Nat} (A : CNF N) :
    CNF (N + fhl16TotalLits A + fhl16TotalLits A) :=
  (fhl16Slots A).flatMap fun p =>
    pairNegClauses (p.2.map (fhl16EtaVar N (fhl16TotalLits A)))

/-- Literal-slack equivalence clauses `(8)` of `F(A)`. -/
def fhl16F_gamma {N : Nat} (A : CNF N) :
    CNF (N + fhl16TotalLits A + fhl16TotalLits A) :=
  (List.finRange (fhl16TotalLits A)).flatMap fun j =>
    fhl16GammaClauses N (fhl16TotalLits A) (fhl16LitAt A j) j

/-- **Filmus–Hrubeš–Lauria (2016) Separating CNF `F(A)`:**
conjunction of selector clauses `(7)` (`fhl16F_pos ++ fhl16F_pairs`) and `Γ(u, η, σ)`
clauses `(8)` (`fhl16F_gamma`). -/
def fhl16F {N : Nat} (A : CNF N) : CNF (N + fhl16TotalLits A + fhl16TotalLits A) :=
  fhl16F_pos A ++ fhl16F_pairs A ++ fhl16F_gamma A


private theorem fhl16SumEq_eq_posClause {N P : Nat} {etas : List (Fin P)} (hnd : etas.Nodup) :
    prop8LiftBaseIneq (N + P) P (fhl16SumEq N P etas) =
      clauseToCPLineq (etas.map fun η => (⟨fhl16EtaVar N P η, true⟩ : Lit (N + P + P))) := by
  refine cpLineq_ext (funext fun v => ?_) ?_
  · dsimp only [prop8LiftBaseIneq, fhl16SumEq, clauseToCPLineq, fhl16EtaVar, prop8EmbedBase,
      prop8EmbedSlack]
    by_cases hltNP : v.val < N + P
    · simp only [hltNP, ↓reduceDIte]
      by_cases hgeN : N ≤ v.val
      · simp only [hgeN, ↓reduceDIte]
        let η₀ : Fin P := ⟨v.val - N, by omega⟩
        by_cases hmem : η₀ ∈ etas
        · have hcond : ((⟨v.val - N, by omega⟩ : Fin P) ∈ etas) = True := eq_true hmem
          simp only [hcond, ↓reduceIte]
          have hmem_l : (⟨⟨N + η₀.val, by omega⟩, true⟩ : Lit (N + P + P)) ∈
              etas.map (fun η => ⟨⟨N + η.val, by omega⟩, true⟩) :=
            List.mem_map.mpr ⟨η₀, hmem, rfl⟩
          change _ = intSum (etas.map fun η => (⟨⟨N + η.val, by omega⟩, true⟩ : Lit (N + P + P)))
            (fun l => if l.var == v then (if l.sign then 1 else -1) else 0)
          rw [intSum_single_sep (List.Nodup.map (fun a b heq => by
              have hv := congrArg (fun x : Lit _ => x.var.val) heq
              simp only at hv; exact Fin.ext (by omega)) hnd) hmem_l
            (fun l hl hne => by
              obtain ⟨η', _, rfl⟩ := List.mem_map.mp hl
              have hne_v : (⟨N + η'.val, by omega⟩ : Fin (N + P + P)) ≠ v := by
                intro heq; apply hne
                exact congrArg (fun x => (⟨x, true⟩ : Lit (N + P + P)))
                  (Fin.ext (by have hv := congrArg Fin.val heq; simp only [η₀] at hv ⊢; omega))
              have hbf : ((⟨N + η'.val, by omega⟩ : Fin (N + P + P)) == v) = false :=
                decide_eq_false hne_v
              dsimp only; simp only [hbf, Bool.false_eq_true, ↓reduceIte])]
          have hbv : ((⟨N + η₀.val, by omega⟩ : Fin (N + P + P)) == v) = true :=
            decide_eq_true (Fin.ext (by dsimp only [η₀]; omega))
          dsimp only; simp only [hbv, ↓reduceIte]
        · have hcond : ((⟨v.val - N, by omega⟩ : Fin P) ∈ etas) = False := eq_false hmem
          simp only [hcond, ↓reduceIte]
          symm
          refine intSum_zero_sep fun l hl => ?_
          obtain ⟨η', hη', rfl⟩ := List.mem_map.mp hl
          have hne_v : (⟨N + η'.val, by omega⟩ : Fin (N + P + P)) ≠ v := by
            intro heq; apply hmem
            have hv := congrArg Fin.val heq; simp only at hv
            have heqη : η₀ = η' := Fin.ext (by dsimp only [η₀]; omega)
            rw [heqη]; exact hη'
          have hbf : ((⟨N + η'.val, by omega⟩ : Fin (N + P + P)) == v) = false :=
            decide_eq_false hne_v
          dsimp only; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      · simp only [hgeN, ↓reduceDIte]
        symm
        refine intSum_zero_sep fun l hl => ?_
        obtain ⟨η', _, rfl⟩ := List.mem_map.mp hl
        have hne_v : (⟨N + η'.val, by omega⟩ : Fin (N + P + P)) ≠ v := by
          intro heq; have hv := congrArg Fin.val heq; simp only at hv; omega
        have hbf : ((⟨N + η'.val, by omega⟩ : Fin (N + P + P)) == v) = false :=
          decide_eq_false hne_v
        dsimp only; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    · simp only [hltNP, ↓reduceDIte]
      symm
      refine intSum_zero_sep fun l hl => ?_
      obtain ⟨η', _, rfl⟩ := List.mem_map.mp hl
      have hne_v : (⟨N + η'.val, by omega⟩ : Fin (N + P + P)) ≠ v := by
        intro heq; have hv := congrArg Fin.val heq; simp only at hv; omega
      have hbf : ((⟨N + η'.val, by omega⟩ : Fin (N + P + P)) == v) = false :=
        decide_eq_false hne_v
      dsimp only; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [prop8LiftBaseIneq, fhl16SumEq, clauseToCPLineq]
    have hz : intSum (etas.map fun η => (⟨fhl16EtaVar N P η, true⟩ : Lit (N + P + P)))
        (fun l => if l.sign then (0 : Int) else 1) = 0 :=
      intSum_zero_sep fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; rfl
    rw [hz, Int.sub_zero]

/-- Canonical inequality `-∑_{v ∈ vs} v ≥ -1` (i.e., `∑_{v ∈ vs} v ≤ 1`) over `Fin n`. -/
def negSumSubsetIneq {n : Nat} (vs : List (Fin n)) : CPLineq n :=
  ⟨fun w => if w ∈ vs then -1 else 0, -1⟩

private theorem pairNegClause_toCPLineq {n : Nat} {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂) :
    clauseToCPLineq [⟨v₁, false⟩, ⟨v₂, false⟩] = negSumSubsetIneq [v₁, v₂] := by
  refine cpLineq_ext (funext fun w => ?_) ?_
  · dsimp only [clauseToCPLineq, negSumSubsetIneq]
    rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
    by_cases h1 : v₁ = w
    · subst h1
      have hb1 : (v₁ == v₁) = true := decide_eq_true rfl
      have hb2 : (v₂ == v₁) = false := decide_eq_false hne.symm
      simp [hb1, hb2]
    · by_cases h2 : v₂ = w
      · subst h2
        have hb1 : (v₁ == v₂) = false := decide_eq_false h1
        have hb2 : (v₂ == v₂) = true := decide_eq_true rfl
        simp [hb1, hb2]
      · have hb1 : (v₁ == w) = false := decide_eq_false h1
        have hb2 : (v₂ == w) = false := decide_eq_false h2
        simp [hb1, hb2, Ne.symm h1, Ne.symm h2]
  · dsimp only [clauseToCPLineq, negSumSubsetIneq]
    simp only [intSum_cons, intSum_nil, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem negSumSubsetIneq_drop_take_combine {n : Nat} {xs : List (Fin n)} (hnd : xs.Nodup)
    {start len : Nat} (hlen : 2 ≤ len) (hbnd : start + (len + 1) ≤ xs.length) :
    let subL := negSumSubsetIneq ((xs.drop start).take len)
    let subR := negSumSubsetIneq ((xs.drop (start + 1)).take len)
    let x₀ := xs[start]'(by omega)
    let x₁ := xs[start + len]'(by omega)
    let pair := negSumSubsetIneq [x₀, x₁]
    ((subL.add subR).add pair).div 2 = negSumSubsetIneq ((xs.drop start).take (len + 1)) := by
  intro subL subR x₀ x₁ pair
  have hx₀_lt : start < xs.length := by omega
  have hx₁_lt : start + len < xs.length := by omega
  have hL_sub : (xs.drop start).take len = x₀ :: ((xs.drop (start + 1)).take (len - 1)) := by
    have hdr := List.drop_eq_getElem_cons hx₀_lt
    rw [hdr, ← Nat.succ_pred_eq_of_pos (by omega : 0 < len), List.take_succ_cons]
    rfl
  have hfull_sub : (xs.drop start).take (len + 1) = x₀ :: ((xs.drop (start + 1)).take len) := by
    rw [List.drop_eq_getElem_cons hx₀_lt, List.take_succ_cons]
  have hR_sub : (xs.drop (start + 1)).take len = ((xs.drop (start + 1)).take (len - 1)) ++ [x₁] := by
    have hsplit : len = (len - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hsplit]
    rw [List.take_add, List.drop_drop]
    have hdr : xs.drop ((start + 1) + (len - 1)) = x₁ :: xs.drop ((start + 1) + (len - 1) + 1) := by
      have heq : (start + 1) + (len - 1) = start + len := by omega
      simp only [heq]
      exact List.drop_eq_getElem_cons hx₁_lt
    rw [hdr, List.take_succ_cons, List.take_zero]
  have hdrop_nd : (xs.drop start).Nodup := hnd.drop
  have hfull_nd : ((xs.drop start).take (len + 1)).Nodup := hdrop_nd.take
  have hmid_nd : (x₀ :: ((xs.drop (start + 1)).take (len - 1) ++ [x₁])).Nodup := by
    have heq : x₀ :: ((xs.drop (start + 1)).take (len - 1) ++ [x₁]) =
        (xs.drop start).take (len + 1) := by
      rw [← hR_sub, ← hfull_sub]
    rw [heq]
    exact hfull_nd
  have hx₀_not_R : x₀ ∉ (xs.drop (start + 1)).take len := by
    rw [hfull_sub] at hfull_nd
    exact (List.nodup_cons.mp hfull_nd).1
  have hx₁_not_L : x₁ ∉ (xs.drop start).take len := by
    rw [hL_sub]
    intro hmem
    rcases List.mem_cons.mp hmem with h1 | h2
    · exact (List.nodup_cons.mp hmid_nd).1 (by rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
    · have hnd' := (List.nodup_cons.mp hmid_nd).2
      exact (List.nodup_append.mp hnd').2.2 x₁ h2 x₁ List.mem_cons_self rfl
  refine cpLineq_ext (funext fun w => ?_) ?_
  · dsimp only [CPLineq.div, CPLineq.add, subL, subR, pair, negSumSubsetIneq]
    by_cases hw0 : w = x₀
    · have hmL : w ∈ (xs.drop start).take len := by
        rw [hw0, hL_sub]; exact List.mem_cons_self
      have hmR : w ∉ (xs.drop (start + 1)).take len := by
        rw [hw0]; exact hx₀_not_R
      have hmF : w ∈ (xs.drop start).take (len + 1) := by
        rw [hw0, hfull_sub]; exact List.mem_cons_self
      have hmP : w ∈ [x₀, x₁] := by rw [hw0]; exact List.mem_cons_self
      simp only [eq_true hmL, eq_false hmR, eq_true hmP, eq_true hmF, ↓reduceIte]
      rfl
    · by_cases hw1 : w = x₁
      · have hmL : w ∉ (xs.drop start).take len := by
          rw [hw1]; exact hx₁_not_L
        have hmR : w ∈ (xs.drop (start + 1)).take len := by
          rw [hw1, hR_sub]; exact List.mem_append_right _ List.mem_cons_self
        have hmF : w ∈ (xs.drop start).take (len + 1) := by
          rw [hfull_sub]; exact List.mem_cons_of_mem _ hmR
        have hmP : w ∈ [x₀, x₁] := by
          rw [hw1]; exact List.mem_cons_of_mem _ List.mem_cons_self
        simp only [eq_false hmL, eq_true hmR, eq_true hmP, eq_true hmF, ↓reduceIte]
        rfl
      · have hmP : w ∉ [x₀, x₁] := by
          intro h
          rcases List.mem_cons.mp h with rfl | h'
          · exact hw0 rfl
          · exact hw1 (List.mem_singleton.mp h')
        by_cases hmR : w ∈ (xs.drop (start + 1)).take len
        · have hmMid : w ∈ (xs.drop (start + 1)).take (len - 1) := by
            rw [hR_sub, List.mem_append, List.mem_singleton] at hmR
            exact hmR.resolve_right hw1
          have hmL : w ∈ (xs.drop start).take len := by
            rw [hL_sub]; exact List.mem_cons_of_mem _ hmMid
          have hmF : w ∈ (xs.drop start).take (len + 1) := by
            rw [hfull_sub]; exact List.mem_cons_of_mem _ hmR
          simp only [eq_true hmL, eq_true hmR, eq_false hmP, eq_true hmF, ↓reduceIte]
          rfl
        · have hmL : w ∉ (xs.drop start).take len := by
            intro h
            rw [hL_sub, List.mem_cons] at h
            rcases h with rfl | hmMid
            · exact hw0 rfl
            · apply hmR; rw [hR_sub]; exact List.mem_append_left _ hmMid
          have hmF : w ∉ (xs.drop start).take (len + 1) := by
            intro h
            rw [hfull_sub, List.mem_cons] at h
            rcases h with rfl | hmr
            · exact hw0 rfl
            · exact hmR hmr
          simp only [eq_false hmL, eq_false hmR, eq_false hmP, eq_false hmF, ↓reduceIte]
          rfl
  · dsimp only [CPLineq.div, CPLineq.add, subL, subR, pair, negSumSubsetIneq, ceilDiv]
    rfl

private def claim11InitRow' {n : Nat} (xs : List (Fin n)) (start count : Nat)
    (hle : start + count + 1 ≤ xs.length) : List (CPLineqStep n) :=
  match count with
  | 0 => []
  | c + 1 =>
      let x₀ := xs[start]'(by omega)
      let x₁ := xs[start + 1]'(by omega)
      .axiomIneq (clauseToCPLineq [⟨x₀, false⟩, ⟨x₁, false⟩]) ::
        claim11InitRow' xs (start + 1) c (by omega)

private theorem claim11InitRow'_length {n : Nat} (xs : List (Fin n)) (start count : Nat)
    (hle : start + count + 1 ≤ xs.length) :
    (claim11InitRow' xs start count hle).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih =>
      dsimp only [claim11InitRow']
      rw [List.length_cons, ih (start + 1) (by omega)]

private theorem claim11InitRow'_spec {n : Nat} (base : List (CPLineq n))
    (xs : List (Fin n)) (hnd : xs.Nodup)
    (hpairs : ∀ c ∈ pairNegClauses xs, clauseToCPLineq c ∈ base) :
    ∀ (count start : Nat) (hle : start + count + 1 ≤ xs.length) (prev : List (CPLineq n)),
      let ss := claim11InitRow' xs start count hle
      cpLineqStepsValid base prev ss = true ∧
      ∀ (k : Nat) (_hk : k < count),
        prev.length + k < (cpLineqRun prev ss).length ∧
        (cpLineqRun prev ss).getD (prev.length + k) (.zero n) =
          negSumSubsetIneq ((xs.drop (start + k)).take 2) := by
  intro count
  induction count with
  | zero => intro start hle prev; exact ⟨rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ c ih =>
      intro start hle prev
      let x₀ := xs[start]'(by omega)
      let x₁ := xs[start + 1]'(by omega)
      let cl : Clause n := [⟨x₀, false⟩, ⟨x₁, false⟩]
      have hcl_mem : cl ∈ pairNegClauses xs :=
        mem_pairNegClauses_of_lt xs (by omega) (by omega) (by omega)
      have hne : x₀ ≠ x₁ := by
        intro heq
        exact hnd.getElem_inj_iff.mp heq |> fun h => by omega
      have hcl_eq : clauseToCPLineq cl = negSumSubsetIneq ((xs.drop start).take 2) := by
        have ht2 : (xs.drop start).take 2 = [x₀, x₁] := by
          rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
            List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
        rw [ht2]
        exact pairNegClause_toCPLineq hne
      let s1 : CPLineqStep n := .axiomIneq (clauseToCPLineq cl)
      let p1 := prev ++ [clauseToCPLineq cl]
      have hp1_len : p1.length = prev.length + 1 := by
        dsimp only [p1]; rw [List.length_append, List.length_singleton]
      have hih := ih (start + 1) (by omega) p1
      dsimp only [claim11InitRow']
      change cpLineqStepsValid base prev (s1 :: claim11InitRow' xs (start + 1) c _) = true ∧ _
      simp only [cpLineqStepsValid, CPLineqStep.isValid, s1, cpLineqRun, CPLineqStep.ineq,
        decide_eq_true (hpairs cl hcl_mem), Bool.true_and]
      refine ⟨hih.1, fun k hk => ?_⟩
      cases k with
      | zero =>
          rw [Nat.add_zero]
          refine ⟨?_, ?_⟩
          · rw [cpLineqRun_length, claim11InitRow'_length, hp1_len]; omega
          · rw [cpLineqRun_prefix_getD p1 _ (by rw [hp1_len]; omega)]
            rw [list_getD_append_eq_sep, hcl_eq, Nat.add_zero]
      | succ k' =>
          have hr := hih.2 k' (Nat.lt_of_succ_lt_succ hk)
          rw [hp1_len] at hr
          have heq1 : prev.length + (k' + 1) = prev.length + 1 + k' := by omega
          have heq2 : start + (k' + 1) = start + 1 + k' := by omega
          rw [heq1, heq2]
          exact hr

private def claim11StepRow {n : Nat} (xs : List (Fin n)) (len start : Nat) :
    (rowIdxs : List Nat) → Nat → start + len + rowIdxs.length ≤ xs.length + 1 →
      List (CPLineqStep n) × List Nat
  | [], _, _ => ([], [])
  | [_], _, _ => ([], [])
  | i₁ :: i₂ :: rest, off, h =>
      let x₀ := xs[start]'(by simp only [List.length_cons] at h; omega)
      let x₁ := xs[start + len]'(by simp only [List.length_cons] at h; omega)
      let st4 : List (CPLineqStep n) :=
        [.axiomIneq (clauseToCPLineq [⟨x₀, false⟩, ⟨x₁, false⟩]),
         .add i₁ i₂, .add off (off + 1), .div 2 (off + 2)]
      let recRes := claim11StepRow xs len (start + 1) (i₂ :: rest) (off + 4) (by
        simp only [List.length_cons] at h ⊢; omega)
      (st4 ++ recRes.1, (off + 3) :: recRes.2)

private theorem claim11StepRow_lengths {n : Nat} (xs : List (Fin n)) (len : Nat) :
    ∀ (rowIdxs : List Nat) (start off : Nat) (h : start + len + rowIdxs.length ≤ xs.length + 1),
      let res := claim11StepRow xs len start rowIdxs off h
      res.1.length ≤ 4 * rowIdxs.length ∧ res.2.length = rowIdxs.length - 1
  | [], _, _, _ => ⟨by simp [claim11StepRow], rfl⟩
  | [_], _, _, _ => ⟨by simp [claim11StepRow], rfl⟩
  | i₁ :: i₂ :: rest, start, off, h => by
      dsimp only [claim11StepRow]
      have hih := claim11StepRow_lengths xs len (i₂ :: rest) (start + 1) (off + 4) (by
        simp only [List.length_cons] at h ⊢; omega)
      simp only [List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel] at hih ⊢
      exact ⟨by omega, by omega⟩

private theorem claim11StepRow_spec {n : Nat} (base : List (CPLineq n))
    (xs : List (Fin n)) (hnd : xs.Nodup)
    (hpairs : ∀ c ∈ pairNegClauses xs, clauseToCPLineq c ∈ base)
    {len : Nat} (hlen : 2 ≤ len) :
    ∀ (rowIdxs : List Nat) (start : Nat) (prev : List (CPLineq n))
      (h : start + len + rowIdxs.length ≤ xs.length + 1),
      (∀ (k : Nat) (hk : k < rowIdxs.length),
        rowIdxs[k]'hk < prev.length ∧
        prev.getD (rowIdxs[k]'hk) (.zero n) = negSumSubsetIneq ((xs.drop (start + k)).take len)) →
      let res := claim11StepRow xs len start rowIdxs prev.length h
      cpLineqStepsValid base prev res.1 = true ∧
      ∀ (k : Nat) (hk : k < res.2.length),
        res.2[k]'hk < (cpLineqRun prev res.1).length ∧
        (cpLineqRun prev res.1).getD (res.2[k]'hk) (.zero n) =
          negSumSubsetIneq ((xs.drop (start + k)).take (len + 1)) := by
  intro rowIdxs
  induction rowIdxs with
  | nil => intro _ _ _ _; exact ⟨rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | cons i₁ tail ih =>
      cases tail with
      | nil => intro _ _ _ _; exact ⟨rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
      | cons i₂ rest =>
          intro start prev h hrow
          have hi₁ := hrow 0 (by simp)
          have hi₂ := hrow 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hi₁ hi₂
          let x₀ := xs[start]'(by simp only [List.length_cons] at h; omega)
          let x₁ := xs[start + len]'(by simp only [List.length_cons] at h; omega)
          let cl : Clause n := [⟨x₀, false⟩, ⟨x₁, false⟩]
          have hcl_mem : cl ∈ pairNegClauses xs :=
            mem_pairNegClauses_of_lt xs (by simp only [List.length_cons] at h; omega)
              (by simp only [List.length_cons] at h; omega) (by omega)
          have hne : x₀ ≠ x₁ := by
            intro heq; exact (hnd.getElem_inj_iff.mp heq |> fun h' => by omega)
          have hpair_eq : clauseToCPLineq cl = negSumSubsetIneq [x₀, x₁] :=
            pairNegClause_toCPLineq hne
          let l1 := clauseToCPLineq cl
          let l2 := (negSumSubsetIneq ((xs.drop start).take len)).add
            (negSumSubsetIneq ((xs.drop (start + 1)).take len))
          let l3 := l1.add l2
          let l4 := l3.div 2
          have hl4_eq : l4 = negSumSubsetIneq ((xs.drop start).take (len + 1)) := by
            have hc := negSumSubsetIneq_drop_take_combine hnd hlen
              (start := start) (by simp only [List.length_cons] at h; omega)
            have hcomm : l3 =
                ((negSumSubsetIneq ((xs.drop start).take len)).add
                  (negSumSubsetIneq ((xs.drop (start + 1)).take len))).add (negSumSubsetIneq [x₀, x₁]) := by
              rw [← hpair_eq]
              refine cpLineq_ext (funext fun v => ?_) ?_ <;>
                dsimp only [l3, l2, l1, CPLineq.add] <;> omega
            dsimp only [l4]
            rw [hcomm]
            exact hc
          let s1 : CPLineqStep n := .axiomIneq l1
          let s2 : CPLineqStep n := .add i₁ i₂
          let s3 : CPLineqStep n := .add prev.length (prev.length + 1)
          let s4 : CPLineqStep n := .div 2 (prev.length + 2)
          let p1 := prev ++ [l1]
          let p2 := p1 ++ [l2]
          let p3 := p2 ++ [l3]
          let p4 := p3 ++ [l4]
          have hp1_len : p1.length = prev.length + 1 := by
            dsimp only [p1]; rw [List.length_append, List.length_singleton]
          have hp2_len : p2.length = prev.length + 2 := by
            dsimp only [p2]; rw [List.length_append, List.length_singleton, hp1_len]
          have hp3_len : p3.length = prev.length + 3 := by
            dsimp only [p3]; rw [List.length_append, List.length_singleton, hp2_len]
          have hp4_len : p4.length = prev.length + 4 := by
            dsimp only [p4]; rw [List.length_append, List.length_singleton, hp3_len]
          have hs2_eq : s2.ineq p1 = l2 := by
            dsimp only [s2, CPLineqStep.ineq, p1]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi₁.1,
              ← List.getD_eq_getElem?_getD, hi₁.2]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi₂.1,
              ← List.getD_eq_getElem?_getD, hi₂.2]
          have hs3_eq : s3.ineq p2 = l3 := by
            dsimp only [s3, CPLineqStep.ineq]
            have hg1 : p2.getD prev.length (.zero n) = l1 := by
              dsimp only [p2, p1]
              rw [List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            have hg2 : p2.getD (prev.length + 1) (.zero n) = l2 := by
              have h' := list_getD_append_eq_sep p1 l2 (.zero n)
              rwa [hp1_len] at h'
            rw [hg1, hg2]
          have hs4_eq : s4.ineq p3 = l4 := by
            dsimp only [s4, CPLineqStep.ineq]
            have hg3 : p3.getD (prev.length + 2) (.zero n) = l3 := by
              have h' := list_getD_append_eq_sep p2 l3 (.zero n)
              rwa [hp2_len] at h'
            rw [hg3]
          have hrun4 : cpLineqRun prev [s1, s2, s3, s4] = p4 := by
            dsimp only [cpLineqRun, CPLineqStep.ineq, s1]
            change cpLineqRun p1 [s2, s3, s4] = p4
            dsimp only [cpLineqRun]; rw [hs2_eq]
            change cpLineqRun p2 [s3, s4] = p4
            dsimp only [cpLineqRun]; rw [hs3_eq]
            change cpLineqRun p3 [s4] = p4
            dsimp only [cpLineqRun]; rw [hs4_eq]
          have hdvd : ∀ v : Fin n, l3.coeffs v % 2 = 0 := by
            intro v
            have hstart_lt : start < xs.length := by
              simp only [List.length_cons] at h; omega
            have hL_sub : (xs.drop start).take len = x₀ :: ((xs.drop (start + 1)).take (len - 1)) := by
              have hlen_split : len = (len - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
              have hdr : xs.drop start = x₀ :: xs.drop (start + 1) :=
                List.drop_eq_getElem_cons hstart_lt
              conv_lhs => rw [hdr, hlen_split]
              rw [List.take_succ_cons]
            have hfull_sub : (xs.drop start).take (len + 1) = x₀ :: ((xs.drop (start + 1)).take len) := by
              rw [List.drop_eq_getElem_cons (by simp only [List.length_cons] at h; omega),
                List.take_succ_cons]
            have hR_sub : (xs.drop (start + 1)).take len =
                ((xs.drop (start + 1)).take (len - 1)) ++ [x₁] := by
              have hsplit : len = (len - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
              conv_lhs => rw [hsplit]
              rw [List.take_add, List.drop_drop]
              have hdr2 : xs.drop ((start + 1) + (len - 1)) =
                  x₁ :: xs.drop ((start + 1) + (len - 1) + 1) := by
                have heq : (start + 1) + (len - 1) = start + len := by omega
                simp only [heq]
                exact List.drop_eq_getElem_cons (by simp only [List.length_cons] at h; omega)
              rw [hdr2, List.take_succ_cons, List.take_zero]
            have hdrop_nd : (xs.drop start).Nodup := hnd.drop
            have hfull_nd : ((xs.drop start).take (len + 1)).Nodup := hdrop_nd.take
            have hx₀_mem_L : x₀ ∈ (xs.drop start).take len := by rw [hL_sub]; exact List.mem_cons_self
            have hx₀_nmem_R : x₀ ∉ (xs.drop (start + 1)).take len := by
              rw [hfull_sub] at hfull_nd; exact (List.nodup_cons.mp hfull_nd).1
            have hx₁_mem_R : x₁ ∈ (xs.drop (start + 1)).take len := by
              rw [hR_sub]; exact List.mem_append_right _ List.mem_cons_self
            have hx₁_nmem_L : x₁ ∉ (xs.drop start).take len := by
              have hmid_nd : (x₀ :: ((xs.drop (start + 1)).take (len - 1) ++ [x₁])).Nodup := by
                have heq : x₀ :: ((xs.drop (start + 1)).take (len - 1) ++ [x₁]) =
                    (xs.drop start).take (len + 1) := by
                  rw [← hR_sub, ← hfull_sub]
                rwa [heq]
              rw [hL_sub]
              intro hm
              rcases List.mem_cons.mp hm with h01 | hmid
              · exact hne h01.symm
              · exact (List.nodup_append.mp (List.nodup_cons.mp hmid_nd).2).2.2 x₁ hmid x₁
                  List.mem_cons_self rfl
            dsimp only [l3, l2, l1, CPLineq.add, negSumSubsetIneq]
            rw [hpair_eq]
            dsimp only [negSumSubsetIneq]
            by_cases h1 : v ∈ [x₀, x₁] <;> by_cases h2 : v ∈ (xs.drop start).take len <;>
              by_cases h3 : v ∈ (xs.drop (start + 1)).take len
            · exfalso
              rcases List.mem_cons.mp h1 with rfl | h1'
              · exact hx₀_nmem_R h3
              · rw [List.mem_singleton.mp h1'] at h2; exact hx₁_nmem_L h2
            · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]; rfl
            · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]; rfl
            · exfalso
              rcases List.mem_cons.mp h1 with rfl | h1'
              · exact h2 hx₀_mem_L
              · rw [List.mem_singleton.mp h1'] at h3; exact h3 hx₁_mem_R
            · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]; rfl
            · exfalso
              rw [hL_sub, List.mem_cons] at h2
              rcases h2 with rfl | hmid
              · exact h1 List.mem_cons_self
              · apply h3; rw [hR_sub]; exact List.mem_append_left _ hmid
            · exfalso
              rw [hR_sub, List.mem_append, List.mem_singleton] at h3
              rcases h3 with hmid | rfl
              · apply h2; rw [hL_sub]; exact List.mem_cons_of_mem _ hmid
              · exact h1 (List.mem_cons_of_mem _ List.mem_cons_self)
            · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]; rfl
          have hval4 : cpLineqStepsValid base prev [s1, s2, s3, s4] = true := by
            dsimp only [cpLineqStepsValid]
            have hv1 : s1.isValid base prev = true := decide_eq_true (hpairs cl hcl_mem)
            have hp1_eq : prev ++ [s1.ineq prev] = p1 := rfl
            have hp2_eq : p1 ++ [s2.ineq p1] = p2 := by rw [hs2_eq]
            have hp3_eq : p2 ++ [s3.ineq p2] = p3 := by rw [hs3_eq]
            rw [hv1, hp1_eq, hp2_eq, hp3_eq]
            simp only [CPLineqStep.isValid, s2, s3, s4, Bool.true_and, Bool.and_true,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
            have hg3 : p3.getD (prev.length + 2) (.zero n) = l3 := by
              have h' := list_getD_append_eq_sep p2 l3 (.zero n)
              rwa [hp2_len] at h'
            refine ⟨⟨by rw [hp1_len]; omega, by rw [hp1_len]; omega⟩,
              ⟨by rw [hp2_len]; omega, by rw [hp2_len]; omega⟩,
              ⟨⟨by rw [hp3_len]; omega, by omega⟩, fun v _ => by rw [hg3]; exact hdvd v⟩⟩
          have hih := ih (start + 1) p4 (by simp only [List.length_cons] at h ⊢; omega)
            (fun k hk => by
              have hk' : k + 1 < (i₁ :: i₂ :: rest).length := by simp at hk ⊢; omega
              have hrowk := hrow (k + 1) hk'
              rw [List.getElem_cons_succ i₁ (i₂ :: rest) k hk'] at hrowk
              refine ⟨by rw [hp4_len]; omega, ?_⟩
              have hpre_p4 : p4 = prev ++ [l1, l2, l3, l4] := by
                dsimp only [p4, p3, p2, p1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [List.getD_eq_getElem?_getD, hpre_p4,
                List.getElem?_append_left hrowk.1, ← List.getD_eq_getElem?_getD]
              have hadd : start + 1 + k = start + (k + 1) := by omega
              rw [hadd]
              exact hrowk.2)
          rw [hp4_len] at hih
          dsimp only [claim11StepRow]
          change cpLineqStepsValid base prev ([s1, s2, s3, s4] ++ _) = true ∧ _
          rw [cpLineqStepsValid_append, cpLineqRun_append, hrun4, hval4, Bool.true_and]
          refine ⟨hih.1, fun k hk => ?_⟩
          cases k with
          | zero =>
              simp only [List.getElem_cons_zero, Nat.add_zero]
              refine ⟨?_, ?_⟩
              · have hpos_len : p4.length ≤ (cpLineqRun p4 (claim11StepRow xs len (start + 1)
                    (i₂ :: rest) (prev.length + 4)
                    (by simp only [List.length_cons] at h ⊢; omega)).1).length := by
                  rw [cpLineqRun_length]; omega
                rw [hp4_len] at hpos_len; omega
              · rw [cpLineqRun_prefix_getD p4 _ (by rw [hp4_len]; omega)]
                have h' := list_getD_append_eq_sep p3 l4 (.zero n)
                rw [hp3_len] at h'
                rw [h', hl4_eq]
          | succ k' =>
              simp only [List.getElem_cons_succ]
              have hk' : k' < (claim11StepRow xs len (start + 1) (i₂ :: rest) (prev.length + 4) _).2.length :=
                Nat.lt_of_succ_lt_succ hk
              have hr := hih.2 k' hk'
              have hadd : start + (k' + 1) = start + 1 + k' := by omega
              rw [hadd]
              exact hr

private def claim11BuildDP {n : Nat} (xs : List (Fin n)) (len : Nat) (rowIdxs : List Nat)
    (off : Nat) (h : len + rowIdxs.length ≤ xs.length + 1) :
    List (CPLineqStep n) × List Nat :=
  if hrem : rowIdxs.length ≤ 1 then ([], rowIdxs)
  else
    let res := claim11StepRow xs len 0 rowIdxs off (by simp only [Nat.zero_add]; exact h)
    let len1 := (claim11StepRow_lengths xs len rowIdxs 0 off (by simp only [Nat.zero_add]; exact h)).2
    have hdec : res.2.length < rowIdxs.length := by rw [len1]; omega
    let tail := claim11BuildDP xs (len + 1) res.2 (off + res.1.length) (by
      rw [len1]; omega)
    (res.1 ++ tail.1, tail.2)
termination_by rowIdxs.length

private theorem claim11BuildDP_length_le_aux {n : Nat} (xs : List (Fin n)) :
    ∀ (m len : Nat) (rowIdxs : List Nat) (off : Nat) (h : len + rowIdxs.length ≤ xs.length + 1),
      rowIdxs.length ≤ m →
      (claim11BuildDP xs len rowIdxs off h).1.length ≤ 4 * rowIdxs.length * rowIdxs.length := by
  intro m
  induction m with
  | zero =>
      intro len rowIdxs off h hm
      have hrem : rowIdxs.length ≤ 1 := by omega
      unfold claim11BuildDP
      simp [hrem]
  | succ m ih =>
      intro len rowIdxs off h hm
      unfold claim11BuildDP
      by_cases hrem : rowIdxs.length ≤ 1
      · simp [hrem]
      · simp only [hrem, ↓reduceDIte]
        have hlen1 := claim11StepRow_lengths xs len rowIdxs 0 off (by simp only [Nat.zero_add]; exact h)
        let res := claim11StepRow xs len 0 rowIdxs off (by simp only [Nat.zero_add]; exact h)
        have hih := ih (len + 1) res.2 (off + res.1.length)
          (by rw [hlen1.2]; omega) (by rw [hlen1.2]; omega)
        rw [List.length_append]
        have hsub : res.2.length + 1 = rowIdxs.length := by rw [hlen1.2]; omega
        calc
          (claim11StepRow xs len 0 rowIdxs off (by simp only [Nat.zero_add]; exact h)).1.length +
              (claim11BuildDP xs (len + 1) res.2 (off + res.1.length)
                (by rw [hlen1.2]; omega)).1.length ≤
            4 * rowIdxs.length + 4 * res.2.length * res.2.length :=
            Nat.add_le_add hlen1.1 hih
          _ ≤ 4 * rowIdxs.length * rowIdxs.length := by nlinarith

private theorem claim11BuildDP_length_le {n : Nat} (xs : List (Fin n)) (len : Nat)
    (rowIdxs : List Nat) (off : Nat) (h : len + rowIdxs.length ≤ xs.length + 1) :
    (claim11BuildDP xs len rowIdxs off h).1.length ≤ 4 * rowIdxs.length * rowIdxs.length :=
  claim11BuildDP_length_le_aux xs rowIdxs.length len rowIdxs off h (le_refl _)

private theorem claim11BuildDP_spec_aux {n : Nat} (base : List (CPLineq n))
    (xs : List (Fin n)) (hnd : xs.Nodup)
    (hpairs : ∀ c ∈ pairNegClauses xs, clauseToCPLineq c ∈ base) :
    ∀ (m : Nat) (rowIdxs : List Nat) (len : Nat) (prev : List (CPLineq n))
      (_hlen : 2 ≤ len) (h : len + rowIdxs.length ≤ xs.length + 1)
      (_hm : rowIdxs.length ≤ m) (_hne : rowIdxs ≠ []),
      (∀ (k : Nat) (hk : k < rowIdxs.length),
        rowIdxs[k]'hk < prev.length ∧
        prev.getD (rowIdxs[k]'hk) (.zero n) = negSumSubsetIneq ((xs.drop k).take len)) →
      let out := claim11BuildDP xs len rowIdxs prev.length h
      cpLineqStepsValid base prev out.1 = true ∧
      out.2.length = 1 ∧
      ∃ idx : Nat, out.2 = [idx] ∧
        idx < (cpLineqRun prev out.1).length ∧
        (cpLineqRun prev out.1).getD idx (.zero n) =
          negSumSubsetIneq (xs.take (len + rowIdxs.length - 1)) := by
  intro m
  induction m with
  | zero =>
      intro rowIdxs _ _ _ _ hm hne _
      exfalso; apply hne
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)
  | succ m ih =>
      intro rowIdxs len prev hlen h hm hne hrow
      unfold claim11BuildDP
      by_cases hrem : rowIdxs.length ≤ 1
      · simp only [hrem, ↓reduceDIte]
        cases rowIdxs with
        | nil => exact False.elim (hne rfl)
        | cons r rs =>
            simp only [List.length_cons] at hrem
            have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hrs
            have hr0 := hrow 0 (by simp)
            simp only [List.getElem_cons_zero, List.drop_zero] at hr0
            refine ⟨rfl, rfl, r, rfl, hr0.1, ?_⟩
            simp only [cpLineqRun, List.length_singleton, Nat.add_sub_cancel]
            exact hr0.2
      · simp only [hrem, ↓reduceDIte]
        have hm2 : 2 ≤ rowIdxs.length := by omega
        let res := claim11StepRow xs len 0 rowIdxs prev.length (by simp only [Nat.zero_add]; exact h)
        have hstep := claim11StepRow_spec base xs hnd hpairs hlen rowIdxs 0 prev
          (by simp only [Nat.zero_add]; exact h) (by simpa using hrow)
        have hlen_res := claim11StepRow_lengths xs len rowIdxs 0 prev.length
          (by simp only [Nat.zero_add]; exact h)
        have hm_res : res.2.length ≤ m := by rw [hlen_res.2]; omega
        have hne2 : res.2 ≠ [] := List.ne_nil_of_length_pos (by rw [hlen_res.2]; omega)
        let prev1 := cpLineqRun prev res.1
        have hp1_len : prev1.length = prev.length + res.1.length := cpLineqRun_length prev res.1
        have hih := ih res.2 (len + 1) prev1 (by omega)
          (by rw [hlen_res.2]; omega) hm_res hne2 (fun k hk => by
            have := hstep.2 k hk
            simpa only [Nat.zero_add] using this)
        obtain ⟨hih_v, hih_len, idx, hih_eq, hih_lt, hih_val⟩ := hih
        dsimp only [prev1, res] at hp1_len hih_v hih_len hih_eq hih_lt hih_val
        rw [hp1_len] at hih_v hih_len hih_eq hih_lt hih_val
        rw [cpLineqStepsValid_append, cpLineqRun_append, hstep.1, Bool.true_and]
        refine ⟨hih_v, hih_len, idx, hih_eq, hih_lt, ?_⟩
        rw [hih_val, hlen_res.2]
        congr 2; omega

private theorem claim11BuildDP_spec {n : Nat} (base : List (CPLineq n))
    (xs : List (Fin n)) (hnd : xs.Nodup)
    (hpairs : ∀ c ∈ pairNegClauses xs, clauseToCPLineq c ∈ base) :
    ∀ (rowIdxs : List Nat) (len : Nat) (prev : List (CPLineq n))
      (_hlen : 2 ≤ len) (h : len + rowIdxs.length ≤ xs.length + 1)
      (_hne : rowIdxs ≠ []),
      (∀ (k : Nat) (hk : k < rowIdxs.length),
        rowIdxs[k]'hk < prev.length ∧
        prev.getD (rowIdxs[k]'hk) (.zero n) = negSumSubsetIneq ((xs.drop k).take len)) →
      let out := claim11BuildDP xs len rowIdxs prev.length h
      cpLineqStepsValid base prev out.1 = true ∧
      out.2.length = 1 ∧
      ∃ idx : Nat, out.2 = [idx] ∧
        idx < (cpLineqRun prev out.1).length ∧
        (cpLineqRun prev out.1).getD idx (.zero n) =
          negSumSubsetIneq (xs.take (len + rowIdxs.length - 1)) :=
  fun rowIdxs len prev hlen h hne hrow =>
    claim11BuildDP_spec_aux base xs hnd hpairs rowIdxs.length rowIdxs len prev hlen h (le_refl _)
      hne hrow

/-- **Filmus–Hrubeš–Lauria (2016) Claim 11 (`fhl16_claim11_sum_le_one`):**
Given `xs : List (Fin n)` with `xs.Nodup` and `0 < xs.length`, derive `negSumSubsetIneq xs`
(`∑_{x ∈ xs} x ≤ 1`) from `pairNegClauses xs` in `≤ 4 * xs.length ^ 2 + xs.length` syntactic steps. -/
def fhl16_claim11_steps {n : Nat} (xs : List (Fin n)) (hpos : 0 < xs.length) :
    List (CPLineqStep n) × Nat :=
  if h1 : xs.length = 1 then
    ([.axiomUpper (xs[0]'hpos)], 0)
  else
    let c := xs.length - 1
    let init := claim11InitRow' xs 0 c (by omega)
    let row0 := List.range c
    let dp := claim11BuildDP xs 2 row0 c (by
      simp only [row0, List.length_range, c]; omega)
    let resIdx := dp.2.getD 0 0
    (init ++ dp.1, resIdx)

/-- Soundness and quadratic step-count bound for `fhl16_claim11_steps`. -/
theorem fhl16_claim11_sum_le_one {n : Nat} (base : List (CPLineq n))
    (xs : List (Fin n)) (hnd : xs.Nodup) (hpos : 0 < xs.length)
    (hpairs : ∀ c ∈ pairNegClauses xs, clauseToCPLineq c ∈ base) :
    let res := fhl16_claim11_steps xs hpos
    res.1.length ≤ 4 * xs.length * xs.length + xs.length ∧
    cpLineqStepsValid base [] res.1 = true ∧
    res.2 < (cpLineqRun [] res.1).length ∧
    (cpLineqRun [] res.1).getD res.2 (.zero n) = negSumSubsetIneq xs := by
  by_cases h1 : xs.length = 1
  · dsimp only [fhl16_claim11_steps]
    simp only [h1, ↓reduceDIte]
    let x₀ := xs[0]'hpos
    have hx_eq : xs = [x₀] := by
      cases xs with
      | nil => cases hpos
      | cons a tl =>
          simp only [List.length_cons] at h1
          exact congrArg (a :: ·) (List.eq_nil_of_length_eq_zero (by omega : tl.length = 0))
    have heq_ax : CPLineqStep.ineq [] (.axiomUpper x₀) = negSumSubsetIneq xs := by
      conv_rhs => rw [hx_eq]
      refine cpLineq_ext (funext fun w => ?_) rfl
      dsimp only [CPLineqStep.ineq, negSumSubsetIneq]
      by_cases hw : w = x₀
      · subst hw; simp
      · have hbf : (w == x₀) = false := decide_eq_false hw
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, hw]
    dsimp only [x₀] at heq_ax
    exact ⟨by simp only [List.length_singleton]; omega, rfl,
      by simp [cpLineqRun], by simp [cpLineqRun, heq_ax]⟩
  · have hge2 : 2 ≤ xs.length := by omega
    let c := xs.length - 1
    let init := claim11InitRow' xs 0 c (by omega)
    let row0 := List.range c
    let dp := claim11BuildDP xs 2 row0 c (by simp only [row0, List.length_range, c]; omega)
    have hinit_len : init.length = c := claim11InitRow'_length xs 0 c (by omega)
    have hinit := claim11InitRow'_spec base xs hnd hpairs c 0 (by omega) []
    have hdp := claim11BuildDP_spec base xs hnd hpairs row0 2 (cpLineqRun [] init)
      (le_refl 2) (by simp only [row0, List.length_range, c]; omega)
      (List.ne_nil_of_length_pos (by simp only [row0, List.length_range, c]; omega))
      (fun k hk => by
        simp only [row0, List.length_range] at hk
        have hget : row0[k]'(by simp only [row0, List.length_range]; exact hk) = k :=
          List.getElem_range (by simp only [List.length_range]; exact hk)
        rw [hget]
        have hr := hinit.2 k hk
        simp only [List.length_nil, Nat.zero_add] at hr
        exact hr)
    obtain ⟨hdp_v, _, idx, hdp_eq, hdp_lt, hdp_val⟩ := hdp
    have hrun_len : (cpLineqRun [] init).length = c := by
      rw [cpLineqRun_length, List.length_nil, Nat.zero_add, hinit_len]
    have hdp_len' := claim11BuildDP_length_le xs 2 row0 c
      (by simp only [row0, List.length_range, c]; omega)
    have hrow0_len : row0.length = c := List.length_range
    have hdp_len : dp.1.length ≤ 4 * c * c :=
      le_trans hdp_len' (by rw [hrow0_len])
    rw [hrun_len] at hdp_v hdp_eq hdp_lt hdp_val
    have hres_eq : fhl16_claim11_steps xs hpos = (init ++ dp.1, dp.2.getD 0 0) := by
      dsimp only [fhl16_claim11_steps]; simp only [h1, ↓reduceDIte]; rfl
    rw [hres_eq]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hinit_len]
      have hc_le : c ≤ xs.length := by omega
      nlinarith
    · rw [cpLineqStepsValid_append, hinit.1, Bool.true_and]
      exact hdp_v
    · rw [cpLineqRun_append, hdp_eq]
      exact hdp_lt
    · rw [cpLineqRun_append, hdp_eq]
      have hidx_eq : ([idx] : List Nat).getD 0 0 = idx := rfl
      rw [hidx_eq, hdp_val]
      have hlen_take : 2 + row0.length - 1 = xs.length := by
        rw [hrow0_len]; omega
      rw [hlen_take, List.take_length]

private def addNonnegVarsSteps {n : Nat} (curIdx off : Nat) : List (Fin n) → List (CPLineqStep n)
  | [] => []
  | w :: ws => [.axiomNonneg w, .add curIdx off] ++ addNonnegVarsSteps (off + 1) (off + 2) ws

private theorem addNonnegVarsSteps_length {n : Nat} (curIdx off : Nat) (ws : List (Fin n)) :
    (addNonnegVarsSteps curIdx off ws).length = 2 * ws.length := by
  induction ws generalizing curIdx off with
  | nil => rfl
  | cons w ws ih =>
      dsimp only [addNonnegVarsSteps]
      rw [List.length_append, List.length_cons, List.length_singleton,
        ih (off + 1) (off + 2), List.length_cons]
      omega

private theorem addNonnegVarsSteps_spec {n : Nat} (base : List (CPLineq n)) :
    ∀ (ws : List (Fin n)) (curIdx : Nat) (prev : List (CPLineq n)) (acc : CPLineq n),
      curIdx < prev.length →
      prev.getD curIdx (.zero n) = acc →
      let ss := addNonnegVarsSteps curIdx prev.length ws
      let outIdx := if ws.isEmpty then curIdx else prev.length + 2 * ws.length - 1
      cpLineqStepsValid base prev ss = true ∧
      outIdx < (cpLineqRun prev ss).length ∧
      (cpLineqRun prev ss).getD outIdx (.zero n) =
        ⟨fun v => acc.coeffs v + (ws.count v : Int), acc.rhs⟩ := by
  intro ws
  induction ws with
  | nil =>
      intro curIdx prev acc hlt heq
      dsimp only [addNonnegVarsSteps, cpLineqRun, List.isEmpty]
      simp only [↓reduceIte]
      refine ⟨rfl, hlt, ?_⟩
      rw [heq]
      refine cpLineq_ext (funext fun v => by simp) rfl
  | cons w ws ih =>
      intro curIdx prev acc hlt heq
      let l1 : CPLineq n := CPLineqStep.ineq [] (.axiomNonneg w)
      let l2 : CPLineq n := acc.add l1
      let s1 : CPLineqStep n := .axiomNonneg w
      let s2 : CPLineqStep n := .add curIdx prev.length
      let p1 := prev ++ [l1]
      let p2 := p1 ++ [l2]
      have hp1_len : p1.length = prev.length + 1 := by
        dsimp only [p1]; rw [List.length_append, List.length_singleton]
      have hp2_len : p2.length = prev.length + 2 := by
        dsimp only [p2]; rw [List.length_append, List.length_singleton, hp1_len]
      have hs2_eq : s2.ineq p1 = l2 := by
        dsimp only [s2, CPLineqStep.ineq, p1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          ← List.getD_eq_getElem?_getD, heq, list_getD_append_eq_sep]
      have hrun2 : cpLineqRun prev [s1, s2] = p2 := by
        dsimp only [cpLineqRun, s1]
        change cpLineqRun p1 [s2] = p2
        dsimp only [cpLineqRun]; rw [hs2_eq]
      have hval2 : cpLineqStepsValid base prev [s1, s2] = true := by
        dsimp only [cpLineqStepsValid, CPLineqStep.isValid, s1, s2, CPLineqStep.ineq]
        simp only [List.length_append, List.length_singleton, Bool.true_and, Bool.and_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩
      have hih := ih (prev.length + 1) p2 l2 (by rw [hp2_len]; omega) (by
        have h := list_getD_append_eq_sep p1 l2 (.zero n)
        rwa [hp1_len] at h)
      rw [hp2_len] at hih
      dsimp only [addNonnegVarsSteps]
      change cpLineqStepsValid base prev ([s1, s2] ++ _) = true ∧ _
      rw [cpLineqStepsValid_append, cpLineqRun_append, hrun2, hval2, Bool.true_and]
      refine ⟨hih.1, ?_, ?_⟩
      · cases ws with
        | nil =>
            dsimp only [addNonnegVarsSteps, cpLineqRun, List.isEmpty] at hih ⊢
            simp only [↓reduceIte, Bool.false_eq_true, List.length_singleton] at hih ⊢
            omega
        | cons hd tl =>
            have hne1 : (w :: hd :: tl).isEmpty = false := rfl
            have hne2 : (hd :: tl).isEmpty = false := rfl
            simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hih ⊢
            have heq_i : prev.length + 2 * (w :: hd :: tl).length - 1 =
                prev.length + 2 + 2 * (hd :: tl).length - 1 := by
              simp only [List.length_cons]; omega
            rw [heq_i]
            exact hih.2.1
      · have hacc_eq : (⟨fun v => l2.coeffs v + (ws.count v : Int), l2.rhs⟩ : CPLineq n) =
            ⟨fun v => acc.coeffs v + ((w :: ws).count v : Int), acc.rhs⟩ := by
          refine cpLineq_ext (funext fun v => ?_) ?_
          · dsimp only [l2, l1, CPLineq.add, CPLineqStep.ineq]
            rw [List.count_cons]
            by_cases hvw : w = v
            · subst hvw; simp; omega
            · have hbf : (w == v) = false := decide_eq_false hvw
              simp [hbf, Ne.symm hvw]
          · dsimp only [l2, l1, CPLineq.add, CPLineqStep.ineq]; omega
        rw [hacc_eq] at hih
        cases ws with
        | nil =>
            dsimp only [addNonnegVarsSteps, cpLineqRun, List.isEmpty] at hih ⊢
            simpa [hp2_len] using hih.2.2
        | cons hd tl =>
            have hne1 : (w :: hd :: tl).isEmpty = false := rfl
            have hne2 : (hd :: tl).isEmpty = false := rfl
            simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hih ⊢
            have heq_i : prev.length + 2 * (w :: hd :: tl).length - 1 =
                prev.length + 2 + 2 * (hd :: tl).length - 1 := by
              simp only [List.length_cons]; omega
            rw [heq_i]
            exact hih.2.2

/-- **Filmus–Hrubeš–Lauria (2016) Claim 11 Converse (`fhl16_claim11_pairs_of_sum`):**
From `negSumSubsetIneq xs` (`∑ x_i ≤ 1`, `xs.Nodup`) at line index `sumIdx` of `prev`,
derive `clauseToCPLineq [⟨x₁, false⟩, ⟨x₂, false⟩]` for distinct `x₁, x₂ ∈ xs` in `≤ 2 * xs.length`
syntactic steps. -/
def fhl16_claim11_pair_steps {n : Nat} (xs : List (Fin n)) (x₁ x₂ : Fin n)
    (sumIdx off : Nat) : List (CPLineqStep n) :=
  let others := xs.filter fun w => decide (w ≠ x₁ ∧ w ≠ x₂)
  addNonnegVarsSteps sumIdx off others

/-- Soundness and linear step bound for `fhl16_claim11_pair_steps`. -/
theorem fhl16_claim11_pairs_of_sum {n : Nat} (base : List (CPLineq n))
    (xs : List (Fin n)) (hnd : xs.Nodup) {x₁ x₂ : Fin n}
    (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs) (hne : x₁ ≠ x₂)
    (sumIdx : Nat) (prev : List (CPLineq n))
    (hidx : sumIdx < prev.length)
    (hsum : prev.getD sumIdx (.zero n) = negSumSubsetIneq xs) :
    let others := xs.filter fun w => decide (w ≠ x₁ ∧ w ≠ x₂)
    let ss := fhl16_claim11_pair_steps xs x₁ x₂ sumIdx prev.length
    let outIdx := if others.isEmpty then sumIdx else prev.length + 2 * others.length - 1
    ss.length ≤ 2 * xs.length ∧
    cpLineqStepsValid base prev ss = true ∧
    outIdx < (cpLineqRun prev ss).length ∧
    (cpLineqRun prev ss).getD outIdx (.zero n) =
      clauseToCPLineq [⟨x₁, false⟩, ⟨x₂, false⟩] := by
  let others := xs.filter fun w => decide (w ≠ x₁ ∧ w ≠ x₂)
  have hlen_le : others.length ≤ xs.length := List.length_filter_le _ _
  have hsp := addNonnegVarsSteps_spec base others sumIdx prev (negSumSubsetIneq xs) hidx hsum
  have hothers_nd : others.Nodup := List.Nodup.filter _ hnd
  have heq : (⟨fun v => (negSumSubsetIneq xs).coeffs v + (others.count v : Int),
        (negSumSubsetIneq xs).rhs⟩ : CPLineq n) =
      clauseToCPLineq [⟨x₁, false⟩, ⟨x₂, false⟩] := by
    rw [pairNegClause_toCPLineq hne]
    refine cpLineq_ext (funext fun v => ?_) rfl
    dsimp only [negSumSubsetIneq]
    by_cases hv : v ∈ others
    · have hmem_xs : v ∈ xs := (List.mem_filter.mp hv).1
      have hne12 : v ≠ x₁ ∧ v ≠ x₂ := of_decide_eq_true (List.mem_filter.mp hv).2
      have hcnt : others.count v = 1 := List.count_eq_one_of_mem hothers_nd hv
      simp [hmem_xs, hcnt, hne12.1, hne12.2]
    · have hcnt : others.count v = 0 := List.count_eq_zero.mpr hv
      rw [hcnt, Int.natCast_zero, Int.add_zero]
      by_cases h1 : v = x₁
      · subst h1; simp [hx₁]
      · by_cases h2 : v = x₂
        · subst h2; simp [hx₂]
        · have hnot_xs : v ∉ xs := by
            intro hm
            apply hv
            exact List.mem_filter.mpr ⟨hm, decide_eq_true ⟨h1, h2⟩⟩
          simp [hnot_xs, h1, h2]
  refine ⟨?_, hsp.1, hsp.2.1, ?_⟩
  · dsimp only [fhl16_claim11_pair_steps]
    rw [addNonnegVarsSteps_length]
    dsimp only [others] at hlen_le
    omega
  · rw [heq] at hsp
    exact hsp.2.2


/-! ### Part 2b: Generic Derivation Rebase & Lemma 10 (`F(A)` ↔ `S(A)`) -/

/-- Rebase a local `CPLineqStep` derivation (originally starting at line index `0`)
by shifting all internal line-reference indices by `off`. -/
def rebaseStep {n : Nat} (off : Nat) : CPLineqStep n → CPLineqStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .axiomIneq l
  | .add i j => .add (off + i) (off + j)
  | .scale k i => .scale k (off + i)
  | .div d i => .div d (off + i)

private theorem rebaseSteps_spec {n : Nat} (base : List (CPLineq n)) :
    ∀ (ss : List (CPLineqStep n)) (pre acc : List (CPLineq n)),
      cpLineqStepsValid base acc ss = true →
      cpLineqStepsValid base (pre ++ acc) (ss.map (rebaseStep pre.length)) = true ∧
      cpLineqRun (pre ++ acc) (ss.map (rebaseStep pre.length)) = pre ++ cpLineqRun acc ss := by
  intro ss
  induction ss with
  | nil => intro pre acc _; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
      intro pre acc hv
      dsimp only [cpLineqStepsValid] at hv
      rw [Bool.and_eq_true] at hv
      have hs_eq : (rebaseStep pre.length s).ineq (pre ++ acc) = s.ineq acc := by
        cases s with
        | axiomNonneg _ => rfl
        | axiomUpper _ => rfl
        | axiomIneq _ => rfl
        | add i j =>
            dsimp only [rebaseStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep, list_getD_append_right_sep]
        | scale k i =>
            dsimp only [rebaseStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep]
        | div d i =>
            dsimp only [rebaseStep, CPLineqStep.ineq]
            rw [list_getD_append_right_sep]
      have hs_val : (rebaseStep pre.length s).isValid base (pre ++ acc) = true := by
        have h1 := hv.1
        cases s with
        | axiomNonneg _ => exact h1
        | axiomUpper _ => exact h1
        | axiomIneq _ => exact h1
        | add i j =>
            dsimp only [rebaseStep, CPLineqStep.isValid] at h1 ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h1 ⊢
            exact ⟨by omega, by omega⟩
        | scale k i =>
            dsimp only [rebaseStep, CPLineqStep.isValid] at h1 ⊢
            simp only [decide_eq_true_eq, List.length_append] at h1 ⊢
            omega
        | div d i =>
            dsimp only [rebaseStep, CPLineqStep.isValid] at h1 ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
              List.length_append] at h1 ⊢
            refine ⟨⟨by omega, h1.1.2⟩, fun v hv_mem => ?_⟩
            rw [list_getD_append_right_sep]
            exact h1.2 v hv_mem
      have hih := ih pre (acc ++ [s.ineq acc]) hv.2
      simp only [List.map_cons, cpLineqStepsValid, cpLineqRun, hs_eq, hs_val, Bool.true_and]
      rw [← List.append_assoc] at hih
      exact hih

/-- Concatenate a list of self-contained local derivations `(steps, resultIdx)` using
`rebaseStep`, tracking the global output index of each target. -/
def collectLocalDerivs {n : Nat} {α : Type} (deriv : α → List (CPLineqStep n) × Nat) :
    List α → Nat → List (CPLineqStep n) × List Nat
  | [], _ => ([], [])
  | a :: as, off =>
      let d := deriv a
      let rest := collectLocalDerivs deriv as (off + d.1.length)
      (d.1.map (rebaseStep off) ++ rest.1, (off + d.2) :: rest.2)

private theorem collectLocalDerivs_length_le {n : Nat} {α : Type}
    (deriv : α → List (CPLineqStep n) × Nat) (B : Nat) :
    ∀ (xs : List α) (off : Nat),
      (∀ a ∈ xs, (deriv a).1.length ≤ B) →
      (collectLocalDerivs deriv xs off).1.length ≤ xs.length * B
  | [], _, _ => by simp [collectLocalDerivs]
  | a :: as, off, hB => by
      dsimp only [collectLocalDerivs]
      have ha : (deriv a).1.length ≤ B := hB a List.mem_cons_self
      have hrest := collectLocalDerivs_length_le deriv B as (off + (deriv a).1.length)
        (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      rw [List.length_append, List.length_map, List.length_cons]
      nlinarith

private theorem collectLocalDerivs_idx_length {n : Nat} {α : Type}
    (deriv : α → List (CPLineqStep n) × Nat) :
    ∀ (xs : List α) (off : Nat),
      (collectLocalDerivs deriv xs off).2.length = xs.length
  | [], _ => rfl
  | a :: as, off => by
      dsimp only [collectLocalDerivs]
      simp only [List.length_cons, collectLocalDerivs_idx_length deriv as (off + (deriv a).1.length)]

private theorem collectLocalDerivs_spec {n : Nat} {α : Type}
    (base : List (CPLineq n)) (targetIneq : α → CPLineq n)
    (deriv : α → List (CPLineqStep n) × Nat) :
    ∀ (xs : List α) (prev : List (CPLineq n)),
      (∀ a ∈ xs, cpLineqStepsValid base [] (deriv a).1 = true ∧
        (deriv a).2 < (cpLineqRun [] (deriv a).1).length ∧
        (cpLineqRun [] (deriv a).1).getD (deriv a).2 (.zero n) = targetIneq a) →
      let res := collectLocalDerivs deriv xs prev.length
      cpLineqStepsValid base prev res.1 = true ∧
      res.2.length = xs.length ∧
      ∀ (k : Nat) (hk : k < xs.length),
        let idx := res.2[k]'(by rw [collectLocalDerivs_idx_length]; exact hk)
        idx < (cpLineqRun prev res.1).length ∧
        (cpLineqRun prev res.1).getD idx (.zero n) = targetIneq (xs[k]'hk) := by
  intro xs
  induction xs with
  | nil =>
      intro prev _
      exact ⟨rfl, rfl, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | cons a as ih =>
      intro prev hxs
      have ha := hxs a List.mem_cons_self
      have hreb := rebaseSteps_spec base (deriv a).1 prev [] ha.1
      rw [List.append_nil] at hreb
      let p1 := cpLineqRun prev ((deriv a).1.map (rebaseStep prev.length))
      have hp1_eq : p1 = prev ++ cpLineqRun [] (deriv a).1 := hreb.2
      have hrun_len : (cpLineqRun [] (deriv a).1).length = (deriv a).1.length := by
        rw [cpLineqRun_length, List.length_nil, Nat.zero_add]
      have hp1_len : p1.length = prev.length + (deriv a).1.length := by
        rw [hp1_eq, List.length_append, hrun_len]
      have hih := ih p1 (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      rw [hp1_len] at hih
      dsimp only [collectLocalDerivs]
      rw [cpLineqStepsValid_append, cpLineqRun_append, hreb.1, Bool.true_and]
      refine ⟨hih.1, ?_, fun k hk => ?_⟩
      · simp only [List.length_cons, hih.2.1]
      · cases k with
        | zero =>
            simp only [List.getElem_cons_zero]
            have hidx_lt : prev.length + (deriv a).2 < p1.length := by
              rw [hp1_len, ← hrun_len]
              exact Nat.add_lt_add_left ha.2.1 prev.length
            refine ⟨?_, ?_⟩
            · have hp : p1.length ≤
                  (cpLineqRun p1 (collectLocalDerivs deriv as (prev.length + (deriv a).1.length)).1).length :=
                cpLineqRun_length p1 _ ▸ Nat.le_add_right _ _
              exact Nat.lt_of_lt_of_le hidx_lt hp
            · rw [cpLineqRun_prefix_getD p1 _ hidx_lt, hp1_eq, list_getD_append_right_sep]
              exact ha.2.2
        | succ k' =>
            simp only [List.getElem_cons_succ]
            have hk' : k' < as.length := Nat.lt_of_succ_lt_succ hk
            exact hih.2.2 k' hk'

private noncomputable def collectLookup {n : Nat} {α : Type} (targetIneq : α → CPLineq n)
    (targets : List α) (outIdxs : List Nat) (l : CPLineq n) : Nat :=
  if h : ∃ k : Fin targets.length, targetIneq (targets.get k) = l then
    outIdxs.getD (Classical.choose h).val 0
  else 0

private theorem collectLookup_spec {n : Nat} {α : Type}
    (base : List (CPLineq n)) (targetIneq : α → CPLineq n)
    (deriv : α → List (CPLineqStep n) × Nat) (targets : List α)
    (hspec : ∀ a ∈ targets, cpLineqStepsValid base [] (deriv a).1 = true ∧
      (deriv a).2 < (cpLineqRun [] (deriv a).1).length ∧
      (cpLineqRun [] (deriv a).1).getD (deriv a).2 (.zero n) = targetIneq a)
    {base₂ : List (CPLineq n)}
    (hcov : ∀ l ∈ base₂, ∃ a ∈ targets, targetIneq a = l) :
    let res := collectLocalDerivs deriv targets 0
    cpLineqStepsValid base [] res.1 = true ∧
    ∀ l ∈ base₂,
      collectLookup targetIneq targets res.2 l < (cpLineqRun [] res.1).length ∧
      (cpLineqRun [] res.1).getD (collectLookup targetIneq targets res.2 l) (.zero n) = l := by
  have hcol := collectLocalDerivs_spec base targetIneq deriv targets [] hspec
  simp only [List.length_nil] at hcol
  refine ⟨hcol.1, fun l hl => ?_⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := hcov l hl
  obtain ⟨k0, hk0_eq⟩ := List.mem_iff_get.mp ha_mem
  have hex : ∃ k : Fin targets.length, targetIneq (targets.get k) = l :=
    ⟨k0, by rw [hk0_eq]; exact ha_eq⟩
  dsimp only [collectLookup]
  simp only [hex, ↓reduceDIte]
  let k := Classical.choose hex
  have hk_eq : targetIneq (targets.get k) = l := Classical.choose_spec hex
  have hget := hcol.2.2 k.val k.isLt
  have hid_eq : (collectLocalDerivs deriv targets 0).2.getD k.val 0 =
      (collectLocalDerivs deriv targets 0).2[k.val]'(by
        rw [collectLocalDerivs_idx_length]; exact k.isLt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [collectLocalDerivs_idx_length]; exact k.isLt), Option.getD_some]
  rw [hid_eq]
  refine ⟨hget.1, ?_⟩
  rw [hget.2]
  simpa [List.get_eq_getElem] using hk_eq

private def allOrderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | v :: vs => (vs.map fun w => (v, w)) ++ allOrderedPairs vs

private theorem allOrderedPairs_length {α : Type} (vs : List α) :
    (allOrderedPairs vs).length ≤ vs.length * vs.length := by
  induction vs with
  | nil => simp [allOrderedPairs]
  | cons v vs ih =>
      simp only [allOrderedPairs, List.length_append, List.length_map, List.length_cons]
      nlinarith

private theorem mem_allOrderedPairs_spec {α : Type} :
    ∀ {xs : List α} (_hnd : xs.Nodup) {x₁ x₂ : α},
      (x₁, x₂) ∈ allOrderedPairs xs → x₁ ∈ xs ∧ x₂ ∈ xs ∧ x₁ ≠ x₂
  | [], _, _, _, h => by cases h
  | v :: vs, hnd, x₁, x₂, hmem => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨w, hw, heq⟩ := List.mem_map.mp h1
        injection heq with h1' h2'
        subst h1' h2'
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hw, fun heq => hnd'.1 (heq ▸ hw)⟩
      · have ih := mem_allOrderedPairs_spec hnd'.2 h2
        exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2.1, ih.2.2⟩

private theorem mem_pairNegClauses_iff_allOrderedPairs {n : Nat} (xs : List (Fin n)) (c : Clause n) :
    c ∈ pairNegClauses xs ↔
      ∃ p ∈ allOrderedPairs xs, c = [⟨p.1, false⟩, ⟨p.2, false⟩] := by
  induction xs with
  | nil => simp [pairNegClauses, allOrderedPairs]
  | cons v vs ih =>
      simp only [pairNegClauses, allOrderedPairs, List.mem_append, List.mem_map]
      constructor
      · intro h
        rcases h with ⟨w, hw, rfl⟩ | h2
        · exact ⟨(v, w), Or.inl ⟨w, hw, rfl⟩, rfl⟩
        · obtain ⟨p, hp, rfl⟩ := ih.mp h2
          exact ⟨p, Or.inr hp, rfl⟩
      · rintro ⟨p, (⟨w, hw, rfl⟩ | hp), rfl⟩
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr (ih.mpr ⟨p, hp, rfl⟩)

private theorem fhl16SumEq_neg_eq {N P : Nat} (etas : List (Fin P)) :
    cpNegate (prop8LiftBaseIneq (N + P) P (fhl16SumEq N P etas)) =
      negSumSubsetIneq (etas.map (fhl16EtaVar N P)) := by
  have hEtaVal : ∀ (η : Fin P), (fhl16EtaVar N P η).val = N + η.val := fun _ => rfl
  have hnot : ∀ (x : Fin (N + P + P)), (∀ η : Fin P, N + η.val ≠ x.val) →
      x ∉ etas.map (fhl16EtaVar N P) := by
    intro x hne hm
    obtain ⟨η, _, heq⟩ := List.mem_map.mp hm
    exact hne η (by rw [← hEtaVal η, heq])
  refine cpLineq_ext (funext fun v => ?_) rfl
  dsimp only [cpNegate, prop8LiftBaseIneq, fhl16SumEq, negSumSubsetIneq]
  by_cases hltNP : v.val < N + P
  · simp only [hltNP, ↓reduceDIte]
    by_cases hgeN : N ≤ v.val
    · simp only [hgeN, ↓reduceDIte]
      by_cases hm : (⟨v.val - N, by omega⟩ : Fin P) ∈ etas
      · have hm' : v ∈ etas.map (fhl16EtaVar N P) := List.mem_map.mpr
          ⟨⟨v.val - N, by omega⟩, hm, Fin.ext (by rw [hEtaVal]; dsimp only; omega)⟩
        simp only [eq_true hm, eq_true hm', ↓reduceIte]
      · have hm' : v ∉ etas.map (fhl16EtaVar N P) := by
          intro hmem
          obtain ⟨η, hη, heq⟩ := List.mem_map.mp hmem
          have hv : N + η.val = v.val := by rw [← hEtaVal η, congrArg Fin.val heq]
          exact hm ((show (⟨v.val - N, by omega⟩ : Fin P) = η from Fin.ext (by dsimp only; omega)) ▸ hη)
        simp only [eq_false hm, eq_false hm', ↓reduceIte, Bool.false_eq_true, Int.neg_zero]
    · have hm' : v ∉ etas.map (fhl16EtaVar N P) := hnot v (fun η => by omega)
      simp only [eq_false hgeN, ↓reduceDIte, eq_false hm', ↓reduceIte, Bool.false_eq_true, Int.neg_zero]
  · have hm' : v ∉ etas.map (fhl16EtaVar N P) := hnot v (fun η => by have := η.isLt; omega)
    simp only [eq_false hltNP, ↓reduceDIte, eq_false hm', ↓reduceIte, Bool.false_eq_true, Int.neg_zero]

private theorem clause_length_le_totalLits {N : Nat} :
    ∀ {A : CNF N} {c : Clause N}, c ∈ A → c.length ≤ fhl16TotalLits A
  | [], _, hc => False.elim (by cases hc)
  | c₀ :: cs, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hrest
      · simp only [fhl16TotalLits, List.map_cons, List.sum_cons]; omega
      · have ih := clause_length_le_totalLits hrest
        simp only [fhl16TotalLits, List.map_cons, List.sum_cons] at ih ⊢
        omega

private theorem fhl16Slots_mem {N : Nat} (A : CNF N) :
    ∀ p ∈ fhl16Slots A,
      p.1 ∈ A ∧ p.2.Nodup ∧ p.2.length = p.1.length ∧
      ∀ (k : Nat) (hk : k < p.1.length) (hpk : k < p.2.length),
        fhl16LitAt A (p.2[k]'hpk) = p.1[k]'hk :=
  fhl16ClauseSlots_props A A 0 (Nat.zero_add _).le (fun _ _ => by simp only [Nat.zero_add])

private theorem fhl16ClauseSlots_exists {N : Nat} (P : Nat) :
    ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P) {c : Clause N},
      c ∈ cs → ∃ etas : List (Fin P), (c, etas) ∈ fhl16ClauseSlots P cs off h
  | [], _, _, _, hc => False.elim (by cases hc)
  | c₀ :: cs, off, h, c, hc => by
      dsimp only [fhl16ClauseSlots]
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ⟨_, List.mem_cons_self⟩
      · obtain ⟨etas, het⟩ := fhl16ClauseSlots_exists P cs (off + c₀.length) (by
          have htot : c₀.length + fhl16TotalLits cs = fhl16TotalLits (c₀ :: cs) := by
            simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
          omega) hrest
        exact ⟨etas, List.mem_cons_of_mem _ het⟩

private def fhl16LitCoeff {n : Nat} (lt : Lit n) (v : Fin n) : Int :=
  if v = lt.var then (if lt.sign then 1 else -1) else 0

private theorem clauseToCPLineq_coeffs_cons {n : Nat} (l : Lit n) (ls : List (Lit n)) (v : Fin n) :
    (clauseToCPLineq (l :: ls)).coeffs v = fhl16LitCoeff l v + (clauseToCPLineq ls).coeffs v := by
  dsimp only [clauseToCPLineq, fhl16LitCoeff]
  rw [intSum_cons]
  simp only [beq_iff_eq]
  by_cases h : v = l.var
  · simp only [eq_true h, eq_true h.symm, ↓reduceIte]
  · simp only [eq_false h, eq_false (Ne.symm h), ↓reduceIte, Int.zero_add]

private theorem clause2_coeffs {n : Nat} (l₁ l₂ : Lit n) (v : Fin n) :
    (clauseToCPLineq [l₁, l₂]).coeffs v = fhl16LitCoeff l₁ v + fhl16LitCoeff l₂ v := by
  rw [clauseToCPLineq_coeffs_cons, clauseToCPLineq_coeffs_cons]
  simp [clauseToCPLineq, intSum_nil]

private theorem clause3_coeffs {n : Nat} (l₁ l₂ l₃ : Lit n) (v : Fin n) :
    (clauseToCPLineq [l₁, l₂, l₃]).coeffs v =
      fhl16LitCoeff l₁ v + fhl16LitCoeff l₂ v + fhl16LitCoeff l₃ v := by
  rw [clauseToCPLineq_coeffs_cons, clauseToCPLineq_coeffs_cons, clauseToCPLineq_coeffs_cons]
  have hnil : (clauseToCPLineq ([] : Clause n)).coeffs v = 0 := by simp [clauseToCPLineq, intSum_nil]
  rw [hnil]; omega

private theorem fhl16SlackEq_coeffs {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A))
    (v : Fin (N + fhl16TotalLits A + fhl16TotalLits A)) :
    let P := fhl16TotalLits A
    let lt := fhl16LitAt A j
    let u := fhl16LiftLit N P lt
    let η := fhl16EtaVar N P j
    let σ := fhl16SigmaVar N P j
    (prop8SlackEq (N + P) P (fhl16LitU A) j).coeffs v =
      fhl16LitCoeff u v + (if v = η then -1 else 0) + (if v = σ then -1 else 0) := by
  intro P lt u η σ
  dsimp only [prop8SlackEq, fhl16LitU, fhl16LitCoeff, lt, u, η, σ, fhl16LiftLit, fhl16BaseVar,
    fhl16EtaVar, fhl16SigmaVar, prop8EmbedBase, prop8EmbedSlack]
  by_cases hltN : v.val < N
  · have hltNP : v.val < N + P := by omega
    have hneη : v ≠ ⟨N + j.val, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    have hneσ : v ≠ ⟨N + P + j.val, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp only [hltNP, ↓reduceDIte, hltN, eq_false hneη, eq_false hneσ, ↓reduceIte, Int.add_zero]
    by_cases hvar : (fhl16LitAt A j).var = ⟨v.val, hltN⟩
    · have hv_u : v = ⟨(fhl16LitAt A j).var.val, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val hvar; simp at this; exact this.symm)
      have hb1 : ((fhl16LitAt A j).var == ⟨v.val, hltN⟩) = true := decide_eq_true hvar
      simp only [hb1, eq_true hv_u, ↓reduceIte]
    · have hv_u : v ≠ ⟨(fhl16LitAt A j).var.val, by omega⟩ :=
        fun h => hvar (Fin.ext (congrArg Fin.val h).symm)
      have hb1 : ((fhl16LitAt A j).var == ⟨v.val, hltN⟩) = false := decide_eq_false hvar
      simp only [hb1, eq_false hv_u, Bool.false_eq_true, ↓reduceIte]
  · by_cases hltNP : v.val < N + P
    · have hneu : v ≠ ⟨(fhl16LitAt A j).var.val, by omega⟩ :=
        fun h => hltN (by have := congrArg Fin.val h; simp at this; omega)
      have hneσ : v ≠ ⟨N + P + j.val, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      simp only [hltNP, ↓reduceDIte, hltN, eq_false hneu, eq_false hneσ, ↓reduceIte,
        Int.zero_add, Int.add_zero]
      by_cases hvj : v.val = N + j.val
      · have hv_η : v = ⟨N + j.val, by omega⟩ := Fin.ext hvj
        have hb1 : (v.val == N + j.val) = true := decide_eq_true hvj
        simp only [hb1, eq_true hv_η, ↓reduceIte]
      · have hv_η : v ≠ ⟨N + j.val, by omega⟩ := fun h => hvj (congrArg Fin.val h)
        have hb1 : (v.val == N + j.val) = false := decide_eq_false hvj
        simp only [hb1, eq_false hv_η, Bool.false_eq_true, ↓reduceIte]
    · have hneu : v ≠ ⟨(fhl16LitAt A j).var.val, by omega⟩ :=
        fun h => hltNP (by have := congrArg Fin.val h; simp at this; omega)
      have hneη : v ≠ ⟨N + j.val, by omega⟩ :=
        fun h => hltNP (by have := congrArg Fin.val h; simp at this; omega)
      simp only [hltNP, ↓reduceDIte, eq_false hneu, eq_false hneη, ↓reduceIte, Int.zero_add]
      by_cases hvj : v.val = N + P + j.val
      · have hv_σ : v = ⟨N + P + j.val, by omega⟩ := Fin.ext hvj
        have hb1 : (v.val == N + P + j.val) = true := decide_eq_true hvj
        simp only [hb1, eq_true hv_σ, ↓reduceIte]
      · have hv_σ : v ≠ ⟨N + P + j.val, by omega⟩ := fun h => hvj (congrArg Fin.val h)
        have hb1 : (v.val == N + P + j.val) = false := decide_eq_false hvj
        simp only [hb1, eq_false hv_σ, Bool.false_eq_true, ↓reduceIte]

private theorem fhl16Gamma_vars_ne {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A)) :
    let P := fhl16TotalLits A
    let u := (fhl16LiftLit N P (fhl16LitAt A j)).var
    let η := fhl16EtaVar N P j
    let σ := fhl16SigmaVar N P j
    u ≠ η ∧ u ≠ σ ∧ η ≠ σ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have hv := congrArg Fin.val h <;>
    dsimp only [fhl16LiftLit, fhl16BaseVar, fhl16EtaVar, fhl16SigmaVar, prop8EmbedBase,
      prop8EmbedSlack] at hv <;> omega

private theorem fn_eq_on_three {α : Type} [DecidableEq α] {x y z : α} {f g : α → Int}
    (hx : f x = g x) (hy : f y = g y) (hz : f z = g z)
    (hout : ∀ v, v ≠ x → v ≠ y → v ≠ z → f v = g v) :
    f = g := funext fun v =>
  if h1 : v = x then h1 ▸ hx
  else if h2 : v = y then h2 ▸ hy
  else if h3 : v = z then h3 ▸ hz
  else hout v h1 h2 h3

private theorem fhl16Gamma_clauses_eq {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A)) :
    let P := fhl16TotalLits A
    let lt := fhl16LitAt A j
    let u := fhl16LiftLit N P lt
    let η := fhl16EtaVar N P j
    let σ := fhl16SigmaVar N P j
    let slack := prop8SlackEq (N + P) P (fhl16LitU A) j
    let ustep : CPLineqStep (N + P + P) :=
      if lt.sign then .axiomUpper u.var else .axiomNonneg u.var
    clauseToCPLineq [u, ⟨η, false⟩] = slack.add (CPLineqStep.ineq [] (.axiomNonneg σ)) ∧
    clauseToCPLineq [u, ⟨σ, false⟩] = slack.add (CPLineqStep.ineq [] (.axiomNonneg η)) ∧
    clauseToCPLineq [⟨η, false⟩, ⟨σ, false⟩] = slack.add (CPLineqStep.ineq [] ustep) ∧
    clauseToCPLineq [⟨u.var, !u.sign⟩, ⟨η, true⟩, ⟨σ, true⟩] = cpNegate slack := by
  intro P lt u η σ slack ustep
  obtain ⟨huη, huσ, hησ⟩ := fhl16Gamma_vars_ne A j
  have hu_eq : fhl16LiftLit N (fhl16TotalLits A) (fhl16LitAt A j) = u := rfl
  have hη_eq : fhl16EtaVar N (fhl16TotalLits A) j = η := rfl
  have hσ_eq : fhl16SigmaVar N (fhl16TotalLits A) j = σ := rfl
  change u.var ≠ η at huη; change u.var ≠ σ at huσ; change η ≠ σ at hησ
  have hus : u.sign = lt.sign := rfl
  have hax_nonneg : ∀ (w v : Fin (N + P + P)),
      (CPLineqStep.ineq [] (.axiomNonneg w)).coeffs v = if v = w then 1 else 0 := fun w v => by
    dsimp only [CPLineqStep.ineq]
    by_cases h : v = w <;> simp [h, beq_iff_eq, Ne.symm]
  have hax_upper : ∀ (w v : Fin (N + P + P)),
      (CPLineqStep.ineq [] (.axiomUpper w)).coeffs v = if v = w then -1 else 0 := fun w v => by
    dsimp only [CPLineqStep.ineq]
    by_cases h : v = w <;> simp [h, beq_iff_eq, Ne.symm]
  refine ⟨cpLineq_ext (fn_eq_on_three (x := u.var) (y := η) (z := σ) ?_ ?_ ?_ ?_) ?_,
      cpLineq_ext (fn_eq_on_three (x := u.var) (y := η) (z := σ) ?_ ?_ ?_ ?_) ?_,
      cpLineq_ext (fn_eq_on_three (x := u.var) (y := η) (z := σ) ?_ ?_ ?_ ?_) ?_,
      cpLineq_ext (fn_eq_on_three (x := u.var) (y := η) (z := σ) ?_ ?_ ?_ ?_) ?_⟩
  · dsimp only [CPLineq.add, slack]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huη, eq_false huσ, Int.add_zero]
  · dsimp only [CPLineq.add, slack]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]
    simp only [↓reduceIte, Bool.false_eq_true, eq_false huη.symm, eq_false hησ,
      Int.zero_add, Int.add_zero]
  · dsimp only [CPLineq.add, slack]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huσ.symm, eq_false hησ.symm, Int.zero_add]; omega
  · intro v h1 h2 h3; dsimp only [CPLineq.add, slack]
    rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]; simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]; omega
  · dsimp only [clauseToCPLineq, CPLineq.add, CPLineqStep.ineq, prop8SlackEq, fhl16LitU, slack, u, fhl16LiftLit]
    rw [intSum_cons, intSum_cons, intSum_nil]; cases lt.sign <;> rfl
  · dsimp only [CPLineq.add, slack]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huη, eq_false huσ, Int.add_zero]
  · dsimp only [CPLineq.add, slack]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huη.symm, eq_false hησ, Int.zero_add]; omega
  · dsimp only [CPLineq.add, slack]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]
    simp only [↓reduceIte, Bool.false_eq_true, eq_false huσ.symm, eq_false hησ.symm,
      Int.zero_add, Int.add_zero]
  · intro v h1 h2 h3; dsimp only [CPLineq.add, slack]
    rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq, hax_nonneg]
    dsimp only [fhl16LitCoeff]; simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]; omega
  · dsimp only [clauseToCPLineq, CPLineq.add, CPLineqStep.ineq, prop8SlackEq, fhl16LitU, slack, u, fhl16LiftLit]
    rw [intSum_cons, intSum_cons, intSum_nil]; cases lt.sign <;> rfl
  · dsimp only [CPLineq.add, slack, ustep]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]
    cases hsign : lt.sign <;> simp only [hsign, ↓reduceIte, Bool.false_eq_true, eq_false huη,
      eq_false huσ, hax_nonneg, hax_upper, hus] <;> omega
  · dsimp only [CPLineq.add, slack, ustep]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]
    cases hsign : lt.sign <;> simp only [hsign, ↓reduceIte, Bool.false_eq_true, eq_false huη.symm,
      eq_false hησ, hax_nonneg, hax_upper] <;> omega
  · dsimp only [CPLineq.add, slack, ustep]; rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]
    cases hsign : lt.sign <;> simp only [hsign, ↓reduceIte, Bool.false_eq_true, eq_false huσ.symm,
      eq_false hησ.symm, hax_nonneg, hax_upper] <;> omega
  · intro v h1 h2 h3; dsimp only [CPLineq.add, slack, ustep]
    rw [clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]
    cases hsign : lt.sign <;> simp only [hsign, ↓reduceIte, Bool.false_eq_true, eq_false h1,
      eq_false h2, eq_false h3, hax_nonneg, hax_upper] <;> omega
  · dsimp only [clauseToCPLineq, CPLineq.add, prop8SlackEq, fhl16LitU, slack, ustep]
    rw [intSum_cons, intSum_cons, intSum_nil]
    cases hsign : lt.sign <;> simp only [hsign, ↓reduceIte, Bool.false_eq_true, CPLineqStep.ineq] <;> rfl
  · dsimp only [cpNegate, slack]; rw [clause3_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huη, eq_false huσ]
    cases u.sign <;> rfl
  · dsimp only [cpNegate, slack]; rw [clause3_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huη.symm, eq_false hησ]; omega
  · dsimp only [cpNegate, slack]; rw [clause3_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huσ.symm, eq_false hησ.symm]; omega
  · intro v h1 h2 h3; dsimp only [cpNegate, slack]
    rw [clause3_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
    dsimp only [fhl16LitCoeff]; simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]; rfl
  · dsimp only [clauseToCPLineq, cpNegate, prop8SlackEq, fhl16LitU, slack, u, fhl16LiftLit]
    rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil]
    cases lt.sign <;> rfl

private theorem fhl16Gamma_to_slack_spec {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A)) :
    let P := fhl16TotalLits A
    let lt := fhl16LitAt A j
    let u := fhl16LiftLit N P lt
    let η := fhl16EtaVar N P j
    let σ := fhl16SigmaVar N P j
    let c₀ := clauseToCPLineq [u, ⟨η, false⟩]
    let c₁ := clauseToCPLineq [u, ⟨σ, false⟩]
    let c₂ := clauseToCPLineq [⟨η, false⟩, ⟨σ, false⟩]
    (((c₀.add c₁).add c₂).div 2 = prop8SlackEq (N + P) P (fhl16LitU A) j) ∧
    (∀ v : Fin (N + P + P), ((c₀.add c₁).add c₂).coeffs v % 2 = 0) := by
  intro P lt u η σ c₀ c₁ c₂
  obtain ⟨huη, huσ, hησ⟩ := fhl16Gamma_vars_ne A j
  have hu_eq : fhl16LiftLit N (fhl16TotalLits A) (fhl16LitAt A j) = u := rfl
  have hη_eq : fhl16EtaVar N (fhl16TotalLits A) j = η := rfl
  have hσ_eq : fhl16SigmaVar N (fhl16TotalLits A) j = σ := rfl
  change u.var ≠ η at huη; change u.var ≠ σ at huσ; change η ≠ σ at hησ
  have hc0 := (fhl16Gamma_clauses_eq A j).1
  have hc1 := (fhl16Gamma_clauses_eq A j).2.1
  have hc2 := (fhl16Gamma_clauses_eq A j).2.2.1
  have hcomb : ∀ v, ((c₀.add c₁).add c₂).coeffs v =
      2 * (prop8SlackEq (N + P) P (fhl16LitU A) j).coeffs v := by
    refine congrFun (fn_eq_on_three (x := u.var) (y := η) (z := σ) ?_ ?_ ?_ ?_)
    · dsimp only [c₀, c₁, c₂, CPLineq.add]
      rw [clause2_coeffs, clause2_coeffs, clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
      dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, eq_false huη, eq_false huσ]
      cases u.sign <;> omega
    · dsimp only [c₀, c₁, c₂, CPLineq.add]
      rw [clause2_coeffs, clause2_coeffs, clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
      dsimp only [fhl16LitCoeff]; simp only [↓reduceIte, Bool.false_eq_true, eq_false huη.symm, eq_false hησ]; omega
    · dsimp only [c₀, c₁, c₂, CPLineq.add]
      rw [clause2_coeffs, clause2_coeffs, clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
      dsimp only [fhl16LitCoeff]
      simp only [↓reduceIte, Bool.false_eq_true, eq_false huσ.symm, eq_false hησ.symm]; omega
    · intro v h1 h2 h3; dsimp only [c₀, c₁, c₂, CPLineq.add]
      rw [clause2_coeffs, clause2_coeffs, clause2_coeffs, fhl16SlackEq_coeffs, hu_eq, hη_eq, hσ_eq]
      dsimp only [fhl16LitCoeff]; simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte]; rfl
  refine ⟨cpLineq_ext (funext fun v => ?_) ?_, fun v => by rw [hcomb v]; omega⟩
  · dsimp only [CPLineq.div]
    rw [hcomb v]
    omega
  · dsimp only [c₀, c₁, c₂, CPLineq.div, CPLineq.add, ceilDiv]
    rw [hc0, hc1, hc2]
    dsimp only [CPLineq.add, prop8SlackEq, fhl16LitU]
    cases hsign : lt.sign <;> simp only [hsign, ↓reduceIte, Bool.false_eq_true, CPLineqStep.ineq] <;> rfl

private theorem valid_3step_add {n : Nat} (base : List (CPLineq n)) (a : CPLineq n)
    (s2 : CPLineqStep n) (ha : a ∈ base) (hs2_base : s2.isValid base [a] = true) :
    let ss : List (CPLineqStep n) := [.axiomIneq a, s2, .add 0 1]
    cpLineqStepsValid base [] ss = true ∧
    (cpLineqRun [] ss).length = 3 ∧
    (cpLineqRun [] ss).getD 2 (.zero n) = a.add (s2.ineq [a]) := by
  let b := s2.ineq [a]
  refine ⟨?_, rfl, rfl⟩
  dsimp only [cpLineqStepsValid]
  have hv1 : (CPLineqStep.axiomIneq a).isValid base [] = true := decide_eq_true ha
  have hp1 : ([] ++ [(CPLineqStep.axiomIneq a).ineq []] : List (CPLineq n)) = [a] := rfl
  have hp2 : ([a] ++ [s2.ineq [a]] : List (CPLineq n)) = [a, b] := rfl
  rw [hv1, hp1, hs2_base, hp2]
  simp [CPLineqStep.isValid]

private theorem valid_6step_div2 {n : Nat} (base : List (CPLineq n)) (c0 c1 c2 : CPLineq n)
    (h0 : c0 ∈ base) (h1 : c1 ∈ base) (h2 : c2 ∈ base)
    (hdvd : ∀ v : Fin n, ((c0.add c1).add c2).coeffs v % 2 = 0) :
    let ss : List (CPLineqStep n) :=
      [.axiomIneq c0, .axiomIneq c1, .axiomIneq c2, .add 0 1, .add 3 2, .div 2 4]
    cpLineqStepsValid base [] ss = true ∧
    (cpLineqRun [] ss).length = 6 ∧
    (cpLineqRun [] ss).getD 5 (.zero n) = ((c0.add c1).add c2).div 2 := by
  let s3 := c0.add c1
  let s4 := s3.add c2
  let s5 := s4.div 2
  have hrun : cpLineqRun [] [.axiomIneq c0, .axiomIneq c1, .axiomIneq c2, .add 0 1, .add 3 2, .div 2 4] =
      [c0, c1, c2, s3, s4, s5] := rfl
  refine ⟨?_, by rw [hrun]; rfl, by rw [hrun]; rfl⟩
  dsimp only [cpLineqStepsValid]
  rw [show (CPLineqStep.axiomIneq c0).isValid base [] = true from decide_eq_true h0]
  change (true && ((CPLineqStep.axiomIneq c1).isValid base [c0] &&
    ((CPLineqStep.axiomIneq c2).isValid base [c0, c1] &&
      ((CPLineqStep.add 0 1).isValid base [c0, c1, c2] &&
        ((CPLineqStep.add 3 2).isValid base [c0, c1, c2, s3] &&
          ((CPLineqStep.div 2 4).isValid base [c0, c1, c2, s3, s4] && true)))))) = true
  rw [show (CPLineqStep.axiomIneq c1).isValid base [c0] = true from decide_eq_true h1]
  rw [show (CPLineqStep.axiomIneq c2).isValid base [c0, c1] = true from decide_eq_true h2]
  simp only [CPLineqStep.isValid, Bool.true_and, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.length_cons, List.length_nil]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, fun v _ => ?_⟩⟩
  change s4.coeffs v % 2 = 0
  exact hdvd v

private inductive FHL16STarget {N : Nat} (A : CNF N)
  | clausePos (p : Clause N × List (Fin (fhl16TotalLits A)))
  | clauseNeg (p : Clause N × List (Fin (fhl16TotalLits A)))
  | slackPos (j : Fin (fhl16TotalLits A))
  | slackNeg (j : Fin (fhl16TotalLits A))

private def fhl16STargetIneq {N : Nat} (A : CNF N) :
    FHL16STarget A → CPLineq (N + fhl16TotalLits A + fhl16TotalLits A)
  | .clausePos p =>
      prop8LiftBaseIneq (N + fhl16TotalLits A) (fhl16TotalLits A)
        (fhl16SumEq N (fhl16TotalLits A) p.2)
  | .clauseNeg p =>
      cpNegate (prop8LiftBaseIneq (N + fhl16TotalLits A) (fhl16TotalLits A)
        (fhl16SumEq N (fhl16TotalLits A) p.2))
  | .slackPos j =>
      prop8SlackEq (N + fhl16TotalLits A) (fhl16TotalLits A) (fhl16LitU A) j
  | .slackNeg j =>
      cpNegate (prop8SlackEq (N + fhl16TotalLits A) (fhl16TotalLits A) (fhl16LitU A) j)

private def fhl16FToSDeriv {N : Nat} (A : CNF N) :
    FHL16STarget A → List (CPLineqStep (N + fhl16TotalLits A + fhl16TotalLits A)) × Nat
  | .clausePos p =>
      ([.axiomIneq (fhl16STargetIneq A (.clausePos p))], 0)
  | .clauseNeg p =>
      let xs := p.2.map (fhl16EtaVar N (fhl16TotalLits A))
      if h : 0 < xs.length then fhl16_claim11_steps xs h else ([], 0)
  | .slackPos j =>
      let P := fhl16TotalLits A
      let lt := fhl16LitAt A j
      let u := fhl16LiftLit N P lt
      let η := fhl16EtaVar N P j
      let σ := fhl16SigmaVar N P j
      ([.axiomIneq (clauseToCPLineq [u, ⟨η, false⟩]),
        .axiomIneq (clauseToCPLineq [u, ⟨σ, false⟩]),
        .axiomIneq (clauseToCPLineq [⟨η, false⟩, ⟨σ, false⟩]),
        .add 0 1, .add 3 2, .div 2 4], 5)
  | .slackNeg j =>
      ([.axiomIneq (fhl16STargetIneq A (.slackNeg j))], 0)

private def fhl16STargetList {N : Nat} (A : CNF N) : List (FHL16STarget A) :=
  (fhl16Slots A).map .clausePos ++ (fhl16Slots A).map .clauseNeg ++
    (List.finRange (fhl16TotalLits A)).map .slackPos ++
    (List.finRange (fhl16TotalLits A)).map .slackNeg

private theorem fhl16STargetList_length {N : Nat} (A : CNF N) :
    (fhl16STargetList A).length = 2 * A.length + 2 * fhl16TotalLits A := by
  dsimp only [fhl16STargetList, fhl16Slots]
  simp only [List.length_append, List.length_map, List.length_finRange, fhl16ClauseSlots_length]
  omega

private theorem fhl16FToS_prefix_spec {N : Nat} (A : CNF N) (hne : ∀ c ∈ A, 0 < c.length) :
    let P := fhl16TotalLits A
    let base₁ := (fhl16F A).map clauseToCPLineq
    let res := collectLocalDerivs (fhl16FToSDeriv A) (fhl16STargetList A) 0
    res.1.length ≤ (2 * A.length + 2 * P) * (4 * P * P + P + 6) ∧
    cpLineqStepsValid base₁ [] res.1 = true ∧
    ∀ l ∈ fhl16S A,
      collectLookup (fhl16STargetIneq A) (fhl16STargetList A) res.2 l <
        (cpLineqRun [] res.1).length ∧
      (cpLineqRun [] res.1).getD
        (collectLookup (fhl16STargetIneq A) (fhl16STargetList A) res.2 l) (.zero (N + P + P)) = l := by
  intro P base₁ res
  have hB : ∀ t ∈ fhl16STargetList A, (fhl16FToSDeriv A t).1.length ≤ 4 * P * P + P + 6 := by
    intro t ht
    rcases t with p | p | j | j
    · dsimp only [fhl16FToSDeriv]; simp only [List.length_singleton]; omega
    · simp only [fhl16STargetList, List.mem_append, List.mem_map] at ht
      have hp : p ∈ fhl16Slots A := by
        rcases ht with ((⟨p', hp', h⟩ | ⟨p', hp', h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;>
          cases h; exact hp'
      have hlen_le : p.2.length ≤ P := by
        have hmem := fhl16Slots_mem A p hp
        have hlen_c : p.1.length ≤ P := clause_length_le_totalLits hmem.1
        omega
      dsimp only [fhl16FToSDeriv]
      by_cases hpos : 0 < (p.2.map (fhl16EtaVar N P)).length
      · have hpos' : 0 < (p.2.map (fhl16EtaVar N (fhl16TotalLits A))).length := hpos
        simp only [hpos', ↓reduceDIte]
        let xs := p.2.map (fhl16EtaVar N P)
        have hnd : xs.Nodup := List.Nodup.map (fun a b heq => by
          have hv := congrArg Fin.val heq
          dsimp only [fhl16EtaVar, prop8EmbedBase, prop8EmbedSlack] at hv
          exact Fin.ext (by omega)) (fhl16Slots_mem A p hp).2.1
        have hcl := fhl16_claim11_sum_le_one base₁ xs hnd hpos (fun c hc =>
          List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨p, hp, hc⟩))))
        have hxs_le : xs.length ≤ P := by simpa [xs] using hlen_le
        have := hcl.1
        nlinarith
      · have hpos' : ¬ (0 < (p.2.map (fhl16EtaVar N (fhl16TotalLits A))).length) := hpos
        simp only [hpos', ↓reduceDIte, List.length_nil]; omega
    · dsimp only [fhl16FToSDeriv]; simp only [List.length_cons, List.length_nil]; omega
    · dsimp only [fhl16FToSDeriv]; simp only [List.length_cons, List.length_nil]; omega
  have hlen_le := collectLocalDerivs_length_le (fhl16FToSDeriv A) (4 * P * P + P + 6)
    (fhl16STargetList A) 0 hB
  rw [fhl16STargetList_length] at hlen_le
  have hspec : ∀ t ∈ fhl16STargetList A, cpLineqStepsValid base₁ [] (fhl16FToSDeriv A t).1 = true ∧
      (fhl16FToSDeriv A t).2 < (cpLineqRun [] (fhl16FToSDeriv A t).1).length ∧
      (cpLineqRun [] (fhl16FToSDeriv A t).1).getD (fhl16FToSDeriv A t).2 (.zero (N + P + P)) =
        fhl16STargetIneq A t := by
    intro t ht
    rcases t with p | p | j | j
    · have hp : p ∈ fhl16Slots A := by
        simp only [fhl16STargetList, List.mem_append, List.mem_map] at ht
        rcases ht with ((⟨_, hp', h⟩ | ⟨_, hp', h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h; exact hp'
      have hnd := (fhl16Slots_mem A p hp).2.1
      have heq := fhl16SumEq_eq_posClause (N := N) (P := P) hnd
      have hmem : fhl16STargetIneq A (.clausePos p) ∈ base₁ := by
        dsimp only [fhl16STargetIneq]
        rw [heq]
        exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      exact ⟨by simp [fhl16FToSDeriv, cpLineqStepsValid, CPLineqStep.isValid, hmem],
        by simp [fhl16FToSDeriv, cpLineqRun], by dsimp only [fhl16FToSDeriv, cpLineqRun, CPLineqStep.ineq]; rfl⟩
    · have hp : p ∈ fhl16Slots A := by
        simp only [fhl16STargetList, List.mem_append, List.mem_map] at ht
        rcases ht with ((⟨_, hp', h⟩ | ⟨_, hp', h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h; exact hp'
      have hm := fhl16Slots_mem A p hp
      have hpos : 0 < (p.2.map (fhl16EtaVar N P)).length := by
        rw [List.length_map, hm.2.2.1]; exact hne p.1 hm.1
      have hnd : (p.2.map (fhl16EtaVar N P)).Nodup := List.Nodup.map (fun a b heq => by
        have hv := congrArg Fin.val heq
        dsimp only [fhl16EtaVar, prop8EmbedBase, prop8EmbedSlack] at hv
        exact Fin.ext (by omega)) hm.2.1
      have hcl := fhl16_claim11_sum_le_one base₁ (p.2.map (fhl16EtaVar N P)) hnd hpos
        (fun c hc => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p, hp, hc⟩))))
      have hpos' : 0 < (p.2.map (fhl16EtaVar N (fhl16TotalLits A))).length := hpos
      dsimp only [fhl16FToSDeriv, fhl16STargetIneq]
      simp only [hpos', ↓reduceDIte]
      refine ⟨hcl.2.1, hcl.2.2.1, ?_⟩
      rw [hcl.2.2.2, fhl16SumEq_neg_eq]
    · dsimp only [fhl16FToSDeriv, fhl16STargetIneq]
      have hc0_mem : clauseToCPLineq [fhl16LiftLit N P (fhl16LitAt A j),
          ⟨fhl16EtaVar N P j, false⟩] ∈ base₁ :=
        List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_finRange j, List.mem_cons_self⟩))
      have hc1_mem : clauseToCPLineq [fhl16LiftLit N P (fhl16LitAt A j),
          ⟨fhl16SigmaVar N P j, false⟩] ∈ base₁ :=
        List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      have hc2_mem : clauseToCPLineq [⟨fhl16EtaVar N P j, false⟩,
          ⟨fhl16SigmaVar N P j, false⟩] ∈ base₁ :=
        List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩))
      have hts := fhl16Gamma_to_slack_spec A j
      have hv6 := valid_6step_div2 base₁ _ _ _ hc0_mem hc1_mem hc2_mem hts.2
      refine ⟨hv6.1, by rw [hv6.2.1]; decide, ?_⟩
      rw [hv6.2.2, hts.1]
    · have hmem : fhl16STargetIneq A (.slackNeg j) ∈ base₁ := by
        dsimp only [fhl16STargetIneq]
        rw [← (fhl16Gamma_clauses_eq A j).2.2.2]
        exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_finRange j,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩))
      have hv1 : cpLineqStepsValid base₁ [] (fhl16FToSDeriv A (.slackNeg j)).1 = true := by
        dsimp only [fhl16FToSDeriv, cpLineqStepsValid, CPLineqStep.isValid]
        simp only [decide_eq_true hmem, Bool.and_self]
      exact ⟨hv1, by simp [fhl16FToSDeriv, cpLineqRun],
        by dsimp only [fhl16FToSDeriv, cpLineqRun, CPLineqStep.ineq, List.getD_cons_zero]; rfl⟩
  have hcov : ∀ l ∈ fhl16S A, ∃ t ∈ fhl16STargetList A, fhl16STargetIneq A t = l := by
    intro l hl
    dsimp only [fhl16S, eqsToIneqs, fhl16SEqs, fhl16SlackEqs, fhl16ClauseSumEqs] at hl
    rcases List.mem_append.mp hl with hpos | hneg
    · rcases List.mem_append.mp hpos with h4 | h6
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h4
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact ⟨.clausePos p, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map_of_mem hp))), rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h6
        exact ⟨.slackPos j, List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem hj)), rfl⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hneg
      rcases List.mem_append.mp he with h4 | h6
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h4
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
        exact ⟨.clauseNeg p, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem hp))), rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h6
        exact ⟨.slackNeg j, List.mem_append_right _ (List.mem_map_of_mem hj), rfl⟩
  have hcol := collectLookup_spec base₁ (fhl16STargetIneq A) (fhl16FToSDeriv A)
    (fhl16STargetList A) hspec hcov
  exact ⟨hlen_le, hcol.1, hcol.2⟩

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 10 (`F(A) ≤_p S(A)`, Syntactic `CP`):**
Every syntactic `CP` refutation of `S(A)` compiles to a syntactic `CP` refutation of `F(A)`
with polynomial `O((|A| + |S(A)|) · P^2)` additive overhead. -/
noncomputable def fhl16_lemma10_F_to_S {N : Nat} (A : CNF N)
    (π : SyntacticCPLineqProof (fhl16S A)) :
    SyntacticCPLineqProof ((fhl16F A).map clauseToCPLineq) :=
  if hne : ∀ c ∈ A, 0 < c.length then
    let res := collectLocalDerivs (fhl16FToSDeriv A) (fhl16STargetList A) 0
    have hsp := fhl16FToS_prefix_spec A hne
    cpLineqCompose res.1 hsp.2.1 (collectLookup (fhl16STargetIneq A) (fhl16STargetList A) res.2)
      hsp.2.2 π
  else
    let c0 : Clause (N + fhl16TotalLits A + fhl16TotalLits A) := []
    have hc0_mem : c0 ∈ fhl16F A := by
      have hex : ∃ c ∈ A, c.length = 0 := by
        by_contra h
        push Not at h
        exact hne fun c hc => Nat.pos_of_ne_zero (h c hc)
      obtain ⟨c, hcA, hlen0⟩ := hex
      obtain ⟨etas, het⟩ := fhl16ClauseSlots_exists (N := N) (fhl16TotalLits A) A 0
        (Nat.zero_add _).le hcA
      have hp2_nil : etas = [] := List.eq_nil_of_length_eq_zero (by
        have hlen := (fhl16Slots_mem A (c, etas) het).2.2.1
        dsimp only at hlen
        omega)
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(c, etas), het, ?_⟩))
      simp [hp2_nil, c0]
    { steps := [.axiomIneq (clauseToCPLineq c0)]
      valid := by simp [cpLineqStepsValid, CPLineqStep.isValid, List.mem_map_of_mem hc0_mem]
      nonempty := List.cons_ne_nil _ _
      last_contra := by simp [cpLineqRun, CPLineqStep.ineq, clauseToCPLineq, c0,
        CPLineq.isContradiction, intSum_nil] }

/-- Size bound for `fhl16_lemma10_F_to_S`: `π'.size ≤ π.size + (2 * |A| + 2 * P) * (4 * P^2 + P + 6)`. -/
theorem fhl16_lemma10_F_to_S_size {N : Nat} (A : CNF N)
    (π : SyntacticCPLineqProof (fhl16S A)) :
    let P := fhl16TotalLits A
    (fhl16_lemma10_F_to_S A π).size ≤ π.size + (2 * A.length + 2 * P) * (4 * P * P + P + 6) := by
  dsimp only [fhl16_lemma10_F_to_S]
  split_ifs with hne
  · rw [cpLineqCompose_size]
    have hsp := fhl16FToS_prefix_spec A hne
    omega
  · dsimp only [SyntacticCPLineqProof.size, List.length_singleton]
    have hpos : 1 ≤ π.steps.length := List.length_pos_of_ne_nil π.nonempty
    change 1 ≤ π.steps.length + _
    omega

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 10 (`F(A) ≤_p S(A)`, Semantic `CP`):**
Every semantic `CP` refutation of `S(A)` compiles to a `SemCPProof (fhl16F A)` with
the same polynomial additive overhead `(2 * |A| + 2 * P) * (4 * P^2 + P + 6)`. -/
noncomputable def fhl16_lemma10_F_to_S_sem {N : Nat} (A : CNF N)
    (π : SemCPLineqProof (fhl16S A)) : SemCPProof (fhl16F A) :=
  if hne : ∀ c ∈ A, 0 < c.length then
    let P := fhl16TotalLits A
    let base₁ := (fhl16F A).map clauseToCPLineq
    let res := collectLocalDerivs (fhl16FToSDeriv A) (fhl16STargetList A) 0
    have hsp := fhl16FToS_prefix_spec A hne
    have hsem := lineqStepsToSem_spec base₁ res.1 [] hsp.2.1
    let idx := collectLookup (fhl16STargetIneq A) (fhl16STargetList A) res.2
    have hidx : ∀ l ∈ fhl16S A,
        idx l < (semCPRun [] (lineqStepsToSem [] res.1)).length ∧
        (semCPRun [] (lineqStepsToSem [] res.1)).getD (idx l) (.zero (N + P + P)) = l := by
      intro l hl
      rw [hsem.2]
      exact hsp.2.2 l hl
    semCPCompose (lineqStepsToSem [] res.1) hsem.1 idx hidx π
  else
    let c0 : Clause (N + fhl16TotalLits A + fhl16TotalLits A) := []
    have hc0_mem : c0 ∈ fhl16F A := by
      have hex : ∃ c ∈ A, c.length = 0 := by
        by_contra h
        push Not at h
        exact hne fun c hc => Nat.pos_of_ne_zero (h c hc)
      obtain ⟨c, hcA, hlen0⟩ := hex
      obtain ⟨etas, het⟩ := fhl16ClauseSlots_exists (N := N) (fhl16TotalLits A) A 0
        (Nat.zero_add _).le hcA
      have hp2_nil : etas = [] := List.eq_nil_of_length_eq_zero (by
        have hlen := (fhl16Slots_mem A (c, etas) het).2.2.1
        dsimp only at hlen
        omega)
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(c, etas), het, ?_⟩))
      simp [hp2_nil, c0]
    { steps := [.axiomIneq (clauseToCPLineq c0)]
      valid := ⟨List.mem_map_of_mem hc0_mem, trivial⟩
      nonempty := List.cons_ne_nil _ _
      last_contra := by simp [semCPRun, SemCPStep.ineq, clauseToCPLineq, c0,
        CPLineq.isContradiction, intSum_nil] }

/-- Size bound for `fhl16_lemma10_F_to_S_sem`. -/
theorem fhl16_lemma10_F_to_S_sem_size {N : Nat} (A : CNF N)
    (π : SemCPLineqProof (fhl16S A)) :
    let P := fhl16TotalLits A
    (fhl16_lemma10_F_to_S_sem A π).size ≤ π.size + (2 * A.length + 2 * P) * (4 * P * P + P + 6) := by
  dsimp only [fhl16_lemma10_F_to_S_sem]
  split_ifs with hne
  · rw [semCPCompose_size, lineqStepsToSem_length]
    have hsp := fhl16FToS_prefix_spec A hne
    omega
  · dsimp only [SemCPLineqProof.size, List.length_singleton]
    have hpos : 1 ≤ π.steps.length := List.length_pos_of_ne_nil π.nonempty
    change 1 ≤ π.steps.length + _
    omega

private inductive FHL16FTarget {N : Nat} (A : CNF N)
  | posClause (p : Clause N × List (Fin (fhl16TotalLits A)))
  | pairClause (p : Clause N × List (Fin (fhl16TotalLits A)))
      (pair : Fin (N + fhl16TotalLits A + fhl16TotalLits A) ×
        Fin (N + fhl16TotalLits A + fhl16TotalLits A))
  | gammaClause (j : Fin (fhl16TotalLits A)) (k : Fin 4)

private def fhl16FTargetIneq {N : Nat} (A : CNF N) :
    FHL16FTarget A → CPLineq (N + fhl16TotalLits A + fhl16TotalLits A)
  | .posClause p =>
      clauseToCPLineq (p.2.map fun η => ⟨fhl16EtaVar N (fhl16TotalLits A) η, true⟩)
  | .pairClause _ pq =>
      clauseToCPLineq [⟨pq.1, false⟩, ⟨pq.2, false⟩]
  | .gammaClause j k =>
      let P := fhl16TotalLits A
      let lt := fhl16LitAt A j
      let u := fhl16LiftLit N P lt
      let η := fhl16EtaVar N P j
      let σ := fhl16SigmaVar N P j
      if k.val = 0 then clauseToCPLineq [u, ⟨η, false⟩]
      else if k.val = 1 then clauseToCPLineq [u, ⟨σ, false⟩]
      else if k.val = 2 then clauseToCPLineq [⟨η, false⟩, ⟨σ, false⟩]
      else clauseToCPLineq [⟨u.var, !u.sign⟩, ⟨η, true⟩, ⟨σ, true⟩]

private def fhl16SToFDeriv {N : Nat} (A : CNF N) :
    FHL16FTarget A → List (CPLineqStep (N + fhl16TotalLits A + fhl16TotalLits A)) × Nat
  | .posClause p =>
      ([.axiomIneq (prop8LiftBaseIneq (N + fhl16TotalLits A) (fhl16TotalLits A)
        (fhl16SumEq N (fhl16TotalLits A) p.2))], 0)
  | .pairClause p pq =>
      let P := fhl16TotalLits A
      let xs := p.2.map (fhl16EtaVar N P)
      let negSum := cpNegate (prop8LiftBaseIneq (N + P) P (fhl16SumEq N P p.2))
      let ss := fhl16_claim11_pair_steps xs pq.1 pq.2 0 1
      let others := xs.filter fun w => decide (w ≠ pq.1 ∧ w ≠ pq.2)
      let outIdx := if others.isEmpty then 0 else 1 + 2 * others.length - 1
      (.axiomIneq negSum :: ss, outIdx)
  | .gammaClause j k =>
      let P := fhl16TotalLits A
      let lt := fhl16LitAt A j
      let u := fhl16LiftLit N P lt
      let η := fhl16EtaVar N P j
      let σ := fhl16SigmaVar N P j
      let slack := prop8SlackEq (N + P) P (fhl16LitU A) j
      if k.val = 0 then ([.axiomIneq slack, .axiomNonneg σ, .add 0 1], 2)
      else if k.val = 1 then ([.axiomIneq slack, .axiomNonneg η, .add 0 1], 2)
      else if k.val = 2 then
        ([.axiomIneq slack, if lt.sign then .axiomUpper u.var else .axiomNonneg u.var,
          .add 0 1], 2)
      else ([.axiomIneq (cpNegate slack)], 0)

private def fhl16FTargetList {N : Nat} (A : CNF N) : List (FHL16FTarget A) :=
  (fhl16Slots A).map .posClause ++
    (fhl16Slots A).flatMap (fun p =>
      (allOrderedPairs (p.2.map (fhl16EtaVar N (fhl16TotalLits A)))).map (FHL16FTarget.pairClause p)) ++
    (List.finRange (fhl16TotalLits A)).flatMap (fun j =>
      (List.finRange 4).map (FHL16FTarget.gammaClause j))

private theorem fhl16FTargetList_length {N : Nat} (A : CNF N) :
    (fhl16FTargetList A).length ≤ A.length + A.length * (fhl16TotalLits A * fhl16TotalLits A) +
      4 * fhl16TotalLits A := by
  let P := fhl16TotalLits A
  dsimp only [fhl16FTargetList]
  rw [List.length_append, List.length_append, List.length_map]
  have h1 : (fhl16Slots A).length = A.length := by
    dsimp only [fhl16Slots]; rw [fhl16ClauseSlots_length]
  have h2 : ((fhl16Slots A).flatMap fun p =>
      (allOrderedPairs (p.2.map (fhl16EtaVar N P))).map (FHL16FTarget.pairClause p)).length ≤
      A.length * (P * P) := by
    suffices h : ∀ ps : List (Clause N × List (Fin P)),
        (∀ p ∈ ps, p ∈ fhl16Slots A) →
        (ps.flatMap fun p =>
          (allOrderedPairs (p.2.map (fhl16EtaVar N P))).map (FHL16FTarget.pairClause p)).length ≤
          ps.length * (P * P) by
      have := h (fhl16Slots A) fun _ hx => hx
      rwa [h1] at this
    intro ps hps
    induction ps with
    | nil => simp
    | cons p rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        have hp := hps p List.mem_cons_self
        have hm := fhl16Slots_mem A p hp
        have hc_le : p.1.length ≤ P := clause_length_le_totalLits hm.1
        have hp_le : (allOrderedPairs (p.2.map (fhl16EtaVar N P))).length ≤ P * P := by
          have := allOrderedPairs_length (p.2.map (fhl16EtaVar N P))
          rw [List.length_map, hm.2.2.1] at this
          nlinarith
        have hih := ih fun x hx => hps x (List.mem_cons_of_mem _ hx)
        nlinarith
  have h3 : ((List.finRange P).flatMap fun j =>
      (List.finRange 4).map (FHL16FTarget.gammaClause j)).length = 4 * P := by
    clear h1 h2
    suffices h : ∀ js : List (Fin P),
        (js.flatMap fun j => (List.finRange 4).map (FHL16FTarget.gammaClause j)).length =
          4 * js.length by
      simpa using h (List.finRange P)
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
          List.length_cons]
        omega
  dsimp only [P] at h2 h3
  rw [h1, h3]
  omega

private theorem fhl16SToF_prefix_spec {N : Nat} (A : CNF N) :
    let P := fhl16TotalLits A
    let res := collectLocalDerivs (fhl16SToFDeriv A) (fhl16FTargetList A) 0
    res.1.length ≤ (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) ∧
    cpLineqStepsValid (fhl16S A) [] res.1 = true ∧
    ∀ l ∈ (fhl16F A).map clauseToCPLineq,
      collectLookup (fhl16FTargetIneq A) (fhl16FTargetList A) res.2 l <
        (cpLineqRun [] res.1).length ∧
      (cpLineqRun [] res.1).getD
        (collectLookup (fhl16FTargetIneq A) (fhl16FTargetList A) res.2 l) (.zero (N + P + P)) = l := by
  intro P res
  have hB : ∀ t ∈ fhl16FTargetList A, (fhl16SToFDeriv A t).1.length ≤ 2 * P + 3 := by
    intro t ht
    rcases t with p | ⟨p, pq⟩ | ⟨j, k⟩
    · dsimp only [fhl16SToFDeriv]; simp only [List.length_singleton]; omega
    · have hp : p ∈ fhl16Slots A := by
        simp only [fhl16FTargetList, List.mem_append, List.mem_flatMap, List.mem_map] at ht
        rcases ht with (⟨_, _, h⟩ | ⟨p', hp', _, _, h⟩) | ⟨_, _, _, _, h⟩ <;> cases h
        exact hp'
      have hm := fhl16Slots_mem A p hp
      have hc_le : p.1.length ≤ P := clause_length_le_totalLits hm.1
      dsimp only [fhl16SToFDeriv, fhl16_claim11_pair_steps, P]
      rw [List.length_cons, addNonnegVarsSteps_length]
      have hflt := List.length_filter_le
        (fun w => decide (w ≠ pq.1 ∧ w ≠ pq.2)) (p.2.map (fhl16EtaVar N (fhl16TotalLits A)))
      rw [List.length_map, hm.2.2.1] at hflt
      dsimp only [P] at hc_le
      omega
    · rcases k with ⟨kv, hkv⟩
      interval_cases kv <;> simp [fhl16SToFDeriv]
  have hlen_le := collectLocalDerivs_length_le (fhl16SToFDeriv A) (2 * P + 3)
    (fhl16FTargetList A) 0 hB
  have hflen := fhl16FTargetList_length A
  have hlen_le' : res.1.length ≤ (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) :=
    Nat.le_trans hlen_le (Nat.mul_le_mul_right _ hflen)
  have hspec : ∀ t ∈ fhl16FTargetList A, cpLineqStepsValid (fhl16S A) [] (fhl16SToFDeriv A t).1 = true ∧
      (fhl16SToFDeriv A t).2 < (cpLineqRun [] (fhl16SToFDeriv A t).1).length ∧
      (cpLineqRun [] (fhl16SToFDeriv A t).1).getD (fhl16SToFDeriv A t).2 (.zero (N + P + P)) =
        fhl16FTargetIneq A t := by
    intro t ht
    rcases t with p | ⟨p, pq⟩ | ⟨j, k⟩
    · have hp : p ∈ fhl16Slots A := by
        simp only [fhl16FTargetList, List.mem_append, List.mem_flatMap, List.mem_map] at ht
        rcases ht with (⟨_, hp', h⟩ | ⟨_, _, _, _, h⟩) | ⟨_, _, _, _, h⟩ <;> cases h
        exact hp'
      have hmem : prop8LiftBaseIneq (N + P) P (fhl16SumEq N P p.2) ∈ fhl16S A :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨fhl16SumEq N P p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩))
      dsimp only [P] at hmem
      have hnd := (fhl16Slots_mem A p hp).2.1
      have hv1 : cpLineqStepsValid (fhl16S A) [] (fhl16SToFDeriv A (.posClause p)).1 = true := by
        dsimp only [fhl16SToFDeriv, cpLineqStepsValid, CPLineqStep.isValid]
        simp only [decide_eq_true hmem, Bool.and_self]
      refine ⟨hv1, by simp [fhl16SToFDeriv, cpLineqRun], ?_⟩
      dsimp only [fhl16SToFDeriv, fhl16FTargetIneq, cpLineqRun, CPLineqStep.ineq]
      exact fhl16SumEq_eq_posClause hnd
    · have hp_pq : p ∈ fhl16Slots A ∧ pq ∈ allOrderedPairs (p.2.map (fhl16EtaVar N P)) := by
        simp only [fhl16FTargetList, List.mem_append, List.mem_flatMap, List.mem_map] at ht
        rcases ht with (⟨_, _, h⟩ | ⟨p', hp', pq', hpq', h⟩) | ⟨_, _, _, _, h⟩ <;> cases h
        exact ⟨hp', hpq'⟩
      have hm := fhl16Slots_mem A p hp_pq.1
      let xs := p.2.map (fhl16EtaVar N P)
      have hnd : xs.Nodup := List.Nodup.map (fun a b heq => by
        have hv := congrArg Fin.val heq
        dsimp only [fhl16EtaVar, prop8EmbedBase, prop8EmbedSlack] at hv
        exact Fin.ext (by omega)) hm.2.1
      obtain ⟨hx1, hx2, hne12⟩ := mem_allOrderedPairs_spec hnd hp_pq.2
      let negSum := cpNegate (prop8LiftBaseIneq (N + P) P (fhl16SumEq N P p.2))
      have hmem_neg : negSum ∈ fhl16S A :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _
          (List.mem_map.mpr ⟨fhl16SumEq N P p.2, List.mem_map.mpr ⟨p, hp_pq.1, rfl⟩, rfl⟩)))
      have hcl := fhl16_claim11_pairs_of_sum (fhl16S A) xs hnd hx1 hx2 hne12 0 [negSum]
        (by simp) (by simp [negSum, fhl16SumEq_neg_eq, P]; rfl)
      dsimp only [fhl16SToFDeriv, fhl16FTargetIneq]
      have hrun1 : cpLineqRun [] (.axiomIneq negSum ::
          fhl16_claim11_pair_steps xs pq.1 pq.2 0 1) =
          cpLineqRun [negSum] (fhl16_claim11_pair_steps xs pq.1 pq.2 0 1) := rfl
      have hval1 : cpLineqStepsValid (fhl16S A) [] (.axiomIneq negSum ::
            fhl16_claim11_pair_steps xs pq.1 pq.2 0 1) =
          (decide (negSum ∈ fhl16S A) && cpLineqStepsValid (fhl16S A) [negSum]
            (fhl16_claim11_pair_steps xs pq.1 pq.2 0 1)) := rfl
      dsimp only [P] at hmem_neg
      rw [hval1, hrun1, decide_eq_true hmem_neg, Bool.true_and]
      exact ⟨hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
    · let slack := prop8SlackEq (N + P) P (fhl16LitU A) j
      have hsl_pos : slack ∈ fhl16S A :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j)))
      have hsl_neg : cpNegate slack ∈ fhl16S A :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_finRange j))))
      have hg := fhl16Gamma_clauses_eq A j
      rcases k with ⟨kv, hkv⟩
      interval_cases kv
      · have hder : fhl16SToFDeriv A (.gammaClause j ⟨0, hkv⟩) =
            ([.axiomIneq slack, .axiomNonneg (fhl16SigmaVar N P j), .add 0 1], 2) := rfl
        have htar : fhl16FTargetIneq A (.gammaClause j ⟨0, hkv⟩) =
            clauseToCPLineq [fhl16LiftLit N P (fhl16LitAt A j),
              ⟨fhl16EtaVar N P j, false⟩] := rfl
        rw [hder, htar]
        have hv3 := valid_3step_add (fhl16S A) slack (.axiomNonneg (fhl16SigmaVar N P j)) hsl_pos rfl
        refine ⟨hv3.1, by rw [hv3.2.1]; dsimp only; omega, ?_⟩
        rw [hv3.2.2]; exact hg.1.symm
      · have hder : fhl16SToFDeriv A (.gammaClause j ⟨1, hkv⟩) =
            ([.axiomIneq slack, .axiomNonneg (fhl16EtaVar N P j), .add 0 1], 2) := rfl
        have htar : fhl16FTargetIneq A (.gammaClause j ⟨1, hkv⟩) =
            clauseToCPLineq [fhl16LiftLit N P (fhl16LitAt A j),
              ⟨fhl16SigmaVar N P j, false⟩] := rfl
        rw [hder, htar]
        have hv3 := valid_3step_add (fhl16S A) slack (.axiomNonneg (fhl16EtaVar N P j)) hsl_pos rfl
        refine ⟨hv3.1, by rw [hv3.2.1]; dsimp only; omega, ?_⟩
        rw [hv3.2.2]; exact hg.2.1.symm
      · let ustep : CPLineqStep (N + P + P) :=
          if (fhl16LitAt A j).sign then .axiomUpper (fhl16LiftLit N P (fhl16LitAt A j)).var
          else .axiomNonneg (fhl16LiftLit N P (fhl16LitAt A j)).var
        have hder : fhl16SToFDeriv A (.gammaClause j ⟨2, hkv⟩) =
            ([.axiomIneq slack, ustep, .add 0 1], 2) := rfl
        have htar : fhl16FTargetIneq A (.gammaClause j ⟨2, hkv⟩) =
            clauseToCPLineq [⟨fhl16EtaVar N P j, false⟩, ⟨fhl16SigmaVar N P j, false⟩] := rfl
        rw [hder, htar]
        have hustep_val : ustep.isValid (fhl16S A) [slack] = true := by
          dsimp only [ustep]; split_ifs <;> rfl
        have hv3 := valid_3step_add (fhl16S A) slack ustep hsl_pos hustep_val
        refine ⟨hv3.1, by rw [hv3.2.1]; dsimp only; omega, ?_⟩
        rw [hv3.2.2]
        have hstep_eq : CPLineqStep.ineq [slack] ustep =
            CPLineqStep.ineq [] (if (fhl16LitAt A j).sign then
              .axiomUpper (fhl16LiftLit N (fhl16TotalLits A) (fhl16LitAt A j)).var
            else .axiomNonneg (fhl16LiftLit N (fhl16TotalLits A) (fhl16LitAt A j)).var) := by
          dsimp only [ustep, P, CPLineqStep.ineq]
          cases (fhl16LitAt A j).sign <;> rfl
        rw [hstep_eq]
        exact hg.2.2.1.symm
      · have hder : fhl16SToFDeriv A (.gammaClause j ⟨3, hkv⟩) =
            ([.axiomIneq (cpNegate slack)], 0) := rfl
        have htar : fhl16FTargetIneq A (.gammaClause j ⟨3, hkv⟩) =
            clauseToCPLineq [⟨(fhl16LiftLit N P (fhl16LitAt A j)).var,
              !(fhl16LiftLit N P (fhl16LitAt A j)).sign⟩,
              ⟨fhl16EtaVar N P j, true⟩, ⟨fhl16SigmaVar N P j, true⟩] := rfl
        rw [hder, htar]
        have hv1 : cpLineqStepsValid (fhl16S A) [] [.axiomIneq (cpNegate slack)] = true := by
          dsimp only [cpLineqStepsValid, CPLineqStep.isValid]
          simp only [decide_eq_true hsl_neg, Bool.and_self]
        refine ⟨hv1, by simp [cpLineqRun], ?_⟩
        dsimp only [cpLineqRun, CPLineqStep.ineq, List.getD_cons_zero]
        exact hg.2.2.2.symm
  have hcov : ∀ l ∈ (fhl16F A).map clauseToCPLineq,
      ∃ t ∈ fhl16FTargetList A, fhl16FTargetIneq A t = l := by
    intro l hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    dsimp only [fhl16F] at hc
    rcases List.mem_append.mp hc with hpp | hg
    · rcases List.mem_append.mp hpp with hp | hpr
      · obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hp
        exact ⟨.posClause p, List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem hp_mem)), rfl⟩
      · obtain ⟨p, hp_mem, hc_pr⟩ := List.mem_flatMap.mp hpr
        obtain ⟨pq, hpq_mem, rfl⟩ := (mem_pairNegClauses_iff_allOrderedPairs _ c).mp hc_pr
        exact ⟨.pairClause p pq, List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_map_of_mem hpq_mem⟩)), rfl⟩
    · obtain ⟨j, hj, hc_g⟩ := List.mem_flatMap.mp hg
      dsimp only [fhl16GammaClauses] at hc_g
      rcases List.mem_cons.mp hc_g with rfl | h1
      · exact ⟨.gammaClause j ⟨0, by decide⟩, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨j, hj, List.mem_map_of_mem (List.mem_finRange _)⟩), rfl⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨.gammaClause j ⟨1, by decide⟩, List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, hj, List.mem_map_of_mem (List.mem_finRange _)⟩), rfl⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact ⟨.gammaClause j ⟨2, by decide⟩, List.mem_append_right _
              (List.mem_flatMap.mpr ⟨j, hj, List.mem_map_of_mem (List.mem_finRange _)⟩), rfl⟩
          · obtain rfl := List.mem_singleton.mp h3
            exact ⟨.gammaClause j ⟨3, by decide⟩, List.mem_append_right _
              (List.mem_flatMap.mpr ⟨j, hj, List.mem_map_of_mem (List.mem_finRange _)⟩), rfl⟩
  have hcol := collectLookup_spec (fhl16S A) (fhl16FTargetIneq A) (fhl16SToFDeriv A)
    (fhl16FTargetList A) hspec hcov
  exact ⟨hlen_le', hcol.1, hcol.2⟩

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 10 Converse (`S(A) ≤_p F(A)`, Syntactic `CP`):**
Every syntactic `CP` refutation of `F(A)` compiles to a syntactic `CP` refutation of `S(A)`
with polynomial additive overhead `(A.length + A.length * P^2 + 4 * P) * (2 * P + 3)`. -/
noncomputable def fhl16_lemma10_S_to_F {N : Nat} (A : CNF N)
    (π : SyntacticCPLineqProof ((fhl16F A).map clauseToCPLineq)) :
    SyntacticCPLineqProof (fhl16S A) :=
  let res := collectLocalDerivs (fhl16SToFDeriv A) (fhl16FTargetList A) 0
  have hsp := fhl16SToF_prefix_spec A
  cpLineqCompose res.1 hsp.2.1 (collectLookup (fhl16FTargetIneq A) (fhl16FTargetList A) res.2)
    hsp.2.2 π

/-- Size bound for `fhl16_lemma10_S_to_F`. -/
theorem fhl16_lemma10_S_to_F_size {N : Nat} (A : CNF N)
    (π : SyntacticCPLineqProof ((fhl16F A).map clauseToCPLineq)) :
    let P := fhl16TotalLits A
    (fhl16_lemma10_S_to_F A π).size ≤
      π.size + (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) := by
  dsimp only [fhl16_lemma10_S_to_F]
  rw [cpLineqCompose_size]
  have hsp := fhl16SToF_prefix_spec A
  omega

end PNP.SemanticVsSyntacticCPSeparation
