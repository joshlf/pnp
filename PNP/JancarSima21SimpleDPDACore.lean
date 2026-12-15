/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import PNP.RS59FiniteAutomataCore
import PNP.Moore56SequentialMachineCore
import PNP.EM65FiniteTransducerCore
import PNP.GJLZ24HDPDAAndExpressivenessCore
import PNP.GJLZ24AmbiguityAndClosureCore
import PNP.BinaryDCFLSeparationAndLLHierarchyTheorem

/-!
# Simple Deterministic Context-Free Core (Jančar & Šíma, MFCS 2021)

Core pushdown and Mealy-transducer infrastructure for Petr Jančar and Jiří Šíma,
*"The Simplest Non-Regular Deterministic Context-Free Language"* (*MFCS 2021*, LIPIcs Vol. 202,
Art. 63, pp. 63:1–63:18, `doi:10.4230/LIPIcs.MFCS.2021.63`; `arXiv:2102.10416v1`):

1. **Totalized `ε`-Popping DPDAs (`JSDPDA`):**
   - Formalizes deterministic pushdown automata whose `ε`-steps strictly pop one stack symbol
     (`stepEps : Q → Γ → Option Q`), yielding structurally recursive `ε`-closure (`epsClose`),
     stack lifting/stripping, and exact `{ε}` quotient separation for stable successors.
   - Normalizes any deterministic `GJLZ24.PDA` into a totalized `ε`-popping `JSDPDA` with bottom
     sentinel `⊥` and non-accepting fail state `q_fail`, and bridges `GJLZ24.IsDCFL` with
     `BinaryDCFL.IsDeterministicContextFree`.
2. **Mealy Truth-Table Reductions (`≤_tt^A`) and `Lemma 2`:**
   - Formalizes both partial (`3`-state `Cor 3`) and total (`4`-state `Cor 3`, wrapping
     `PNP.Moore56SequentialMachineCore.MealyMach`) Mealy machines with oracle query suffixes and
     truth tables, proves their reduction preorders coincide, and proves reflexivity and
     transitivity (`Lemma 2`).
3. **`L_#`, `L_R`, `Corollary 3` Transducer, and `Proposition 4.1` / `4.3` Closure:**
   - Constructs explicit DPDAs and non-regularity proofs for `L_# = {0^n 1^n | n ≥ 1}` and
     `L_R = {w c w^R | w ∈ {0, 1}^*}`, the `3`-state partial / `4`-state total `Cor 3` Mealy
     transducers, `Prop 4.1` (`REG ⊆ DCFL_S`), and `Prop 4.3` (complement and regular-language
     intersection/union closure). (`Prop 4.2` and `Prop 4.4` live in `JancarSima21RamseyPumpingBridge`.)
-/

set_option autoImplicit false

namespace PNP.JancarSima21

open PNP.RS59FiniteAutomataCore
open PNP.Moore56SequentialMachineCore
open PNP.GJLZ24

/-! ## Section 1: Totalized `ε`-Popping DPDA Model (`JSDPDA`) -/

/-- A deterministic pushdown automaton whose `ε`-transitions strictly pop a single stack symbol
(Jančar & Šíma 2021, Sections 2–3). -/
structure JSDPDA (Q σ Γ : Type) where
  -- Initial control state.
  start : Q
  -- Initial stack symbol.
  initSym : Γ
  -- Accepting control states.
  accept : Q → Prop
  -- Popping `ε`-transition `p X -ε-> q ε`.
  stepEps : Q → Γ → Option Q
  -- Input-reading transition `p X -a-> q γ`.
  stepRead : Q → Γ → σ → Option (Q × List Γ)
  -- Mutual exclusion between `ε`-steps and input-reading steps.
  det_mutex : ∀ p X a, (stepEps p X).isSome → stepRead p X a = none

/-- Configuration `(p, α)` consisting of a control state and a stack with top at the head. -/
abbrev JSConfig (Q Γ : Type) := Q × List Γ

namespace JSDPDA

variable {Q σ Γ : Type}

/-- Totality predicate: every nonempty configuration `(p, X :: α)` enables either a popping
`ε`-step or a transition for every input letter `a : σ`. -/
def IsTotal (M : JSDPDA Q σ Γ) : Prop :=
  ∀ p X a, (M.stepEps p X).isSome ∨ (M.stepRead p X a).isSome

/-- A configuration is stable if it has empty stack or enables no `ε`-step on its top symbol. -/
def IsStable (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) : Prop :=
  match c.2 with
  | [] => True
  | X :: _ => M.stepEps c.1 X = none

/-- Computable `ε`-closure of `(p, α)` obtained by repeatedly popping via `stepEps`. -/
def epsClose (M : JSDPDA Q σ Γ) : Q → List Γ → JSConfig Q Γ
  | p, [] => (p, [])
  | p, X :: α =>
      match M.stepEps p X with
      | none => (p, X :: α)
      | some q => epsClose M q α

/-- Predicate expressing that `M` can reach an accepting state from `(p, α)` by `ε`-steps. -/
def canEpsAccept (M : JSDPDA Q σ Γ) : Q → List Γ → Prop
  | p, [] => M.accept p
  | p, X :: α =>
      M.accept p ∨
        match M.stepEps p X with
        | none => False
        | some q => canEpsAccept M q α

/-- Multi-step run relation `JSRun M c w c'` reading word `w` from configuration `c` to `c'`. -/
inductive JSRun (M : JSDPDA Q σ Γ) : JSConfig Q Γ → List σ → JSConfig Q Γ → Prop where
  | refl (c : JSConfig Q Γ) : JSRun M c [] c
  | eps {p q : Q} {X : Γ} {α : List Γ} {w : List σ} {c' : JSConfig Q Γ}
      (h : M.stepEps p X = some q) (hrest : JSRun M (q, α) w c') :
      JSRun M (p, X :: α) w c'
  | read {p q : Q} {X : Γ} {a : σ} {γ α : List Γ} {w : List σ} {c' : JSConfig Q Γ}
      (h : M.stepRead p X a = some (q, γ)) (hrest : JSRun M (q, γ ++ α) w c') :
      JSRun M (p, X :: α) (a :: w) c'

/-- Acceptance language `L(c)` starting from configuration `c`. -/
def langFrom (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) : Set (List σ) :=
  fun w => ∃ c', JSRun M c w c' ∧ M.accept c'.1

/-- Language accepted by `M` from its initial configuration `(M.start, [M.initSym])`. -/
def lang (M : JSDPDA Q σ Γ) : Set (List σ) :=
  M.langFrom (M.start, [M.initSym])

/-- Single-step reading from a stable configuration followed by `ε`-closure. -/
def stepStable (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) (a : σ) : Option (JSConfig Q Γ) :=
  let (r, s) := M.epsClose c.1 c.2
  match s with
  | [] => none
  | X :: α =>
      match M.stepRead r X a with
      | none => none
      | some (q, γ) => some (M.epsClose q (γ ++ α))

/-- Deterministic stable configuration reached after reading `w` and closing `ε`-steps. -/
def runStable (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) : List σ → Option (JSConfig Q Γ)
  | [] => some (M.epsClose c.1 c.2)
  | a :: w =>
      match M.stepStable c a with
      | none => none
      | some c' => M.runStable c' w

/-- `epsClose M p α` always produces a stable configuration. -/
theorem epsClose_isStable (M : JSDPDA Q σ Γ) (p : Q) (α : List Γ) :
    M.IsStable (M.epsClose p α) := by
  induction α generalizing p with
  | nil => simp [epsClose, IsStable]
  | cons X α ih =>
      simp only [epsClose]
      cases h : M.stepEps p X with
      | none => simp [IsStable, h]
      | some q => exact ih q

/-- `epsClose` does not modify a configuration that is already stable. -/
theorem epsClose_of_isStable (M : JSDPDA Q σ Γ) {c : JSConfig Q Γ} (hs : M.IsStable c) :
    M.epsClose c.1 c.2 = c := by
  rcases c with ⟨p, α⟩
  cases α with
  | nil => rfl
  | cons X α =>
      simp only [IsStable] at hs
      simp [epsClose, hs]

/-- Stack height never increases along `epsClose`. -/
theorem epsClose_length_le (M : JSDPDA Q σ Γ) (p : Q) (α : List Γ) :
    (M.epsClose p α).2.length ≤ α.length := by
  induction α generalizing p with
  | nil => simp [epsClose]
  | cons X α ih =>
      simp only [epsClose]
      cases h : M.stepEps p X with
      | none => simp
      | some q => exact Nat.le_trans (ih q) (Nat.le_succ _)

/-- `epsClose` is reached by a valid empty-word run. -/
theorem jsRun_epsClose (M : JSDPDA Q σ Γ) (p : Q) (α : List Γ) :
    M.JSRun (p, α) [] (M.epsClose p α) := by
  induction α generalizing p with
  | nil => exact JSRun.refl _
  | cons X α ih =>
      simp only [epsClose]
      cases h : M.stepEps p X with
      | none => exact JSRun.refl _
      | some q => exact JSRun.eps h (ih q)

/-- Concatenation of two `JSRun` segments. -/
theorem jsRun_trans (M : JSDPDA Q σ Γ) {c₁ c₂ c₃ : JSConfig Q Γ} {u v : List σ}
    (h₁ : M.JSRun c₁ u c₂) (h₂ : M.JSRun c₂ v c₃) : M.JSRun c₁ (u ++ v) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | eps h _ ih => exact JSRun.eps h (ih h₂)
  | read h _ ih => exact JSRun.read h (ih h₂)

/-- Stack lifting for `JSRun`: appending any bottom tail `δ` preserves runs. -/
private theorem jsRun_stack_lift_aux (M : JSDPDA Q σ Γ) {c₁ c₂ : JSConfig Q Γ} {w : List σ}
    (h : M.JSRun c₁ w c₂) (δ : List Γ) :
    M.JSRun (c₁.1, c₁.2 ++ δ) w (c₂.1, c₂.2 ++ δ) := by
  induction h with
  | refl _ => exact JSRun.refl _
  | eps hstep _ ih => exact JSRun.eps hstep ih
  | read hstep _ ih =>
      dsimp only at ih
      rw [List.append_assoc] at ih
      exact JSRun.read hstep ih

/-- Stack lifting for multi-step `JSRun` transitions. -/
theorem jsRun_stack_lift (M : JSDPDA Q σ Γ) {p q : Q} {α β : List Γ} {w : List σ}
    (h : M.JSRun (p, α) w (q, β)) (δ : List Γ) :
    M.JSRun (p, α ++ δ) w (q, β ++ δ) :=
  M.jsRun_stack_lift_aux h δ

/-- Stack lifting for `epsClose` when `α` does not pop all the way to `[]`. -/
theorem epsClose_append_of_ne_nil (M : JSDPDA Q σ Γ) {p q : Q} {α β : List Γ}
    (h : M.epsClose p α = (q, β)) (hne : β ≠ []) (δ : List Γ) :
    M.epsClose p (α ++ δ) = (q, β ++ δ) := by
  induction α generalizing p with
  | nil => simp [epsClose] at h; rcases h with ⟨rfl, rfl⟩; exact absurd rfl hne
  | cons X α ih =>
      simp only [epsClose] at h
      cases hs : M.stepEps p X with
      | none => rw [hs] at h; cases h; simp [epsClose, hs]
      | some r => rw [hs] at h; rw [List.cons_append, epsClose, hs]; exact ih h

/-- Stack composition for `epsClose` when `α` pops completely to `[]`. -/
theorem epsClose_append_of_nil (M : JSDPDA Q σ Γ) {p q : Q} {α : List Γ}
    (h : M.epsClose p α = (q, [])) (δ : List Γ) :
    M.epsClose p (α ++ δ) = M.epsClose q δ := by
  induction α generalizing p with
  | nil => simp [epsClose] at h; cases h; rfl
  | cons X α ih =>
      simp only [epsClose] at h
      cases hs : M.stepEps p X with
      | none => rw [hs] at h; cases h
      | some r => rw [hs] at h; rw [List.cons_append, epsClose, hs]; exact ih h

/-- Empty-word run stays within the `ε`-trajectory and preserves `epsClose`. -/
theorem epsClose_eq_of_jsRun_nil (M : JSDPDA Q σ Γ) {c c' : JSConfig Q Γ}
    (h : M.JSRun c [] c') : M.epsClose c.1 c.2 = M.epsClose c'.1 c'.2 := by
  generalize hw : ([] : List σ) = w at h
  induction h with
  | refl _ => rfl
  | eps hstep _ ih => simpa [epsClose, hstep] using ih hw
  | read _ _ _ => cases hw

/-- Any empty-word run ending in a stable configuration equals `epsClose`. -/
theorem eq_epsClose_of_jsRun_nil_of_isStable (M : JSDPDA Q σ Γ) {c c' : JSConfig Q Γ}
    (h : M.JSRun c [] c') (hs : M.IsStable c') : c' = M.epsClose c.1 c.2 := by
  rw [M.epsClose_eq_of_jsRun_nil h, M.epsClose_of_isStable hs]

private theorem canEpsAccept_of_jsRun_nil_aux (M : JSDPDA Q σ Γ) {c c' : JSConfig Q Γ} {w : List σ}
    (h : M.JSRun c w c') (hw : w = []) (ha : M.accept c'.1) : M.canEpsAccept c.1 c.2 := by
  induction h with
  | refl c₀ =>
      rcases c₀ with ⟨p, α⟩
      cases α with
      | nil => exact ha
      | cons _ _ => exact Or.inl ha
  | eps hstep _ ih =>
      exact Or.inr (by simpa [hstep] using ih hw ha)
  | read _ _ _ => cases hw

/-- A configuration reached by `JSRun M c [] c'` yields `M.accept c'.1 → canEpsAccept M c.1 c.2`. -/
theorem canEpsAccept_of_jsRun_nil (M : JSDPDA Q σ Γ) {c c' : JSConfig Q Γ}
    (h : M.JSRun c [] c') (ha : M.accept c'.1) : M.canEpsAccept c.1 c.2 :=
  M.canEpsAccept_of_jsRun_nil_aux h rfl ha

/-- Conversely, `canEpsAccept M p α` produces an accepting empty-word `JSRun`. -/
theorem jsRun_nil_of_canEpsAccept (M : JSDPDA Q σ Γ) {p : Q} {α : List Γ}
    (h : M.canEpsAccept p α) : ∃ c', M.JSRun (p, α) [] c' ∧ M.accept c'.1 := by
  induction α generalizing p with
  | nil => exact ⟨(p, []), JSRun.refl _, h⟩
  | cons X α ih =>
      rcases h with ha | hstep
      · exact ⟨(p, X :: α), JSRun.refl _, ha⟩
      · cases hs : M.stepEps p X with
        | none => rw [hs] at hstep; cases hstep
        | some q =>
            rw [hs] at hstep
            rcases ih hstep with ⟨c', hc', hac⟩
            exact ⟨c', JSRun.eps hs hc', hac⟩

/-- Characterization of `[] ∈ M.langFrom (p, α)`. -/
theorem nil_mem_langFrom_iff (M : JSDPDA Q σ Γ) (p : Q) (α : List Γ) :
    [] ∈ M.langFrom (p, α) ↔ M.canEpsAccept p α :=
  ⟨fun ⟨_, hr, ha⟩ => M.canEpsAccept_of_jsRun_nil hr ha, fun h => M.jsRun_nil_of_canEpsAccept h⟩

/-- Splitting a run reading `a :: w` at the first reading step after `epsClose`. -/
theorem jsRun_cons_split (M : JSDPDA Q σ Γ) {c c' : JSConfig Q Γ} {a : σ} {w : List σ}
    (h : M.JSRun c (a :: w) c') :
    ∃ r X α q γ, M.epsClose c.1 c.2 = (r, X :: α) ∧
      M.stepRead r X a = some (q, γ) ∧ M.JSRun (q, γ ++ α) w c' := by
  generalize hu : (a :: w : List σ) = u at h
  induction h with
  | refl _ => cases hu
  | eps hstep _ ih =>
      rcases ih hu with ⟨r, X', α', q, γ, heps, hread, hrest⟩
      exact ⟨r, X', α', q, γ, by simpa [epsClose, hstep] using heps, hread, hrest⟩
  | @read p q X b γ α w' c'' hstep hrest _ =>
      cases hu
      have hnone : M.stepEps p X = none := by
        cases he : M.stepEps p X with
        | none => rfl
        | some q' =>
            have h0 := M.det_mutex p X a (by simp [he])
            rw [h0] at hstep; cases hstep
      exact ⟨p, X, α, q, γ, by simp [epsClose, hnone], hstep, hrest⟩

/-- Splitting membership of `a :: w` at the first reading step without forcing post-step `ε`-closure. -/
theorem cons_mem_langFrom_iff (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) (a : σ) (w : List σ) :
    (a :: w) ∈ M.langFrom c ↔
      ∃ r X α q γ, M.epsClose c.1 c.2 = (r, X :: α) ∧
        M.stepRead r X a = some (q, γ) ∧ w ∈ M.langFrom (q, γ ++ α) := by
  constructor
  · rintro ⟨c_end, hr, ha⟩
    rcases M.jsRun_cons_split hr with ⟨r, X, α, q, γ, heps, hread, hrest⟩
    exact ⟨r, X, α, q, γ, heps, hread, ⟨c_end, hrest, ha⟩⟩
  · rintro ⟨r, X, α, q, γ, heps, hread, ⟨c_end, hrest, ha⟩⟩
    have h1 : M.JSRun c [] (r, X :: α) := by
      rw [← heps]; exact M.jsRun_epsClose c.1 c.2
    exact ⟨c_end, M.jsRun_trans h1 (JSRun.read hread hrest), ha⟩

/-- Deterministic specialization of `cons_mem_langFrom_iff` when `epsClose` and `stepRead` are known. -/
theorem cons_mem_langFrom_of_eq (M : JSDPDA Q σ Γ) {p r : Q} {stk : List Γ} {X : Γ}
    {α : List Γ} {a : σ} {w : List σ} {out : Q × List Γ}
    (heps : M.epsClose p stk = (r, X :: α))
    (hread : M.stepRead r X a = some out) :
    (a :: w) ∈ M.langFrom (p, stk) ↔ w ∈ M.langFrom (out.1, out.2 ++ α) := by
  rw [M.cons_mem_langFrom_iff (p, stk) a w, heps]
  constructor
  · rintro ⟨r', X', stk', q', γ', hcfg, hrd, hmem⟩
    cases hcfg
    rw [hread] at hrd
    have hp : (q', γ') = out := (Option.some.inj hrd).symm
    cases hp
    exact hmem
  · intro hmem
    exact ⟨r, X, α, out.1, out.2, rfl, hread, by simpa using hmem⟩

/-- Characterization of `runStable M c w = some c'`. -/
theorem jsRun_iff_runStable (M : JSDPDA Q σ Γ) {c c' : JSConfig Q Γ} {w : List σ} :
    M.JSRun c w c' ∧ M.IsStable c' ↔ M.runStable c w = some c' := by
  induction w generalizing c with
  | nil =>
      constructor
      · rintro ⟨hr, hs⟩
        simp [runStable, M.eq_epsClose_of_jsRun_nil_of_isStable hr hs]
      · intro h
        simp only [runStable, Option.some.injEq] at h
        subst h
        exact ⟨M.jsRun_epsClose c.1 c.2, M.epsClose_isStable c.1 c.2⟩
  | cons a w ih =>
      constructor
      · rintro ⟨hr, hs⟩
        rcases M.jsRun_cons_split hr with ⟨r, X, α, q, γ, heps, hread, hrest⟩
        have hstep : M.stepStable c a = some (M.epsClose q (γ ++ α)) := by
          simp [stepStable, heps, hread]
        have hrest_eps : M.JSRun (M.epsClose q (γ ++ α)) w c' := by
          clear ih
          have h1 : M.JSRun (q, γ ++ α) [] (M.epsClose q (γ ++ α)) := M.jsRun_epsClose q (γ ++ α)
          cases w with
          | nil =>
              have hce : c' = M.epsClose q (γ ++ α) := M.eq_epsClose_of_jsRun_nil_of_isStable hrest hs
              rw [hce]; exact JSRun.refl _
          | cons b w' =>
              rcases M.jsRun_cons_split hrest with ⟨r2, X2, α2, q2, γ2, heps2, hread2, hrest2⟩
              have heps_c : M.epsClose (M.epsClose q (γ ++ α)).1 (M.epsClose q (γ ++ α)).2 =
                  (r2, X2 :: α2) := by
                rw [M.epsClose_of_isStable (M.epsClose_isStable q (γ ++ α))]; exact heps2
              have hst1 : M.JSRun (M.epsClose q (γ ++ α)) [] (r2, X2 :: α2) := by
                rw [← heps2]; exact JSRun.refl _
              exact M.jsRun_trans hst1 (JSRun.read hread2 hrest2)
        simp only [runStable, hstep]
        exact (ih (c := M.epsClose q (γ ++ α))).mp ⟨hrest_eps, hs⟩
      · intro h
        simp only [runStable] at h
        cases hst : M.stepStable c a with
        | none => rw [hst] at h; cases h
        | some c₁ =>
            rw [hst] at h
            rcases (ih (c := c₁)).mpr h with ⟨hrest, hs⟩
            simp only [stepStable] at hst
            cases heps : M.epsClose c.1 c.2 with
            | mk r s =>
                rw [heps] at hst
                cases s with
                | nil => simp at hst
                | cons X α =>
                    simp only at hst
                    cases hread : M.stepRead r X a with
                    | none => rw [hread] at hst; cases hst
                    | some p =>
                        rw [hread] at hst
                        simp only [Option.some.injEq] at hst
                        subst hst
                        have h1 : M.JSRun c [] (r, X :: α) := by
                          rw [← heps]; exact M.jsRun_epsClose c.1 c.2
                        have h2 : M.JSRun (p.1, p.2 ++ α) [] (M.epsClose p.1 (p.2 ++ α)) :=
                          M.jsRun_epsClose p.1 (p.2 ++ α)
                        exact ⟨M.jsRun_trans h1 (JSRun.read hread (M.jsRun_trans h2 hrest)), hs⟩

/-- `runStable` composes cleanly across word concatenation `u ++ v`. -/
theorem runStable_append (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) (u v : List σ) :
    M.runStable c (u ++ v) =
      match M.runStable c u with
      | none => none
      | some c_u => M.runStable c_u v := by
  induction u generalizing c with
  | nil =>
      simp only [List.nil_append, runStable]
      cases v with
      | nil =>
          simp only [runStable, Option.some.injEq]
          exact M.epsClose_of_isStable (M.epsClose_isStable c.1 c.2) |>.symm
      | cons b v' =>
          simp only [runStable, stepStable]
          rw [M.epsClose_of_isStable (M.epsClose_isStable c.1 c.2)]
  | cons a u ih =>
      simp only [List.cons_append, runStable]
      cases hst : M.stepStable c a with
      | none => rfl
      | some c' => exact ih c'

/-- `stepStable` lifts when `epsClose` stays nonempty. -/
theorem stepStable_stack_lift (M : JSDPDA Q σ Γ) {p q : Q} {α β : List Γ} {a : σ}
    (h : M.stepStable (p, α) a = some (q, β)) (hne_eps : (M.epsClose p α).2 ≠ [])
    (hne_res : β ≠ []) (δ : List Γ) :
    M.stepStable (p, α ++ δ) a = some (q, β ++ δ) := by
  cases heps : M.epsClose p α with
  | mk r s =>
      rw [heps] at hne_eps
      cases s with
      | nil => exact absurd rfl hne_eps
      | cons X α' =>
          have heps' := M.epsClose_append_of_ne_nil heps (List.cons_ne_nil _ _) δ
          cases hread : M.stepRead r X a with
          | none => simp [stepStable, heps, hread] at h
          | some p' =>
              rcases p' with ⟨q', γ'⟩
              have hstep' : M.stepStable (p, α ++ δ) a =
                  some (M.epsClose q' (γ' ++ (α' ++ δ))) := by
                simp [stepStable, heps', hread]
              simp only [stepStable, heps, hread, Option.some.injEq] at h
              rw [hstep', Option.some.injEq, ← List.append_assoc]
              exact M.epsClose_append_of_ne_nil h hne_res δ

/-- Splitting language membership across a nonempty suffix `v ≠ []`. -/
theorem append_mem_langFrom_iff (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) (u v : List σ)
    (hv : v ≠ []) :
    u ++ v ∈ M.langFrom c ↔ ∃ c_u, M.runStable c u = some c_u ∧ v ∈ M.langFrom c_u := by
  cases v with
  | nil => exact absurd rfl hv
  | cons a v' =>
      clear hv
      induction u generalizing c with
      | nil =>
          simp only [List.nil_append, runStable, Option.some.injEq, exists_eq_left']
          constructor
          · rintro ⟨c_end, hr, ha⟩
            rcases M.jsRun_cons_split hr with ⟨r, X, α, q, γ, heps, hread, hrest⟩
            refine ⟨c_end, ?_, ha⟩
            rw [heps]
            exact JSRun.read hread hrest
          · rintro ⟨c_end, hr, ha⟩
            exact ⟨c_end, M.jsRun_trans (M.jsRun_epsClose c.1 c.2) hr, ha⟩
      | cons b u' ih =>
          constructor
          · rintro ⟨c_end, hr, ha⟩
            rcases M.jsRun_cons_split hr with ⟨r, X, α, q, γ, heps, hread, hrest⟩
            have hstep : M.stepStable c b = some (M.epsClose q (γ ++ α)) := by
              simp [stepStable, heps, hread]
            have hrest_eps : (u' ++ a :: v') ∈ M.langFrom (M.epsClose q (γ ++ α)) := by
              change M.JSRun (q, γ ++ α) (u' ++ a :: v') c_end at hrest
              cases hu' : u' ++ a :: v' with
              | nil => simp at hu'
              | cons d w' =>
                  rw [hu'] at hrest
                  rcases M.jsRun_cons_split hrest with ⟨r2, X2, α2, q2, γ2, heps2, hread2, hrest2⟩
                  have heps_c : M.epsClose (M.epsClose q (γ ++ α)).1 (M.epsClose q (γ ++ α)).2 =
                      (r2, X2 :: α2) := by
                    rw [M.epsClose_of_isStable (M.epsClose_isStable q (γ ++ α))]; exact heps2
                  have h1 : M.JSRun (M.epsClose q (γ ++ α)) [] (r2, X2 :: α2) := by
                    rw [← heps_c]; exact M.jsRun_epsClose _ _
                  exact ⟨c_end, M.jsRun_trans h1 (JSRun.read hread2 hrest2), ha⟩
            rcases (ih (M.epsClose q (γ ++ α))).mp hrest_eps with ⟨c_u, hc_u, hvm⟩
            exact ⟨c_u, by simp [runStable, hstep, hc_u], hvm⟩
          · rintro ⟨c_u, hrun, c_end, hrv, ha⟩
            simp only [runStable] at hrun
            cases hst : M.stepStable c b with
            | none => rw [hst] at hrun; cases hrun
            | some c₁ =>
                rw [hst] at hrun
                have hmid := (ih c₁).mpr ⟨c_u, hrun, c_end, hrv, ha⟩
                simp only [stepStable] at hst
                cases heps : M.epsClose c.1 c.2 with
                | mk r s =>
                    rw [heps] at hst
                    cases s with
                    | nil => simp at hst
                    | cons X α =>
                        simp only at hst
                        cases hread : M.stepRead r X b with
                        | none => rw [hread] at hst; cases hst
                        | some p =>
                            rcases p with ⟨q, γ⟩
                            rw [hread] at hst
                            simp only [Option.some.injEq] at hst
                            subst hst
                            rcases hmid with ⟨c_end2, hr2, ha2⟩
                            have h1 : M.JSRun c [] (r, X :: α) := by
                              rw [← heps]; exact M.jsRun_epsClose c.1 c.2
                            have h2 : M.JSRun (q, γ ++ α) [] (M.epsClose q (γ ++ α)) :=
                              M.jsRun_epsClose q (γ ++ α)
                            have hrun_full := M.jsRun_trans h1 (JSRun.read hread (M.jsRun_trans h2 hr2))
                            exact ⟨c_end2, by simpa using hrun_full, ha2⟩

/-- On any nonempty word `w ≠ []`, `langFrom c` and `langFrom (epsClose c.1 c.2)` coincide
(`Claim 7` `{ε}`-only difference). -/
theorem stable_lang_diff_eps (M : JSDPDA Q σ Γ) (c : JSConfig Q Γ) {w : List σ} (hw : w ≠ []) :
    w ∈ M.langFrom c ↔ w ∈ M.langFrom (M.epsClose c.1 c.2) := by
  simpa only [List.nil_append, runStable, Option.some.injEq, exists_eq_left'] using
    M.append_mem_langFrom_iff c [] w hw

/-- Stack-lifting for `langFrom` when the sub-stack already accepts `w`. -/
theorem langFrom_stack_lift (M : JSDPDA Q σ Γ) {p : Q} {α : List Γ} {w : List σ}
    (hw : w ∈ M.langFrom (p, α)) (δ : List Γ) : w ∈ M.langFrom (p, α ++ δ) := by
  rcases hw with ⟨⟨q, β⟩, hr, ha⟩
  exact ⟨(q, β ++ δ), M.jsRun_stack_lift hr δ, ha⟩

/-- Total stack-bottom invariant: `bot` never pops on `ε` and always keeps `bot` at the tail. -/
def BotInvariant (M : JSDPDA Q σ Γ) (bot : Γ) : Prop :=
  (∀ p, M.stepEps p bot = none) ∧
    (∀ p a q γ, M.stepRead p bot a = some (q, γ) → ∃ γ', γ = γ' ++ [bot])

/-- Under `BotInvariant`, any stack ending with `bot` keeps ending with `bot` along `epsClose`. -/
theorem epsClose_bot_preserved (M : JSDPDA Q σ Γ) {bot : Γ} (hbot : M.BotInvariant bot)
    {p : Q} {α : List Γ} : ∃ q α', M.epsClose p (α ++ [bot]) = (q, α' ++ [bot]) := by
  induction α generalizing p with
  | nil =>
      simp only [List.nil_append, epsClose, hbot.1 p]
      exact ⟨p, [], rfl⟩
  | cons X α ih =>
      simp only [List.cons_append, epsClose]
      cases hs : M.stepEps p X with
      | none => exact ⟨p, X :: α, rfl⟩
      | some r => exact ih

/-- Under `IsTotal` and `BotInvariant`, `stepStable` is defined on every stack ending with `bot`
and preserves the `[bot]` tail. -/
theorem stepStable_bot_total (M : JSDPDA Q σ Γ) (htot : M.IsTotal) {bot : Γ}
    (hbot : M.BotInvariant bot) (p : Q) (α : List Γ) (a : σ) :
    ∃ q α', M.stepStable (p, α ++ [bot]) a = some (q, α' ++ [bot]) := by
  rcases M.epsClose_bot_preserved hbot (p := p) (α := α) with ⟨r, α', heps⟩
  cases hα' : α' with
  | nil =>
      rw [hα'] at heps
      simp only [List.nil_append] at heps
      have hnone := hbot.1 r
      rcases htot r bot a with h1 | h2
      · rw [hnone] at h1; cases h1
      · rcases Option.isSome_iff_exists.mp h2 with ⟨⟨q₁, γ⟩, hread⟩
        rcases hbot.2 r a q₁ γ hread with ⟨γ', rfl⟩
        rcases M.epsClose_bot_preserved hbot (p := q₁) (α := γ') with ⟨q₂, α₂, heps₂⟩
        refine ⟨q₂, α₂, ?_⟩
        simp [stepStable, heps, hread, heps₂]
  | cons X β =>
      rw [hα'] at heps
      have hnone : M.stepEps r X = none := by
        have hs := M.epsClose_isStable p (α ++ [bot])
        rw [heps] at hs
        exact hs
      rcases htot r X a with h1 | h2
      · rw [hnone] at h1; cases h1
      · rcases Option.isSome_iff_exists.mp h2 with ⟨⟨q₁, γ⟩, hread⟩
        rcases M.epsClose_bot_preserved hbot (p := q₁) (α := γ ++ β) with ⟨q₂, α₂, heps₂⟩
        refine ⟨q₂, α₂, ?_⟩
        simp only [stepStable, heps, List.cons_append, hread, Option.some.injEq]
        simpa [List.append_assoc] using heps₂

/-- Under `IsTotal` and `BotInvariant`, `runStable` from `(p, α ++ [bot])` is always `some`
ending with `[bot]`. -/
theorem runStable_bot_total (M : JSDPDA Q σ Γ) (htot : M.IsTotal) {bot : Γ}
    (hbot : M.BotInvariant bot) (p : Q) (α : List Γ) (w : List σ) :
    ∃ q α', M.runStable (p, α ++ [bot]) w = some (q, α' ++ [bot]) := by
  induction w generalizing p α with
  | nil =>
      rcases M.epsClose_bot_preserved hbot (p := p) (α := α) with ⟨q, α', h⟩
      exact ⟨q, α', by simp [runStable, h]⟩
  | cons a w ih =>
      rcases M.stepStable_bot_total htot hbot p α a with ⟨q₁, α₁, hst⟩
      rcases ih q₁ α₁ with ⟨q₂, α₂, hrun⟩
      exact ⟨q₂, α₂, by simp [runStable, hst, hrun]⟩

end JSDPDA

/-! ## Section 2: Totalized `ε`-Popping Normal Form and `GJLZ24 ↔ BinaryDCFL` Bridge -/

section DPDAIntegration

/-- Stack alphabet for normalizing a `GJLZ24.PDA` into a totalized `ε`-popping `JSDPDA`:
`none` is the permanent outer bottom `⊥`, `some none` is the inner bottom sentinel `⊥_inner`,
and `some (some X)` represents stack symbol `X ∈ Γ`. -/
abbrev NormSym (Γ : Type) := Option (Option Γ)

/-- Control states for normalizing an `ε`-loop-free `GJLZ24.PDA` into `JSDPDA`. -/
inductive NormState (Q Γ : Type) where
  -- Reading configuration `(q, some X)` with `seenF` recording if `F` was visited since last letter.
  | read (q : Q) (seenF : Bool) : NormState Q Γ
  -- Popping phase simulating `ε`-transitions after exhausting a pushed block.
  | pop (q : Q) (visF : Bool) : NormState Q Γ
  -- Post-pop reading state holding the resolved `top` symbol and `seenF`.
  | afterPop (q : Q) (top : Option Γ) (seenF : Bool) : NormState Q Γ
  -- Non-accepting sink state `q_fail`.
  | fail : NormState Q Γ
deriving DecidableEq

/-- `Fintype` equivalence for `NormState Q Γ`. -/
def NormState.equivSum (Q Γ : Type) :
    NormState Q Γ ≃ (Q × Bool) ⊕ (Q × Bool) ⊕ (Q × Option Γ × Bool) ⊕ Unit where
  toFun
    | .read q b => Sum.inl (q, b)
    | .pop q b => Sum.inr (Sum.inl (q, b))
    | .afterPop q t b => Sum.inr (Sum.inr (Sum.inl (q, t, b)))
    | .fail => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (q, b) => .read q b
    | Sum.inr (Sum.inl (q, b)) => .pop q b
    | Sum.inr (Sum.inr (Sum.inl (q, t, b))) => .afterPop q t b
    | Sum.inr (Sum.inr (Sum.inr ())) => .fail
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨q, b⟩ | ⟨q, b⟩ | ⟨q, t, b⟩ | ⟨⟩ <;> rfl

instance NormState.instFintype {Q Γ : Type} [Fintype Q] [Fintype Γ] :
    Fintype (NormState Q Γ) :=
  Fintype.ofEquiv _ (NormState.equivSum Q Γ).symm

/-- Result of closing `ε`-transitions of a reading-complete, `ε`-loop-free DPDA `P₁` on a finite
stack prefix `s`: either `s` is completely popped in `ε`-steps (`pops q visF`) or `ε`-closure
reaches a reading mode (`stays q_r s_r visF` with `s_r ≠ []` when `s ≠ []`). -/
inductive EpsPrefixOutcome (Q Γ : Type) where
  -- `s` was completely popped to `[]` in state `q`, visiting `final` iff `visF`.
  | pops (q : Q) (visF : Bool) : EpsPrefixOutcome Q Γ
  -- `ε`-closure reached reading configuration `(q_r, s_r)`, visiting `final` iff `visF`.
  | stays (q_r : Q) (s_r : List Γ) (visF : Bool) : EpsPrefixOutcome Q Γ

/-- Classical Boolean decision helper with fixed `Classical.propDecidable` instance. -/
noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

/-- Equivalence between `propBool P = true` and `P`. -/
theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

/-- Computes the `EpsPrefixOutcome` for `P₁` starting from `(q, s)`. -/
noncomputable def evalEpsPrefix {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (q : Q) (s : List Γ) : EpsPrefixOutcome Q Γ :=
  if hpop : ∃ j, j ≤ Classical.choose (hloop (q, s)) ∧
      ∃ c_j, epsIter P₁ (q, s) j = some c_j ∧ c_j.2 = [] then
    .pops (Classical.choose (Nat.find_spec hpop).2).1
      (propBool (∃ t, t ≤ Nat.find hpop ∧ ∃ c_t, epsIter P₁ (q, s) t = some c_t ∧ P₁.final c_t.1))
  else
    .stays (Classical.choose (Classical.choose_spec (hloop (q, s)))).1
      (Classical.choose (Classical.choose_spec (hloop (q, s)))).2
      (propBool (∃ t, t ≤ Classical.choose (hloop (q, s)) ∧
        ∃ c_t, epsIter P₁ (q, s) t = some c_t ∧ P₁.final c_t.1))

/-- Helper specification of `evalEpsPrefix`: exact characterization of `.pops` vs `.stays`. -/
private theorem evalEpsPrefix_spec {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ}
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (q : Q) (s : List Γ) :
    (∀ q' visF, evalEpsPrefix P₁ hloop q s = .pops q' visF →
      ∃ j, epsIter P₁ (q, s) j = some (q', []) ∧
        (∀ t, t < j → ∀ c_t, epsIter P₁ (q, s) t = some c_t → c_t.2 ≠ []) ∧
        (visF = true ↔ ∃ t, t ≤ j ∧ ∃ c_t, epsIter P₁ (q, s) t = some c_t ∧ P₁.final c_t.1)) ∧
    (∀ q_r s_r visF, evalEpsPrefix P₁ hloop q s = .stays q_r s_r visF →
      ∃ k, epsIter P₁ (q, s) k = some (q_r, s_r) ∧ P₁.IsReadingMode q_r s_r.head? ∧
        (∀ t, t ≤ k → ∀ c_t, epsIter P₁ (q, s) t = some c_t → c_t.2 ≠ []) ∧
        (visF = true ↔ ∃ t, t ≤ k ∧ ∃ c_t, epsIter P₁ (q, s) t = some c_t ∧ P₁.final c_t.1)) := by
  classical
  unfold evalEpsPrefix
  set k := Classical.choose (hloop (q, s))
  set c_end := Classical.choose (Classical.choose_spec (hloop (q, s)))
  have hk : epsIter P₁ (q, s) k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head? :=
    Classical.choose_spec (Classical.choose_spec (hloop (q, s)))
  split_ifs with hpop
  · constructor
    · intro q' visF heq
      cases heq
      set j := Nat.find hpop
      have hj := Nat.find_spec hpop
      rcases hc : Classical.choose hj.2 with ⟨q'_j, stk_j⟩
      have hcj := Classical.choose_spec hj.2
      rw [hc] at hcj
      dsimp only at hcj
      rw [hcj.2] at hcj
      refine ⟨j, hcj.1, ?_, propBool_eq_true _⟩
      intro t ht c_t hct hnil
      have hle : t ≤ k := Nat.le_trans (Nat.le_of_lt ht) hj.1
      have hfind := Nat.find_min hpop ht
      exact hfind ⟨hle, c_t, hct, hnil⟩
    · intro _ _ _ heq; cases heq
  · constructor
    · intro _ _ heq; cases heq
    · intro q_r s_r visF heq
      cases heq
      refine ⟨k, hk.1, hk.2, ?_, propBool_eq_true _⟩
      intro t ht c_t hct hnil
      exact hpop ⟨t, ht, c_t, hct, hnil⟩

/-- Computes `(q_r, s_r, visF)` by running `ε`-closure from `(q, [])` to reading mode. -/
noncomputable def evalEpsBot {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (q : Q) : Q × List Γ × Bool :=
  let c_end := Classical.choose (Classical.choose_spec (hloop (q, [])))
  let visF := propBool (∃ t, t ≤ Classical.choose (hloop (q, [])) ∧
    ∃ c_t, epsIter P₁ (q, []) t = some c_t ∧ P₁.final c_t.1)
  (c_end.1, c_end.2, visF)

/-- Specification of `evalEpsBot`: `(q_r, s_r)` is a reading mode reached from `(q, [])` by
`ε`-steps, and `visF` tracks whether any configuration along that `ε`-run is final. -/
private theorem evalEpsBot_spec {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ}
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (q : Q) :
    ∃ k, epsIter P₁ (q, []) k = some ((evalEpsBot P₁ hloop q).1, (evalEpsBot P₁ hloop q).2.1) ∧
      P₁.IsReadingMode (evalEpsBot P₁ hloop q).1 (evalEpsBot P₁ hloop q).2.1.head? ∧
      ((evalEpsBot P₁ hloop q).2.2 = true ↔
        ∃ t, t ≤ k ∧ ∃ c_t, epsIter P₁ (q, []) t = some c_t ∧ P₁.final c_t.1) := by
  set k := Classical.choose (hloop (q, []))
  have hk := Classical.choose_spec (Classical.choose_spec (hloop (q, [])))
  exact ⟨k, hk.1, hk.2, propBool_eq_true _⟩

/-- Unique reading transition `(dst, toPush)` for a reading mode `(q, top)` and symbol `a` in `P₁`. -/
noncomputable def readStepResult {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a)
    (q : Q) (top : Option Γ) (a : α) : Q × List Γ := by
  classical
  if h : P₁.IsReadingMode q top then
    let τ := Classical.choose (hcomp q top h a)
    exact (τ.dst, τ.op.toPush)
  else
    exact (q, [])

private theorem readStepResult_spec {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ}
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a)
    {q : Q} {top : Option Γ} (hrm : P₁.IsReadingMode q top) (a : α) :
    ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a ∧
      readStepResult P₁ hcomp q top a = (τ.dst, τ.op.toPush) := by
  classical
  have hspec := Classical.choose_spec (hcomp q top hrm a)
  exact ⟨_, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, by simp [readStepResult, hrm]⟩

/-- Maps `P₁` stack symbols into `NormSym Γ` (`some (some X)`). -/
def toNormSymList {Γ : Type} (s : List Γ) : List (NormSym Γ) :=
  s.map (fun X => some (some X))

/-- Simulates one `a`-step of `P₁` from reading configuration `(q_r, s_r)` and closes its `ε`-run
within `op.toPush ++ s_r.tail`, transitioning either into `.read`, `.pop`, or `.afterPop` when
the bottom `⊥` (`none`) is reached. -/
noncomputable def normReadOutcome {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a)
    (q_r : Q) (s_r : List Γ) (a : α) (topIsBot : Bool) (below : NormSym Γ) :
    NormState Q Γ × List (NormSym Γ) :=
  let (q₁, pushed) := readStepResult P₁ hcomp q_r s_r.head? a
  let u := pushed ++ s_r.tail
  match evalEpsPrefix P₁ hloop q₁ u with
  | .stays q_r' s_r' seenF' =>
      if topIsBot then
        match s_r' with
        | [] => (.afterPop q_r' none seenF', [none])
        | _ :: _ => (.read q_r' seenF', toNormSymList s_r' ++ [some none, none])
      else
        (.read q_r' seenF', toNormSymList s_r' ++ [below])
  | .pops q₂ visF' =>
      if topIsBot then
        let res := evalEpsBot P₁ hloop q₂
        let q_r' := res.1
        let s_r' := res.2.1
        let seenF'' := res.2.2
        match s_r' with
        | [] => (.afterPop q_r' none (visF' || seenF''), [none])
        | _ :: _ => (.read q_r' (visF' || seenF''), toNormSymList s_r' ++ [some none, none])
      else
        (.pop q₂ visF', [below])

/-- Same-prefix simulation used directly on `.read q seenF` where `sym X` itself is consumed
(`s_r = [X]` without needing `[below]` appended). -/
noncomputable def normDirectReadOutcome {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a)
    (q_r : Q) (X : Γ) (a : α) : NormState Q Γ × List (NormSym Γ) :=
  let (q₁, pushed) := readStepResult P₁ hcomp q_r (some X) a
  match evalEpsPrefix P₁ hloop q₁ pushed with
  | .stays q_r' s_r' seenF' => (.read q_r' seenF', toNormSymList s_r')
  | .pops q₂ visF' => (.pop q₂ visF', [])

/-- Totalized `ε`-popping `JSDPDA` normalizing any complete, `ε`-loop-free `GJLZ24.PDA` `P₁`. -/
noncomputable def normToJSDPDA {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (_hdet : P₁.IsDeterministic)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a) :
    JSDPDA (NormState Q Γ) α (NormSym Γ) where
  start := .afterPop P₁.qI none (evalEpsBot P₁ hloop P₁.qI).2.2
  initSym := none
  accept
    | .read _ seenF => seenF = true
    | .pop _ visF => visF = true
    | .afterPop _ _ seenF => seenF = true
    | .fail => False
  stepEps
    | .pop q visF, some (some X) =>
        match evalEpsPrefix P₁ hloop q [X] with
        | .pops q' visF' => some (.pop q' (visF || visF'))
        | .stays _ _ visF' => some (.afterPop q (some X) (visF || visF'))
    | .pop q visF, some none =>
        some (.afterPop q none (visF || (evalEpsBot P₁ hloop q).2.2))
    | _, _ => none
  stepRead
    | .read q _, some (some X), a =>
        letI := Classical.propDecidable
        if P₁.IsReadingMode q (some X) then
          some (normDirectReadOutcome P₁ hloop hcomp q X a)
        else
          some (.fail, [some (some X)])
    | .read _ _, top, _ => some (.fail, [top])
    | .pop _ _, some (some _), _ => none
    | .pop _ _, some none, _ => none
    | .pop _ _, none, _ => some (.fail, [none])
    | .afterPop q (some X) _, Z, a =>
        if Z = none then some (.fail, [none])
        else
          match evalEpsPrefix P₁ hloop q [X] with
          | .stays q_r s_r _ => some (normReadOutcome P₁ hloop hcomp q_r s_r a false Z)
          | .pops _ _ => some (.fail, [Z])
    | .afterPop q none _, none, a =>
        let res := evalEpsBot P₁ hloop q
        some (normReadOutcome P₁ hloop hcomp res.1 res.2.1 a true none)
    | .afterPop _ none _, Z, _ => some (.fail, [Z])
    | .fail, Z, _ => some (.fail, [Z])
  det_mutex := by
    intro p X a hsome
    cases p with
    | read q b => simp at hsome
    | pop q b =>
        cases X with
        | none => simp at hsome
        | some o => cases o <;> rfl
    | afterPop q t b => simp at hsome
    | fail => simp at hsome

/-- `normToJSDPDA` is total on all state/symbol/letter triples. -/
theorem normToJSDPDA_isTotal {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hdet : P₁.IsDeterministic)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a) :
    (normToJSDPDA P₁ hdet hloop hcomp).IsTotal := by
  intro p X a
  cases p with
  | read q b =>
      right
      cases X with
      | none => simp [normToJSDPDA]
      | some o =>
          cases o with
          | none => simp [normToJSDPDA]
          | some X' =>
              classical
              simp only [normToJSDPDA]
              split_ifs <;> simp
  | pop q b =>
      cases X with
      | none => right; simp [normToJSDPDA]
      | some o =>
          cases o with
          | none => left; simp [normToJSDPDA]
          | some X' => left; simp only [normToJSDPDA]; cases evalEpsPrefix P₁ hloop q [X'] <;> simp
  | afterPop q t b =>
      right
      cases t with
      | none =>
          cases X with
          | none => simp [normToJSDPDA]
          | some o => cases o <;> simp [normToJSDPDA]
      | some X' =>
          simp only [normToJSDPDA]
          split_ifs
          · simp
          · cases evalEpsPrefix P₁ hloop q [X'] <;> simp
  | fail => right; simp [normToJSDPDA]

/-- `normToJSDPDA` preserves the permanent bottom marker `none`. -/
theorem normToJSDPDA_botInvariant {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hdet : P₁.IsDeterministic)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a) :
    (normToJSDPDA P₁ hdet hloop hcomp).BotInvariant none := by
  constructor
  · intro p
    cases p <;> rfl
  · intro p a q γ hread
    cases p with
    | read _ _ => simp [normToJSDPDA] at hread; rcases hread with ⟨_, rfl⟩; exact ⟨[], rfl⟩
    | pop _ _ => simp [normToJSDPDA] at hread; rcases hread with ⟨_, rfl⟩; exact ⟨[], rfl⟩
    | fail => simp [normToJSDPDA] at hread; rcases hread with ⟨_, rfl⟩; exact ⟨[], rfl⟩
    | afterPop q₀ t _ =>
        cases t with
        | none =>
            simp only [normToJSDPDA, normReadOutcome, Option.some.injEq] at hread
            set res := evalEpsBot P₁ hloop q₀
            set rp := readStepResult P₁ hcomp res.1 res.2.1.head? a
            cases ho : evalEpsPrefix P₁ hloop rp.1 (rp.2 ++ res.2.1.tail) with
            | stays q_r' s_r' seenF' =>
                rw [ho] at hread
                cases s_r' with
                | nil => simp at hread; rcases hread with ⟨_, rfl⟩; exact ⟨[], rfl⟩
                | cons x xs =>
                    simp at hread; rcases hread with ⟨_, rfl⟩
                    exact ⟨toNormSymList (x :: xs) ++ [some none], by simp⟩
            | pops q₂ visF' =>
                rw [ho] at hread
                cases hs' : (evalEpsBot P₁ hloop q₂).2.1 with
                | nil => simp [hs'] at hread; rcases hread with ⟨_, rfl⟩; exact ⟨[], rfl⟩
                | cons x xs =>
                    simp [hs'] at hread; rcases hread with ⟨_, rfl⟩
                    exact ⟨toNormSymList (x :: xs) ++ [some none], by simp⟩
        | some X' =>
            simp [normToJSDPDA] at hread; rcases hread with ⟨_, rfl⟩; exact ⟨[], rfl⟩

/-- Auxiliary lifting of `P₁` `epsIter` along a stack tail `s_tail`. -/
private theorem g_epsIter_lift {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ} (hdet : P₁.IsDeterministic)
    {q : Q} {u : List Γ} {k : ℕ} {c_k : Config Q Γ} (h : epsIter P₁ (q, u) k = some c_k)
    (hne : ∀ t, t ≤ k → ∀ c_t, epsIter P₁ (q, u) t = some c_t → c_t.2 ≠ []) (s_tail : List Γ) :
    epsIter P₁ (q, u ++ s_tail) k = some (c_k.1, c_k.2 ++ s_tail) := by
  rcases isRunFrom_of_epsIter hdet h with ⟨ρ, hlen, hrun, hlbl⟩
  have hne' : ∀ j, j ≤ ρ.length → ∀ c_j, P₁.IsRunFrom (q, u) (ρ.take j) c_j → c_j.2 ≠ [] := by
    intro j hj c_j hcj
    have htake_lbl : runLabel (ρ.take j) = [] := by
      have hsp := List.take_append_drop j ρ
      have := congrArg runLabel hsp
      rw [runLabel_append, hlbl] at this
      exact (List.append_eq_nil_iff.mp this).1
    have hit := epsIter_of_isRunFrom hdet hcj htake_lbl
    rw [List.length_take_of_le hj] at hit
    exact hne j (hlen ▸ hj) c_j hit
  have hrun_l := P₁.isRunFrom_stack_lift hrun hne' s_tail
  have hit_l := epsIter_of_isRunFrom hdet hrun_l hlbl
  rwa [hlen] at hit_l

/-- Auxiliary: if `epsIter` on `(q, u)` never reaches `[]` up to step `k` and ends at a reading mode,
then on `(q, u ++ s_tail)` every step up to `k` stays above `s_tail`, ends at reading mode
`(c_k.1, c_k.2 ++ s_tail)`, and visits `final` iff the unlifted prefix does. -/
private theorem g_epsIter_stays_lift {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ}
    (hdet : P₁.IsDeterministic) {q : Q} {u : List Γ} {k : ℕ} {q_r : Q} {s_r : List Γ}
    (h : epsIter P₁ (q, u) k = some (q_r, s_r)) (hrm : P₁.IsReadingMode q_r s_r.head?)
    (hne : ∀ t, t ≤ k → ∀ c_t, epsIter P₁ (q, u) t = some c_t → c_t.2 ≠ []) (s_tail : List Γ) :
    epsIter P₁ (q, u ++ s_tail) k = some (q_r, s_r ++ s_tail) ∧
    P₁.IsReadingMode q_r (s_r ++ s_tail).head? ∧
    ((∃ t, t ≤ k ∧ ∃ c_t, epsIter P₁ (q, u ++ s_tail) t = some c_t ∧ P₁.final c_t.1) ↔
      (∃ t, t ≤ k ∧ ∃ c_t, epsIter P₁ (q, u) t = some c_t ∧ P₁.final c_t.1)) := by
  have hs_ne : s_r ≠ [] := hne k (le_refl k) (q_r, s_r) h
  have hhead : (s_r ++ s_tail).head? = s_r.head? := by
    cases s_r with | nil => exact absurd rfl hs_ne | cons _ _ => rfl
  have hl := g_epsIter_lift hdet h hne s_tail
  refine ⟨hl, hhead ▸ hrm, ?_⟩
  have htake_eq : ∀ t, t ≤ k → ∀ c_t, epsIter P₁ (q, u) t = some c_t →
      epsIter P₁ (q, u ++ s_tail) t = some (c_t.1, c_t.2 ++ s_tail) := by
    intro t ht c_t hct
    exact g_epsIter_lift hdet hct (fun j hj => hne j (Nat.le_trans hj ht)) s_tail
  constructor
  · rintro ⟨t, ht, d_t, hdt, hf⟩
    have hsome : (epsIter P₁ (q, u) t).isSome = true := by
      by_contra hnone
      have hnt := Option.not_isSome_iff_eq_none.mp hnone
      have hle : ∀ m, t ≤ m → epsIter P₁ (q, u) m = none := by
        intro m hm; induction m with
        | zero => cases Nat.eq_zero_of_le_zero hm; exact hnt
        | succ m' ihm =>
            rcases Nat.lt_or_eq_of_le hm with hlt | rfl
            · simp [epsIter, ihm (Nat.le_of_lt_succ hlt)]
            · exact hnt
      rw [hle k ht] at h; cases h
    rcases Option.isSome_iff_exists.mp hsome with ⟨c_t, hct⟩
    have hlt := htake_eq t ht c_t hct
    have heq := Option.some.inj (hdt.symm.trans hlt)
    exact ⟨t, ht, c_t, hct, by simpa [heq] using hf⟩
  · rintro ⟨t, ht, c_t, hct, hf⟩
    exact ⟨t, ht, (c_t.1, c_t.2 ++ s_tail), htake_eq t ht c_t hct, hf⟩

/-- Auxiliary: if `epsIter` on `(q, u)` pops `u` to `(q', [])` at step `j` with `c_t.2 ≠ []` before `j`,
then `(q, u ++ s_tail)` hits `(q', s_tail)` at step `j` and visits `final` before/at `j` iff the
unlifted prefix does. -/
private theorem g_epsIter_pops_lift {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ}
    (hdet : P₁.IsDeterministic) {q q' : Q} {u : List Γ} {j : ℕ}
    (h : epsIter P₁ (q, u) j = some (q', []))
    (hne : ∀ t, t < j → ∀ c_t, epsIter P₁ (q, u) t = some c_t → c_t.2 ≠ []) (s_tail : List Γ) :
    epsIter P₁ (q, u ++ s_tail) j = some (q', s_tail) ∧
    ((∃ t, t ≤ j ∧ ∃ c_t, epsIter P₁ (q, u ++ s_tail) t = some c_t ∧ P₁.final c_t.1) ↔
      (∃ t, t ≤ j ∧ ∃ c_t, epsIter P₁ (q, u) t = some c_t ∧ P₁.final c_t.1)) := by
  have hne' : ∀ t, t ≤ j → ∀ c_t, epsIter P₁ (q, u) t = some c_t → True := fun _ _ _ _ => trivial
  clear hne'
  have hl : ∀ t, t ≤ j → ∀ c_t, epsIter P₁ (q, u) t = some c_t →
      epsIter P₁ (q, u ++ s_tail) t = some (c_t.1, c_t.2 ++ s_tail) := by
    intro t ht c_t hct
    rcases isRunFrom_of_epsIter hdet hct with ⟨ρ, hlen, hrun, hlbl⟩
    have hne_run : ∀ m, m ≤ ρ.length → ∀ c_m, P₁.IsRunFrom (q, u) (ρ.take m) c_m →
        m < j → c_m.2 ≠ [] := by
      intro m hm c_m hcm hmj
      have htake_lbl : runLabel (ρ.take m) = [] := by
        have hsp := List.take_append_drop m ρ
        have := congrArg runLabel hsp
        rw [runLabel_append, hlbl] at this
        exact (List.append_eq_nil_iff.mp this).1
      have hit := epsIter_of_isRunFrom hdet hcm htake_lbl
      rw [List.length_take_of_le hm] at hit
      exact hne m hmj c_m hit
    have hrun_l : P₁.IsRunFrom (q, u ++ s_tail) ρ (c_t.1, c_t.2 ++ s_tail) := by
      have hne_all : ∀ m, m < ρ.length → ∀ c_m,
          P₁.IsRunFrom (q, u) (ρ.take m) c_m → c_m.2 ≠ [] := by
        intro m hm c_m hcm
        exact hne_run m (Nat.le_of_lt hm) c_m hcm (Nat.lt_of_lt_of_le hm (hlen ▸ ht))
      clear hct h hne_run hlbl hlen ht hne
      induction ρ generalizing q u with
      | nil =>
          simp only [PDA.IsRunFrom] at hrun
          subst hrun
          rfl
      | cons τ ρ' ih =>
          rcases hrun with ⟨c₁, hstep, hrest⟩
          have hne0 : u ≠ [] :=
            hne_all 0 (Nat.zero_lt_succ _) (q, u) rfl
          have hstep' : P₁.step (q, u ++ s_tail) τ (c₁.1, c₁.2 ++ s_tail) := by
            rcases hstep with ⟨htr, hsrc, htop, hc1⟩
            have hhead : (u ++ s_tail).head? = u.head? := by
              cases u with | nil => exact absurd rfl hne0 | cons _ _ => rfl
            have htail : (u ++ s_tail).tail = u.tail ++ s_tail := by
              cases u with | nil => exact absurd rfl hne0 | cons _ _ => rfl
            refine ⟨htr, hsrc, htop.trans hhead.symm, ?_⟩
            rw [hc1]
            simp [htail, List.append_assoc]
          refine ⟨(c₁.1, c₁.2 ++ s_tail), hstep', @ih c₁.1 c₁.2 hrest ?_⟩
          intro m hm c_m hcm
          exact hne_all (m + 1) (Nat.succ_lt_succ hm) c_m ⟨c₁, hstep, hcm⟩
    have hit_l := epsIter_of_isRunFrom hdet hrun_l hlbl
    rwa [hlen] at hit_l
  have hmain := hl j (le_refl j) (q', []) h
  refine ⟨by simpa using hmain, ?_⟩
  constructor
  · rintro ⟨t, ht, d_t, hdt, hf⟩
    have hsome : (epsIter P₁ (q, u) t).isSome = true := by
      by_contra hnone
      have hnt := Option.not_isSome_iff_eq_none.mp hnone
      have hle : ∀ m, t ≤ m → epsIter P₁ (q, u) m = none := by
        intro m hm; induction m with
        | zero => cases Nat.eq_zero_of_le_zero hm; exact hnt
        | succ m' ihm =>
            rcases Nat.lt_or_eq_of_le hm with hlt | rfl
            · simp [epsIter, ihm (Nat.le_of_lt_succ hlt)]
            · exact hnt
      rw [hle j ht] at h; cases h
    rcases Option.isSome_iff_exists.mp hsome with ⟨c_t, hct⟩
    have hlt := hl t ht c_t hct
    have heq := Option.some.inj (hdt.symm.trans hlt)
    exact ⟨t, ht, c_t, hct, by simpa [heq] using hf⟩
  · rintro ⟨t, ht, c_t, hct, hf⟩
    exact ⟨t, ht, (c_t.1, c_t.2 ++ s_tail), hl t ht c_t hct, hf⟩

/-- Configuration correspondence invariant removed; direct inductive simulation follows below. -/
private theorem g_accepts_nil_iff_epsIter {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ}
    (hdet : P₁.IsDeterministic) {q : Q} {s : List Γ} {k : ℕ} {c_r : Config Q Γ}
    (hk : epsIter P₁ (q, s) k = some c_r) (hrm : P₁.IsReadingMode c_r.1 c_r.2.head?) :
    (∃ ρ c_end, P₁.IsRunFrom (q, s) ρ c_end ∧ runLabel ρ = [] ∧ P₁.final c_end.1) ↔
      (∃ t, t ≤ k ∧ ∃ c_t, epsIter P₁ (q, s) t = some c_t ∧ P₁.final c_t.1) := by
  constructor
  · rintro ⟨ρ, c_end, hr, hl, hf⟩
    have hit := epsIter_of_isRunFrom hdet hr hl
    have hle : ρ.length ≤ k := by
      by_contra hgt
      rw [epsIter_none_after_reading P₁ hk hrm ρ.length (by omega)] at hit
      cases hit
    exact ⟨ρ.length, hle, c_end, hit, hf⟩
  · rintro ⟨t, _, c_t, ht, hf⟩
    rcases isRunFrom_of_epsIter hdet ht with ⟨ρ, _, hr, hl⟩
    exact ⟨ρ, c_t, hr, hl, hf⟩

/-- Auxiliary: if `epsIter` reaches reading mode `c_r` from `c`, then nonempty runs from `c`
and from `c_r` coincide. -/
private theorem g_eps_eq_cons {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ} (hdet : P₁.IsDeterministic)
    {c c_r : Config Q Γ} {k : ℕ} {a : α} {u : List α}
    (hk : epsIter P₁ c k = some c_r) (hrm : P₁.IsReadingMode c_r.1 c_r.2.head?) :
    (∃ ρ c_end, P₁.IsRunFrom c ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1) ↔
      (∃ ρ c_end, P₁.IsRunFrom c_r ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
  rcases isRunFrom_of_epsIter hdet hk with ⟨ρ_k, _, hrun_k, hlbl_k⟩
  constructor
  · rintro ⟨ρ, c_end, hr, hl, hf⟩
    rcases pda_split_first_letter hr hl with ⟨ρ_e, τ_b, ρ_r, c_1, c_2, _, hre, hle, hsb, hlb, hrr, hlr⟩
    have hit := epsIter_of_isRunFrom hdet hre hle
    have hrm1 : P₁.IsReadingMode c_1.1 c_1.2.head? := by
      intro τ_e hte hse htope hle_e
      have hn := hdet.2 τ_e τ_b hte hsb.1 (hse.trans hsb.2.1.symm)
        (htope.trans hsb.2.2.1.symm) hle_e
      rw [hlb] at hn; cases hn
    have hkeq : ρ_e.length = k := by
      by_contra hneq
      rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
      · rw [epsIter_none_after_reading P₁ hit hrm1 k hlt] at hk; cases hk
      · rw [epsIter_none_after_reading P₁ hk hrm ρ_e.length hgt] at hit; cases hit
    have hceq : c_1 = c_r := Option.some.inj ((hkeq ▸ hit).symm.trans hk)
    subst hceq
    exact ⟨τ_b :: ρ_r, c_end, ⟨c_2, hsb, hrr⟩, by rw [runLabel_cons_some _ _ a hlb, hlr], hf⟩
  · rintro ⟨ρ, c_end, hr, hl, hf⟩
    exact ⟨ρ_k ++ ρ, c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨c_r, hrun_k, hr⟩,
      by simp [hlbl_k, hl], hf⟩

/-- Auxiliary helper: any run of `P₁` from `(q, u ++ rest_P)` where `evalEpsPrefix q u = .pops q₂ visF'`
either stays inside `u` (`≤ j` steps, `w = []`) or factors through `(q₂, rest_P)`. -/
private theorem g_pops_split_cons {Q α Γ : Type} {P₁ : GJLZ24.PDA Q α Γ} (hdet : P₁.IsDeterministic)
    {q q₂ : Q} {u rest_P : List Γ} {j : ℕ} {a : α} {w : List α}
    (hjl : epsIter P₁ (q, u ++ rest_P) j = some (q₂, rest_P)) :
    (∃ ρ c_end, P₁.IsRunFrom (q, u ++ rest_P) ρ c_end ∧ runLabel ρ = a :: w ∧ P₁.final c_end.1) ↔
      (∃ ρ c_end, P₁.IsRunFrom (q₂, rest_P) ρ c_end ∧ runLabel ρ = a :: w ∧ P₁.final c_end.1) := by
  rcases isRunFrom_of_epsIter hdet hjl with ⟨ρ_j, _, hrun_j, hlbl_j⟩
  constructor
  · rintro ⟨ρ, c_end, hr, hl, hf⟩
    rcases pda_split_first_letter hr hl with ⟨ρ_e, τ_b, ρ_r, c_1, c_2, _, hre, hle, hsb, hlb, hrr, hlr⟩
    have hit := epsIter_of_isRunFrom hdet hre hle
    have hrm1 : P₁.IsReadingMode c_1.1 c_1.2.head? := by
      intro τ_e hte hse htope hle_e
      have hn := hdet.2 τ_e τ_b hte hsb.1 (hse.trans hsb.2.1.symm)
        (htope.trans hsb.2.2.1.symm) hle_e
      rw [hlb] at hn; cases hn
    have hge : j ≤ ρ_e.length := by
      by_contra hlt
      rw [epsIter_none_after_reading P₁ hit hrm1 j (by omega)] at hjl
      cases hjl
    have hadd : epsIter P₁ (q, u ++ rest_P) (j + (ρ_e.length - j)) = some c_1 := by
      have : j + (ρ_e.length - j) = ρ_e.length := by omega
      simpa [this] using hit
    rw [epsIter_add P₁ (q, u ++ rest_P) j (ρ_e.length - j) hjl] at hadd
    rcases isRunFrom_of_epsIter hdet hadd with ⟨ρ_e2, _, hre2, hle2⟩
    refine ⟨ρ_e2 ++ τ_b :: ρ_r, c_end, ?_, ?_, hf⟩
    · exact (P₁.isRunFrom_append _ _ _ _).mpr ⟨c_1, hre2, ⟨c_2, hsb, hrr⟩⟩
    · rw [runLabel_append, hle2, runLabel_cons_some _ _ a hlb, hlr]; rfl
  · rintro ⟨ρ, c_end, hr, hl, hf⟩
    exact ⟨ρ_j ++ ρ, c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨(q₂, rest_P), hrun_j, hr⟩,
      by simp [hlbl_j, hl], hf⟩

/-- Direct inductive simulation invariant for `normToJSDPDA P₁` across all four reachable state shapes. -/
private theorem normToJSDPDA_sim {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hdet : P₁.IsDeterministic)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a) :
    let M := normToJSDPDA P₁ hdet hloop hcomp
    ∀ (w : List α),
      (∀ (q_r : Q) (seenF : Bool) (s_P : List Γ),
        s_P ≠ [] → P₁.IsReadingMode q_r s_P.head? →
        (w ∈ M.langFrom (.read q_r seenF, toNormSymList s_P ++ [some none, none]) ↔
          (w = [] ∧ seenF = true) ∨
          (∃ ρ c_end, P₁.IsRunFrom (q_r, s_P) ρ c_end ∧ runLabel ρ = w ∧
            (w ≠ [] ∨ 0 < ρ.length) ∧ P₁.final c_end.1))) ∧
      (∀ (q : Q) (visF : Bool) (s_P : List Γ),
        (w ∈ M.langFrom (.pop q visF, toNormSymList s_P ++ [some none, none]) ↔
          (w = [] ∧ visF = true) ∨
          (∃ ρ c_end, P₁.IsRunFrom (q, s_P) ρ c_end ∧ runLabel ρ = w ∧ P₁.final c_end.1))) ∧
      (∀ (q : Q) (seenF : Bool),
        (w ∈ M.langFrom (.afterPop q none seenF, [none]) ↔
          (w = [] ∧ seenF = true) ∨
          (∃ a u, w = a :: u ∧
            ∃ ρ c_end, P₁.IsRunFrom (q, []) ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1))) ∧
      (∀ (q : Q) (X : Γ) (seenF : Bool) (rest_P : List Γ) (q_r : Q) (s_r : List Γ) (visF_X : Bool),
        evalEpsPrefix P₁ hloop q [X] = .stays q_r s_r visF_X →
        s_r ≠ [] →
        (w ∈ M.langFrom (.afterPop q (some X) seenF, toNormSymList rest_P ++ [some none, none]) ↔
          (w = [] ∧ seenF = true) ∨
          (∃ a u, w = a :: u ∧
            ∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ rest_P) ρ c_end ∧
              runLabel ρ = a :: u ∧ P₁.final c_end.1))) := by
  classical
  intro M w
  induction w with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q_r seenF s_P hne hrm
        cases hs : s_P with
        | nil => exact absurd hs hne
        | cons X rest =>
            subst hs
            rw [JSDPDA.nil_mem_langFrom_iff]
            simp only [JSDPDA.canEpsAccept, toNormSymList, List.map_cons, List.cons_append,
              or_false, M, normToJSDPDA]
            constructor
            · intro h; exact Or.inl ⟨trivial, h⟩
            · rintro (⟨_, h⟩ | ⟨ρ, c_end, hr, hl, hne_or, _⟩)
              · exact h
              · cases hne_or with
                | inl hne' => exact absurd rfl hne'
                | inr hpos =>
                    have hit := epsIter_of_isRunFrom hdet hr hl
                    have hrm' : P₁.IsReadingMode (q_r, X :: rest).1 (q_r, X :: rest).2.head? := hrm
                    rw [epsIter_none_after_reading P₁ rfl hrm' ρ.length hpos] at hit
                    cases hit
      · intro q visF s_P
        induction s_P generalizing q visF with
        | nil =>
            rw [JSDPDA.nil_mem_langFrom_iff]
            simp only [toNormSymList, List.map_nil, List.nil_append, JSDPDA.canEpsAccept]
            have hstep : M.stepEps (.pop q visF) (some none) =
                some (.afterPop q none (visF || (evalEpsBot P₁ hloop q).2.2)) := rfl
            rw [hstep]
            simp only [M, normToJSDPDA]
            rcases evalEpsBot_spec hloop q with ⟨k, hk, hrm, hvis⟩
            rw [g_accepts_nil_iff_epsIter hdet hk hrm, ← hvis]
            cases visF <;> cases (evalEpsBot P₁ hloop q).2.2 <;> simp
        | cons X rest ih =>
            rw [JSDPDA.nil_mem_langFrom_iff]
            simp only [toNormSymList, List.map_cons, List.cons_append, JSDPDA.canEpsAccept]
            have hstep : M.stepEps (.pop q visF) (some (some X)) =
                match evalEpsPrefix P₁ hloop q [X] with
                | .pops q' visF' => some (.pop q' (visF || visF'))
                | .stays _ _ visF' => some (.afterPop q (some X) (visF || visF')) := rfl
            rw [hstep]
            cases hev : evalEpsPrefix P₁ hloop q [X] with
            | stays q_r s_r visF_X =>
                dsimp only
                rcases (evalEpsPrefix_spec hloop q [X]).2 q_r s_r visF_X hev with
                  ⟨k, hk, hrm, hne, hvis⟩
                rcases g_epsIter_stays_lift hdet hk hrm hne rest with ⟨hkl, hrml, hvisl⟩
                have hst_ap : M.canEpsAccept (.afterPop q (some X) (visF || visF_X))
                    (List.map (fun X => some (some X)) rest ++ [some none, none]) ↔
                    (visF || visF_X) = true := by
                  cases rest <;> simp [JSDPDA.canEpsAccept, M, normToJSDPDA]
                rw [hst_ap]
                have hacc := g_accepts_nil_iff_epsIter hdet hkl hrml
                simp only [List.singleton_append] at hacc hvisl
                rw [hacc, hvisl, ← hvis]
                dsimp only [M, normToJSDPDA]
                cases visF <;> cases visF_X <;> simp
            | pops q' visF' =>
                dsimp only
                rcases (evalEpsPrefix_spec hloop q [X]).1 q' visF' hev with
                  ⟨j, hj, hne, hvis⟩
                rcases g_epsIter_pops_lift hdet hj hne rest with ⟨hjl, hvisl⟩
                have ih_rest := ih q' (visF || visF')
                rw [JSDPDA.nil_mem_langFrom_iff] at ih_rest
                change (M.accept (.pop q visF) ∨
                    M.canEpsAccept (.pop q' (visF || visF')) (toNormSymList rest ++ [some none, none])) ↔ _
                rw [ih_rest]
                have hsplit : (∃ ρ c_end, P₁.IsRunFrom (q, X :: rest) ρ c_end ∧
                      runLabel ρ = [] ∧ P₁.final c_end.1) ↔
                    (visF' = true ∨ ∃ ρ c_end, P₁.IsRunFrom (q', rest) ρ c_end ∧
                      runLabel ρ = [] ∧ P₁.final c_end.1) := by
                  rcases isRunFrom_of_epsIter hdet hjl with ⟨ρ_j, hlen_j, hrun_j, hlbl_j⟩
                  constructor
                  · rintro ⟨ρ, c_end, hr, hl, hf⟩
                    have hit := epsIter_of_isRunFrom hdet hr hl
                    by_cases hle : ρ.length ≤ j
                    · left; exact hvis.mpr (hvisl.mp ⟨ρ.length, hle, c_end, hit, hf⟩)
                    · right
                      have hadd : epsIter P₁ (q, [X] ++ rest) (j + (ρ.length - j)) = some c_end := by
                        have : j + (ρ.length - j) = ρ.length := by omega
                        simpa [this] using hit
                      rw [epsIter_add P₁ (q, [X] ++ rest) j (ρ.length - j) hjl] at hadd
                      rcases isRunFrom_of_epsIter hdet hadd with ⟨ρ', _, hr', hl'⟩
                      exact ⟨ρ', c_end, hr', hl', hf⟩
                  · rintro (hf' | ⟨ρ', c_end, hr', hl', hf'⟩)
                    · rcases hvisl.mpr (hvis.mp hf') with ⟨t, _, c_t, hct, hft⟩
                      rcases isRunFrom_of_epsIter hdet hct with ⟨ρ_t, _, hrt, hlt⟩
                      exact ⟨ρ_t, c_t, hrt, hlt, hft⟩
                    · exact ⟨ρ_j ++ ρ', c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨(q', rest), hrun_j, hr'⟩,
                        by simp [hlbl_j, hl'], hf'⟩
                rw [hsplit]
                dsimp only [M, normToJSDPDA]
                cases visF <;> cases visF' <;> simp
      · intro q seenF
        rw [JSDPDA.nil_mem_langFrom_iff]
        simp only [JSDPDA.canEpsAccept, or_false, M, normToJSDPDA]
        constructor
        · intro h; exact Or.inl ⟨trivial, h⟩
        · rintro (⟨_, h⟩ | ⟨a, u, h, _⟩)
          · exact h
          · cases h
      · intro q X seenF rest_P q_r s_r visF_X _ _
        rw [JSDPDA.nil_mem_langFrom_iff]
        cases hrest : rest_P with
        | nil =>
            simp only [toNormSymList, List.map_nil, List.nil_append, JSDPDA.canEpsAccept,
              or_false, M, normToJSDPDA]
            constructor
            · intro h; exact Or.inl ⟨trivial, h⟩
            · rintro (⟨_, h⟩ | ⟨a, u, h, _⟩)
              · exact h
              · cases h
        | cons Y ys =>
            simp only [toNormSymList, List.map_cons, List.cons_append, JSDPDA.canEpsAccept,
              or_false, M, normToJSDPDA]
            constructor
            · intro h; exact Or.inl ⟨trivial, h⟩
            · rintro (⟨_, h⟩ | ⟨a, u, h, _⟩)
              · exact h
              · cases h
  | cons a u ih =>
      have hread_common : ∀ (q_r : Q) (s_r rest_P : List Γ) (hrm : P₁.IsReadingMode q_r s_r.head?)
          (hne : s_r ≠ []),
          (match evalEpsPrefix P₁ hloop
                (readStepResult P₁ hcomp q_r s_r.head? a).1
                ((readStepResult P₁ hcomp q_r s_r.head? a).2 ++ s_r.tail) with
            | .stays q_r' s_r' seenF' =>
                u ∈ M.langFrom (.read q_r' seenF', toNormSymList (s_r' ++ rest_P) ++ [some none, none])
            | .pops q₂ visF' =>
                u ∈ M.langFrom (.pop q₂ visF', toNormSymList rest_P ++ [some none, none])) ↔
          (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ rest_P) ρ c_end ∧
            runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
        intro q_r s_r rest_P hrm hne
        rcases readStepResult_spec hcomp hrm a with ⟨τ_a, hta, hsrca, htopa, hlbla, hres_eq⟩
        rw [hres_eq]
        dsimp only
        have hhead_sr : (s_r ++ rest_P).head? = s_r.head? := by
          cases s_r with | nil => exact absurd rfl hne | cons _ _ => rfl
        have htail_sr : (s_r ++ rest_P).tail = s_r.tail ++ rest_P := by
          cases s_r with | nil => exact absurd rfl hne | cons _ _ => rfl
        have hstep_a : P₁.step (q_r, s_r ++ rest_P) τ_a (τ_a.dst, (τ_a.op.toPush ++ s_r.tail) ++ rest_P) :=
          ⟨hta, hsrca, htopa.trans hhead_sr.symm, by simp [htail_sr, List.append_assoc]⟩
        have hP_red : (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ rest_P) ρ c_end ∧
              runLabel ρ = a :: u ∧ P₁.final c_end.1) ↔
            (∃ ρ c_end, P₁.IsRunFrom (τ_a.dst, (τ_a.op.toPush ++ s_r.tail) ++ rest_P) ρ c_end ∧
              runLabel ρ = u ∧ P₁.final c_end.1) := by
          constructor
          · rintro ⟨ρ, c_end, hr, hl, hf⟩
            have hrm_sr : P₁.IsReadingMode q_r (s_r ++ rest_P).head? := by rwa [hhead_sr]
            rcases dpda_split_first_at_reading hdet
                (rfl : epsIter P₁ (q_r, s_r ++ rest_P) 0 = some (q_r, s_r ++ rest_P)) hrm_sr hr hl with
              ⟨τ', c_d', ρ_rest, hst', hl', hrr, hlr⟩
            rcases hdet.step_eq_of_lbl hst' hstep_a (hl'.trans hlbla.symm) with ⟨_, rfl⟩
            exact ⟨ρ_rest, c_end, hrr, hlr, hf⟩
          · rintro ⟨ρ_rest, c_end, hrr, hlr, hf⟩
            exact ⟨τ_a :: ρ_rest, c_end, ⟨_, hstep_a, hrr⟩, by rw [runLabel_cons_some _ _ a hlbla, hlr], hf⟩
        rw [hP_red]
        cases hev : evalEpsPrefix P₁ hloop τ_a.dst (τ_a.op.toPush ++ s_r.tail) with
        | stays q_r' s_r' seenF' =>
            dsimp only
            rcases (evalEpsPrefix_spec hloop τ_a.dst (τ_a.op.toPush ++ s_r.tail)).2
              q_r' s_r' seenF' hev with ⟨k, hk, hrm', hne', hvis'⟩
            have hs_ne' : s_r' ≠ [] := hne' k (le_refl k) (q_r', s_r') hk
            rcases g_epsIter_stays_lift hdet hk hrm' hne' rest_P with ⟨hkl, hrml, hvisl⟩
            have hs_full_ne : s_r' ++ rest_P ≠ [] := List.append_ne_nil_of_left_ne_nil hs_ne' _
            rw [ih.1 q_r' seenF' (s_r' ++ rest_P) hs_full_ne hrml]
            rcases isRunFrom_of_epsIter hdet hkl with ⟨ρ_k, _, hr_k, hl_k⟩
            constructor
            · rintro (⟨hu0, hseen⟩ | ⟨ρ, c_end, hr, hl, _, hf⟩)
              · subst hu0
                rcases hvisl.mpr (hvis'.mp hseen) with ⟨t, _, c_t, hct, hft⟩
                rcases isRunFrom_of_epsIter hdet hct with ⟨ρ_t, _, hrt, hlt⟩
                exact ⟨ρ_t, c_t, hrt, hlt, hft⟩
              · exact ⟨ρ_k ++ ρ, c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨(q_r', s_r' ++ rest_P), hr_k, hr⟩,
                  by simp [hl_k, hl], hf⟩
            · rintro ⟨ρ, c_end, hr, hl, hf⟩
              cases u with
              | nil =>
                  left; refine ⟨rfl, ?_⟩
                  exact hvis'.mpr (hvisl.mp ((g_accepts_nil_iff_epsIter hdet hkl hrml).mp ⟨ρ, c_end, hr, hl, hf⟩))
              | cons b u' =>
                  right
                  rcases pda_split_first_letter hr hl with ⟨ρ_e, τ_b, ρ_r, c_1, c_2, _, hre, hle, hsb, hlb, hrr, hlr⟩
                  have hit := epsIter_of_isRunFrom hdet hre hle
                  have hrm1 : P₁.IsReadingMode c_1.1 c_1.2.head? := by
                    intro τ_e hte hse htope hle_e
                    have hn := hdet.2 τ_e τ_b hte hsb.1 (hse.trans hsb.2.1.symm)
                      (htope.trans hsb.2.2.1.symm) hle_e
                    rw [hlb] at hn; cases hn
                  have hkeq : ρ_e.length = k := by
                    by_contra hneq
                    rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
                    · rw [epsIter_none_after_reading P₁ hit hrm1 k hlt] at hkl; cases hkl
                    · rw [epsIter_none_after_reading P₁ hkl hrml ρ_e.length hgt] at hit; cases hit
                  have hceq : c_1 = (q_r', s_r' ++ rest_P) :=
                    Option.some.inj ((hkeq ▸ hit).symm.trans hkl)
                  subst hceq
                  exact ⟨τ_b :: ρ_r, c_end, ⟨c_2, hsb, hrr⟩,
                    by rw [runLabel_cons_some _ _ b hlb, hlr], Or.inl (List.cons_ne_nil _ _), hf⟩
        | pops q₂ visF' =>
            dsimp only
            rcases (evalEpsPrefix_spec hloop τ_a.dst (τ_a.op.toPush ++ s_r.tail)).1
              q₂ visF' hev with ⟨j, hj, hne', hvis'⟩
            rcases g_epsIter_pops_lift hdet hj hne' rest_P with ⟨hjl, hvisl⟩
            rw [ih.2.1 q₂ visF' rest_P]
            rcases isRunFrom_of_epsIter hdet hjl with ⟨ρ_j, _, hr_j, hl_j⟩
            constructor
            · rintro (⟨hu0, hvis⟩ | ⟨ρ, c_end, hr, hl, hf⟩)
              · subst hu0
                rcases hvisl.mpr (hvis'.mp hvis) with ⟨t, _, c_t, hct, hft⟩
                rcases isRunFrom_of_epsIter hdet hct with ⟨ρ_t, _, hrt, hlt⟩
                exact ⟨ρ_t, c_t, hrt, hlt, hft⟩
              · exact ⟨ρ_j ++ ρ, c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨(q₂, rest_P), hr_j, hr⟩,
                  by simp [hl_j, hl], hf⟩
            · rintro ⟨ρ, c_end, hr, hl, hf⟩
              cases u with
              | nil =>
                  have hit := epsIter_of_isRunFrom hdet hr hl
                  by_cases hle : ρ.length ≤ j
                  · left; exact ⟨rfl, hvis'.mpr (hvisl.mp ⟨ρ.length, hle, c_end, hit, hf⟩)⟩
                  · right
                    have hadd : epsIter P₁ (τ_a.dst, (τ_a.op.toPush ++ s_r.tail) ++ rest_P)
                        (j + (ρ.length - j)) = some c_end := by
                      have : j + (ρ.length - j) = ρ.length := by omega
                      simpa [this] using hit
                    rw [epsIter_add P₁ (τ_a.dst, (τ_a.op.toPush ++ s_r.tail) ++ rest_P) j (ρ.length - j) hjl] at hadd
                    rcases isRunFrom_of_epsIter hdet hadd with ⟨ρ', _, hr', hl'⟩
                    exact ⟨ρ', c_end, hr', hl', hf⟩
              | cons b u' =>
                  right
                  exact (g_pops_split_cons hdet hjl).mp ⟨ρ, c_end, hr, hl, hf⟩
      have hread_bot_common : ∀ (q₁ : Q) (u_P : List Γ) (k : ℕ) (q_r' : Q) (s_r' : List Γ) (b : Bool),
          epsIter P₁ (q₁, u_P) k = some (q_r', s_r') →
          P₁.IsReadingMode q_r' s_r'.head? →
          (b = true ↔ ∃ t, t ≤ k ∧ ∃ c_t, epsIter P₁ (q₁, u_P) t = some c_t ∧ P₁.final c_t.1) →
          ((let st := match s_r' with
            | [] => (NormState.afterPop q_r' none b, [none])
            | _ :: _ => (NormState.read q_r' b, toNormSymList s_r' ++ [some none, none])
            u ∈ M.langFrom st) ↔
           (∃ ρ c_end, P₁.IsRunFrom (q₁, u_P) ρ c_end ∧ runLabel ρ = u ∧ P₁.final c_end.1)) := by
        intro q₁ u_P k q_r' s_r' b hk hrm' hb
        cases hs' : s_r' with
        | nil =>
            rw [hs'] at hk hrm'
            rcases isRunFrom_of_epsIter hdet hk with ⟨ρ_k, _, hr_k, hl_k⟩
            dsimp only
            rw [ih.2.2.1 q_r' b]
            constructor
            · rintro (⟨hu0, hseen⟩ | ⟨d, u', hu', ρ, c_end, hr, hl, hf⟩)
              · subst hu0
                rcases hb.mp hseen with ⟨t, _, c_t, hct, hft⟩
                rcases isRunFrom_of_epsIter hdet hct with ⟨ρ_t, _, hrt, hlt⟩
                exact ⟨ρ_t, c_t, hrt, hlt, hft⟩
              · subst hu'
                exact ⟨ρ_k ++ ρ, c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨(q_r', []), hr_k, hr⟩,
                  by simp [hl_k, hl], hf⟩
            · rintro ⟨ρ, c_end, hr, hl, hf⟩
              cases u with
              | nil =>
                  left; exact ⟨rfl, hb.mpr ((g_accepts_nil_iff_epsIter hdet hk hrm').mp ⟨ρ, c_end, hr, hl, hf⟩)⟩
              | cons d u' =>
                  right
                  rcases ((g_eps_eq_cons hdet hk hrm').mp ⟨ρ, c_end, hr, hl, hf⟩) with
                    ⟨ρ', c_end', hr', hl', hf'⟩
                  exact ⟨d, u', rfl, ρ', c_end', hr', hl', hf'⟩
        | cons x xs =>
            rw [hs'] at hk hrm'
            rcases isRunFrom_of_epsIter hdet hk with ⟨ρ_k, _, hr_k, hl_k⟩
            dsimp only
            rw [ih.1 q_r' b (x :: xs) (List.cons_ne_nil x xs) hrm']
            constructor
            · rintro (⟨hu0, hseen⟩ | ⟨ρ, c_end, hr, hl, _, hf⟩)
              · subst hu0
                rcases hb.mp hseen with ⟨t, _, c_t, hct, hft⟩
                rcases isRunFrom_of_epsIter hdet hct with ⟨ρ_t, _, hrt, hlt⟩
                exact ⟨ρ_t, c_t, hrt, hlt, hft⟩
              · exact ⟨ρ_k ++ ρ, c_end, (P₁.isRunFrom_append _ _ _ _).mpr ⟨(q_r', x :: xs), hr_k, hr⟩,
                  by simp [hl_k, hl], hf⟩
            · rintro ⟨ρ, c_end, hr, hl, hf⟩
              cases u with
              | nil =>
                  left; exact ⟨rfl, hb.mpr ((g_accepts_nil_iff_epsIter hdet hk hrm').mp ⟨ρ, c_end, hr, hl, hf⟩)⟩
              | cons d u' =>
                  right
                  rcases ((g_eps_eq_cons hdet hk hrm').mp ⟨ρ, c_end, hr, hl, hf⟩) with
                    ⟨ρ', c_end', hr', hl', hf'⟩
                  exact ⟨ρ', c_end', hr', hl', Or.inl (List.cons_ne_nil d u'), hf'⟩
      have hread_bot : ∀ (q_r : Q) (s_r : List Γ) (hrm : P₁.IsReadingMode q_r s_r.head?),
          u ∈ M.langFrom (normReadOutcome P₁ hloop hcomp q_r s_r a true none) ↔
          (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r) ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
        intro q_r s_r hrm
        dsimp only [normReadOutcome]
        rcases readStepResult_spec hcomp hrm a with ⟨τ_a, hta, hsrca, htopa, hlbla, hres_eq⟩
        rw [hres_eq]
        dsimp only
        have hstep_a : P₁.step (q_r, s_r) τ_a (τ_a.dst, τ_a.op.toPush ++ s_r.tail) :=
          ⟨hta, hsrca, htopa, rfl⟩
        have hP_red : (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r) ρ c_end ∧
              runLabel ρ = a :: u ∧ P₁.final c_end.1) ↔
            (∃ ρ c_end, P₁.IsRunFrom (τ_a.dst, τ_a.op.toPush ++ s_r.tail) ρ c_end ∧
              runLabel ρ = u ∧ P₁.final c_end.1) := by
          constructor
          · rintro ⟨ρ, c_end, hr, hl, hf⟩
            rcases dpda_split_first_at_reading hdet
                (rfl : epsIter P₁ (q_r, s_r) 0 = some (q_r, s_r)) hrm hr hl with
              ⟨τ', c_d', ρ_rest, hst', hl', hrr, hlr⟩
            rcases hdet.step_eq_of_lbl hst' hstep_a (hl'.trans hlbla.symm) with ⟨_, rfl⟩
            exact ⟨ρ_rest, c_end, hrr, hlr, hf⟩
          · rintro ⟨ρ_rest, c_end, hrr, hlr, hf⟩
            exact ⟨τ_a :: ρ_rest, c_end, ⟨_, hstep_a, hrr⟩, by rw [runLabel_cons_some _ _ a hlbla, hlr], hf⟩
        rw [hP_red]
        cases hev : evalEpsPrefix P₁ hloop τ_a.dst (τ_a.op.toPush ++ s_r.tail) with
        | stays q_r' s_r' seenF' =>
            rcases (evalEpsPrefix_spec hloop τ_a.dst (τ_a.op.toPush ++ s_r.tail)).2
              q_r' s_r' seenF' hev with ⟨k, hk, hrm', _, hvis'⟩
            exact hread_bot_common τ_a.dst (τ_a.op.toPush ++ s_r.tail) k q_r' s_r' seenF' hk hrm' hvis'
        | pops q₂ visF' =>
            rcases (evalEpsPrefix_spec hloop τ_a.dst (τ_a.op.toPush ++ s_r.tail)).1
              q₂ visF' hev with ⟨j, hj, _, hvis'⟩
            rcases evalEpsBot_spec hloop q₂ with ⟨k₂, hk₂, hrm₂, hvis₂⟩
            have hadd : epsIter P₁ (τ_a.dst, τ_a.op.toPush ++ s_r.tail) (j + k₂) =
                some ((evalEpsBot P₁ hloop q₂).1, (evalEpsBot P₁ hloop q₂).2.1) := by
              rw [epsIter_add P₁ _ j k₂ hj]; exact hk₂
            have hb : (visF' || (evalEpsBot P₁ hloop q₂).2.2) = true ↔
                ∃ t, t ≤ j + k₂ ∧ ∃ c_t,
                  epsIter P₁ (τ_a.dst, τ_a.op.toPush ++ s_r.tail) t = some c_t ∧ P₁.final c_t.1 := by
              rw [Bool.or_eq_true, hvis', hvis₂]
              constructor
              · rintro (⟨t, ht, c_t, hct, hf⟩ | ⟨t, ht, c_t, hct, hf⟩)
                · exact ⟨t, Nat.le_trans ht (Nat.le_add_right _ _), c_t, hct, hf⟩
                · refine ⟨j + t, Nat.add_le_add_left ht j, c_t, ?_, hf⟩
                  rw [epsIter_add P₁ _ j t hj]; exact hct
              · rintro ⟨t, ht, c_t, hct, hf⟩
                by_cases hle : t ≤ j
                · exact Or.inl ⟨t, hle, c_t, hct, hf⟩
                · refine Or.inr ⟨t - j, by omega, c_t, ?_, hf⟩
                  have htj : j + (t - j) = t := by omega
                  rw [← epsIter_add P₁ _ j (t - j) hj, htj]
                  exact hct
            exact hread_bot_common τ_a.dst (τ_a.op.toPush ++ s_r.tail) (j + k₂)
              (evalEpsBot P₁ hloop q₂).1 (evalEpsBot P₁ hloop q₂).2.1
              (visF' || (evalEpsBot P₁ hloop q₂).2.2) hadd hrm₂ hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q_r seenF s_P hne hrm
        cases s_P with
        | nil => exact absurd rfl hne
        | cons X rest =>
            simp only [List.head?_cons] at hrm
            have heps : M.epsClose (.read q_r seenF)
                (toNormSymList (X :: rest) ++ [some none, none]) =
                (.read q_r seenF, some (some X) :: (toNormSymList rest ++ [some none, none])) := by
              simp [toNormSymList, JSDPDA.epsClose, M, normToJSDPDA]
            have hread : M.stepRead (.read q_r seenF) (some (some X)) a =
                some (normDirectReadOutcome P₁ hloop hcomp q_r X a) := by
              dsimp only [M, normToJSDPDA]
              exact ite_eq_left_iff.mpr (fun h => absurd hrm h)
            have hmem := M.cons_mem_langFrom_of_eq heps hread (w := u)
            have hcom := hread_common q_r [X] rest hrm (List.cons_ne_nil X [])
            simp only [List.head?_cons, List.tail_cons, List.append_nil, List.singleton_append] at hcom
            rw [hmem]
            have hmatch : u ∈ M.langFrom ((normDirectReadOutcome P₁ hloop hcomp q_r X a).1,
                  (normDirectReadOutcome P₁ hloop hcomp q_r X a).2 ++ (toNormSymList rest ++ [some none, none])) ↔
                (∃ ρ c_end, P₁.IsRunFrom (q_r, X :: rest) ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
              rw [← hcom]
              dsimp only [normDirectReadOutcome]
              cases evalEpsPrefix P₁ hloop (readStepResult P₁ hcomp q_r (some X) a).1
                  (readStepResult P₁ hcomp q_r (some X) a).2 <;>
                simp [toNormSymList, List.append_assoc]
            rw [hmatch]
            simp
      · intro q visF s_P
        induction s_P generalizing q visF with
        | nil =>
            rcases evalEpsBot_spec hloop q with ⟨k, hk, hrm, _⟩
            set res := evalEpsBot P₁ hloop q
            have heps : M.epsClose (.pop q visF) (toNormSymList [] ++ [some none, none]) =
                (.afterPop q none (visF || res.2.2), [none]) := by
              simp [toNormSymList, JSDPDA.epsClose, M, normToJSDPDA, res]
            have hread : M.stepRead (.afterPop q none (visF || res.2.2)) none a =
                some (normReadOutcome P₁ hloop hcomp res.1 res.2.1 a true none) := rfl
            have hmem := M.cons_mem_langFrom_of_eq heps hread (w := u)
            simp only [List.append_nil, Prod.mk.eta] at hmem
            rw [hmem, hread_bot res.1 res.2.1 hrm, ← g_eps_eq_cons hdet hk hrm]
            simp
        | cons X rest ih_s =>
            cases hev : evalEpsPrefix P₁ hloop q [X] with
            | pops q' visF' =>
                rcases (evalEpsPrefix_spec hloop q [X]).1 q' visF' hev with ⟨j, hj, hne, _⟩
                rcases g_epsIter_pops_lift hdet hj hne rest with ⟨hjl, _⟩
                have heps : M.epsClose (.pop q visF) (toNormSymList (X :: rest) ++ [some none, none]) =
                    M.epsClose (.pop q' (visF || visF')) (toNormSymList rest ++ [some none, none]) := by
                  simp [toNormSymList, JSDPDA.epsClose, hev, M, normToJSDPDA]
                have hcons1 := M.cons_mem_langFrom_iff (.pop q visF, toNormSymList (X :: rest) ++ [some none, none]) a u
                have hcons2 := M.cons_mem_langFrom_iff
                  (.pop q' (visF || visF'), toNormSymList rest ++ [some none, none]) a u
                rw [heps] at hcons1
                rw [hcons1, ← hcons2, ih_s q' (visF || visF')]
                simpa using (g_pops_split_cons hdet hjl).symm
            | stays q_r s_r visF' =>
                rcases (evalEpsPrefix_spec hloop q [X]).2 q_r s_r visF' hev with ⟨k, hk, hrm, hne, _⟩
                rcases g_epsIter_stays_lift hdet hk hrm hne rest with ⟨hkl, hrml, _⟩
                have hs_ne : s_r ≠ [] := hne k (le_refl k) (q_r, s_r) hk
                cases hrest : rest with
                | nil =>
                    subst hrest
                    have heps_st : M.epsClose (.pop q visF) (toNormSymList [X] ++ [some none, none]) =
                        (.afterPop q (some X) (visF || visF'), [some none, none]) := by
                      simp [toNormSymList, JSDPDA.epsClose, hev, M, normToJSDPDA]
                    have hread : M.stepRead (.afterPop q (some X) (visF || visF')) (some none) a =
                        some (normReadOutcome P₁ hloop hcomp q_r s_r a false (some none)) := by
                      dsimp only [M, normToJSDPDA]
                      simp only [Option.some_ne_none, ↓reduceIte, hev]
                    have hmem := M.cons_mem_langFrom_of_eq heps_st hread (w := u)
                    rw [hmem]
                    have hcom' := hread_common q_r s_r [] hrm hs_ne
                    have hmatch : u ∈ M.langFrom ((normReadOutcome P₁ hloop hcomp q_r s_r a false (some none)).1,
                          (normReadOutcome P₁ hloop hcomp q_r s_r a false (some none)).2 ++ [none]) ↔
                        (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ []) ρ c_end ∧
                          runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
                      rw [← hcom']
                      dsimp only [normReadOutcome]
                      cases evalEpsPrefix P₁ hloop (readStepResult P₁ hcomp q_r s_r.head? a).1
                          ((readStepResult P₁ hcomp q_r s_r.head? a).2 ++ s_r.tail) <;>
                        simp [toNormSymList]
                    rw [hmatch]
                    simpa using (g_eps_eq_cons hdet hkl hrml).symm
                | cons Y ys =>
                    subst hrest
                    have heps_st : M.epsClose (.pop q visF) (toNormSymList (X :: Y :: ys) ++ [some none, none]) =
                        (.afterPop q (some X) (visF || visF'),
                          some (some Y) :: (toNormSymList ys ++ [some none, none])) := by
                      simp [toNormSymList, JSDPDA.epsClose, hev, M, normToJSDPDA]
                    have hread : M.stepRead (.afterPop q (some X) (visF || visF')) (some (some Y)) a =
                        some (normReadOutcome P₁ hloop hcomp q_r s_r a false (some (some Y))) := by
                      dsimp only [M, normToJSDPDA]
                      simp only [Option.some_ne_none, ↓reduceIte, hev]
                    have hmem := M.cons_mem_langFrom_of_eq heps_st hread (w := u)
                    rw [hmem]
                    have hcom' := hread_common q_r s_r (Y :: ys) hrm hs_ne
                    have hmatch : u ∈ M.langFrom ((normReadOutcome P₁ hloop hcomp q_r s_r a false (some (some Y))).1,
                          (normReadOutcome P₁ hloop hcomp q_r s_r a false (some (some Y))).2 ++
                            (toNormSymList ys ++ [some none, none])) ↔
                        (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ (Y :: ys)) ρ c_end ∧
                          runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
                      rw [← hcom']
                      dsimp only [normReadOutcome]
                      cases evalEpsPrefix P₁ hloop (readStepResult P₁ hcomp q_r s_r.head? a).1
                          ((readStepResult P₁ hcomp q_r s_r.head? a).2 ++ s_r.tail) <;>
                        simp [toNormSymList, List.append_assoc]
                    rw [hmatch]
                    simpa [List.singleton_append] using (g_eps_eq_cons hdet hkl hrml).symm
      · intro q seenF
        rcases evalEpsBot_spec hloop q with ⟨k, hk, hrm, _⟩
        set res := evalEpsBot P₁ hloop q
        have heps : M.epsClose (.afterPop q none seenF) [none] = (.afterPop q none seenF, [none]) := rfl
        have hread : M.stepRead (.afterPop q none seenF) none a =
            some (normReadOutcome P₁ hloop hcomp res.1 res.2.1 a true none) := rfl
        have hmem := M.cons_mem_langFrom_of_eq heps hread (w := u)
        simp only [List.append_nil, Prod.mk.eta] at hmem
        rw [hmem, hread_bot res.1 res.2.1 hrm, ← g_eps_eq_cons hdet hk hrm]
        simp
      · intro q X seenF rest_P q_r s_r visF_X hev hs_ne
        rcases (evalEpsPrefix_spec hloop q [X]).2 q_r s_r visF_X hev with ⟨k, hk, hrm, _, _⟩
        cases hrest : rest_P with
        | nil =>
            have heps : M.epsClose (.afterPop q (some X) seenF) (toNormSymList [] ++ [some none, none]) =
                (.afterPop q (some X) seenF, [some none, none]) := by
              simp [toNormSymList, JSDPDA.epsClose, M, normToJSDPDA]
            have hread : M.stepRead (.afterPop q (some X) seenF) (some none) a =
                some (normReadOutcome P₁ hloop hcomp q_r s_r a false (some none)) := by
              dsimp only [M, normToJSDPDA]
              simp only [Option.some_ne_none, ↓reduceIte, hev]
            have hmem := M.cons_mem_langFrom_of_eq heps hread (w := u)
            rw [hmem]
            have hcom := hread_common q_r s_r [] hrm hs_ne
            have hmatch : u ∈ M.langFrom ((normReadOutcome P₁ hloop hcomp q_r s_r a false (some none)).1,
                  (normReadOutcome P₁ hloop hcomp q_r s_r a false (some none)).2 ++ [none]) ↔
                (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ []) ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
              rw [← hcom]
              dsimp only [normReadOutcome]
              cases evalEpsPrefix P₁ hloop (readStepResult P₁ hcomp q_r s_r.head? a).1
                  ((readStepResult P₁ hcomp q_r s_r.head? a).2 ++ s_r.tail) <;>
                simp [toNormSymList]
            rw [hmatch]
            simp
        | cons Y ys =>
            have heps : M.epsClose (.afterPop q (some X) seenF) (toNormSymList (Y :: ys) ++ [some none, none]) =
                (.afterPop q (some X) seenF, some (some Y) :: (toNormSymList ys ++ [some none, none])) := by
              simp [toNormSymList, JSDPDA.epsClose, M, normToJSDPDA]
            have hread : M.stepRead (.afterPop q (some X) seenF) (some (some Y)) a =
                some (normReadOutcome P₁ hloop hcomp q_r s_r a false (some (some Y))) := by
              dsimp only [M, normToJSDPDA]
              simp only [Option.some_ne_none, ↓reduceIte, hev]
            have hmem := M.cons_mem_langFrom_of_eq heps hread (w := u)
            rw [hmem]
            have hcom := hread_common q_r s_r (Y :: ys) hrm hs_ne
            have hmatch : u ∈ M.langFrom ((normReadOutcome P₁ hloop hcomp q_r s_r a false (some (some Y))).1,
                  (normReadOutcome P₁ hloop hcomp q_r s_r a false (some (some Y))).2 ++
                    (toNormSymList ys ++ [some none, none])) ↔
                (∃ ρ c_end, P₁.IsRunFrom (q_r, s_r ++ Y :: ys) ρ c_end ∧ runLabel ρ = a :: u ∧ P₁.final c_end.1) := by
              rw [← hcom]
              dsimp only [normReadOutcome]
              cases evalEpsPrefix P₁ hloop (readStepResult P₁ hcomp q_r s_r.head? a).1
                  ((readStepResult P₁ hcomp q_r s_r.head? a).2 ++ s_r.tail) <;>
                simp [toNormSymList, List.append_assoc]
            rw [hmatch]
            simp

/-- `normToJSDPDA P₁` accepts the exact same language as `P₁`. -/
theorem normToJSDPDA_accepts_iff {Q α Γ : Type} (P₁ : GJLZ24.PDA Q α Γ)
    (hdet : P₁.IsDeterministic)
    (hloop : ∀ c, ∃ k c_end, epsIter P₁ c k = some c_end ∧ P₁.IsReadingMode c_end.1 c_end.2.head?)
    (hcomp : ∀ q top, P₁.IsReadingMode q top → ∀ a,
      ∃ τ, P₁.trans τ ∧ τ.src = q ∧ τ.top = top ∧ τ.lbl = some a) (w : List α) :
    w ∈ (normToJSDPDA P₁ hdet hloop hcomp).lang ↔ P₁.Accepts w := by
  have hsim := (normToJSDPDA_sim P₁ hdet hloop hcomp w).2.2.1 P₁.qI (evalEpsBot P₁ hloop P₁.qI).2.2
  change w ∈ (normToJSDPDA P₁ hdet hloop hcomp).langFrom
      (.afterPop P₁.qI none (evalEpsBot P₁ hloop P₁.qI).2.2, [none]) ↔ P₁.Accepts w
  rcases evalEpsBot_spec hloop P₁.qI with ⟨k, hk, hrm, hvis⟩
  rw [hsim]
  constructor
  · rintro (⟨rfl, hseen⟩ | ⟨a, u, rfl, ρ, c_end, hr, hl, hf⟩)
    · rcases hvis.mp hseen with ⟨t, _, c_t, hct, hft⟩
      rcases isRunFrom_of_epsIter hdet hct with ⟨ρ, _, hr, hl⟩
      exact ⟨ρ, c_t, hr, hl, hft⟩
    · exact ⟨ρ, c_end, hr, hl, hf⟩
  · rintro ⟨ρ, c_end, hr, hl, hf⟩
    cases hw : w with
    | nil =>
        rw [hw] at hl
        exact Or.inl ⟨rfl, hvis.mpr ((g_accepts_nil_iff_epsIter hdet hk hrm).mp ⟨ρ, c_end, hr, hl, hf⟩)⟩
    | cons a u =>
        rw [hw] at hl
        exact Or.inr ⟨a, u, rfl, ρ, c_end, hr, hl, hf⟩

/-- Every `GJLZ24.IsDCFL L` admits a finite-state, finite-stack, totalized `ε`-popping `JSDPDA`
with permanent bottom invariant `none`. -/
theorem gjlz24_isDCFL_to_totalJSDPDA {α : Type} {L : List α → Prop} (hL : GJLZ24.IsDCFL L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (_ : DecidableEq Q) (_ : DecidableEq Γ)
      (M : JSDPDA Q α Γ), M.IsTotal ∧ M.BotInvariant M.initSym ∧ ∀ w, w ∈ M.lang ↔ L w := by
  rcases hL with ⟨Q, Γ, hFQ, hFG, hDQ, hDG, P, hdet, hacc⟩
  let P₁ := dpdaElimEpsLoops P
  have hdet₁ : P₁.IsDeterministic := dpdaElimEpsLoops_isDeterministic hdet
  have hloop₁ := dpdaElimEpsLoops_no_eps_loops hdet
  have hcomp₁ := dpdaElimEpsLoops_reading_complete P
  let M := normToJSDPDA P₁ hdet₁ hloop₁ hcomp₁
  refine ⟨NormState (LoopFreeState Q) Γ, NormSym Γ, inferInstance, inferInstance,
    inferInstance, inferInstance, M, normToJSDPDA_isTotal P₁ hdet₁ hloop₁ hcomp₁,
    normToJSDPDA_botInvariant P₁ hdet₁ hloop₁ hcomp₁, fun w => ?_⟩
  exact (normToJSDPDA_accepts_iff P₁ hdet₁ hloop₁ hcomp₁ w).trans
    ((dpdaElimEpsLoops_accepts hdet w).trans (hacc w))

/-- Multi-push deterministic PDA whose transitions may replace the top symbol (or bottom when empty)
with an arbitrary finite `List Γ`. Used as a shared compiler target for both `JSDPDA` and
`BinaryDCFL.PDA`. -/
structure MultiPushPDA (Q α Γ : Type) where
  -- Initial control state.
  start : Q
  -- Initial stack symbol pushed on startup.
  initSym : Γ
  -- Acceptance predicate on control states.
  accept : Q → Prop
  -- Epsilon transition, conditioned on optional top stack symbol (`none` = empty stack).
  stepEps : Q → Option Γ → Option (Q × List Γ)
  -- Symbol-reading transition, conditioned on top stack symbol and input letter.
  stepRead : Q → Γ → α → Option (Q × List Γ)
  -- Empty-stack epsilon transitions cannot push symbols.
  eps_bot_empty : ∀ q q' γ, stepEps q none = some (q', γ) → γ = []
  -- Determinism mutual exclusion between epsilon and reading steps on the same top symbol.
  det_mutex : ∀ q X a, (stepEps q (some X)).isSome → stepRead q X a = none

/-- Run relation for `MultiPushPDA` over configurations `(Q × List Γ)`. -/
inductive MPRun {Q α Γ : Type} (P : MultiPushPDA Q α Γ) :
    (Q × List Γ) → List α → (Q × List Γ) → Prop where
  -- Zero-step run remaining at configuration `c`.
  | refl (c : Q × List Γ) : MPRun P c [] c
  -- Epsilon transition on an empty stack (`stepEps q none = some (q', [])`).
  | epsBot {q q' : Q} {w : List α} {c' : Q × List Γ}
      (h : P.stepEps q none = some (q', [])) (hrest : MPRun P (q', []) w c') :
      MPRun P (q, []) w c'
  -- Epsilon transition popping top symbol `X` and pushing replacement list `γ`.
  | epsCons {q q' : Q} {X : Γ} {stk γ : List Γ} {w : List α} {c' : Q × List Γ}
      (h : P.stepEps q (some X) = some (q', γ)) (hrest : MPRun P (q', γ ++ stk) w c') :
      MPRun P (q, X :: stk) w c'
  -- Symbol-reading transition consuming `a`, popping `X`, and pushing `γ`.
  | read {q q' : Q} {X : Γ} {a : α} {stk γ : List Γ} {w : List α} {c' : Q × List Γ}
      (h : P.stepRead q X a = some (q', γ)) (hrest : MPRun P (q', γ ++ stk) w c') :
      MPRun P (q, X :: stk) (a :: w) c'

/-- Transitivity of `MPRun`. -/
theorem MPRun.trans {Q α Γ : Type} {P : MultiPushPDA Q α Γ} {c₁ c₂ c₃ : Q × List Γ}
    {u v : List α} (h₁ : MPRun P c₁ u c₂) (h₂ : MPRun P c₂ v c₃) : MPRun P c₁ (u ++ v) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | epsBot h _ ih => exact MPRun.epsBot h (ih h₂)
  | epsCons h _ ih => exact MPRun.epsCons h (ih h₂)
  | read h _ ih => exact MPRun.read h (ih h₂)

private abbrev MPEdge (Q α Γ : Type) := (Q × Γ) ⊕ (Q × Γ × α)

private def edgeOut {Q α Γ : Type} (P : MultiPushPDA Q α Γ) :
    MPEdge Q α Γ → Option (Q × List Γ)
  | Sum.inl (q, X) => P.stepEps q (some X)
  | Sum.inr (q, X, a) => P.stepRead q X a

private def edgeSrc {Q α Γ : Type} : MPEdge Q α Γ → Q × Γ × Option α
  | Sum.inl (q, X) => (q, X, none)
  | Sum.inr (q, X, a) => (q, X, some a)

private theorem edgeSrc_inj {Q α Γ : Type} {e₁ e₂ : MPEdge Q α Γ}
    (h : edgeSrc e₁ = edgeSrc e₂) : e₁ = e₂ := by
  cases e₁ with
  | inl x =>
      cases e₂ with
      | inl y => rcases x with ⟨q₁, X₁⟩; rcases y with ⟨q₂, X₂⟩; simp [edgeSrc] at h; simp [h]
      | inr y => simp [edgeSrc] at h
  | inr x =>
      cases e₂ with
      | inl y => simp [edgeSrc] at h
      | inr y => rcases x with ⟨q₁, X₁, a₁⟩; rcases y with ⟨q₂, X₂, a₂⟩; simp [edgeSrc] at h; simp [h]

private theorem MPRun.ofEdge {Q α Γ : Type} {P : MultiPushPDA Q α Γ}
    {e : MPEdge Q α Γ} {q' : Q} {γ stk : List Γ} {u : List α} {c' : Q × List Γ}
    (he : edgeOut P e = some (q', γ)) (hrest : MPRun P (q', γ ++ stk) u c') :
    MPRun P ((edgeSrc e).1, (edgeSrc e).2.1 :: stk)
      (match (edgeSrc e).2.2 with | none => u | some a => a :: u) c' := by
  rcases e with ⟨q, X⟩ | ⟨q, X, a⟩
  · exact MPRun.epsCons he hrest
  · exact MPRun.read he hrest

private def mpMaxLen {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) : ℕ :=
  Finset.univ.sup fun e : MPEdge Q α Γ =>
    match edgeOut P e with
    | none => 0
    | some (_, γ) => γ.length

private theorem length_le_mpMaxLen {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    {P : MultiPushPDA Q α Γ} {e : MPEdge Q α Γ} {q' : Q} {γ : List Γ}
    (h : edgeOut P e = some (q', γ)) : γ.length ≤ mpMaxLen P := by
  have hle := Finset.le_sup (f := fun e : MPEdge Q α Γ =>
      match edgeOut P e with | none => 0 | some (_, γ) => γ.length)
    (Finset.mem_univ e)
  simpa [mpMaxLen, h] using hle

private def edgeDst {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) (e : MPEdge Q α Γ) (q' : Q) (γ : List Γ) :
    Unit ⊕ Q ⊕ (MPEdge Q α Γ × Fin (mpMaxLen P + 1)) :=
  if h : 1 < mpMaxLen P + 1 ∧ 2 ≤ γ.length then Sum.inr (Sum.inr (e, ⟨1, h.1⟩))
  else Sum.inr (Sum.inl q')

private def edgeOp {Γ : Type} (d : Γ) : List Γ → StackOp Γ
  | [] => .pop
  | [Y] => .rep Y
  | γ => .rep (γ.reverse.getD 0 d)

private def pushDst {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) (e : MPEdge Q α Γ) (q' : Q) (γ : List Γ) (k : ℕ) :
    Unit ⊕ Q ⊕ (MPEdge Q α Γ × Fin (mpMaxLen P + 1)) :=
  if h : k + 1 < γ.length ∧ k + 1 < mpMaxLen P + 1 then Sum.inr (Sum.inr (e, ⟨k + 1, h.2⟩))
  else Sum.inr (Sum.inl q')

private inductive MPTrans {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) :
    PDATransition (Unit ⊕ Q ⊕ (MPEdge Q α Γ × Fin (mpMaxLen P + 1))) α Γ → Prop where
  | init : MPTrans P
      ⟨Sum.inl (), none, none, Sum.inr (Sum.inl P.start), .pushBot P.initSym⟩
  | epsBot {q q' : Q} (h : P.stepEps q none = some (q', [])) :
      MPTrans P ⟨Sum.inr (Sum.inl q), none, none, Sum.inr (Sum.inl q'), .keepBot⟩
  | edge {e : MPEdge Q α Γ} {q' : Q} {γ : List Γ} (h : edgeOut P e = some (q', γ)) :
      MPTrans P ⟨Sum.inr (Sum.inl (edgeSrc e).1), some (edgeSrc e).2.1, (edgeSrc e).2.2,
        edgeDst P e q' γ, edgeOp P.initSym γ⟩
  | push {e : MPEdge Q α Γ} {q' : Q} {γ : List Γ} (h : edgeOut P e = some (q', γ))
      (k : Fin (mpMaxLen P + 1)) (hk1 : 1 ≤ k.1) (hk2 : k.1 < γ.length) :
      MPTrans P ⟨Sum.inr (Sum.inr (e, k)), some (γ.reverse.getD (k.1 - 1) P.initSym), none,
        pushDst P e q' γ k.1, .push (γ.reverse.getD k.1 P.initSym) (γ.reverse.getD (k.1 - 1) P.initSym)⟩

private def mpToGJLZ24 {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) :
    GJLZ24.PDA (Unit ⊕ Q ⊕ (MPEdge Q α Γ × Fin (mpMaxLen P + 1))) α Γ where
  qI := Sum.inl ()
  trans := MPTrans P
  wf τ hτ := by
    cases hτ with
    | init | epsBot _ | push _ _ _ _ => simp [StackOp.compat]
    | @edge e q' γ _ =>
        cases γ with
        | nil => simp [edgeOp, StackOp.compat]
        | cons _ t => cases t <;> simp [edgeOp, StackOp.compat]
  final
    | Sum.inr (Sum.inl q) => P.accept q
    | _ => False

private theorem mpToGJLZ24_isDeterministic {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) : (mpToGJLZ24 P).IsDeterministic := by
  constructor
  · intro τ₁ τ₂ h₁ h₂ hsrc htop hlbl
    cases h₁ with
    | init => cases h₂ <;> simp at hsrc htop hlbl; rfl
    | epsBot ha =>
        cases h₂ with
        | epsBot hb =>
            simp only [Sum.inr.injEq, Sum.inl.injEq] at hsrc
            subst hsrc; rw [ha] at hb; cases hb; rfl
        | _ => simp at hsrc htop
    | edge ha =>
        cases h₂ with
        | edge hb =>
            simp only [Sum.inr.injEq, Sum.inl.injEq, Option.some.injEq] at hsrc htop
            cases edgeSrc_inj (Prod.ext hsrc (Prod.ext htop hlbl))
            rw [ha] at hb; cases hb; rfl
        | _ => simp at hsrc htop
    | push ha k₁ hk1₁ hk2₁ =>
        cases h₂ with
        | push hb k₂ hk1₂ hk2₂ =>
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hsrc
            rcases hsrc with ⟨rfl, rfl⟩; rw [ha] at hb; cases hb; rfl
        | _ => simp at hsrc
  · intro τ₁ τ₂ h₁ h₂ hsrc htop hlbl₁
    cases h₁ with
    | init => cases h₂ <;> simp at hsrc; rfl
    | epsBot _ => cases h₂ <;> simp at hsrc htop; rfl
    | push _ _ _ _ => cases h₂ <;> simp at hsrc; rfl
    | @edge e₁ _ _ ha =>
        cases h₂ with
        | @edge e₂ _ _ hb =>
            rcases e₁ with ⟨q₁, X₁⟩ | ⟨q₁, X₁, a₁⟩
            · rcases e₂ with ⟨q₂, X₂⟩ | ⟨q₂, X₂, a₂⟩
              · rfl
              · simp only [edgeSrc, Sum.inr.injEq, Sum.inl.injEq, Option.some.injEq] at hsrc htop
                rcases hsrc with rfl; rcases htop with rfl
                have hmut := P.det_mutex q₁ X₁ a₂ (by simp [edgeOut] at ha; simp [ha])
                simp [edgeOut, hmut] at hb
            · simp [edgeSrc] at hlbl₁
        | _ => simp at hsrc htop

private theorem list_take_succ_reverse_getD {Γ : Type} (r : List Γ) (d : Γ) (j : ℕ)
    (hj : j < r.length) :
    (r.take (j + 1)).reverse = r.getD j d :: (r.take j).reverse := by
  have h1 : r.take (j + 1) = r.take j ++ [r.getD j d] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp [List.getD, List.getElem?_eq_getElem hj]
  rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem mpPush_exists {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    {P : MultiPushPDA Q α Γ} {e : MPEdge Q α Γ} {q' : Q} {γ : List Γ}
    (h : edgeOut P e = some (q', γ)) (stk : List Γ) :
    ∀ n j, n = γ.length - j → 1 ≤ j → ∀ (hj : j < γ.length),
      ∃ ρ, (mpToGJLZ24 P).IsRunFrom
        (Sum.inr (Sum.inr (e, ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_succ_of_le (length_le_mpMaxLen h))⟩)),
          (γ.reverse.take j).reverse ++ stk)
        ρ (Sum.inr (Sum.inl q'), γ ++ stk) ∧ runLabel ρ = [] := by
  intro n
  induction n with
  | zero => intro j hn _ hj; omega
  | succ n ih =>
      intro j hn hj1 hj2
      have hml := length_le_mpMaxLen h
      have hj_ml : j < mpMaxLen P + 1 := by omega
      have hj_rev : j < γ.reverse.length := by simpa using hj2
      have hm1_rev : j - 1 < γ.reverse.length := by omega
      have htk1 := list_take_succ_reverse_getD γ.reverse P.initSym (j - 1) hm1_rev
      have hj_eq : j - 1 + 1 = j := by omega
      rw [hj_eq] at htk1
      have htk2 := list_take_succ_reverse_getD γ.reverse P.initSym j hj_rev
      have hnext_stack : [γ.reverse.getD j P.initSym, γ.reverse.getD (j - 1) P.initSym] ++
          ((γ.reverse.take (j - 1)).reverse ++ stk) =
          (γ.reverse.take (j + 1)).reverse ++ stk := by
        rw [htk2, htk1]; simp
      by_cases hnext : j + 1 < γ.length
      · have hnext_ml : j + 1 < mpMaxLen P + 1 := by omega
        rcases ih (j + 1) (by omega) (by omega) hnext with ⟨ρ', hr', hl'⟩
        have hdst : pushDst P e q' γ j = Sum.inr (Sum.inr (e, ⟨j + 1, hnext_ml⟩)) := by
          simp [pushDst, hnext, hnext_ml]
        refine ⟨⟨Sum.inr (Sum.inr (e, ⟨j, hj_ml⟩)), some (γ.reverse.getD (j - 1) P.initSym), none,
            pushDst P e q' γ j,
            .push (γ.reverse.getD j P.initSym) (γ.reverse.getD (j - 1) P.initSym)⟩ :: ρ',
          ⟨(Sum.inr (Sum.inr (e, ⟨j + 1, hnext_ml⟩)), (γ.reverse.take (j + 1)).reverse ++ stk),
            ⟨MPTrans.push h ⟨j, hj_ml⟩ hj1 hj2, rfl, ?_, ?_⟩, hr'⟩,
          by simp only [runLabel]; exact hl'⟩
        · rw [htk1]; rfl
        · rw [htk1, StackOp.toPush]
          exact Prod.ext hdst.symm (by simpa using hnext_stack.symm)
      · have hlast : j + 1 = γ.length := by omega
        have hdst : pushDst P e q' γ j = Sum.inr (Sum.inl q') := by simp [pushDst, hnext]
        refine ⟨[⟨Sum.inr (Sum.inr (e, ⟨j, hj_ml⟩)), some (γ.reverse.getD (j - 1) P.initSym), none,
            pushDst P e q' γ j,
            .push (γ.reverse.getD j P.initSym) (γ.reverse.getD (j - 1) P.initSym)⟩],
          ⟨(Sum.inr (Sum.inl q'), γ ++ stk),
            ⟨MPTrans.push h ⟨j, hj_ml⟩ hj1 hj2, rfl, ?_, ?_⟩, rfl⟩, by simp [runLabel]⟩
        · rw [htk1]; rfl
        · rw [htk1, StackOp.toPush]
          exact Prod.ext hdst.symm (by
            simpa [hlast, List.take_of_length_le, List.reverse_reverse] using hnext_stack.symm)

private theorem mpPush_factor {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    {P : MultiPushPDA Q α Γ} {e : MPEdge Q α Γ} {q' : Q} {γ : List Γ}
    (h : edgeOut P e = some (q', γ)) (stk : List Γ) :
    ∀ n j ρ c_end, n = γ.length - j → 1 ≤ j → ∀ (hj : j < γ.length),
      (mpToGJLZ24 P).IsRunFrom
        (Sum.inr (Sum.inr (e, ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_succ_of_le (length_le_mpMaxLen h))⟩)),
          (γ.reverse.take j).reverse ++ stk)
        ρ c_end →
      (mpToGJLZ24 P).final c_end.1 →
      ∃ ρ', (mpToGJLZ24 P).IsRunFrom (Sum.inr (Sum.inl q'), γ ++ stk) ρ' c_end ∧
        runLabel ρ' = runLabel ρ ∧ ρ'.length ≤ ρ.length := by
  intro n
  induction n with
  | zero => intro j _ _ _ _ hj; omega
  | succ n ih =>
      intro j ρ c_end hn hj1 hj2 hrun hf
      cases ρ with
      | nil => cases hrun; simp [mpToGJLZ24] at hf
      | cons τ ρ' =>
          rcases hrun with ⟨c₁, ⟨htr, hsrc, htop, hc1⟩, hrest⟩
          have hml := length_le_mpMaxLen h
          have hj_rev : j < γ.reverse.length := by simpa using hj2
          have hm1_rev : j - 1 < γ.reverse.length := by omega
          have htk1 := list_take_succ_reverse_getD γ.reverse P.initSym (j - 1) hm1_rev
          have hj_eq : j - 1 + 1 = j := by omega
          rw [hj_eq] at htk1
          have htk2 := list_take_succ_reverse_getD γ.reverse P.initSym j hj_rev
          have hnext_stack : [γ.reverse.getD j P.initSym, γ.reverse.getD (j - 1) P.initSym] ++
              ((γ.reverse.take (j - 1)).reverse ++ stk) =
              (γ.reverse.take (j + 1)).reverse ++ stk := by
            rw [htk2, htk1]; simp
          cases htr with
          | @push e₁ q₁' γ₁ hb k hk1 hk2 =>
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hsrc
              rcases hsrc with ⟨rfl, hk_eq⟩
              have hkval : k.1 = j := congrArg Fin.val hk_eq
              rw [h] at hb; cases hb
              by_cases hnext : j + 1 < γ.length
              · have hnext_ml : j + 1 < mpMaxLen P + 1 := by omega
                have hc1' : c₁ = (Sum.inr (Sum.inr (e₁, ⟨j + 1, hnext_ml⟩)),
                    (γ.reverse.take (j + 1)).reverse ++ stk) := by
                  rw [hc1, htk1, List.cons_append]
                  simp only [List.tail_cons, StackOp.toPush, Prod.mk.injEq, pushDst, hkval, hnext, hnext_ml,
                    and_self, ↓reduceDIte, true_and]
                  exact hnext_stack
                subst hc1'
                rcases ih (j + 1) ρ' c_end (by omega) (by omega) hnext hrest hf with
                  ⟨ρ'', hr'', hl'', hlen''⟩
                exact ⟨ρ'', hr'', by simp only [runLabel]; exact hl'', Nat.le_trans hlen'' (Nat.le_succ _)⟩
              · have hlast : j + 1 = γ.length := by omega
                have hc1' : c₁ = (Sum.inr (Sum.inl q'), γ ++ stk) := by
                  rw [hc1, htk1, List.cons_append]
                  simp only [List.tail_cons, StackOp.toPush, Prod.mk.injEq]
                  constructor
                  · simp [pushDst, hkval, hnext]
                  · rw [hkval, hnext_stack, hlast, List.take_of_length_le (by simp), List.reverse_reverse]
                subst hc1'
                exact ⟨ρ', hrest, by simp [runLabel], Nat.le_succ _⟩
          | _ => simp at hsrc

private theorem mpEdge_bwd {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    {P : MultiPushPDA Q α Γ} (e : MPEdge Q α Γ) {q' : Q} {γ stk : List Γ} {c_end ρ'}
    (he : edgeOut P e = some (q', γ))
    (hr' : (mpToGJLZ24 P).IsRunFrom (Sum.inr (Sum.inl q'), γ ++ stk) ρ' c_end) :
    ∃ ρ, (mpToGJLZ24 P).IsRunFrom
        (Sum.inr (Sum.inl (edgeSrc e).1), (edgeSrc e).2.1 :: stk) ρ c_end ∧
      runLabel ρ = match (edgeSrc e).2.2 with
        | none => runLabel ρ'
        | some a => a :: runLabel ρ' := by
  let τ : PDATransition (Unit ⊕ Q ⊕ (MPEdge Q α Γ × Fin (mpMaxLen P + 1))) α Γ :=
    ⟨Sum.inr (Sum.inl (edgeSrc e).1), some (edgeSrc e).2.1, (edgeSrc e).2.2,
      edgeDst P e q' γ, edgeOp P.initSym γ⟩
  cases hγ : γ with
  | nil =>
      rw [hγ] at he hr'
      exact ⟨⟨Sum.inr (Sum.inl (edgeSrc e).1), some (edgeSrc e).2.1, (edgeSrc e).2.2,
          edgeDst P e q' [], edgeOp P.initSym []⟩ :: ρ',
        ⟨(Sum.inr (Sum.inl q'), stk), ⟨MPTrans.edge he, rfl, rfl, by
          simp [edgeDst, edgeOp, StackOp.toPush]⟩, hr'⟩,
        by cases e <;> simp [edgeSrc, runLabel]⟩
  | cons y₁ ys =>
      cases hys : ys with
      | nil =>
          rw [hγ, hys] at he hr'
          exact ⟨⟨Sum.inr (Sum.inl (edgeSrc e).1), some (edgeSrc e).2.1, (edgeSrc e).2.2,
              edgeDst P e q' [y₁], edgeOp P.initSym [y₁]⟩ :: ρ',
            ⟨(Sum.inr (Sum.inl q'), y₁ :: stk), ⟨MPTrans.edge he, rfl, rfl, by
              simp [edgeDst, edgeOp, StackOp.toPush]⟩, hr'⟩,
            by cases e <;> simp [edgeSrc, runLabel]⟩
      | cons y₂ ys' =>
          have hle : 2 ≤ γ.length := by rw [hγ, hys]; simp
          have h1lt : 1 < mpMaxLen P + 1 :=
            Nat.lt_of_lt_of_le (by omega) (Nat.le_succ_of_le (length_le_mpMaxLen he))
          rcases mpPush_exists he stk (γ.length - 1) 1 rfl (le_refl 1) hle with ⟨ρ_p, hr_p, hl_p⟩
          have h1rev : 0 < γ.reverse.length := by simp; omega
          have htk1 : (γ.reverse.take 1).reverse = [γ.reverse.getD 0 P.initSym] := by
            simpa using list_take_succ_reverse_getD γ.reverse P.initSym 0 h1rev
          have hdst : edgeDst P e q' γ = Sum.inr (Sum.inr (e, ⟨1, h1lt⟩)) := by
            simp [edgeDst, h1lt, hle]
          have hop : edgeOp P.initSym γ = .rep (γ.reverse.getD 0 P.initSym) := by
            rw [hγ, hys]; rfl
          have hstep : (mpToGJLZ24 P).step
              (Sum.inr (Sum.inl (edgeSrc e).1), (edgeSrc e).2.1 :: stk) τ
              (Sum.inr (Sum.inr (e, ⟨1, h1lt⟩)), (γ.reverse.take 1).reverse ++ stk) := by
            refine ⟨MPTrans.edge he, rfl, rfl, ?_⟩
            simp [τ, hdst, hop, StackOp.toPush, htk1]
          refine ⟨τ :: (ρ_p ++ ρ'),
            ⟨_, hstep, ((mpToGJLZ24 P).isRunFrom_append _ _ _ _).mpr ⟨_, hr_p, hr'⟩⟩, ?_⟩
          have hlab_p : runLabel (ρ_p ++ ρ') = runLabel ρ' := by
            simp only [runLabel, List.filterMap_append]
            have hnil : List.filterMap PDATransition.lbl ρ_p = [] := hl_p
            rw [hnil, List.nil_append]
          cases e with
          | inl _ => simp only [τ, edgeSrc, runLabel]; exact hlab_p
          | inr _ => simp only [τ, edgeSrc, runLabel]; exact congrArg (_ :: ·) hlab_p

private theorem mpToGJLZ24_accepts_iff {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) (w : List α) :
    (mpToGJLZ24 P).Accepts w ↔ ∃ c_end, MPRun P (P.start, [P.initSym]) w c_end ∧ P.accept c_end.1 := by
  have hfwd : ∀ (ρ : List (PDATransition _ α Γ)) (q : Q) (stk : List Γ) (c_end),
      (mpToGJLZ24 P).IsRunFrom (Sum.inr (Sum.inl q), stk) ρ c_end →
      (mpToGJLZ24 P).final c_end.1 →
      ∃ c', MPRun P (q, stk) (runLabel ρ) c' ∧ P.accept c'.1 := by
    intro ρ
    induction hlen : ρ.length using Nat.strong_induction_on generalizing ρ with
    | h n ih =>
        intro q stk c_end hrun hf
        cases ρ with
        | nil =>
            cases hrun
            exact ⟨(q, stk), MPRun.refl _, hf⟩
        | cons τ ρ' =>
            rcases hrun with ⟨c₁, ⟨htr, hsrc, htop, hc1⟩, hrest⟩
            cases htr with
            | @epsBot q₀ q' ha =>
                simp only [Sum.inr.injEq, Sum.inl.injEq] at hsrc
                subst hsrc
                have hstk : stk = [] := by cases stk with | nil => rfl | cons _ _ => simp at htop
                subst hstk
                have hc1' : c₁ = (Sum.inr (Sum.inl q'), []) := by rw [hc1]; rfl
                subst hc1'
                rcases ih ρ'.length (by rw [← hlen]; simp) ρ' rfl q' [] c_end hrest hf with
                  ⟨c', hr', hf'⟩
                exact ⟨c', MPRun.epsBot ha hr', hf'⟩
            | @edge e q' γ ha =>
                simp only [Sum.inr.injEq, Sum.inl.injEq] at hsrc
                rcases stk with _ | ⟨X, tail⟩
                · simp at htop
                · simp only [List.head?_cons, Option.some.injEq] at htop
                  have hsrc_q : (edgeSrc e).1 = q := hsrc
                  have hsrc_X : (edgeSrc e).2.1 = X := htop
                  cases hγ : γ with
                  | nil =>
                      have hc1' : c₁ = (Sum.inr (Sum.inl q'), tail) := by
                        rw [hc1, hγ]; simp [edgeDst, edgeOp, StackOp.toPush]
                      subst hc1'
                      rcases ih ρ'.length (by rw [← hlen]; simp) ρ' rfl q' tail c_end hrest hf with
                        ⟨c', hr', hf'⟩
                      have hrun' := MPRun.ofEdge (stk := tail) ha (by simpa [hγ] using hr')
                      rw [hsrc_q, hsrc_X] at hrun'
                      exact ⟨c', hrun', by simpa [runLabel] using hf'⟩
                  | cons y₁ ys =>
                      cases hys : ys with
                      | nil =>
                          have hc1' : c₁ = (Sum.inr (Sum.inl q'), y₁ :: tail) := by
                            rw [hc1, hγ, hys]; simp [edgeDst, edgeOp, StackOp.toPush]
                          subst hc1'
                          rcases ih ρ'.length (by rw [← hlen]; simp) ρ' rfl q' (y₁ :: tail)
                            c_end hrest hf with ⟨c', hr', hf'⟩
                          have hrun' := MPRun.ofEdge (stk := tail) ha (by simpa [hγ, hys] using hr')
                          rw [hsrc_q, hsrc_X] at hrun'
                          exact ⟨c', hrun', by simpa [runLabel] using hf'⟩
                      | cons y₂ ys' =>
                          have hle : 2 ≤ γ.length := by rw [hγ, hys]; simp
                          have h1lt : 1 < mpMaxLen P + 1 :=
                            Nat.lt_of_lt_of_le (by omega) (Nat.le_succ_of_le (length_le_mpMaxLen ha))
                          have h1rev : 0 < γ.reverse.length := by simp; omega
                          have htk1 : (γ.reverse.take 1).reverse = [γ.reverse.getD 0 P.initSym] := by
                            simpa using list_take_succ_reverse_getD γ.reverse P.initSym 0 h1rev
                          have hdst : edgeDst P e q' γ = Sum.inr (Sum.inr (e, ⟨1, h1lt⟩)) := by
                            simp [edgeDst, h1lt, hle]
                          have hop : edgeOp P.initSym γ = .rep (γ.reverse.getD 0 P.initSym) := by
                            rw [hγ, hys]; rfl
                          have hc1' : c₁ = (Sum.inr (Sum.inr (e, ⟨1, h1lt⟩)),
                              (γ.reverse.take 1).reverse ++ tail) := by
                            rw [hc1, hdst, hop]; simp [StackOp.toPush, htk1]
                          subst hc1'
                          rcases mpPush_factor ha tail (γ.length - 1) 1 ρ' c_end rfl (le_refl 1) hle hrest hf with
                            ⟨ρ'', hr'', hl'', hlen''⟩
                          rcases ih ρ''.length (by rw [← hlen]; simp; omega) ρ'' rfl q' (γ ++ tail)
                            c_end hr'' hf with ⟨c', hr', hf'⟩
                          have hrun' := MPRun.ofEdge (stk := tail) ha hr'
                          rw [hsrc_q, hsrc_X] at hrun'
                          have hlbl_eq : runLabel (⟨Sum.inr (Sum.inl (edgeSrc e).1), some (edgeSrc e).2.1,
                              (edgeSrc e).2.2, edgeDst P e q' (y₁ :: y₂ :: ys'),
                              edgeOp P.initSym (y₁ :: y₂ :: ys')⟩ :: ρ') =
                              match (edgeSrc e).2.2 with | none => runLabel ρ'' | some a => a :: runLabel ρ'' := by
                            cases e with
                            | inl _ => simp only [edgeSrc, runLabel]; exact hl''.symm
                            | inr _ =>
                                simp only [edgeSrc, runLabel]
                                exact congrArg (_ :: ·) hl''.symm
                          exact ⟨c', by rw [hlbl_eq]; exact hrun', hf'⟩
            | _ => simp at hsrc
  have hbwd : ∀ {c₁ c₂ : Q × List Γ} {u : List α}, MPRun P c₁ u c₂ → P.accept c₂.1 →
      ∃ ρ c_end, (mpToGJLZ24 P).IsRunFrom (Sum.inr (Sum.inl c₁.1), c₁.2) ρ c_end ∧
        runLabel ρ = u ∧ (mpToGJLZ24 P).final c_end.1 := by
    intro c₁ c₂ u hrun hf
    induction hrun with
    | refl c => exact ⟨[], (Sum.inr (Sum.inl c.1), c.2), rfl, rfl, hf⟩
    | @epsBot q q' u' c' h _ ih =>
        rcases ih hf with ⟨ρ', c_end, hr', hl', hf'⟩
        exact ⟨⟨Sum.inr (Sum.inl q), none, none, Sum.inr (Sum.inl q'), .keepBot⟩ :: ρ', c_end,
          ⟨(Sum.inr (Sum.inl q'), []), ⟨MPTrans.epsBot h, rfl, rfl, rfl⟩, hr'⟩,
          by simp only [runLabel]; exact hl', hf'⟩
    | @epsCons q q' X stk γ u' c' h _ ih =>
        rcases ih hf with ⟨ρ', c_end, hr', hl', hf'⟩
        rcases mpEdge_bwd (Sum.inl (q, X)) h hr' with ⟨ρ, hr, hl⟩
        exact ⟨ρ, c_end, hr, by simpa [edgeSrc, hl'] using hl, hf'⟩
    | @read q q' X a stk γ u' c' h _ ih =>
        rcases ih hf with ⟨ρ', c_end, hr', hl', hf'⟩
        rcases mpEdge_bwd (Sum.inr (q, X, a)) h hr' with ⟨ρ, hr, hl⟩
        exact ⟨ρ, c_end, hr, by simpa [edgeSrc, hl'] using hl, hf'⟩
  constructor
  · rintro ⟨ρ, c_end, hrun, hlbl, hf⟩
    cases ρ with
    | nil => cases hrun; simp [mpToGJLZ24, PDA.initConfig] at hf
    | cons τ ρ' =>
        rcases hrun with ⟨c₁, ⟨htr, hsrc, htop, hc1⟩, hrest⟩
        cases htr with
        | init =>
            have hc1' : c₁ = (Sum.inr (Sum.inl P.start), [P.initSym]) := by rw [hc1]; rfl
            subst hc1'
            rcases hfwd ρ' P.start [P.initSym] c_end hrest hf with ⟨c', hr', hf'⟩
            have hlbl' : runLabel ρ' = w := by simpa [runLabel] using hlbl
            rw [hlbl'] at hr'
            exact ⟨c', hr', hf'⟩
        | _ => simp [mpToGJLZ24, PDA.initConfig] at hsrc
  · rintro ⟨c_end, hr, hf⟩
    rcases hbwd hr hf with ⟨ρ, c', hr', hl', hf'⟩
    exact ⟨⟨Sum.inl (), none, none, Sum.inr (Sum.inl P.start), .pushBot P.initSym⟩ :: ρ, c',
      ⟨(Sum.inr (Sum.inl P.start), [P.initSym]), ⟨MPTrans.init, rfl, rfl, rfl⟩, hr'⟩,
      by simp only [runLabel]; exact hl', hf'⟩

/-- Any `MultiPushPDA` over finite types accepts a `GJLZ24.IsDCFL` language. -/
theorem MultiPushPDA.toGJLZ24IsDCFL {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : MultiPushPDA Q α Γ) :
    GJLZ24.IsDCFL (fun w => ∃ c_end, MPRun P (P.start, [P.initSym]) w c_end ∧ P.accept c_end.1) := by
  let _ := Classical.typeDecidableEq Q
  let _ := Classical.typeDecidableEq Γ
  let _ := Classical.typeDecidableEq (MPEdge Q α Γ × Fin (mpMaxLen P + 1))
  refine ⟨Unit ⊕ Q ⊕ (MPEdge Q α Γ × Fin (mpMaxLen P + 1)), Γ, inferInstance, inferInstance,
    inferInstance, inferInstance, mpToGJLZ24 P, mpToGJLZ24_isDeterministic P,
    fun w => mpToGJLZ24_accepts_iff P w⟩

/-- Compiles any finite-state, finite-stack `JSDPDA` into a `GJLZ24.PDA` witness for `GJLZ24.IsDCFL`. -/
theorem JSDPDA.toGJLZ24IsDCFL {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    [DecidableEq Q] [DecidableEq Γ] (M : JSDPDA Q α Γ) :
    GJLZ24.IsDCFL (fun w => w ∈ M.lang) := by
  let P : MultiPushPDA Q α Γ :=
    { start := M.start
      initSym := M.initSym
      accept := M.accept
      stepEps := fun q top => match top with | none => none | some X => (M.stepEps q X).map (·, [])
      stepRead := M.stepRead
      eps_bot_empty := fun _ _ _ h => by cases h
      det_mutex := fun q X a hs => M.det_mutex q X a (by
        simp only at hs
        cases h : M.stepEps q X with
        | none => simp [h] at hs
        | some q' => simp) }
  have heqv : ∀ c₁ c₂ w, MPRun P c₁ w c₂ ↔ M.JSRun c₁ w c₂ := by
    intro c₁ c₂ w
    constructor
    · intro h
      induction h with
      | refl _ => exact JSDPDA.JSRun.refl _
      | epsBot h _ => cases h
      | @epsCons q q' X stk γ w' c' h _ ih =>
          simp only [P] at h
          cases he : M.stepEps q X with
          | none => simp [he] at h
          | some r => simp [he] at h; rcases h with ⟨rfl, rfl⟩; exact JSDPDA.JSRun.eps he ih
      | read h _ ih => exact JSDPDA.JSRun.read h ih
    · intro h
      induction h with
      | refl _ => exact MPRun.refl _
      | @eps p q X stk w' c' h _ ih =>
          exact MPRun.epsCons (show P.stepEps p (some X) = some (q, []) by simp [P, h]) ih
      | read h _ ih => exact MPRun.read h ih
  rcases P.toGJLZ24IsDCFL with ⟨Q', Γ', hQ, hG, hdQ, hdG, P', hdet, hacc⟩
  refine ⟨Q', Γ', hQ, hG, hdQ, hdG, P', hdet, fun w => ?_⟩
  rw [hacc w]
  exact exists_congr fun c_end => and_congr_left fun _ => heqv _ _ _

end DPDAIntegration

/-!
## 3. Mealy Truth-Table Reductions (`≤_tt^A`), Totalization, and `Lemma 2`
-/

section MealyTruthTableReductions

/-- Partial deterministic Mealy transducer with bounded oracle lookahead queries and per-state
Boolean truth tables (`Corollary 3`'s `3`-state witness). -/
structure PartialMealyTTReducer (S α β : Type) (k : ℕ) where
  -- Initial transducer state.
  start : S
  -- Partial transition function returning `none` when crashing on an invalid input symbol.
  step : S → α → Option S
  -- Output word emitted along each defined transition.
  out : S → α → List β
  -- Fixed finite family of `k` oracle query suffixes indexed by final state.
  queries : S → Fin k → List β
  -- Boolean truth table combining oracle answers at the final state.
  truthTable : S → (Fin k → Bool) → Bool

/-- Executes a `PartialMealyTTReducer` from state `s` on `w`, returning the final state and
concatenated emitted output word if no crash occurs. -/
def PartialMealyTTReducer.runOut {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) : S → List α → Option (S × List β)
  | s, [] => some (s, [])
  | s, a :: w =>
      match R.step s a with
      | none => none
      | some s' =>
          match R.runOut s' w with
          | none => none
          | some (s'', y) => some (s'', R.out s a ++ y)

/-- Concatenation law for `PartialMealyTTReducer.runOut`. -/
theorem PartialMealyTTReducer.runOut_append {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) (s : S) (u v : List α) :
    R.runOut s (u ++ v) =
      match R.runOut s u with
      | none => none
      | some (s₁, y₁) =>
          match R.runOut s₁ v with
          | none => none
          | some (s₂, y₂) => some (s₂, y₁ ++ y₂) := by
  induction u generalizing s with
  | nil =>
      simp only [List.nil_append, PartialMealyTTReducer.runOut]
      cases R.runOut s v <;> rfl
  | cons a u ih =>
      simp only [List.cons_append, PartialMealyTTReducer.runOut]
      cases hs : R.step s a with
      | none => rfl
      | some s' =>
          dsimp only
          rw [ih s']
          cases hr : R.runOut s' u with
          | none => rfl
          | some r₁ =>
              dsimp only
              cases hr₂ : R.runOut r₁.1 v with
              | none => rfl
              | some r₂ => simp [List.append_assoc]

/-- Acceptance of input `w` by a partial Mealy truth-table reducer with oracle language `B`. -/
def PartialMealyTTReducer.AcceptsVia {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) (B : Language β) (w : List α) : Prop :=
  ∃ s' y, R.runOut R.start w = some (s', y) ∧
    R.truthTable s' (fun i => propBool (B (y ++ R.queries s' i))) = true

/-- Partial Mealy truth-table reducibility (`A ≤_{tt,part}^A B`). -/
def PartialMealyTTReduces {α β : Type} (A : Language α) (B : Language β) : Prop :=
  ∃ (S : Type) (k : ℕ) (_ : Fintype S) (_ : DecidableEq S)
      (R : PartialMealyTTReducer S α β k),
    ∀ w, A w ↔ R.AcceptsVia B w

/-- Total deterministic Mealy truth-table transducer wrapping `Moore56SequentialMachineCore.MealyMach`
(`Corollary 3`'s `4`-state totalized witness and `Lemma 2` composition target). -/
structure TotalMealyTTReducer (S α β : Type) (k : ℕ) where
  -- Underlying total Mealy machine from `PNP.Moore56SequentialMachineCore`.
  mach : MealyMach S α (List β)
  -- Initial state.
  start : S
  -- Fixed finite family of `k` oracle query suffixes indexed by final state.
  queries : S → Fin k → List β
  -- Boolean truth table combining oracle answers at the final state.
  truthTable : S → (Fin k → Bool) → Bool

/-- Acceptance of input `w` by a total Mealy truth-table reducer with oracle language `B`. -/
def TotalMealyTTReducer.AcceptsVia {S α β : Type} {k : ℕ}
    (R : TotalMealyTTReducer S α β k) (B : Language β) (w : List α) : Prop :=
  let s' := R.mach.run R.start w
  let y := (R.mach.outTrace R.start w).flatten
  R.truthTable s' (fun i => propBool (B (y ++ R.queries s' i))) = true

/-- Total Mealy truth-table reducibility (`A ≤_tt^A B`, Jančar–Šíma `2021`). -/
def MealyTTReduces {α β : Type} (A : Language α) (B : Language β) : Prop :=
  ∃ (S : Type) (k : ℕ) (_ : Fintype S) (_ : DecidableEq S)
      (R : TotalMealyTTReducer S α β k),
    ∀ w, A w ↔ R.AcceptsVia B w

/-- Totalizes a `PartialMealyTTReducer S` into a `TotalMealyTTReducer (Option S)` by routing
crashed transitions to a rejecting sink `none`. -/
def PartialMealyTTReducer.toTotal {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) : TotalMealyTTReducer (Option S) α β k where
  mach :=
    { step := fun s a => match s with | none => none | some q => R.step q a
      out := fun s a => match s with
        | none => []
        | some q => match R.step q a with | none => [] | some _ => R.out q a }
  start := some R.start
  queries := fun s i => match s with | none => [] | some q => R.queries q i
  truthTable := fun s f => match s with | none => false | some q => R.truthTable q f

private theorem partialToTotal_run_none {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) (w : List α) :
    R.toTotal.mach.run none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [MealyMach.run, PartialMealyTTReducer.toTotal] using ih

private theorem partialToTotal_run_some {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) (s : S) (w : List α) :
    (R.runOut s w = none → R.toTotal.mach.run (some s) w = none) ∧
      (∀ s' y, R.runOut s w = some (s', y) →
        R.toTotal.mach.run (some s) w = some s' ∧
        (R.toTotal.mach.outTrace (some s) w).flatten = y) := by
  induction w generalizing s with
  | nil =>
      refine ⟨fun h => by simp [PartialMealyTTReducer.runOut] at h, fun s' y h => ?_⟩
      simp [PartialMealyTTReducer.runOut] at h
      rcases h with ⟨rfl, rfl⟩
      simp [MealyMach.run, MealyMach.outTrace]
  | cons a w ih =>
      constructor
      · intro h
        simp only [PartialMealyTTReducer.runOut] at h
        cases hs : R.step s a with
        | none =>
            simp only [MealyMach.run, PartialMealyTTReducer.toTotal, hs]
            exact partialToTotal_run_none R w
        | some q =>
            simp only [hs] at h
            cases hr : R.runOut q w with
            | none =>
                simpa [MealyMach.run, PartialMealyTTReducer.toTotal, hs] using (ih q).1 hr
            | some r => simp [hr] at h
      · intro s' y h
        simp only [PartialMealyTTReducer.runOut] at h
        cases hs : R.step s a with
        | none => simp [hs] at h
        | some q =>
            simp only [hs] at h
            cases hr : R.runOut q w with
            | none => simp [hr] at h
            | some r =>
                simp only [hr] at h
                cases h
                rcases (ih q).2 r.1 r.2 hr with ⟨hrun, hout⟩
                have hstep : R.toTotal.mach.step (some s) a = some q := by
                  simp [PartialMealyTTReducer.toTotal, hs]
                have hout1 : R.toTotal.mach.out (some s) a = R.out s a := by
                  simp [PartialMealyTTReducer.toTotal, hs]
                rw [MealyMach.run, MealyMach.outTrace, List.flatten_cons, hstep, hout1, hrun, hout]
                exact ⟨rfl, rfl⟩

/-- Totalizing a partial Mealy truth-table reducer preserves exact language acceptance. -/
theorem PartialMealyTTReducer.toTotal_acceptsVia_iff {S α β : Type} {k : ℕ}
    (R : PartialMealyTTReducer S α β k) (B : Language β) (w : List α) :
    R.toTotal.AcceptsVia B w ↔ R.AcceptsVia B w := by
  unfold TotalMealyTTReducer.AcceptsVia PartialMealyTTReducer.AcceptsVia
  cases hr : R.runOut R.start w with
  | none =>
      have hnone := (partialToTotal_run_some R R.start w).1 hr
      change R.toTotal.truthTable (R.toTotal.mach.run (some R.start) w) _ = true ↔ _
      rw [hnone]
      simp [PartialMealyTTReducer.toTotal]
  | some r =>
      rcases (partialToTotal_run_some R R.start w).2 r.1 r.2 hr with ⟨hrun, hout⟩
      change R.toTotal.truthTable (R.toTotal.mach.run (some R.start) w)
        (fun i => propBool (B ((R.toTotal.mach.outTrace (some R.start) w).flatten ++
          R.toTotal.queries (R.toTotal.mach.run (some R.start) w) i))) = true ↔ _
      rw [hrun, hout]
      simp only [PartialMealyTTReducer.toTotal]
      constructor
      · intro ht; exact ⟨r.1, r.2, rfl, ht⟩
      · rintro ⟨s', y', h', ht⟩; cases h'; exact ht

/-- Partial and total Mealy truth-table reducibilities coincide. -/
theorem partialMealyTTReduces_iff_mealyTTReduces {α β : Type}
    (A : Language α) (B : Language β) :
    PartialMealyTTReduces A B ↔ MealyTTReduces A B := by
  constructor
  · rintro ⟨S, k, hFS, hDS, R, hR⟩
    exact ⟨Option S, k, inferInstance, inferInstance, R.toTotal, fun w =>
      (hR w).trans (R.toTotal_acceptsVia_iff B w).symm⟩
  · rintro ⟨S, k, hFS, hDS, R, hR⟩
    let Rp : PartialMealyTTReducer S α β k :=
      { start := R.start
        step := fun s a => some (R.mach.step s a)
        out := R.mach.out
        queries := R.queries
        truthTable := R.truthTable }
    have hrun : ∀ s w, Rp.runOut s w = some (R.mach.run s w, (R.mach.outTrace s w).flatten) := by
      intro s w
      induction w generalizing s with
      | nil => simp [PartialMealyTTReducer.runOut, MealyMach.run, MealyMach.outTrace]
      | cons a w ih =>
          simp [Rp, PartialMealyTTReducer.runOut, MealyMach.run, MealyMach.outTrace,
            ih (R.mach.step s a)]
    refine ⟨S, k, hFS, hDS, Rp, fun w => (hR w).trans ?_⟩
    unfold TotalMealyTTReducer.AcceptsVia PartialMealyTTReducer.AcceptsVia
    simp only [hrun]
    constructor
    · intro ht; exact ⟨_, _, rfl, ht⟩
    · rintro ⟨s', y', h', ht⟩; cases h'; exact ht

/-- Identity total Mealy truth-table reducer witnessing reflexivity (`Lemma 2`). -/
def TotalMealyTTReducer.id (α : Type) : TotalMealyTTReducer Unit α α 1 where
  mach := { step := fun _ _ => (), out := fun _ a => [a] }
  start := ()
  queries := fun _ _ => []
  truthTable := fun _ f => f 0

private theorem id_outTrace_flatten {α : Type} (w : List α) :
    ((TotalMealyTTReducer.id α).mach.outTrace () w).flatten = w := by
  induction w with
  | nil => simp [MealyMach.outTrace]
  | cons a w ih =>
      rw [MealyMach.outTrace, List.flatten_cons]
      have hout : (TotalMealyTTReducer.id α).mach.out () a = [a] := rfl
      have hstep : (TotalMealyTTReducer.id α).mach.step () a = () := rfl
      rw [hout, hstep, ih]
      rfl

/-- `Lemma 2` (reflexivity): `A ≤_tt^A A` for every language `A`. -/
theorem mealyTTReduces_refl {α : Type} (A : Language α) : MealyTTReduces A A := by
  refine ⟨Unit, 1, inferInstance, inferInstance, TotalMealyTTReducer.id α, fun w => ?_⟩
  change A w ↔ (TotalMealyTTReducer.id α).truthTable ()
    (fun i => propBool (A (((TotalMealyTTReducer.id α).mach.outTrace () w).flatten ++
      (TotalMealyTTReducer.id α).queries () i))) = true
  rw [id_outTrace_flatten]
  simp [TotalMealyTTReducer.id, propBool_eq_true]

/-- Sequential composition of two total Mealy truth-table reducers (`Lemma 2`). -/
def TotalMealyTTReducer.comp {S₁ S₂ α β γ : Type} {k₁ k₂ : ℕ}
    (R₁ : TotalMealyTTReducer S₁ α β k₁)
    (R₂ : TotalMealyTTReducer S₂ β γ k₂) :
    TotalMealyTTReducer (S₁ × S₂) α γ (k₁ * k₂) where
  mach :=
    { step := fun s a => (R₁.mach.step s.1 a, R₂.mach.run s.2 (R₁.mach.out s.1 a))
      out := fun s a => (R₂.mach.outTrace s.2 (R₁.mach.out s.1 a)).flatten }
  start := (R₁.start, R₂.start)
  queries := fun s idx =>
    let ij := finProdFinEquiv.symm idx
    (R₂.mach.outTrace s.2 (R₁.queries s.1 ij.1)).flatten ++
      R₂.queries (R₂.mach.run s.2 (R₁.queries s.1 ij.1)) ij.2
  truthTable := fun s g =>
    R₁.truthTable s.1 fun i =>
      R₂.truthTable (R₂.mach.run s.2 (R₁.queries s.1 i)) fun j => g (finProdFinEquiv (i, j))

private theorem comp_run_out {S₁ S₂ α β γ : Type} {k₁ k₂ : ℕ}
    (R₁ : TotalMealyTTReducer S₁ α β k₁) (R₂ : TotalMealyTTReducer S₂ β γ k₂)
    (s₁ : S₁) (s₂ : S₂) (w : List α) :
    (R₁.comp R₂).mach.run (s₁, s₂) w =
        (R₁.mach.run s₁ w, R₂.mach.run s₂ (R₁.mach.outTrace s₁ w).flatten) ∧
      ((R₁.comp R₂).mach.outTrace (s₁, s₂) w).flatten =
        (R₂.mach.outTrace s₂ (R₁.mach.outTrace s₁ w).flatten).flatten := by
  induction w generalizing s₁ s₂ with
  | nil => simp [MealyMach.run, MealyMach.outTrace]
  | cons a w ih =>
      have hstep : (R₁.comp R₂).mach.step (s₁, s₂) a =
          (R₁.mach.step s₁ a, R₂.mach.run s₂ (R₁.mach.out s₁ a)) := rfl
      have hout1 : (R₁.comp R₂).mach.out (s₁, s₂) a =
          (R₂.mach.outTrace s₂ (R₁.mach.out s₁ a)).flatten := rfl
      rcases ih (R₁.mach.step s₁ a) (R₂.mach.run s₂ (R₁.mach.out s₁ a)) with ⟨hrun, hout⟩
      refine ⟨?_, ?_⟩
      · rw [MealyMach.run, hstep, hrun, MealyMach.run, MealyMach.outTrace, List.flatten_cons,
          R₂.mach.run_append]
      · rw [MealyMach.outTrace, List.flatten_cons, hstep, hout1, hout, MealyMach.outTrace,
          List.flatten_cons, R₂.mach.outTrace_append, List.flatten_append]

/-- `Lemma 2` (transitivity): `A ≤_tt^A B → B ≤_tt^A C → A ≤_tt^A C`. -/
theorem mealyTTReduces_trans {α β γ : Type}
    {A : Language α} {B : Language β} {C : Language γ}
    (h₁ : MealyTTReduces A B) (h₂ : MealyTTReduces B C) : MealyTTReduces A C := by
  rcases h₁ with ⟨S₁, k₁, hFS₁, hDS₁, R₁, hR₁⟩
  rcases h₂ with ⟨S₂, k₂, hFS₂, hDS₂, R₂, hR₂⟩
  refine ⟨S₁ × S₂, k₁ * k₂, inferInstance, inferInstance, R₁.comp R₂, fun w => ?_⟩
  rw [hR₁ w]
  unfold TotalMealyTTReducer.AcceptsVia
  rcases comp_run_out R₁ R₂ R₁.start R₂.start w with ⟨hrun, hout⟩
  dsimp only [TotalMealyTTReducer.comp] at hrun hout ⊢
  rw [hrun, hout]
  set s₁' := R₁.mach.run R₁.start w
  set y₁ := (R₁.mach.outTrace R₁.start w).flatten
  set s₂' := R₂.mach.run R₂.start y₁
  have hq :
      (fun i : Fin k₁ =>
          propBool (B (y₁ ++ R₁.queries s₁' i))) =
        (fun i : Fin k₁ =>
          R₂.truthTable (R₂.mach.run s₂' (R₁.queries s₁' i)) fun j =>
            propBool (C ((R₂.mach.outTrace R₂.start y₁).flatten ++
              ((R₂.mach.outTrace s₂' (R₁.queries s₁' i)).flatten ++
                R₂.queries (R₂.mach.run s₂' (R₁.queries s₁' i)) j)))) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [propBool_eq_true, hR₂ (y₁ ++ R₁.queries s₁' i)]
    unfold TotalMealyTTReducer.AcceptsVia
    have hr : R₂.mach.run R₂.start (y₁ ++ R₁.queries s₁' i) =
        R₂.mach.run s₂' (R₁.queries s₁' i) := R₂.mach.run_append R₂.start y₁ _
    have ho : (R₂.mach.outTrace R₂.start (y₁ ++ R₁.queries s₁' i)).flatten =
        (R₂.mach.outTrace R₂.start y₁).flatten ++
          (R₂.mach.outTrace s₂' (R₁.queries s₁' i)).flatten := by
      rw [R₂.mach.outTrace_append, List.flatten_append]
    simp only [hr, ho, List.append_assoc]
  simpa [finProdFinEquiv.symm_apply_apply] using congrArg (R₁.truthTable s₁') hq

/-- Binary word alphabet `{0, 1}` represented as `Fin 2`. -/
abbrev BinWord := List (Fin 2)

/-- Canonical simplest non-regular DCFL `L_# = {0^n 1^n | n ≥ 1}` over `Fin 2`. -/
def L_hash : Language (Fin 2) :=
  fun w => ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1

/-- Simple deterministic context-free languages (`DCFL_S`), defined as `{ L | L ≤_tt^A L_# }`. -/
def IsDCFLSimple {α : Type} (L : Language α) : Prop :=
  MealyTTReduces L L_hash

end MealyTruthTableReductions

/-!
## 4. `L_#`, `L_R`, `Corollary 3` Transducer, and `Proposition 4` Components
-/

section Prop4AndCor3

/-- Uniqueness of exponent decomposition in `0^a ++ 1^b`. -/
theorem bin_zeros_ones_inj {a b c d : ℕ}
    (h : List.replicate a (0 : Fin 2) ++ List.replicate b 1 =
      List.replicate c 0 ++ List.replicate d 1) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero =>
      cases c with
      | zero => simpa using h
      | succ c' =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
            List.cons_append] at h
          cases b <;> simp [List.replicate_succ] at h
  | succ a' ih =>
      cases c with
      | zero =>
          simp only [List.replicate_succ, List.cons_append, List.replicate_zero,
            List.nil_append] at h
          cases d <;> simp [List.replicate_succ] at h
      | succ c' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
          rcases ih h.2 with ⟨ha, hb⟩
          exact ⟨congrArg Nat.succ ha, hb⟩

/-- Canonical palindromic separator language `L_R = { w c w^R | w ∈ {0, 1}^* }` over `Fin 3`. -/
def L_R : Language (Fin 3) :=
  fun w => ∃ u : BinWord, w = u.map Fin.castSucc ++ [2] ++ u.reverse.map Fin.castSucc

private def lHashPDA : MultiPushPDA (Fin 6) (Fin 2) (Option Unit) where
  start := 0
  initSym := none
  accept q := q = 3
  stepEps
    | 2, some none => some (3, [none])
    | 2, some (some ()) => some (4, [some ()])
    | _, _ => none
  stepRead
    | 2, _, _ => none
    | 0, none, 0 => some (1, [some (), none])
    | 1, X, 0 => some (1, [some (), X])
    | 1, some (), 1 => some (2, [])
    | 4, some (), 1 => some (2, [])
    | _, X, _ => some (5, [X])
  eps_bot_empty q q' γ h := by
    rcases q with ⟨_ | _ | _ | _ | _ | _ | _, hq⟩ <;> simp at h
  det_mutex q X a h := by
    rcases q with ⟨_ | _ | _ | _ | _ | _ | _, hq⟩
    · simp at h
    · simp at h
    · rfl
    · simp at h
    · simp at h
    · simp at h
    · omega

private theorem replicate_append_cons {α : Type} (n : ℕ) (a : α) (s : List α) :
    List.replicate n a ++ a :: s = List.replicate (n + 1) a ++ s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem lHashPDA_pushZeros (n : ℕ) (X : Option Unit) (rest : List (Option Unit)) :
    MPRun lHashPDA (1, X :: rest) (List.replicate n 0)
      (1, List.replicate n (some ()) ++ (X :: rest)) := by
  induction n generalizing X rest with
  | zero => exact MPRun.refl (c := (1, X :: rest))
  | succ n ih =>
      have hstep : lHashPDA.stepRead 1 X 0 = some (1, [some (), X]) := rfl
      rw [List.replicate_succ]
      have hr := MPRun.read hstep (ih (some ()) (X :: rest))
      rwa [replicate_append_cons] at hr

private theorem lHashPDA_popOnes (m : ℕ) :
    MPRun lHashPDA (2, List.replicate m (some ()) ++ [none]) (List.replicate m 1)
      (3, [none]) := by
  induction m with
  | zero => exact MPRun.epsCons (q := 2) (X := none) (stk := []) rfl (MPRun.refl _)
  | succ m ih =>
      have h1 : lHashPDA.stepEps 2 (some (some ())) = some (4, [some ()]) := rfl
      have h2 : lHashPDA.stepRead 4 (some ()) 1 = some (2, []) := rfl
      exact MPRun.epsCons h1 (MPRun.read h2 (by simpa [List.replicate_succ] using ih))

private theorem lHashPDA_forward (n : ℕ) (hn : 1 ≤ n) :
    ∃ c_end, MPRun lHashPDA (0, [none]) (List.replicate n 0 ++ List.replicate n 1) c_end ∧
      lHashPDA.accept c_end.1 := by
  cases n with
  | zero => omega
  | succ n' =>
      refine ⟨(3, [none]), ?_, rfl⟩
      have h0 : lHashPDA.stepRead 0 none 0 = some (1, [some (), none]) := rfl
      have hzeros := lHashPDA_pushZeros n' (some ()) [none]
      have h1 : lHashPDA.stepRead 1 (some ()) 1 = some (2, []) := rfl
      have hones := lHashPDA_popOnes n'
      have hmid : MPRun lHashPDA (1, List.replicate n' (some ()) ++ [some (), none])
          (List.replicate (n' + 1) 1) (3, [none]) := by
        have hcat : List.replicate n' (some ()) ++ [some (), none] =
            some () :: (List.replicate n' (some ()) ++ [none]) := by
          have h := replicate_append_cons n' (some ()) [none]
          rw [List.replicate_succ] at h
          exact h
        rw [hcat, List.replicate_succ]
        exact MPRun.read h1 hones
      simpa [List.replicate_succ, List.cons_append] using MPRun.read h0 (MPRun.trans hzeros hmid)

private def LHashReachInv (m : ℕ) (q : Fin 6) (w : BinWord) : Prop :=
  if q = 0 then m = 0 ∧ w ∈ L_hash
  else if q = 1 then ∃ k : ℕ, w = List.replicate k 0 ++ List.replicate (m + k) 1
  else if q = 2 then w = List.replicate m 1
  else if q = 3 then w = []
  else if q = 4 then 1 ≤ m ∧ w = List.replicate m 1
  else False

private theorem lHashPDA_sound_aux {c c_end : Fin 6 × List (Option Unit)} {w : BinWord}
    (hrun : MPRun lHashPDA c w c_end) (hacc : lHashPDA.accept c_end.1) :
    ∀ m : ℕ, c.2 = List.replicate m (some ()) ++ [none] → LHashReachInv m c.1 w := by
  induction hrun with
  | refl c' =>
      intro m _; have hq : c'.1 = 3 := hacc; simp [LHashReachInv, hq]
  | epsBot h _ => simp [lHashPDA] at h
  | @epsCons q q' X stk' γ w' c' h hrest ih =>
      intro m hstk; dsimp only at hstk ⊢
      rcases q with ⟨_ | _ | _ | _ | _ | _ | _, hq⟩ <;> simp only [lHashPDA] at h
      · cases h
      · cases h
      · cases X with
        | none =>
            cases h; cases m with
            | zero =>
                cases hstk
                have hw' := ih hacc 0 rfl; simp [LHashReachInv] at hw'; simp [LHashReachInv, hw']
            | succ _ => simp [List.replicate_succ] at hstk
        | some u =>
            cases h; cases m with
            | zero => simp at hstk
            | succ m' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hstk
                cases hstk.1
                have hu : u = () := Subsingleton.elim u ()
                subst hu
                have hw' := ih hacc (m' + 1) (by rw [hstk.2, List.replicate_succ]; rfl)
                have hq2 : (⟨0 + 1 + 1, hq⟩ : Fin 6) = 2 := rfl
                simp [LHashReachInv] at hw'
                simp only [hq2, LHashReachInv]
                exact hw'
      · cases h
      · cases h
      · cases h
      · omega
  | @read q q' X a stk' γ w' c' h hrest ih =>
      intro m hstk; dsimp only at hstk ⊢
      rcases q with ⟨_ | _ | _ | _ | _ | _ | _, hq⟩
      · cases X with
        | none =>
            cases m with
            | zero =>
                rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
                · simp only [lHashPDA] at h; cases h; cases hstk
                  have hw' := ih hacc 1 rfl; simp only [LHashReachInv] at hw'
                  rcases hw' with ⟨k, rfl⟩
                  refine ⟨rfl, k + 1, by omega, ?_⟩
                  simp [List.replicate_succ, Nat.add_comm]
                · have hj : j = 0 := Subsingleton.elim j 0
                  subst hj; simp only [lHashPDA] at h; cases h; cases hstk
                  have hw' := ih hacc 0 rfl; simp [LHashReachInv] at hw'
            | succ _ => simp [List.replicate_succ] at hstk
        | some u =>
            cases m with
            | zero => simp at hstk
            | succ m' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hstk
                cases hstk.1
                simp only [lHashPDA] at h; cases h
                have hu : u = () := Subsingleton.elim u ()
                subst hu
                have hw' := ih hacc (m' + 1) (by rw [hstk.2, List.replicate_succ]; rfl)
                simp [LHashReachInv] at hw'
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · simp only [lHashPDA] at h; cases h
          have hcat : ([some (), X] ++ stk') = List.replicate (m + 1) (some ()) ++ [none] := by
            show some () :: (X :: stk') = List.replicate (m + 1) (some ()) ++ [none]
            rw [hstk, List.replicate_succ]; rfl
          have hw' := ih hacc (m + 1) hcat; simp only [LHashReachInv] at hw'
          rcases hw' with ⟨k, rfl⟩
          exact ⟨k + 1, by simp [List.replicate_succ, Nat.add_left_comm, Nat.add_comm]⟩
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          cases X with
          | none =>
              simp only [lHashPDA] at h; cases h
              cases m with
              | zero => cases hstk; have hw' := ih hacc 0 rfl; simp [LHashReachInv] at hw'
              | succ _ => simp [List.replicate_succ] at hstk
          | some u =>
              simp only [lHashPDA] at h; cases h
              cases m with
              | zero => simp at hstk
              | succ m' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hstk
                  have hw' := ih hacc m' hstk.2
                  simp [LHashReachInv] at hw'
                  simp only [LHashReachInv]
                  exact ⟨0, by simp [hw', List.replicate_succ]⟩
      · simp [lHashPDA] at h
      · simp only [lHashPDA] at h; cases h
        have hw' := ih hacc m (by simpa using hstk); simp [LHashReachInv] at hw'
      · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
        · simp only [lHashPDA] at h; cases h
          have hw' := ih hacc m (by simpa using hstk); simp [LHashReachInv] at hw'
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          cases X with
          | none =>
              simp only [lHashPDA] at h; cases h
              have hw' := ih hacc m (by simpa using hstk); simp [LHashReachInv] at hw'
          | some u =>
              simp only [lHashPDA] at h; cases h
              cases m with
              | zero => simp at hstk
              | succ m' =>
                  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hstk
                  have hw' := ih hacc m' hstk.2
                  simp [LHashReachInv] at hw'
                  simp only [LHashReachInv]
                  exact ⟨by omega, by simp [hw', List.replicate_succ]⟩
      · simp only [lHashPDA] at h; cases h
        have hw' := ih hacc m (by simpa using hstk); simp [LHashReachInv] at hw'
      · omega

/-- `L_#` belongs to `GJLZ24.IsDCFL`. -/
theorem L_hash_gjlz24_isDCFL : GJLZ24.IsDCFL L_hash := by
  rcases lHashPDA.toGJLZ24IsDCFL with ⟨Q, Γ, hQ, hG, hdQ, hdG, P, hdet, hacc⟩
  refine ⟨Q, Γ, hQ, hG, hdQ, hdG, P, hdet, fun w => ?_⟩
  rw [hacc w]
  constructor
  · rintro ⟨c_end, hrun, hc⟩
    exact (lHashPDA_sound_aux hrun hc 0 rfl).2
  · rintro ⟨n, hn, rfl⟩
    exact lHashPDA_forward n hn

/-- `L_#` is not regular. -/
theorem L_hash_not_isRegular : ¬ Language.IsRegular L_hash := by
  rintro ⟨σ, hFσ, M, hM⟩
  let f : Fin (Fintype.card σ + 1) → σ := fun i => M.evalFrom M.start (List.replicate (i.1 + 1) 0)
  rcases Fintype.exists_ne_map_eq_of_card_lt f (by simp) with ⟨i, j, hij, hEq⟩
  have hi_mem : List.replicate (i.1 + 1) (0 : Fin 2) ++ List.replicate (i.1 + 1) 1 ∈ M.accepts := by
    rw [hM]; exact ⟨i.1 + 1, by omega, rfl⟩
  have hj_mem : List.replicate (j.1 + 1) (0 : Fin 2) ++ List.replicate (i.1 + 1) 1 ∈ M.accepts := by
    change M.evalFrom M.start (List.replicate (j.1 + 1) 0 ++ List.replicate (i.1 + 1) 1) ∈ M.accept
    dsimp only [f] at hEq
    rw [DFA.evalFrom_of_append, ← hEq, ← DFA.evalFrom_of_append]
    exact hi_mem
  rw [hM] at hj_mem
  rcases hj_mem with ⟨n, hn, hEqW⟩
  rcases bin_zeros_ones_inj hEqW with ⟨hleft, hright⟩
  exact hij (Fin.ext (by omega))

/-- Comparison direction produced by Jančar–Šíma `Theorem 1` pumping pairs. -/
inductive Cor3Cmp where
  -- Exact equality `m = n`.
  | eq
  -- Lower bound `m ≤ n`.
  | le
  -- Upper bound `n ≤ m`.
  | ge
  deriving DecidableEq

/-- Boolean evaluation of `Cor3Cmp` on positive counts `(m, n)`. -/
def Cor3Cmp.eval : Cor3Cmp → ℕ → ℕ → Bool
  | .eq, m, n => decide (m = n)
  | .le, m, n => decide (m ≤ n)
  | .ge, m, n => decide (n ≤ m)

/-- Repeats a word `x` `n` times (`x^n`). -/
def repeatList {α : Type} : ℕ → List α → List α
  | 0, _ => []
  | n + 1, x => x ++ repeatList n x

/-- Right-append identity `repeatList (n + 1) x = repeatList n x ++ x`. -/
theorem repeatList_succ_right {α : Type} (n : ℕ) (x : List α) :
    repeatList (n + 1) x = repeatList n x ++ x := by
  induction n with
  | zero => simp [repeatList]
  | succ n ih =>
      show x ++ repeatList (n + 1) x = (x ++ repeatList n x) ++ x
      rw [ih, List.append_assoc]

/-- Additive power law `repeatList (a + b) x = repeatList a x ++ repeatList b x`. -/
theorem repeatList_add {α : Type} (a b : ℕ) (x : List α) :
    repeatList (a + b) x = repeatList a x ++ repeatList b x := by
  induction a with
  | zero => simp [repeatList]
  | succ a ih => simp [Nat.succ_add, repeatList, ih, List.append_assoc]

/-- `3`-state partial Mealy truth-table transducer (`Corollary 3`) reducing `L_#` to any
language satisfying `Theorem 1`'s pumped equivalence (`eq | le | ge`, normal or complemented). -/
def cor3PartialReducer {α : Type} (u v x y z : List α) (flip : Bool) (cmp : Cor3Cmp) :
    PartialMealyTTReducer (Fin 3) (Fin 2) α 2 where
  start := 0
  step
    | 0, 0 => some 1
    | 1, 0 => some 1
    | 1, 1 => some 2
    | 2, 1 => some 2
    | _, _ => none
  out
    | 0, 0 => if cmp = .le then u ++ x ++ x else u ++ x
    | 1, 0 => x
    | 1, 1 => v ++ y
    | 2, 1 => y
    | _, _ => []
  queries _
    | 0 => z
    | 1 => y ++ z
  truthTable
    | 0, _ => false
    | 1, _ => false
    | 2, f =>
        let a₀ := Bool.xor (f 0) flip
        let a₁ := Bool.xor (f 1) flip
        match cmp with
        | .eq => a₀
        | .le => !a₀ && a₁
        | .ge => a₀ && !a₁

private theorem cor3_runOut_state2_fwd {α : Type} (u v x y z : List α) (flip : Bool)
    (cmp : Cor3Cmp) (n : ℕ) :
    (cor3PartialReducer u v x y z flip cmp).runOut 2 (List.replicate n 1) =
      some (2, repeatList n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hs : (cor3PartialReducer u v x y z flip cmp).step 2 1 = some 2 := rfl
      have ho : (cor3PartialReducer u v x y z flip cmp).out 2 1 = y := rfl
      rw [List.replicate_succ, PartialMealyTTReducer.runOut, hs, ho]
      dsimp only
      rw [ih]
      rfl

private theorem cor3_runOut_state2_bwd {α : Type} (u v x y z : List α) (flip : Bool)
    (cmp : Cor3Cmp) (w : BinWord) {s' : Fin 3} {out : List α}
    (h : (cor3PartialReducer u v x y z flip cmp).runOut 2 w = some (s', out)) :
    ∃ n : ℕ, s' = 2 ∧ w = List.replicate n 1 ∧ out = repeatList n y := by
  induction w generalizing out with
  | nil =>
      simp only [PartialMealyTTReducer.runOut, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨0, h.1.symm, rfl, h.2.symm⟩
  | cons a w ih =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · have hs : (cor3PartialReducer u v x y z flip cmp).step 2 0 = none := rfl
        rw [PartialMealyTTReducer.runOut, hs] at h
        cases h
      · have hj : j = 0 := Subsingleton.elim j 0
        have ha1 : j.succ = (1 : Fin 2) := by rw [hj]; rfl
        rw [ha1] at h ⊢
        have hs : (cor3PartialReducer u v x y z flip cmp).step 2 1 = some 2 := rfl
        have ho : (cor3PartialReducer u v x y z flip cmp).out 2 1 = y := rfl
        rw [PartialMealyTTReducer.runOut, hs, ho] at h
        dsimp only at h
        cases hr : (cor3PartialReducer u v x y z flip cmp).runOut 2 w with
        | none => simp [hr] at h
        | some r =>
            rcases r with ⟨r1, r2⟩
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rcases ih hr with ⟨n, rfl, rfl, rfl⟩
            exact ⟨n + 1, rfl, by simp [List.replicate_succ], by simp [repeatList]⟩

private theorem cor3_runOut_state1_fwd {α : Type} (u v x y z : List α) (flip : Bool)
    (cmp : Cor3Cmp) (m n : ℕ) (hn : 1 ≤ n) :
    (cor3PartialReducer u v x y z flip cmp).runOut 1
        (List.replicate m 0 ++ List.replicate n 1) =
      some (2, repeatList m x ++ v ++ repeatList n y) := by
  induction m with
  | zero =>
      cases n with
      | zero => omega
      | succ n' =>
          have hs : (cor3PartialReducer u v x y z flip cmp).step 1 1 = some 2 := rfl
          have ho : (cor3PartialReducer u v x y z flip cmp).out 1 1 = v ++ y := rfl
          rw [List.replicate_zero, List.nil_append, List.replicate_succ,
            PartialMealyTTReducer.runOut, hs, ho]
          dsimp only
          rw [cor3_runOut_state2_fwd]
          simp [repeatList, List.append_assoc]
  | succ m ih =>
      have hs : (cor3PartialReducer u v x y z flip cmp).step 1 0 = some 1 := rfl
      have ho : (cor3PartialReducer u v x y z flip cmp).out 1 0 = x := rfl
      rw [List.replicate_succ, List.cons_append, PartialMealyTTReducer.runOut, hs, ho]
      dsimp only
      rw [ih]
      simp [repeatList, List.append_assoc]

private theorem cor3_runOut_state1_bwd {α : Type} (u v x y z : List α) (flip : Bool)
    (cmp : Cor3Cmp) (w : BinWord) {out : List α}
    (h : (cor3PartialReducer u v x y z flip cmp).runOut 1 w = some (2, out)) :
    ∃ m n : ℕ, 1 ≤ n ∧ w = List.replicate m 0 ++ List.replicate n 1 ∧
      out = repeatList m x ++ v ++ repeatList n y := by
  induction w generalizing out with
  | nil => simp [PartialMealyTTReducer.runOut] at h
  | cons a w ih =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · have hs : (cor3PartialReducer u v x y z flip cmp).step 1 0 = some 1 := rfl
        have ho : (cor3PartialReducer u v x y z flip cmp).out 1 0 = x := rfl
        rw [PartialMealyTTReducer.runOut, hs, ho] at h
        dsimp only at h
        cases hr : (cor3PartialReducer u v x y z flip cmp).runOut 1 w with
        | none => simp [hr] at h
        | some r =>
            rcases r with ⟨r1, r2⟩
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rcases ih hr with ⟨m, n, hn, rfl, rfl⟩
            exact ⟨m + 1, n, hn, by simp [List.replicate_succ], by simp [repeatList, List.append_assoc]⟩
      · have hj : j = 0 := Subsingleton.elim j 0
        have ha1 : j.succ = (1 : Fin 2) := by rw [hj]; rfl
        rw [ha1] at h ⊢
        have hs : (cor3PartialReducer u v x y z flip cmp).step 1 1 = some 2 := rfl
        have ho : (cor3PartialReducer u v x y z flip cmp).out 1 1 = v ++ y := rfl
        rw [PartialMealyTTReducer.runOut, hs, ho] at h
        dsimp only at h
        cases hr : (cor3PartialReducer u v x y z flip cmp).runOut 2 w with
        | none => simp [hr] at h
        | some r =>
            rcases r with ⟨r1, r2⟩
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rcases cor3_runOut_state2_bwd u v x y z flip cmp w hr with ⟨n, _, rfl, rfl⟩
            exact ⟨0, n + 1, by omega, by simp [List.replicate_succ],
              by simp [repeatList, List.append_assoc]⟩

private theorem cor3_runOut_state0_fwd {α : Type} (u v x y z : List α) (flip : Bool)
    (cmp : Cor3Cmp) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (cor3PartialReducer u v x y z flip cmp).runOut 0
        (List.replicate m 0 ++ List.replicate n 1) =
      some (2, if cmp = .le then u ++ repeatList (m + 1) x ++ v ++ repeatList n y
        else u ++ repeatList m x ++ v ++ repeatList n y) := by
  cases m with
  | zero => omega
  | succ m' =>
      have hs : (cor3PartialReducer u v x y z flip cmp).step 0 0 = some 1 := rfl
      have ho : (cor3PartialReducer u v x y z flip cmp).out 0 0 =
          (if cmp = .le then u ++ x ++ x else u ++ x) := rfl
      rw [List.replicate_succ, List.cons_append, PartialMealyTTReducer.runOut, hs, ho]
      dsimp only
      rw [cor3_runOut_state1_fwd u v x y z flip cmp m' n hn]
      split_ifs <;> simp [repeatList, List.append_assoc]

private theorem cor3_runOut_state0_bwd {α : Type} (u v x y z : List α) (flip : Bool)
    (cmp : Cor3Cmp) (w : BinWord) {s' : Fin 3} {out : List α}
    (h : (cor3PartialReducer u v x y z flip cmp).runOut 0 w = some (s', out))
    (hs : s' = 2) :
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ w = List.replicate m 0 ++ List.replicate n 1 ∧
      out = if cmp = .le then u ++ repeatList (m + 1) x ++ v ++ repeatList n y
        else u ++ repeatList m x ++ v ++ repeatList n y := by
  subst hs
  cases w with
  | nil => simp [PartialMealyTTReducer.runOut] at h
  | cons a w =>
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨j, rfl⟩
      · have hs : (cor3PartialReducer u v x y z flip cmp).step 0 0 = some 1 := rfl
        have ho : (cor3PartialReducer u v x y z flip cmp).out 0 0 =
            (if cmp = .le then u ++ x ++ x else u ++ x) := rfl
        rw [PartialMealyTTReducer.runOut, hs, ho] at h
        dsimp only at h
        cases hr : (cor3PartialReducer u v x y z flip cmp).runOut 1 w with
        | none => simp [hr] at h
        | some r =>
            rcases r with ⟨r1, r2⟩
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rcases cor3_runOut_state1_bwd u v x y z flip cmp w hr with ⟨m, n, hn, rfl, rfl⟩
            refine ⟨m + 1, n, by omega, hn, by simp [List.replicate_succ], ?_⟩
            split_ifs <;> simp [repeatList, List.append_assoc]
      · have hj : j = 0 := Subsingleton.elim j 0
        have ha1 : j.succ = (1 : Fin 2) := by rw [hj]; rfl
        rw [ha1] at h
        have hs : (cor3PartialReducer u v x y z flip cmp).step 0 1 = none := rfl
        rw [PartialMealyTTReducer.runOut, hs] at h
        cases h

private theorem cor3_ite_ne {β : Type} {a b : Cor3Cmp} (h : a ≠ b) (t e : β) :
    (if a = b then t else e) = e := by
  split_ifs with heq
  · exact absurd heq h
  · rfl

private theorem cor3_ite_eq {β : Type} (a : Cor3Cmp) (t e : β) :
    (if a = a then t else e) = t := by
  split_ifs with heq
  · rfl
  · exact absurd rfl heq

/-- `Corollary 3` parameterized witness: both the `3`-state partial and `4`-state total Mealy
truth-table reductions from `L_#` to `L` hold whenever `(u, v, x, y, z, flip, cmp)` satisfies the
pumped relation. -/
theorem cor3_reduces {α : Type} {L : Language α} (u v x y z : List α)
    (flip : Bool) (cmp : Cor3Cmp)
    (hpump : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (L (u ++ repeatList m x ++ v ++ repeatList n y ++ z) ↔
        Bool.xor (cmp.eval m n) flip = true)) :
    PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L := by
  have hpart : PartialMealyTTReduces L_hash L := by
    refine ⟨Fin 3, 2, inferInstance, inferInstance, cor3PartialReducer u v x y z flip cmp,
      fun w => ?_⟩
    unfold PartialMealyTTReducer.AcceptsVia
    have hx : ∀ m' (hm' : 1 ≤ m') n' (hn' : 1 ≤ n'),
        Bool.xor (propBool (L (u ++ repeatList m' x ++ v ++ repeatList n' y ++ z))) flip =
          cmp.eval m' n' := by
      intro m' hm' n' hn'
      have hb : propBool (L (u ++ repeatList m' x ++ v ++ repeatList n' y ++ z)) =
          Bool.xor (cmp.eval m' n') flip :=
        Bool.eq_iff_iff.mpr (by rw [propBool_eq_true]; exact hpump m' n' hm' hn')
      rw [hb]; cases cmp.eval m' n' <;> cases flip <;> rfl
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨2, if cmp = .le then u ++ repeatList (n + 1) x ++ v ++ repeatList n y
        else u ++ repeatList n x ++ v ++ repeatList n y,
        cor3_runOut_state0_fwd u v x y z flip cmp n n hn hn, ?_⟩
      dsimp only [cor3PartialReducer]
      cases cmp <;> dsimp only
      · rw [cor3_ite_ne (by decide : Cor3Cmp.eq ≠ Cor3Cmp.le)]
        have h0 := hx n hn n hn
        simp only [Cor3Cmp.eval, List.append_assoc] at h0 ⊢
        rw [h0]; simp
      · rw [cor3_ite_eq Cor3Cmp.le]
        have h0 := hx (n + 1) (by omega) n hn
        have h1 := hx (n + 1) (by omega) (n + 1) (by omega)
        simp only [Cor3Cmp.eval, List.append_assoc, repeatList_succ_right] at h0 h1 ⊢
        rw [h0, h1]; simp
      · rw [cor3_ite_ne (by decide : Cor3Cmp.ge ≠ Cor3Cmp.le)]
        have h0 := hx n hn n hn
        have h1 := hx n hn (n + 1) (by omega)
        simp only [Cor3Cmp.eval, List.append_assoc, repeatList_succ_right] at h0 h1 ⊢
        rw [h0, h1]; simp
    · rintro ⟨s', out, hr, htt⟩
      have hs2 : s' = 2 := by
        rcases s' with ⟨_ | _ | _ | _, hs⟩
        · simp [cor3PartialReducer] at htt
        · simp [cor3PartialReducer] at htt
        · rfl
        · omega
      rcases cor3_runOut_state0_bwd u v x y z flip cmp w hr hs2 with
        ⟨m, n, hm, hn, rfl, rfl⟩
      subst hs2
      dsimp only [cor3PartialReducer] at htt
      have hmn : m = n := by
        cases cmp <;> dsimp only at htt
        · rw [cor3_ite_ne (by decide : Cor3Cmp.eq ≠ Cor3Cmp.le)] at htt
          have h0 := hx m hm n hn
          simp only [Cor3Cmp.eval, List.append_assoc] at h0 htt
          rw [h0] at htt; exact of_decide_eq_true htt
        · rw [cor3_ite_eq Cor3Cmp.le] at htt
          have h0 := hx (m + 1) (by omega) n hn
          have h1 := hx (m + 1) (by omega) (n + 1) (by omega)
          simp only [Cor3Cmp.eval, List.append_assoc, repeatList_succ_right] at h0 h1 htt
          rw [h0, h1] at htt
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at htt
          omega
        · rw [cor3_ite_ne (by decide : Cor3Cmp.ge ≠ Cor3Cmp.le)] at htt
          have h0 := hx m hm n hn
          have h1 := hx m hm (n + 1) (by omega)
          simp only [Cor3Cmp.eval, List.append_assoc, repeatList_succ_right] at h0 h1 htt
          rw [h0, h1] at htt
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at htt
          omega
      subst hmn; exact ⟨m, hm, rfl⟩
  exact ⟨hpart, (partialMealyTTReduces_iff_mealyTTReduces L_hash L).1 hpart⟩

/-- `Proposition 4.1`: Every regular language belongs to `DCFL_S` (`REG ⊆ DCFL_S`). -/
theorem prop_4_1_isRegular_implies_isDCFLSimple {α : Type} {L : Language α}
    (hL : Language.IsRegular L) : IsDCFLSimple L := by
  rcases hL with ⟨σ, _, M, rfl⟩
  classical
  let R : TotalMealyTTReducer σ α (Fin 2) 1 :=
    { mach := { step := M.step, out := fun _ _ => [] }
      start := M.start
      queries := fun _ _ => [0, 1]
      truthTable := fun s f => propBool (s ∈ M.accept) && f 0 }
  refine ⟨σ, 1, inferInstance, inferInstance, R, fun w => ?_⟩
  have hrun : ∀ s (u : List α), R.mach.run s u = M.evalFrom s u := by
    intro s u; induction u generalizing s with
    | nil => rfl
    | cons a u ih =>
        have hs : R.mach.step s a = M.step s a := rfl
        rw [MealyMach.run, hs, ih]; rfl
  have hout : ∀ s (u : List α), (R.mach.outTrace s u).flatten = [] := by
    intro s u; induction u generalizing s with
    | nil => rfl
    | cons a u ih =>
        have hs : R.mach.step s a = M.step s a := rfl
        have ho : R.mach.out s a = [] := rfl
        rw [MealyMach.outTrace, List.flatten_cons, ho, hs, ih]
        rfl
  have hmem : ([0, 1] : BinWord) ∈ L_hash := ⟨1, le_rfl, rfl⟩
  have hq : propBool (L_hash ([] ++ [0, 1])) = true := (propBool_eq_true _).2 hmem
  unfold TotalMealyTTReducer.AcceptsVia
  simp only [hrun, hout, R, hq, Bool.and_true, propBool_eq_true]
  rfl

/-- `Proposition 4.3(a)`: `DCFL_S` is closed under complement. -/
theorem prop_4_3_compl {α : Type} {L : Language α} (hL : IsDCFLSimple L) :
    IsDCFLSimple Lᶜ := by
  rcases hL with ⟨S, k, hFS, hDS, R, hR⟩
  let Rc : TotalMealyTTReducer S α (Fin 2) k :=
    { R with truthTable := fun s f => !(R.truthTable s f) }
  refine ⟨S, k, hFS, hDS, Rc, fun w => ?_⟩
  have hnot : (w ∈ Lᶜ) ↔ ¬ (L w) := Iff.rfl
  change (w ∈ Lᶜ) ↔ Rc.AcceptsVia L_hash w
  rw [hnot, hR w]
  simp [TotalMealyTTReducer.AcceptsVia, Rc]

/-- `Proposition 4.3(b)`: `DCFL_S` is closed under intersection with a regular language. -/
theorem prop_4_3_inter_regular {α : Type} {L R_lang : Language α}
    (hL : IsDCFLSimple L) (hReg : Language.IsRegular R_lang) :
    IsDCFLSimple (fun w => L w ∧ R_lang w) := by
  rcases hL with ⟨S, k, hFS, hDS, R, hR⟩
  rcases hReg with ⟨σ, hFσ, M, rfl⟩
  classical
  let Rprod : TotalMealyTTReducer (S × σ) α (Fin 2) k :=
    { mach :=
        { step := fun p a => (R.mach.step p.1 a, M.step p.2 a)
          out := fun p a => R.mach.out p.1 a }
      start := (R.start, M.start)
      queries := fun p => R.queries p.1
      truthTable := fun p f => R.truthTable p.1 f && propBool (p.2 ∈ M.accept) }
  refine ⟨S × σ, k, inferInstance, inferInstance, Rprod, fun w => ?_⟩
  have hrun : ∀ s₁ s₂ (u : List α),
      Rprod.mach.run (s₁, s₂) u = (R.mach.run s₁ u, M.evalFrom s₂ u) ∧
      (Rprod.mach.outTrace (s₁, s₂) u).flatten = (R.mach.outTrace s₁ u).flatten := by
    intro s₁ s₂ u; induction u generalizing s₁ s₂ with
    | nil => simp [MealyMach.run, MealyMach.outTrace, DFA.evalFrom]
    | cons a u ih =>
        rcases ih (R.mach.step s₁ a) (M.step s₂ a) with ⟨h1, h2⟩
        have hs : Rprod.mach.step (s₁, s₂) a = (R.mach.step s₁ a, M.step s₂ a) := rfl
        have ho : Rprod.mach.out (s₁, s₂) a = R.mach.out s₁ a := rfl
        refine ⟨?_, ?_⟩
        · rw [MealyMach.run, hs, h1]; rfl
        · rw [MealyMach.outTrace, List.flatten_cons, ho, hs, h2, MealyMach.outTrace,
            List.flatten_cons]
  rcases hrun R.start M.start w with ⟨hr, ho⟩
  have hmem : (L w ∧ w ∈ M.accepts) ↔ L w ∧ M.evalFrom M.start w ∈ M.accept := Iff.rfl
  change (L w ∧ w ∈ M.accepts) ↔ Rprod.AcceptsVia L_hash w
  rw [hmem, hR w]
  unfold TotalMealyTTReducer.AcceptsVia
  simp only [Rprod, hr, ho, Bool.and_eq_true, propBool_eq_true]

/-- Symmetric form of `Proposition 4.3(b)`: intersection of a regular language with a `DCFL_S`
language belongs to `DCFL_S`. -/
theorem prop_4_3_regular_inter {α : Type} {R_lang L : Language α}
    (hReg : Language.IsRegular R_lang) (hL : IsDCFLSimple L) :
    IsDCFLSimple (fun w => R_lang w ∧ L w) := by
  have hEq : (fun w => R_lang w ∧ L w) = (fun w => L w ∧ R_lang w) := by
    funext w; exact propext and_comm
  rw [hEq]
  exact prop_4_3_inter_regular hL hReg

/-- `Proposition 4.3(c)`: `DCFL_S` is closed under union with a regular language (by De Morgan and
complement closure of `REG` and `DCFL_S`). -/
theorem prop_4_3_union_regular {α : Type} {L R_lang : Language α}
    (hL : IsDCFLSimple L) (hReg : Language.IsRegular R_lang) :
    IsDCFLSimple (fun w => L w ∨ R_lang w) := by
  have hRegC : Language.IsRegular R_langᶜ := by
    rcases hReg with ⟨σ, _, M, rfl⟩
    exact ⟨σ, inferInstance, { M with accept := M.acceptᶜ }, rfl⟩
  have hEq : (fun w => L w ∨ R_lang w) = (fun w => Lᶜ w ∧ R_langᶜ w)ᶜ := by
    funext w; apply propext; change (L w ∨ R_lang w) ↔ ¬ (¬ L w ∧ ¬ R_lang w); tauto
  rw [hEq]
  exact prop_4_3_compl (prop_4_3_inter_regular (prop_4_3_compl hL) hRegC)

/-- Language-addition form (`L + R_lang`) of `Proposition 4.3(c)`. -/
theorem prop_4_3_add_regular {α : Type} {L R_lang : Language α}
    (hL : IsDCFLSimple L) (hReg : Language.IsRegular R_lang) :
    IsDCFLSimple (L + R_lang) := by
  have hEq : L + R_lang = (fun w => L w ∨ R_lang w) := by
    funext w; apply propext
    change w ∈ L + R_lang ↔ w ∈ L ∨ w ∈ R_lang
    simp only [Language.mem_add]
  rw [hEq]
  exact prop_4_3_union_regular hL hReg

end Prop4AndCor3

end PNP.JancarSima21
