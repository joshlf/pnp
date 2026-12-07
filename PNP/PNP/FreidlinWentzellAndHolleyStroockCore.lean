/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FinCases
import PNP.BEGKPotentialCapacityAndHittingCore
import PNP.ChenEldanLocalizationMLSICore

/-!
# Freidlin–Wentzell Quasipotential, Holley–Stroock Perturbation, & Hajek Optimal Annealing

This module formalizes finite-state Freidlin–Wentzell path action and communication heights,
Holley–Stroock spectral-gap and Modified Log-Sobolev (`MLSI`) perturbation bounds, and Hajek's
necessary-and-sufficient logarithmic cooling theorem for Simulated Annealing:

1. **Discrete Freidlin–Wentzell Action, Quasipotential, & Communication Height (`Section 1`):**
   - Defines graph walks `IsWalk adj x steps`, peak elevation `walkPeak U x steps`, path action
     `walkAction cost x steps`, and Metropolis action `metropolisCost U u v = max (U v - U u) 0`.
   - Proves the cycle-shortcutting theorem (`walk_shortcut_nodup`), exact reversible elevation
     balance (`walkAction_reverse_metropolis`), finite-state quasipotential
     `quasipotential adj cost x y` and communication height `commHeight adj U x y`, triangle
     inequality (`quasipotential_triangle`), ultrametricity (`commHeight_ultrametric`), and the
     cycle-sublevel cup boundary & depth properties (`cupSublevel_boundary_height`,
     `cupSublevel_no_lower_state`).
2. **Real Distributions, Metropolis Detailed Balance, & Freidlin–Wentzell / BEGK Capacity Bounds
   (`Section 2`):**
   - Defines `RealDist α` (`realExpect`, `realVariance`, `realDirichletForm`, `RealSpectralGap`,
     `realChiSqDist`, `realTVDist`, `realEnt`, `realMLSIDirichletForm`, `RealSatisfiesMLSI`, plus
     exact `ofRatDist` embeddings), finite-temperature Gibbs distributions `gibbsRealDist U β`,
     and Metropolis kernels `metropolisRealKernel Q U β` (plus lazy variants).
   - Proves exact detailed balance (`metropolisRealKernel_reversible`), Arrhenius conductance
     identities, exponential cup-cut capacity upper bounds (`fw_cut_dirichlet_exp_le`), and dual
     Thomson path lower bounds (`real_thomson_lower_bound`, `fw_path_capacity_exp_ge`).
3. **Holley–Stroock (1988) `exp(-osc(U)/T)` Poincaré & MLSI Perturbation (`Section 3`):**
   - Proves the variational variance and relative-entropy tilting inequalities
     (`holley_stroock_variance_perturbation`, `holley_stroock_ent_perturbation`), deriving the
     exact Holley–Stroock spectral-gap bound (`holley_stroock_poincare_perturbation`:
     `γ(T) ≥ γ₀ · exp(-osc(U) / T)`) and MLSI bound (`holley_stroock_mlsi_perturbation`:
     `ρ(T) ≥ ρ₀ · exp(-osc(U) / T)`).
4. **Hajek (1988) Critical-Depth Cooling Theorem (`Section 4`):**
   - Proves the exact `p`-series dichotomy `Summable (fun t => exp(-d / (c / log(t + 2)))) ↔ c < d`
     (`hajek_log_cooling_series_iff`).
   - Proves Hajek trapping / non-convergence when `∑_t exp(-d / T(t)) < ∞` both for arbitrary
     uniform-barrier cups (`hajek_necessary_cup_trapping`) and for the explicit 4-state multilevel
     energy ladder (`hajek_multilevel_ladder_necessity`, where `d* = 2` strictly exceeds the
     single-edge exit step `1`).
   - Proves quantitative inhomogeneous `χ²` tracking (`seq_decay_forced_tendsto_zero`,
     `hajek_begk_annealing_convergence`) and asymptotic convergence to `globalMinSetR U` under
     logarithmic cooling `T(t) = C / log(t + 2)` (`holley_stroock_annealing_convergence` for
     `C > osc(U)`).

## References & Prior Art

- M. I. Freidlin and A. D. Wentzell (2012, orig. 1970), *Random Perturbations of Dynamical
  Systems* (Springer, `doi:10.1007/978-3-642-25847-3`).
- Amir Dembo and Ofer Zeitouni (2010), *Large Deviations Techniques and Applications*
  (Springer, `doi:10.1007/978-3-642-03311-7`).
- Monroe D. Donsker and S. R. S. Varadhan (1975), *"Asymptotic Evaluation of Certain Markov
  Process Expectations for Large Time, I"*, *Comm. Pure Appl. Math.* 28(1):1–47
  (`doi:10.1002/cpa.3160280102`).
- Richard Holley and Daniel Stroock (1988), *"Simulated Annealing via Sobolev Inequalities"*,
  *Commun. Math. Phys.* 115:553–569 (`doi:10.1007/BF01224127`).
- Bruce Hajek (1988), *"Cooling Schedules for Optimal Annealing"*, *Math. Oper. Res.*
  13(2):311–329 (`doi:10.1287/moor.13.2.311`).
- Olivier Catoni (1992), *"Rough Large Deviation Estimates for Simulated Annealing: Application
  to Exponential Schedules"*, *Ann. Probab.* 20(3):1109–1146 (`doi:10.1214/aop/1176989682`).
- Prior Lean 4 Markov-chain and large-deviation conventions credited to
  `https://github.com/cslib-community/cslib-frontier` (`DonskerVaradhan.lean`, `HittingTime.lean`).
-/

set_option autoImplicit false

namespace PNP.FreidlinWentzellAndHolleyStroockCore

open scoped BigOperators
open Filter Topology
open PNP.JVV86SelfReducibleTreeCore
open PNP.SpectralIndependenceCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.SlySunPhaseCoexistenceHardnessCore
open PNP.BEGKPotentialCapacityAndHittingCore

/-! ## Section 1: Discrete Freidlin–Wentzell Action, Quasipotential, & Cycle Hierarchy -/

section FreidlinWentzellPaths

variable {α : Type}

/-- Last vertex visited by a walk `x :: steps`. -/
def walkLast (x : α) : List α → α
  | [] => x
  | y :: rest => walkLast y rest

/-- Vertex list `x :: steps` forms a valid walk in graph `adj : α → α → Bool`. -/
def IsWalk (adj : α → α → Bool) : α → List α → Prop
  | _, [] => True
  | x, y :: rest => adj x y = true ∧ IsWalk adj y rest

/-- Decidable check whether `x :: steps` forms a valid walk in `adj`. -/
def isWalkBool (adj : α → α → Bool) : α → List α → Bool
  | _, [] => true
  | x, y :: rest => adj x y && isWalkBool adj y rest

/-- Equivalence between `isWalkBool adj x steps = true` and `IsWalk adj x steps`. -/
theorem isWalkBool_iff (adj : α → α → Bool) (x : α) (steps : List α) :
    isWalkBool adj x steps = true ↔ IsWalk adj x steps := by
  induction steps generalizing x with
  | nil => simp [isWalkBool, IsWalk]
  | cons y rest ih =>
    simp only [isWalkBool, IsWalk, Bool.and_eq_true, ih y]

/-- Maximum energy attained along the walk `x :: steps`. -/
def walkPeak (U : α → ℚ) : α → List α → ℚ
  | x, [] => U x
  | x, y :: rest => max (U x) (walkPeak U y rest)

/-- Sum of edge action costs `∑ cost(x_i, x_{i+1})` along walk `x :: steps`. -/
def walkAction (cost : α → α → ℚ) : α → List α → ℚ
  | _, [] => 0
  | x, y :: rest => cost x y + walkAction cost y rest

/-- Metropolis uphill edge barrier `max (U v - U u) 0`. -/
def metropolisCost (U : α → ℚ) (u v : α) : ℚ :=
  max (U v - U u) 0

/-- Reverse step sequence of a walk `x :: steps` starting from `walkLast x steps`. -/
def walkReverseSteps : α → List α → List α
  | _, [] => []
  | x, y :: rest => walkReverseSteps y rest ++ [x]

/-- Concatenating walks preserves `walkLast`. -/
theorem walkLast_append (x : α) (s₁ s₂ : List α) :
    walkLast x (s₁ ++ s₂) = walkLast (walkLast x s₁) s₂ := by
  induction s₁ generalizing x with
  | nil => rfl
  | cons y rest ih => exact ih y

/-- Appending `[x]` always ends at `x`. -/
theorem walkLast_append_singleton (z x : α) (l : List α) :
    walkLast z (l ++ [x]) = x := by
  induction l generalizing z with
  | nil => rfl
  | cons w rest ih => exact ih w

/-- Concatenating walks preserves `IsWalk`. -/
theorem isWalk_append {adj : α → α → Bool} {x : α} {s₁ s₂ : List α} :
    IsWalk adj x (s₁ ++ s₂) ↔ IsWalk adj x s₁ ∧ IsWalk adj (walkLast x s₁) s₂ := by
  induction s₁ generalizing x with
  | nil => simp [IsWalk, walkLast]
  | cons y rest ih =>
    simp only [List.cons_append, IsWalk, walkLast]
    rw [ih]
    tauto

/-- Peak elevation of concatenated walks equals the maximum of the two peaks. -/
theorem walkPeak_append (U : α → ℚ) (x : α) (s₁ s₂ : List α) :
    walkPeak U x (s₁ ++ s₂) = max (walkPeak U x s₁) (walkPeak U (walkLast x s₁) s₂) := by
  induction s₁ generalizing x with
  | nil =>
    simp only [List.nil_append, walkPeak, walkLast]
    have hle : U x ≤ walkPeak U x s₂ := by
      cases s₂ <;> simp [walkPeak]
    exact (max_eq_right hle).symm
  | cons y rest ih =>
    simp only [List.cons_append, walkPeak, walkLast]
    rw [ih y, max_assoc]

/-- `U x ≤ walkPeak U x steps`. -/
theorem self_le_walkPeak (U : α → ℚ) (x : α) (steps : List α) :
    U x ≤ walkPeak U x steps := by
  cases steps <;> simp [walkPeak]

/-- `U (walkLast x steps) ≤ walkPeak U x steps`. -/
theorem walkLast_le_walkPeak (U : α → ℚ) (x : α) (steps : List α) :
    U (walkLast x steps) ≤ walkPeak U x steps := by
  induction steps generalizing x with
  | nil => simp [walkLast, walkPeak]
  | cons y rest ih => exact le_trans (ih y) (le_max_right _ _)

/-- Any vertex appearing along `x :: steps` has energy at most `walkPeak U x steps`. -/
theorem mem_le_walkPeak (U : α → ℚ) :
    ∀ (x : α) (steps : List α) {z : α}, z ∈ x :: steps → U z ≤ walkPeak U x steps
  | x, [], _, hz => by
    simp only [List.mem_singleton] at hz; subst hz; simp [walkPeak]
  | x, y :: rest, z, hz => by
    simp only [walkPeak]
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (mem_le_walkPeak U y rest hrest) (le_max_right _ _)

/-- Action cost of concatenated walks is additive. -/
theorem walkAction_append (cost : α → α → ℚ) (x : α) (s₁ s₂ : List α) :
    walkAction cost x (s₁ ++ s₂) = walkAction cost x s₁ + walkAction cost (walkLast x s₁) s₂ := by
  induction s₁ generalizing x with
  | nil => simp [walkAction, walkLast]
  | cons y rest ih =>
    simp only [List.cons_append, walkAction, walkLast]
    rw [ih y]; ring

/-- Ending vertex of a reversed walk equals the starting vertex `x`. -/
theorem walkLast_reverseSteps (x : α) (steps : List α) :
    walkLast (walkLast x steps) (walkReverseSteps x steps) = x := by
  induction steps generalizing x with
  | nil => rfl
  | cons y rest _ =>
    simp only [walkLast, walkReverseSteps, walkLast_append]

/-- Reversing a valid walk in a symmetric graph yields a valid walk. -/
theorem isWalk_reverseSteps {adj : α → α → Bool} (hsym : ∀ u v, adj u v = adj v u)
    {x : α} {steps : List α} (hw : IsWalk adj x steps) :
    IsWalk adj (walkLast x steps) (walkReverseSteps x steps) := by
  induction steps generalizing x with
  | nil => trivial
  | cons y rest ih =>
    simp only [walkLast, walkReverseSteps, isWalk_append]
    refine ⟨ih hw.2, ?_⟩
    rw [walkLast_reverseSteps]
    exact ⟨(hsym x y).symm ▸ hw.1, trivial⟩

/-- Reversing a walk preserves its peak elevation `walkPeak`. -/
theorem walkPeak_reverseSteps (U : α → ℚ) (x : α) (steps : List α) :
    walkPeak U (walkLast x steps) (walkReverseSteps x steps) = walkPeak U x steps := by
  induction steps generalizing x with
  | nil => rfl
  | cons y rest ih =>
    simp only [walkLast, walkReverseSteps, walkPeak_append, walkLast_reverseSteps, ih y, walkPeak]
    rw [← max_assoc, max_eq_left (self_le_walkPeak U y rest), max_comm]

/-- **Exact Reversible Action Balance along Walks (`walkAction_reverse_metropolis`):**
For `metropolisCost U u v = max (U v - U u) 0`, every walk `steps` from `x` to `y = walkLast x steps`
satisfies `U x + walkAction (metropolisCost U) x steps = U y + walkAction (metropolisCost U) y
(walkReverseSteps x steps)`. -/
theorem walkAction_reverse_metropolis (U : α → ℚ) (x : α) (steps : List α) :
    U x + walkAction (metropolisCost U) x steps =
      U (walkLast x steps) +
      walkAction (metropolisCost U) (walkLast x steps) (walkReverseSteps x steps) := by
  induction steps generalizing x with
  | nil => simp [walkAction, walkLast, walkReverseSteps]
  | cons y rest ih =>
    simp only [walkAction, walkLast, walkReverseSteps, walkAction_append, walkLast_reverseSteps]
    have hstep : U x + metropolisCost U x y = U y + metropolisCost U y x := by
      unfold metropolisCost
      by_cases h : U x ≤ U y
      · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      · have h' : U y ≤ U x := le_of_lt (not_le.mp h)
        simp [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
    have hih := ih y
    have hzero : walkAction (metropolisCost U) y [x] = metropolisCost U y x + 0 := rfl
    change U x + (metropolisCost U x y + walkAction (metropolisCost U) y rest) =
      U (walkLast y rest) +
        (walkAction (metropolisCost U) (walkLast y rest) (walkReverseSteps y rest) +
          (metropolisCost U y x + 0))
    linarith

/-- Nonnegativity of `walkAction` under nonnegative edge costs. -/
theorem walkAction_nonneg {cost : α → α → ℚ} (hnn : ∀ u v, 0 ≤ cost u v) (x : α)
    (steps : List α) : 0 ≤ walkAction cost x steps := by
  induction steps generalizing x with
  | nil => simp [walkAction]
  | cons y rest ih => exact add_nonneg (hnn x y) (ih y)

/-- Peak energy along `x :: steps` is bounded above by `U x + walkAction (metropolisCost U) x steps`. -/
theorem walkPeak_le_add_walkAction_metropolis (U : α → ℚ) (x : α) (steps : List α) :
    walkPeak U x steps ≤ U x + walkAction (metropolisCost U) x steps := by
  induction steps generalizing x with
  | nil => simp [walkPeak, walkAction]
  | cons y rest ih =>
    simp only [walkPeak, walkAction]
    have hact_nn : 0 ≤ walkAction (metropolisCost U) y rest :=
      walkAction_nonneg (fun u v => le_max_right _ _) y rest
    have hcost_nn : 0 ≤ metropolisCost U x y := le_max_right _ _
    have hstep : U y ≤ U x + metropolisCost U x y := by
      unfold metropolisCost; exact le_add_of_sub_left_le (le_max_left _ _)
    have ih' := ih y
    exact max_le (by linarith) (by linarith)

/-- **Cycle-Shortcutting Lemma (`walk_shortcut_nodup`):**
Every valid walk `x :: steps` ending at `y` shortcuts to a duplicate-free valid walk `x :: steps'`
with the same endpoints, `walkPeak U x steps' ≤ walkPeak U x steps`, and (for nonnegative `cost`)
`walkAction cost x steps' ≤ walkAction cost x steps`. -/
theorem walk_shortcut_nodup [Fintype α] [DecidableEq α] {adj : α → α → Bool} (U : α → ℚ)
    {cost : α → α → ℚ} (hcost : ∀ u v, 0 ≤ cost u v) :
    ∀ (n : Nat) (x : α) (steps : List α),
      steps.length ≤ n → IsWalk adj x steps →
      ∃ steps' : List α,
        (x :: steps').Nodup ∧ steps'.length < Fintype.card α ∧
        (∀ z ∈ steps', z ∈ steps) ∧
        IsWalk adj x steps' ∧ walkLast x steps' = walkLast x steps ∧
        walkPeak U x steps' ≤ walkPeak U x steps ∧
        walkAction cost x steps' ≤ walkAction cost x steps := by
  intro n
  induction n with
  | zero =>
    intro x steps hlen _
    have hnil : steps = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hnil
    refine ⟨[], List.nodup_singleton x, ?_, fun _ hz => hz, trivial, rfl, le_rfl, le_rfl⟩
    simpa using Fintype.card_pos_iff.mpr ⟨x⟩
  | succ n ih =>
    intro x steps hlen hw
    by_cases hx : x ∈ steps
    · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hx
      have hcat : steps = (l₁ ++ [x]) ++ l₂ := by simpa [List.append_assoc] using hsplit
      have hlast1 : walkLast x (l₁ ++ [x]) = x := walkLast_append_singleton x x l₁
      have hw_app := isWalk_append.mp (hcat ▸ hw)
      have hw2 : IsWalk adj x l₂ := hlast1 ▸ hw_app.2
      have hl₂_len : l₂.length ≤ n := by
        have h1 : steps.length = l₁.length + 1 + l₂.length := by
          rw [hsplit]; simp; omega
        omega
      obtain ⟨s', hnd, hlt, hsub, hws', hlast', hpeak', hact'⟩ := ih x l₂ hl₂_len hw2
      have hlast_eq : walkLast x s' = walkLast x steps := by
        rw [hlast', hcat, walkLast_append, hlast1]
      have hpeak_le : walkPeak U x s' ≤ walkPeak U x steps := by
        refine le_trans hpeak' ?_
        rw [hcat, walkPeak_append, hlast1]
        exact le_max_right _ _
      have hact_le : walkAction cost x s' ≤ walkAction cost x steps := by
        refine le_trans hact' ?_
        rw [hcat, walkAction_append, hlast1]
        linarith [walkAction_nonneg hcost x (l₁ ++ [x])]
      have hsub' : ∀ z ∈ s', z ∈ steps := fun z hz => by
        have hz2 := hsub z hz
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hz2)
      exact ⟨s', hnd, hlt, hsub', hws', hlast_eq, hpeak_le, hact_le⟩
    · cases steps with
      | nil =>
        refine ⟨[], List.nodup_singleton x, ?_, fun _ hz => hz, trivial, rfl, le_rfl, le_rfl⟩
        simpa using Fintype.card_pos_iff.mpr ⟨x⟩
      | cons y rest =>
        have hlen_r : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨r', hnd_r, hlt_r, hsub_r, hw_r, hlast_r, hpeak_r, hact_r⟩ :=
          ih y rest hlen_r hw.2
        have hx_ny : x ≠ y := fun heq => hx (heq ▸ List.mem_cons_self)
        have hx_nr : x ∉ rest := fun hm => hx (List.mem_cons_of_mem _ hm)
        have hx_nr' : x ∉ r' := fun hm => hx_nr (hsub_r x hm)
        have hx_nyr' : x ∉ (y :: r') := by
          simp only [List.mem_cons, not_or]; exact ⟨hx_ny, hx_nr'⟩
        have hnd : (x :: y :: r').Nodup := List.nodup_cons.mpr ⟨hx_nyr', hnd_r⟩
        have hcard : (y :: r').length < Fintype.card α := by
          have hle := hnd.length_le_card
          simp only [List.length_cons] at hle ⊢
          omega
        have hsub : ∀ z ∈ (y :: r'), z ∈ (y :: rest) := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub_r z hr)
        have hws : IsWalk adj x (y :: r') := ⟨hw.1, hw_r⟩
        have hlast : walkLast x (y :: r') = walkLast x (y :: rest) := hlast_r
        have hpeak : walkPeak U x (y :: r') ≤ walkPeak U x (y :: rest) :=
          max_le_max_left (U x) hpeak_r
        have hact : walkAction cost x (y :: r') ≤ walkAction cost x (y :: rest) := by
          simp only [walkAction]; linarith [hact_r]
        exact ⟨y :: r', hnd, hcard, hsub, hws, hlast, hpeak, hact⟩

/-- Finite representation of all step sequences of length `< Fintype.card α`. -/
abbrev BoundedWalk (α : Type) [Fintype α] := Σ k : Fin (Fintype.card α), Fin k.1 → α

/-- Convert a bounded walk to a concrete `List α` of steps. -/
def BoundedWalk.toSteps {α : Type} [Fintype α] (w : BoundedWalk α) : List α :=
  List.ofFn w.2

/-- Any list `steps` of length `< Fintype.card α` arises as `w.toSteps` for some `BoundedWalk α`. -/
theorem exists_boundedWalk_of_length_lt [Fintype α] {steps : List α}
    (hlen : steps.length < Fintype.card α) :
    ∃ w : BoundedWalk α, w.toSteps = steps := by
  refine ⟨⟨⟨steps.length, hlen⟩, fun i => steps.get i⟩, ?_⟩
  simp [BoundedWalk.toSteps]

/-- Finite set of bounded walks from `x` to `y` in `adj`. -/
def validWalksSet [Fintype α] [DecidableEq α] (adj : α → α → Bool) (x y : α) :
    Finset (BoundedWalk α) :=
  Finset.univ.filter fun w => isWalkBool adj x w.toSteps && decide (walkLast x w.toSteps = y)

/-- Graph reachability predicate `IsReachable adj x y`: existence of a valid walk from `x` to `y`. -/
def IsReachable (adj : α → α → Bool) (x y : α) : Prop :=
  ∃ steps : List α, IsWalk adj x steps ∧ walkLast x steps = y

/-- `validWalksSet adj x y` is nonempty iff `IsReachable adj x y`. -/
theorem validWalksSet_nonempty_iff [Fintype α] [DecidableEq α] (adj : α → α → Bool) (x y : α) :
    (validWalksSet adj x y).Nonempty ↔ IsReachable adj x y := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [validWalksSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, isWalkBool_iff, decide_eq_true_eq] at hw
    exact ⟨w.toSteps, hw.1, hw.2⟩
  · rintro ⟨steps, hw, hlast⟩
    obtain ⟨s', _, hlt, _, hws', hlast', _, _⟩ :=
      walk_shortcut_nodup (fun _ => 0) (cost := fun _ _ => 0) (fun _ _ => le_rfl)
        steps.length x steps le_rfl hw
    obtain ⟨w, hw_eq⟩ := exists_boundedWalk_of_length_lt hlt
    refine ⟨w, ?_⟩
    simp only [validWalksSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, isWalkBool_iff, decide_eq_true_eq, hw_eq]
    exact ⟨hws', hlast'.trans hlast⟩

/-- **Freidlin–Wentzell Quasipotential `V(x, y)` (`quasipotential`):**
Minimum path action `∑ cost(x_i, x_{i+1})` over valid walks from `x` to `y` (for reachable pairs). -/
def quasipotential [Fintype α] [DecidableEq α] (adj : α → α → Bool)
    (cost : α → α → ℚ) (x y : α) : ℚ :=
  if h : (validWalksSet adj x y).Nonempty then
    (validWalksSet adj x y).inf' h fun w => walkAction cost x w.toSteps
  else 0

/-- **Communication Height `H(x, y)` (`commHeight`):**
Minimax energy elevation `min_{p : x → y} max_{z ∈ p} U(z)` over valid walks from `x` to `y`. -/
def commHeight [Fintype α] [DecidableEq α] (adj : α → α → Bool)
    (U : α → ℚ) (x y : α) : ℚ :=
  if h : (validWalksSet adj x y).Nonempty then
    (validWalksSet adj x y).inf' h fun w => walkPeak U x w.toSteps
  else U x

/-- Every valid walk from `x` to `y` upper-bounds `quasipotential adj cost x y` (for `0 ≤ cost`). -/
theorem quasipotential_le_of_walk [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    {cost : α → α → ℚ} (hnn : ∀ u v, 0 ≤ cost u v) {x y : α} {steps : List α}
    (hw : IsWalk adj x steps) (hlast : walkLast x steps = y) :
    quasipotential adj cost x y ≤ walkAction cost x steps := by
  obtain ⟨s', _, hlt, _, hws', hlast', _, hact'⟩ :=
    walk_shortcut_nodup (fun _ => 0) hnn steps.length x steps le_rfl hw
  obtain ⟨w, hw_eq⟩ := exists_boundedWalk_of_length_lt hlt
  have hwmem : w ∈ validWalksSet adj x y := by
    simp only [validWalksSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, isWalkBool_iff, decide_eq_true_eq, hw_eq]
    exact ⟨hws', hlast'.trans hlast⟩
  have hne : (validWalksSet adj x y).Nonempty := ⟨w, hwmem⟩
  unfold quasipotential
  simp only [hne, ↓reduceDIte]
  have hle := Finset.inf'_le (f := fun w : BoundedWalk α => walkAction cost x w.toSteps) hwmem
  rw [hw_eq] at hle
  exact le_trans hle hact'

/-- Existence of an optimal bounded walk attaining `quasipotential adj cost x y`. -/
theorem exists_walk_eq_quasipotential [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (cost : α → α → ℚ) {x y : α} (hr : IsReachable adj x y) :
    ∃ steps : List α, steps.length < Fintype.card α ∧ IsWalk adj x steps ∧
      walkLast x steps = y ∧ walkAction cost x steps = quasipotential adj cost x y := by
  have hne : (validWalksSet adj x y).Nonempty := (validWalksSet_nonempty_iff adj x y).mpr hr
  obtain ⟨w, hwmem, hweq⟩ :=
    Finset.exists_mem_eq_inf' hne fun w => walkAction cost x w.toSteps
  simp only [validWalksSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, isWalkBool_iff, decide_eq_true_eq] at hwmem
  refine ⟨w.toSteps, ?_, hwmem.1, hwmem.2, ?_⟩
  · simp [BoundedWalk.toSteps]
  · unfold quasipotential
    simp only [hne, ↓reduceDIte]
    exact hweq.symm

/-- Nonnegativity of `quasipotential` under nonnegative edge costs. -/
theorem quasipotential_nonneg [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    {cost : α → α → ℚ} (hnn : ∀ u v, 0 ≤ cost u v) (x y : α) :
    0 ≤ quasipotential adj cost x y := by
  by_cases hr : IsReachable adj x y
  · obtain ⟨steps, _, _, _, hact⟩ := exists_walk_eq_quasipotential cost hr
    rw [← hact]
    exact walkAction_nonneg hnn x steps
  · have hne : ¬(validWalksSet adj x y).Nonempty := by
      rwa [validWalksSet_nonempty_iff]
    unfold quasipotential
    simp [hne]

/-- `quasipotential adj cost x x = 0` for nonnegative edge costs. -/
theorem quasipotential_self [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    {cost : α → α → ℚ} (hnn : ∀ u v, 0 ≤ cost u v) (x : α) :
    quasipotential adj cost x x = 0 := by
  have hle : quasipotential adj cost x x ≤ 0 := by
    have h := quasipotential_le_of_walk hnn (adj := adj) (x := x) (y := x)
      (steps := []) trivial rfl
    simpa [walkAction] using h
  exact le_antisymm hle (quasipotential_nonneg hnn x x)

/-- **Freidlin–Wentzell Triangle Inequality (`quasipotential_triangle`):**
`V(x, z) ≤ V(x, y) + V(y, z)` for all mutually reachable `x, y, z`. -/
theorem quasipotential_triangle [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    {cost : α → α → ℚ} (hnn : ∀ u v, 0 ≤ cost u v) {x y z : α}
    (hxy : IsReachable adj x y) (hyz : IsReachable adj y z) :
    quasipotential adj cost x z ≤
      quasipotential adj cost x y + quasipotential adj cost y z := by
  obtain ⟨s₁, _, hw₁, hl₁, ha₁⟩ := exists_walk_eq_quasipotential cost hxy
  obtain ⟨s₂, _, hw₂, hl₂, ha₂⟩ := exists_walk_eq_quasipotential cost hyz
  have hcat_w : IsWalk adj x (s₁ ++ s₂) := isWalk_append.mpr ⟨hw₁, hl₁ ▸ hw₂⟩
  have hcat_l : walkLast x (s₁ ++ s₂) = z := by rw [walkLast_append, hl₁, hl₂]
  have hle := quasipotential_le_of_walk hnn hcat_w hcat_l
  rw [walkAction_append, hl₁, ha₁, ha₂] at hle
  exact hle

/-- **Reversible Quasipotential Detailed Balance (`quasipotential_reversible_balance`):**
For symmetric `adj` and `metropolisCost U`, every reachable pair `(x, y)` satisfies
`U x + V(x, y) = U y + V(y, x)`. -/
theorem quasipotential_reversible_balance [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (hsym : ∀ u v, adj u v = adj v u) (U : α → ℚ) {x y : α} (hxy : IsReachable adj x y) :
    U x + quasipotential adj (metropolisCost U) x y =
      U y + quasipotential adj (metropolisCost U) y x := by
  have hcost_nn : ∀ u v, 0 ≤ metropolisCost U u v := fun u v => le_max_right _ _
  have h1 : U y + quasipotential adj (metropolisCost U) y x ≤
      U x + quasipotential adj (metropolisCost U) x y := by
    obtain ⟨s, _, hw, hl, ha⟩ := exists_walk_eq_quasipotential (metropolisCost U) hxy
    have hrev_w : IsWalk adj y (walkReverseSteps x s) := hl ▸ isWalk_reverseSteps hsym hw
    have hrev_l : walkLast y (walkReverseSteps x s) = x := by
      rw [← hl]; exact walkLast_reverseSteps x s
    have hle := quasipotential_le_of_walk hcost_nn hrev_w hrev_l
    have hbal := walkAction_reverse_metropolis U x s
    rw [hl, ha] at hbal
    linarith
  have hyx : IsReachable adj y x := by
    obtain ⟨s, hw, hl⟩ := hxy
    exact ⟨walkReverseSteps x s, hl ▸ isWalk_reverseSteps hsym hw,
      by rw [← hl]; exact walkLast_reverseSteps x s⟩
  have h2 : U x + quasipotential adj (metropolisCost U) x y ≤
      U y + quasipotential adj (metropolisCost U) y x := by
    obtain ⟨s, _, hw, hl, ha⟩ := exists_walk_eq_quasipotential (metropolisCost U) hyx
    have hrev_w : IsWalk adj x (walkReverseSteps y s) := hl ▸ isWalk_reverseSteps hsym hw
    have hrev_l : walkLast x (walkReverseSteps y s) = y := by
      rw [← hl]; exact walkLast_reverseSteps y s
    have hle := quasipotential_le_of_walk hcost_nn hrev_w hrev_l
    have hbal := walkAction_reverse_metropolis U y s
    rw [hl, ha] at hbal
    linarith
  linarith

/-- Every valid walk from `x` to `y` upper-bounds `commHeight adj U x y`. -/
theorem commHeight_le_of_walk [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x y : α} {steps : List α}
    (hw : IsWalk adj x steps) (hlast : walkLast x steps = y) :
    commHeight adj U x y ≤ walkPeak U x steps := by
  obtain ⟨s', _, hlt, _, hws', hlast', hpeak', _⟩ :=
    walk_shortcut_nodup U (cost := fun _ _ => 0) (fun _ _ => le_rfl) steps.length x steps le_rfl hw
  obtain ⟨w, hw_eq⟩ := exists_boundedWalk_of_length_lt hlt
  have hwmem : w ∈ validWalksSet adj x y := by
    simp only [validWalksSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, isWalkBool_iff, decide_eq_true_eq, hw_eq]
    exact ⟨hws', hlast'.trans hlast⟩
  have hne : (validWalksSet adj x y).Nonempty := ⟨w, hwmem⟩
  unfold commHeight
  simp only [hne, ↓reduceDIte]
  have hle := Finset.inf'_le (f := fun w : BoundedWalk α => walkPeak U x w.toSteps) hwmem
  rw [hw_eq] at hle
  exact le_trans hle hpeak'

/-- Existence of an optimal simple walk attaining `commHeight adj U x y`. -/
theorem exists_walk_eq_commHeight [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x y : α} (hr : IsReachable adj x y) :
    ∃ steps : List α, steps.length < Fintype.card α ∧ IsWalk adj x steps ∧
      walkLast x steps = y ∧ walkPeak U x steps = commHeight adj U x y := by
  have hne : (validWalksSet adj x y).Nonempty := (validWalksSet_nonempty_iff adj x y).mpr hr
  obtain ⟨w, hwmem, hweq⟩ :=
    Finset.exists_mem_eq_inf' hne fun w => walkPeak U x w.toSteps
  simp only [validWalksSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, isWalkBool_iff, decide_eq_true_eq] at hwmem
  refine ⟨w.toSteps, ?_, hwmem.1, hwmem.2, ?_⟩
  · simp [BoundedWalk.toSteps]
  · unfold commHeight
    simp only [hne, ↓reduceDIte]
    exact hweq.symm

/-- Endpoint lower bounds for communication height: `max (U x) (U y) ≤ commHeight adj U x y`
whenever `y` is reachable from `x`. -/
theorem endpoints_le_commHeight [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x y : α} (hr : IsReachable adj x y) :
    U x ≤ commHeight adj U x y ∧ U y ≤ commHeight adj U x y := by
  obtain ⟨steps, _, _, hl, hpk⟩ := exists_walk_eq_commHeight U hr
  rw [← hpk]
  exact ⟨self_le_walkPeak U x steps, hl ▸ walkLast_le_walkPeak U x steps⟩

/-- `commHeight adj U x x = U x`. -/
theorem commHeight_self [Fintype α] [DecidableEq α] (adj : α → α → Bool) (U : α → ℚ) (x : α) :
    commHeight adj U x x = U x := by
  have hle : commHeight adj U x x ≤ U x := by
    have h := commHeight_le_of_walk U (adj := adj) (x := x) (y := x) (steps := []) trivial rfl
    simpa [walkPeak] using h
  have hge := (endpoints_le_commHeight U (adj := adj) (x := x) (y := x) ⟨[], trivial, rfl⟩).1
  exact le_antisymm hle hge

/-- Symmetry of communication height `H(x, y) = H(y, x)` for symmetric graphs. -/
theorem commHeight_symm [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (hsym : ∀ u v, adj u v = adj v u) (U : α → ℚ) {x y : α} (hxy : IsReachable adj x y) :
    commHeight adj U x y = commHeight adj U y x := by
  have h1 : commHeight adj U y x ≤ commHeight adj U x y := by
    obtain ⟨s, _, hw, hl, hpk⟩ := exists_walk_eq_commHeight U hxy
    have hw' : IsWalk adj y (walkReverseSteps x s) := hl ▸ isWalk_reverseSteps hsym hw
    have hl' : walkLast y (walkReverseSteps x s) = x := by
      rw [← hl]; exact walkLast_reverseSteps x s
    have hle := commHeight_le_of_walk U hw' hl'
    have hpk_eq : walkPeak U y (walkReverseSteps x s) = walkPeak U x s := by
      rw [← hl]; exact walkPeak_reverseSteps U x s
    rw [hpk_eq, hpk] at hle
    exact hle
  have hyx : IsReachable adj y x := by
    obtain ⟨s, hw, hl⟩ := hxy
    exact ⟨walkReverseSteps x s, hl ▸ isWalk_reverseSteps hsym hw,
      by rw [← hl]; exact walkLast_reverseSteps x s⟩
  have h2 : commHeight adj U x y ≤ commHeight adj U y x := by
    obtain ⟨s, _, hw, hl, hpk⟩ := exists_walk_eq_commHeight U hyx
    have hw' : IsWalk adj x (walkReverseSteps y s) := hl ▸ isWalk_reverseSteps hsym hw
    have hl' : walkLast x (walkReverseSteps y s) = y := by
      rw [← hl]; exact walkLast_reverseSteps y s
    have hle := commHeight_le_of_walk U hw' hl'
    have hpk_eq : walkPeak U x (walkReverseSteps y s) = walkPeak U y s := by
      rw [← hl]; exact walkPeak_reverseSteps U y s
    rw [hpk_eq, hpk] at hle
    exact hle
  exact le_antisymm h2 h1

/-- **Ultrametric Inequality for Communication Height (`commHeight_ultrametric`):**
`H(x, z) ≤ max (H(x, y)) (H(y, z))` for mutually reachable `x, y, z`. -/
theorem commHeight_ultrametric [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x y z : α} (hxy : IsReachable adj x y) (hyz : IsReachable adj y z) :
    commHeight adj U x z ≤ max (commHeight adj U x y) (commHeight adj U y z) := by
  obtain ⟨s₁, _, hw₁, hl₁, hpk₁⟩ := exists_walk_eq_commHeight U hxy
  obtain ⟨s₂, _, hw₂, hl₂, hpk₂⟩ := exists_walk_eq_commHeight U hyz
  have hle := commHeight_le_of_walk U (isWalk_append.mpr ⟨hw₁, hl₁ ▸ hw₂⟩)
    (by rw [walkLast_append, hl₁, hl₂])
  rw [walkPeak_append, hl₁, hpk₁, hpk₂] at hle
  exact hle

/-- `commHeight adj U x y ≤ U x + quasipotential adj (metropolisCost U) x y`. -/
theorem commHeight_le_quasipotential_add [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x y : α} (hr : IsReachable adj x y) :
    commHeight adj U x y ≤ U x + quasipotential adj (metropolisCost U) x y := by
  obtain ⟨s, _, hw, hl, ha⟩ := exists_walk_eq_quasipotential (metropolisCost U) hr
  have hle := commHeight_le_of_walk U hw hl
  have hpk := walkPeak_le_add_walkAction_metropolis U x s
  rw [ha] at hpk
  exact le_trans hle hpk

/-- Set of global minima of potential `U : α → ℚ`. -/
def globalMinSet [Fintype α] (U : α → ℚ) : Finset α :=
  Finset.univ.filter fun x => ∀ y : α, U x ≤ U y

/-- Minimum of `U` over a nonempty finite type. -/
noncomputable def minPotential [Fintype α] [Nonempty α] (U : α → ℚ) : ℚ :=
  let x₀ := Classical.arbitrary α
  Finset.univ.fold min (U x₀) U

/-- Reachable strictly lower-energy target states from `x`. -/
def lowerEnergyTargets [Fintype α] [DecidableEq α] (adj : α → α → Bool) (U : α → ℚ)
    (x : α) : Finset α :=
  Finset.univ.filter fun y =>
    decide (U y < U x) && decide ((validWalksSet adj x y).Nonempty)

/-- **Hajek State Depth (`stateDepth`):**
Minimum communication barrier `H(x, y) - U x` required to reach some strictly lower-energy
state `y` (`0` if no reachable strictly lower-energy state exists, e.g., at global minima). -/
def stateDepth [Fintype α] [DecidableEq α] (adj : α → α → Bool) (U : α → ℚ) (x : α) : ℚ :=
  if h : (lowerEnergyTargets adj U x).Nonempty then
    (lowerEnergyTargets adj U x).inf' h fun y => commHeight adj U x y - U x
  else 0

/-- **Hajek Critical Depth `d*` (`criticalDepth`):**
Maximum depth over all states in the landscape. -/
def criticalDepth [Fintype α] [DecidableEq α] (adj : α → α → Bool) (U : α → ℚ) : ℚ :=
  Finset.univ.fold max 0 (stateDepth adj U)

/-- Every global minimum has depth `0`. -/
theorem stateDepth_eq_zero_of_globalMin [Fintype α] [DecidableEq α] (adj : α → α → Bool)
    (U : α → ℚ) {x : α} (hx : x ∈ globalMinSet U) : stateDepth adj U x = 0 := by
  simp only [globalMinSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hne : ¬(lowerEnergyTargets adj U x).Nonempty := by
    rintro ⟨y, hy⟩
    simp only [lowerEnergyTargets, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hy
    linarith [hx y]
  unfold stateDepth
  simp [hne]

/-- Every non-local-minimum `x` (having a neighbor `y` with `U y < U x`) has depth `0`. -/
theorem stateDepth_eq_zero_of_non_localMin [Fintype α] [DecidableEq α] (adj : α → α → Bool)
    (U : α → ℚ) {x y : α} (hadj : adj x y = true) (hlt : U y < U x) :
    stateDepth adj U x = 0 := by
  have hy_mem : y ∈ lowerEnergyTargets adj U x := by
    simp only [lowerEnergyTargets, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq, validWalksSet_nonempty_iff]
    exact ⟨hlt, ⟨[y], ⟨hadj, trivial⟩, rfl⟩⟩
  have hne : (lowerEnergyTargets adj U x).Nonempty := ⟨y, hy_mem⟩
  have hch_le : commHeight adj U x y ≤ U x := by
    have h := commHeight_le_of_walk U (adj := adj) (x := x) (y := y) (steps := [y])
      ⟨hadj, trivial⟩ rfl
    simpa [walkPeak, max_eq_left (le_of_lt hlt)] using h
  have hch_ge : U x ≤ commHeight adj U x y :=
    (endpoints_le_commHeight U ⟨[y], ⟨hadj, trivial⟩, rfl⟩).1
  have hinf_le : stateDepth adj U x ≤ 0 := by
    unfold stateDepth
    simp only [hne, ↓reduceDIte]
    have hle := Finset.inf'_le (f := fun z => commHeight adj U x z - U x) hy_mem
    linarith
  have hinf_ge : 0 ≤ stateDepth adj U x := by
    unfold stateDepth
    simp only [hne, ↓reduceDIte]
    refine Finset.le_inf' hne _ fun z hz => ?_
    simp only [lowerEnergyTargets, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq, validWalksSet_nonempty_iff] at hz
    linarith [(endpoints_le_commHeight U hz.2).1]
  exact le_antisymm hinf_le hinf_ge

/-- Cycle sublevel cup `cupSublevel adj U x₀ h = {z | IsReachable adj x₀ z ∧ commHeight adj U x₀ z < h}`. -/
def cupSublevel [Fintype α] [DecidableEq α] (adj : α → α → Bool) (U : α → ℚ)
    (x₀ : α) (h : ℚ) : Finset α :=
  Finset.univ.filter fun z =>
    decide ((validWalksSet adj x₀ z).Nonempty) && decide (commHeight adj U x₀ z < h)

/-- **Cup Boundary Energy Theorem (`cupSublevel_boundary_height`):**
Every edge `(u, v)` exiting `cupSublevel adj U x₀ h` (`u ∈ C`, `v ∉ C`, `adj u v = true`) must
cross elevation at least `h`: specifically, `U u < h` and `h ≤ U v`. -/
theorem cupSublevel_boundary_height [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x₀ : α} {h : ℚ} {u v : α}
    (hu : u ∈ cupSublevel adj U x₀ h) (hv : v ∉ cupSublevel adj U x₀ h)
    (hadj : adj u v = true) :
    U u < h ∧ h ≤ U v := by
  simp only [cupSublevel, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, validWalksSet_nonempty_iff] at hu hv
  have hUu : U u < h := lt_of_le_of_lt (endpoints_le_commHeight U hu.1).2 hu.2
  have huv : IsReachable adj u v := ⟨[v], ⟨hadj, trivial⟩, rfl⟩
  have hxv : IsReachable adj x₀ v := by
    obtain ⟨s, hw, hl⟩ := hu.1
    exact ⟨s ++ [v], isWalk_append.mpr ⟨hw, hl ▸ ⟨hadj, trivial⟩⟩,
      by rw [walkLast_append, hl]; rfl⟩
  have hch_v : h ≤ commHeight adj U x₀ v := by
    by_contra hlt
    exact hv ⟨hxv, not_le.mp hlt⟩
  have hult := commHeight_ultrametric U hu.1 huv
  have hch_uv : commHeight adj U u v ≤ max (U u) (U v) := by
    have h := commHeight_le_of_walk U (adj := adj) (x := u) (y := v) (steps := [v])
      ⟨hadj, trivial⟩ rfl
    simpa [walkPeak] using h
  have hmax : max (commHeight adj U x₀ u) (commHeight adj U u v) < h → False := fun hlt => by
    linarith
  have hge_max : h ≤ max (commHeight adj U x₀ u) (max (U u) (U v)) := by
    have h1 : commHeight adj U x₀ v ≤ max (commHeight adj U x₀ u) (max (U u) (U v)) :=
      le_trans hult (max_le_max_left _ hch_uv)
    linarith
  have hUv : h ≤ U v := by
    rcases le_max_iff.mp hge_max with hbad | hmax2
    · exact False.elim (not_le_of_gt hu.2 hbad)
    · rcases le_max_iff.mp hmax2 with hbad | hgood
      · exact False.elim (not_le_of_gt hUu hbad)
      · exact hgood
  exact ⟨hUu, hUv⟩

/-- **Cup Depth Exclusion Theorem (`cupSublevel_no_lower_state`):**
If `h ≤ U x₀ + stateDepth adj U x₀`, then every state `z ∈ cupSublevel adj U x₀ h` satisfies
`U x₀ ≤ U z` (so `Disjoint (cupSublevel adj U x₀ h) (globalMinSet U)` when `x₀ ∉ globalMinSet U`). -/
theorem cupSublevel_no_lower_state [Fintype α] [DecidableEq α] {adj : α → α → Bool}
    (U : α → ℚ) {x₀ : α} {h : ℚ} (hh : h ≤ U x₀ + stateDepth adj U x₀)
    {z : α} (hz : z ∈ cupSublevel adj U x₀ h) :
    U x₀ ≤ U z := by
  simp only [cupSublevel, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, validWalksSet_nonempty_iff] at hz
  by_contra hlt
  have hUz_lt : U z < U x₀ := not_le.mp hlt
  have hz_tgt : z ∈ lowerEnergyTargets adj U x₀ := by
    simp only [lowerEnergyTargets, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq, validWalksSet_nonempty_iff]
    exact ⟨hUz_lt, hz.1⟩
  have hne : (lowerEnergyTargets adj U x₀).Nonempty := ⟨z, hz_tgt⟩
  have hdepth_le : stateDepth adj U x₀ ≤ commHeight adj U x₀ z - U x₀ := by
    unfold stateDepth
    simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le (f := fun w => commHeight adj U x₀ w - U x₀) hz_tgt
  linarith

end FreidlinWentzellPaths

/-! ## Section 2: Real Distributions, Metropolis Detailed Balance, & FW Capacity Bounds -/

section RealMarkovAndMetropolis

variable {α : Type} [Fintype α]

/-- Real-valued probability distribution on a finite type `α`. -/
structure RealDist (α : Type) [Fintype α] where
  -- Point mass function `α → ℝ`.
  p : α → ℝ
  -- Every point mass is nonnegative.
  nonneg : ∀ x : α, 0 ≤ p x
  -- Point masses sum to `1`.
  sum_one : ∑ x : α, p x = 1

/-- Extensionality for `RealDist α`. -/
@[ext] theorem RealDist.ext {P Q : RealDist α} (h : ∀ x, P.p x = Q.p x) : P = Q := by
  cases P; cases Q; simp only [RealDist.mk.injEq]; exact funext h

/-- Coercion embedding from `RatDist α` to `RealDist α`. -/
def ofRatDist (D : RatDist α) : RealDist α where
  p x := (D.p x : ℝ)
  nonneg x := by exact_mod_cast D.nonneg x
  sum_one := by exact_mod_cast D.sum_one

/-- Real-valued Dirac delta distribution supported at `x₀ : α`. -/
def realDirac [DecidableEq α] (x₀ : α) : RealDist α where
  p x := if x = x₀ then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

/-- Uniform `RealDist α` over nonempty finite `α`. -/
noncomputable def realUnif [Nonempty α] : RealDist α where
  p _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hpos]

/-- Real-valued expectation `E_D[f]`. -/
def realExpect (D : RealDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, D.p x * f x

/-- Real-valued probability of a subset `S : Finset α`. -/
def realProbSet (D : RealDist α) (S : Finset α) : ℝ :=
  ∑ x ∈ S, D.p x

/-- Real-valued variance `Var_D(f) = E_D[(f - E_D[f])²]`. -/
def realVariance (D : RealDist α) (f : α → ℝ) : ℝ :=
  realExpect D (fun x => (f x - realExpect D f) ^ 2)

/-- Real-valued one-step pushforward `ν K` along a Markov kernel `K : α → RealDist α`. -/
def realMarkovStep (K : α → RealDist α) (ν : RealDist α) : RealDist α where
  p y := ∑ x : α, ν.p x * (K x).p y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (ν.nonneg x) ((K x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ x : α, ∑ y : α, ν.p x * (K x).p y = ν.p x := fun x => by
      rw [← Finset.mul_sum, (K x).sum_one, mul_one]
    simp_rw [h1, ν.sum_one]

/-- Point mass of `realMarkovStep`. -/
@[simp] theorem realMarkovStep_apply (K : α → RealDist α) (ν : RealDist α) (y : α) :
    (realMarkovStep K ν).p y = ∑ x : α, ν.p x * (K x).p y := rfl

/-- Real-valued Markov operator `(P f)(x) = ∑ y, K(x, y) f(y)`. -/
def realApplyKernel (K : α → RealDist α) (f : α → ℝ) (x : α) : ℝ :=
  realExpect (K x) f

/-- `L²(π)` inner product over `ℝ`. -/
def realL2Inner (π : RealDist α) (f g : α → ℝ) : ℝ :=
  ∑ x : α, π.p x * f x * g x

/-- Detailed balance (reversibility) for real Markov kernels. -/
def RealIsReversible (K : α → RealDist α) (π : RealDist α) : Prop :=
  ∀ x y : α, π.p x * (K x).p y = π.p y * (K y).p x

/-- Stationarity of `π` under real Markov kernel `K`. -/
def RealIsStationary (K : α → RealDist α) (π : RealDist α) : Prop :=
  realMarkovStep K π = π

/-- Detailed balance implies stationarity over `ℝ`. -/
theorem realReversible_implies_stationary {K : α → RealDist α} {π : RealDist α}
    (hrev : RealIsReversible K π) : RealIsStationary K π := by
  ext y
  simp only [realMarkovStep_apply]
  have h1 : ∑ x : α, π.p x * (K x).p y = ∑ x : α, π.p y * (K y).p x :=
    Finset.sum_congr rfl fun x _ => hrev x y
  rw [h1, ← Finset.mul_sum, (K y).sum_one, mul_one]

/-- Real-valued `L²(π)` Dirichlet form `ℰ_K(f, f)`. -/
noncomputable def realDirichletForm (K : α → RealDist α) (π : RealDist α) (f : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2

/-- Nonnegativity of `realDirichletForm`. -/
theorem realDirichletForm_nonneg (K : α → RealDist α) (π : RealDist α) (f : α → ℝ) :
    0 ≤ realDirichletForm K π f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _))

/-- Real-valued spectral gap `γ` (`γ · Var_π(f) ≤ ℰ_K(f, f)`). -/
def RealSpectralGap (K : α → RealDist α) (π : RealDist α) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, γ * realVariance π f ≤ realDirichletForm K π f

/-- Positive semidefiniteness of `K` in `L²(π)` over `ℝ`. -/
def RealIsPSDKernel (K : α → RealDist α) (π : RealDist α) : Prop :=
  ∀ f : α → ℝ, 0 ≤ realL2Inner π f (realApplyKernel K f)

/-- Absolute continuity `ν ≪ π` for `RealDist α`. -/
def RealAbsCont (ν π : RealDist α) : Prop :=
  ∀ x : α, π.p x = 0 → ν.p x = 0

/-- Relative density `ν(x) / π(x)` for `RealDist α`. -/
noncomputable def realRelDensity (ν π : RealDist α) (x : α) : ℝ :=
  if π.p x = 0 then 0 else ν.p x / π.p x

/-- Real-valued `χ²` divergence `χ²(ν ‖ π) = Var_π(ν / π)`. -/
noncomputable def realChiSqDist (ν π : RealDist α) : ℝ :=
  realVariance π (realRelDensity ν π)

/-- Real-valued total variation distance `d_TV(ν, π) = (1 / 2) ∑_x |ν(x) - π(x)|`. -/
noncomputable def realTVDist (ν π : RealDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |ν.p x - π.p x|

/-- Nonnegativity of `realChiSqDist`. -/
theorem realChiSqDist_nonneg (ν π : RealDist α) : 0 ≤ realChiSqDist ν π :=
  Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _)

/-- Nonnegativity of `realTVDist`. -/
theorem realTVDist_nonneg (ν π : RealDist α) : 0 ≤ realTVDist ν π :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Real-valued `L²(π)` lazy kernel `K_lazy = (1 / 2) I + (1 / 2) K`. -/
noncomputable def realLazyKernel [DecidableEq α] (K : α → RealDist α) (x : α) : RealDist α where
  p y := (1 / 2 : ℝ) * (realDirac x).p y + (1 / 2 : ℝ) * (K x).p y
  nonneg y := add_nonneg (mul_nonneg (by norm_num) ((realDirac x).nonneg y))
    (mul_nonneg (by norm_num) ((K x).nonneg y))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (realDirac x).sum_one, (K x).sum_one]
    norm_num

/-- Lazification preserves reversibility over `ℝ`. -/
theorem realLazyKernel_reversible [DecidableEq α] {K : α → RealDist α} {π : RealDist α}
    (hrev : RealIsReversible K π) : RealIsReversible (realLazyKernel K) π := fun x y => by
  simp only [realLazyKernel, realDirac]
  by_cases h : x = y
  · subst h; ring
  · have h' : y ≠ x := Ne.symm h
    simp only [h, h', ↓reduceIte, mul_zero, zero_add]
    have hr := hrev x y
    linarith

/-- Every lazy reversible real kernel is positive semidefinite in `L²(π)`. -/
theorem realLazyKernel_psd [DecidableEq α] {K : α → RealDist α} {π : RealDist α}
    (hrev : RealIsReversible K π) : RealIsPSDKernel (realLazyKernel K) π := by
  intro f
  have hsum_nn : 0 ≤ ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
  have hexp : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 =
      4 * realL2Inner π f (realApplyKernel (realLazyKernel K) f) := by
    have h1 : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 =
        (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2) +
        (∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2) +
        2 * (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y) := by
      have hinner : ∀ x : α, ∑ y : α, π.p x * (K x).p y * (f x + f y) ^ 2 =
          (∑ y : α, π.p x * (K x).p y * f x ^ 2) +
          (∑ y : α, π.p x * (K x).p y * f y ^ 2) +
          (∑ y : α, 2 * (π.p x * (K x).p y * f x * f y)) := fun x => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfx : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2 = realL2Inner π f f := by
      unfold realL2Inner
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpull : ∑ y : α, π.p x * (K x).p y * f x ^ 2 =
          (π.p x * f x ^ 2) * ∑ y : α, (K x).p y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hpull, (K x).sum_one, mul_one]; ring
    have hfy : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2 = realL2Inner π f f := by
      rw [Finset.sum_comm]
      have hsw : ∑ y : α, ∑ x : α, π.p x * (K x).p y * f y ^ 2 =
          ∑ y : α, ∑ x : α, π.p y * (K y).p x * f y ^ 2 :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hrev x y]
      rw [hsw]; exact hfx
    have hcross : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y =
        realL2Inner π f (realApplyKernel K f) := by
      unfold realL2Inner realApplyKernel realExpect
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    have hlazy : realL2Inner π f (realApplyKernel (realLazyKernel K) f) =
        (1 / 2 : ℝ) * realL2Inner π f f + (1 / 2 : ℝ) * realL2Inner π f (realApplyKernel K f) := by
      unfold realL2Inner realApplyKernel realExpect realLazyKernel
      have hinner : ∀ x : α,
          ∑ y : α, ((1 / 2 : ℝ) * (realDirac x).p y + (1 / 2 : ℝ) * (K x).p y) * f y =
            (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * ∑ y : α, (K x).p y * f y := fun x => by
        have hsplit : ∀ y : α,
            ((1 / 2 : ℝ) * (realDirac x).p y + (1 / 2 : ℝ) * (K x).p y) * f y =
              (1 / 2 : ℝ) * ((realDirac x).p y * f y) + (1 / 2 : ℝ) * ((K x).p y * f y) :=
          fun y => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hd : ∑ y : α, (realDirac x).p y * f y = f x := by
          simp [realDirac]
        rw [hd]
      simp_rw [hinner]
      have hsum : ∀ x : α,
          π.p x * f x * ((1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * ∑ y : α, (K x).p y * f y) =
            (1 / 2 : ℝ) * (π.p x * f x * f x) +
              (1 / 2 : ℝ) * (π.p x * f x * ∑ y : α, (K x).p y * f y) := fun x => by ring
      simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hfx, hfy, hcross, hlazy]
    ring
  linarith

/-- Lazification halves the real Dirichlet form and spectral gap. -/
theorem realLazyKernel_spectralGap [DecidableEq α] {K : α → RealDist α} {π : RealDist α} {γ : ℝ}
    (hgap : RealSpectralGap K π γ) : RealSpectralGap (realLazyKernel K) π (γ / 2) := by
  intro f
  have hdir : realDirichletForm (realLazyKernel K) π f = (1 / 2 : ℝ) * realDirichletForm K π f := by
    unfold realDirichletForm realLazyKernel realDirac
    have hterm : ∀ x y : α,
        π.p x * ((1 / 2 : ℝ) * (if y = x then 1 else 0) + (1 / 2 : ℝ) * (K x).p y) *
          (f x - f y) ^ 2 =
        (1 / 2 : ℝ) * (π.p x * (K x).p y * (f x - f y) ^ 2) := fun x y => by
      by_cases h : y = x
      · subst h; simp
      · simp [h]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hdir]
  linarith [hgap f]

/-- Self-adjointness of any real reversible kernel in `L²(π)`. -/
theorem realReversible_self_adjoint {K : α → RealDist α} {π : RealDist α}
    (hrev : RealIsReversible K π) (f g : α → ℝ) :
    realL2Inner π f (realApplyKernel K g) = realL2Inner π (realApplyKernel K f) g := by
  unfold realL2Inner realApplyKernel realExpect
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  calc
    π.p x * f x * ((K x).p y * g y) = (π.p x * (K x).p y) * (f x * g y) := by ring
    _ = (π.p y * (K y).p x) * (f x * g y) := by rw [hrev x y]
    _ = π.p y * ((K y).p x * f x) * g y := by ring

/-- Exact identity `ℰ_K(f, f) = ⟨f, f⟩_π - ⟨f, P f⟩_π` over `ℝ`. -/
theorem realDirichletForm_eq_inner_sub {K : α → RealDist α} {π : RealDist α}
    (hrev : RealIsReversible K π) (f : α → ℝ) :
    realDirichletForm K π f = realL2Inner π f f - realL2Inner π f (realApplyKernel K f) := by
  unfold realDirichletForm realL2Inner realApplyKernel realExpect
  have hexp : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2 =
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2) +
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2) -
      2 * (∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y) := by
    have hinner : ∀ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2 =
        (∑ y : α, π.p x * (K x).p y * f x ^ 2) +
        (∑ y : α, π.p x * (K x).p y * f y ^ 2) -
        (∑ y : α, 2 * (π.p x * (K x).p y * f x * f y)) := fun x => by
      have hterm : ∀ y : α, π.p x * (K x).p y * (f x - f y) ^ 2 =
          π.p x * (K x).p y * f x ^ 2 + π.p x * (K x).p y * f y ^ 2 -
            2 * (π.p x * (K x).p y * f x * f y) := fun y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfx : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x ^ 2 = ∑ x : α, π.p x * f x * f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpull : ∑ y : α, π.p x * (K x).p y * f x ^ 2 =
        (π.p x * f x ^ 2) * ∑ y : α, (K x).p y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, (K x).sum_one, mul_one]; ring
  have hfy : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f y ^ 2 = ∑ x : α, π.p x * f x * f x := by
    rw [Finset.sum_comm]
    have hsw : ∑ y : α, ∑ x : α, π.p x * (K x).p y * f y ^ 2 =
        ∑ y : α, ∑ x : α, π.p y * (K y).p x * f y ^ 2 :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hrev x y]
    rw [hsw]; exact hfx
  have hcross : ∑ x : α, ∑ y : α, π.p x * (K x).p y * f x * f y =
      ∑ x : α, π.p x * f x * ∑ y : α, (K x).p y * f y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hexp, hfx, hfy, hcross]
  ring

/-- Jensen / Cauchy–Schwarz contraction `⟨P f, P f⟩_π ≤ ⟨f, f⟩_π` under stationarity over `ℝ`. -/
theorem realL2Inner_applyKernel_le {K : α → RealDist α} {π : RealDist α}
    (hstat : RealIsStationary K π) (f : α → ℝ) :
    realL2Inner π (realApplyKernel K f) (realApplyKernel K f) ≤ realL2Inner π f f := by
  have hstep : ∀ x : α, (realApplyKernel K f x) ^ 2 ≤
      realApplyKernel K (fun y => f y ^ 2) x := fun x => by
    have hv : 0 ≤ realVariance (K x) f :=
      Finset.sum_nonneg fun y _ => mul_nonneg ((K x).nonneg y) (sq_nonneg _)
    have hexp : realVariance (K x) f =
        realExpect (K x) (fun y => f y ^ 2) - (realExpect (K x) f) ^ 2 := by
      unfold realVariance realExpect
      dsimp only
      have h1 : ∀ y : α, (K x).p y * (f y - ∑ z, (K x).p z * f z) ^ 2 =
          (K x).p y * f y ^ 2 - 2 * (∑ z, (K x).p z * f z) * ((K x).p y * f y) +
          (K x).p y * (∑ z, (K x).p z * f z) ^ 2 := fun y => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, (K x).sum_one]
      ring
    unfold realApplyKernel
    linarith
  have hstat_exp : realExpect π (realApplyKernel K (fun y => f y ^ 2)) =
      realExpect π (fun y => f y ^ 2) := by
    unfold realExpect realApplyKernel
    have hmul0 : ∀ x : α, π.p x * ∑ y : α, (K x).p y * f y ^ 2 =
        ∑ y : α, π.p x * ((K x).p y * f y ^ 2) := fun x => Finset.mul_sum _ _ _
    change ∑ x : α, π.p x * ∑ y : α, (K x).p y * f y ^ 2 = _
    simp_rw [hmul0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpy : ∑ x : α, π.p x * (K x).p y = π.p y := by
      simpa [realMarkovStep_apply] using congrArg (fun D : RealDist α => D.p y) hstat
    calc
      ∑ x : α, π.p x * ((K x).p y * f y ^ 2)
          = (∑ x : α, π.p x * (K x).p y) * f y ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = π.p y * f y ^ 2 := by rw [hpy]
  calc
    realL2Inner π (realApplyKernel K f) (realApplyKernel K f)
        = realExpect π (fun x => (realApplyKernel K f x) ^ 2) := by
          unfold realL2Inner realExpect; refine Finset.sum_congr rfl fun x _ => by ring
    _ ≤ realExpect π (realApplyKernel K (fun y => f y ^ 2)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (π.nonneg x)
    _ = realExpect π (fun y => f y ^ 2) := hstat_exp
    _ = realL2Inner π f f := by
          unfold realL2Inner realExpect; refine Finset.sum_congr rfl fun x _ => by ring

/-- One-step `χ²` contraction for reversible PSD Markov chains over `ℝ`. -/
theorem realChiSq_step_contraction {K : α → RealDist α} {ν π : RealDist α} {γ : ℝ}
    (hrev : RealIsReversible K π) (hpsd : RealIsPSDKernel K π) (hgap : RealSpectralGap K π γ)
    (hac : RealAbsCont ν π) :
    realChiSqDist (realMarkovStep K ν) π ≤ (1 - γ) * realChiSqDist ν π := by
  have hstat := realReversible_implies_stationary hrev
  have hac' : RealAbsCont (realMarkovStep K ν) π := fun y hpy => by
    simp only [realMarkovStep_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hpx : π.p x = 0
    · rw [hac x hpx, zero_mul]
    · have hmul : π.p x * (K x).p y = 0 := by rw [hrev x y, hpy, zero_mul]
      rw [(mul_eq_zero.mp hmul).resolve_left hpx, mul_zero]
  have hexp_rel : ∀ {μ : RealDist α}, RealAbsCont μ π → realExpect π (realRelDensity μ π) = 1 :=
    fun {μ} hμ => by
      unfold realExpect realRelDensity
      have hterm : ∀ x : α, π.p x * (if π.p x = 0 then 0 else μ.p x / π.p x) = μ.p x := fun x => by
        by_cases h : π.p x = 0
        · simp [h, hμ x h]
        · simp [h, mul_div_cancel₀ _ h]
      simp_rw [hterm, μ.sum_one]
  have hrel_step : ∀ y : α, π.p y ≠ 0 →
      realRelDensity (realMarkovStep K ν) π y = realApplyKernel K (realRelDensity ν π) y :=
    fun y hpy => by
      unfold realRelDensity realApplyKernel realExpect
      simp only [hpy, ↓reduceIte, realMarkovStep_apply]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hpx : π.p x = 0
      · simp [hpx, hac x hpx]
      · simp only [hpx, ↓reduceIte]
        rw [div_eq_iff hpy]
        calc
          ν.p x * (K x).p y = (ν.p x / π.p x) * (π.p x * (K x).p y) := by field_simp [hpx]
          _ = (ν.p x / π.p x) * (π.p y * (K y).p x) := by rw [hrev x y]
          _ = (K y).p x * (ν.p x / π.p x) * π.p y := by ring
  have hstat_exp : ∀ f : α → ℝ, realExpect π (realApplyKernel K f) = realExpect π f := fun f => by
    unfold realApplyKernel realExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpy : ∑ x : α, π.p x * (K x).p y = π.p y := by
      simpa [realMarkovStep_apply] using congrArg (fun D : RealDist α => D.p y) hstat
    calc
      ∑ x : α, π.p x * ((K x).p y * f y)
          = (∑ x : α, π.p x * (K x).p y) * f y := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = π.p y * f y := by rw [hpy]
  have hvar_eq : realChiSqDist (realMarkovStep K ν) π =
      realVariance π (realApplyKernel K (realRelDensity ν π)) := by
    unfold realChiSqDist realVariance
    rw [hexp_rel hac', hstat_exp, hexp_rel hac]
    refine Finset.sum_congr rfl fun y _ => ?_
    change π.p y * (realRelDensity (realMarkovStep K ν) π y - 1) ^ 2 =
      π.p y * (realApplyKernel K (realRelDensity ν π) y - 1) ^ 2
    by_cases hpy : π.p y = 0
    · simp [hpy]
    · rw [hrel_step y hpy]
  rw [hvar_eq]
  let f := realRelDensity ν π
  let g : α → ℝ := fun x => f x - realExpect π f
  have hPg : realApplyKernel K g = fun x => realApplyKernel K f x - realExpect π f := by
    funext x; unfold realApplyKernel realExpect g
    change ∑ y : α, (K x).p y * (f y - ∑ z : α, π.p z * f z) =
      (∑ y : α, (K x).p y * f y) - ∑ z : α, π.p z * f z
    have h1 : ∀ y : α, (K x).p y * (f y - ∑ z, π.p z * f z) =
        (K x).p y * f y - (K x).p y * ∑ z, π.p z * f z := fun y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [(K x).sum_one, one_mul]
  have hvar_f : realVariance π f = realL2Inner π g g := by
    unfold realVariance realL2Inner g realExpect
    refine Finset.sum_congr rfl fun x _ => by ring
  have hvar_Pf : realVariance π (realApplyKernel K f) =
      realL2Inner π (realApplyKernel K g) (realApplyKernel K g) := by
    unfold realVariance
    rw [hstat_exp f, hPg]
    unfold realExpect realL2Inner
    refine Finset.sum_congr rfl fun x _ => by ring
  have hdir_g : realDirichletForm K π g = realDirichletForm K π f := by
    unfold realDirichletForm g
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hgap_g : γ * realL2Inner π g g ≤ realL2Inner π g g - realL2Inner π g (realApplyKernel K g) := by
    rw [← realDirichletForm_eq_inner_sub hrev g, hdir_g, ← hvar_f]
    exact hgap f
  have hpsd_sq : realL2Inner π (realApplyKernel K g) (realApplyKernel K g) ≤
      realL2Inner π g (realApplyKernel K g) := by
    let h := realApplyKernel K g
    let Ph := realApplyKernel K h
    have hdiff_nn : 0 ≤ realL2Inner π (fun x => g x - h x)
        (realApplyKernel K (fun x => g x - h x)) := hpsd (fun x => g x - h x)
    have hPdiff : realApplyKernel K (fun x => g x - h x) = fun x => h x - Ph x := by
      funext x; unfold realApplyKernel realExpect h Ph
      change ∑ y : α, (K x).p y * (g y - ∑ z, (K y).p z * g z) =
        (∑ y : α, (K x).p y * g y) - ∑ y : α, (K x).p y * ∑ z, (K y).p z * g z
      have hterm : ∀ y : α, (K x).p y * (g y - ∑ z, (K y).p z * g z) =
          (K x).p y * g y - (K x).p y * ∑ z, (K y).p z * g z := fun y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib]
    have hexpand : realL2Inner π (fun x => g x - h x) (fun x => h x - Ph x) =
        realL2Inner π g h - realL2Inner π g Ph - realL2Inner π h h + realL2Inner π h Ph := by
      unfold realL2Inner
      have hterm : ∀ x : α, π.p x * (g x - h x) * (h x - Ph x) =
          π.p x * g x * h x - π.p x * g x * Ph x - π.p x * h x * h x +
            π.p x * h x * Ph x := fun x => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hgPh : realL2Inner π g Ph = realL2Inner π h h := by
      simpa [h, Ph] using realReversible_self_adjoint hrev g h
    have hcs : realL2Inner π h Ph ≤ (1 / 2 : ℝ) * (realL2Inner π h h + realL2Inner π Ph Ph) := by
      have hsq : 0 ≤ realL2Inner π (fun x => h x - Ph x) (fun x => h x - Ph x) := by
        unfold realL2Inner
        exact Finset.sum_nonneg fun x _ => by
          have : π.p x * (h x - Ph x) * (h x - Ph x) = π.p x * (h x - Ph x) ^ 2 := by ring
          rw [this]; exact mul_nonneg (π.nonneg x) (sq_nonneg _)
      have hsub : realL2Inner π (fun x => h x - Ph x) (fun x => h x - Ph x) =
          realL2Inner π h h - 2 * realL2Inner π h Ph + realL2Inner π Ph Ph := by
        unfold realL2Inner
        have hterm : ∀ x : α, π.p x * (h x - Ph x) * (h x - Ph x) =
            π.p x * h x * h x - 2 * (π.p x * h x * Ph x) + π.p x * Ph x * Ph x :=
          fun x => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hPh_le : realL2Inner π Ph Ph ≤ realL2Inner π h h := realL2Inner_applyKernel_le hstat h
    rw [hPdiff, hexpand, hgPh] at hdiff_nn
    linarith
  rw [hvar_Pf]
  have hid : realChiSqDist ν π = realL2Inner π g g := hvar_f
  rw [hid]
  linarith

/-- Cauchy–Schwarz TV–`χ²` inequality over `ℝ`: `4 · d_TV(ν, π)² ≤ χ²(ν ‖ π)`. -/
theorem four_mul_realTVDist_sq_le_realChiSqDist {ν π : RealDist α} (hac : RealAbsCont ν π) :
    4 * (realTVDist ν π) ^ 2 ≤ realChiSqDist ν π := by
  have hexp_rel : realExpect π (realRelDensity ν π) = 1 := by
    unfold realExpect realRelDensity
    have hterm : ∀ x : α, π.p x * (if π.p x = 0 then 0 else ν.p x / π.p x) = ν.p x := fun x => by
      by_cases h : π.p x = 0
      · simp [h, hac x h]
      · simp [h, mul_div_cancel₀ _ h]
    simp_rw [hterm, ν.sum_one]
  have hchi : realChiSqDist ν π = ∑ x : α, π.p x * (realRelDensity ν π x - 1) ^ 2 := by
    unfold realChiSqDist realVariance
    rw [hexp_rel]; rfl
  have hl1 : ∑ x : α, |ν.p x - π.p x| = ∑ x : α, π.p x * |realRelDensity ν π x - 1| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hpx : π.p x = 0
    · simp [hpx, hac x hpx]
    · have hpos : 0 < π.p x := lt_of_le_of_ne (π.nonneg x) (Ne.symm hpx)
      unfold realRelDensity
      simp only [hpx, ↓reduceIte]
      rw [show ν.p x / π.p x - 1 = (ν.p x - π.p x) / π.p x by field_simp [hpx],
        abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpx]
  have hv : 0 ≤ realVariance π (fun x => |realRelDensity ν π x - 1|) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _)
  have hexp_sq : realVariance π (fun x => |realRelDensity ν π x - 1|) =
      (∑ x : α, π.p x * (realRelDensity ν π x - 1) ^ 2) -
      (∑ x : α, π.p x * |realRelDensity ν π x - 1|) ^ 2 := by
    unfold realVariance realExpect
    change ∑ x : α, π.p x * (|realRelDensity ν π x - 1| -
        ∑ y : α, π.p y * |realRelDensity ν π y - 1|) ^ 2 = _
    have h1 : ∀ x : α,
        π.p x * (|realRelDensity ν π x - 1| - ∑ y, π.p y * |realRelDensity ν π y - 1|) ^ 2 =
        π.p x * (realRelDensity ν π x - 1) ^ 2 -
        2 * (∑ y, π.p y * |realRelDensity ν π y - 1|) *
          (π.p x * |realRelDensity ν π x - 1|) +
        π.p x * (∑ y, π.p y * |realRelDensity ν π y - 1|) ^ 2 := fun x => by
      have hsq : |realRelDensity ν π x - 1| ^ 2 = (realRelDensity ν π x - 1) ^ 2 := sq_abs _
      calc
        π.p x * (|realRelDensity ν π x - 1| - ∑ y, π.p y * |realRelDensity ν π y - 1|) ^ 2
            = π.p x * (|realRelDensity ν π x - 1| ^ 2 -
                2 * (∑ y, π.p y * |realRelDensity ν π y - 1|) * |realRelDensity ν π x - 1| +
                (∑ y, π.p y * |realRelDensity ν π y - 1|) ^ 2) := by ring
        _ = _ := by rw [hsq]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, π.sum_one]
    ring
  have hcs : (∑ x : α, |ν.p x - π.p x|) ^ 2 ≤ realChiSqDist ν π := by
    rw [hl1, hchi]; linarith
  unfold realTVDist
  linarith

/-- Gibbs partition function `Z(β) = ∑_x exp(-β · U(x))`. -/
noncomputable def gibbsPartitionFnR (U : α → ℝ) (β : ℝ) : ℝ :=
  ∑ x : α, Real.exp (-β * U x)

/-- Strict positivity of `gibbsPartitionFnR` on nonempty finite `α`. -/
theorem gibbsPartitionFnR_pos [Nonempty α] (U : α → ℝ) (β : ℝ) : 0 < gibbsPartitionFnR U β := by
  let x₀ := Classical.arbitrary α
  exact lt_of_lt_of_le (Real.exp_pos (-β * U x₀))
    (Finset.single_le_sum (fun x _ => le_of_lt (Real.exp_pos (-β * U x))) (Finset.mem_univ x₀))

/-- Finite-temperature Gibbs distribution `π_β(x) = exp(-β · U(x)) / Z(β)`. -/
noncomputable def gibbsRealDist [Nonempty α] (U : α → ℝ) (β : ℝ) : RealDist α where
  p x := Real.exp (-β * U x) / gibbsPartitionFnR U β
  nonneg x := div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (gibbsPartitionFnR_pos U β))
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (gibbsPartitionFnR_pos U β))

/-- **Discrete Metropolis Transition Kernel (`metropolisRealKernel Q U β`):**
Given proposal `Q : α → RatDist α`, potential `U : α → ℝ`, and inverse temperature `β : ℝ`,
proposes `y ~ Q(x)` and accepts `y ≠ x` with probability `min 1 (exp(-β · (U(y) - U(x))))`. -/
noncomputable def metropolisRealKernel [DecidableEq α] (Q : α → RatDist α) (U : α → ℝ) (β : ℝ)
    (x : α) : RealDist α where
  p y := if y = x then
      1 - ∑ z ∈ Finset.univ.erase x, ((Q x).p z : ℝ) * min 1 (Real.exp (-β * (U z - U x)))
    else
      ((Q x).p y : ℝ) * min 1 (Real.exp (-β * (U y - U x)))
  nonneg y := by
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte]
      have hle1 : ∑ z ∈ Finset.univ.erase x,
          ((Q x).p z : ℝ) * min 1 (Real.exp (-β * (U z - U x))) ≤
          ∑ z ∈ Finset.univ.erase x, ((Q x).p z : ℝ) :=
        Finset.sum_le_sum fun z _ => mul_le_of_le_one_right
          (by exact_mod_cast (Q x).nonneg z) (min_le_left _ _)
      have hle2 : ∑ z ∈ Finset.univ.erase x, ((Q x).p z : ℝ) ≤ ∑ z : α, ((Q x).p z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun z _ _ => by exact_mod_cast (Q x).nonneg z)
      have hsum : (∑ z : α, ((Q x).p z : ℝ)) = 1 := by exact_mod_cast (Q x).sum_one
      linarith
    · simp only [hy, ↓reduceIte]
      exact mul_nonneg (by exact_mod_cast (Q x).nonneg y)
        (le_min (by norm_num) (le_of_lt (Real.exp_pos _)))
  sum_one := by
    have hu : (Finset.univ : Finset α) = insert x (Finset.univ.erase x) := by
      ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase]; tauto
    nth_rw 1 [hu]
    rw [Finset.sum_insert (Finset.notMem_erase x _)]
    simp only [↓reduceIte]
    have hsub : ∑ y ∈ Finset.univ.erase x,
        (if y = x then
          1 - ∑ z ∈ Finset.univ.erase x, ((Q x).p z : ℝ) * min 1 (Real.exp (-β * (U z - U x)))
         else ((Q x).p y : ℝ) * min 1 (Real.exp (-β * (U y - U x)))) =
        ∑ y ∈ Finset.univ.erase x, ((Q x).p y : ℝ) * min 1 (Real.exp (-β * (U y - U x))) :=
      Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
    rw [hsub]
    ring

/-- **Exact Detailed Balance of `metropolisRealKernel` (`metropolisRealKernel_reversible`):**
Whenever `Q` is symmetric (`(Q x).p y = (Q y).p x`), `metropolisRealKernel Q U β` is reversible
with respect to `gibbsRealDist U β`. -/
theorem metropolisRealKernel_reversible [DecidableEq α] [Nonempty α]
    {Q : α → RatDist α} (hsym : ∀ x y : α, (Q x).p y = (Q y).p x) (U : α → ℝ) (β : ℝ) :
    RealIsReversible (metropolisRealKernel Q U β) (gibbsRealDist U β) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [gibbsRealDist, metropolisRealKernel, hyx, hxy, ↓reduceIte]
    have hQ : ((Q x).p y : ℝ) = ((Q y).p x : ℝ) := by exact_mod_cast hsym x y
    have hmin_eq : Real.exp (-β * U x) * min 1 (Real.exp (-β * (U y - U x))) =
        Real.exp (-β * U y) * min 1 (Real.exp (-β * (U x - U y))) := by
      have hx_pos : 0 < Real.exp (-β * U x) := Real.exp_pos _
      have hy_pos : 0 < Real.exp (-β * U y) := Real.exp_pos _
      rw [mul_min_of_nonneg _ _ (le_of_lt hx_pos), mul_min_of_nonneg _ _ (le_of_lt hy_pos),
        mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
      have he1 : -β * U x + -β * (U y - U x) = -β * U y := by ring
      have he2 : -β * U y + -β * (U x - U y) = -β * U x := by ring
      rw [he1, he2, min_comm]
    have hleft : (Real.exp (-β * U x) / gibbsPartitionFnR U β) *
        (((Q x).p y : ℝ) * min 1 (Real.exp (-β * (U y - U x)))) =
        (((Q x).p y : ℝ) / gibbsPartitionFnR U β) *
          (Real.exp (-β * U x) * min 1 (Real.exp (-β * (U y - U x)))) := by ring
    have hright : (Real.exp (-β * U y) / gibbsPartitionFnR U β) *
        (((Q y).p x : ℝ) * min 1 (Real.exp (-β * (U x - U y)))) =
        (((Q x).p y : ℝ) / gibbsPartitionFnR U β) *
          (Real.exp (-β * U y) * min 1 (Real.exp (-β * (U x - U y)))) := by
      rw [hQ]; ring
    rw [hleft, hright, hmin_eq]

/-- **Arrhenius Conductance Identity (`metropolisRealKernel_conductance_identity`):**
For `x ≠ y` and `0 ≤ β`,
`π_β(x) M_β(x, y) = (Q(x, y) / Z(β)) · exp(-β · max(U x, U y))`. -/
theorem metropolisRealKernel_conductance_identity [DecidableEq α] [Nonempty α]
    (Q : α → RatDist α) (U : α → ℝ) {β : ℝ} (hβ : 0 ≤ β) {x y : α} (hne : x ≠ y) :
    (gibbsRealDist U β).p x * (metropolisRealKernel Q U β x).p y =
      (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * max (U x) (U y)) := by
  have hyx : y ≠ x := Ne.symm hne
  simp only [gibbsRealDist, metropolisRealKernel, hyx, ↓reduceIte]
  have hmin : Real.exp (-β * U x) * min 1 (Real.exp (-β * (U y - U x))) =
      Real.exp (-β * max (U x) (U y)) := by
    by_cases h : U x ≤ U y
    · have hle : -β * (U y - U x) ≤ 0 := by nlinarith
      have hexp_le : Real.exp (-β * (U y - U x)) ≤ 1 := Real.exp_le_one_iff.mpr hle
      rw [min_eq_right hexp_le, max_eq_right h, ← Real.exp_add]
      congr 1; ring
    · have h' : U y ≤ U x := le_of_lt (not_le.mp h)
      have hge : 0 ≤ -β * (U y - U x) := by nlinarith
      have hexp_ge : 1 ≤ Real.exp (-β * (U y - U x)) := Real.one_le_exp hge
      rw [min_eq_left hexp_ge, max_eq_left h', mul_one]
  calc
    (Real.exp (-β * U x) / gibbsPartitionFnR U β) *
        (((Q x).p y : ℝ) * min 1 (Real.exp (-β * (U y - U x))))
        = (((Q x).p y : ℝ) / gibbsPartitionFnR U β) *
            (Real.exp (-β * U x) * min 1 (Real.exp (-β * (U y - U x)))) := by ring
    _ = (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * max (U x) (U y)) := by
          rw [hmin]

/-- Real indicator function `1_S : α → ℝ`. -/
def indFinsetR [DecidableEq α] (S : Finset α) (x : α) : ℝ :=
  if x ∈ S then 1 else 0

/-- **Freidlin–Wentzell Cup-Cut Upper Bound (`fw_cut_dirichlet_exp_le`):**
Let `C = cupSublevel adj Uq x₀ h` and suppose `Q` is symmetric and supported on `adj`
(`x ≠ y → 0 < (Q x).p y → adj x y = true`). Then for all `β ≥ 0`:
`ℰ_{M_β}(1_C, 1_C) ≤ ((Fintype.card α : ℝ) / Z(β)) · exp(-β · h)`. -/
theorem fw_cut_dirichlet_exp_le [DecidableEq α] [Nonempty α]
    {adj : α → α → Bool} {Q : α → RatDist α}
    (hsym : ∀ x y : α, (Q x).p y = (Q y).p x)
    (hsupp : ∀ x y : α, x ≠ y → 0 < (Q x).p y → adj x y = true)
    (Uq : α → ℚ) (x₀ : α) (h : ℚ) {β : ℝ} (hβ : 0 ≤ β) :
    let C := cupSublevel adj Uq x₀ h
    let U : α → ℝ := fun z => (Uq z : ℝ)
    realDirichletForm (metropolisRealKernel Q U β) (gibbsRealDist U β) (indFinsetR C) ≤
      ((Fintype.card α : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) := by
  intro C U
  have hrev := metropolisRealKernel_reversible hsym U β
  have hZpos : 0 < gibbsPartitionFnR U β := gibbsPartitionFnR_pos U β
  have hsplit : realDirichletForm (metropolisRealKernel Q U β) (gibbsRealDist U β) (indFinsetR C) =
      ∑ x ∈ C, ∑ y ∈ Finset.univ \ C,
        (gibbsRealDist U β).p x * (metropolisRealKernel Q U β x).p y := by
    let M := metropolisRealKernel Q U β
    let π := gibbsRealDist U β
    have h1 : ∀ x y : α, π.p x * (M x).p y * (indFinsetR C x - indFinsetR C y) ^ 2 =
        (if x ∈ C ∧ y ∉ C then π.p x * (M x).p y else 0) +
        (if x ∉ C ∧ y ∈ C then π.p x * (M x).p y else 0) := fun x y => by
      unfold indFinsetR
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy]
    have h2 : ∑ x : α, ∑ y : α, (if x ∉ C ∧ y ∈ C then π.p x * (M x).p y else 0) =
        ∑ x : α, ∑ y : α, (if x ∈ C ∧ y ∉ C then π.p x * (M x).p y else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hr : π.p y * (M y).p x = π.p x * (M x).p y := hrev y x
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy, hr]
    unfold realDirichletForm
    change (1 / 2 : ℝ) * ∑ x, ∑ y, π.p x * (M x).p y * (indFinsetR C x - indFinsetR C y) ^ 2 = _
    simp_rw [h1, Finset.sum_add_distrib]
    rw [h2]
    have hdbl : (1 / 2 : ℝ) *
        ((∑ x : α, ∑ y : α, if x ∈ C ∧ y ∉ C then π.p x * (M x).p y else 0) +
         (∑ x : α, ∑ y : α, if x ∈ C ∧ y ∉ C then π.p x * (M x).p y else 0)) =
        ∑ x : α, ∑ y : α, if x ∈ C ∧ y ∉ C then π.p x * (M x).p y else 0 := by ring
    rw [hdbl]
    have hfilt : ∀ x : α,
        (∑ y : α, if x ∈ C ∧ y ∉ C then π.p x * (M x).p y else 0) =
        if x ∈ C then ∑ y ∈ Finset.univ \ C, π.p x * (M x).p y else 0 := fun x => by
      by_cases hx : x ∈ C
      · simp only [hx, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        congr 1; ext y; simp
      · simp [hx]
    simp_rw [hfilt, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  rw [hsplit]
  have hterm_le : ∀ x ∈ C, ∀ y ∈ Finset.univ \ C,
      (gibbsRealDist U β).p x * (metropolisRealKernel Q U β x).p y ≤
        (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) := by
    intro x hx y hy
    have hy_notC : y ∉ C := (Finset.mem_sdiff.mp hy).2
    have hne : x ≠ y := fun heq => hy_notC (heq ▸ hx)
    rw [metropolisRealKernel_conductance_identity Q U hβ hne]
    by_cases hq : 0 < (Q x).p y
    · have hadj := hsupp x y hne hq
      have hbh := cupSublevel_boundary_height Uq hx hy_notC hadj
      have hmax_ge : (h : ℝ) ≤ max (U x) (U y) := by
        have h2 : (h : ℝ) ≤ U y := by dsimp only [U]; exact_mod_cast hbh.2
        exact le_trans h2 (le_max_right _ _)
      have hexp_le : Real.exp (-β * max (U x) (U y)) ≤ Real.exp (-β * (h : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left hexp_le
        (div_nonneg (by exact_mod_cast (Q x).nonneg y) (le_of_lt hZpos))
    · have hq0 : (Q x).p y = 0 := le_antisymm (not_lt.mp hq) ((Q x).nonneg y)
      simp [hq0]
  calc
    ∑ x ∈ C, ∑ y ∈ Finset.univ \ C,
        (gibbsRealDist U β).p x * (metropolisRealKernel Q U β x).p y
        ≤ ∑ x ∈ C, ∑ y ∈ Finset.univ \ C,
            (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm_le x hx y hy
    _ ≤ ∑ _x ∈ C, (1 / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hpull : ∑ y ∈ Finset.univ \ C,
              (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) =
              (∑ y ∈ Finset.univ \ C, ((Q x).p y : ℝ)) *
                ((1 / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ))) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [hpull]
          have hqle1 : ∑ y ∈ Finset.univ \ C, ((Q x).p y : ℝ) ≤ 1 := by
            calc
              ∑ y ∈ Finset.univ \ C, ((Q x).p y : ℝ)
                  ≤ ∑ y : α, ((Q x).p y : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
                      (fun y _ _ => by exact_mod_cast (Q x).nonneg y)
              _ = 1 := by exact_mod_cast (Q x).sum_one
          exact mul_le_of_le_one_left
            (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hZpos)) (le_of_lt (Real.exp_pos _)))
            hqle1
    _ ≤ ((Fintype.card α : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (C.card : ℝ) ≤ (Fintype.card α : ℝ) := by
            exact_mod_cast Finset.card_le_univ C
          have hfac_nn : 0 ≤ (1 / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) :=
            mul_nonneg (div_nonneg (by norm_num) (le_of_lt hZpos)) (le_of_lt (Real.exp_pos _))
          calc
            (C.card : ℝ) * ((1 / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)))
                ≤ (Fintype.card α : ℝ) * ((1 / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard hfac_nn
            _ = ((Fintype.card α : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * (h : ℝ)) := by ring

/-- Real-valued unit Kirchhoff flow from `A` to `B`. -/
def RealIsUnitFlow [DecidableEq α] (K : α → RealDist α) (π : RealDist α)
    (A B : Finset α) (θ : α → α → ℝ) : Prop :=
  (∀ x y : α, θ x y = -θ y x) ∧
  (∀ x y : α, π.p x * (K x).p y = 0 → θ x y = 0) ∧
  (∀ x : α, x ∉ A → x ∉ B → ∑ y : α, θ x y = 0) ∧
  (∑ a ∈ A, ∑ y : α, θ a y = 1)

/-- Real-valued Kirchhoff flow energy `R_eff(θ)`. -/
noncomputable def realFlowEnergy (K : α → RealDist α) (π : RealDist α) (θ : α → α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
    if π.p x * (K x).p y = 0 then 0 else (θ x y) ^ 2 / (π.p x * (K x).p y)

/-- **Real Thomson Variational Lower Bound (`real_thomson_lower_bound`):**
For any potential `f : α → ℝ` (`f|_A = 1`, `f|_B = 0`) and real unit flow `θ` from `A` to `B`,
`1 ≤ realFlowEnergy K π θ * realDirichletForm K π f`. -/
theorem real_thomson_lower_bound [DecidableEq α] {K : α → RealDist α} {π : RealDist α}
    {A B : Finset α} (_hdisj : Disjoint A B) {f : α → ℝ}
    (hfA : ∀ a ∈ A, f a = 1) (hfB : ∀ b ∈ B, f b = 0)
    {θ : α → α → ℝ} (hθ : RealIsUnitFlow K π A B θ) :
    0 < realDirichletForm K π f ∧
    0 < realFlowEnergy K π θ ∧
    1 ≤ realFlowEnergy K π θ * realDirichletForm K π f := by
  let D := realDirichletForm K π f
  let R := realFlowEnergy K π θ
  have hpair : (1 / 2 : ℝ) * ∑ x : α, ∑ y : α, θ x y * (f x - f y) = 1 := by
    have hsplit : ∑ x : α, ∑ y : α, θ x y * (f x - f y) =
        (∑ x : α, f x * ∑ y : α, θ x y) - ∑ y : α, f y * ∑ x : α, θ x y := by
      have h1 : ∀ x y : α, θ x y * (f x - f y) = f x * θ x y - f y * θ x y := fun x y => by ring
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hsymm : ∑ y : α, f y * ∑ x : α, θ x y = -(∑ x : α, f x * ∑ y : α, θ x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hneg : ∑ y : α, θ y x = -(∑ y : α, θ x y) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => hθ.1 y x
      rw [hneg]; ring
    have hdiv : ∑ x : α, f x * ∑ y : α, θ x y = 1 := by
      have hterm : ∀ x : α, f x * ∑ y : α, θ x y =
          if x ∈ A then ∑ y : α, θ x y else 0 := fun x => by
        by_cases ha : x ∈ A
        · simp [ha, hfA x ha]
        · by_cases hb : x ∈ B
          · simp [ha, hfB x hb]
          · simp [ha, hθ.2.2.1 x ha hb]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      exact hθ.2.2.2
    rw [hsplit, hsymm, hdiv]; ring
  have hRnn : 0 ≤ R := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (mul_nonneg (π.nonneg x) ((K x).nonneg y)))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * R - 2 * t + D := fun t => by
    have hsum_nn : 0 ≤ (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
        if π.p x * (K x).p y = 0 then (0 : ℝ)
        else π.p x * (K x).p y *
          (t * (θ x y / (π.p x * (K x).p y)) - (f x - f y)) ^ 2 := by
      refine mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
    have hexpand : ∀ x y : α,
        (if π.p x * (K x).p y = 0 then (0 : ℝ)
         else π.p x * (K x).p y *
           (t * (θ x y / (π.p x * (K x).p y)) - (f x - f y)) ^ 2) =
        t ^ 2 * (if π.p x * (K x).p y = 0 then 0 else (θ x y) ^ 2 / (π.p x * (K x).p y)) -
        2 * t * (θ x y * (f x - f y)) +
        (if π.p x * (K x).p y = 0 then 0 else π.p x * (K x).p y * (f x - f y) ^ 2) :=
      fun x y => by
        by_cases hc : π.p x * (K x).p y = 0
        · simp [hc, hθ.2.1 x y hc]
        · have hp0 : π.p x ≠ 0 := left_ne_zero_of_mul hc
          have hk0 : (K x).p y ≠ 0 := right_ne_zero_of_mul hc
          simp only [hc, ↓reduceIte]
          field_simp [hp0, hk0]
          ring
    simp_rw [hexpand] at hsum_nn
    have hle_D : (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
        (if π.p x * (K x).p y = 0 then (0 : ℝ)
         else π.p x * (K x).p y * (f x - f y) ^ 2) ≤ D := by
      unfold D realDirichletForm
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
      split_ifs
      · exact mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
      · exact le_rfl
    have hsplit : (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
        (t ^ 2 * (if π.p x * (K x).p y = 0 then 0 else (θ x y) ^ 2 / (π.p x * (K x).p y)) -
         2 * t * (θ x y * (f x - f y)) +
         (if π.p x * (K x).p y = 0 then 0 else π.p x * (K x).p y * (f x - f y) ^ 2)) =
        t ^ 2 * R - 2 * t * ((1 / 2 : ℝ) * ∑ x : α, ∑ y : α, θ x y * (f x - f y)) +
        (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
          (if π.p x * (K x).p y = 0 then (0 : ℝ)
           else π.p x * (K x).p y * (f x - f y) ^ 2) := by
      unfold R realFlowEnergy
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit, hpair] at hsum_nn
    linarith
  have hD_pos : 0 < D := by
    by_contra hle
    have hD0 : D = 0 := le_antisymm (le_of_not_gt hle) (realDirichletForm_nonneg K π f)
    have htpos : 0 < R + 1 := by linarith
    have hqt := hquad (1 / (R + 1))
    rw [hD0] at hqt
    have hmul : ((1 / (R + 1)) ^ 2 * R - 2 * (1 / (R + 1)) + 0) * (R + 1) ^ 2 =
        R - 2 * (R + 1) := by
      field_simp [ne_of_gt htpos]; ring
    have hprod : 0 ≤ ((1 / (R + 1)) ^ 2 * R - 2 * (1 / (R + 1)) + 0) * (R + 1) ^ 2 :=
      mul_nonneg hqt (sq_nonneg (R + 1))
    linarith
  have hR_pos : 0 < R := by
    by_contra hle
    have hR0 : R = 0 := le_antisymm (le_of_not_gt hle) hRnn
    have hqt := hquad (D + 1)
    rw [hR0] at hqt
    linarith
  have hRD : 1 ≤ R * D := by
    have hqt := hquad (1 / R)
    have hmul : 0 ≤ ((1 / R) ^ 2 * R - 2 * (1 / R) + D) * R :=
      mul_nonneg hqt (le_of_lt hR_pos)
    have hid : ((1 / R) ^ 2 * R - 2 * (1 / R) + D) * R = R * D - 1 := by
      field_simp [ne_of_gt hR_pos]; ring
    linarith
  exact ⟨hD_pos, hR_pos, hRD⟩

end RealMarkovAndMetropolis

section WalkEdgeFlows

variable {α : Type}

/-- Helper edge indicator flow along `x :: steps` (`+1` forward, `-1` backward; `0` on self-loops). -/
def walkEdgeFlow [DecidableEq α] : α → List α → α → α → ℝ
  | _, [], _, _ => 0
  | x, y :: rest, u, v =>
    (if x = y then 0 else if u = x ∧ v = y then 1 else if u = y ∧ v = x then -1 else 0) +
      walkEdgeFlow y rest u v

/-- Antisymmetry of `walkEdgeFlow`. -/
theorem walkEdgeFlow_skew [DecidableEq α] (a : α) (s : List α) (u v : α) :
    walkEdgeFlow a s u v = -walkEdgeFlow a s v u := by
  induction s generalizing a with
  | nil => simp [walkEdgeFlow]
  | cons b rest ih =>
    simp only [walkEdgeFlow]
    rw [ih b]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : b ≠ a := Ne.symm hab
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨hu, hv⟩; subst u; subst v; simp [hab, hne]; ring
      · by_cases h2 : v = a ∧ u = b
        · rcases h2 with ⟨hv, hu⟩; subst u; subst v; simp [hab, hne]; ring
        · have h1' : ¬(v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
          have h2' : ¬(u = b ∧ v = a) := fun ⟨hu, hv⟩ => h2 ⟨hv, hu⟩
          simp [hab, h1, h2, h1', h2']

/-- `walkEdgeFlow` vanishes on any pair having an endpoint outside `a :: s`. -/
theorem walkEdgeFlow_eq_zero_of_not_mem [DecidableEq α] :
    ∀ (a : α) (s : List α) (u v : α),
      (u ∉ a :: s ∨ v ∉ a :: s) → walkEdgeFlow a s u v = 0
  | _, [], _, _, _ => rfl
  | a, b :: rest, u, v, h => by
    simp only [walkEdgeFlow]
    have hn1 : ¬(u = a ∧ v = b) := fun ⟨hu, hv⟩ => by
      rcases h with hnu | hnv
      · exact hnu (hu ▸ List.mem_cons_self)
      · exact hnv (hv ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hn2 : ¬(u = b ∧ v = a) := fun ⟨hu, hv⟩ => by
      rcases h with hnu | hnv
      · exact hnu (hu ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hnv (hv ▸ List.mem_cons_self)
    have hsub : u ∉ b :: rest ∨ v ∉ b :: rest := by
      rcases h with hnu | hnv
      · exact Or.inl fun hm => hnu (List.mem_cons_of_mem _ hm)
      · exact Or.inr fun hm => hnv (List.mem_cons_of_mem _ hm)
    simp [hn1, hn2, walkEdgeFlow_eq_zero_of_not_mem b rest u v hsub]

end WalkEdgeFlows

section RealMarkovAndMetropolis

variable {α : Type} [Fintype α]

/-- Net outflow divergence of `walkEdgeFlow a s` along a duplicate-free walk `a :: s`. -/
theorem walkEdgeFlow_sum_out [DecidableEq α] :
    ∀ (a : α) (s : List α), (a :: s).Nodup →
      ∀ z : α, ∑ v : α, walkEdgeFlow a s z v =
        (if z = a then (1 : ℝ) else 0) - (if z = walkLast a s then 1 else 0)
  | a, [], _, z => by simp [walkEdgeFlow, walkLast]; exact (sub_self _).symm
  | a, b :: rest, hnd, z => by
    have hnd_b : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have ha_nmem : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hab : a ≠ b := fun h => ha_nmem (h ▸ List.mem_cons_self)
    have hstep : ∑ v : α, (if z = a ∧ v = b then (1 : ℝ) else if z = b ∧ v = a then -1 else 0) =
        (if z = a then 1 else 0) - (if z = b then 1 else 0) := by
      by_cases hza : z = a
      · subst hza; simp [hab]
      · by_cases hzb : z = b
        · subst hzb; simp [hab.symm]
        · simp [hza, hzb]
    simp only [walkEdgeFlow, hab, ↓reduceIte, Finset.sum_add_distrib, hstep,
      walkEdgeFlow_sum_out b rest hnd_b z]
    change (if z = a then (1 : ℝ) else 0) - (if z = b then 1 else 0) +
        ((if z = b then 1 else 0) - (if z = walkLast b rest then 1 else 0)) =
      (if z = a then 1 else 0) - (if z = walkLast b rest then 1 else 0)
    ring

/-- Inductive support positivity and Kirchhoff energy bound for `walkEdgeFlow`. -/
theorem walkEdgeFlow_energy_le [DecidableEq α] [Nonempty α]
    {adj : α → α → Bool} {Q : α → RatDist α}
    (hsym : ∀ x y : α, (Q x).p y = (Q y).p x) (Uq : α → ℚ)
    {q_min : ℝ} (hq_pos : 0 < q_min)
    (hq_edge : ∀ u v : α, adj u v = true → u ≠ v → q_min ≤ ((Q u).p v : ℝ))
    {β : ℝ} (hβ : 0 ≤ β) :
    ∀ (a : α) (s : List α), (a :: s).Nodup → IsWalk adj a s →
      let U : α → ℝ := fun z => (Uq z : ℝ)
      let M := metropolisRealKernel Q U β
      let π := gibbsRealDist U β
      (∀ u v : α, π.p u * (M u).p v = 0 → walkEdgeFlow a s u v = 0) ∧
      realFlowEnergy M π (walkEdgeFlow a s) ≤
        (s.length : ℝ) * (gibbsPartitionFnR U β / q_min) * Real.exp (β * (walkPeak Uq a s : ℝ))
  | a, [], _, _ => ⟨fun _ _ _ => rfl, by simp [realFlowEnergy, walkEdgeFlow]⟩
  | a, b :: rest, hnd, hw => by
    have hnd_b : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have ha_nmem : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hab : a ≠ b := fun h => ha_nmem (h ▸ List.mem_cons_self)
    obtain ⟨ih_supp, ih_en⟩ :=
      walkEdgeFlow_energy_le hsym Uq hq_pos hq_edge hβ b rest hnd_b hw.2
    let U : α → ℝ := fun z => (Uq z : ℝ)
    let M := metropolisRealKernel Q U β
    let π := gibbsRealDist U β
    have hrev : RealIsReversible M π := metropolisRealKernel_reversible hsym U β
    have hZpos : 0 < gibbsPartitionFnR U β := gibbsPartitionFnR_pos U β
    have hcab_eq := metropolisRealKernel_conductance_identity Q U hβ hab
    have hcab_pos : 0 < π.p a * (M a).p b := by
      dsimp only [π, M]; rw [hcab_eq]
      exact mul_pos (div_pos (lt_of_lt_of_le hq_pos (hq_edge a b hw.1 hab)) hZpos)
        (Real.exp_pos _)
    have hcba_pos : 0 < π.p b * (M b).p a := by rw [← hrev a b]; exact hcab_pos
    have hsupp : ∀ u v : α, π.p u * (M u).p v = 0 → walkEdgeFlow a (b :: rest) u v = 0 := by
      intro u v hc0; simp only [walkEdgeFlow, hab, ↓reduceIte]
      have hn1 : ¬(u = a ∧ v = b) := fun ⟨hu, hv⟩ => by subst hu; subst hv; exact ne_of_gt hcab_pos hc0
      have hn2 : ¬(u = b ∧ v = a) := fun ⟨hu, hv⟩ => by subst hu; subst hv; exact ne_of_gt hcba_pos hc0
      simp [hn1, hn2, ih_supp u v hc0]
    let step : α → α → ℝ := fun u v =>
      if u = a ∧ v = b then 1 else if u = b ∧ v = a then -1 else 0
    have hdisj : ∀ u v : α, step u v * walkEdgeFlow b rest u v = 0 := fun u v => by
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨hu, hv⟩
        rw [hu, hv, walkEdgeFlow_eq_zero_of_not_mem b rest a b (Or.inl ha_nmem), mul_zero]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨hu, hv⟩
          rw [hu, hv, walkEdgeFlow_eq_zero_of_not_mem b rest b a (Or.inr ha_nmem), mul_zero]
        · have hs0 : step u v = 0 := by simp [step, h1, h2]
          rw [hs0, zero_mul]
    have hsplit_en : realFlowEnergy M π (walkEdgeFlow a (b :: rest)) =
        realFlowEnergy M π step + realFlowEnergy M π (walkEdgeFlow b rest) := by
      unfold realFlowEnergy
      have hsq : ∀ u v : α,
          (if π.p u * (M u).p v = 0 then 0 else (walkEdgeFlow a (b :: rest) u v) ^ 2 / (π.p u * (M u).p v)) =
          (if π.p u * (M u).p v = 0 then 0 else (step u v) ^ 2 / (π.p u * (M u).p v)) +
          (if π.p u * (M u).p v = 0 then 0 else (walkEdgeFlow b rest u v) ^ 2 / (π.p u * (M u).p v)) :=
        fun u v => by
          by_cases hc : π.p u * (M u).p v = 0
          · simp [hc]
          · simp only [hc, ↓reduceIte]
            have hadd : walkEdgeFlow a (b :: rest) u v = step u v + walkEdgeFlow b rest u v := by
              simp [walkEdgeFlow, step, hab]
            have hexp : (step u v + walkEdgeFlow b rest u v) ^ 2 =
                (step u v) ^ 2 + (walkEdgeFlow b rest u v) ^ 2 := by nlinarith [hdisj u v]
            rw [hadd, hexp, add_div]
      simp_rw [hsq, Finset.sum_add_distrib, mul_add]
    have hstep_en : realFlowEnergy M π step = 1 / (π.p a * (M a).p b) := by
      let g : α → α → ℝ := fun u v =>
        if π.p u * (M u).p v = 0 then 0 else (step u v) ^ 2 / (π.p u * (M u).p v)
      have hg_split : ∀ u v : α,
          g u v = (if u = a ∧ v = b then g a b else 0) + (if u = b ∧ v = a then g b a else 0) :=
        fun u v => by
          by_cases h1 : u = a ∧ v = b
          · rcases h1 with ⟨hu, hv⟩
            subst hu; subst hv
            simp [hab]
          · by_cases h2 : u = b ∧ v = a
            · rcases h2 with ⟨hu, hv⟩
              subst hu; subst hv
              simp [hab.symm]
            · simp [g, step, h1, h2]
      have hgab : g a b = 1 / (π.p a * (M a).p b) := by
        have hs1 : step a b = 1 := by simp [step]
        dsimp [g]; rw [hs1, one_pow]
        by_cases h0 : π.p a * (M a).p b = 0
        · exact False.elim (ne_of_gt hcab_pos h0)
        · simp [h0]
      have hgba : g b a = 1 / (π.p a * (M a).p b) := by
        have hs2 : step b a = -1 := by simp [step, hab.symm]
        have hcba' : π.p b * (M b).p a = π.p a * (M a).p b := hrev b a
        dsimp [g]; rw [hs2, hcba']
        by_cases h0 : π.p a * (M a).p b = 0
        · exact False.elim (ne_of_gt hcab_pos h0)
        · simp [h0]
      have s1 : (∑ u : α, ∑ v : α, if u = a ∧ v = b then g a b else 0) = g a b := by
        have h : ∀ u : α, (∑ v : α, if u = a ∧ v = b then g a b else 0) =
            if u = a then g a b else 0 := fun u => by by_cases hu : u = a <;> simp [hu]
        simp_rw [h]; simp
      have s2 : (∑ u : α, ∑ v : α, if u = b ∧ v = a then g b a else 0) = g b a := by
        have h : ∀ u : α, (∑ v : α, if u = b ∧ v = a then g b a else 0) =
            if u = b then g b a else 0 := fun u => by by_cases hu : u = b <;> simp [hu]
        simp_rw [h]; simp
      have hsum_pair : ∑ u : α, ∑ v : α, g u v = g a b + g b a := by
        have hinner : ∀ u : α, ∑ v : α, g u v =
            (∑ v : α, if u = a ∧ v = b then g a b else 0) +
              ∑ v : α, if u = b ∧ v = a then g b a else 0 := fun u => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => hg_split u v
        simp_rw [hinner, Finset.sum_add_distrib, s1, s2]
      change (1 / 2 : ℝ) * ∑ u : α, ∑ v : α, g u v = 1 / (π.p a * (M a).p b)
      rw [hsum_pair, hgab, hgba]; ring
    have hpk_ge : max (U a) (U b) ≤ (walkPeak Uq a (b :: rest) : ℝ) := by
      have ha_le : Uq a ≤ walkPeak Uq a (b :: rest) := le_max_left _ _
      have hb_le : Uq b ≤ walkPeak Uq a (b :: rest) :=
        le_trans (self_le_walkPeak Uq b rest) (le_max_right _ _)
      exact max_le (by dsimp [U]; exact_mod_cast ha_le) (by dsimp [U]; exact_mod_cast hb_le)
    have hcab_lb : (q_min / gibbsPartitionFnR U β) * Real.exp (-β * (walkPeak Uq a (b :: rest) : ℝ)) ≤
        π.p a * (M a).p b := by
      dsimp only [π, M]; rw [hcab_eq]
      exact mul_le_mul (div_le_div_of_nonneg_right (hq_edge a b hw.1 hab) hZpos.le)
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
        (div_nonneg (by exact_mod_cast (Q a).nonneg b) hZpos.le)
    have hstep_ub : realFlowEnergy M π step ≤
        (gibbsPartitionFnR U β / q_min) * Real.exp (β * (walkPeak Uq a (b :: rest) : ℝ)) := by
      rw [hstep_en]
      have hl_pos : 0 < (q_min / gibbsPartitionFnR U β) *
          Real.exp (-β * (walkPeak Uq a (b :: rest) : ℝ)) :=
        mul_pos (div_pos hq_pos hZpos) (Real.exp_pos _)
      have hinv := one_div_le_one_div_of_le hl_pos hcab_lb
      have hexp_inv : (Real.exp (-β * (walkPeak Uq a (b :: rest) : ℝ)))⁻¹ =
          Real.exp (β * (walkPeak Uq a (b :: rest) : ℝ)) := by
        rw [← Real.exp_neg]; congr 1; ring
      have heq_rhs : 1 / ((q_min / gibbsPartitionFnR U β) *
            Real.exp (-β * (walkPeak Uq a (b :: rest) : ℝ))) =
          (gibbsPartitionFnR U β / q_min) * Real.exp (β * (walkPeak Uq a (b :: rest) : ℝ)) := by
        rw [one_div, mul_inv, inv_div, hexp_inv, mul_comm]
      exact heq_rhs ▸ hinv
    have htail_ub : realFlowEnergy M π (walkEdgeFlow b rest) ≤
        (rest.length : ℝ) * (gibbsPartitionFnR U β / q_min) *
          Real.exp (β * (walkPeak Uq a (b :: rest) : ℝ)) := by
      have hpk_sub : (walkPeak Uq b rest : ℝ) ≤ (walkPeak Uq a (b :: rest) : ℝ) := by
        exact_mod_cast (le_max_right (Uq a) (walkPeak Uq b rest))
      refine le_trans ih_en ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpk_sub hβ))
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hZpos.le hq_pos.le))
    refine ⟨hsupp, ?_⟩
    rw [hsplit_en, show ((b :: rest).length : ℝ) = 1 + (rest.length : ℝ) by simp; ring]
    linarith

/-- **Freidlin–Wentzell Path Capacity Lower Bound (`fw_path_capacity_exp_ge`):**
For any duplicate-free walk `x₀ :: steps` ending at `y₀ ≠ x₀` with proposal lower bound
`(Q u).p v ≥ q_min > 0`, every potential `f` (`f x₀ = 1`, `f y₀ = 0`) obeys
`ℰ_{M_β}(f, f) ≥ (q_min / (steps.length · Z(β))) · exp(-β · walkPeak Uq x₀ steps)`. -/
theorem fw_path_capacity_exp_ge [DecidableEq α] [Nonempty α]
    {adj : α → α → Bool} {Q : α → RatDist α}
    (hsym : ∀ x y : α, (Q x).p y = (Q y).p x)
    (Uq : α → ℚ) {x₀ y₀ : α} {steps : List α}
    (hnd : (x₀ :: steps).Nodup) (hne : x₀ ≠ y₀)
    (hw : IsWalk adj x₀ steps) (hl : walkLast x₀ steps = y₀)
    {q_min : ℝ} (hq_pos : 0 < q_min)
    (hq_edge : ∀ u v : α, adj u v = true → u ≠ v → q_min ≤ ((Q u).p v : ℝ))
    {β : ℝ} (hβ : 0 ≤ β) {f : α → ℝ} (hf0 : f x₀ = 1) (hf1 : f y₀ = 0) :
    let U : α → ℝ := fun z => (Uq z : ℝ)
    (q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
        Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) ≤
      realDirichletForm (metropolisRealKernel Q U β) (gibbsRealDist U β) f := by
  intro U
  let M := metropolisRealKernel Q U β
  let π := gibbsRealDist U β
  let θ := walkEdgeFlow x₀ steps
  have hsteps_ne : steps ≠ [] := fun hnil => by subst hnil; exact hne hl
  have hlen_pos : (0 : ℝ) < (steps.length : ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hsteps_ne)
  have hZpos : 0 < gibbsPartitionFnR U β := gibbsPartitionFnR_pos U β
  obtain ⟨hsupp, hen⟩ := walkEdgeFlow_energy_le hsym Uq hq_pos hq_edge hβ x₀ steps hnd hw
  have hflow : RealIsUnitFlow M π {x₀} {y₀} θ := by
    refine ⟨walkEdgeFlow_skew x₀ steps, hsupp, ?_, ?_⟩
    · intro z hzx hzy
      have hdiv := walkEdgeFlow_sum_out x₀ steps hnd z
      have hx' : z ≠ x₀ := fun h => hzx (Finset.mem_singleton.mpr h)
      have hy' : z ≠ y₀ := fun h => hzy (Finset.mem_singleton.mpr h)
      simp only [hx', hy', hl, ↓reduceIte, sub_self] at hdiv; exact hdiv
    · simp only [Finset.sum_singleton]
      have hdiv := walkEdgeFlow_sum_out x₀ steps hnd x₀
      simp only [hl, ↓reduceIte, hne, sub_zero] at hdiv; exact hdiv
  have hdisj : Disjoint ({x₀} : Finset α) ({y₀} : Finset α) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_singleton.mpr hne)
  obtain ⟨_, hR_pos, hRD⟩ := real_thomson_lower_bound (f := f) hdisj
    (fun a ha => by rw [Finset.mem_singleton.mp ha, hf0])
    (fun b hb => by rw [Finset.mem_singleton.mp hb, hf1]) hflow
  have hprod : (q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
      Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) *
      ((steps.length : ℝ) * (gibbsPartitionFnR U β / q_min) *
        Real.exp (β * (walkPeak Uq x₀ steps : ℝ))) = 1 := by
    have hexp : Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) *
        Real.exp (β * (walkPeak Uq x₀ steps : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul1 : (q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
        ((steps.length : ℝ) * (gibbsPartitionFnR U β / q_min)) = 1 := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hlen_pos, ne_of_gt hZpos]
    calc
      _ = ((q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
            ((steps.length : ℝ) * (gibbsPartitionFnR U β / q_min))) *
          (Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) *
            Real.exp (β * (walkPeak Uq x₀ steps : ℝ))) := by ring
      _ = 1 := by rw [hmul1, hexp, one_mul]
  have h1 : (q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
      Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) * realFlowEnergy M π θ ≤ 1 := by
    have hnn : 0 ≤ (q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
        Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) :=
      mul_nonneg (div_nonneg hq_pos.le (mul_nonneg hlen_pos.le hZpos.le)) (Real.exp_pos _).le
    calc
      _ ≤ (q_min / ((steps.length : ℝ) * gibbsPartitionFnR U β)) *
            Real.exp (-β * (walkPeak Uq x₀ steps : ℝ)) *
            ((steps.length : ℝ) * (gibbsPartitionFnR U β / q_min) *
              Real.exp (β * (walkPeak Uq x₀ steps : ℝ))) := mul_le_mul_of_nonneg_left hen hnn
      _ = 1 := hprod
  have hle_RD := le_trans h1 hRD
  rw [mul_comm (realFlowEnergy M π θ) _] at hle_RD
  exact le_of_mul_le_mul_right hle_RD hR_pos

/-- Embedding preserves `realDirichletForm` on rational functions (`RatDist` → `RealDist`). -/
theorem ofRatDist_realDirichletForm (K : α → RatDist α) (π : RatDist α) (f : α → ℚ) :
    realDirichletForm (fun x => ofRatDist (K x)) (ofRatDist π) (fun x => (f x : ℝ)) =
      (dirichletForm K π f : ℝ) := by
  unfold realDirichletForm dirichletForm ofRatDist; push_cast; rfl

/-- Embedding preserves `realVariance` on rational functions (`RatDist` → `RealDist`). -/
theorem ofRatDist_realVariance (π : RatDist α) (f : α → ℚ) :
    realVariance (ofRatDist π) (fun x => (f x : ℝ)) = (variance π f : ℝ) := by
  unfold realVariance variance realExpect expect ofRatDist; push_cast; rfl

/-- Embedding preserves `SpectralGap` from rational `α → ℚ` functions to all real functions
`α → ℝ` by `ℚ`-approximation and continuity. -/
theorem ofRatDist_realSpectralGap {K : α → RatDist α} {π : RatDist α} {γ : ℚ}
    (hgap : SpectralGap K π γ) :
    RealSpectralGap (fun x => ofRatDist (K x)) (ofRatDist π) (γ : ℝ) := by
  intro f
  have hbtwn : ∀ n : ℕ, ∀ x : α,
      ∃ q : ℚ, f x - 1 / ((n + 1 : ℕ) : ℝ) < (q : ℝ) ∧ (q : ℝ) < f x + 1 / ((n + 1 : ℕ) : ℝ) :=
    fun n x => exists_rat_btwn (by
      have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith)
  let g : ℕ → α → ℚ := fun n x => Classical.choose (hbtwn n x)
  have hg_tend : ∀ x : α, Tendsto (fun n : ℕ => (g n x : ℝ)) atTop (𝓝 (f x)) := fun x => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hsp := Classical.choose_spec (hbtwn n x)
    have hinv : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsp.1, hsp.2]
  have hdir_tend :
      Tendsto (fun n : ℕ =>
          realDirichletForm (fun x => ofRatDist (K x)) (ofRatDist π) (fun x => (g n x : ℝ)))
        atTop (𝓝 (realDirichletForm (fun x => ofRatDist (K x)) (ofRatDist π) f)) := by
    unfold realDirichletForm
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ =>
      tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul (((hg_tend x).sub (hg_tend y)).pow 2))
  have hexp_tend :
      Tendsto (fun n : ℕ => realExpect (ofRatDist π) (fun x => (g n x : ℝ)))
        atTop (𝓝 (realExpect (ofRatDist π) f)) := by
    unfold realExpect; exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (hg_tend x)
  have hvar_tend :
      Tendsto (fun n : ℕ => realVariance (ofRatDist π) (fun x => (g n x : ℝ)))
        atTop (𝓝 (realVariance (ofRatDist π) f)) := by
    unfold realVariance realExpect
    exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (((hg_tend x).sub hexp_tend).pow 2)
  refine le_of_tendsto_of_tendsto (hvar_tend.const_mul (γ : ℝ)) hdir_tend
    (Filter.Eventually.of_forall fun n => ?_)
  dsimp only; rw [ofRatDist_realVariance, ofRatDist_realDirichletForm]; exact_mod_cast hgap (g n)

end RealMarkovAndMetropolis

/-! ## Section 3: Holley–Stroock (1988) Exponential Perturbation for Spectral Gap & MLSI -/

section HolleyStroockPerturbation

variable {α : Type} [Fintype α]

/-- Maximum value of `U : α → ℝ` over a nonempty finite type. -/
noncomputable def potentialMax [Nonempty α] (U : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty U

/-- Minimum value of `U : α → ℝ` over a nonempty finite type. -/
noncomputable def potentialMin [Nonempty α] (U : α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty U

/-- Energy oscillation `osc(U) = max_x U(x) - min_x U(x)`. -/
noncomputable def potentialOsc [Nonempty α] (U : α → ℝ) : ℝ :=
  potentialMax U - potentialMin U

/-- Pointwise upper bound `U x ≤ potentialMax U`. -/
theorem le_potentialMax [Nonempty α] (U : α → ℝ) (x : α) : U x ≤ potentialMax U :=
  Finset.le_sup' U (Finset.mem_univ x)

/-- Pointwise lower bound `potentialMin U ≤ U x`. -/
theorem potentialMin_le [Nonempty α] (U : α → ℝ) (x : α) : potentialMin U ≤ U x :=
  Finset.inf'_le U (Finset.mem_univ x)

/-- Nonnegativity of `potentialOsc U`. -/
theorem potentialOsc_nonneg [Nonempty α] (U : α → ℝ) : 0 ≤ potentialOsc U := by
  let x := Classical.arbitrary α
  unfold potentialOsc
  linarith [potentialMin_le U x, le_potentialMax U x]

/-- Any two states satisfy `U x - U y ≤ potentialOsc U`. -/
theorem sub_le_potentialOsc [Nonempty α] (U : α → ℝ) (x y : α) : U x - U y ≤ potentialOsc U := by
  unfold potentialOsc
  linarith [le_potentialMax U x, potentialMin_le U y]

/-- Bias-variance decomposition `E_π[(f - c)²] = Var_π(f) + (E_π[f] - c)²`. -/
theorem realExpect_sub_sq_eq (π : RealDist α) (f : α → ℝ) (c : ℝ) :
    realExpect π (fun x => (f x - c) ^ 2) = realVariance π f + (realExpect π f - c) ^ 2 := by
  unfold realVariance; unfold realExpect; dsimp only
  have hexp : ∀ x : α, π.p x * (f x - c) ^ 2 =
      π.p x * (f x - ∑ y, π.p y * f y) ^ 2 +
      2 * (∑ y, π.p y * f y - c) * (π.p x * (f x - ∑ y, π.p y * f y)) +
      π.p x * (∑ y, π.p y * f y - c) ^ 2 := fun x => by ring
  have hmean : ∑ x : α, π.p x * (f x - ∑ y, π.p y * f y) = 0 := by
    have h1 : ∀ x : α, π.p x * (f x - ∑ y, π.p y * f y) =
        π.p x * f x - π.p x * ∑ y, π.p y * f y := fun x => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, π.sum_one]; ring
  calc
    ∑ x : α, π.p x * (f x - c) ^ 2
        = ∑ x : α, (π.p x * (f x - ∑ y, π.p y * f y) ^ 2 +
            2 * (∑ y, π.p y * f y - c) * (π.p x * (f x - ∑ y, π.p y * f y)) +
            π.p x * (∑ y, π.p y * f y - c) ^ 2) := Finset.sum_congr rfl fun x _ => hexp x
    _ = (∑ x : α, π.p x * (f x - ∑ y, π.p y * f y) ^ 2) +
        2 * (∑ y, π.p y * f y - c) * (∑ x : α, π.p x * (f x - ∑ y, π.p y * f y)) +
        (∑ x : α, π.p x) * (∑ y, π.p y * f y - c) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ x : α, π.p x * (f x - ∑ y, π.p y * f y) ^ 2) + (∑ x : α, π.p x * f x - c) ^ 2 := by
          rw [hmean, π.sum_one]; ring

/-- Mean minimizes second moment: `Var_π(f) ≤ E_π[(f - c)²]` for any `c : ℝ`. -/
theorem realVariance_le_expect_sub_sq (π : RealDist α) (f : α → ℝ) (c : ℝ) :
    realVariance π f ≤ realExpect π (fun x => (f x - c) ^ 2) := by
  linarith [realExpect_sub_sq_eq π f c, sq_nonneg (realExpect π f - c)]

/-- **Holley–Stroock Variance Perturbation (`holley_stroock_variance_perturbation`):**
If `μ₁(x) ≤ M · μ₀(x)` pointwise (`M ≥ 0`), then `Var_{μ₁}(f) ≤ M · Var_{μ₀}(f)`. -/
theorem holley_stroock_variance_perturbation {μ₀ μ₁ : RealDist α} {M : ℝ}
    (hle : ∀ x : α, μ₁.p x ≤ M * μ₀.p x) (f : α → ℝ) :
    realVariance μ₁ f ≤ M * realVariance μ₀ f := by
  have h1 := realVariance_le_expect_sub_sq μ₁ f (realExpect μ₀ f)
  have h2 : realExpect μ₁ (fun x => (f x - realExpect μ₀ f) ^ 2) ≤ M * realVariance μ₀ f := by
    unfold realVariance; unfold realExpect; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsq := sq_nonneg (f x - ∑ y, μ₀.p y * f y); nlinarith [hle x]
  exact le_trans h1 h2

/-- Off-diagonal conductance comparison lifts to Dirichlet forms:
`c · ℰ_{K₀}(f, f) ≤ ℰ_{K₁}(f, f)`. -/
theorem holley_stroock_dirichlet_comparison {K₀ K₁ : α → RealDist α} {μ₀ μ₁ : RealDist α}
    {c : ℝ} (hle : ∀ x y : α, x ≠ y → c * (μ₀.p x * (K₀ x).p y) ≤ μ₁.p x * (K₁ x).p y)
    (f : α → ℝ) :
    c * realDirichletForm K₀ μ₀ f ≤ realDirichletForm K₁ μ₁ f := by
  unfold realDirichletForm
  rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hsq := sq_nonneg (f x - f y)
    nlinarith [hle x y hxy]

/-- **Holley–Stroock Poincaré Perturbation (`holley_stroock_poincare_perturbation`):**
If `μ₁(x) ≤ M · μ₀(x)` (`M > 0`), `c · μ₀(x) K₀(x, y) ≤ μ₁(x) K₁(x, y)` for `x ≠ y` (`c ≥ 0`),
and `K₀` has spectral gap `γ₀ ≥ 0`, then `K₁` has spectral gap `(c / M) · γ₀`. -/
theorem holley_stroock_poincare_perturbation {K₀ K₁ : α → RealDist α} {μ₀ μ₁ : RealDist α}
    {c M γ₀ : ℝ} (hc : 0 ≤ c) (hM : 0 < M) (hγ₀ : 0 ≤ γ₀)
    (hmeas : ∀ x : α, μ₁.p x ≤ M * μ₀.p x)
    (hcond : ∀ x y : α, x ≠ y → c * (μ₀.p x * (K₀ x).p y) ≤ μ₁.p x * (K₁ x).p y)
    (hgap : RealSpectralGap K₀ μ₀ γ₀) :
    RealSpectralGap K₁ μ₁ ((c / M) * γ₀) := by
  intro f
  have hvar : realVariance μ₁ f ≤ M * realVariance μ₀ f :=
    holley_stroock_variance_perturbation hmeas f
  have hdir : c * realDirichletForm K₀ μ₀ f ≤ realDirichletForm K₁ μ₁ f :=
    holley_stroock_dirichlet_comparison hcond f
  have h1 : (c / M) * γ₀ * realVariance μ₁ f ≤ (c / M) * γ₀ * (M * realVariance μ₀ f) :=
    mul_le_mul_of_nonneg_left hvar (mul_nonneg (div_nonneg hc hM.le) hγ₀)
  have h2 : (c / M) * γ₀ * (M * realVariance μ₀ f) = c * (γ₀ * realVariance μ₀ f) := by
    field_simp [ne_of_gt hM]
  have h3 : c * (γ₀ * realVariance μ₀ f) ≤ c * realDirichletForm K₀ μ₀ f :=
    mul_le_mul_of_nonneg_left (hgap f) hc
  linarith

/-- Pointwise Gibbs measure comparison against `realUnif` (`gibbs_le_realUnif_mul`). -/
theorem gibbs_le_realUnif_mul [Nonempty α] (U : α → ℝ) {β : ℝ} (hβ : 0 ≤ β) (x : α) :
    (gibbsRealDist U β).p x ≤
      ((Fintype.card α : ℝ) * Real.exp (-β * potentialMin U) / gibbsPartitionFnR U β) *
        (realUnif : RealDist α).p x := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hZpos : 0 < gibbsPartitionFnR U β := gibbsPartitionFnR_pos U β
  have hexp : Real.exp (-β * U x) ≤ Real.exp (-β * potentialMin U) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (potentialMin_le U x) (by linarith))
  simp only [gibbsRealDist, realUnif]
  have hrhs : ((Fintype.card α : ℝ) * Real.exp (-β * potentialMin U) / gibbsPartitionFnR U β) *
      (Fintype.card α : ℝ)⁻¹ =
      Real.exp (-β * potentialMin U) / gibbsPartitionFnR U β := by
    field_simp [ne_of_gt hcard, ne_of_gt hZpos]
  rw [hrhs]
  exact div_le_div_of_nonneg_right hexp hZpos.le

/-- **Holley–Stroock Metropolis Spectral-Gap Bound (`metropolis_holley_stroock_spectralGap`):**
If proposal `Q` has spectral gap `γ₀ ≥ 0` wrt `realUnif` on nonempty finite `α`, then for all
`β ≥ 0` the Metropolis chain `metropolisRealKernel Q U β` has spectral gap at least
`γ₀ · exp(-β · osc(U))` wrt `gibbsRealDist U β`. -/
theorem metropolis_holley_stroock_spectralGap [DecidableEq α] [Nonempty α]
    (Q : α → RatDist α) (U : α → ℝ) {β γ₀ : ℝ} (hβ : 0 ≤ β) (hγ₀ : 0 ≤ γ₀)
    (hgap : RealSpectralGap (fun x => ofRatDist (Q x)) realUnif γ₀) :
    RealSpectralGap (metropolisRealKernel Q U β) (gibbsRealDist U β)
      (γ₀ * Real.exp (-β * potentialOsc U)) := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hZpos : 0 < gibbsPartitionFnR U β := gibbsPartitionFnR_pos U β
  let M : ℝ := (Fintype.card α : ℝ) * Real.exp (-β * potentialMin U) / gibbsPartitionFnR U β
  let c : ℝ := (Fintype.card α : ℝ) * Real.exp (-β * potentialMax U) / gibbsPartitionFnR U β
  have hM : 0 < M :=
    div_pos (mul_pos hcard (Real.exp_pos _)) hZpos
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg hcard.le (Real.exp_pos _).le) hZpos.le
  have hcond : ∀ x y : α, x ≠ y →
      c * ((realUnif : RealDist α).p x * (ofRatDist (Q x)).p y) ≤
        (gibbsRealDist U β).p x * (metropolisRealKernel Q U β x).p y := by
    intro x y hxy
    rw [metropolisRealKernel_conductance_identity Q U hβ hxy]
    have hlhs : c * ((realUnif : RealDist α).p x * (ofRatDist (Q x)).p y) =
        (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * potentialMax U) := by
      simp only [c, realUnif, ofRatDist]
      field_simp [ne_of_gt hcard, ne_of_gt hZpos]
    rw [hlhs]
    have hmax : max (U x) (U y) ≤ potentialMax U :=
      max_le (le_potentialMax U x) (le_potentialMax U y)
    have hexp : Real.exp (-β * potentialMax U) ≤ Real.exp (-β * max (U x) (U y)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left hexp
      (div_nonneg (by exact_mod_cast (Q x).nonneg y) hZpos.le)
  have hratio : (c / M) * γ₀ = γ₀ * Real.exp (-β * potentialOsc U) := by
    have hexp_sub : Real.exp (-β * potentialMax U) / Real.exp (-β * potentialMin U) =
        Real.exp (-β * potentialOsc U) := by
      rw [← Real.exp_sub]
      congr 1; unfold potentialOsc; ring
    have hcm : c / M = Real.exp (-β * potentialMax U) / Real.exp (-β * potentialMin U) := by
      simp only [c, M]
      field_simp [ne_of_gt hcard, ne_of_gt hZpos]
    rw [hcm, hexp_sub, mul_comm]
  rw [← hratio]
  exact holley_stroock_poincare_perturbation hc hM hγ₀ (gibbs_le_realUnif_mul U hβ) hcond hgap

/-- Relative entropy functional `Ent_π(f) = E_π[f log f] - E_π[f] log E_π[f]` over `ℝ`. -/
noncomputable def realEnt (π : RealDist α) (f : α → ℝ) : ℝ :=
  realExpect π (fun x => f x * Real.log (f x)) -
    realExpect π f * Real.log (realExpect π f)

/-- Elementary convex Bregman nonnegativity `0 ≤ t log t - t log c - t + c` for `t ≥ 0`, `c > 0`. -/
theorem mul_log_sub_mul_log_sub_add_nonneg {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    0 ≤ t * Real.log t - t * Real.log c - t + c := by
  by_cases ht0 : t = 0
  · subst ht0; simp [hc.le]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hc ht_pos)
    rw [Real.log_div (ne_of_gt hc) (ne_of_gt ht_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht
    have hsimp : t * (c / t - 1) = c - t := by field_simp [ne_of_gt ht_pos]
    rw [hsimp] at hmul
    linarith

/-- Variational Bregman shift identity for `realEnt`. -/
theorem realEnt_eq_sum_bregman (π : RealDist α) (f : α → ℝ) (c : ℝ) :
    ∑ x : α, π.p x * (f x * Real.log (f x) - f x * Real.log c - f x + c) =
      realEnt π f + (realExpect π f * Real.log (realExpect π f) -
        realExpect π f * Real.log c - realExpect π f + c) := by
  have hexp : ∑ x : α, π.p x * (f x * Real.log (f x) - f x * Real.log c - f x + c) =
      (∑ x : α, π.p x * (f x * Real.log (f x))) -
      (∑ x : α, π.p x * f x) * Real.log c -
      (∑ x : α, π.p x * f x) +
      c * (∑ x : α, π.p x) := by
    have hterm : ∀ x : α,
        π.p x * (f x * Real.log (f x) - f x * Real.log c - f x + c) =
        π.p x * (f x * Real.log (f x)) - (π.p x * f x) * Real.log c -
          π.p x * f x + c * π.p x := fun x => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
  rw [hexp, π.sum_one]
  unfold realEnt realExpect
  ring

/-- Nonnegativity of `realEnt π f` for every nonnegative observable `f ≥ 0`. -/
theorem realEnt_nonneg (π : RealDist α) {f : α → ℝ} (hf : ∀ x : α, 0 ≤ f x) :
    0 ≤ realEnt π f := by
  have hμnn : 0 ≤ realExpect π f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (hf x)
  by_cases hμ0 : realExpect π f = 0
  · have hzero : ∀ x : α, π.p x * f x = 0 := by
      have hterm : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ π.p x * f x := fun x _ =>
        mul_nonneg (π.nonneg x) (hf x)
      exact fun x => (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hμ0 x (Finset.mem_univ x)
    have hl : realExpect π (fun x => f x * Real.log (f x)) = 0 := by
      unfold realExpect
      refine Finset.sum_eq_zero fun x _ => ?_
      calc
        π.p x * (f x * Real.log (f x)) = (π.p x * f x) * Real.log (f x) := by ring
        _ = 0 * Real.log (f x) := by rw [hzero x]
        _ = 0 := zero_mul _
    unfold realEnt
    rw [hl, hμ0, zero_mul, sub_zero]
  · have hμpos : 0 < realExpect π f := lt_of_le_of_ne hμnn (Ne.symm hμ0)
    have hid := realEnt_eq_sum_bregman π f (realExpect π f)
    have hnn : 0 ≤ ∑ x : α, π.p x *
        (f x * Real.log (f x) - f x * Real.log (realExpect π f) - f x + realExpect π f) :=
      Finset.sum_nonneg fun x _ =>
        mul_nonneg (π.nonneg x) (mul_log_sub_mul_log_sub_add_nonneg (hf x) hμpos)
    linarith

/-- **Holley–Stroock Relative Entropy Perturbation (`holley_stroock_ent_perturbation`):**
If `μ₁(x) ≤ M · μ₀(x)` (`M ≥ 0`), then `Ent_{μ₁}(f) ≤ M · Ent_{μ₀}(f)` for every `f ≥ 0`. -/
theorem holley_stroock_ent_perturbation {μ₀ μ₁ : RealDist α} {M : ℝ}
    (hle : ∀ x : α, μ₁.p x ≤ M * μ₀.p x) {f : α → ℝ} (hf : ∀ x : α, 0 ≤ f x) :
    realEnt μ₁ f ≤ M * realEnt μ₀ f := by
  have hμ0_nn : 0 ≤ realExpect μ₀ f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ₀.nonneg x) (hf x)
  have hμ1_nn : 0 ≤ realExpect μ₁ f :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ₁.nonneg x) (hf x)
  by_cases hμ0 : realExpect μ₀ f = 0
  · have hz0 : ∀ x : α, μ₀.p x * f x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (μ₀.nonneg y) (hf y))).mp
        hμ0 x (Finset.mem_univ x)
    have hz1 : ∀ x : α, μ₁.p x * f x = 0 := fun x => by
      have hle' : μ₁.p x * f x ≤ M * (μ₀.p x * f x) := by nlinarith [hle x, hf x]
      have hnn' : 0 ≤ μ₁.p x * f x := mul_nonneg (μ₁.nonneg x) (hf x)
      rw [hz0 x, mul_zero] at hle'
      exact le_antisymm hle' hnn'
    have hzero_ent : ∀ (π : RealDist α), (∀ x, π.p x * f x = 0) → realEnt π f = 0 :=
      fun π hz => by
        unfold realEnt realExpect
        have h1 : ∑ x : α, π.p x * (f x * Real.log (f x)) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            calc
              π.p x * (f x * Real.log (f x)) = (π.p x * f x) * Real.log (f x) := by ring
              _ = 0 := by rw [hz x, zero_mul]
        have h2 : ∑ x : α, π.p x * f x = 0 := Finset.sum_eq_zero fun x _ => hz x
        rw [h1, h2, zero_mul, sub_zero]
    rw [hzero_ent μ₁ hz1, hzero_ent μ₀ hz0, mul_zero]
  · have hμ0_pos : 0 < realExpect μ₀ f := lt_of_le_of_ne hμ0_nn (Ne.symm hμ0)
    let c := realExpect μ₀ f
    have hid1 := realEnt_eq_sum_bregman μ₁ f c
    have hid0 := realEnt_eq_sum_bregman μ₀ f c
    have hrem1 : 0 ≤ realExpect μ₁ f * Real.log (realExpect μ₁ f) -
        realExpect μ₁ f * Real.log c - realExpect μ₁ f + c :=
      mul_log_sub_mul_log_sub_add_nonneg hμ1_nn hμ0_pos
    have hrem0 : realExpect μ₀ f * Real.log (realExpect μ₀ f) -
        realExpect μ₀ f * Real.log c - realExpect μ₀ f + c = 0 := by
      dsimp [c]; ring
    have hsum_le : ∑ x : α, μ₁.p x * (f x * Real.log (f x) - f x * Real.log c - f x + c) ≤
        M * ∑ x : α, μ₀.p x * (f x * Real.log (f x) - f x * Real.log c - f x + c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hterm_nn := mul_log_sub_mul_log_sub_add_nonneg (hf x) hμ0_pos
      nlinarith [hle x]
    rw [hrem0, add_zero] at hid0
    rw [hid0, hid1] at hsum_le
    linarith

/-- Bobkov–Tetali Modified Log-Sobolev Dirichlet form `ℰ_K(f, log f)` over `ℝ`. -/
noncomputable def realMLSIDirichletForm (K : α → RealDist α) (π : RealDist α) (f : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
    π.p x * (K x).p y * (f y - f x) * (Real.log (f y) - Real.log (f x))

/-- Continuous-time Modified Log-Sobolev Inequality `RealSatisfiesMLSI K π ρ` over `ℝ`. -/
def RealSatisfiesMLSI (K : α → RealDist α) (π : RealDist α) (ρ : ℝ) : Prop :=
  ∀ f : α → ℝ, (∀ x, 0 < f x) → ρ * realEnt π f ≤ realMLSIDirichletForm K π f

/-- Off-diagonal conductance comparison lifts to `realMLSIDirichletForm`. -/
theorem holley_stroock_mlsi_comparison {K₀ K₁ : α → RealDist α} {μ₀ μ₁ : RealDist α}
    {c : ℝ} (hle : ∀ x y : α, x ≠ y → c * (μ₀.p x * (K₀ x).p y) ≤ μ₁.p x * (K₁ x).p y)
    {f : α → ℝ} (hf : ∀ x : α, 0 < f x) :
    c * realMLSIDirichletForm K₀ μ₀ f ≤ realMLSIDirichletForm K₁ μ₁ f := by
  unfold realMLSIDirichletForm
  rw [← mul_assoc, mul_comm c (1 / 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · have hprod_nn : 0 ≤ (f y - f x) * (Real.log (f y) - Real.log (f x)) := by
      rcases le_total (f x) (f y) with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log (hf x) h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.log_le_log (hf y) h))
    have hmul : c * (μ₀.p x * (K₀ x).p y) * ((f y - f x) * (Real.log (f y) - Real.log (f x))) ≤
        (μ₁.p x * (K₁ x).p y) * ((f y - f x) * (Real.log (f y) - Real.log (f x))) :=
      mul_le_mul_of_nonneg_right (hle x y hxy) hprod_nn
    linarith

/-- **Holley–Stroock MLSI Perturbation (`holley_stroock_mlsi_perturbation`):**
`RealSatisfiesMLSI K₀ μ₀ ρ₀` lifts to `RealSatisfiesMLSI K₁ μ₁ ((c / M) · ρ₀)`. -/
theorem holley_stroock_mlsi_perturbation {K₀ K₁ : α → RealDist α} {μ₀ μ₁ : RealDist α}
    {c M ρ₀ : ℝ} (hc : 0 ≤ c) (hM : 0 < M) (hρ₀ : 0 ≤ ρ₀)
    (hmeas : ∀ x : α, μ₁.p x ≤ M * μ₀.p x)
    (hcond : ∀ x y : α, x ≠ y → c * (μ₀.p x * (K₀ x).p y) ≤ μ₁.p x * (K₁ x).p y)
    (hmlsi : RealSatisfiesMLSI K₀ μ₀ ρ₀) :
    RealSatisfiesMLSI K₁ μ₁ ((c / M) * ρ₀) := by
  intro f hf
  have hent := holley_stroock_ent_perturbation hmeas fun x => le_of_lt (hf x)
  have hdir := holley_stroock_mlsi_comparison hcond hf
  have h1 : (c / M) * ρ₀ * realEnt μ₁ f ≤ (c / M) * ρ₀ * (M * realEnt μ₀ f) :=
    mul_le_mul_of_nonneg_left hent (mul_nonneg (div_nonneg hc hM.le) hρ₀)
  have h2 : (c / M) * ρ₀ * (M * realEnt μ₀ f) = c * (ρ₀ * realEnt μ₀ f) := by
    field_simp [ne_of_gt hM]
  have h3 : c * (ρ₀ * realEnt μ₀ f) ≤ c * realMLSIDirichletForm K₀ μ₀ f :=
    mul_le_mul_of_nonneg_left (hmlsi f hf) hc
  linarith

/-- **Holley–Stroock Metropolis MLSI Bound (`metropolis_holley_stroock_mlsi`):**
If proposal `Q` satisfies MLSI with constant `ρ₀ ≥ 0` wrt `realUnif`, then for all `β ≥ 0`
`metropolisRealKernel Q U β` satisfies MLSI with constant `ρ₀ · exp(-β · osc(U))` wrt
`gibbsRealDist U β`. -/
theorem metropolis_holley_stroock_mlsi [DecidableEq α] [Nonempty α]
    (Q : α → RatDist α) (U : α → ℝ) {β ρ₀ : ℝ} (hβ : 0 ≤ β) (hρ₀ : 0 ≤ ρ₀)
    (hmlsi : RealSatisfiesMLSI (fun x => ofRatDist (Q x)) realUnif ρ₀) :
    RealSatisfiesMLSI (metropolisRealKernel Q U β) (gibbsRealDist U β)
      (ρ₀ * Real.exp (-β * potentialOsc U)) := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hZpos : 0 < gibbsPartitionFnR U β := gibbsPartitionFnR_pos U β
  let M : ℝ := (Fintype.card α : ℝ) * Real.exp (-β * potentialMin U) / gibbsPartitionFnR U β
  let c : ℝ := (Fintype.card α : ℝ) * Real.exp (-β * potentialMax U) / gibbsPartitionFnR U β
  have hM : 0 < M := div_pos (mul_pos hcard (Real.exp_pos _)) hZpos
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hcard.le (Real.exp_pos _).le) hZpos.le
  have hcond : ∀ x y : α, x ≠ y →
      c * ((realUnif : RealDist α).p x * (ofRatDist (Q x)).p y) ≤
        (gibbsRealDist U β).p x * (metropolisRealKernel Q U β x).p y := by
    intro x y hxy
    rw [metropolisRealKernel_conductance_identity Q U hβ hxy]
    have hlhs : c * ((realUnif : RealDist α).p x * (ofRatDist (Q x)).p y) =
        (((Q x).p y : ℝ) / gibbsPartitionFnR U β) * Real.exp (-β * potentialMax U) := by
      simp only [c, realUnif, ofRatDist]
      field_simp [ne_of_gt hcard, ne_of_gt hZpos]
    rw [hlhs]
    have hmax : max (U x) (U y) ≤ potentialMax U :=
      max_le (le_potentialMax U x) (le_potentialMax U y)
    have hexp : Real.exp (-β * potentialMax U) ≤ Real.exp (-β * max (U x) (U y)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left hexp
      (div_nonneg (by exact_mod_cast (Q x).nonneg y) hZpos.le)
  have hratio : (c / M) * ρ₀ = ρ₀ * Real.exp (-β * potentialOsc U) := by
    have hexp_sub : Real.exp (-β * potentialMax U) / Real.exp (-β * potentialMin U) =
        Real.exp (-β * potentialOsc U) := by
      rw [← Real.exp_sub]; congr 1; unfold potentialOsc; ring
    have hcm : c / M = Real.exp (-β * potentialMax U) / Real.exp (-β * potentialMin U) := by
      simp only [c, M]
      field_simp [ne_of_gt hcard, ne_of_gt hZpos]
    rw [hcm, hexp_sub, mul_comm]
  rw [← hratio]
  exact holley_stroock_mlsi_perturbation hc hM hρ₀ (gibbs_le_realUnif_mul U hβ) hcond hmlsi

/-- Embedding preserves `realEnt` (`entR` → `realEnt`). -/
theorem ofRatDist_realEnt (π : RatDist α) (f : α → ℝ) :
    realEnt (ofRatDist π) f = entR π f := rfl

/-- Embedding preserves `realMLSIDirichletForm`. -/
theorem ofRatDist_realMLSIDirichletForm (K : α → RatDist α) (π : RatDist α) (f : α → ℝ) :
    realMLSIDirichletForm (fun x => ofRatDist (K x)) (ofRatDist π) f =
      mlsiDirichletForm K π f := rfl

/-- Embedding preserves `RealSatisfiesMLSI`. -/
theorem ofRatDist_satisfiesMLSI {K : α → RatDist α} {π : RatDist α} {ρ : ℝ}
    (hmlsi : SatisfiesMLSI K π ρ) :
    RealSatisfiesMLSI (fun x => ofRatDist (K x)) (ofRatDist π) ρ :=
  fun f hf => hmlsi f hf

end HolleyStroockPerturbation

/-! ## Section 4: Hajek (1988) Critical-Depth Logarithmic Cooling Theorem -/

section HajekOptimalAnnealing

variable {α : Type} [Fintype α]

/-- **Hajek `p`-Series Equivalence (`hajek_log_cooling_series_iff`):**
For `c > 0`, `d > 0`, and cooling schedule `T(t) = c / log(t + 2)`,
`∑_{t ≥ 0} exp(-d / T(t))` converges iff `c < d`. -/
theorem hajek_log_cooling_series_iff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Summable (fun t : ℕ => Real.exp (-d / (c / Real.log ((t + 2 : ℕ) : ℝ)))) ↔ c < d := by
  have hterm : ∀ t : ℕ,
      Real.exp (-d / (c / Real.log ((t + 2 : ℕ) : ℝ))) =
        1 / ((t + 2 : ℕ) : ℝ) ^ (d / c) := fun t => by
    have hpos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((t + 2 : ℕ) : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast (by omega : 1 < t + 2)
    have harg : -d / (c / Real.log ((t + 2 : ℕ) : ℝ)) =
        Real.log ((t + 2 : ℕ) : ℝ) * (-(d / c)) := by
      field_simp [ne_of_gt hc, ne_of_gt hlog_pos]
    rw [harg, ← Real.rpow_def_of_pos hpos, Real.rpow_neg hpos.le, one_div]
  simp_rw [hterm]
  rw [summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (d / c)) 2,
    Real.summable_one_div_nat_rpow, one_lt_div hc]

/-- Time-inhomogeneous Markov chain state distribution `ν_t` after `t` steps of `K_0, ..., K_{t-1}`. -/
def inhomogRun (K : ℕ → α → RealDist α) (ν₀ : RealDist α) : ℕ → RealDist α
  | 0 => ν₀
  | t + 1 => realMarkovStep (K t) (inhomogRun K ν₀ t)

/-- Time-inhomogeneous Simulated Annealing chain under inverse-temperature schedule `β : ℕ → ℝ`. -/
noncomputable def annealRun [DecidableEq α] (Q : α → RatDist α) (U : α → ℝ)
    (β : ℕ → ℝ) (ν₀ : RealDist α) : ℕ → RealDist α :=
  inhomogRun (fun t => metropolisRealKernel Q U (β t)) ν₀

/-- Total-variation bound on set probabilities: `|P_ν(S) - P_π(S)| ≤ 2 · d_TV(ν, π)`. -/
theorem realProbSet_diff_le_two_mul_tv (ν π : RealDist α) (S : Finset α) :
    |realProbSet ν S - realProbSet π S| ≤ 2 * realTVDist ν π := by
  unfold realProbSet realTVDist
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x ∈ S, (ν.p x - π.p x)| ≤ ∑ x ∈ S, |ν.p x - π.p x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : α, |ν.p x - π.p x| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => abs_nonneg _)
    _ = 2 * ((1 / 2 : ℝ) * ∑ x : α, |ν.p x - π.p x|) := by ring

/-- **Hajek Necessary Condition (Uniform-Floor Cup Trapping, `hajek_necessary_cup_trapping`):**
If `C = cupSublevel adj Uq x₀ h` is a cup whose states all satisfy `Uq z ≤ h - d` (`d ≥ 0`) and
`Q` is supported on `adj`, then for any nonnegative inverse-temperature schedule `β` starting at
`realDirac x₀` (`x₀ ∈ C`),
`P(X_t ∉ C) ≤ ∑_{s < t} exp(-d · β_s)`. -/
theorem hajek_necessary_cup_trapping [DecidableEq α] [Nonempty α]
    {adj : α → α → Bool} {Q : α → RatDist α}
    (hsupp : ∀ x y : α, x ≠ y → 0 < (Q x).p y → adj x y = true)
    (Uq : α → ℚ) {x₀ : α} {h d : ℚ}
    (hx₀ : x₀ ∈ cupSublevel adj Uq x₀ h)
    (hfloor : ∀ z ∈ cupSublevel adj Uq x₀ h, Uq z ≤ h - d)
    {β : ℕ → ℝ} (hβ : ∀ t : ℕ, 0 ≤ β t) :
    let C := cupSublevel adj Uq x₀ h
    let U : α → ℝ := fun z => (Uq z : ℝ)
    ∀ t : ℕ,
      realProbSet (annealRun Q U β (realDirac x₀) t) (Finset.univ \ C) ≤
        ∑ s ∈ Finset.range t, Real.exp (-(d : ℝ) * β s) := by
  intro C U t
  induction t with
  | zero =>
    simp only [annealRun, inhomogRun, realProbSet, Finset.range_zero, Finset.sum_empty]
    have hx_nmem : x₀ ∉ Finset.univ \ C := fun hm => (Finset.mem_sdiff.mp hm).2 hx₀
    exact le_of_eq <| Finset.sum_eq_zero fun x hx => by
      have hne : x ≠ x₀ := fun heq => hx_nmem (heq ▸ hx)
      simp [realDirac, hne]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    let νt := annealRun Q U β (realDirac x₀) t
    let Mt := metropolisRealKernel Q U (β t)
    have hstep_eq : realProbSet (annealRun Q U β (realDirac x₀) (t + 1)) (Finset.univ \ C) =
        ∑ x : α, νt.p x * ∑ y ∈ Finset.univ \ C, (Mt x).p y := by
      change ∑ y ∈ Finset.univ \ C, (realMarkovStep Mt νt).p y = _
      simp_rw [realMarkovStep_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have hsplit_x : (∑ x : α, νt.p x * ∑ y ∈ Finset.univ \ C, (Mt x).p y) =
        (∑ x ∈ C, νt.p x * ∑ y ∈ Finset.univ \ C, (Mt x).p y) +
        (∑ x ∈ Finset.univ \ C, νt.p x * ∑ y ∈ Finset.univ \ C, (Mt x).p y) := by
      have hu : (Finset.univ : Finset α) = C ∪ (Finset.univ \ C) := by
        ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union disjoint_sdiff_self_right, ← hu]
    have hstay_out : ∑ x ∈ Finset.univ \ C, νt.p x * ∑ y ∈ Finset.univ \ C, (Mt x).p y ≤
        realProbSet νt (Finset.univ \ C) :=
      Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (νt.nonneg x) <|
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => (Mt x).nonneg _).trans
          (Mt x).sum_one.le
    have hexit_in : ∀ x ∈ C, ∑ y ∈ Finset.univ \ C, (Mt x).p y ≤
        Real.exp (-(d : ℝ) * β t) := fun x hx => by
      have hterm : ∀ y ∈ Finset.univ \ C,
          (Mt x).p y ≤ ((Q x).p y : ℝ) * Real.exp (-(d : ℝ) * β t) := fun y hy => by
        have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
        have hne : y ≠ x := fun heq => hyC (heq ▸ hx)
        simp only [Mt, metropolisRealKernel, hne, ↓reduceIte]
        by_cases hq : 0 < (Q x).p y
        · have hbh := cupSublevel_boundary_height Uq hx hyC (hsupp x y hne.symm hq)
          have hgap_r : (d : ℝ) ≤ U y - U x := by
            dsimp [U]; exact_mod_cast (by linarith [hfloor x hx, hbh.2] : d ≤ Uq y - Uq x)
          have hmin : min 1 (Real.exp (-β t * (U y - U x))) ≤ Real.exp (-(d : ℝ) * β t) :=
            le_trans (min_le_right _ _) (Real.exp_le_exp.mpr (by nlinarith [hβ t]))
          exact mul_le_mul_of_nonneg_left hmin (by exact_mod_cast (Q x).nonneg y)
        · simp [le_antisymm (not_lt.mp hq) ((Q x).nonneg y)]
      calc
        ∑ y ∈ Finset.univ \ C, (Mt x).p y
            ≤ (∑ y ∈ Finset.univ \ C, ((Q x).p y : ℝ)) * Real.exp (-(d : ℝ) * β t) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
        _ ≤ 1 * Real.exp (-(d : ℝ) * β t) := mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                fun _ _ _ => by exact_mod_cast (Q x).nonneg _).trans (by exact_mod_cast (Q x).sum_one.le))
              (Real.exp_pos _).le
        _ = Real.exp (-(d : ℝ) * β t) := one_mul _
    have hexit_sum : ∑ x ∈ C, νt.p x * ∑ y ∈ Finset.univ \ C, (Mt x).p y ≤
        Real.exp (-(d : ℝ) * β t) := by
      calc
        _ ≤ (∑ x ∈ C, νt.p x) * Real.exp (-(d : ℝ) * β t) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hexit_in x hx) (νt.nonneg x)
        _ ≤ 1 * Real.exp (-(d : ℝ) * β t) := mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
                fun _ _ _ => νt.nonneg _).trans νt.sum_one.le) (Real.exp_pos _).le
        _ = Real.exp (-(d : ℝ) * β t) := one_mul _
    rw [hstep_eq, hsplit_x]; linarith

/-- Explicit 4-state multilevel energy ladder adjacency `0 — 1 — 2 — 3`. -/
def ladderAdj (u v : Fin 4) : Bool :=
  (u.1 + 1 == v.1) || (v.1 + 1 == u.1)

/-- Explicit 4-state multilevel potential `U = [0, 1, 2, -1]` (local minimum `0` has `stateDepth = 2`,
while every single uphill step jumps by only `+1`). -/
def ladderU : Fin 4 → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => -1

/-- Real-valued potential for the 4-state multilevel ladder. -/
noncomputable def ladderUR (z : Fin 4) : ℝ := (ladderU z : ℝ)

/-- Symmetric rational proposal `ladderQ` along `ladderAdj` (`Q(x, y) = 1/2` on neighbors). -/
def ladderQ (x : Fin 4) : RatDist (Fin 4) where
  p y := match x, y with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 2
    | 1, 0 => 1 / 2 | 1, 2 => 1 / 2
    | 2, 1 => 1 / 2 | 2, 3 => 1 / 2
    | 3, 2 => 1 / 2 | 3, 3 => 1 / 2
    | _, _ => 0
  nonneg y := by fin_cases x <;> fin_cases y <;> norm_num
  sum_one := by fin_cases x <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Symmetry of `ladderQ`. -/
theorem ladderQ_symm (x y : Fin 4) : (ladderQ x).p y = (ladderQ y).p x := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Exact global minimum characterization for the 4-state multilevel ladder: `globalMinSet ladderU = {3}`. -/
theorem ladder_globalMinSet : globalMinSet ladderU = ({3} : Finset (Fin 4)) := by
  ext x
  fin_cases x <;> norm_num [globalMinSet, ladderU, Fin.forall_fin_succ]

/-- Every walk from `x ∈ {0, 1}` reaching `{2, 3}` on `ladderAdj` visits vertex `2`. -/
theorem ladder_walk_visits_two :
    ∀ (x : Fin 4) (s : List (Fin 4)),
      x.1 < 2 → IsWalk ladderAdj x s → 2 ≤ (walkLast x s).1 → (2 : Fin 4) ∈ s
  | x, [], _, _, hl => by exfalso; simp [walkLast] at hl; omega
  | x, y :: rest, hx, hw, hl => by
    have hadj : ladderAdj x y = true := hw.1
    have hy_mem_or_lt : y.1 = 2 ∨ y.1 < 2 := by
      revert hx hadj; fin_cases x <;> fin_cases y <;> decide
    rcases hy_mem_or_lt with hy2 | hylt
    · have hy_eq : y = 2 := Fin.ext hy2
      rw [hy_eq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ladder_walk_visits_two y rest hylt hw.2 hl)

/-- **Exact Multilevel Critical Depth Witness (`ladder_criticalDepth_eq_two`):**
On the 4-state ladder `0 — 1 — 2 — 3` (`U = [0, 1, 2, -1]`), `stateDepth ladderAdj ladderU 0 = 2`,
`stateDepth` vanishes at `1, 2, 3`, and `criticalDepth ladderAdj ladderU = 2`. -/
theorem ladder_criticalDepth_eq_two :
    stateDepth ladderAdj ladderU 0 = 2 ∧ criticalDepth ladderAdj ladderU = 2 := by
  have hw03 : IsWalk ladderAdj 0 [1, 2, 3] := by simp [IsWalk, ladderAdj]
  have hr03 : IsReachable ladderAdj 0 3 := ⟨[1, 2, 3], hw03, rfl⟩
  have hmem3 : (3 : Fin 4) ∈ lowerEnergyTargets ladderAdj ladderU 0 := by
    simp only [lowerEnergyTargets, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq, validWalksSet_nonempty_iff]
    exact ⟨by norm_num [ladderU], hr03⟩
  have hne0 : (lowerEnergyTargets ladderAdj ladderU 0).Nonempty := ⟨3, hmem3⟩
  have hch_le : commHeight ladderAdj ladderU 0 3 ≤ 2 := by
    have hle : commHeight ladderAdj ladderU 0 3 ≤ walkPeak ladderU 0 [1, 2, 3] :=
      commHeight_le_of_walk ladderU hw03 rfl
    have hpk : walkPeak ladderU 0 [1, 2, 3] = 2 := by simp [walkPeak, ladderU]; norm_num
    exact le_trans hle hpk.le
  have hch_ge : 2 ≤ commHeight ladderAdj ladderU 0 3 := by
    obtain ⟨s, _, hw, hl, hpk⟩ := exists_walk_eq_commHeight ladderU hr03
    have h2 : (2 : Fin 4) ∈ s := ladder_walk_visits_two 0 s (by omega) hw (by rw [hl]; decide)
    have hle := mem_le_walkPeak ladderU 0 s (List.mem_cons_of_mem _ h2)
    rw [hpk] at hle; simpa [ladderU] using hle
  have hch03 : commHeight ladderAdj ladderU 0 3 = 2 := le_antisymm hch_le hch_ge
  have hlt0 : ∀ y ∈ lowerEnergyTargets ladderAdj ladderU 0, y = 3 := by
    intro y hy
    simp only [lowerEnergyTargets, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hy
    fin_cases y <;> first | (exfalso; norm_num [ladderU] at hy; done) | rfl
  have hd0 : stateDepth ladderAdj ladderU 0 = 2 := by
    unfold stateDepth; simp only [hne0, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le (f := fun z => commHeight ladderAdj ladderU 0 z - ladderU 0) hmem3
      exact le_trans hle (by rw [hch03]; norm_num [ladderU])
    · refine Finset.le_inf' hne0 _ fun y hy => ?_
      rw [hlt0 y hy, hch03]; norm_num [ladderU]
  have hd1 := stateDepth_eq_zero_of_non_localMin ladderAdj ladderU (x := 1) (y := 0)
    (by simp [ladderAdj]) (by norm_num [ladderU])
  have hd2 := stateDepth_eq_zero_of_non_localMin ladderAdj ladderU (x := 2) (y := 1)
    (by simp [ladderAdj]) (by norm_num [ladderU])
  have hd3 := stateDepth_eq_zero_of_globalMin ladderAdj ladderU (x := 3)
    (by simp [ladder_globalMinSet])
  have hcrit : criticalDepth ladderAdj ladderU = 2 := by
    unfold criticalDepth
    rw [show (Finset.univ : Finset (Fin 4)) = insert 0 (insert 1 (insert 2 {3})) by decide,
      Finset.fold_insert (by decide), Finset.fold_insert (by decide),
      Finset.fold_insert (by decide), Finset.fold_singleton, hd0, hd1, hd2, hd3]
    norm_num
  exact ⟨hd0, hcrit⟩

/-- Explicit Metropolis transition probabilities on the 4-state multilevel ladder. -/
theorem ladder_metropolis_vals {b : ℝ} (hb : 0 ≤ b) :
    (1 / 2 : ℝ) ≤ (metropolisRealKernel ladderQ ladderUR b 0).p 0 ∧
    (metropolisRealKernel ladderQ ladderUR b 0).p 1 = (1 / 2 : ℝ) * Real.exp (-b) ∧
    (metropolisRealKernel ladderQ ladderUR b 0).p 2 = 0 ∧
    (metropolisRealKernel ladderQ ladderUR b 0).p 3 = 0 ∧
    (metropolisRealKernel ladderQ ladderUR b 1).p 1 ≤ (1 / 2 : ℝ) ∧
    (metropolisRealKernel ladderQ ladderUR b 1).p 2 = (1 / 2 : ℝ) * Real.exp (-b) ∧
    (metropolisRealKernel ladderQ ladderUR b 1).p 3 = 0 ∧
    (metropolisRealKernel ladderQ ladderUR b 2).p 1 = (1 / 2 : ℝ) ∧
    (metropolisRealKernel ladderQ ladderUR b 2).p 2 = 0 ∧
    (metropolisRealKernel ladderQ ladderUR b 2).p 3 = (1 / 2 : ℝ) ∧
    (metropolisRealKernel ladderQ ladderUR b 3).p 1 = 0 ∧
    (metropolisRealKernel ladderQ ladderUR b 3).p 2 = (1 / 2 : ℝ) * Real.exp (-3 * b) ∧
    (metropolisRealKernel ladderQ ladderUR b 3).p 3 ≤ 1 := by
  have hU0 : ladderUR 0 = 0 := by norm_num [ladderUR, ladderU]
  have hU1 : ladderUR 1 = 1 := by norm_num [ladderUR, ladderU]
  have hU2 : ladderUR 2 = 2 := by norm_num [ladderUR, ladderU]
  have hU3 : ladderUR 3 = -1 := by norm_num [ladderUR, ladderU]
  have hq01 : ((ladderQ 0).p 1 : ℝ) = 1 / 2 := by norm_num [ladderQ]
  have hq02 : ((ladderQ 0).p 2 : ℝ) = 0 := by norm_num [ladderQ]
  have hq03 : ((ladderQ 0).p 3 : ℝ) = 0 := by norm_num [ladderQ]
  have hq10 : ((ladderQ 1).p 0 : ℝ) = 1 / 2 := by norm_num [ladderQ]
  have hq12 : ((ladderQ 1).p 2 : ℝ) = 1 / 2 := by norm_num [ladderQ]
  have hq13 : ((ladderQ 1).p 3 : ℝ) = 0 := by norm_num [ladderQ]
  have hq20 : ((ladderQ 2).p 0 : ℝ) = 0 := by norm_num [ladderQ]
  have hq21 : ((ladderQ 2).p 1 : ℝ) = 1 / 2 := by norm_num [ladderQ]
  have hq23 : ((ladderQ 2).p 3 : ℝ) = 1 / 2 := by norm_num [ladderQ]
  have hq30 : ((ladderQ 3).p 0 : ℝ) = 0 := by norm_num [ladderQ]
  have hq31 : ((ladderQ 3).p 1 : ℝ) = 0 := by norm_num [ladderQ]
  have hq32 : ((ladderQ 3).p 2 : ℝ) = 1 / 2 := by norm_num [ladderQ]
  have h00 : (1 / 2 : ℝ) ≤ (metropolisRealKernel ladderQ ladderUR b 0).p 0 := by
    simp only [metropolisRealKernel, ↓reduceIte]
    rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hq01, hq02, hq03, hU0, hU1]
    simp only [zero_mul, add_zero]
    rw [show -b * (1 - 0) = -b by ring, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
    linarith [Real.exp_le_one_iff.mpr (show -b ≤ 0 by linarith)]
  have h01 : (metropolisRealKernel ladderQ ladderUR b 0).p 1 = (1 / 2 : ℝ) * Real.exp (-b) := by
    simp only [metropolisRealKernel, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, hq01, hU0, hU1]
    rw [show -b * (1 - 0) = -b by ring, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
  have h02 : (metropolisRealKernel ladderQ ladderUR b 0).p 2 = 0 := by
    simp [metropolisRealKernel, hq02]
  have h03 : (metropolisRealKernel ladderQ ladderUR b 0).p 3 = 0 := by
    simp [metropolisRealKernel, hq03]
  have h11 : (metropolisRealKernel ladderQ ladderUR b 1).p 1 ≤ (1 / 2 : ℝ) := by
    simp only [metropolisRealKernel, ↓reduceIte]
    rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hq10, hq12, hq13, hU0, hU1, hU2]
    have he1 : min (1 : ℝ) (Real.exp (-b * (0 - 1))) = 1 := by
      rw [show -b * (0 - 1) = b by ring]; exact min_eq_left (Real.one_le_exp hb)
    rw [he1]
    simp only [zero_mul, add_zero]
    rw [show -b * (2 - 1) = -b by ring, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
    linarith [(Real.exp_pos (-b)).le]
  have h12 : (metropolisRealKernel ladderQ ladderUR b 1).p 2 = (1 / 2 : ℝ) * Real.exp (-b) := by
    simp only [metropolisRealKernel, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte, hq12, hU1, hU2]
    rw [show -b * (2 - 1) = -b by ring, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
  have h13 : (metropolisRealKernel ladderQ ladderUR b 1).p 3 = 0 := by
    simp [metropolisRealKernel, hq13]
  have h21 : (metropolisRealKernel ladderQ ladderUR b 2).p 1 = (1 / 2 : ℝ) := by
    simp only [metropolisRealKernel, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, hq21, hU1, hU2]
    rw [show -b * (1 - 2) = b by ring, min_eq_left (Real.one_le_exp hb), mul_one]
  have h22 : (metropolisRealKernel ladderQ ladderUR b 2).p 2 = 0 := by
    simp only [metropolisRealKernel, ↓reduceIte]
    rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hq20, hq21, hq23, hU1, hU2, hU3]
    have he1 : min (1 : ℝ) (Real.exp (-b * (1 - 2))) = 1 := by
      rw [show -b * (1 - 2) = b by ring]; exact min_eq_left (Real.one_le_exp hb)
    have he2 : min (1 : ℝ) (Real.exp (-b * (-1 - 2))) = 1 := by
      rw [show -b * (-1 - 2) = 3 * b by ring]; exact min_eq_left (Real.one_le_exp (by linarith))
    rw [he1, he2]; ring
  have h23 : (metropolisRealKernel ladderQ ladderUR b 2).p 3 = (1 / 2 : ℝ) := by
    simp only [metropolisRealKernel, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, hq23, hU2, hU3]
    rw [show -b * (-1 - 2) = 3 * b by ring, min_eq_left (Real.one_le_exp (by linarith)), mul_one]
  have h31 : (metropolisRealKernel ladderQ ladderUR b 3).p 1 = 0 := by
    simp [metropolisRealKernel, hq31]
  have h32 : (metropolisRealKernel ladderQ ladderUR b 3).p 2 = (1 / 2 : ℝ) * Real.exp (-3 * b) := by
    simp only [metropolisRealKernel, show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, hq32, hU2, hU3]
    rw [show -b * (2 - (-1)) = -3 * b by ring, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
  have h33 : (metropolisRealKernel ladderQ ladderUR b 3).p 3 ≤ 1 :=
    Finset.single_le_sum (fun y _ => (metropolisRealKernel ladderQ ladderUR b 3).nonneg y)
      (Finset.mem_univ (3 : Fin 4)) |>.trans (metropolisRealKernel ladderQ ladderUR b 3).sum_one.le
  exact ⟨h00, h01, h02, h03, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩

/-- **Hajek Multilevel Necessary Cooling Theorem (`hajek_multilevel_ladder_necessity`):**
On the 4-state multilevel ladder (`d* = 2`, single-step barrier `1 < 2`), EVERY logarithmic cooling
schedule `T(t) = c / log(t + 2)` with `0 < c < 2` fails to converge to `globalMinSet ladderU = {3}`
when initialized at local minimum `0`:
`¬ Tendsto (fun t => realProbSet (annealRun ladderQ U β (realDirac 0) t) {3}) atTop (𝓝 1)`. -/
theorem hajek_multilevel_ladder_necessity {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    let U : Fin 4 → ℝ := ladderUR
    let β : ℕ → ℝ := fun t => Real.log ((t + 2 : ℕ) : ℝ) / c
    ¬ Tendsto
        (fun t => realProbSet (annealRun ladderQ U β (realDirac 0) t) (globalMinSet ladderU))
        atTop (𝓝 1) := by
  intro U β htend
  have hβ_nn : ∀ t : ℕ, 0 ≤ β t := fun t =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t + 2))) hc0.le
  have hβ_mono : Monotone β := fun a b hab =>
    div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)) hc0.le
  have hsum_2 : Summable (fun t : ℕ => Real.exp (-2 * β t)) := by
    have hiff := (hajek_log_cooling_series_iff hc0 (by norm_num : (0 : ℝ) < 2)).mpr hc2
    have heq : (fun t : ℕ => Real.exp (-2 / (c / Real.log ((t + 2 : ℕ) : ℝ)))) =
        (fun t : ℕ => Real.exp (-2 * β t)) := by
      funext t; congr 1; simp only [β]; field_simp [ne_of_gt hc0]
    rw [← heq]; exact hiff
  have htend_beta : Tendsto β atTop atTop :=
    (Real.tendsto_log_atTop.comp (by
      simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop).atTop_add
        tendsto_const_nhds)).atTop_div_const hc0
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (htend_beta.eventually_ge_atTop (1 / 2 : ℝ))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum_2.hasSum.tendsto_sum_nat (1 / 6 : ℝ) (by norm_num)
  let t₀ := max N₁ N₂
  have htail_ub : ∀ m : ℕ, ∑ k ∈ Finset.range m, Real.exp (-2 * β (t₀ + k)) ≤ 1 / 6 := fun m => by
    have hsub : ∑ k ∈ Finset.range m, Real.exp (-2 * β (t₀ + k)) =
        (∑ k ∈ Finset.range (t₀ + m), Real.exp (-2 * β k)) -
          (∑ k ∈ Finset.range t₀, Real.exp (-2 * β k)) := by
      rw [Finset.sum_range_add, add_sub_cancel_left]
    have hle_tsum := hsum_2.sum_le_tsum (Finset.range (t₀ + m)) (fun k _ => (Real.exp_pos _).le)
    have hpre := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Real.exp (-2 * β k))
      (Finset.range_mono (le_max_left N₁ N₂)) (fun _ _ _ => (Real.exp_pos _).le)
    have hdist := hN₁ N₁ le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hstay0_lb : (1 / 2 : ℝ) ^ t₀ ≤ (annealRun ladderQ U β (realDirac 0) t₀).p 0 := by
    have hind : ∀ s : ℕ, (1 / 2 : ℝ) ^ s ≤ (annealRun ladderQ U β (realDirac 0) s).p 0 := by
      intro s
      induction s with
      | zero => simp [annealRun, inhomogRun, realDirac]
      | succ s ih =>
        let νs := annealRun ladderQ U β (realDirac 0) s
        have hM00 := (ladder_metropolis_vals (hβ_nn s)).1
        have hstep0 : (1 / 2 : ℝ) * νs.p 0 ≤
            (realMarkovStep (metropolisRealKernel ladderQ U (β s)) νs).p 0 := by
          rw [realMarkovStep_apply, Fin.sum_univ_four]
          nlinarith [νs.nonneg 0, νs.nonneg 1, νs.nonneg 2, νs.nonneg 3,
            (metropolisRealKernel ladderQ U (β s) 1).nonneg 0,
            (metropolisRealKernel ladderQ U (β s) 2).nonneg 0,
            (metropolisRealKernel ladderQ U (β s) 3).nonneg 0]
        rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) hstep0
    exact hind t₀
  let β' : ℕ → ℝ := fun k => β (t₀ + k)
  let ν' : ℕ → RealDist (Fin 4) := annealRun ladderQ U β' (realDirac 0)
  have hcomp_nu : ∀ k : ℕ, ∀ x : Fin 4,
      (annealRun ladderQ U β (realDirac 0) t₀).p 0 * (ν' k).p x ≤
        (annealRun ladderQ U β (realDirac 0) (t₀ + k)).p x := by
    intro k
    induction k with
    | zero =>
      intro x; by_cases hx : x = 0
      · subst hx; simp [ν', annealRun, inhomogRun, realDirac]
      · simp [ν', annealRun, inhomogRun, realDirac, hx]
        exact (annealRun ladderQ U β (realDirac 0) t₀).nonneg x
    | succ k ih =>
      intro x
      change (annealRun ladderQ U β (realDirac 0) t₀).p 0 *
          (realMarkovStep (metropolisRealKernel ladderQ U (β' k)) (ν' k)).p x ≤
        (realMarkovStep (metropolisRealKernel ladderQ U (β (t₀ + k)))
          (annealRun ladderQ U β (realDirac 0) (t₀ + k))).p x
      simp only [realMarkovStep_apply, Finset.mul_sum, β']
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih y)
        ((metropolisRealKernel ladderQ U (β (t₀ + k)) y).nonneg x)
  let u : ℕ → ℝ := fun k => 2 * Real.exp (-β' k) * (ν' k).p 1 + (ν' k).p 2
  have hu0 : u 0 = 0 := by simp [u, ν', annealRun, inhomogRun, realDirac]
  have hu_nn : ∀ k : ℕ, 0 ≤ u k := fun k =>
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) ((ν' k).nonneg 1))
      ((ν' k).nonneg 2)
  have hu_step : ∀ k : ℕ, u (k + 1) ≤ (3 / 2 : ℝ) * Real.exp (-2 * β' k) + (3 / 4 : ℝ) * u k := by
    intro k
    have hb_ge : (1 / 2 : ℝ) ≤ β' k := hN₂ (t₀ + k) (le_trans (le_max_right N₁ N₂) (Nat.le_add_right t₀ k))
    have hb_nn : 0 ≤ β' k := hβ_nn (t₀ + k)
    have hb_mono : β' k ≤ β' (k + 1) := hβ_mono (Nat.add_le_add_left (Nat.le_succ k) t₀)
    obtain ⟨_, h01, h02, _, h11, h12, _, h21, h22, _, h31, h32, _⟩ := ladder_metropolis_vals hb_nn
    have hnu1 : (ν' (k + 1)).p 1 ≤
        (1 / 2 : ℝ) * Real.exp (-β' k) + (1 / 2 : ℝ) * (ν' k).p 1 + (1 / 2 : ℝ) * (ν' k).p 2 := by
      change (realMarkovStep (metropolisRealKernel ladderQ ladderUR (β' k)) (ν' k)).p 1 ≤ _
      rw [realMarkovStep_apply, Fin.sum_univ_four, h01, h21, h31, mul_zero, add_zero]
      have hle0 : (ν' k).p 0 ≤ 1 := by
        have hs := (ν' k).sum_one
        have h0 := Finset.single_le_sum (fun y _ => (ν' k).nonneg y) (Finset.mem_univ (0 : Fin 4))
        linarith
      nlinarith [Real.exp_pos (-β' k), (ν' k).nonneg 1]
    have hnu2 : (ν' (k + 1)).p 2 ≤
        (1 / 2 : ℝ) * Real.exp (-β' k) * (ν' k).p 1 + (1 / 2 : ℝ) * Real.exp (-2 * β' k) := by
      change (realMarkovStep (metropolisRealKernel ladderQ ladderUR (β' k)) (ν' k)).p 2 ≤ _
      rw [realMarkovStep_apply, Fin.sum_univ_four, h02, h12, h22, h32, mul_zero, zero_add,
        mul_zero, add_zero]
      have hle3 : (ν' k).p 3 ≤ 1 := by
        have hs := (ν' k).sum_one
        have h3 := Finset.single_le_sum (fun y _ => (ν' k).nonneg y) (Finset.mem_univ (3 : Fin 4))
        linarith
      have hexp32 : Real.exp (-3 * β' k) ≤ Real.exp (-2 * β' k) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.exp_pos (-3 * β' k)]
    have hexp_next : Real.exp (-β' (k + 1)) ≤ Real.exp (-β' k) := Real.exp_le_exp.mpr (by linarith)
    have hexp_bound : Real.exp (-β' k) ≤ (2 / 3 : ℝ) := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (β' k) := by linarith [Real.add_one_le_exp (β' k)]
      have hinv := (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 3 / 2)).mpr h1
      rw [← Real.exp_neg] at hinv; linarith
    have hexp_sq : Real.exp (-β' k) * Real.exp (-β' k) = Real.exp (-2 * β' k) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpart1 : 2 * Real.exp (-β' (k + 1)) * (ν' (k + 1)).p 1 ≤
        Real.exp (-2 * β' k) + Real.exp (-β' k) * (ν' k).p 1 +
          Real.exp (-β' k) * (ν' k).p 2 := by
      have h1 : 2 * Real.exp (-β' (k + 1)) * (ν' (k + 1)).p 1 ≤
          2 * Real.exp (-β' k) * (ν' (k + 1)).p 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_next (by norm_num))
          ((ν' (k + 1)).nonneg 1)
      have h2 : 2 * Real.exp (-β' k) * (ν' (k + 1)).p 1 ≤
          2 * Real.exp (-β' k) * ((1 / 2 : ℝ) * Real.exp (-β' k) +
            (1 / 2 : ℝ) * (ν' k).p 1 + (1 / 2 : ℝ) * (ν' k).p 2) :=
        mul_le_mul_of_nonneg_left hnu1 (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      nlinarith [hexp_sq]
    have hpart2 : Real.exp (-β' k) * (ν' k).p 2 ≤ (3 / 4 : ℝ) * (ν' k).p 2 :=
      mul_le_mul_of_nonneg_right (by linarith) ((ν' k).nonneg 2)
    dsimp [u]; linarith
  have hsum_u : ∀ m : ℕ, ∑ k ∈ Finset.range m, u k ≤ 6 * ∑ k ∈ Finset.range m, Real.exp (-2 * β' k) := by
    intro m
    have hstep_sum : ∑ k ∈ Finset.range m, u (k + 1) ≤
        (3 / 2 : ℝ) * (∑ k ∈ Finset.range m, Real.exp (-2 * β' k)) +
        (3 / 4 : ℝ) * ∑ k ∈ Finset.range m, u k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hu_step k
    have hshift : (∑ k ∈ Finset.range m, u k) + u m = (∑ k ∈ Finset.range m, u (k + 1)) + u 0 := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
    linarith [hu_nn m]
  have hnu3_step : ∀ k : ℕ, (ν' (k + 1)).p 3 ≤ (ν' k).p 3 + (1 / 2 : ℝ) * (ν' k).p 2 := fun k => by
    obtain ⟨_, _, _, h03, _, _, h13, _, _, h23, _, _, h33⟩ := ladder_metropolis_vals (hβ_nn (t₀ + k))
    change (realMarkovStep (metropolisRealKernel ladderQ ladderUR (β' k)) (ν' k)).p 3 ≤ _
    rw [realMarkovStep_apply, Fin.sum_univ_four, h03, h13, h23, mul_zero, mul_zero, zero_add, zero_add]
    nlinarith [(ν' k).nonneg 3]
  have hnu3_ub : ∀ m : ℕ, (ν' m).p 3 ≤ 1 / 2 := by
    intro m
    have hsum_3 : (ν' m).p 3 ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (ν' k).p 2 := by
      induction m with
      | zero => simp [ν', annealRun, inhomogRun, realDirac]
      | succ m ih => rw [Finset.sum_range_succ, mul_add]; linarith [hnu3_step m]
    have hnu2_le_u : ∑ k ∈ Finset.range m, (ν' k).p 2 ≤ ∑ k ∈ Finset.range m, u k :=
      Finset.sum_le_sum fun k _ => by
        have hnn1 : 0 ≤ (ν' k).p 1 := (ν' k).nonneg 1
        have hpos : 0 ≤ 2 * Real.exp (-β' k) * (ν' k).p 1 := by positivity
        dsimp [u]; linarith
    have htail := htail_ub m
    have h6 : ∑ k ∈ Finset.range m, u k ≤ 1 := by linarith [hsum_u m]
    linarith
  let δ : ℝ := (1 / 2 : ℝ) ^ t₀ * (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hcomp_trap : ∀ m : ℕ,
      realProbSet (annealRun ladderQ U β (realDirac 0) (t₀ + m)) (globalMinSet ladderU) ≤ 1 - δ := fun m => by
    rw [ladder_globalMinSet]; simp only [realProbSet, Finset.sum_singleton]
    let μ := annealRun ladderQ U β (realDirac 0) (t₀ + m)
    have h0 := hcomp_nu m 0; have h1 := hcomp_nu m 1; have h2 := hcomp_nu m 2
    have hrem' : (1 / 2 : ℝ) ≤ (ν' m).p 0 + (ν' m).p 1 + (ν' m).p 2 := by
      have hs := (ν' m).sum_one; rw [Fin.sum_univ_four] at hs; linarith [hnu3_ub m]
    have hlb : δ ≤ (annealRun ladderQ U β (realDirac 0) t₀).p 0 * ((ν' m).p 0 + (ν' m).p 1 + (ν' m).p 2) :=
      mul_le_mul hstay0_lb hrem' (by norm_num) ((annealRun ladderQ U β (realDirac 0) t₀).nonneg 0)
    have hsμ := μ.sum_one; rw [Fin.sum_univ_four] at hsμ
    linarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (htend.comp (tendsto_add_atTop_nat t₀)) δ hδ_pos
  have hclose := hM M le_rfl
  rw [Real.dist_eq, abs_lt, Function.comp_apply, add_comm M t₀] at hclose
  linarith [hcomp_trap M]

/-- **Forced Inhomogeneous Contraction Lemma (`seq_decay_forced_tendsto_zero`):**
If `0 ≤ a t`, `0 ≤ γ t ≤ 1`, `a (t + 1) ≤ (1 - γ t) · a t + δ t`, `∑_{t=0}^∞ γ t = ∞`, and
`∀ η > 0, ∃ T, ∀ t ≥ T, δ t ≤ η · γ t`, then `a t → 0`. -/
theorem seq_decay_forced_tendsto_zero {a γ δ : ℕ → ℝ}
    (ha_nn : ∀ t, 0 ≤ a t) (hγ_nn : ∀ t, 0 ≤ γ t) (hγ_le1 : ∀ t, γ t ≤ 1)
    (hstep : ∀ t, a (t + 1) ≤ (1 - γ t) * a t + δ t)
    (hdiv : Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, γ t) atTop atTop)
    (hratio : ∀ η > 0, ∃ T₁ : ℕ, ∀ t ≥ T₁, δ t ≤ η * γ t) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η₀ : ℝ := ε / 2
  have hη₀ : 0 < η₀ := by dsimp [η₀]; linarith
  obtain ⟨T₁, hT₁⟩ := hratio (η₀ / 2) (by linarith)
  have hex_below : ∃ T₂ : ℕ, T₁ ≤ T₂ ∧ a T₂ ≤ η₀ := by
    by_contra hnone
    push Not at hnone
    have hdrop : ∀ k : ℕ,
        a (T₁ + k) ≤ a T₁ - (η₀ / 2) * ∑ j ∈ Finset.range k, γ (T₁ + j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hgt : η₀ < a (T₁ + k) := hnone (T₁ + k) (Nat.le_add_right T₁ k)
        have hdt : δ (T₁ + k) ≤ (η₀ / 2) * γ (T₁ + k) := hT₁ (T₁ + k) (Nat.le_add_right T₁ k)
        have h1 : γ (T₁ + k) * η₀ ≤ γ (T₁ + k) * a (T₁ + k) :=
          mul_le_mul_of_nonneg_left hgt.le (hγ_nn _)
        have hs := hstep (T₁ + k)
        rw [Finset.sum_range_succ, mul_add, show T₁ + (k + 1) = (T₁ + k) + 1 by omega]
        linarith
    have hdiv_tail : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, γ (T₁ + j)) atTop atTop := by
      have hshift : ∀ k : ℕ, ∑ j ∈ Finset.range k, γ (T₁ + j) =
          (∑ j ∈ Finset.range (k + T₁), γ j) - ∑ j ∈ Finset.range T₁, γ j := fun k => by
        rw [add_comm k T₁, Finset.sum_range_add, add_sub_cancel_left]
      simp_rw [hshift]
      simpa [sub_eq_add_neg] using
        (hdiv.comp (tendsto_add_atTop_nat T₁)).atTop_add
          (tendsto_const_nhds (x := -∑ j ∈ Finset.range T₁, γ j))
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      ((hdiv_tail.const_mul_atTop (by linarith : 0 < η₀ / 2)).eventually_gt_atTop (a T₁))
    linarith [hk k le_rfl, hdrop k, ha_nn (T₁ + k)]
  obtain ⟨T₂, hT₁₂, hAT₂⟩ := hex_below
  have hstay : ∀ k : ℕ, a (T₂ + k) ≤ η₀ := by
    intro k
    induction k with
    | zero => simpa using hAT₂
    | succ k ih =>
      have hdt := hT₁ (T₂ + k) (le_trans hT₁₂ (Nat.le_add_right T₂ k))
      have h1 : (1 - γ (T₂ + k)) * a (T₂ + k) ≤ (1 - γ (T₂ + k)) * η₀ :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hγ_le1 _))
      have h3 : 0 ≤ (η₀ / 2) * γ (T₂ + k) := mul_nonneg (by linarith) (hγ_nn _)
      rw [show T₂ + (k + 1) = (T₂ + k) + 1 by omega]
      linarith [hstep (T₂ + k)]
  refine ⟨T₂, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn t)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hk := hstay k; dsimp [η₀] at hk; linarith

/-- Monotonicity of `RealSpectralGap` under decreasing spectral-gap lower bounds. -/
theorem realSpectralGap_mono {K : α → RealDist α} {π : RealDist α} {γ₁ γ₂ : ℝ}
    (hle : γ₁ ≤ γ₂) (hgap : RealSpectralGap K π γ₂) : RealSpectralGap K π γ₁ :=
  fun f => le_trans (mul_le_mul_of_nonneg_right hle
    (Finset.sum_nonneg fun x _ => mul_nonneg (π.nonneg x) (sq_nonneg _))) (hgap f)

/-- **Gibbs Temperature-Shift Density Ratio (`gibbs_beta_shift_ratio`):**
For `β₁ ≤ β₂`, every state `x` satisfies
`π_{β₁}(x) ≤ exp((β₂ - β₁) · osc(U)) · π_{β₂}(x)`. -/
theorem gibbs_beta_shift_ratio [Nonempty α] (U : α → ℝ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (x : α) :
    (gibbsRealDist U β₁).p x ≤
      Real.exp ((β₂ - β₁) * potentialOsc U) * (gibbsRealDist U β₂).p x := by
  have hZ1 : 0 < gibbsPartitionFnR U β₁ := gibbsPartitionFnR_pos U β₁
  have hZ2 : 0 < gibbsPartitionFnR U β₂ := gibbsPartitionFnR_pos U β₂
  simp only [gibbsRealDist]
  rw [mul_div_assoc', div_le_div_iff₀ hZ1 hZ2]
  unfold gibbsPartitionFnR
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hterm : Real.exp (-β₁ * U x) * Real.exp (-β₂ * U y) ≤
      Real.exp ((β₂ - β₁) * potentialOsc U) * Real.exp (-β₂ * U x) * Real.exp (-β₁ * U y) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hosc := sub_le_potentialOsc U x y
    have hsub : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ
    nlinarith
  linarith

/-- Second-moment formula `χ²(ν ‖ π) + 1 = ∑_x ν(x)² / π(x)` for everywhere-positive `π`. -/
theorem realChiSq_pos_eq_sum_sq_div_sub_one {ν π : RealDist α} (hpos : ∀ x : α, 0 < π.p x) :
    realChiSqDist ν π + 1 = ∑ x : α, (ν.p x) ^ 2 / π.p x := by
  have hexp1 : realExpect π (realRelDensity ν π) = 1 := by
    unfold realExpect realRelDensity
    have hterm : ∀ x : α, π.p x * (if π.p x = 0 then 0 else ν.p x / π.p x) = ν.p x := fun x => by
      have hne : π.p x ≠ 0 := ne_of_gt (hpos x)
      simp [hne, mul_div_cancel₀ _ hne]
    simp_rw [hterm, ν.sum_one]
  unfold realChiSqDist realVariance realExpect
  change (∑ x : α, π.p x * (realRelDensity ν π x - ∑ y : α, π.p y * realRelDensity ν π y) ^ 2) + 1 = _
  have hexp2 : ∑ y : α, π.p y * realRelDensity ν π y = 1 := hexp1
  rw [hexp2]
  have hterm : ∀ x : α, π.p x * (realRelDensity ν π x - 1) ^ 2 =
      (ν.p x) ^ 2 / π.p x - 2 * ν.p x + π.p x := fun x => by
    have hne : π.p x ≠ 0 := ne_of_gt (hpos x)
    unfold realRelDensity
    simp only [hne, ↓reduceIte]; field_simp [hne]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ν.sum_one,
    π.sum_one]
  ring

/-- `χ²` divergence bound under measure tilting `μ₁(x) ≤ C · μ₂(x)` (`C ≥ 1`). -/
theorem realChiSq_measure_tilt {ν μ₁ μ₂ : RealDist α} {C : ℝ}
    (h1 : ∀ x : α, 0 < μ₁.p x) (h2 : ∀ x : α, 0 < μ₂.p x)
    (hle : ∀ x : α, μ₁.p x ≤ C * μ₂.p x) :
    realChiSqDist ν μ₂ ≤ C * realChiSqDist ν μ₁ + (C - 1) := by
  have hsum : ∑ x : α, (ν.p x) ^ 2 / μ₂.p x ≤ C * ∑ x : α, (ν.p x) ^ 2 / μ₁.p x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hdiv : (μ₁.p x) / μ₂.p x ≤ C := (div_le_iff₀ (h2 x)).mpr (hle x)
    have hinv : (μ₂.p x)⁻¹ ≤ C * (μ₁.p x)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr (h1 x)).le
      have hid : μ₁.p x / μ₂.p x * (μ₁.p x)⁻¹ = (μ₂.p x)⁻¹ := by
        field_simp [ne_of_gt (h1 x), ne_of_gt (h2 x)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg (ν.p x))
    calc
      (ν.p x) ^ 2 / μ₂.p x = (ν.p x) ^ 2 * (μ₂.p x)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (ν.p x) ^ 2 * (C * (μ₁.p x)⁻¹) := hmul
      _ = C * ((ν.p x) ^ 2 / μ₁.p x) := by rw [div_eq_mul_inv]; ring
  have hs1 := realChiSq_pos_eq_sum_sq_div_sub_one (ν := ν) h1
  have hs2 := realChiSq_pos_eq_sum_sq_div_sub_one (ν := ν) h2
  rw [← hs1, ← hs2] at hsum
  linarith

/-- Global minimum set `globalMinSetR U` over `ℝ`. -/
noncomputable def globalMinSetR [Nonempty α] (U : α → ℝ) : Finset α :=
  by classical exact Finset.univ.filter fun x => ∀ y : α, U x ≤ U y

/-- Membership characterization for `globalMinSetR U`. -/
theorem mem_globalMinSetR_iff [Nonempty α] (U : α → ℝ) (x : α) :
    x ∈ globalMinSetR U ↔ U x = potentialMin U := by
  classical
  simp only [globalMinSetR, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine le_antisymm ?_ (potentialMin_le U x)
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty U
    exact le_trans (h m) hm.symm.le
  · intro h y; rw [h]; exact potentialMin_le U y

/-- Asymptotic Gibbs concentration on global minima: if `β(t) → ∞`, then
`P_{π_{β(t)}}(globalMinSetR U) → 1`. -/
theorem gibbs_globalMinSet_tendsto_one [Nonempty α] (U : α → ℝ) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) :
    Tendsto (fun t => realProbSet (gibbsRealDist U (β t)) (globalMinSetR U)) atTop (𝓝 1) := by
  classical
  let G := globalMinSetR U
  obtain ⟨xmin, _, hxmin_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty U
  have hxmin_mem : xmin ∈ G := (mem_globalMinSetR_iff U xmin).mpr hxmin_eq.symm
  by_cases hfull : (Finset.univ \ G).Nonempty
  · let δ_gap : ℝ := (Finset.univ \ G).inf' hfull fun y => U y - potentialMin U
    have hδ_pos : 0 < δ_gap := by
      have hmem : ∀ y ∈ Finset.univ \ G, 0 < U y - potentialMin U := fun y hy => by
        have hne : U y ≠ potentialMin U := fun heq =>
          (Finset.mem_sdiff.mp hy).2 ((mem_globalMinSetR_iff U y).mpr heq)
        linarith [lt_of_le_of_ne (potentialMin_le U y) (Ne.symm hne)]
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_inf' hfull fun y => U y - potentialMin U
      change 0 < (Finset.univ \ G).inf' hfull fun y => U y - potentialMin U
      rw [hy₀_eq]; exact hmem y₀ hy₀
    have hcomp_ub : ∀ t : ℕ, 0 ≤ β t →
        1 - realProbSet (gibbsRealDist U (β t)) G ≤
          (Fintype.card α : ℝ) * Real.exp (-β t * δ_gap) := by
      intro t hbt
      have hsub : 1 - realProbSet (gibbsRealDist U (β t)) G =
          realProbSet (gibbsRealDist U (β t)) (Finset.univ \ G) := by
        unfold realProbSet
        have hu : (Finset.univ : Finset α) = G ∪ (Finset.univ \ G) := by
          ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff]; tauto
        have hs1 := (gibbsRealDist U (β t)).sum_one
        rw [hu, Finset.sum_union disjoint_sdiff_self_right] at hs1; linarith
      rw [hsub]; unfold realProbSet
      have hterm : ∀ y ∈ Finset.univ \ G,
          (gibbsRealDist U (β t)).p y ≤ Real.exp (-β t * δ_gap) := fun y hy => by
        have hy_gap : δ_gap ≤ U y - potentialMin U := Finset.inf'_le _ hy
        have hZ_ge : Real.exp (-β t * potentialMin U) ≤ gibbsPartitionFnR U (β t) := by
          unfold potentialMin; rw [hxmin_eq]
          exact Finset.single_le_sum (f := fun z => Real.exp (-β t * U z))
            (fun z _ => (Real.exp_pos _).le) (Finset.mem_univ xmin)
        have hnum : Real.exp (-β t * U y) ≤
            Real.exp (-β t * δ_gap) * Real.exp (-β t * potentialMin U) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc
          (gibbsRealDist U (β t)).p y
              = Real.exp (-β t * U y) / gibbsPartitionFnR U (β t) := rfl
          _ ≤ Real.exp (-β t * U y) / Real.exp (-β t * potentialMin U) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZ_ge
          _ ≤ (Real.exp (-β t * δ_gap) * Real.exp (-β t * potentialMin U)) /
                Real.exp (-β t * potentialMin U) :=
                div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
          _ = Real.exp (-β t * δ_gap) := mul_div_cancel_right₀ _ (ne_of_gt (Real.exp_pos _))
      calc
        ∑ y ∈ Finset.univ \ G, (gibbsRealDist U (β t)).p y
            ≤ ∑ _y ∈ Finset.univ \ G, Real.exp (-β t * δ_gap) := Finset.sum_le_sum hterm
        _ = ((Finset.univ \ G).card : ℝ) * Real.exp (-β t * δ_gap) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card α : ℝ) * Real.exp (-β t * δ_gap) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (Finset.univ \ G))
                (Real.exp_pos _).le
    have hexp_tend : Tendsto (fun t => (Fintype.card α : ℝ) * Real.exp (-β t * δ_gap))
        atTop (𝓝 0) := by
      have hneg : Tendsto (fun t => -β t * δ_gap) atTop atBot := by
        have hmul : Tendsto (fun t => β t * δ_gap) atTop atTop := hβ.atTop_mul_const hδ_pos
        exact (tendsto_neg_atTop_atBot.comp hmul).congr (fun t => by dsimp; ring)
      have he : Tendsto (fun t => Real.exp (-β t * δ_gap)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using he.const_mul (Fintype.card α : ℝ)
    rw [Metric.tendsto_atTop] at hexp_tend ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hexp_tend ε hε
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hβ.eventually_ge_atTop 0)
    refine ⟨max N₁ N₂, fun t ht => ?_⟩
    have hprob_le1 : realProbSet (gibbsRealDist U (β t)) G ≤ 1 := by
      unfold realProbSet
      calc
        ∑ x ∈ G, (gibbsRealDist U (β t)).p x ≤ ∑ x : α, (gibbsRealDist U (β t)).p x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
            (fun x _ _ => (gibbsRealDist U (β t)).nonneg x)
        _ = 1 := (gibbsRealDist U (β t)).sum_one
    have hsub_nn : 0 ≤ 1 - realProbSet (gibbsRealDist U (β t)) G := by linarith
    have hub := hcomp_ub t (hN₂ t (le_trans (le_max_right N₁ N₂) ht))
    have hclose := hN₁ t (le_trans (le_max_left N₁ N₂) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)]
      at hclose
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hfull
    have huniv : G = Finset.univ := by
      ext z; constructor
      · intro _; exact Finset.mem_univ z
      · intro _
        by_contra hz
        have hmem : z ∈ Finset.univ \ G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
        rw [hfull] at hmem
        exact Finset.notMem_empty z hmem
    have hconst : (fun t => realProbSet (gibbsRealDist U (β t)) G) = fun _ => (1 : ℝ) := by
      funext t; unfold realProbSet; rw [huniv, (gibbsRealDist U (β t)).sum_one]
    rw [hconst]
    exact tendsto_const_nhds

/-- **Hajek–BEGK Inhomogeneous Convergence Theorem (`hajek_begk_annealing_convergence`):**
Let `β(t) = log(t + 2) / C` (`T(t) = C / log(t + 2)`) with `C > d_crit ≥ 0`. If `K_t` is a
reversible, PSD kernel wrt `gibbsRealDist U (β t)` whose spectral gap satisfies
`γ(K_t) ≥ c₀ · exp(-β t · d_crit)` (`c₀ > 0`), then for EVERY initial distribution `ν₀`:
1. `χ²(ν_t ‖ π_{β(t)}) → 0` and `d_TV(ν_t, π_{β(t)}) → 0`, and
2. `P(X_t ∈ globalMinSetR U) → 1`. -/
theorem hajek_begk_annealing_convergence [Nonempty α]
    (U : α → ℝ) {d_crit c₀ C : ℝ} (hd_nn : 0 ≤ d_crit) (hc₀ : 0 < c₀) (hC : d_crit < C)
    (K : ℕ → α → RealDist α)
    (hrev : ∀ t : ℕ, RealIsReversible (K t) (gibbsRealDist U (Real.log ((t + 2 : ℕ) : ℝ) / C)))
    (hpsd : ∀ t : ℕ, RealIsPSDKernel (K t) (gibbsRealDist U (Real.log ((t + 2 : ℕ) : ℝ) / C)))
    (hgap : ∀ t : ℕ, RealSpectralGap (K t) (gibbsRealDist U (Real.log ((t + 2 : ℕ) : ℝ) / C))
      (c₀ * Real.exp (-(Real.log ((t + 2 : ℕ) : ℝ) / C) * d_crit)))
    (ν₀ : RealDist α) :
    let β : ℕ → ℝ := fun t => Real.log ((t + 2 : ℕ) : ℝ) / C
    let ν := inhomogRun K ν₀
    Tendsto (fun t => realChiSqDist (ν t) (gibbsRealDist U (β t))) atTop (𝓝 0) ∧
    Tendsto (fun t => realTVDist (ν t) (gibbsRealDist U (β t))) atTop (𝓝 0) ∧
    Tendsto (fun t => realProbSet (ν t) (globalMinSetR U)) atTop (𝓝 1) := by
  intro β ν
  have hC_pos : 0 < C := lt_of_le_of_lt hd_nn hC
  let π : ℕ → RealDist α := fun t => gibbsRealDist U (β t)
  have hπ_pos : ∀ t (x : α), 0 < (π t).p x := fun t x =>
    div_pos (Real.exp_pos _) (gibbsPartitionFnR_pos U (β t))
  have hac_all : ∀ t (μ : RealDist α), RealAbsCont μ (π t) := fun t μ x hx => by
    exfalso; exact ne_of_gt (hπ_pos t x) hx
  have hβ_nn : ∀ t : ℕ, 0 ≤ β t := fun t => by
    refine div_nonneg (Real.log_nonneg ?_) hC_pos.le
    exact_mod_cast (by omega : 1 ≤ t + 2)
  have hβ_mono : Monotone β := fun a b hab => by
    refine div_le_div_of_nonneg_right ?_ hC_pos.le
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
  let γ₀ : ℕ → ℝ := fun t => min (1 / 2 : ℝ) (c₀ * Real.exp (-β t * d_crit))
  let Δ : ℕ → ℝ := fun t => Real.exp ((β (t + 1) - β t) * potentialOsc U) - 1
  have hγ₀_nn : ∀ t, 0 ≤ γ₀ t := fun t =>
    le_min (by norm_num) (mul_nonneg hc₀.le (Real.exp_pos _).le)
  have hγ₀_le : ∀ t, γ₀ t ≤ 1 / 2 := fun t => min_le_left _ _
  have hgap₀ : ∀ t, RealSpectralGap (K t) (π t) (γ₀ t) := fun t =>
    realSpectralGap_mono (min_le_right _ _) (hgap t)
  have hΔ_nn : ∀ t, 0 ≤ Δ t := fun t => by
    have harg : 0 ≤ (β (t + 1) - β t) * potentialOsc U :=
      mul_nonneg (sub_nonneg.mpr (hβ_mono (Nat.le_succ t))) (potentialOsc_nonneg U)
    linarith [Real.one_le_exp harg]
  have hstep_chi : ∀ t,
      realChiSqDist (ν (t + 1)) (π (t + 1)) ≤
        (1 + Δ t) * (1 - γ₀ t) * realChiSqDist (ν t) (π t) + Δ t := fun t => by
    have hc1 : realChiSqDist (ν (t + 1)) (π t) ≤ (1 - γ₀ t) * realChiSqDist (ν t) (π t) :=
      realChiSq_step_contraction (hrev t) (hpsd t) (hgap₀ t) (hac_all t (ν t))
    have htilt : ∀ x : α, (π t).p x ≤ (1 + Δ t) * (π (t + 1)).p x := fun x => by
      have hr := gibbs_beta_shift_ratio U (hβ_mono (Nat.le_succ t)) x
      have heq : 1 + Δ t = Real.exp ((β (t + 1) - β t) * potentialOsc U) := by
        dsimp [Δ]; ring
      rw [heq]; exact hr
    have hC_pos' : 0 < 1 + Δ t := by linarith [hΔ_nn t]
    have hc2 := realChiSq_measure_tilt (ν := ν (t + 1)) (hπ_pos t) (hπ_pos (t + 1)) htilt
    have h1 := mul_le_mul_of_nonneg_left hc1 hC_pos'.le
    linarith
  have hγ₀_lb : ∀ t : ℕ,
      min (1 / 2 : ℝ) c₀ * ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) ≤ γ₀ t := fun t => by
    have hbase : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    have hge1 : (1 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 2)
    have hrpow_eq : Real.exp (-β t * d_crit) = ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) := by
      have harg : -β t * d_crit = Real.log ((t + 2 : ℕ) : ℝ) * (-(d_crit / C)) := by
        dsimp [β]; ring
      rw [harg, ← Real.rpow_def_of_pos hbase]
    have hrpow_le1 : ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hge1 ?_
      exact neg_nonpos.mpr (div_nonneg hd_nn hC_pos.le)
    dsimp [γ₀]
    rw [hrpow_eq]
    refine le_min ?_ ?_
    · have hc1_le : min (1 / 2 : ℝ) c₀ ≤ 1 / 2 := min_le_left _ _
      calc
        min (1 / 2 : ℝ) c₀ * ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C))
            ≤ min (1 / 2 : ℝ) c₀ * 1 :=
              mul_le_mul_of_nonneg_left hrpow_le1 (le_min (by norm_num) hc₀.le)
        _ ≤ 1 / 2 := by linarith
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hbase.le _)
  have hΔ_ub : ∃ T_exp : ℕ, ∀ t ≥ T_exp,
      Δ t ≤ (2 * potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ := by
    have hstep_b : ∀ t : ℕ, 0 ≤ β (t + 1) - β t ∧
        β (t + 1) - β t ≤ 1 / (C * ((t + 2 : ℕ) : ℝ)) := fun t => by
      refine ⟨sub_nonneg.mpr (hβ_mono (Nat.le_succ t)), ?_⟩
      have h2pos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
      have h3pos : (0 : ℝ) < ((t + 3 : ℕ) : ℝ) := by positivity
      have hsub : β (t + 1) - β t =
          (Real.log ((t + 3 : ℕ) : ℝ) - Real.log ((t + 2 : ℕ) : ℝ)) / C := by
        dsimp [β]
        have hcast : ((t + 1 + 2 : ℕ) : ℝ) = ((t + 3 : ℕ) : ℝ) := by norm_cast
        rw [hcast, sub_div]
      have hlog : Real.log ((t + 3 : ℕ) : ℝ) - Real.log ((t + 2 : ℕ) : ℝ) ≤
          1 / ((t + 2 : ℕ) : ℝ) := by
        rw [← Real.log_div (ne_of_gt h3pos) (ne_of_gt h2pos)]
        have hl := Real.log_le_sub_one_of_pos (div_pos h3pos h2pos)
        have hdiv : ((t + 3 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ) - 1 = 1 / ((t + 2 : ℕ) : ℝ) := by
          have hs : ((t + 3 : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hs]; field_simp [ne_of_gt h2pos]; ring
        linarith
      rw [hsub]
      calc
        (Real.log ((t + 3 : ℕ) : ℝ) - Real.log ((t + 2 : ℕ) : ℝ)) / C
            ≤ (1 / ((t + 2 : ℕ) : ℝ)) / C := div_le_div_of_nonneg_right hlog hC_pos.le
        _ = 1 / (C * ((t + 2 : ℕ) : ℝ)) := by ring
    obtain ⟨T_exp, hT_exp⟩ :=
      exists_nat_gt (2 * (potentialOsc U / C))
    refine ⟨T_exp, fun t ht => ?_⟩
    have htpos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    have hx_le : (β (t + 1) - β t) * potentialOsc U ≤
        (potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right (hstep_b t).2 (potentialOsc_nonneg U)
      calc
        (β (t + 1) - β t) * potentialOsc U
            ≤ (1 / (C * ((t + 2 : ℕ) : ℝ))) * potentialOsc U := hmul
        _ = (potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ := by ring
    have hx_half : (β (t + 1) - β t) * potentialOsc U ≤ 1 / 2 := by
      have ht_gt : 2 * (potentialOsc U / C) < ((t + 2 : ℕ) : ℝ) := by
        have ht1 : (T_exp : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have ht2 : (t : ℝ) < ((t + 2 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hdiv_le : (potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ htpos]
        linarith
      linarith
    have hx_nn : 0 ≤ (β (t + 1) - β t) * potentialOsc U :=
      mul_nonneg (hstep_b t).1 (potentialOsc_nonneg U)
    have hexp_sub : Real.exp ((β (t + 1) - β t) * potentialOsc U) - 1 ≤
        2 * ((β (t + 1) - β t) * potentialOsc U) := by
      set x := (β (t + 1) - β t) * potentialOsc U
      have h1m : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h1m_pos : 0 < 1 - x := by linarith
      have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
        have h0 := (inv_le_inv₀ (Real.exp_pos (-x)) h1m_pos).mpr h1m
        rw [← Real.exp_neg, neg_neg] at h0
        exact h0
      have hsub_le : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        have hex : (1 - x)⁻¹ - 1 = x / (1 - x) := by
          field_simp [ne_of_gt h1m_pos]; ring
        rw [hex, div_le_iff₀ h1m_pos]
        nlinarith
      linarith
    have hx2 : 2 * ((β (t + 1) - β t) * potentialOsc U) ≤
        (2 * potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ := by
      have h2m := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 2)
      rw [show 2 * (potentialOsc U / C * ((t + 2 : ℕ) : ℝ)⁻¹) =
        (2 * potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ by ring] at h2m
      exact h2m
    dsimp [Δ]
    exact le_trans hexp_sub hx2
  have hratio_Δ : ∀ η > 0, ∃ T₁ : ℕ, ∀ t ≥ T₁, Δ t ≤ η * γ₀ t := by
    intro η hη
    obtain ⟨T_exp, hT_exp⟩ := hΔ_ub
    let c₁ : ℝ := min (1 / 2 : ℝ) c₀
    have hc₁_pos : 0 < c₁ := lt_min (by norm_num) hc₀
    let r : ℝ := 1 - d_crit / C
    have hr_pos : 0 < r := by
      dsimp [r]
      have hlt : d_crit / C < 1 := (div_lt_one hC_pos).mpr hC
      linarith
    have hr_tend : Tendsto (fun t : ℕ => ((t + 2 : ℕ) : ℝ) ^ (-r)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun t : ℕ => ((t + 2 : ℕ) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        simpa using h1.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hr_pos).comp hnat
    let coeff : ℝ := (2 * potentialOsc U / C) / (η * c₁)
    let bound : ℝ := if coeff ≤ 0 then 1 else coeff⁻¹
    have hbound_pos : 0 < bound := by
      dsimp [bound]; split_ifs with hc
      · norm_num
      · exact inv_pos.mpr (lt_of_not_ge hc)
    obtain ⟨N_r, hN_r⟩ := Metric.tendsto_atTop.mp hr_tend bound hbound_pos
    refine ⟨max T_exp N_r, fun t ht => ?_⟩
    have hΔt := hT_exp t (le_trans (le_max_left T_exp N_r) ht)
    have hγt := hγ₀_lb t
    have htpos : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) := by positivity
    have hclose := hN_r t (le_trans (le_max_right T_exp N_r) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg htpos.le _)] at hclose
    have hprod_le : (2 * potentialOsc U / C) * ((t + 2 : ℕ) : ℝ)⁻¹ ≤
        (η * c₁) * ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) := by
      have hrpow_id : ((t + 2 : ℕ) : ℝ)⁻¹ =
          ((t + 2 : ℕ) : ℝ) ^ (-r) * ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) := by
        rw [← Real.rpow_add htpos, ← Real.rpow_neg_one]
        congr 1; dsimp [r]; ring
      rw [hrpow_id, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htpos.le _)
      by_cases hneg : 2 * potentialOsc U / C ≤ 0
      · have hr_nn : 0 ≤ ((t + 2 : ℕ) : ℝ) ^ (-r) := Real.rpow_nonneg htpos.le _
        have hm : (2 * potentialOsc U / C) * ((t + 2 : ℕ) : ℝ) ^ (-r) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hr_nn
        have hr_pos' : 0 ≤ η * c₁ := mul_nonneg hη.le hc₁_pos.le
        linarith
      · have hpos_num : 0 < 2 * potentialOsc U / C := lt_of_not_ge hneg
        have hpos_coeff : 0 < coeff := div_pos hpos_num (mul_pos hη hc₁_pos)
        have hnot : ¬ coeff ≤ 0 := not_le.mpr hpos_coeff
        simp only [bound, hnot, ↓reduceIte] at hclose
        have hmul := mul_le_mul_of_nonneg_left hclose.le hpos_num.le
        have hosc_ne : potentialOsc U ≠ 0 := fun hz => by simp [hz] at hpos_num
        have hsimpl : (2 * potentialOsc U / C) * coeff⁻¹ = η * c₁ := by
          dsimp [coeff]; field_simp [hosc_ne, ne_of_gt hC_pos, ne_of_gt hη, ne_of_gt hc₁_pos]
        linarith
    have hmul_γ : (η * c₁) * ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) ≤ η * γ₀ t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hγt hη.le
    exact le_trans hΔt (le_trans hprod_le hmul_γ)
  obtain ⟨T_cut, hT_cut⟩ := hratio_Δ (1 / 2 : ℝ) (by norm_num)
  let a' : ℕ → ℝ := fun k => realChiSqDist (ν (T_cut + k)) (π (T_cut + k))
  let γ' : ℕ → ℝ := fun k => γ₀ (T_cut + k) / 2
  let δ' : ℕ → ℝ := fun k => Δ (T_cut + k)
  have ha'_nn : ∀ k, 0 ≤ a' k := fun k => realChiSqDist_nonneg _ _
  have hγ'_nn : ∀ k, 0 ≤ γ' k := fun k => div_nonneg (hγ₀_nn _) (by norm_num)
  have hγ'_le1 : ∀ k, γ' k ≤ 1 := fun k => by dsimp [γ']; linarith [hγ₀_le (T_cut + k)]
  have hstep' : ∀ k, a' (k + 1) ≤ (1 - γ' k) * a' k + δ' k := fun k => by
    have hs := hstep_chi (T_cut + k)
    have hcut := hT_cut (T_cut + k) (Nat.le_add_right T_cut k)
    have hcoef : (1 + Δ (T_cut + k)) * (1 - γ₀ (T_cut + k)) ≤ 1 - γ' k := by
      have hm : 0 ≤ Δ (T_cut + k) * γ₀ (T_cut + k) :=
        mul_nonneg (hΔ_nn _) (hγ₀_nn _)
      dsimp [γ']
      nlinarith
    have h1 : (1 + Δ (T_cut + k)) * (1 - γ₀ (T_cut + k)) * realChiSqDist (ν (T_cut + k)) (π (T_cut + k)) ≤
        (1 - γ' k) * a' k :=
      mul_le_mul_of_nonneg_right hcoef (ha'_nn k)
    have hassoc : T_cut + (k + 1) = (T_cut + k) + 1 := by omega
    dsimp [a', δ'] at *
    rw [hassoc]
    linarith
  have hdiv' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, γ' k) atTop atTop := by
    let c₁ : ℝ := min (1 / 2 : ℝ) c₀
    have hc₁_pos : 0 < c₁ := lt_min (by norm_num) hc₀
    have hharm : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 2 : ℕ) : ℝ))
        atTop atTop := by
      have hs := Real.tendsto_sum_range_one_div_nat_succ_atTop
      have hshift : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) =
          (∑ k ∈ Finset.range (N + 1), (1 : ℝ) / ((k : ℝ) + 1)) - 1 := fun N => by
        rw [Finset.sum_range_succ']
        have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
        rw [h0, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      simp_rw [hshift]
      exact (hs.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
    have hdiv_all : Tendsto (fun N : ℕ => ∑ t ∈ Finset.range N, γ₀ t / 2) atTop atTop := by
      have hterm_lb : ∀ t : ℕ, (c₁ / 2) * (1 / ((t + 2 : ℕ) : ℝ)) ≤ γ₀ t / 2 := fun t => by
        have hge1 : (1 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 2)
        have hple1 : d_crit / C ≤ 1 := le_of_lt ((div_lt_one hC_pos).mpr hC)
        have hrpow_ge : ((t + 2 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        rw [Real.rpow_neg_one, ← one_div] at hrpow_ge
        have h1 := hγ₀_lb t
        have h2 : c₁ * (1 / ((t + 2 : ℕ) : ℝ)) ≤ c₁ * ((t + 2 : ℕ) : ℝ) ^ (-(d_crit / C)) :=
          mul_le_mul_of_nonneg_left hrpow_ge hc₁_pos.le
        linarith
      have hmono : ∀ N : ℕ, (c₁ / 2) * ∑ t ∈ Finset.range N, (1 : ℝ) / ((t + 2 : ℕ) : ℝ) ≤
          ∑ t ∈ Finset.range N, γ₀ t / 2 := fun N => by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ => hterm_lb t
      exact tendsto_atTop_mono hmono (hharm.const_mul_atTop (by linarith))
    have htail_shift : ∀ N : ℕ, ∑ k ∈ Finset.range N, γ' k =
        (∑ t ∈ Finset.range (N + T_cut), γ₀ t / 2) - ∑ t ∈ Finset.range T_cut, γ₀ t / 2 :=
      fun N => by
        dsimp [γ']; rw [add_comm N T_cut, Finset.sum_range_add, add_sub_cancel_left]
    simp_rw [htail_shift]
    simpa [sub_eq_add_neg] using
      (hdiv_all.comp (tendsto_add_atTop_nat T_cut)).atTop_add
        (tendsto_const_nhds (x := -∑ t ∈ Finset.range T_cut, γ₀ t / 2))
  have hratio' : ∀ η > 0, ∃ T₁ : ℕ, ∀ k ≥ T₁, δ' k ≤ η * γ' k := fun η hη => by
    obtain ⟨T₁, hT₁⟩ := hratio_Δ (η / 2) (by linarith)
    refine ⟨T₁, fun k hk => ?_⟩
    have hle := hT₁ (T_cut + k) (le_trans hk (Nat.le_add_left k T_cut))
    dsimp [δ', γ']; linarith
  have ha'_tend := seq_decay_forced_tendsto_zero ha'_nn hγ'_nn hγ'_le1 hstep' hdiv' hratio'
  have ha'_comm : Tendsto (fun n : ℕ => realChiSqDist (ν (n + T_cut)) (π (n + T_cut)))
      atTop (𝓝 0) := by
    simpa [Nat.add_comm] using ha'_tend
  have hchi_tend : Tendsto (fun t => realChiSqDist (ν t) (π t)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat T_cut).mp ha'_comm
  have htv_tend : Tendsto (fun t => realTVDist (ν t) (π t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hchi_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hchi_tend (4 * ε ^ 2) (by positivity)
    refine ⟨N, fun t ht => ?_⟩
    have hc := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (realChiSqDist_nonneg _ _)] at hc
    have h4 := four_mul_realTVDist_sq_le_realChiSqDist (hac_all t (ν t))
    have hsq_lt : (realTVDist (ν t) (π t)) ^ 2 < ε ^ 2 := by linarith
    have htv_nn := realTVDist_nonneg (ν t) (π t)
    have hlt : realTVDist (ν t) (π t) < ε := by
      by_contra hge
      have hge' : ε ≤ realTVDist (ν t) (π t) := not_lt.mp hge
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nn]
    exact hlt
  have hβ_tend : Tendsto β atTop atTop := by
    have hnat : Tendsto (fun t : ℕ => ((t + 2 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      simpa using h1.atTop_add tendsto_const_nhds
    exact (Real.tendsto_log_atTop.comp hnat).atTop_div_const hC_pos
  have hgmin_tend := gibbs_globalMinSet_tendsto_one U hβ_tend
  have hprob_tend : Tendsto (fun t => realProbSet (ν t) (globalMinSetR U)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop] at htv_tend hgmin_tend ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := htv_tend (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hgmin_tend (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun t ht => ?_⟩
    have htv := hN₁ t (le_trans (le_max_left N₁ N₂) ht)
    have hgm := hN₂ t (le_trans (le_max_right N₁ N₂) ht)
    have hdiff := realProbSet_diff_le_two_mul_tv (ν t) (π t) (globalMinSetR U)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (realTVDist_nonneg _ _)] at htv
    rw [Real.dist_eq] at hgm ⊢
    have htri : |realProbSet (ν t) (globalMinSetR U) - 1| ≤
        |realProbSet (ν t) (globalMinSetR U) - realProbSet (π t) (globalMinSetR U)| +
        |realProbSet (π t) (globalMinSetR U) - 1| := abs_sub_le _ _ _
    linarith
  exact ⟨hchi_tend, htv_tend, hprob_tend⟩

/-- **Holley–Stroock (1988) Sufficient Annealing Convergence Theorem
(`holley_stroock_annealing_convergence`):**
If proposal `Q` has spectral gap `γ₀ > 0` wrt `realUnif`, then for EVERY `C > osc(U)` the lazy
Metropolis chain at cooling schedule `T(t) = C / log(t + 2)` converges from ANY initial distribution
`ν₀` to `globalMinSetR U` (`χ² → 0`, `d_TV → 0`, `P(globalMinSetR U) → 1`). -/
theorem holley_stroock_annealing_convergence [DecidableEq α] [Nonempty α]
    {Q : α → RatDist α} (hsym : ∀ x y : α, (Q x).p y = (Q y).p x) (U : α → ℝ) {γ₀ C : ℝ}
    (hγ₀ : 0 < γ₀) (hC : potentialOsc U < C)
    (hgap : RealSpectralGap (fun x => ofRatDist (Q x)) realUnif γ₀)
    (ν₀ : RealDist α) :
    let β : ℕ → ℝ := fun t => Real.log ((t + 2 : ℕ) : ℝ) / C
    let K : ℕ → α → RealDist α := fun t => realLazyKernel (metropolisRealKernel Q U (β t))
    let ν := inhomogRun K ν₀
    Tendsto (fun t => realChiSqDist (ν t) (gibbsRealDist U (β t))) atTop (𝓝 0) ∧
    Tendsto (fun t => realTVDist (ν t) (gibbsRealDist U (β t))) atTop (𝓝 0) ∧
    Tendsto (fun t => realProbSet (ν t) (globalMinSetR U)) atTop (𝓝 1) := by
  intro β K ν
  have hC_pos : 0 < C := lt_of_le_of_lt (potentialOsc_nonneg U) hC
  have hβ_nn : ∀ t : ℕ, 0 ≤ β t := fun t => by
    refine div_nonneg (Real.log_nonneg ?_) hC_pos.le
    exact_mod_cast (by omega : 1 ≤ t + 2)
  have hrev : ∀ t : ℕ, RealIsReversible (K t) (gibbsRealDist U (β t)) := fun t =>
    realLazyKernel_reversible (metropolisRealKernel_reversible hsym U (β t))
  have hpsd : ∀ t : ℕ, RealIsPSDKernel (K t) (gibbsRealDist U (β t)) := fun t =>
    realLazyKernel_psd (metropolisRealKernel_reversible hsym U (β t))
  have hgap_t : ∀ t : ℕ,
      RealSpectralGap (K t) (gibbsRealDist U (β t)) ((γ₀ / 2) * Real.exp (-β t * potentialOsc U)) :=
    fun t => by
      have hm := metropolis_holley_stroock_spectralGap Q U (hβ_nn t) hγ₀.le hgap
      have hl := realLazyKernel_spectralGap hm
      have heq : γ₀ * Real.exp (-β t * potentialOsc U) / 2 =
          (γ₀ / 2) * Real.exp (-β t * potentialOsc U) := by ring
      rwa [heq] at hl
  exact hajek_begk_annealing_convergence U (potentialOsc_nonneg U) (by linarith) hC K
    hrev hpsd hgap_t ν₀

end HajekOptimalAnnealing

end PNP.FreidlinWentzellAndHolleyStroockCore
