/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Tauto

/-!
# Kripke Structures, Branching-Time CTL Semantics, Adequate Basis, and Bisimulation

This module establishes the semantic foundation for the mechanization of
E. M. Clarke, E. A. Emerson, and A. P. Sistla, *"Automatic verification of finite-state
concurrent systems using temporal logic specifications"*, *ACM Transactions on Programming
Languages and Systems* **8**(2):244–263 (April 1986), `doi:10.1145/5397.5399`.

## Contents

1. **Kripke Structures (`KripkeStruct`):** State spaces with a Boolean transition relation
   `rel : S → S → Bool`, atomic-proposition labeling `label : S → AP → Bool`, and left-totality
   (`∀ s, ∃ t, rel s t = true`), together with finite-graph helpers (`succ`, `pred`, `edgeCount`),
   finite walks (`FinWalk`, `ReachWithin`, `ReachWithinPos`), and infinite execution paths
   (`KPath`, `KPath.shift`, `KPath.cons`, `KPath.exists_from`, `KPath.ofLasso`).
2. **Branching-Time CTL Syntax and Semantics (`CTLFormula`, `ctlSat`):**
   - Minimal adequate basis `{tt, atom, neg, and, EX, EU, EG}` with exact path-quantifier
     branching-time semantics `ctlSat`.
   - Derived operators `ff`, `or`, `imp`, `iff`, `AX`, `EF`, `AF`, `AG`, `AU`, `AR`, `ER`.
   - Full CTL syntax (`FullCTL`) with independent direct path semantics (`fullCtlSat`) and
     adequate-basis translation (`FullCTL.toAdequate`), proved semantically equivalent on every
     left-total Kripke structure (`fullCtlSat_iff_toAdequate`).
3. **Bisimulation Invariance (`IsBisimulation`, `Bisimilar`):**
   - Infinite-path lifting along bisimulations (`liftPath_forth`, `liftPath_back`),
     equivalence-relation properties (`Bisimilar.refl`, `Bisimilar.symm`, `Bisimilar.trans`),
     bisimulation invariance of CTL (`ctlSat_bisimulation_invariant`,
     `fullCtlSat_bisimulation_invariant`), and trace-set preservation (`traces_eq_of_bisimilar`).

## Prior-Art Context

Prior mechanizations of CTL, μ-calculus, and branching-time model checking exist across
Isabelle/HOL, Coq, and Lean, alongside complementary linear-time automata-theoretic LTL
frameworks (Vardi and Wolper, 1994). This module provides a self-contained foundation tailored
for the fixed-point decider, bilinear-time algorithm, fairness extension, expressiveness
separations, and complexity-theoretic bridges in the companion modules of this series.
-/

namespace PNP.CES86KripkeAndCTLSemanticsCore

/-! ## Section 1: Kripke Structures, Walks, and Infinite Execution Paths -/

/-- A left-total Kripke structure over state space `S` and atomic propositions `AP`.
Transitions and proposition labels are Boolean-valued for direct executable evaluation. -/
structure KripkeStruct (S : Type) (AP : Type) where
  -- Transition relation: `rel s t = true` iff there is a directed edge `s → t`.
  rel : S → S → Bool
  -- Atomic proposition labeling: `label s p = true` iff proposition `p` holds at state `s`.
  label : S → AP → Bool
  -- Left-totality: every state has at least one outgoing transition.
  total : ∀ s : S, ∃ t : S, rel s t = true

namespace KripkeStruct

variable {S AP : Type}

/-- The finite set of immediate successors of state `s` in `M`. -/
def succ [Fintype S] (M : KripkeStruct S AP) (s : S) : Finset S :=
  Finset.univ.filter (fun t => M.rel s t)

/-- The finite set of immediate predecessors of state `t` in `M`. -/
def pred [Fintype S] (M : KripkeStruct S AP) (t : S) : Finset S :=
  Finset.univ.filter (fun s => M.rel s t)

/-- Total number of directed transitions `|R|` in a finite Kripke structure `M`. -/
def edgeCount [Fintype S] (M : KripkeStruct S AP) : Nat :=
  ∑ s : S, (M.succ s).card

/-- Membership in `M.succ s` is equivalent to `M.rel s t = true`. -/
@[simp] theorem mem_succ [Fintype S] (M : KripkeStruct S AP) (s t : S) :
    t ∈ M.succ s ↔ M.rel s t = true := by
  simp [succ]

/-- Membership in `M.pred t` is equivalent to `M.rel s t = true`. -/
@[simp] theorem mem_pred [Fintype S] (M : KripkeStruct S AP) (s t : S) :
    s ∈ M.pred t ↔ M.rel s t = true := by
  simp [pred]

/-- Every state in a finite Kripke structure has a nonempty successor set. -/
theorem succ_nonempty [Fintype S] (M : KripkeStruct S AP) (s : S) :
    (M.succ s).Nonempty := by
  obtain ⟨t, ht⟩ := M.total s
  exact ⟨t, (M.mem_succ s t).mpr ht⟩

/-- The sum of in-degrees equals the sum of out-degrees (`edgeCount`). -/
theorem sum_card_pred_eq_edgeCount [Fintype S] (M : KripkeStruct S AP) :
    ∑ t : S, (M.pred t).card = M.edgeCount := by
  classical
  have h1 : ∀ t : S, (M.pred t).card = ∑ s : S, if M.rel s t = true then 1 else 0 := by
    intro t
    simp [pred, Finset.card_filter]
  have h2 : ∀ s : S, (M.succ s).card = ∑ t : S, if M.rel s t = true then 1 else 0 := by
    intro s
    simp [succ, Finset.card_filter]
  simp_rw [h1, edgeCount, h2]
  exact Finset.sum_comm

/-- Every finite Kripke structure has at most `|S| * |S|` edges. -/
theorem edgeCount_le_sq [Fintype S] (M : KripkeStruct S AP) :
    M.edgeCount ≤ Fintype.card S * Fintype.card S := by
  calc
    M.edgeCount = ∑ s : S, (M.succ s).card := rfl
    _ ≤ ∑ _s : S, Fintype.card S :=
      Finset.sum_le_sum (fun s _ => Finset.card_le_univ (M.succ s))
    _ = Fintype.card S * Fintype.card S := by simp

end KripkeStruct

/-- A finite walk from `s` to `t` in `M` whose every visited state satisfies predicate `P`. -/
structure FinWalk {S AP : Type} (M : KripkeStruct S AP) (P : S → Prop) (s t : S) where
  -- Number of transition steps in the walk.
  len : Nat
  -- Sequence of states along the walk (meaningful for indices `0 ≤ i ≤ len`).
  atStep : Nat → S
  -- The walk starts at `s`.
  start : atStep 0 = s
  -- The walk ends at `t`.
  finish : atStep len = t
  -- Every state on the walk satisfies `P`.
  inPred : ∀ i ≤ len, P (atStep i)
  -- Consecutive states along the walk are related by `M.rel`.
  step : ∀ i < len, M.rel (atStep i) (atStep (i + 1)) = true

namespace FinWalk

variable {S AP : Type} {M : KripkeStruct S AP} {P Q : S → Prop}

/-- Zero-step reflexive walk at a state satisfying `P`. -/
def refl {s : S} (hs : P s) : FinWalk M P s s where
  len := 0
  atStep := fun _ => s
  start := rfl
  finish := rfl
  inPred := fun _ _ => hs
  step := fun _ hi => by omega

/-- Single-step walk along a transition `s → t` inside `P`. -/
def single {s t : S} (hs : P s) (ht : P t) (hrel : M.rel s t = true) : FinWalk M P s t where
  len := 1
  atStep := fun i => if i = 0 then s else t
  start := rfl
  finish := rfl
  inPred := fun i _ => by
    by_cases h0 : i = 0
    · simpa [h0] using hs
    · simpa [h0] using ht
  step := fun i hi => by
    have h0 : i = 0 := by omega
    subst h0
    simpa using hrel

/-- Concatenation of two walks `s ⇝ t` and `t ⇝ u` inside `P`. -/
def trans {s t u : S} (w₁ : FinWalk M P s t) (w₂ : FinWalk M P t u) : FinWalk M P s u where
  len := w₁.len + w₂.len
  atStep := fun i => if i ≤ w₁.len then w₁.atStep i else w₂.atStep (i - w₁.len)
  start := by simp [w₁.start]
  finish := by
    by_cases h : w₂.len = 0
    · have htu : t = u := by
        have h0 := w₂.finish
        rw [h, w₂.start] at h0
        exact h0
      simp [h, w₁.finish, htu]
    · have hgt : ¬ (w₁.len + w₂.len ≤ w₁.len) := by omega
      simp [hgt, w₂.finish]
  inPred := fun i hi => by
    by_cases h : i ≤ w₁.len
    · simpa [h] using w₁.inPred i h
    · simpa [h] using w₂.inPred (i - w₁.len) (by omega)
  step := fun i hi => by
    by_cases h1 : i < w₁.len
    · have hle : i ≤ w₁.len := by omega
      have hle' : i + 1 ≤ w₁.len := by omega
      simpa [hle, hle'] using w₁.step i h1
    · by_cases heq : i = w₁.len
      · subst heq
        have hgt : ¬ (w₁.len + 1 ≤ w₁.len) := by omega
        have hpos : 0 < w₂.len := by omega
        have hsub : w₁.len + 1 - w₁.len = 1 := by omega
        simp only [le_refl, ↓reduceIte, hgt, hsub, w₁.finish]
        have hs0 := w₂.step 0 hpos
        rwa [w₂.start] at hs0
      · have hgt1 : ¬ (i ≤ w₁.len) := by omega
        have hgt2 : ¬ (i + 1 ≤ w₁.len) := by omega
        have hsub : i + 1 - w₁.len = (i - w₁.len) + 1 := by omega
        simp only [hgt1, hgt2, ↓reduceIte, hsub]
        exact w₂.step (i - w₁.len) (by omega)

/-- Weakening the state predicate along a finite walk. -/
def mono {s t : S} (hPQ : ∀ x, P x → Q x) (w : FinWalk M P s t) : FinWalk M Q s t where
  len := w.len
  atStep := w.atStep
  start := w.start
  finish := w.finish
  inPred := fun i hi => hPQ _ (w.inPred i hi)
  step := w.step

/-- The starting state of any `FinWalk M P s t` satisfies `P`. -/
theorem start_inPred {s t : S} (w : FinWalk M P s t) : P s := by
  rw [← w.start]
  exact w.inPred 0 (Nat.zero_le _)

/-- The ending state of any `FinWalk M P s t` satisfies `P`. -/
theorem finish_inPred {s t : S} (w : FinWalk M P s t) : P t := by
  rw [← w.finish]
  exact w.inPred w.len (le_refl _)

end FinWalk

/-- Reachability from `s` to `t` via a finite walk staying inside predicate `P`. -/
def ReachWithin {S AP : Type} (M : KripkeStruct S AP) (P : S → Prop) (s t : S) : Prop :=
  Nonempty (FinWalk M P s t)

/-- Non-empty (`≥ 1` step) reachability from `s` to `t` via a finite walk staying inside `P`. -/
def ReachWithinPos {S AP : Type} (M : KripkeStruct S AP) (P : S → Prop) (s t : S) : Prop :=
  ∃ w : FinWalk M P s t, 0 < w.len

/-- Reflexivity of `ReachWithin` on states satisfying `P`. -/
theorem ReachWithin.refl {S AP : Type} {M : KripkeStruct S AP} {P : S → Prop} {s : S}
    (hs : P s) : ReachWithin M P s s :=
  ⟨FinWalk.refl hs⟩

/-- Single-step reachability inside `P`. -/
theorem ReachWithin.single {S AP : Type} {M : KripkeStruct S AP} {P : S → Prop} {s t : S}
    (hs : P s) (ht : P t) (hrel : M.rel s t = true) : ReachWithin M P s t :=
  ⟨FinWalk.single hs ht hrel⟩

/-- Transitivity of `ReachWithin`. -/
theorem ReachWithin.trans {S AP : Type} {M : KripkeStruct S AP} {P : S → Prop} {s t u : S}
    (h1 : ReachWithin M P s t) (h2 : ReachWithin M P t u) : ReachWithin M P s u := by
  obtain ⟨w₁⟩ := h1
  obtain ⟨w₂⟩ := h2
  exact ⟨w₁.trans w₂⟩

/-- Monotonicity of `ReachWithin` in the state predicate `P`. -/
theorem ReachWithin.mono {S AP : Type} {M : KripkeStruct S AP} {P Q : S → Prop} {s t : S}
    (hPQ : ∀ x, P x → Q x) (h : ReachWithin M P s t) : ReachWithin M Q s t := by
  obtain ⟨w⟩ := h
  exact ⟨w.mono hPQ⟩

/-- Positive-length reachability implies general reachability. -/
theorem ReachWithinPos.toReachWithin {S AP : Type} {M : KripkeStruct S AP} {P : S → Prop}
    {s t : S} (h : ReachWithinPos M P s t) : ReachWithin M P s t :=
  let ⟨w, _⟩ := h; ⟨w⟩

/-- Concatenating a walk with a positive-length walk yields positive-length reachability. -/
theorem ReachWithin.trans_pos {S AP : Type} {M : KripkeStruct S AP} {P : S → Prop} {s t u : S}
    (h1 : ReachWithin M P s t) (h2 : ReachWithinPos M P t u) : ReachWithinPos M P s u := by
  obtain ⟨w₁⟩ := h1
  obtain ⟨w₂, hpos⟩ := h2
  exact ⟨w₁.trans w₂, by show 0 < w₁.len + w₂.len; omega⟩

/-- Concatenating a positive-length walk with a walk yields positive-length reachability. -/
theorem ReachWithinPos.trans_reach {S AP : Type} {M : KripkeStruct S AP} {P : S → Prop}
    {s t u : S} (h1 : ReachWithinPos M P s t) (h2 : ReachWithin M P t u) :
    ReachWithinPos M P s u := by
  obtain ⟨w₁, hpos⟩ := h1
  obtain ⟨w₂⟩ := h2
  exact ⟨w₁.trans w₂, by show 0 < w₁.len + w₂.len; omega⟩

/-- An infinite execution path starting at state `s` in a Kripke structure `M`. -/
structure KPath {S AP : Type} (M : KripkeStruct S AP) (s : S) where
  -- State visited at step `i : Nat`.
  atStep : Nat → S
  -- The path starts at `s`.
  start : atStep 0 = s
  -- Every consecutive pair along the path is a valid transition of `M`.
  step : ∀ i : Nat, M.rel (atStep i) (atStep (i + 1)) = true

namespace KPath

variable {S AP : Type} {M : KripkeStruct S AP}

/-- Suffix of an infinite path starting at step `k`. -/
def shift {s : S} (π : KPath M s) (k : Nat) : KPath M (π.atStep k) where
  atStep := fun i => π.atStep (k + i)
  start := by simp
  step := fun i => by
    rw [show k + (i + 1) = (k + i) + 1 by omega]
    exact π.step (k + i)

/-- Prepend a single transition `s → t` onto an infinite path starting at `t`. -/
def cons {s t : S} (hrel : M.rel s t = true) (π : KPath M t) : KPath M s where
  atStep := fun i => match i with
    | 0 => s
    | i + 1 => π.atStep i
  start := rfl
  step := fun i => by
    cases i with
    | zero => simpa [π.start] using hrel
    | succ j => exact π.step j

/-- Prepend a finite walk `s ⇝ t` onto an infinite path starting at `t`. -/
def prependWalk {P : S → Prop} {s t : S} (w : FinWalk M P s t) (π : KPath M t) :
    KPath M s where
  atStep := fun i => if i ≤ w.len then w.atStep i else π.atStep (i - w.len)
  start := by simp [w.start]
  step := fun i => by
    by_cases h1 : i < w.len
    · have hle : i ≤ w.len := by omega
      have hle' : i + 1 ≤ w.len := by omega
      simpa [hle, hle'] using w.step i h1
    · by_cases heq : i = w.len
      · subst heq
        have hgt : ¬ (w.len + 1 ≤ w.len) := by omega
        have hsub : w.len + 1 - w.len = 1 := by omega
        simp only [le_refl, ↓reduceIte, hgt, hsub, w.finish]
        have hs0 := π.step 0
        rwa [π.start] at hs0
      · have hgt1 : ¬ (i ≤ w.len) := by omega
        have hgt2 : ¬ (i + 1 ≤ w.len) := by omega
        have hsub : i + 1 - w.len = (i - w.len) + 1 := by omega
        simp only [hgt1, hgt2, ↓reduceIte, hsub]
        exact π.step (i - w.len)

/-- Every state in a left-total Kripke structure has at least one infinite execution path. -/
theorem exists_from (M : KripkeStruct S AP) (s : S) : Nonempty (KPath M s) := by
  let nextS : S → S := fun u => Classical.choose (M.total u)
  have hnext : ∀ u, M.rel u (nextS u) = true := fun u => Classical.choose_spec (M.total u)
  let f : Nat → S := Nat.rec s (fun _ prev => nextS prev)
  exact ⟨{
    atStep := f
    start := rfl
    step := fun i => hnext (f i)
  }⟩

/-- Construct an infinite periodic lasso path from a finite prefix `s ⇝ c` and a non-empty
cycle `c ⇝+ c`, both staying inside predicate `P`. -/
def ofLasso {P : S → Prop} {s c : S} (pref : FinWalk M P s c) (cyc : FinWalk M P c c)
    (hpos : 0 < cyc.len) : KPath M s where
  atStep := fun i =>
    if i ≤ pref.len then pref.atStep i else cyc.atStep ((i - pref.len) % cyc.len)
  start := by simp [pref.start]
  step := fun i => by
    by_cases h1 : i < pref.len
    · have hle : i ≤ pref.len := by omega
      have hle' : i + 1 ≤ pref.len := by omega
      simpa [hle, hle'] using pref.step i h1
    · by_cases heq : i = pref.len
      · subst heq
        have hgt : ¬ (pref.len + 1 ≤ pref.len) := by omega
        have hsub : pref.len + 1 - pref.len = 1 := by omega
        simp only [le_refl, ↓reduceIte, hgt, hsub, pref.finish]
        by_cases hlen1 : cyc.len = 1
        · have hmod : 1 % cyc.len = 0 := by simp [hlen1]
          rw [hmod, cyc.start]
          have hstep0 := cyc.step 0 hpos
          simp only [Nat.zero_add, cyc.start, ← hlen1, cyc.finish] at hstep0
          exact hstep0
        · have hmod : 1 % cyc.len = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have hstep0 := cyc.step 0 hpos
          rwa [cyc.start] at hstep0
      · have hgt1 : ¬ (i ≤ pref.len) := by omega
        have hgt2 : ¬ (i + 1 ≤ pref.len) := by omega
        simp only [hgt1, hgt2, ↓reduceIte]
        set d := i - pref.len
        have hd1 : i + 1 - pref.len = d + 1 := by omega
        rw [hd1]
        set r := d % cyc.len
        have hr : r < cyc.len := Nat.mod_lt d hpos
        by_cases hwrap : r + 1 < cyc.len
        · have hmod : (d + 1) % cyc.len = r + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < cyc.len)]
            exact Nat.mod_eq_of_lt hwrap
          rw [hmod]
          exact cyc.step r hr
        · have hreq : r + 1 = cyc.len := by omega
          have hmod : (d + 1) % cyc.len = 0 := by
            have hdiv : cyc.len ∣ d + 1 := by
              have hdm : d = cyc.len * (d / cyc.len) + r := (Nat.div_add_mod d cyc.len).symm
              refine ⟨d / cyc.len + 1, ?_⟩
              rw [Nat.mul_add, Nat.mul_one]
              omega
            exact Nat.mod_eq_zero_of_dvd hdiv
          have hstep := cyc.step r hr
          rw [hmod, cyc.start]
          rw [hreq, cyc.finish] at hstep
          exact hstep

/-- Every state visited along `KPath.ofLasso` satisfies the walk predicate `P`. -/
theorem ofLasso_inPred {P : S → Prop} {s c : S} (pref : FinWalk M P s c)
    (cyc : FinWalk M P c c) (hpos : 0 < cyc.len) (i : Nat) :
    P ((KPath.ofLasso pref cyc hpos).atStep i) := by
  simp only [ofLasso]
  by_cases h : i ≤ pref.len
  · simp only [h, ↓reduceIte]
    exact pref.inPred i h
  · simp only [h, ↓reduceIte]
    exact cyc.inPred ((i - pref.len) % cyc.len) (le_of_lt (Nat.mod_lt _ hpos))

/-- Every cycle position `j < cyc.len` is visited infinitely often along `KPath.ofLasso`. -/
theorem ofLasso_visits_infinitely_often {P : S → Prop} {s c : S} (pref : FinWalk M P s c)
    (cyc : FinWalk M P c c) (hpos : 0 < cyc.len) {j : Nat} (hj : j < cyc.len) (m : Nat) :
    ∃ k ≥ m, (KPath.ofLasso pref cyc hpos).atStep k = cyc.atStep j := by
  refine ⟨pref.len + (m + 1) * cyc.len + j, ?_, ?_⟩
  · have hmul : m + 1 ≤ (m + 1) * cyc.len := Nat.le_mul_of_pos_right _ hpos
    omega
  · have hgt : ¬ (pref.len + (m + 1) * cyc.len + j ≤ pref.len) := by
      have hmul : 1 ≤ (m + 1) * cyc.len := Nat.mul_pos (Nat.succ_pos m) hpos
      omega
    simp only [ofLasso, hgt, ↓reduceIte]
    have hsub : pref.len + (m + 1) * cyc.len + j - pref.len = j + cyc.len * (m + 1) := by
      have hcomm : (m + 1) * cyc.len = cyc.len * (m + 1) := Nat.mul_comm _ _
      omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

end KPath

/-! ## Section 2: Branching-Time CTL Syntax, Derived Operators, and Semantics -/

/-- Branching-time Computation Tree Logic (CTL) formulas over atomic propositions `AP`,
in the minimal adequate basis `{tt, atom, neg, and, EX, EU, EG}` of Clarke–Emerson–Sistla
(1986). -/
inductive CTLFormula (AP : Type) where
  -- Logical truth `⊤`.
  | tt : CTLFormula AP
  -- Atomic proposition `p ∈ AP`.
  | atom : AP → CTLFormula AP
  -- Boolean negation `¬φ`.
  | neg : CTLFormula AP → CTLFormula AP
  -- Boolean conjunction `φ ∧ ψ`.
  | and : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Existential next-state modality `EX φ`.
  | EX : CTLFormula AP → CTLFormula AP
  -- Existential until modality `E[φ U ψ]`.
  | EU : CTLFormula AP → CTLFormula AP → CTLFormula AP
  -- Existential globally modality `EG φ`.
  | EG : CTLFormula AP → CTLFormula AP
  deriving DecidableEq, Repr

namespace CTLFormula

variable {AP : Type}

/-- Syntactic size (number of AST nodes) of a CTL formula, always at least `1`. -/
def size : CTLFormula AP → Nat
  | .tt => 1
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .EX φ => φ.size + 1
  | .EU φ ψ => φ.size + ψ.size + 1
  | .EG φ => φ.size + 1

/-- Every CTL formula has strictly positive syntactic size. -/
theorem size_pos (φ : CTLFormula AP) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Modal nesting depth of a CTL formula (counts temporal operators `EX`, `EU`, `EG`). -/
def modalDepth : CTLFormula AP → Nat
  | .tt => 0
  | .atom _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .EX φ => φ.modalDepth + 1
  | .EU φ ψ => max φ.modalDepth ψ.modalDepth + 1
  | .EG φ => φ.modalDepth + 1

/-- Logical falsehood `⊥ := ¬⊤`. -/
def ff : CTLFormula AP := .neg .tt

/-- Logical disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : CTLFormula AP) : CTLFormula AP := .neg (.and (.neg φ) (.neg ψ))

/-- Logical implication `φ → ψ := ¬φ ∨ ψ`. -/
def imp (φ ψ : CTLFormula AP) : CTLFormula AP := or (.neg φ) ψ

/-- Logical bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : CTLFormula AP) : CTLFormula AP := .and (imp φ ψ) (imp ψ φ)

/-- Universal next-state operator `AX φ := ¬EX ¬φ`. -/
def AX (φ : CTLFormula AP) : CTLFormula AP := .neg (.EX (.neg φ))

/-- Existential eventually operator `EF φ := E[⊤ U φ]`. -/
def EF (φ : CTLFormula AP) : CTLFormula AP := .EU .tt φ

/-- Universal eventually operator `AF φ := ¬EG ¬φ`. -/
def AF (φ : CTLFormula AP) : CTLFormula AP := .neg (.EG (.neg φ))

/-- Universal globally operator `AG φ := ¬EF ¬φ`. -/
def AG (φ : CTLFormula AP) : CTLFormula AP := .neg (EF (.neg φ))

/-- Universal until operator `A[φ U ψ] := ¬E[¬ψ U (¬φ ∧ ¬ψ)] ∧ ¬EG ¬ψ`. -/
def AU (φ ψ : CTLFormula AP) : CTLFormula AP :=
  .and (.neg (.EU (.neg ψ) (.and (.neg φ) (.neg ψ)))) (.neg (.EG (.neg ψ)))

/-- Universal release operator `A[φ R ψ] := ¬E[¬φ U ¬ψ]`. -/
def AR (φ ψ : CTLFormula AP) : CTLFormula AP := .neg (.EU (.neg φ) (.neg ψ))

/-- Existential release operator `E[φ R ψ] := ¬A[¬φ U ¬ψ]`. -/
def ER (φ ψ : CTLFormula AP) : CTLFormula AP := .neg (AU (.neg φ) (.neg ψ))

end CTLFormula

/-- Path-level `Until` predicate: `Q` holds at some index `k` and `P` holds at all `j < k`. -/
def PathU {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P Q : S → Prop) (π : KPath M s) : Prop :=
  ∃ k : Nat, Q (π.atStep k) ∧ ∀ j < k, P (π.atStep j)

/-- Path-level `Globally` predicate: `P` holds at every step along `π`. -/
def PathG {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P : S → Prop) (π : KPath M s) : Prop :=
  ∀ k : Nat, P (π.atStep k)

/-- Path-level `Finally` predicate: `P` holds at some step along `π`. -/
def PathF {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P : S → Prop) (π : KPath M s) : Prop :=
  ∃ k : Nat, P (π.atStep k)

/-- Path-level `Release` predicate: `Q` holds at every step up to and including the first step
where `P` holds (or forever if `P` never holds). -/
def PathR {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P Q : S → Prop) (π : KPath M s) : Prop :=
  ∀ k : Nat, (∀ j < k, ¬ P (π.atStep j)) → Q (π.atStep k)

/-- Exact branching-time CTL satisfaction relation `M, s ⊨ φ` over infinite paths of `M`. -/
def ctlSat {S AP : Type} (M : KripkeStruct S AP) : S → CTLFormula AP → Prop
  | _, .tt => True
  | s, .atom p => M.label s p = true
  | s, .neg φ => ¬ ctlSat M s φ
  | s, .and φ ψ => ctlSat M s φ ∧ ctlSat M s ψ
  | s, .EX φ => ∃ t : S, M.rel s t = true ∧ ctlSat M t φ
  | s, .EU φ ψ => ∃ π : KPath M s, PathU (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π
  | s, .EG φ => ∃ π : KPath M s, PathG (fun u => ctlSat M u φ) π

/-! ## Section 3: Adequate Basis Equivalence Theorems -/

/-- Boolean falsehood `ff` is never satisfied. -/
theorem ctlSat_ff_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) :
    ctlSat M s .ff ↔ False := by
  simp [CTLFormula.ff, ctlSat]

/-- Derived disjunction `or` matches classical disjunction. -/
theorem ctlSat_or_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ ψ : CTLFormula AP) :
    ctlSat M s (.or φ ψ) ↔ ctlSat M s φ ∨ ctlSat M s ψ := by
  simp only [CTLFormula.or, ctlSat]
  tauto

/-- Derived implication `imp` matches classical implication. -/
theorem ctlSat_imp_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ ψ : CTLFormula AP) :
    ctlSat M s (.imp φ ψ) ↔ (ctlSat M s φ → ctlSat M s ψ) := by
  simp only [CTLFormula.imp, ctlSat_or_iff, ctlSat]
  tauto

/-- Derived bi-implication `iff` matches classical bi-implication. -/
theorem ctlSat_iff_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ ψ : CTLFormula AP) :
    ctlSat M s (.iff φ ψ) ↔ (ctlSat M s φ ↔ ctlSat M s ψ) := by
  simp only [CTLFormula.iff, ctlSat, ctlSat_imp_iff]
  tauto

/-- `EX φ` holds at `s` iff some infinite path from `s` satisfies `φ` at step `1`. -/
theorem ctlSat_EX_path_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    ctlSat M s (.EX φ) ↔ ∃ π : KPath M s, ctlSat M (π.atStep 1) φ := by
  constructor
  · rintro ⟨t, hrel, hφ⟩
    obtain ⟨π'⟩ := KPath.exists_from M t
    refine ⟨KPath.cons hrel π', ?_⟩
    simpa [KPath.cons, π'.start] using hφ
  · rintro ⟨π, hφ⟩
    refine ⟨π.atStep 1, ?_, hφ⟩
    have h0 := π.step 0
    rwa [π.start] at h0

/-- Adequate-basis equivalence for `AX`: matches universal quantification over successors. -/
theorem ctlSat_AX_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    ctlSat M s (.AX φ) ↔ ∀ t : S, M.rel s t = true → ctlSat M t φ := by
  simp only [CTLFormula.AX, ctlSat, not_exists, not_and, not_not]

/-- Adequate-basis equivalence for `AX` in path-quantifier form. -/
theorem ctlSat_AX_path_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    ctlSat M s (.AX φ) ↔ ∀ π : KPath M s, ctlSat M (π.atStep 1) φ := by
  rw [CTLFormula.AX, ctlSat, ctlSat_EX_path_iff]
  simp only [ctlSat, not_exists, not_not]

/-- Adequate-basis equivalence for `EF`: matches existential path reachability `∃ π, F φ`. -/
theorem ctlSat_EF_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    ctlSat M s (.EF φ) ↔ ∃ π : KPath M s, PathF (fun u => ctlSat M u φ) π := by
  simp [CTLFormula.EF, ctlSat, PathU, PathF]

/-- Adequate-basis equivalence for `AF`: matches universal path reachability `∀ π, F φ`. -/
theorem ctlSat_AF_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    ctlSat M s (.AF φ) ↔ ∀ π : KPath M s, PathF (fun u => ctlSat M u φ) π := by
  simp only [CTLFormula.AF, ctlSat, PathG, PathF]
  push Not
  rfl

/-- Adequate-basis equivalence for `AG`: matches universal invariance `∀ π, G φ`. -/
theorem ctlSat_AG_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    ctlSat M s (.AG φ) ↔ ∀ π : KPath M s, PathG (fun u => ctlSat M u φ) π := by
  rw [CTLFormula.AG, ctlSat, ctlSat_EF_iff]
  simp only [PathF, PathG, ctlSat]
  push Not
  rfl

/-- Path-level duality characterizing failure of `P U Q` on a single infinite path `π`:
`¬(P U Q)` holds iff either `(¬Q) U (¬P ∧ ¬Q)` holds or `G(¬Q)` holds. -/
theorem not_pathU_iff {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P Q : S → Prop) (π : KPath M s) :
    ¬ PathU P Q π ↔
      PathU (fun u => ¬ Q u) (fun u => ¬ P u ∧ ¬ Q u) π ∨ PathG (fun u => ¬ Q u) π := by
  classical
  constructor
  · intro hnotU
    by_cases hQ : ∃ k : Nat, Q (π.atStep k)
    · left
      let k₀ := Nat.find hQ
      have hk₀ : Q (π.atStep k₀) := Nat.find_spec hQ
      have hmin : ∀ j < k₀, ¬ Q (π.atStep j) := fun j hj => Nat.find_min hQ hj
      have hnotAllP : ¬ ∀ j < k₀, P (π.atStep j) := fun hall => hnotU ⟨k₀, hk₀, hall⟩
      push Not at hnotAllP
      obtain ⟨j, hjlt, hnotPj⟩ := hnotAllP
      refine ⟨j, ⟨hnotPj, hmin j hjlt⟩, fun i hi => hmin i (lt_trans hi hjlt)⟩
    · right
      push Not at hQ
      exact hQ
  · intro hor ⟨k, hkQ, hallP⟩
    rcases hor with ⟨j, ⟨hnotPj, hnotQj⟩, hpre⟩ | hG
    · by_cases hjk : j < k
      · exact hnotPj (hallP j hjk)
      · by_cases heq : j = k
        · subst heq
          exact hnotQj hkQ
        · exact hpre k (by omega) hkQ
    · exact hG k hkQ

/-- Adequate-basis equivalence for `AU`: matches universal strong until `∀ π, φ U ψ`. -/
theorem ctlSat_AU_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ ψ : CTLFormula AP) :
    ctlSat M s (.AU φ ψ) ↔
      ∀ π : KPath M s, PathU (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π := by
  simp only [CTLFormula.AU, ctlSat]
  constructor
  · rintro ⟨hnotEU, hnotEG⟩ π
    by_contra hnotU
    rcases (not_pathU_iff (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π).mp hnotU with
      hU | hG
    · exact hnotEU ⟨π, hU⟩
    · exact hnotEG ⟨π, hG⟩
  · intro hall
    constructor
    · rintro ⟨π, hU⟩
      exact (not_pathU_iff (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π).mpr
        (Or.inl hU) (hall π)
    · rintro ⟨π, hG⟩
      exact (not_pathU_iff (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π).mpr
        (Or.inr hG) (hall π)

/-- Path-level duality between `Release` and `Until`: `¬(P R Q) ↔ (¬P) U (¬Q)`. -/
theorem not_pathR_iff {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P Q : S → Prop) (π : KPath M s) :
    ¬ PathR P Q π ↔ PathU (fun u => ¬ P u) (fun u => ¬ Q u) π := by
  simp only [PathR, PathU]
  push Not
  constructor
  · rintro ⟨k, hpre, hnotQ⟩
    exact ⟨k, hnotQ, hpre⟩
  · rintro ⟨k, hnotQ, hpre⟩
    exact ⟨k, hpre, hnotQ⟩

/-- Path-level positive characterization of `Release`: `P R Q ↔ Q U (P ∧ Q) ∨ G Q`. -/
theorem pathR_iff_pathU_or_pathG {S AP : Type} {M : KripkeStruct S AP} {s : S}
    (P Q : S → Prop) (π : KPath M s) :
    PathR P Q π ↔ PathU Q (fun u => P u ∧ Q u) π ∨ PathG Q π := by
  classical
  constructor
  · intro hR
    by_cases hP : ∃ k : Nat, P (π.atStep k)
    · left
      let m := Nat.find hP
      have hmP : P (π.atStep m) := Nat.find_spec hP
      have hmin : ∀ j < m, ¬ P (π.atStep j) := fun j hj => Nat.find_min hP hj
      have hmQ : Q (π.atStep m) := hR m hmin
      refine ⟨m, ⟨hmP, hmQ⟩, fun j hj => hR j (fun i hi => hmin i (lt_trans hi hj))⟩
    · right
      push Not at hP
      exact fun k => hR k (fun j _ => hP j)
  · intro hor k hpre
    rcases hor with ⟨m, ⟨hmP, hmQ⟩, hQpre⟩ | hG
    · by_cases hkm : k < m
      · exact hQpre k hkm
      · by_cases heq : k = m
        · subst heq
          exact hmQ
        · exact absurd hmP (hpre m (by omega))
    · exact hG k

/-- Adequate-basis equivalence for `AR`: matches universal release `∀ π, φ R ψ`. -/
theorem ctlSat_AR_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ ψ : CTLFormula AP) :
    ctlSat M s (.AR φ ψ) ↔
      ∀ π : KPath M s, PathR (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π := by
  simp only [CTLFormula.AR, ctlSat]
  constructor
  · intro hnot π
    by_contra hnotR
    exact hnot ⟨π, (not_pathR_iff _ _ π).mp hnotR⟩
  · rintro hall ⟨π, hU⟩
    exact (not_pathR_iff _ _ π).mpr hU (hall π)

/-- Adequate-basis equivalence for `ER`: matches existential release `∃ π, φ R ψ`. -/
theorem ctlSat_ER_iff {S AP : Type} (M : KripkeStruct S AP) (s : S) (φ ψ : CTLFormula AP) :
    ctlSat M s (.ER φ ψ) ↔
      ∃ π : KPath M s, PathR (fun u => ctlSat M u φ) (fun u => ctlSat M u ψ) π := by
  rw [CTLFormula.ER, ctlSat, ctlSat_AU_iff]
  simp only [ctlSat]
  push Not
  constructor
  · rintro ⟨π, hnotU⟩
    refine ⟨π, ?_⟩
    by_contra hnotR
    exact hnotU ((not_pathR_iff _ _ π).mp hnotR)
  · rintro ⟨π, hR⟩
    exact ⟨π, fun hU => (not_pathR_iff _ _ π).mpr hU hR⟩

/-- Positive decomposition of existential release: `E[φ R ψ] ↔ E[ψ U (φ ∧ ψ)] ∨ EG ψ`. -/
theorem ctlSat_ER_iff_EU_or_EG {S AP : Type} (M : KripkeStruct S AP) (s : S)
    (φ ψ : CTLFormula AP) :
    ctlSat M s (.ER φ ψ) ↔ ctlSat M s (.or (.EU ψ (.and φ ψ)) (.EG ψ)) := by
  rw [ctlSat_ER_iff, ctlSat_or_iff]
  simp only [ctlSat]
  constructor
  · rintro ⟨π, hR⟩
    rcases (pathR_iff_pathU_or_pathG _ _ π).mp hR with hU | hG
    · exact Or.inl ⟨π, hU⟩
    · exact Or.inr ⟨π, hG⟩
  · rintro (⟨π, hU⟩ | ⟨π, hG⟩)
    · exact ⟨π, (pathR_iff_pathU_or_pathG _ _ π).mpr (Or.inl hU)⟩
    · exact ⟨π, (pathR_iff_pathU_or_pathG _ _ π).mpr (Or.inr hG)⟩

/-- Full CTL syntax including all derived Boolean and temporal operators natively. -/
inductive FullCTL (AP : Type) where
  -- Logical truth `⊤`.
  | tt : FullCTL AP
  -- Logical falsehood `⊥`.
  | ff : FullCTL AP
  -- Atomic proposition `p`.
  | atom : AP → FullCTL AP
  -- Negation `¬φ`.
  | neg : FullCTL AP → FullCTL AP
  -- Conjunction `φ ∧ ψ`.
  | and : FullCTL AP → FullCTL AP → FullCTL AP
  -- Disjunction `φ ∨ ψ`.
  | or : FullCTL AP → FullCTL AP → FullCTL AP
  -- Implication `φ → ψ`.
  | imp : FullCTL AP → FullCTL AP → FullCTL AP
  -- Existential next `EX φ`.
  | EX : FullCTL AP → FullCTL AP
  -- Universal next `AX φ`.
  | AX : FullCTL AP → FullCTL AP
  -- Existential eventually `EF φ`.
  | EF : FullCTL AP → FullCTL AP
  -- Universal eventually `AF φ`.
  | AF : FullCTL AP → FullCTL AP
  -- Existential globally `EG φ`.
  | EG : FullCTL AP → FullCTL AP
  -- Universal globally `AG φ`.
  | AG : FullCTL AP → FullCTL AP
  -- Existential until `E[φ U ψ]`.
  | EU : FullCTL AP → FullCTL AP → FullCTL AP
  -- Universal until `A[φ U ψ]`.
  | AU : FullCTL AP → FullCTL AP → FullCTL AP
  -- Universal release `A[φ R ψ]`.
  | AR : FullCTL AP → FullCTL AP → FullCTL AP
  -- Existential release `E[φ R ψ]`.
  | ER : FullCTL AP → FullCTL AP → FullCTL AP
  deriving DecidableEq, Repr

/-- Direct path-quantifier semantics for `FullCTL` without reducing through the adequate basis. -/
def fullCtlSat {S AP : Type} (M : KripkeStruct S AP) : S → FullCTL AP → Prop
  | _, .tt => True
  | _, .ff => False
  | s, .atom p => M.label s p = true
  | s, .neg φ => ¬ fullCtlSat M s φ
  | s, .and φ ψ => fullCtlSat M s φ ∧ fullCtlSat M s ψ
  | s, .or φ ψ => fullCtlSat M s φ ∨ fullCtlSat M s ψ
  | s, .imp φ ψ => fullCtlSat M s φ → fullCtlSat M s ψ
  | s, .EX φ => ∃ π : KPath M s, fullCtlSat M (π.atStep 1) φ
  | s, .AX φ => ∀ π : KPath M s, fullCtlSat M (π.atStep 1) φ
  | s, .EF φ => ∃ π : KPath M s, PathF (fun u => fullCtlSat M u φ) π
  | s, .AF φ => ∀ π : KPath M s, PathF (fun u => fullCtlSat M u φ) π
  | s, .EG φ => ∃ π : KPath M s, PathG (fun u => fullCtlSat M u φ) π
  | s, .AG φ => ∀ π : KPath M s, PathG (fun u => fullCtlSat M u φ) π
  | s, .EU φ ψ => ∃ π : KPath M s,
      PathU (fun u => fullCtlSat M u φ) (fun u => fullCtlSat M u ψ) π
  | s, .AU φ ψ => ∀ π : KPath M s,
      PathU (fun u => fullCtlSat M u φ) (fun u => fullCtlSat M u ψ) π
  | s, .AR φ ψ => ∀ π : KPath M s,
      PathR (fun u => fullCtlSat M u φ) (fun u => fullCtlSat M u ψ) π
  | s, .ER φ ψ => ∃ π : KPath M s,
      PathR (fun u => fullCtlSat M u φ) (fun u => fullCtlSat M u ψ) π

/-- Translation from `FullCTL` into the minimal adequate basis `{EX, EU, EG}`. -/
def FullCTL.toAdequate {AP : Type} : FullCTL AP → CTLFormula AP
  | .tt => .tt
  | .ff => .ff
  | .atom p => .atom p
  | .neg φ => .neg φ.toAdequate
  | .and φ ψ => .and φ.toAdequate ψ.toAdequate
  | .or φ ψ => .or φ.toAdequate ψ.toAdequate
  | .imp φ ψ => .imp φ.toAdequate ψ.toAdequate
  | .EX φ => .EX φ.toAdequate
  | .AX φ => .AX φ.toAdequate
  | .EF φ => .EF φ.toAdequate
  | .AF φ => .AF φ.toAdequate
  | .EG φ => .EG φ.toAdequate
  | .AG φ => .AG φ.toAdequate
  | .EU φ ψ => .EU φ.toAdequate ψ.toAdequate
  | .AU φ ψ => .AU φ.toAdequate ψ.toAdequate
  | .AR φ ψ => .AR φ.toAdequate ψ.toAdequate
  | .ER φ ψ => .ER φ.toAdequate ψ.toAdequate

/-- **Adequate Basis Theorem for Full CTL:** Every `FullCTL` formula is semantically equivalent
to its `{EX, EU, EG}` adequate-basis translation on every left-total Kripke structure. -/
theorem fullCtlSat_iff_toAdequate {S AP : Type} (M : KripkeStruct S AP) (φ : FullCTL AP) :
    ∀ s : S, fullCtlSat M s φ ↔ ctlSat M s φ.toAdequate := by
  induction φ with
  | tt => intro _; rfl
  | ff => intro s; simp [fullCtlSat, FullCTL.toAdequate, ctlSat_ff_iff]
  | atom p => intro _; rfl
  | neg φ ih => intro s; simp [fullCtlSat, FullCTL.toAdequate, ctlSat, ih s]
  | and φ ψ ih₁ ih₂ => intro s; simp [fullCtlSat, FullCTL.toAdequate, ctlSat, ih₁ s, ih₂ s]
  | or φ ψ ih₁ ih₂ =>
      intro s; simp [fullCtlSat, FullCTL.toAdequate, ctlSat_or_iff, ih₁ s, ih₂ s]
  | imp φ ψ ih₁ ih₂ =>
      intro s; simp [fullCtlSat, FullCTL.toAdequate, ctlSat_imp_iff, ih₁ s, ih₂ s]
  | EX φ ih =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_EX_path_iff, fullCtlSat]
      exact exists_congr (fun π => ih (π.atStep 1))
  | AX φ ih =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_AX_path_iff, fullCtlSat]
      exact forall_congr' (fun π => ih (π.atStep 1))
  | EF φ ih =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_EF_iff, fullCtlSat]
      exact exists_congr (fun π => exists_congr (fun k => ih (π.atStep k)))
  | AF φ ih =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_AF_iff, fullCtlSat]
      exact forall_congr' (fun π => exists_congr (fun k => ih (π.atStep k)))
  | EG φ ih =>
      intro s
      simp only [fullCtlSat, FullCTL.toAdequate, ctlSat, PathG]
      exact exists_congr (fun π => forall_congr' (fun k => ih (π.atStep k)))
  | AG φ ih =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_AG_iff, fullCtlSat]
      exact forall_congr' (fun π => forall_congr' (fun k => ih (π.atStep k)))
  | EU φ ψ ih₁ ih₂ =>
      intro s
      simp only [fullCtlSat, FullCTL.toAdequate, ctlSat, PathU]
      exact exists_congr (fun π => exists_congr (fun k =>
        and_congr (ih₂ (π.atStep k)) (forall_congr' (fun j => imp_congr_right (fun _ => ih₁ _)))))
  | AU φ ψ ih₁ ih₂ =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_AU_iff, fullCtlSat]
      simp only [PathU]
      exact forall_congr' (fun π => exists_congr (fun k =>
        and_congr (ih₂ (π.atStep k)) (forall_congr' (fun j => imp_congr_right (fun _ => ih₁ _)))))
  | AR φ ψ ih₁ ih₂ =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_AR_iff, fullCtlSat]
      simp only [PathR]
      exact forall_congr' (fun π => forall_congr' (fun k =>
        imp_congr (forall_congr' (fun j => imp_congr_right (fun _ => not_congr (ih₁ _))))
          (ih₂ _)))
  | ER φ ψ ih₁ ih₂ =>
      intro s
      rw [FullCTL.toAdequate, ctlSat_ER_iff, fullCtlSat]
      simp only [PathR]
      exact exists_congr (fun π => forall_congr' (fun k =>
        imp_congr (forall_congr' (fun j => imp_congr_right (fun _ => not_congr (ih₁ _))))
          (ih₂ _)))

/-! ## Section 4: Bisimulation Invariance and Trace Preservation -/

/-- A bisimulation relation `B` between Kripke structures `M₁` and `M₂` over the same
atomic proposition alphabet `AP`. -/
structure IsBisimulation {S₁ S₂ AP : Type}
    (M₁ : KripkeStruct S₁ AP) (M₂ : KripkeStruct S₂ AP) (B : S₁ → S₂ → Prop) : Prop where
  -- Bisimilar states agree on all atomic propositions.
  atom_eq : ∀ s₁ s₂, B s₁ s₂ → ∀ p : AP, M₁.label s₁ p = M₂.label s₂ p
  -- Forward simulation: every step in `M₁` is matched by a step in `M₂`.
  forth : ∀ s₁ s₂ t₁, B s₁ s₂ → M₁.rel s₁ t₁ = true → ∃ t₂, M₂.rel s₂ t₂ = true ∧ B t₁ t₂
  -- Backward simulation: every step in `M₂` is matched by a step in `M₁`.
  back : ∀ s₁ s₂ t₂, B s₁ s₂ → M₂.rel s₂ t₂ = true → ∃ t₁, M₁.rel s₁ t₁ = true ∧ B t₁ t₂

/-- Two states `s₁` in `M₁` and `s₂` in `M₂` are bisimilar iff some bisimulation relates them. -/
def Bisimilar {S₁ S₂ AP : Type} (M₁ : KripkeStruct S₁ AP) (M₂ : KripkeStruct S₂ AP)
    (s₁ : S₁) (s₂ : S₂) : Prop :=
  ∃ B : S₁ → S₂ → Prop, IsBisimulation M₁ M₂ B ∧ B s₁ s₂

/-- Bisimilarity is reflexive. -/
theorem Bisimilar.refl {S AP : Type} (M : KripkeStruct S AP) (s : S) : Bisimilar M M s s :=
  ⟨Eq, {
    atom_eq := fun _ _ h _ => h ▸ rfl
    forth := fun _ _ t₁ h hrel => ⟨t₁, h ▸ hrel, rfl⟩
    back := fun _ _ t₂ h hrel => ⟨t₂, h ▸ hrel, rfl⟩
  }, rfl⟩

/-- The converse of a bisimulation is a bisimulation. -/
theorem IsBisimulation.symm {S₁ S₂ AP : Type} {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
    {B : S₁ → S₂ → Prop} (hB : IsBisimulation M₁ M₂ B) :
    IsBisimulation M₂ M₁ (fun s₂ s₁ => B s₁ s₂) where
  atom_eq := fun s₂ s₁ h p => (hB.atom_eq s₁ s₂ h p).symm
  forth := fun s₂ s₁ t₂ h hrel => hB.back s₁ s₂ t₂ h hrel
  back := fun s₂ s₁ t₁ h hrel => hB.forth s₁ s₂ t₁ h hrel

/-- Bisimilarity is symmetric. -/
theorem Bisimilar.symm {S₁ S₂ AP : Type} {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
    {s₁ : S₁} {s₂ : S₂} (h : Bisimilar M₁ M₂ s₁ s₂) : Bisimilar M₂ M₁ s₂ s₁ :=
  let ⟨B, hB, hs⟩ := h
  ⟨fun b a => B a b, hB.symm, hs⟩

/-- Bisimilarity is transitive. -/
theorem Bisimilar.trans {S₁ S₂ S₃ AP : Type} {M₁ : KripkeStruct S₁ AP}
    {M₂ : KripkeStruct S₂ AP} {M₃ : KripkeStruct S₃ AP}
    {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    (h12 : Bisimilar M₁ M₂ s₁ s₂) (h23 : Bisimilar M₂ M₃ s₂ s₃) :
    Bisimilar M₁ M₃ s₁ s₃ := by
  obtain ⟨B₁, hB₁, hs₁⟩ := h12
  obtain ⟨B₂, hB₂, hs₂⟩ := h23
  refine ⟨fun a c => ∃ b, B₁ a b ∧ B₂ b c, ?_, ⟨s₂, hs₁, hs₂⟩⟩
  exact {
    atom_eq := fun a c ⟨b, h1, h2⟩ p =>
      (hB₁.atom_eq a b h1 p).trans (hB₂.atom_eq b c h2 p)
    forth := fun a c a' ⟨b, h1, h2⟩ hrel => by
      obtain ⟨b', hrel2, hb'⟩ := hB₁.forth a b a' h1 hrel
      obtain ⟨c', hrel3, hc'⟩ := hB₂.forth b c b' h2 hrel2
      exact ⟨c', hrel3, ⟨b', hb', hc'⟩⟩
    back := fun a c c' ⟨b, h1, h2⟩ hrel => by
      obtain ⟨b', hrel2, hb'⟩ := hB₂.back b c c' h2 hrel
      obtain ⟨a', hrel1, ha'⟩ := hB₁.back a b b' h1 hrel2
      exact ⟨a', hrel1, ⟨b', ha', hb'⟩⟩
  }

/-- Forward infinite-path lifting along a bisimulation: every path `π₁` from `s₁` lifts to a
pointwise `B`-related path `π₂` from `s₂`. -/
theorem IsBisimulation.liftPath_forth {S₁ S₂ AP : Type}
    {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP} {B : S₁ → S₂ → Prop}
    (hB : IsBisimulation M₁ M₂ B) {s₁ : S₁} {s₂ : S₂} (hs : B s₁ s₂) (π₁ : KPath M₁ s₁) :
    ∃ π₂ : KPath M₂ s₂, ∀ k : Nat, B (π₁.atStep k) (π₂.atStep k) := by
  let stepFn : (k : Nat) → {u : S₂ // B (π₁.atStep k) u} → {v : S₂ // B (π₁.atStep (k + 1)) v} :=
    fun k u =>
      let hex := hB.forth (π₁.atStep k) u.1 (π₁.atStep (k + 1)) u.2 (π₁.step k)
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  let seq : (k : Nat) → {u : S₂ // B (π₁.atStep k) u} :=
    Nat.rec ⟨s₂, by rw [π₁.start]; exact hs⟩ stepFn
  have hstep : ∀ k, M₂.rel (seq k).1 (seq (k + 1)).1 = true := fun k => by
    change M₂.rel (seq k).1 (stepFn k (seq k)).1 = true
    exact (Classical.choose_spec
      (hB.forth (π₁.atStep k) (seq k).1 (π₁.atStep (k + 1)) (seq k).2 (π₁.step k))).1
  exact ⟨{
    atStep := fun k => (seq k).1
    start := rfl
    step := hstep
  }, fun k => (seq k).2⟩

/-- Backward infinite-path lifting along a bisimulation. -/
theorem IsBisimulation.liftPath_back {S₁ S₂ AP : Type}
    {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP} {B : S₁ → S₂ → Prop}
    (hB : IsBisimulation M₁ M₂ B) {s₁ : S₁} {s₂ : S₂} (hs : B s₁ s₂) (π₂ : KPath M₂ s₂) :
    ∃ π₁ : KPath M₁ s₁, ∀ k : Nat, B (π₁.atStep k) (π₂.atStep k) :=
  hB.symm.liftPath_forth hs π₂

/-- **Bisimulation Invariance of CTL:** Bisimilar states satisfy the exact same CTL formulas. -/
theorem ctlSat_bisimulation_invariant {S₁ S₂ AP : Type}
    {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
    {B : S₁ → S₂ → Prop} (hB : IsBisimulation M₁ M₂ B) (φ : CTLFormula AP) :
    ∀ {s₁ : S₁} {s₂ : S₂}, B s₁ s₂ → (ctlSat M₁ s₁ φ ↔ ctlSat M₂ s₂ φ) := by
  induction φ with
  | tt => intro _ _ _; rfl
  | atom p =>
      intro s₁ s₂ hs
      simp only [ctlSat, hB.atom_eq s₁ s₂ hs p]
  | neg φ ih =>
      intro s₁ s₂ hs
      simp only [ctlSat, ih hs]
  | and φ ψ ih₁ ih₂ =>
      intro s₁ s₂ hs
      simp only [ctlSat, ih₁ hs, ih₂ hs]
  | EX φ ih =>
      intro s₁ s₂ hs
      constructor
      · rintro ⟨t₁, hrel, hφ⟩
        obtain ⟨t₂, hrel2, ht⟩ := hB.forth s₁ s₂ t₁ hs hrel
        exact ⟨t₂, hrel2, (ih ht).mp hφ⟩
      · rintro ⟨t₂, hrel, hφ⟩
        obtain ⟨t₁, hrel1, ht⟩ := hB.back s₁ s₂ t₂ hs hrel
        exact ⟨t₁, hrel1, (ih ht).mpr hφ⟩
  | EU φ ψ ih₁ ih₂ =>
      intro s₁ s₂ hs
      constructor
      · rintro ⟨π₁, k, hkψ, hpre⟩
        obtain ⟨π₂, hrel⟩ := hB.liftPath_forth hs π₁
        exact ⟨π₂, k, (ih₂ (hrel k)).mp hkψ, fun j hj => (ih₁ (hrel j)).mp (hpre j hj)⟩
      · rintro ⟨π₂, k, hkψ, hpre⟩
        obtain ⟨π₁, hrel⟩ := hB.liftPath_back hs π₂
        exact ⟨π₁, k, (ih₂ (hrel k)).mpr hkψ, fun j hj => (ih₁ (hrel j)).mpr (hpre j hj)⟩
  | EG φ ih =>
      intro s₁ s₂ hs
      constructor
      · rintro ⟨π₁, hall⟩
        obtain ⟨π₂, hrel⟩ := hB.liftPath_forth hs π₁
        exact ⟨π₂, fun k => (ih (hrel k)).mp (hall k)⟩
      · rintro ⟨π₂, hall⟩
        obtain ⟨π₁, hrel⟩ := hB.liftPath_back hs π₂
        exact ⟨π₁, fun k => (ih (hrel k)).mpr (hall k)⟩

/-- Bisimilarity form of CTL bisimulation invariance. -/
theorem ctlSat_of_bisimilar {S₁ S₂ AP : Type}
    {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
    {s₁ : S₁} {s₂ : S₂} (h : Bisimilar M₁ M₂ s₁ s₂) (φ : CTLFormula AP) :
    ctlSat M₁ s₁ φ ↔ ctlSat M₂ s₂ φ :=
  let ⟨_, hB, hs⟩ := h
  ctlSat_bisimulation_invariant hB φ hs

/-- Bisimulation invariance extends to all `FullCTL` formulas. -/
theorem fullCtlSat_bisimulation_invariant {S₁ S₂ AP : Type}
    {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
    {s₁ : S₁} {s₂ : S₂} (h : Bisimilar M₁ M₂ s₁ s₂) (φ : FullCTL AP) :
    fullCtlSat M₁ s₁ φ ↔ fullCtlSat M₂ s₂ φ := by
  rw [fullCtlSat_iff_toAdequate, fullCtlSat_iff_toAdequate]
  exact ctlSat_of_bisimilar h φ.toAdequate

/-- The infinite observation trace (sequence of atomic-proposition valuations) of a path `π`. -/
def traceOf {S AP : Type} (M : KripkeStruct S AP) {s : S} (π : KPath M s) :
    Nat → (AP → Bool) :=
  fun k p => M.label (π.atStep k) p

/-- The set of all infinite observation traces generated from state `s` in `M`. -/
def traces {S AP : Type} (M : KripkeStruct S AP) (s : S) : Set (Nat → AP → Bool) :=
  {τ | ∃ π : KPath M s, traceOf M π = τ}

/-- Bisimilar states generate the exact same set of infinite observation traces. -/
theorem traces_eq_of_bisimilar {S₁ S₂ AP : Type}
    {M₁ : KripkeStruct S₁ AP} {M₂ : KripkeStruct S₂ AP}
    {s₁ : S₁} {s₂ : S₂} (h : Bisimilar M₁ M₂ s₁ s₂) :
    traces M₁ s₁ = traces M₂ s₂ := by
  obtain ⟨B, hB, hs⟩ := h
  ext τ
  constructor
  · rintro ⟨π₁, rfl⟩
    obtain ⟨π₂, hrel⟩ := hB.liftPath_forth hs π₁
    refine ⟨π₂, ?_⟩
    funext k p
    exact (hB.atom_eq _ _ (hrel k) p).symm
  · rintro ⟨π₂, rfl⟩
    obtain ⟨π₁, hrel⟩ := hB.liftPath_back hs π₂
    refine ⟨π₁, ?_⟩
    funext k p
    exact hB.atom_eq _ _ (hrel k) p

end PNP.CES86KripkeAndCTLSemanticsCore
