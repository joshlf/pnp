/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK02ATLFixedPointModelCheckCore
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Faithful CTL Embedding, Strict CTL ⊊ ATL Separation, and Concurrent Non-Determinacy

This module establishes the expressiveness and determinacy separation theorems of Alternating-Time
Temporal Logic (`ATL`) from Rajeev Alur, Thomas A. Henzinger, and Orna Kupferman,
*"Alternating-time temporal logic"*, *Journal of the ACM* **49**(5):672–713 (September 2002,
`doi:10.1145/585265.585270`; preliminary version FOCS 1997).

## Main Results

1. **Flagship Theorem 2 — Exact Embedding of `CTL` Inside `ATL` (`ahk02_ctl_embeds_in_atl`):**
   - Defines total/serial Kripke structures (`KripkeStruct`), the underlying Kripke transition
     graph `(cgsToKripke S)` of any `CGS`, full `CTL` syntax (`EX`, `AX`, `EU`, `AU`, `EG`, `AG`), and
     standard path-quantifier `CTL` semantics (`ctlSat`).
   - Proves `⟪∅⟫` = universal path quantifier `A` (`outcomes_empty_coalition`) and `⟪All⟫` =
     existential path quantifier `E` (`exists_univ_strat_unique_outcome`), faithfully embedding every
     `CTL` formula into `ATL` (`ctlSat (cgsToKripke S) q φ ↔ atlSat S q (ctlToATL k φ)`).
2. **Flagship Theorem 3a — Strict `CTL ⊊ ATL` Separation (`ahk02_strict_ctl_subset_atl`):**
   - Constructs two 2-player concurrent game structures `sepCGS₁` and `sepCGS₂` with the **exact
     same underlying Kripke structure** (`(cgsToKripke sepCGS₁) = (cgsToKripke sepCGS₂)`, hence satisfying
     the exact same `CTL` formulas at every state), strictly separated by `⟪{0}⟫○ goal`
     (Player 0 controls the branch in `sepCGS₁`, whereas Player 1 controls it in `sepCGS₂`).
3. **Flagship Theorem 3b — Simultaneous-Move Non-Determinacy Sharpness (`Matching Pennies`):**
   - Proves **Turn-Based Determinacy** (`turnBased_next_determinacy`): in every turn-based `CGS`,
     `⟪A⟫○ φ ∨ ⟪Aᶜ⟫○ (¬ φ)` holds for every coalition `A` and formula `φ`.
   - Constructs the 2-player **Matching Pennies** `CGS` (`matchingPenniesCGS`) and proves
     `¬ (⟪{0}⟫○ match ∨ ⟪{0}ᶜ⟫○ ¬match)`, proving that `matchingPenniesCGS` is neither turn-based
     nor alternatingly bisimilar to any turn-based `CGS` (`ahk02_matching_pennies_nondeterminacy`).
4. **Kernel-Checked `decide` Model-Checking Witnesses:**
   - Verified `decide` traces for `sepCGS₁`/`sepCGS₂`, `matchingPenniesCGS`, and a 4-state,
     2-agent **Train–Gate Controller** (`trainGateCGS`) demonstrating `¬ ⟪∅⟫□ safe`,
     `⟪{controller}⟫□ safe`, `¬ ⟪{train}⟫◇ enter`, `¬ ⟪{controller}⟫◇ enter`, and
     `⟪{train, controller}⟫◇ enter`.

## Prior Art & Attribution

- `CTL` was introduced by Clarke, Emerson, and Sistla (1986).
- The `CTL` embedding into `ATL`, strict `CTL ⊊ ATL` separation, turn-based vs. concurrent
  determinacy contrast, and the Train–Gate controller benchmark are due to Alur, Henzinger, and
  Kupferman (FOCS 1997; JACM 2002, `doi:10.1145/585265.585270`); axiomatic properties of
  concurrent vs. turn-based `ATL` were further analyzed by Goranko and van Drimmelen (2006).
- Prior mechanizations of `CTL` and multi-agent strategic logics exist in Coq, Isabelle/HOL, and
  Lean; here all concrete game witnesses are kernel-verified through `decideATLSat` and transferred
  to full memoryful `atlSat`.
-/

namespace PNP.AHK02CTLVsATLSeparationTheorem

open PNP.AHK02ConcurrentGameStructCore
open PNP.AHK02ATLFixedPointModelCheckCore

/-! ## Section 1: Kripke Structures, Full `CTL`, and Faithful Embedding into `ATL` -/

/-- A serial (total) Kripke structure `(Q, AP, lab, rel)` for branching-time `CTL` semantics. -/
structure KripkeStruct (Q : Type) (AP : Type) where
  -- Atomic proposition valuation at each state.
  lab : Q → AP → Bool
  -- Transition relation between states.
  rel : Q → Q → Prop
  -- Every state has at least one successor.
  serial : ∀ q : Q, ∃ q' : Q, rel q q'

/-- Extracts the underlying Kripke transition graph of a concurrent game structure `S`: state `q`
transitions to `q'` iff some joint move `m` satisfies `S.trans q m = q'`. -/
def cgsToKripke {k : ℕ} {Q AP : Type} (S : CGS k Q AP) : KripkeStruct Q AP where
  lab := S.lab
  rel q q' := ∃ m : JointMove S q, S.trans q m = q'
  serial q := ⟨S.trans q (S.defaultMove q), S.defaultMove q, rfl⟩

/-- An infinite path `ρ : ℕ → Q` in a Kripke structure `K` starting at state `q`. -/
def KripkePath {Q AP : Type} (K : KripkeStruct Q AP) (q : Q) (ρ : ℕ → Q) : Prop :=
  ρ 0 = q ∧ ∀ i : ℕ, K.rel (ρ i) (ρ (i + 1))

/-- Full Computation Tree Logic (`CTL`) syntax with all six standard temporal modalities
(`EX`, `AX`, `EU`, `AU`, `EG`, `AG`). -/
inductive CTLFormula (AP : Type) : Type
  -- Atomic proposition `p`.
  | atom (p : AP)
  -- Logical truth `⊤`.
  | tt
  -- Propositional negation `¬ φ`.
  | not (φ : CTLFormula AP)
  -- Propositional conjunction `φ ∧ ψ`.
  | and (φ ψ : CTLFormula AP)
  -- Existential next `EX φ`.
  | EX (φ : CTLFormula AP)
  -- Universal next `AX φ`.
  | AX (φ : CTLFormula AP)
  -- Existential until `E(φ U ψ)`.
  | EU (φ ψ : CTLFormula AP)
  -- Universal until `A(φ U ψ)`.
  | AU (φ ψ : CTLFormula AP)
  -- Existential always `EG φ`.
  | EG (φ : CTLFormula AP)
  -- Universal always `AG φ`.
  | AG (φ : CTLFormula AP)

/-- Exact branching-time path-quantifier semantics `K, q ⊨ φ` for `CTL`
(Clarke–Emerson–Sistla 1986). -/
def ctlSat {Q AP : Type} (K : KripkeStruct Q AP) : Q → CTLFormula AP → Prop
  | q, .atom p => K.lab q p = true
  | _, .tt => True
  | q, .not φ => ¬ ctlSat K q φ
  | q, .and φ ψ => ctlSat K q φ ∧ ctlSat K q ψ
  | q, .EX φ => ∃ ρ, KripkePath K q ρ ∧ ctlSat K (ρ 1) φ
  | q, .AX φ => ∀ ρ, KripkePath K q ρ → ctlSat K (ρ 1) φ
  | q, .EU φ ψ =>
      ∃ ρ, KripkePath K q ρ ∧ ∃ j : ℕ, ctlSat K (ρ j) ψ ∧ ∀ i < j, ctlSat K (ρ i) φ
  | q, .AU φ ψ =>
      ∀ ρ, KripkePath K q ρ → ∃ j : ℕ, ctlSat K (ρ j) ψ ∧ ∀ i < j, ctlSat K (ρ i) φ
  | q, .EG φ => ∃ ρ, KripkePath K q ρ ∧ ∀ i : ℕ, ctlSat K (ρ i) φ
  | q, .AG φ => ∀ ρ, KripkePath K q ρ → ∀ i : ℕ, ctlSat K (ρ i) φ

/-- Translation from `CTL` to `k`-agent `ATL`: maps universal path quantifiers `A` to the empty
coalition `⟪∅⟫` and existential path quantifiers `E` to the grand coalition `⟪Finset.univ⟫`. -/
def ctlToATL (k : ℕ) {AP : Type} : CTLFormula AP → ATLFormula k AP
  | .atom p => .atom p
  | .tt => .tt
  | .not φ => .not (ctlToATL k φ)
  | .and φ ψ => .and (ctlToATL k φ) (ctlToATL k ψ)
  | .EX φ => .coopNext Finset.univ (ctlToATL k φ)
  | .AX φ => .coopNext ∅ (ctlToATL k φ)
  | .EU φ ψ => .coopUntil Finset.univ (ctlToATL k φ) (ctlToATL k ψ)
  | .AU φ ψ => .coopUntil ∅ (ctlToATL k φ) (ctlToATL k ψ)
  | .EG φ => .coopBox Finset.univ (ctlToATL k φ)
  | .AG φ => .coopBox ∅ (ctlToATL k φ)

/-- For the empty coalition `∅`, the outcomes of ANY strategy `F` are precisely all infinite paths
in the underlying Kripke structure `(cgsToKripke S)`. -/
theorem outcomes_empty_coalition {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (q : Q) (F : Strat S ∅) (ρ : ℕ → Q) :
    ρ ∈ Outcomes S q F ↔ KripkePath (cgsToKripke S) q ρ := by
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun i => ?_⟩
    obtain ⟨m, _, hm⟩ := hstep i
    exact ⟨m, hm.symm⟩
  · rintro ⟨h0, hstep⟩
    refine ⟨h0, fun i => ?_⟩
    obtain ⟨m, hm⟩ := hstep i
    exact ⟨m, extends_empty S (ρ i) (F (pathHistory ρ i)) m, hm.symm⟩

/-- Every outcome of any strategy is a Kripke path in `(cgsToKripke S)`. -/
theorem kripkePath_of_mem_outcomes {k : ℕ} {Q AP : Type} {S : CGS k Q AP}
    {A : Finset (Fin k)} {q : Q} {F : Strat S A} {ρ : ℕ → Q}
    (hρ : ρ ∈ Outcomes S q F) :
    KripkePath (cgsToKripke S) q ρ := by
  refine ⟨hρ.1, fun i => ?_⟩
  obtain ⟨m, _, hm⟩ := hρ.2 i
  exact ⟨m, hm.symm⟩

/-- Given any Kripke path `ρ` in `(cgsToKripke S)` starting from `q`, there exists a memoryful grand-
coalition strategy `F : Strat S Finset.univ` whose outcome set is the singleton `{ρ}`. -/
theorem exists_univ_strat_unique_outcome {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    {q : Q} {ρ : ℕ → Q} (hρ : KripkePath (cgsToKripke S) q ρ) :
    ∃ F : Strat S Finset.univ, Outcomes S q F = {ρ} := by
  classical
  let witness : (i : ℕ) → JointMove S (ρ i) := fun i => Classical.choose (hρ.2 i)
  have hwitness : ∀ i : ℕ, S.trans (ρ i) (witness i) = ρ (i + 1) :=
    fun i => Classical.choose_spec (hρ.2 i)
  let F : Strat S Finset.univ := fun h =>
    if heq : h.2 = ρ h.1.length then
      heq ▸ restrictMove Finset.univ (witness h.1.length)
    else
      S.defaultCoalMove Finset.univ h.2
  have hstep_eq : ∀ (h : History Q) (i : ℕ) (m : JointMove S h.2),
      h.1.length = i → h.2 = ρ i →
      Extends S Finset.univ h.2 (F h) m → S.trans h.2 m = ρ (i + 1) := by
    intro ⟨past, cur⟩ i m hlen hcur hm
    simp only at hlen hcur
    subst hcur
    subst hlen
    have heq_m : m = witness past.length := by
      funext a
      have h1 := hm a (Finset.mem_univ a)
      simpa [F, restrictMove] using h1
    rw [heq_m]
    exact hwitness past.length
  refine ⟨F, Set.ext fun ρ' => ?_⟩
  constructor
  · intro hρ'
    change ρ' = ρ
    funext i
    induction i with
    | zero => exact hρ'.1.trans hρ.1.symm
    | succ i ih =>
        obtain ⟨m, hm, hstep⟩ := hρ'.2 i
        rw [hstep]
        exact hstep_eq (pathHistory ρ' i) i m (pathHistory_fst_length ρ' i) ih hm
  · intro heq
    rw [Set.mem_singleton_iff] at heq
    rw [heq]
    refine ⟨hρ.1, fun i => ?_⟩
    refine ⟨witness i, ?_, (hwitness i).symm⟩
    have hmem_i : ∀ (past : List Q), past.length = i →
        Extends S Finset.univ (ρ i) (F (past, ρ i)) (witness i) := by
      intro past hlen
      subst hlen
      intro a _
      simp [F, restrictMove]
    exact hmem_i (pathPast ρ i) (pathPast_length ρ i)

/-- **Empty coalition = universal path quantifier (`A`)** for any path property `P`. -/
theorem empty_coalition_iff_forall_paths {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (q : Q) (P : (ℕ → Q) → Prop) :
    (∃ F : Strat S ∅, ∀ ρ ∈ Outcomes S q F, P ρ) ↔
      (∀ ρ, KripkePath (cgsToKripke S) q ρ → P ρ) := by
  constructor
  · rintro ⟨F, hF⟩ ρ hρ
    exact hF ρ ((outcomes_empty_coalition S q F ρ).mpr hρ)
  · intro h
    refine ⟨fun h' => S.defaultCoalMove ∅ h'.2, fun ρ hρ => ?_⟩
    exact h ρ ((outcomes_empty_coalition S q _ ρ).mp hρ)

/-- **Grand coalition = existential path quantifier (`E`)** for any path property `P`. -/
theorem univ_coalition_iff_exists_path {k : ℕ} {Q AP : Type} (S : CGS k Q AP)
    (q : Q) (P : (ℕ → Q) → Prop) :
    (∃ F : Strat S Finset.univ, ∀ ρ ∈ Outcomes S q F, P ρ) ↔
      (∃ ρ, KripkePath (cgsToKripke S) q ρ ∧ P ρ) := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨ρ, hρ⟩ := outcomes_nonempty S q F
    exact ⟨ρ, kripkePath_of_mem_outcomes hρ, hF ρ hρ⟩
  · rintro ⟨ρ, hρ, hP⟩
    obtain ⟨F, hF⟩ := exists_univ_strat_unique_outcome S hρ
    refine ⟨F, fun ρ' hρ' => ?_⟩
    rw [hF, Set.mem_singleton_iff] at hρ'
    rwa [hρ']

/-- **Flagship Theorem 2 (Alur–Henzinger–Kupferman 2002 — Exact Embedding of `CTL` Inside `ATL`):**
Over every concurrent game structure `S`, translating `A` to `⟪∅⟫` and `E` to `⟪Finset.univ⟫`
faithfully embeds all of `CTL` (`EX`, `AX`, `EU`, `AU`, `EG`, `AG`) into `ATL`. -/
theorem ahk02_ctl_embeds_in_atl {k : ℕ} {Q AP : Type} (S : CGS k Q AP) :
    ∀ (φ : CTLFormula AP) (q : Q),
      ctlSat (cgsToKripke S) q φ ↔ atlSat S q (ctlToATL k φ)
  | .atom p, q => Iff.rfl
  | .tt, _ => Iff.rfl
  | .not φ, q => by
      simp only [ctlSat, ctlToATL, atlSat, ahk02_ctl_embeds_in_atl S φ q]
  | .and φ ψ, q => by
      simp only [ctlSat, ctlToATL, atlSat, ahk02_ctl_embeds_in_atl S φ q,
        ahk02_ctl_embeds_in_atl S ψ q]
  | .EX φ, q => by
      simp only [ctlSat, ctlToATL, atlSat]
      rw [univ_coalition_iff_exists_path]
      refine exists_congr fun ρ => and_congr_right fun _ => ?_
      exact ahk02_ctl_embeds_in_atl S φ (ρ 1)
  | .AX φ, q => by
      simp only [ctlSat, ctlToATL, atlSat]
      rw [empty_coalition_iff_forall_paths]
      refine forall_congr' fun ρ => imp_congr_right fun _ => ?_
      exact ahk02_ctl_embeds_in_atl S φ (ρ 1)
  | .EU φ ψ, q => by
      simp only [ctlSat, ctlToATL, atlSat]
      rw [univ_coalition_iff_exists_path]
      refine exists_congr fun ρ => and_congr_right fun _ => ?_
      refine exists_congr fun j => and_congr (ahk02_ctl_embeds_in_atl S ψ (ρ j)) ?_
      exact forall_congr' fun i => imp_congr_right fun _ => ahk02_ctl_embeds_in_atl S φ (ρ i)
  | .AU φ ψ, q => by
      simp only [ctlSat, ctlToATL, atlSat]
      rw [empty_coalition_iff_forall_paths]
      refine forall_congr' fun ρ => imp_congr_right fun _ => ?_
      refine exists_congr fun j => and_congr (ahk02_ctl_embeds_in_atl S ψ (ρ j)) ?_
      exact forall_congr' fun i => imp_congr_right fun _ => ahk02_ctl_embeds_in_atl S φ (ρ i)
  | .EG φ, q => by
      simp only [ctlSat, ctlToATL, atlSat]
      rw [univ_coalition_iff_exists_path]
      refine exists_congr fun ρ => and_congr_right fun _ => ?_
      exact forall_congr' fun i => ahk02_ctl_embeds_in_atl S φ (ρ i)
  | .AG φ, q => by
      simp only [ctlSat, ctlToATL, atlSat]
      rw [empty_coalition_iff_forall_paths]
      refine forall_congr' fun ρ => imp_congr_right fun _ => ?_
      exact forall_congr' fun i => ahk02_ctl_embeds_in_atl S φ (ρ i)

/-! ## Section 2: Strict `CTL ⊊ ATL` Separation -/

/-- Three-state space for the `CTL ⊊ ATL` strict expressiveness separation witness. -/
inductive SepState : Type
  -- Initial branching state.
  | init
  -- Target goal state satisfying atomic proposition `()`.
  | goal
  -- Non-goal sink state.
  | miss
  deriving DecidableEq, Repr

/-- Computable `Fintype` instance for `SepState`. -/
instance : Fintype SepState where
  elems := {.init, .goal, .miss}
  complete := fun x => by cases x <;> simp

/-- First separating 2-player `CGS`: at `init`, Player 0 chooses between `goal` and `miss` while
Player 1 is idle. -/
def sepCGS₁ : CGS 2 SepState Unit where
  lab q _ := q == .goal
  moves a q :=
    match q, a.val with
    | .init, 0 => 2
    | _, _ => 1
  moves_pos a q := by
    rcases a with ⟨n, hn⟩
    cases q <;> cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n =>
        cases n with
        | zero => exact Nat.zero_lt_succ _
        | succ _ => omega
  trans q m :=
    match q with
    | .init => if (m ⟨0, by decide⟩).val = 0 then .goal else .miss
    | .goal => .goal
    | .miss => .miss

/-- Second separating 2-player `CGS`: at `init`, Player 1 chooses between `goal` and `miss` while
Player 0 is idle (identical underlying Kripke graph to `sepCGS₁`). -/
def sepCGS₂ : CGS 2 SepState Unit where
  lab q _ := q == .goal
  moves a q :=
    match q, a.val with
    | .init, 1 => 2
    | _, _ => 1
  moves_pos a q := by
    rcases a with ⟨n, hn⟩
    cases q <;> cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n =>
        cases n with
        | zero => exact Nat.zero_lt_succ _
        | succ _ => omega
  trans q m :=
    match q with
    | .init => if (m ⟨1, by decide⟩).val = 0 then .goal else .miss
    | .goal => .goal
    | .miss => .miss

/-- The separating `ATL` formula `⟪{0}⟫○ goal`. -/
def sepFormula : ATLFormula 2 Unit :=
  .coopNext {⟨0, by decide⟩} (.atom ())

/-- `sepCGS₁` and `sepCGS₂` have the exact same underlying Kripke transition graph. -/
theorem sepCGS_same_kripke : (cgsToKripke sepCGS₁) = (cgsToKripke sepCGS₂) := by
  have hrel : (cgsToKripke sepCGS₁).rel = (cgsToKripke sepCGS₂).rel := by
    funext q q'
    apply propext
    cases q with
    | init =>
        constructor
        · rintro ⟨m, hm⟩
          let m' : JointMove sepCGS₂ .init := fun a =>
            if h0 : a.val = 0 then
              ⟨0, by simp [sepCGS₂, h0]⟩
            else
              have h1 : a.val = 1 := by omega
              ⟨if (m ⟨0, by decide⟩).val = 0 then 0 else 1, by
                split_ifs <;> simp [sepCGS₂, h1]⟩
          refine ⟨m', ?_⟩
          rw [← hm]
          change (if (m' ⟨1, by decide⟩).val = 0 then SepState.goal else .miss) =
            (if (m ⟨0, by decide⟩).val = 0 then .goal else .miss)
          simp [m']
        · rintro ⟨m, hm⟩
          let m' : JointMove sepCGS₁ .init := fun a =>
            if h0 : a.val = 0 then
              ⟨if (m ⟨1, by decide⟩).val = 0 then 0 else 1, by
                split_ifs <;> simp [sepCGS₁, h0]⟩
            else
              have h1 : a.val = 1 := by omega
              ⟨0, by simp [sepCGS₁, h1]⟩
          refine ⟨m', ?_⟩
          rw [← hm]
          change (if (m' ⟨0, by decide⟩).val = 0 then SepState.goal else .miss) =
            (if (m ⟨1, by decide⟩).val = 0 then .goal else .miss)
          simp [m']
    | goal =>
        constructor
        · rintro ⟨_, hm⟩; exact ⟨sepCGS₂.defaultMove .goal, hm⟩
        · rintro ⟨_, hm⟩; exact ⟨sepCGS₁.defaultMove .goal, hm⟩
    | miss =>
        constructor
        · rintro ⟨_, hm⟩; exact ⟨sepCGS₂.defaultMove .miss, hm⟩
        · rintro ⟨_, hm⟩; exact ⟨sepCGS₁.defaultMove .miss, hm⟩
  unfold cgsToKripke
  simp only [KripkeStruct.mk.injEq]
  exact ⟨rfl, hrel⟩

/-- `sepCGS₁` and `sepCGS₂` satisfy the exact same `CTL` formulas at every state. -/
theorem sepCGS_ctl_indistinguishable (q : SepState) (φ : CTLFormula Unit) :
    ctlSat (cgsToKripke sepCGS₁) q φ ↔ ctlSat (cgsToKripke sepCGS₂) q φ := by
  rw [sepCGS_same_kripke]

/-- Kernel-checked `decide` witness: `sepCGS₁, init ⊨ ⟪{0}⟫○ goal`. -/
theorem sepCGS₁_decide_goal : decideATLSat sepCGS₁ .init sepFormula = true := by
  decide

/-- Kernel-checked `decide` witness: `sepCGS₂, init ⊭ ⟪{0}⟫○ goal`. -/
theorem sepCGS₂_decide_goal : decideATLSat sepCGS₂ .init sepFormula = false := by
  decide

/-- **Flagship Theorem 3a (Strict `CTL ⊊ ATL` Separation):**
`sepCGS₁` and `sepCGS₂` share the exact same Kripke transition graph (and hence agree on every
`CTL` formula), yet `⟪{0}⟫○ goal` holds at `sepCGS₁.init` and fails at `sepCGS₂.init`. Hence no
`CTL` formula is equivalent to `⟪{0}⟫○ goal` over 2-player concurrent game structures. -/
theorem ahk02_strict_ctl_subset_atl :
    (cgsToKripke sepCGS₁) = (cgsToKripke sepCGS₂) ∧
    (∀ (q : SepState) (φ : CTLFormula Unit),
      ctlSat (cgsToKripke sepCGS₁) q φ ↔ ctlSat (cgsToKripke sepCGS₂) q φ) ∧
    atlSat sepCGS₁ .init sepFormula ∧
    ¬ atlSat sepCGS₂ .init sepFormula ∧
    ¬ ∃ ψ : CTLFormula Unit,
        ∀ (S : CGS 2 SepState Unit) (q : SepState),
          ctlSat (cgsToKripke S) q ψ ↔ atlSat S q sepFormula := by
  have h1 : atlSat sepCGS₁ .init sepFormula :=
    (decideATLSat_iff_atlSat sepCGS₁ .init sepFormula).mp sepCGS₁_decide_goal
  have h2 : ¬ atlSat sepCGS₂ .init sepFormula := by
    intro hsat
    have ht := (decideATLSat_iff_atlSat sepCGS₂ .init sepFormula).mpr hsat
    rw [sepCGS₂_decide_goal] at ht
    cases ht
  refine ⟨sepCGS_same_kripke, sepCGS_ctl_indistinguishable, h1, h2, ?_⟩
  rintro ⟨ψ, hψ⟩
  have hctl1 : ctlSat (cgsToKripke sepCGS₁) .init ψ := (hψ sepCGS₁ .init).mpr h1
  have hctl2 : ctlSat (cgsToKripke sepCGS₂) .init ψ :=
    (sepCGS_ctl_indistinguishable .init ψ).mp hctl1
  exact h2 ((hψ sepCGS₂ .init).mp hctl2)

/-! ## Section 3: Turn-Based Determinacy vs. Concurrent Matching-Pennies Non-Determinacy -/

/-- A `CGS` is **turn-based** (AHK 2002, Section 2) when at every state `q` at most one agent
`owner` has more than one available move (`∀ a ≠ owner, S.moves a q = 1`). -/
def IsTurnBased {k : ℕ} {Q AP : Type} (S : CGS k Q AP) : Prop :=
  ∀ q : Q, ∃ owner : Fin k, ∀ a : Fin k, a ≠ owner → S.moves a q = 1

/-- Helper: in a turn-based `CGS`, if the state owner belongs to coalition `A`, then any two joint
moves agreeing on `A` are identical. -/
private theorem eq_of_extends_turnBased_owner {k : ℕ} {Q AP : Type} {S : CGS k Q AP}
    {q : Q} {owner : Fin k} (hown : ∀ a : Fin k, a ≠ owner → S.moves a q = 1)
    {A : Finset (Fin k)} (hmem : owner ∈ A) {mA : CoalMove S A q}
    {m₁ m₂ : JointMove S q} (h₁ : Extends S A q mA m₁) (h₂ : Extends S A q mA m₂) :
    m₁ = m₂ := by
  funext a
  by_cases ha : a ∈ A
  · rw [h₁ a ha, h₂ a ha]
  · have hne : a ≠ owner := fun heq => ha (heq ▸ hmem)
    have hcard : S.moves a q = 1 := hown a hne
    apply Fin.ext
    have hlt1 : (m₁ a).val < 1 := hcard ▸ (m₁ a).isLt
    have hlt2 : (m₂ a).val < 1 := hcard ▸ (m₂ a).isLt
    omega

/-- **Turn-Based `Pre`-Determinacy:** In every turn-based `CGS`, for every coalition `A`, state
set `X`, and state `q`, either `A` can enforce `X` or the opposing coalition `Aᶜ` can enforce
`Xᶜ`. -/
theorem turnBased_pre_determinacy {k : ℕ} {Q AP : Type} {S : CGS k Q AP}
    (htb : IsTurnBased S) (A : Finset (Fin k)) (X : Set Q) (q : Q) :
    q ∈ Pre S A X ∨ q ∈ Pre S Aᶜ Xᶜ := by
  obtain ⟨owner, hown⟩ := htb q
  by_cases hmem : owner ∈ A
  · by_cases hex : ∃ m₀ : JointMove S q, S.trans q m₀ ∈ X
    · obtain ⟨m₀, hm₀⟩ := hex
      left
      refine ⟨restrictMove A m₀, fun m hm => ?_⟩
      have heq := eq_of_extends_turnBased_owner hown hmem hm (fun _ _ => rfl)
      rwa [heq]
    · right
      push Not at hex
      exact ⟨S.defaultCoalMove Aᶜ q, fun m _ => hex m⟩
  · have hmemC : owner ∈ Aᶜ := Finset.mem_compl.mpr hmem
    by_cases hex : ∃ m₀ : JointMove S q, S.trans q m₀ ∉ X
    · obtain ⟨m₀, hm₀⟩ := hex
      right
      refine ⟨restrictMove Aᶜ m₀, fun m hm => ?_⟩
      have heq := eq_of_extends_turnBased_owner hown hmemC hm (fun _ _ => rfl)
      rwa [heq]
    · left
      push Not at hex
      exact ⟨S.defaultCoalMove A q, fun m _ => hex m⟩

/-- **Turn-Based Next-Step Determinacy:** In every turn-based `CGS`, every coalition/anti-coalition
pair is determined on next-step `ATL` objectives: `⟪A⟫○ φ ∨ ⟪Aᶜ⟫○ (¬ φ)`. -/
theorem turnBased_next_determinacy {k : ℕ} {Q AP : Type} {S : CGS k Q AP}
    (htb : IsTurnBased S) (A : Finset (Fin k)) (φ : ATLFormula k AP) (q : Q) :
    atlSat S q (.coopNext A φ) ∨ atlSat S q (.coopNext Aᶜ (.not φ)) := by
  rw [atlSat_coopNext_iff_pre, atlSat_coopNext_iff_pre]
  have hcomp : atlSem S (.not φ) = (atlSem S φ)ᶜ := rfl
  rw [hcomp]
  exact turnBased_pre_determinacy htb A (atlSem S φ) q

/-- Three-state space for the 2-player simultaneous-move Matching Pennies game. -/
inductive PenniesState : Type
  -- Simultaneous coin-choice state.
  | start
  -- Both players chose the same side (Player 0 wins).
  | matched
  -- Players chose opposite sides (Player 1 wins).
  | mismatched
  deriving DecidableEq, Repr

/-- Computable `Fintype` instance for `PenniesState`. -/
instance : Fintype PenniesState where
  elems := {.start, .matched, .mismatched}
  complete := fun x => by cases x <;> simp

/-- The 2-player simultaneous-move **Matching Pennies** `CGS`: at `start`, both players choose
simultaneously from `{0, 1}`; matching coins transition to `matched` (proposition `()` true), while
mismatching coins transition to `mismatched` (proposition `()` false). -/
def matchingPenniesCGS : CGS 2 PenniesState Unit where
  lab q _ := q == .matched
  moves _ q :=
    match q with
    | .start => 2
    | .matched => 1
    | .mismatched => 1
  moves_pos _ q := by cases q <;> decide
  trans q m :=
    match q with
    | .start =>
        if (m ⟨0, by decide⟩).val = (m ⟨1, by decide⟩).val then .matched else .mismatched
    | .matched => .matched
    | .mismatched => .mismatched

/-- Player 0's objective `⟪{0}⟫○ match` in Matching Pennies. -/
def penniesP0Win : ATLFormula 2 Unit :=
  .coopNext {⟨0, by decide⟩} (.atom ())

/-- Player 1's complementary objective `⟪{0}ᶜ⟫○ (¬ match)` in Matching Pennies. -/
def penniesP1Win : ATLFormula 2 Unit :=
  .coopNext ({⟨0, by decide⟩}ᶜ) (.not (.atom ()))

/-- Kernel-checked `decide` witness: Player 0 cannot enforce `match` in Matching Pennies. -/
theorem matchingPennies_decide_p0 :
    decideATLSat matchingPenniesCGS .start penniesP0Win = false := by
  decide

/-- Kernel-checked `decide` witness: Player 1 cannot enforce `¬ match` in Matching Pennies. -/
theorem matchingPennies_decide_p1 :
    decideATLSat matchingPenniesCGS .start penniesP1Win = false := by
  decide

/-- **Flagship Theorem 3b (Simultaneous-Move Non-Determinacy Sharpness — Matching Pennies):**
In `matchingPenniesCGS`, neither Player 0 can enforce `match` nor can Player 1 (`{0}ᶜ`) enforce
`¬ match`. Consequently, `matchingPenniesCGS` is neither turn-based nor alternatingly bisimilar to
any turn-based concurrent game structure, strictly separating concurrent `ATL` from turn-based
`ATL`. -/
theorem ahk02_matching_pennies_nondeterminacy :
    ¬ (atlSat matchingPenniesCGS .start penniesP0Win ∨
       atlSat matchingPenniesCGS .start penniesP1Win) ∧
    ¬ IsTurnBased matchingPenniesCGS ∧
    ∀ {Q' : Type} (T : CGS 2 Q' Unit) (R : PenniesState → Q' → Prop) (q' : Q'),
      IsTurnBased T → IsAltBisim matchingPenniesCGS T R → ¬ R .start q' := by
  have hp0 : ¬ atlSat matchingPenniesCGS .start penniesP0Win := by
    intro h
    have ht := (decideATLSat_iff_atlSat matchingPenniesCGS .start penniesP0Win).mpr h
    rw [matchingPennies_decide_p0] at ht
    cases ht
  have hp1 : ¬ atlSat matchingPenniesCGS .start penniesP1Win := by
    intro h
    have ht := (decideATLSat_iff_atlSat matchingPenniesCGS .start penniesP1Win).mpr h
    rw [matchingPennies_decide_p1] at ht
    cases ht
  have hnot_det : ¬ (atlSat matchingPenniesCGS .start penniesP0Win ∨
      atlSat matchingPenniesCGS .start penniesP1Win) := by
    rintro (h | h)
    · exact hp0 h
    · exact hp1 h
  refine ⟨hnot_det, ?_, ?_⟩
  · intro htb
    exact hnot_det (turnBased_next_determinacy htb ({(⟨0, by decide⟩ : Fin 2)} : Finset (Fin 2))
      (.atom ()) .start)
  · intro Q' T R q' htb hbisim hrel
    have hT := turnBased_next_determinacy htb ({(⟨0, by decide⟩ : Fin 2)} : Finset (Fin 2))
      (.atom ()) q'
    rcases hT with h0 | h1
    · exact hp0 ((altBisim_atl_invariance hbisim penniesP0Win hrel).mpr h0)
    · exact hp1 ((altBisim_atl_invariance hbisim penniesP1Win hrel).mpr h1)

/-! ## Section 4: 2-Agent Train–Gate Controller Concrete `decide` Model-Checking Traces -/

/-- Four states of the 2-agent Train–Gate Controller benchmark (AHK 2002, Section 2). -/
inductive TrainGateState : Type
  -- Train is away from the tunnel.
  | away
  -- Train is waiting at the gate to enter the tunnel.
  | waiting
  -- Train is safely inside the tunnel.
  | inTunnel
  -- Hazardous gate malfunction / crash state.
  | crash
  deriving DecidableEq, Repr

/-- Computable `Fintype` instance for `TrainGateState`. -/
instance : Fintype TrainGateState where
  elems := {.away, .waiting, .inTunnel, .crash}
  complete := fun x => by cases x <;> simp

/-- Atomic propositions for the Train–Gate Controller. -/
inductive TrainGateProp : Type
  -- Safety proposition: the system is not in the `crash` state.
  | safe
  -- Entry proposition: the train is inside the tunnel.
  | enter
  deriving DecidableEq, Repr

/-- Agent `0`: the Train. -/
def trainAgent : Fin 2 := ⟨0, by decide⟩

/-- Agent `1`: the Gate Controller. -/
def ctrlAgent : Fin 2 := ⟨1, by decide⟩

/-- 2-agent Train–Gate Controller `CGS`:
- At `away`, the train chooses `0 = stay` or `1 = approach` (moving to `waiting`).
- At `waiting`, the train chooses `0 = wait` or `1 = requestEnter`, while simultaneously the
  controller chooses `0 = keepClosed`, `1 = grantAccess`, or `2 = failGate` (moving to `crash`).
- At `inTunnel`, the train chooses `0 = stay` or `1 = exit` (returning to `away`).
- `crash` is an absorbing fault sink. -/
def trainGateCGS : CGS 2 TrainGateState TrainGateProp where
  lab q p :=
    match p with
    | .safe => q != .crash
    | .enter => q == .inTunnel
  moves a q :=
    match q, a.val with
    | .away, 0 => 2
    | .away, 1 => 1
    | .waiting, 0 => 2
    | .waiting, 1 => 3
    | .inTunnel, 0 => 2
    | .inTunnel, 1 => 1
    | _, _ => 1
  moves_pos a q := by
    rcases a with ⟨n, hn⟩
    cases q <;> cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n =>
        cases n with
        | zero => exact Nat.zero_lt_succ _
        | succ _ => omega
  trans q m :=
    match q with
    | .away =>
        if (m trainAgent).val = 0 then .away else .waiting
    | .waiting =>
        if (m ctrlAgent).val = 2 then .crash
        else if (m trainAgent).val = 0 then .waiting
        else if (m ctrlAgent).val = 0 then .away
        else .inTunnel
    | .inTunnel =>
        if (m trainAgent).val = 0 then .inTunnel else .away
    | .crash => .crash

/-- `decide` trace: safety is NOT automatic without the controller (`¬ ⟪∅⟫□ safe`). -/
theorem trainGate_decide_not_ag_safe :
    decideATLSat trainGateCGS .away (.coopBox ∅ (.atom .safe)) = false := by
  decide

/-- `decide` trace: the controller alone enforces global safety (`⟪{controller}⟫□ safe`). -/
theorem trainGate_decide_ctrl_box_safe :
    decideATLSat trainGateCGS .away (.coopBox {ctrlAgent} (.atom .safe)) = true := by
  decide

/-- `decide` trace: the train alone cannot force tunnel entry (`¬ ⟪{train}⟫◇ enter`). -/
theorem trainGate_decide_train_not_enter :
    decideATLSat trainGateCGS .away (.coopEventually {trainAgent} (.atom .enter)) = false := by
  decide

/-- `decide` trace: the controller alone cannot force tunnel entry (`¬ ⟪{controller}⟫◇ enter`). -/
theorem trainGate_decide_ctrl_not_enter :
    decideATLSat trainGateCGS .away (.coopEventually {ctrlAgent} (.atom .enter)) = false := by
  decide

/-- `decide` trace: train and controller cooperating together force tunnel entry
(`⟪{train, controller}⟫◇ enter`). -/
theorem trainGate_decide_joint_enter :
    decideATLSat trainGateCGS .away
      (.coopEventually {trainAgent, ctrlAgent} (.atom .enter)) = true := by
  decide

/-- **Train–Gate Controller Semantic Verification Suite:**
Transfers all five kernel-verified `decideATLSat` traces to exact memoryful `ATL` strategy
semantics `atlSat`. -/
theorem trainGate_controller_verified_suite :
    ¬ atlSat trainGateCGS .away (.coopBox ∅ (.atom .safe)) ∧
    atlSat trainGateCGS .away (.coopBox {ctrlAgent} (.atom .safe)) ∧
    ¬ atlSat trainGateCGS .away (.coopEventually {trainAgent} (.atom .enter)) ∧
    ¬ atlSat trainGateCGS .away (.coopEventually {ctrlAgent} (.atom .enter)) ∧
    atlSat trainGateCGS .away (.coopEventually {trainAgent, ctrlAgent} (.atom .enter)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have ht := (decideATLSat_iff_atlSat trainGateCGS .away _).mpr h
    rw [trainGate_decide_not_ag_safe] at ht; cases ht
  · exact (decideATLSat_iff_atlSat trainGateCGS .away _).mp trainGate_decide_ctrl_box_safe
  · intro h
    have ht := (decideATLSat_iff_atlSat trainGateCGS .away _).mpr h
    rw [trainGate_decide_train_not_enter] at ht; cases ht
  · intro h
    have ht := (decideATLSat_iff_atlSat trainGateCGS .away _).mpr h
    rw [trainGate_decide_ctrl_not_enter] at ht; cases ht
  · exact (decideATLSat_iff_atlSat trainGateCGS .away _).mp trainGate_decide_joint_enter

end PNP.AHK02CTLVsATLSeparationTheorem
