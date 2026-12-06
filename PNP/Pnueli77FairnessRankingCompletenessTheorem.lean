/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pnueli77InvarianceAndEventualityCore

/-!
# Fairness Hierarchy Separation, Peterson Mutual Exclusion, and Semaphore Contention

This module proves **Flagship Theorem 3** of the formalization of Amir Pnueli, *"The temporal
logic of programs"*, *18th Annual IEEE Symposium on Foundations of Computer Science (FOCS 1977)*,
pp. 46–57 (October 1977), `doi:10.1109/sfcs.1977.32`: the strict 3-tier separation of **unfair
runs**, **weakly fair (just) runs**, and **strongly fair (compassionate) runs** via concrete
concurrent mutual-exclusion protocols verified with Pnueli's `INV`, `WELL`, and compassion rules.

## Contents

1. **Peterson's 2-Process Mutual Exclusion FTS (`petersonFTS`):**
   - Full 128-state, 8-transition model (`PetPC`, `PetState`, `PetTrans`, `petStepFn`) with
     explicit inductive invariant `petInv` and explicit 6-level `WELL` ranking function
     `petRank : PetState → ℕ` paired with `petHelpful : ℕ → PetTrans`.
   - Kernel-verified finite-state checks (`by decide`) over all 128 states and 8 transitions
     (`petInv_consecution_decide`, `petInv_mutex_decide`, `petWell_premises_decide`).
   - **Mutual Exclusion Safety (`peterson_mutex_safety`):** `□ ¬(crit₁ ∧ crit₂)` holds on ALL
     runs (even unfair runs), proved via `pnueli77_inv_sound`.
   - **Starvation Under No Fairness (`peterson_unfair_starvation`):** explicit unfair trace
     `petStarveTrace` (with kernel-verified step witnesses) where process 1 waits forever while
     process 2 remains in its critical section.
   - **Wait-Free Liveness Under Justice (`peterson_just_liveness`):** every weakly fair
     (`JustRun`) computation satisfies `□(try₁ → ◇crit₁)`, proved via `pnueli77_well_sound` and
     the explicit 6-level ranking function `petRank`.
2. **2-Process Binary Semaphore Contention FTS (`semaphoreFTS`):**
   - Concrete 8-state, 4-transition model (`SemPC`, `SemState`, `SemTrans`, `semStepFn`) where
     both processes contend for a single binary semaphore, with all transitions in `Justice` and
     the acquire transitions in `Compassion`.
   - Kernel-verified finite-state safety checks (`semInv_consecution_decide`,
     `semInv_mutex_decide`) giving `semaphore_mutex_safety` via `pnueli77_inv_sound`.
   - **Justice Counterexample (`semaphore_justice_insufficient`):** explicit alternating 2-cycle
     `semJustStarveTrace` where process 2 repeatedly acquires and releases the semaphore so
     process 1's acquire transition is enabled infinitely often (every even step) but never
     continuously enabled — hence `JustRun` holds while `□(try₁ → ◇crit₁)` fails.
   - **Compassion Liveness (`semaphore_compassion_liveness`):** every strongly fair (`FairRun`)
     computation satisfies `□(try₁ → ◇crit₁)`, proved via `pnueli77_compassion_sound`.
3. **Flagship Theorem 3 (`pnueli77_justice_strictly_weaker_than_compassion` and
   `pnueli77_fairness_hierarchy_strict`):**
   Packages the universal inclusion `FairRun ⊆ JustRun ⊆ Run` together with both strict
   separations (`Run ⊋ JustRun` via `petersonFTS`, `JustRun ⊋ FairRun` via `semaphoreFTS`).

## Prior-Art Context

Peterson's mutual-exclusion protocol, semaphore contention, and the weak-fairness (justice)
versus strong-fairness (compassion) hierarchy are foundational examples in Pnueli (1977 FOCS,
`doi:10.1109/sfcs.1977.32`; 1981 TCS), Manna and Pnueli (1992/1995, *Temporal Verification of
Reactive Systems*), and Lamport's TLA+ (1994), and have been benchmarked in prior Isabelle/HOL,
Coq, and Lean verification suites.
-/

namespace PNP.Pnueli77FairnessRankingCompletenessTheorem

open PNP.Pnueli77TransitionSystemCore
open PNP.Pnueli77InvarianceAndEventualityCore

/-! ## Section 1: Peterson's 2-Process Mutual Exclusion FTS -/

/-- Program counter for each process in Peterson's 2-process mutual exclusion algorithm. -/
inductive PetPC : Type where
  -- Non-critical section: may set own flag and enter `setTurn`.
  | idle
  -- Has raised own flag; next sets `turn` to the other process.
  | setTurn
  -- Awaiting either the other process's flag to drop or `turn` to favor self.
  | wait
  -- Critical section: next drops own flag and returns to `idle`.
  | crit
  deriving DecidableEq, Repr

/-- Complete list of the 4 Peterson program-counter locations. -/
def allPetPC : List PetPC := [.idle, .setTurn, .wait, .crit]

/-- Every `PetPC` belongs to `allPetPC`. -/
theorem mem_allPetPC (p : PetPC) : p ∈ allPetPC := by
  cases p <;> simp [allPetPC]

/-- Global state of Peterson's 2-process mutual exclusion algorithm (`128` reachable/unreachable
states in total). -/
structure PetState : Type where
  -- Program counter of process 1.
  pc1 : PetPC
  -- Program counter of process 2.
  pc2 : PetPC
  -- Interest flag of process 1.
  flag1 : Bool
  -- Interest flag of process 2.
  flag2 : Bool
  -- Tie-breaking turn variable (`false` favors process 1, `true` favors process 2).
  turn : Bool
  deriving DecidableEq, Repr

/-- Exhaustive enumeration of all 128 states in `PetState`. -/
def allPetStates : List PetState :=
  allPetPC.flatMap fun pc1 =>
  allPetPC.flatMap fun pc2 =>
  [false, true].flatMap fun f1 =>
  [false, true].flatMap fun f2 =>
  [false, true].map fun t =>
    ⟨pc1, pc2, f1, f2, t⟩

/-- Every `PetState` appears in `allPetStates`. -/
theorem mem_allPetStates (s : PetState) : s ∈ allPetStates := by
  rcases s with ⟨pc1, pc2, f1, f2, t⟩
  simp only [allPetStates, List.mem_flatMap, List.mem_map]
  exact ⟨pc1, mem_allPetPC pc1, pc2, mem_allPetPC pc2,
    f1, by cases f1 <;> simp, f2, by cases f2 <;> simp, t, by cases t <;> simp, rfl⟩

/-- Atomic transitions of Peterson's 2-process mutual exclusion algorithm. -/
inductive PetTrans : Type where
  -- Process 1 leaves idle: `pc1 := setTurn`, `flag1 := true`.
  | p1Enter
  -- Process 1 yields turn: `pc1 := wait`, `turn := true`.
  | p1SetTurn
  -- Process 1 enters critical section when `flag2 = false ∨ turn = false`.
  | p1ToCrit
  -- Process 1 exits critical section: `pc1 := idle`, `flag1 := false`.
  | p1Exit
  -- Process 2 leaves idle: `pc2 := setTurn`, `flag2 := true`.
  | p2Enter
  -- Process 2 yields turn: `pc2 := wait`, `turn := false`.
  | p2SetTurn
  -- Process 2 enters critical section when `flag1 = false ∨ turn = true`.
  | p2ToCrit
  -- Process 2 exits critical section: `pc2 := idle`, `flag2 := false`.
  | p2Exit
  deriving DecidableEq, Repr

/-- Exhaustive list of all 8 atomic transitions of `petersonFTS`. -/
def allPetTrans : List PetTrans :=
  [.p1Enter, .p1SetTurn, .p1ToCrit, .p1Exit, .p2Enter, .p2SetTurn, .p2ToCrit, .p2Exit]

/-- Every `PetTrans` appears in `allPetTrans`. -/
theorem mem_allPetTrans (τ : PetTrans) : τ ∈ allPetTrans := by
  cases τ <;> simp [allPetTrans]

/-- Deterministic next-state partial function for each Peterson transition (`none` when disabled). -/
def petStepFn (τ : PetTrans) (s : PetState) : Option PetState :=
  match τ with
  | .p1Enter =>
    if s.pc1 = .idle then some { s with pc1 := .setTurn, flag1 := true } else none
  | .p1SetTurn =>
    if s.pc1 = .setTurn then some { s with pc1 := .wait, turn := true } else none
  | .p1ToCrit =>
    if s.pc1 = .wait ∧ (s.flag2 = false ∨ s.turn = false) then
      some { s with pc1 := .crit }
    else none
  | .p1Exit =>
    if s.pc1 = .crit then some { s with pc1 := .idle, flag1 := false } else none
  | .p2Enter =>
    if s.pc2 = .idle then some { s with pc2 := .setTurn, flag2 := true } else none
  | .p2SetTurn =>
    if s.pc2 = .setTurn then some { s with pc2 := .wait, turn := false } else none
  | .p2ToCrit =>
    if s.pc2 = .wait ∧ (s.flag1 = false ∨ s.turn = true) then
      some { s with pc2 := .crit }
    else none
  | .p2Exit =>
    if s.pc2 = .crit then some { s with pc2 := .idle, flag2 := false } else none

/-- Boolean predicate identifying the weakly fair (just) transitions of Peterson's algorithm:
every progress step once a process has left its non-critical section (`idle`). Processes may
remain idle indefinitely. -/
def petJustBool (τ : PetTrans) : Bool :=
  match τ with
  | .p1Enter | .p2Enter => false
  | .p1SetTurn | .p1ToCrit | .p1Exit | .p2SetTurn | .p2ToCrit | .p2Exit => true

/-- Initial state of Peterson's mutual exclusion algorithm. -/
def petInitState : PetState := ⟨.idle, .idle, false, false, false⟩

/-- Peterson's 2-process mutual exclusion algorithm formulated as a concrete `FTS PetState`. -/
def petersonFTS : FTS PetState where
  Trans := PetTrans
  Init := fun s => s = petInitState
  Step := fun τ s s' => petStepFn τ s = some s'
  Justice := fun τ => petJustBool τ = true
  Compassion := fun _ => False

/-- Process 1 is in its trying/waiting region (`setTurn` or `wait`). -/
def PetTry1 (s : PetState) : Prop :=
  s.pc1 = .setTurn ∨ s.pc1 = .wait

/-- Boolean counterpart of `PetTry1`. -/
def petTry1Bool (s : PetState) : Bool :=
  s.pc1 == .setTurn || s.pc1 == .wait

/-- Equivalence between `petTry1Bool` and `PetTry1`. -/
theorem petTry1Bool_eq_true_iff (s : PetState) : petTry1Bool s = true ↔ PetTry1 s := by
  simp [petTry1Bool, PetTry1]

/-- Process 1 is in its critical section. -/
def PetCrit1 (s : PetState) : Prop :=
  s.pc1 = .crit

/-- Mutual exclusion safety predicate: processes 1 and 2 are never simultaneously in `crit`. -/
def PetMutex (s : PetState) : Prop :=
  ¬ (s.pc1 = .crit ∧ s.pc2 = .crit)

/-- Classic inductive invariant for Peterson's algorithm:
- `flag1` tracks `pc1 ≠ idle` and `flag2` tracks `pc2 ≠ idle`,
- whenever process 1 is in `crit` and process 2 is in `wait` or `crit`, `turn = false`,
- whenever process 2 is in `crit` and process 1 is in `wait` or `crit`, `turn = true`. -/
def petInv (s : PetState) : Bool :=
  (s.flag1 == (s.pc1 != .idle)) &&
  (s.flag2 == (s.pc2 != .idle)) &&
  (!(s.pc1 == .crit && (s.pc2 == .wait || s.pc2 == .crit)) || !s.turn) &&
  (!(s.pc2 == .crit && (s.pc1 == .wait || s.pc1 == .crit)) || s.turn)

/-- Kernel-verified check: the initial Peterson state satisfies `petInv`. -/
theorem petInv_init_decide : petInv petInitState = true := by
  rfl

/-- Kernel-verified check: `petInv` is preserved by all 8 transitions across all 128 states. -/
theorem petInv_consecution_decide :
    (allPetStates.all fun s =>
      !petInv s || allPetTrans.all fun τ =>
        match petStepFn τ s with
        | none => true
        | some s' => petInv s') = true := by
  decide

/-- Kernel-verified check: `petInv` implies mutual exclusion across all 128 states. -/
theorem petInv_mutex_decide :
    (allPetStates.all fun s =>
      !petInv s || !(s.pc1 == .crit && s.pc2 == .crit)) = true := by
  decide

/-- `InvPremises` witness for Peterson mutual exclusion derived from the kernel-verified checks. -/
theorem peterson_inv_premises :
    InvPremises petersonFTS PetMutex (fun s => petInv s = true) := by
  apply InvPremises.ofTrans
  · intro s hs
    subst hs
    exact petInv_init_decide
  · intro s hI hboth
    have hall := List.all_eq_true.mp petInv_mutex_decide s (mem_allPetStates s)
    simp [hI, hboth.1, hboth.2] at hall
  · intro τ s s' hI hstep
    have hall := List.all_eq_true.mp petInv_consecution_decide s (mem_allPetStates s)
    simp only [hI, Bool.not_true, Bool.false_or] at hall
    have hτ := List.all_eq_true.mp hall τ (mem_allPetTrans τ)
    change petStepFn τ s = some s' at hstep
    simpa [hstep] using hτ

/-- **Peterson Safety (Part 1):** Mutual exclusion `□ ¬(crit₁ ∧ crit₂)` holds on EVERY run of
`petersonFTS` (including completely unfair runs), proved via `pnueli77_inv_sound`. -/
theorem peterson_mutex_safety :
    ∀ σ, Run petersonFTS σ → Always (StateP PetMutex) σ :=
  pnueli77_inv_sound peterson_inv_premises

/-! ### Explicit Unfair Starvation Trace for Peterson's Algorithm -/

/-- Explicit infinite trace of `petersonFTS` where process 1 raises its flag, yields `turn` to
process 2, process 2 enters `crit`, and then the system stutters forever with process 2 holding
the critical section while process 1 starves at `wait`. -/
def petStarveTrace : Trace PetState
  | 0 => ⟨.idle, .idle, false, false, false⟩
  | 1 => ⟨.setTurn, .idle, true, false, false⟩
  | 2 => ⟨.setTurn, .setTurn, true, true, false⟩
  | 3 => ⟨.setTurn, .wait, true, true, false⟩
  | 4 => ⟨.wait, .wait, true, true, true⟩
  | _ + 5 => ⟨.wait, .crit, true, true, true⟩

/-- Kernel-verified step witnesses for the 5 active prefix transitions of `petStarveTrace`. -/
theorem petStarveTrace_steps_decide :
    petStepFn .p1Enter (petStarveTrace 0) = some (petStarveTrace 1) ∧
    petStepFn .p2Enter (petStarveTrace 1) = some (petStarveTrace 2) ∧
    petStepFn .p2SetTurn (petStarveTrace 2) = some (petStarveTrace 3) ∧
    petStepFn .p1SetTurn (petStarveTrace 3) = some (petStarveTrace 4) ∧
    petStepFn .p2ToCrit (petStarveTrace 4) = some (petStarveTrace 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `petStarveTrace` is a valid (unfair) `Run` of `petersonFTS`. -/
theorem petStarveTrace_is_run : Run petersonFTS petStarveTrace := by
  constructor
  · rfl
  · intro k
    match k with
    | 0 => exact petersonFTS.anyStep_of_step (τ := .p1Enter) rfl
    | 1 => exact petersonFTS.anyStep_of_step (τ := .p2Enter) rfl
    | 2 => exact petersonFTS.anyStep_of_step (τ := .p2SetTurn) rfl
    | 3 => exact petersonFTS.anyStep_of_step (τ := .p1SetTurn) rfl
    | 4 => exact petersonFTS.anyStep_of_step (τ := .p2ToCrit) rfl
    | n + 5 => exact petersonFTS.anyStep_refl _

/-- **Peterson Starvation Under No Fairness (Part 2):** without fairness, process 1 can enter
its trying region (`PetTry1`) and never reach its critical section (`PetCrit1`). -/
theorem peterson_unfair_starvation :
    ∃ σ, Run petersonFTS σ ∧ ¬ Response (StateP PetTry1) (StateP PetCrit1) σ := by
  refine ⟨petStarveTrace, petStarveTrace_is_run, fun hresp => ?_⟩
  rw [response_stateP_iff] at hresp
  rcases hresp 1 (Or.inl rfl) with ⟨m, _, hcrit⟩
  match m with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => cases hcrit

/-! ### Explicit 6-Level `WELL` Ranking Function for Peterson Just Liveness -/

/-- Explicit 6-level natural-number ranking function `petRank : PetState → ℕ` measuring process
1's worst-case remaining distance to `crit`:
- `0`: `pc1 = wait ∧ turn = false` (stable against all process 2 moves; `p1ToCrit` enters `crit`),
- `1`: `pc1 = wait ∧ turn = true ∧ pc2 = setTurn` (`p2SetTurn` lowers rank to `0`),
- `2`: `pc1 = wait ∧ turn = true ∧ pc2 = idle` (`p1ToCrit` enters `crit`; `p2Enter` lowers to `1`),
- `3`: `pc1 = wait ∧ turn = true ∧ pc2 = crit` (`p2Exit` lowers rank to `2`),
- `4`: `pc1 = wait ∧ turn = true ∧ pc2 = wait` (`p2ToCrit` lowers rank to `3`),
- `5`: `pc1 = setTurn` (`p1SetTurn` moves `pc1` to `wait`, strictly lowering rank to `≤ 4`). -/
def petRank (s : PetState) : ℕ :=
  match s.pc1 with
  | .setTurn => 5
  | .wait =>
    if !s.turn then 0
    else
      match s.pc2 with
      | .setTurn => 1
      | .idle => 2
      | .crit => 3
      | .wait => 4
  | .idle | .crit => 0

/-- Rank-indexed helpful just transition selector paired with `petRank`. -/
def petHelpful : ℕ → PetTrans
  | 0 => .p1ToCrit
  | 1 => .p2SetTurn
  | 2 => .p1ToCrit
  | 3 => .p2Exit
  | 4 => .p2ToCrit
  | _ => .p1SetTurn

/-- Kernel-verified check over all 128 states and 8 transitions certifying all rank, enabledness,
justice, non-increase, and helpful-decrease obligations of `WellPremises` for `petersonFTS`. -/
theorem petWell_premises_decide :
    (allPetStates.all fun s =>
      !petInv s || !petTry1Bool s ||
        (petJustBool (petHelpful (petRank s)) &&
         (petStepFn (petHelpful (petRank s)) s).isSome &&
         (allPetTrans.all fun τ =>
           match petStepFn τ s with
           | none => true
           | some s' =>
             (s'.pc1 == .crit) || (petTry1Bool s' && decide (petRank s' ≤ petRank s))) &&
         (match petStepFn (petHelpful (petRank s)) s with
          | none => false
          | some s' =>
            (s'.pc1 == .crit) || (petTry1Bool s' && decide (petRank s' < petRank s))))) = true := by
  decide

/-- Full `WellPremises` witness for Peterson's algorithm under `petRank` and `petHelpful`. -/
theorem peterson_well_premises :
    WellPremises petersonFTS PetTry1 PetCrit1 (· < ·)
      (fun s => petInv s = true) PetTry1 petRank petHelpful where
  wf := Nat.lt_wfRel.wf
  init_inv := peterson_inv_premises.init_imp
  inv_step := peterson_inv_premises.consecution
  entry := fun _ _ hP => Or.inl hP
  helpful_just := by
    intro s hI hφ _
    have hφb : petTry1Bool s = true := (petTry1Bool_eq_true_iff s).mpr hφ
    have hall := List.all_eq_true.mp petWell_premises_decide s (mem_allPetStates s)
    simp only [hI, hφb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
    exact hall.1.1.1
  helpful_enabled := by
    intro s hI hφ _
    have hφb : petTry1Bool s = true := (petTry1Bool_eq_true_iff s).mpr hφ
    have hall := List.all_eq_true.mp petWell_premises_decide s (mem_allPetStates s)
    simp only [hI, hφb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
    rcases Option.isSome_iff_exists.mp hall.1.1.2 with ⟨s', hs'⟩
    exact ⟨s', hs'⟩
  no_increase := by
    intro s s' hI hφ _ hstep
    rcases hstep with ⟨τ, hτ⟩ | rfl
    · have hφb : petTry1Bool s = true := (petTry1Bool_eq_true_iff s).mpr hφ
      have hall := List.all_eq_true.mp petWell_premises_decide s (mem_allPetStates s)
      simp only [hI, hφb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
      have hτall := List.all_eq_true.mp hall.1.2 τ (mem_allPetTrans τ)
      change petStepFn τ s = some s' at hτ
      rw [hτ] at hτall
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hτall
      rcases hτall with hcrit | ⟨htry', hle⟩
      · exact Or.inl hcrit
      · refine Or.inr ⟨(petTry1Bool_eq_true_iff s').mp htry', ?_⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq
    · exact Or.inr ⟨hφ, Or.inr rfl⟩
  helpful_decrease := by
    intro s s' hI hφ _ hstep
    have hφb : petTry1Bool s = true := (petTry1Bool_eq_true_iff s).mpr hφ
    have hall := List.all_eq_true.mp petWell_premises_decide s (mem_allPetStates s)
    simp only [hI, hφb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hall
    change petStepFn (petHelpful (petRank s)) s = some s' at hstep
    have hdec := hall.2
    rw [hstep] at hdec
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hdec
    rcases hdec with hcrit | ⟨htry', hlt⟩
    · exact Or.inl hcrit
    · exact Or.inr ⟨(petTry1Bool_eq_true_iff s').mp htry', hlt⟩

/-- **Peterson Wait-Free Liveness Under Weak Fairness / Justice (Part 3):**
Every `JustRun` of `petersonFTS` satisfies `□(try₁ → ◇crit₁)`, proved via `pnueli77_well_sound`
and the kernel-verified 6-level ranking function `petRank`. -/
theorem peterson_just_liveness :
    ∀ σ, JustRun petersonFTS σ → Response (StateP PetTry1) (StateP PetCrit1) σ :=
  pnueli77_well_sound peterson_well_premises

/-- Combined 3-way theorem for Peterson's mutual exclusion algorithm: safety on all runs,
starvation under no fairness, and wait-free liveness under weak fairness (justice). -/
theorem peterson_three_way_theorem :
    (∀ σ, Run petersonFTS σ → Always (StateP PetMutex) σ) ∧
    (∃ σ, Run petersonFTS σ ∧ ¬ Response (StateP PetTry1) (StateP PetCrit1) σ) ∧
    (∀ σ, JustRun petersonFTS σ → Response (StateP PetTry1) (StateP PetCrit1) σ) :=
  ⟨peterson_mutex_safety, peterson_unfair_starvation, peterson_just_liveness⟩

/-! ## Section 2: Binary Semaphore Contention FTS (Justice vs. Compassion) -/

/-- Program counter for each process contending for a single binary semaphore. -/
inductive SemPC : Type where
  -- Trying to acquire the binary semaphore.
  | try
  -- Holding the binary semaphore in the critical section.
  | crit
  deriving DecidableEq, Repr

/-- Complete list of the 2 semaphore program-counter locations. -/
def allSemPC : List SemPC := [.try, .crit]

/-- Every `SemPC` belongs to `allSemPC`. -/
theorem mem_allSemPC (p : SemPC) : p ∈ allSemPC := by
  cases p <;> simp [allSemPC]

/-- Global state of the 2-process binary semaphore contention system (`8` states in total). -/
structure SemState : Type where
  -- Program counter of process 1.
  pc1 : SemPC
  -- Program counter of process 2.
  pc2 : SemPC
  -- Binary semaphore availability (`true` = free, `false` = held).
  sem : Bool
  deriving DecidableEq, Repr

/-- Exhaustive list of all 8 states in `SemState`. -/
def allSemStates : List SemState :=
  allSemPC.flatMap fun pc1 =>
  allSemPC.flatMap fun pc2 =>
  [false, true].map fun sem =>
    ⟨pc1, pc2, sem⟩

/-- Every `SemState` belongs to `allSemStates`. -/
theorem mem_allSemStates (s : SemState) : s ∈ allSemStates := by
  rcases s with ⟨pc1, pc2, sem⟩
  simp only [allSemStates, List.mem_flatMap, List.mem_map]
  exact ⟨pc1, mem_allSemPC pc1, pc2, mem_allSemPC pc2, sem, by cases sem <;> simp, rfl⟩

/-- Atomic transitions of the 2-process binary semaphore contention system. -/
inductive SemTrans : Type where
  -- Process 1 acquires the free semaphore and enters `crit`.
  | p1Acq
  -- Process 1 releases the semaphore and returns to `try`.
  | p1Rel
  -- Process 2 acquires the free semaphore and enters `crit`.
  | p2Acq
  -- Process 2 releases the semaphore and returns to `try`.
  | p2Rel
  deriving DecidableEq, Repr

/-- Exhaustive list of all 4 transitions of `semaphoreFTS`. -/
def allSemTrans : List SemTrans := [.p1Acq, .p1Rel, .p2Acq, .p2Rel]

/-- Every `SemTrans` belongs to `allSemTrans`. -/
theorem mem_allSemTrans (τ : SemTrans) : τ ∈ allSemTrans := by
  cases τ <;> simp [allSemTrans]

/-- Deterministic next-state partial function for each semaphore transition. -/
def semStepFn (τ : SemTrans) (s : SemState) : Option SemState :=
  match τ with
  | .p1Acq =>
    if s.pc1 = .try ∧ s.sem = true then some { s with pc1 := .crit, sem := false } else none
  | .p1Rel =>
    if s.pc1 = .crit then some { s with pc1 := .try, sem := true } else none
  | .p2Acq =>
    if s.pc2 = .try ∧ s.sem = true then some { s with pc2 := .crit, sem := false } else none
  | .p2Rel =>
    if s.pc2 = .crit then some { s with pc2 := .try, sem := true } else none

/-- Initial state of the binary semaphore contention FTS: both processes trying, semaphore free. -/
def semInitState : SemState := ⟨.try, .try, true⟩

/-- 2-process binary semaphore contention FTS: all 4 transitions are **just** (weakly fair), and
both acquire transitions (`p1Acq`, `p2Acq`) are **compassionate** (strongly fair). -/
def semaphoreFTS : FTS SemState where
  Trans := SemTrans
  Init := fun s => s = semInitState
  Step := fun τ s s' => semStepFn τ s = some s'
  Justice := fun _ => True
  Compassion := fun τ => τ = .p1Acq ∨ τ = .p2Acq

/-- Process 1 is trying to acquire the semaphore. -/
def SemTry1 (s : SemState) : Prop :=
  s.pc1 = .try

/-- Process 1 holds the semaphore in its critical section. -/
def SemCrit1 (s : SemState) : Prop :=
  s.pc1 = .crit

/-- Mutual exclusion safety predicate for `semaphoreFTS`. -/
def SemMutex (s : SemState) : Prop :=
  ¬ (s.pc1 = .crit ∧ s.pc2 = .crit)

/-- Inductive invariant characterizing the 3 reachable states of `semaphoreFTS`. -/
def semInv (s : SemState) : Bool :=
  (s.sem && s.pc1 == .try && s.pc2 == .try) ||
  (!s.sem && s.pc1 == .crit && s.pc2 == .try) ||
  (!s.sem && s.pc1 == .try && s.pc2 == .crit)

/-- Kernel-verified check: `semInv` holds on the initial state. -/
theorem semInv_init_decide : semInv semInitState = true := by
  rfl

/-- Kernel-verified check: `semInv` is preserved by all 4 transitions across all 8 states. -/
theorem semInv_consecution_decide :
    (allSemStates.all fun s =>
      !semInv s || allSemTrans.all fun τ =>
        match semStepFn τ s with
        | none => true
        | some s' => semInv s') = true := by
  decide

/-- Kernel-verified check: `semInv` implies mutual exclusion across all 8 states. -/
theorem semInv_mutex_decide :
    (allSemStates.all fun s =>
      !semInv s || !(s.pc1 == .crit && s.pc2 == .crit)) = true := by
  decide

/-- `InvPremises` witness for `semaphoreFTS` mutual exclusion. -/
theorem semaphore_inv_premises :
    InvPremises semaphoreFTS SemMutex (fun s => semInv s = true) := by
  apply InvPremises.ofTrans
  · intro s hs
    subst hs
    exact semInv_init_decide
  · intro s hI hboth
    have hall := List.all_eq_true.mp semInv_mutex_decide s (mem_allSemStates s)
    simp [hI, hboth.1, hboth.2] at hall
  · intro τ s s' hI hstep
    have hall := List.all_eq_true.mp semInv_consecution_decide s (mem_allSemStates s)
    simp only [hI, Bool.not_true, Bool.false_or] at hall
    have hτ := List.all_eq_true.mp hall τ (mem_allSemTrans τ)
    change semStepFn τ s = some s' at hstep
    simpa [hstep] using hτ

/-- Mutual exclusion safety `□ ¬(crit₁ ∧ crit₂)` holds on all runs of `semaphoreFTS`. -/
theorem semaphore_mutex_safety :
    ∀ σ, Run semaphoreFTS σ → Always (StateP SemMutex) σ :=
  pnueli77_inv_sound semaphore_inv_premises

/-! ### Weak-Fairness (Justice) Counterexample Trace -/

/-- Explicit alternating 2-cycle trace of `semaphoreFTS` where process 2 repeatedly acquires and
releases the semaphore (`⟨try, try, true⟩ ↔ ⟨try, crit, false⟩`) while process 1 is starved:
`p1Acq` is enabled at every even step and disabled at every odd step, so weak fairness (justice)
is vacuously satisfied for `p1Acq` while strong fairness (compassion) is violated. -/
def semJustStarveTrace : Trace SemState :=
  fun n => if n % 2 = 0 then ⟨.try, .try, true⟩ else ⟨.try, .crit, false⟩

/-- Kernel-verified step witnesses for the 2-cycle of `semJustStarveTrace`. -/
theorem semJustStarveTrace_steps_decide :
    semStepFn .p2Acq ⟨.try, .try, true⟩ = some ⟨.try, .crit, false⟩ ∧
    semStepFn .p2Rel ⟨.try, .crit, false⟩ = some ⟨.try, .try, true⟩ :=
  ⟨rfl, rfl⟩

/-- `semJustStarveTrace` is a valid `Run` of `semaphoreFTS`. -/
theorem semJustStarveTrace_is_run : Run semaphoreFTS semJustStarveTrace := by
  constructor
  · rfl
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hnext : (k + 1) % 2 = 1 := by omega
      refine semaphoreFTS.anyStep_of_step (τ := .p2Acq) ?_
      change semStepFn .p2Acq (semJustStarveTrace k) = some (semJustStarveTrace (k + 1))
      simp [semJustStarveTrace, h0, hnext, semStepFn]
    · have hnext : (k + 1) % 2 = 0 := by omega
      refine semaphoreFTS.anyStep_of_step (τ := .p2Rel) ?_
      change semStepFn .p2Rel (semJustStarveTrace k) = some (semJustStarveTrace (k + 1))
      simp [semJustStarveTrace, h1, hnext, semStepFn]

/-- `semJustStarveTrace` satisfies **weak fairness (`IsJust`)** for every transition of
`semaphoreFTS` (`p2Acq` and `p2Rel` fire infinitely often; `p1Acq` is disabled at every odd step;
`p1Rel` is never enabled). -/
theorem semJustStarveTrace_is_just : IsJust semaphoreFTS semJustStarveTrace := by
  intro τ _ hEA
  cases τ with
  | p1Acq =>
    exfalso
    rcases (eventuallyAlways_stateP_iff _ _).mp hEA with ⟨K, hK⟩
    have hodd : (2 * K + 1) % 2 = 1 := by omega
    rcases hK (2 * K + 1) (by omega) with ⟨s', hs'⟩
    change semStepFn .p1Acq (semJustStarveTrace (2 * K + 1)) = some s' at hs'
    simp [semJustStarveTrace, hodd, semStepFn] at hs'
  | p1Rel =>
    exfalso
    rcases (eventuallyAlways_stateP_iff _ _).mp hEA with ⟨K, hK⟩
    have heven : (2 * K) % 2 = 0 := by omega
    rcases hK (2 * K) (by omega) with ⟨s', hs'⟩
    change semStepFn .p1Rel (semJustStarveTrace (2 * K)) = some s' at hs'
    simp [semJustStarveTrace, heven, semStepFn] at hs'
  | p2Acq =>
    rw [infOften_stepP_iff]
    intro K
    refine ⟨2 * K, by omega, ?_⟩
    have h0 : (2 * K) % 2 = 0 := by omega
    have h1 : (2 * K + 1) % 2 = 1 := by omega
    change semStepFn .p2Acq (semJustStarveTrace (2 * K)) = some (semJustStarveTrace (2 * K + 1))
    simp [semJustStarveTrace, h0, h1, semStepFn]
  | p2Rel =>
    rw [infOften_stepP_iff]
    intro K
    refine ⟨2 * K + 1, by omega, ?_⟩
    have h1 : (2 * K + 1) % 2 = 1 := by omega
    have h0 : (2 * K + 1 + 1) % 2 = 0 := by omega
    change semStepFn .p2Rel (semJustStarveTrace (2 * K + 1)) =
      some (semJustStarveTrace (2 * K + 1 + 1))
    simp [semJustStarveTrace, h1, h0, semStepFn]

/-- **Justice Fails for Binary Semaphore Contention:** `semJustStarveTrace` is a `JustRun` of
`semaphoreFTS` that violates `□(try₁ → ◇crit₁)`. -/
theorem semaphore_justice_insufficient :
    ∃ σ, JustRun semaphoreFTS σ ∧ ¬ Response (StateP SemTry1) (StateP SemCrit1) σ := by
  refine ⟨semJustStarveTrace, ⟨semJustStarveTrace_is_run, semJustStarveTrace_is_just⟩,
    fun hresp => ?_⟩
  rw [response_stateP_iff] at hresp
  rcases hresp 0 (by simp [semJustStarveTrace, SemTry1]) with ⟨m, _, hcrit⟩
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp [semJustStarveTrace, SemCrit1, h0] at hcrit
  · simp [semJustStarveTrace, SemCrit1, h1] at hcrit

/-! ### Strong-Fairness (Compassion) Liveness Proof for `semaphoreFTS` -/

/-- `CompassionPremises` witness for `semaphoreFTS` with helpful compassionate transition `p1Acq`. -/
theorem semaphore_compassion_premises :
    CompassionPremises semaphoreFTS SemTry1 SemCrit1
      (fun s => semInv s = true) SemTry1 .p1Acq where
  init_inv := semaphore_inv_premises.init_imp
  inv_step := semaphore_inv_premises.consecution
  entry := fun _ _ hP => Or.inl hP
  preserve := by
    intro s s' _ hφ _ _
    cases hpc : s'.pc1 with
    | «try» => exact Or.inl hpc
    | crit => exact Or.inr hpc
  helpful_comp := Or.inl rfl
  helpful_goal := by
    intro s s' _ _ _ hstep
    change semStepFn .p1Acq s = some s' at hstep
    simp only [semStepFn] at hstep
    split_ifs at hstep with hcond
    injection hstep with hs'
    subst hs'
    rfl
  enabled_io := by
    intro σ k hfair hstay
    have hI : ∀ n, semInv (σ n) = true := fun n =>
      invariant_on_reachable semaphore_inv_premises.init_imp
        semaphore_inv_premises.consecution (reachable_of_run hfair.1 n)
    rw [infOften_stateP_iff]
    intro K
    by_contra hnone
    have hdis : ∀ m, K ≤ m → ¬ semaphoreFTS.Enabled .p1Acq (σ m) := fun m hm hen =>
      hnone ⟨m, hm, hen⟩
    let M := max k K
    -- From `M` onward, `pc1 = try` and `p1Acq` is disabled, forcing `σ m = ⟨try, crit, false⟩`.
    have hforced : ∀ m, M ≤ m → σ m = ⟨.try, .crit, false⟩ := by
      intro m hm
      have hkm : k ≤ m := Nat.le_trans (Nat.le_max_left k K) hm
      have hKm : K ≤ m := Nat.le_trans (Nat.le_max_right k K) hm
      have hsub : m - k + k = m := Nat.sub_add_cancel hkm
      have hpc1 : (σ m).pc1 = .try := hsub ▸ (hstay (m - k)).1
      have hIm : semInv (σ m) = true := hI m
      have hnotEn : ¬ semaphoreFTS.Enabled .p1Acq (σ m) := hdis m hKm
      rcases hσ : σ m with ⟨pc1, pc2, sem⟩
      rw [hσ] at hpc1 hIm hnotEn
      dsimp only at hpc1
      subst hpc1
      cases sem with
      | true =>
        exfalso
        exact hnotEn ⟨⟨.crit, pc2, false⟩, by simp [semaphoreFTS, semStepFn]⟩
      | false =>
        cases pc2 with
        | «try» => simp [semInv] at hIm
        | crit => rfl
    -- Hence `p2Rel` is continuously enabled from `M` onward.
    have hEA_rel : EventuallyAlways (StateP (semaphoreFTS.Enabled .p2Rel)) σ := by
      rw [eventuallyAlways_stateP_iff]
      refine ⟨M, fun m hm => ?_⟩
      rw [hforced m hm]
      exact ⟨⟨.try, .try, true⟩, by simp [semaphoreFTS, semStepFn]⟩
    -- By justice on `p2Rel`, `p2Rel` must fire at some `m ≥ M`, making `sem = true` at `m + 1`.
    have hIO_rel := hfair.2.1 .p2Rel trivial hEA_rel
    rcases (infOften_stepP_iff _ _).mp hIO_rel M with ⟨m, hMm, hrel⟩
    have hm1 := hforced (m + 1) (Nat.le_succ_of_le hMm)
    have hm0 := hforced m hMm
    change semStepFn .p2Rel (σ m) = some (σ (m + 1)) at hrel
    rw [hm0, hm1] at hrel
    simp [semStepFn] at hrel

/-- **Compassion Proves Binary Semaphore Liveness:** every strongly fair (`FairRun`) computation
of `semaphoreFTS` satisfies `□(try₁ → ◇crit₁)`, proved via `pnueli77_compassion_sound`. -/
theorem semaphore_compassion_liveness :
    ∀ σ, FairRun semaphoreFTS σ → Response (StateP SemTry1) (StateP SemCrit1) σ :=
  pnueli77_compassion_sound semaphore_compassion_premises

/-! ## Section 3: Flagship Theorem 3 — Strict Separation of the 3-Tier Fairness Hierarchy -/

/-- **Justice Is Strictly Weaker Than Compassion (Pnueli 1977):**
1. Every `FairRun` of any FTS is a `JustRun` (so compassion subsumes justice).
2. On `semaphoreFTS`, `□(try₁ → ◇crit₁)` holds on ALL `FairRun`s yet FAILS on some `JustRun`. -/
theorem pnueli77_justice_strictly_weaker_than_compassion :
    (∀ {State : Type} (S : FTS State) (σ : Trace State), FairRun S σ → JustRun S σ) ∧
    (∀ σ, FairRun semaphoreFTS σ → Response (StateP SemTry1) (StateP SemCrit1) σ) ∧
    (∃ σ, JustRun semaphoreFTS σ ∧ ¬ Response (StateP SemTry1) (StateP SemCrit1) σ) :=
  ⟨fun _ _ h => h.toJustRun, semaphore_compassion_liveness, semaphore_justice_insufficient⟩

/-- **Flagship Theorem 3 — Strict 3-Tier Separation (`Run ⊋ JustRun ⊋ FairRun`):**
1. Universal inclusion: `FairRun S σ → JustRun S σ → Run S σ` for all FTSs `S`.
2. **Unfair vs. Weakly Fair (`petersonFTS`):** mutual exclusion holds on all `Run`s; response
   `□(try₁ → ◇crit₁)` fails on an explicit unfair `Run` (`petStarveTrace`) yet holds on ALL
   `JustRun`s (proved via `WELL` and 6-level `petRank`).
3. **Weakly Fair vs. Strongly Fair (`semaphoreFTS`):** mutual exclusion holds on all `Run`s;
   response `□(try₁ → ◇crit₁)` fails on an explicit `JustRun` (`semJustStarveTrace`) yet holds
   on ALL `FairRun`s (proved via compassion on `p1Acq`). -/
theorem pnueli77_fairness_hierarchy_strict :
    (∀ {State : Type} (S : FTS State) (σ : Trace State),
      (FairRun S σ → JustRun S σ) ∧ (JustRun S σ → Run S σ)) ∧
    ((∀ σ, Run petersonFTS σ → Always (StateP PetMutex) σ) ∧
     (∃ σ, Run petersonFTS σ ∧ ¬ Response (StateP PetTry1) (StateP PetCrit1) σ) ∧
     (∀ σ, JustRun petersonFTS σ → Response (StateP PetTry1) (StateP PetCrit1) σ)) ∧
    ((∀ σ, Run semaphoreFTS σ → Always (StateP SemMutex) σ) ∧
     (∃ σ, JustRun semaphoreFTS σ ∧ ¬ Response (StateP SemTry1) (StateP SemCrit1) σ) ∧
     (∀ σ, FairRun semaphoreFTS σ → Response (StateP SemTry1) (StateP SemCrit1) σ)) :=
  ⟨fun _ _ => ⟨FairRun.toJustRun, JustRun.toRun⟩,
   peterson_three_way_theorem,
   ⟨semaphore_mutex_safety, semaphore_justice_insufficient, semaphore_compassion_liveness⟩⟩

end PNP.Pnueli77FairnessRankingCompletenessTheorem
