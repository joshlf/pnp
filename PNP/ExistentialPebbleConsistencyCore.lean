/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize

/-!
# Existential Pebble Games and `(k + 1)`-Consistency Families for Propositional CNFs

This module formalizes the combinatorial game and local-consistency foundations of
Atserias and Dalmau (*J. Comput. System Sci.* 74(3):323–334, 2008, Section 3) over
propositional CNF formulas `F : CNF n`, strictly within `[propext, Quot.sound]`
(`100%` `Classical.choice`-free):

1. **Partial Assignments, Canonical Domains, and Local Consistency (`Section 1`):**
   - Connects `PartAssign n` (`PartialAssign n := Fin n → Option Bool` from
     `PNP.PigeonholeTreeResolution`) with canonical duplicate-free variable domains
     `assignDom`, domain cardinality `assignCard`, decidable sub-assignment ordering
     `SubAssign` / `subAssignBool`, variable-list restriction `assignRestrict`, and
     clause-wise local consistency `LocallyConsistent F ρ`.

2. **Exact Combinatorial Enumeration Bounded by `2 ^ m * binomLe n m` (`Section 2`):**
   - Defines cumulative binomial sums `binomLe n m = ∑_{j = 0}^m C(n, j)` via Pascal's
     recurrence, enumerates all strictly ordered variable subsets of size `≤ m`
     (`varSublistsLe`) and all partial assignments of domain size `≤ m`
     (`allPartAssignsLe n m`), and proves duplicate-freeness together with the exact
     upper bound `(allPartAssignsLe n m).length ≤ 2 ^ m * binomLe n m`.

3. **`m`-Consistency Families & Operational Existential `m`-Pebble Games (`Section 3`):**
   - Defines `KConsistencyFamily F m` (instantiated at `m = k + 1` for width-`k`
     Resolution): a non-empty family of locally consistent partial assignments of domain
     size `≤ m` closed under restriction (`downward_closed`) and single-variable
     pebble extension (`forth`).
   - Defines the operational `r`-round existential `m`-pebble Spoiler–Duplicator game
     `spoilerWinPos F m r`, `SpoilerWinsInRounds F m r`, `SpoilerWinsPebbleGame F m`,
     `DuplicatorSurvivesAllRounds F m`, and explicit `DuplicatorWinningStrategy F m`.

4. **Finite Fixed-Point Saturation & Exact Game–Strategy Duality (`Section 4`):**
   - Proves by monotone pigeonhole saturation over `allPartAssignsLe n m` that Spoiler's
     winning region stabilizes within `(allPartAssignsLe n m).length ≤ 2 ^ m * binomLe n m`
     rounds (`spoiler_wins_iff_bounded_rounds`).
   - Establishes the constructive four-way duality (`duplicator_survives_all_rounds_iff_kConsistencyFamily`,
     `spoiler_wins_pebble_game_duality`) linking infinite-horizon Duplicator survival,
     computable Duplicator winning strategies, non-emptiness of `KConsistencyFamily F (k + 1)`,
     and bounded-round Spoiler victory.

## Prior-Art Context

General first-order Ehrenfeucht–Fraïssé / finite-variable pebble games on relational
structures appear in `cslib-community/cslib-frontier` (`Logics/FirstOrder/FiniteVariable/PebbleGame.lean`,
alongside propositional Resolution width/space infrastructure in
`Logics/Propositional/Resolution/SpaceWidth.lean`) and `PierreSenellart/descriptive-complexity`
(`PebbleGames.lean`). Here we develop the propositional existential `(k + 1)`-pebble game
directly over `CNF n` and `PartialAssign n` so that Module 2 (`PNP.AtseriasDalmauWidthDuality`)
and Module 3 (`PNP.BerkholzResolutionWidthHardness`) connect directly to `DAGResProof`,
`SAPseudoExpectation`, and `MonotoneCircuit`.

## References

- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Phokion G. Kolaitis and Moshe Y. Vardi (1995), *On the expressive power of Datalog: tools
  and a case study*, J. Comput. System Sci. 51(1), 110–134.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ExistentialPebbleConsistencyCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Partial Assignment Domains, Restriction, & Local Consistency -/

/-- Partial Boolean assignment over `n` variables (`Fin n → Option Bool`), unified with
`PNP.PigeonholeTreeResolution.PartialAssign`. -/
abbrev PartAssign (n : Nat) : Type := PartialAssign n

private theorem memBool_true_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact Iff.intro
        (fun _ h => by have := memBool_true_iff.mpr h; rw [hm] at this; cases this)
        (fun _ => rfl)
  | true =>
      exact Iff.intro
        (fun h => by cases h)
        (fun h => False.elim (h (memBool_true_iff.mp hm)))

/-- Canonical duplicate-free sorted list of variables assigned in `ρ : PartialAssign n`. -/
def assignDom {n : Nat} (ρ : PartialAssign n) : List (Fin n) :=
  (List.finRange n).filter (fun v => (ρ v).isSome)

/-- `assignDom ρ` is always duplicate-free. -/
theorem assignDom_nodup {n : Nat} (ρ : PartialAssign n) : (assignDom ρ).Nodup :=
  (List.nodup_finRange n).filter _

/-- Variable `v` belongs to `assignDom ρ` iff `(ρ v).isSome = true`. -/
@[simp] theorem mem_assignDom_iff {n : Nat} (ρ : PartialAssign n) (v : Fin n) :
    v ∈ assignDom ρ ↔ (ρ v).isSome = true := by
  simp only [assignDom, List.mem_filter, List.mem_finRange, true_and]

/-- Number of pebbled (assigned) variables `|Dom(ρ)|` in partial assignment `ρ`. -/
def assignCard {n : Nat} (ρ : PartialAssign n) : Nat :=
  (assignDom ρ).length

/-- The empty partial assignment has empty domain `[]`. -/
@[simp] theorem assignDom_emptyAssign (n : Nat) : assignDom (emptyAssign n) = [] := by
  exact List.filter_eq_nil_iff.mpr fun _ _ => by simp [emptyAssign]

/-- The empty partial assignment has cardinality `0`. -/
@[simp] theorem assignCard_emptyAssign (n : Nat) : assignCard (emptyAssign n) = 0 := by
  simp only [assignCard, assignDom_emptyAssign, List.length_nil]

/-- Every partial assignment over `n` variables has cardinality at most `n`. -/
theorem assignCard_le_n {n : Nat} (ρ : PartialAssign n) : assignCard ρ ≤ n := by
  have h := List.length_filter_le (fun v : Fin n => (ρ v).isSome) (List.finRange n)
  simpa only [assignCard, assignDom, List.length_finRange] using h

/-- Sub-assignment (extension) order `ρ₁ ⊆ ρ₂`: every variable assigned in `ρ₁` carries the
same Boolean value in `ρ₂`. -/
def SubAssign {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ (v : Fin n) (b : Bool), ρ₁ v = some b → ρ₂ v = some b

/-- Computable Boolean check for `SubAssign ρ₁ ρ₂`. -/
def subAssignBool {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : Bool :=
  (List.finRange n).all fun v =>
    match ρ₁ v with
    | none => true
    | some b => ρ₂ v == some b

/-- Exact reflection `subAssignBool ρ₁ ρ₂ = true ↔ SubAssign ρ₁ ρ₂`. -/
theorem subAssignBool_eq_true_iff {n : Nat} (ρ₁ ρ₂ : PartialAssign n) :
    subAssignBool ρ₁ ρ₂ = true ↔ SubAssign ρ₁ ρ₂ := by
  simp only [subAssignBool, List.all_eq_true]
  constructor
  · intro h v b hv
    have hv' := h v (List.mem_finRange v)
    rw [hv] at hv'
    exact eq_of_beq hv'
  · intro h v _
    cases hv : ρ₁ v with
    | none => rfl
    | some b => exact beq_iff_eq.mpr (h v b hv)

/-- Computable Boolean equality test on `PartialAssign n`. -/
def partAssignEqBool {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : Bool :=
  (List.finRange n).all fun v => ρ₁ v == ρ₂ v

/-- Exact reflection `partAssignEqBool ρ₁ ρ₂ = true ↔ ρ₁ = ρ₂`. -/
theorem partAssignEqBool_eq_true_iff {n : Nat} (ρ₁ ρ₂ : PartialAssign n) :
    partAssignEqBool ρ₁ ρ₂ = true ↔ ρ₁ = ρ₂ := by
  simp only [partAssignEqBool, List.all_eq_true, beq_iff_eq]
  exact ⟨fun h => funext fun v => h v (List.mem_finRange v), fun h v _ => congrFun h v⟩

/-- Reflexivity of `SubAssign`. -/
theorem SubAssign.refl {n : Nat} (ρ : PartialAssign n) : SubAssign ρ ρ :=
  fun _ _ h => h

/-- Transitivity of `SubAssign`. -/
theorem SubAssign.trans {n : Nat} {ρ₁ ρ₂ ρ₃ : PartialAssign n}
    (h₁₂ : SubAssign ρ₁ ρ₂) (h₂₃ : SubAssign ρ₂ ρ₃) : SubAssign ρ₁ ρ₃ :=
  fun v b h => h₂₃ v b (h₁₂ v b h)

/-- Antisymmetry of `SubAssign`. -/
theorem SubAssign.antisymm {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (h₁₂ : SubAssign ρ₁ ρ₂) (h₂₁ : SubAssign ρ₂ ρ₁) : ρ₁ = ρ₂ := by
  funext v
  cases h₁ : ρ₁ v with
  | none =>
      cases h₂ : ρ₂ v with
      | none => rfl
      | some b =>
          have := h₂₁ v b h₂
          rw [h₁] at this
          cases this
  | some b =>
      exact (h₁₂ v b h₁).symm

/-- `emptyAssign n` is a sub-assignment of every `ρ : PartialAssign n`. -/
theorem emptyAssign_subAssign {n : Nat} (ρ : PartialAssign n) :
    SubAssign (emptyAssign n) ρ :=
  fun _ _ h => by cases h

/-- Domain inclusion under `SubAssign`: `SubAssign ρ₁ ρ₂ → ∀ v ∈ assignDom ρ₁, v ∈ assignDom ρ₂`. -/
theorem assignDom_subset_of_subAssign {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (hsub : SubAssign ρ₁ ρ₂) : ∀ v ∈ assignDom ρ₁, v ∈ assignDom ρ₂ := by
  intro v hv
  rw [mem_assignDom_iff] at hv ⊢
  cases h₁ : ρ₁ v with
  | none => rw [h₁] at hv; cases hv
  | some b => rw [hsub v b h₁]; rfl

/-- Domain cardinality is monotone with respect to `SubAssign`. -/
theorem assignCard_mono_of_subAssign {n : Nat} {ρ₁ ρ₂ : PartialAssign n}
    (hsub : SubAssign ρ₁ ρ₂) : assignCard ρ₁ ≤ assignCard ρ₂ :=
  nodup_length_le_of_subset (assignDom ρ₁) (assignDom ρ₂) (assignDom_nodup ρ₁)
    (assignDom_subset_of_subAssign hsub)

/-- Setting `v ↦ b` when `ρ v = some b` leaves `ρ` unchanged. -/
theorem assignSet_eq_self_of_some {n : Nat} {ρ : PartialAssign n} {v : Fin n} {b : Bool}
    (h : ρ v = some b) : assignSet ρ v b = ρ := by
  funext u
  by_cases huv : u = v
  · subst huv; simp only [assignSet_self, h]
  · simp only [assignSet_ne ρ huv]

/-- Setting `v ↦ b` when `ρ v = none` extends `ρ` (`SubAssign ρ (assignSet ρ v b)`). -/
theorem subAssign_assignSet_of_none {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (h : ρ v = none) (b : Bool) : SubAssign ρ (assignSet ρ v b) := by
  intro u b' hu
  by_cases huv : u = v
  · subst huv; rw [h] at hu; cases hu
  · rw [assignSet_ne ρ huv]; exact hu

/-- Setting a single variable increases `assignCard` by at most `1`. -/
theorem assignCard_assignSet_le {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) :
    assignCard (assignSet ρ v b) ≤ assignCard ρ + 1 := by
  by_cases hv : v ∈ assignDom ρ
  · have hsub : ∀ u ∈ assignDom (assignSet ρ v b), u ∈ assignDom ρ := by
      intro u hu
      by_cases huv : u = v
      · subst huv; exact hv
      · rw [mem_assignDom_iff, assignSet_ne ρ huv] at hu
        exact (mem_assignDom_iff ρ u).mpr hu
    exact Nat.le_trans
      (nodup_length_le_of_subset _ _ (assignDom_nodup _) hsub)
      (Nat.le_succ _)
  · have hsub : ∀ u ∈ assignDom (assignSet ρ v b), u ∈ v :: assignDom ρ := by
      intro u hu
      by_cases huv : u = v
      · subst huv; exact List.mem_cons_self
      · rw [mem_assignDom_iff, assignSet_ne ρ huv] at hu
        exact List.mem_cons_of_mem v ((mem_assignDom_iff ρ u).mpr hu)
    have hle := nodup_length_le_of_subset _ (v :: assignDom ρ) (assignDom_nodup _) hsub
    simpa only [assignCard, List.length_cons] using hle

/-- Exact cardinality increment when assigning a previously unassigned variable `ρ v = none`. -/
theorem assignCard_assignSet_of_none {n : Nat} {ρ : PartialAssign n} {v : Fin n}
    (h : ρ v = none) (b : Bool) :
    assignCard (assignSet ρ v b) = assignCard ρ + 1 := by
  have hv_not : v ∉ assignDom ρ := by
    rw [mem_assignDom_iff, h]; decide
  have hnd : (v :: assignDom ρ).Nodup :=
    List.nodup_cons.mpr ⟨hv_not, assignDom_nodup ρ⟩
  have hsub : ∀ u ∈ v :: assignDom ρ, u ∈ assignDom (assignSet ρ v b) := by
    intro u hu
    rw [mem_assignDom_iff]
    rcases List.mem_cons.mp hu with rfl | hmem
    · rw [assignSet_self]; rfl
    · have hne : u ≠ v := fun heq => hv_not (heq ▸ hmem)
      rw [assignSet_ne ρ hne]
      exact (mem_assignDom_iff ρ u).mp hmem
  have hge := nodup_length_le_of_subset (v :: assignDom ρ) _ hnd hsub
  have hle := assignCard_assignSet_le ρ v b
  simp only [List.length_cons, assignCard] at hge hle ⊢
  omega

/-- Restrict partial assignment `ρ` to variables appearing in list `S`. -/
def assignRestrict {n : Nat} (ρ : PartialAssign n) (S : List (Fin n)) : PartialAssign n :=
  fun v => if memBool v S then ρ v else none

/-- `assignRestrict ρ S` is always a sub-assignment of `ρ`. -/
theorem assignRestrict_subAssign {n : Nat} (ρ : PartialAssign n) (S : List (Fin n)) :
    SubAssign (assignRestrict ρ S) ρ := by
  intro v b hv
  dsimp only [assignRestrict] at hv
  split_ifs at hv with hm
  · exact hv

/-- Evaluating `assignRestrict ρ S` at `v ∈ S` returns `ρ v`. -/
theorem assignRestrict_of_mem {n : Nat} (ρ : PartialAssign n) {S : List (Fin n)} {v : Fin n}
    (hv : v ∈ S) : assignRestrict ρ S v = ρ v := by
  dsimp only [assignRestrict]
  rw [memBool_true_iff.mpr hv]
  rfl

/-- Evaluating `assignRestrict ρ S` at `v ∉ S` returns `none`. -/
theorem assignRestrict_of_not_mem {n : Nat} (ρ : PartialAssign n) {S : List (Fin n)} {v : Fin n}
    (hv : v ∉ S) : assignRestrict ρ S v = none := by
  dsimp only [assignRestrict]
  rw [memBool_false_iff.mpr hv]
  rfl

/-- Cardinality of `assignRestrict ρ S` is bounded by `(dedupLits S).length` (and by `S.length`). -/
theorem assignCard_assignRestrict_le_dedup {n : Nat} (ρ : PartialAssign n) (S : List (Fin n)) :
    assignCard (assignRestrict ρ S) ≤ (dedupLits S).length := by
  refine nodup_length_le_of_subset (assignDom (assignRestrict ρ S)) (dedupLits S)
    (assignDom_nodup _) fun v hv => ?_
  rw [mem_assignDom_iff] at hv
  dsimp only [assignRestrict] at hv
  cases hm : memBool v S with
  | false => rw [hm] at hv; cases hv
  | true => exact mem_dedupLits.mpr (memBool_true_iff.mp hm)

/-- Cardinality of `assignRestrict ρ S` is at most `S.length`. -/
theorem assignCard_assignRestrict_le {n : Nat} (ρ : PartialAssign n) (S : List (Fin n)) :
    assignCard (assignRestrict ρ S) ≤ S.length :=
  Nat.le_trans (assignCard_assignRestrict_le_dedup ρ S) (length_dedupLits_le S)

/-- Restricting `ρ` to a variable superset `S` of `c`'s variables preserves `c.falsifiedBy`. -/
theorem falsifiedBy_assignRestrict_of_vars_sub {n : Nat} {ρ : PartialAssign n} {c : Clause n}
    {S : List (Fin n)} (hvars : ∀ lt ∈ c, lt.var ∈ S) (hf : c.falsifiedBy ρ = true) :
    c.falsifiedBy (assignRestrict ρ S) = true := by
  rw [Clause.falsifiedBy_iff] at hf ⊢
  intro lt hlt
  rw [assignRestrict_of_mem ρ (hvars lt hlt)]
  exact hf lt hlt

/-- Local consistency of partial assignment `ρ` with CNF `F`: `ρ` does not falsify any
initial clause `c ∈ F`. -/
def LocallyConsistent {n : Nat} (F : CNF n) (ρ : PartialAssign n) : Prop :=
  CNF.hasFalsifiedClause ρ F = false

/-- Clause-by-clause characterization of `LocallyConsistent F ρ`. -/
theorem locallyConsistent_iff {n : Nat} (F : CNF n) (ρ : PartialAssign n) :
    LocallyConsistent F ρ ↔ ∀ c ∈ F, c.falsifiedBy ρ = false := by
  unfold LocallyConsistent CNF.hasFalsifiedClause
  cases ha : F.any (fun c => c.falsifiedBy ρ) with
  | false =>
      simp only [List.any_eq_false, Bool.not_eq_true] at ha
      exact Iff.intro (fun _ => ha) (fun _ => rfl)
  | true =>
      obtain ⟨c, hcF, hcf⟩ := List.any_eq_true.mp ha
      exact Iff.intro
        (fun h => by cases h)
        (fun hall => by rw [hall c hcF] at hcf; cases hcf)

/-- Downward closure of `LocallyConsistent` under `SubAssign`. -/
theorem locallyConsistent_of_subAssign {n : Nat} {F : CNF n} {ρ₁ ρ₂ : PartialAssign n}
    (hsub : SubAssign ρ₁ ρ₂) (hlc : LocallyConsistent F ρ₂) : LocallyConsistent F ρ₁ := by
  rw [locallyConsistent_iff] at hlc ⊢
  intro c hc
  cases hf : c.falsifiedBy ρ₁ with
  | false => rfl
  | true =>
      have hf₂ := Clause.falsifiedBy_of_sub hsub hf
      rw [hlc c hc] at hf₂
      cases hf₂

/-- `emptyAssign n` is locally consistent with `F` iff the empty clause `[]` is not in `F`. -/
theorem locallyConsistent_emptyAssign_iff {n : Nat} (F : CNF n) :
    LocallyConsistent F (emptyAssign n) ↔ [] ∉ F := by
  rw [locallyConsistent_iff]
  constructor
  · intro h hmem
    have hf := h [] hmem
    have ht : Clause.falsifiedBy (emptyAssign n) ([] : Clause n) = true := rfl
    rw [ht] at hf
    cases hf
  · intro hnin c hc
    cases hf : c.falsifiedBy (emptyAssign n) with
    | false => rfl
    | true =>
        have heq := (Clause.falsifiedBy_emptyAssign_iff c).mp hf
        subst heq
        exact False.elim (hnin hc)

/-! ## Section 2: Cumulative Binomial Bound `binomLe` & Partial-Assignment Enumeration -/

/-- Cumulative binomial coefficient `∑_{j = 0}^m C(n, j)` defined by Pascal's recurrence. -/
def binomLe : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 1
  | n + 1, m + 1 => binomLe n (m + 1) + binomLe n m

/-- `binomLe n 0 = 1`. -/
@[simp] theorem binomLe_zero_right (n : Nat) : binomLe n 0 = 1 := by
  cases n <;> rfl

/-- `binomLe 0 m = 1`. -/
@[simp] theorem binomLe_zero_left (m : Nat) : binomLe 0 m = 1 := by
  cases m <;> rfl

/-- Strictly positive bound `1 ≤ binomLe n m`. -/
theorem one_le_binomLe (n m : Nat) : 1 ≤ binomLe n m := by
  induction n generalizing m with
  | zero => rw [binomLe_zero_left]
  | succ n ih =>
      cases m with
      | zero => rw [binomLe_zero_right]
      | succ m =>
          dsimp only [binomLe]
          have := ih (m + 1)
          omega

/-- Monotonicity `binomLe n m₁ ≤ binomLe n m₂` for `m₁ ≤ m₂`. -/
theorem binomLe_mono_right (n : Nat) {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    binomLe n m₁ ≤ binomLe n m₂ := by
  induction n generalizing m₁ m₂ with
  | zero => simp only [binomLe_zero_left]; exact Nat.le_refl 1
  | succ n ih =>
      cases m₁ with
      | zero =>
          cases m₂ with
          | zero => exact Nat.le_refl 1
          | succ m₂ =>
              rw [binomLe_zero_right]
              dsimp only [binomLe]
              have h1 := ih (m₁ := 0) (m₂ := m₂ + 1) (Nat.zero_le _)
              rw [binomLe_zero_right] at h1
              omega
      | succ m₁ =>
          cases m₂ with
          | zero => omega
          | succ m₂ =>
              dsimp only [binomLe]
              have hle' : m₁ ≤ m₂ := Nat.le_of_succ_le_succ hle
              exact Nat.add_le_add (ih (Nat.succ_le_succ hle')) (ih hle')

/-- Enumerate all order-preserving sublists of `vs` of length at most `m`. -/
def varSublistsLe {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | m + 1, v :: vs => varSublistsLe (m + 1) vs ++ (varSublistsLe m vs).map (v :: ·)

/-- `varSublistsLe 0 vs = [[]]` for every list `vs`. -/
@[simp] theorem varSublistsLe_zero {α : Type} (vs : List α) :
    varSublistsLe 0 vs = [[]] := by
  cases vs <;> rfl

/-- Exact cardinality `(varSublistsLe m vs).length = binomLe vs.length m`. -/
theorem varSublistsLe_length {α : Type} (m : Nat) (vs : List α) :
    (varSublistsLe m vs).length = binomLe vs.length m := by
  induction vs generalizing m with
  | nil =>
      cases m <;> rfl
  | cons v vs ih =>
      cases m with
      | zero => rfl
      | succ m =>
          simp only [varSublistsLe, List.length_append, List.length_map, List.length_cons,
            binomLe, ih (m + 1), ih m]

private theorem varSublistsLe_sublist {α : Type} :
    ∀ {m : Nat} {vs s : List α}, s ∈ varSublistsLe m vs → List.Sublist s vs ∧ s.length ≤ m
  | 0, vs, _, hs => by
      rw [varSublistsLe_zero] at hs
      obtain rfl := List.mem_singleton.mp hs
      exact ⟨List.nil_sublist _, Nat.le_refl 0⟩
  | _ + 1, [], _, hs => by
      obtain rfl := List.mem_singleton.mp hs
      exact ⟨List.nil_sublist _, Nat.zero_le _⟩
  | m + 1, v :: vs, s, hs => by
      rcases List.mem_append.mp hs with hL | hR
      · obtain ⟨hsub, hlen⟩ := varSublistsLe_sublist hL
        exact ⟨List.sublist_cons_of_sublist v hsub, hlen⟩
      · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hR
        obtain ⟨hsub, hlen⟩ := varSublistsLe_sublist hs₀
        exact ⟨List.cons_sublist_cons.mpr hsub, Nat.succ_le_succ hlen⟩

private theorem mem_varSublistsLe_of_sublist {α : Type} :
    ∀ {m : Nat} {vs s : List α}, List.Sublist s vs → s.length ≤ m → s ∈ varSublistsLe m vs
  | 0, vs, s, _, hlen => by
      rw [varSublistsLe_zero]
      have hnil : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      exact List.mem_singleton.mpr rfl
  | _ + 1, [], s, hsub, _ => by
      obtain rfl := List.sublist_nil.mp hsub
      exact List.mem_singleton.mpr rfl
  | m + 1, v :: vs, s, hsub, hlen => by
      cases hsub with
      | cons _ hsub' =>
          exact List.mem_append_left _ (mem_varSublistsLe_of_sublist hsub' hlen)
      | cons_cons _ hsub' =>
          refine List.mem_append_right _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
          exact mem_varSublistsLe_of_sublist hsub' (Nat.le_of_succ_le_succ hlen)

/-- Duplicate-freeness of `varSublistsLe m vs` whenever `vs.Nodup`. -/
theorem varSublistsLe_nodup {α : Type} :
    ∀ (m : Nat) {vs : List α}, vs.Nodup → (varSublistsLe m vs).Nodup
  | 0, vs, _ => by rw [varSublistsLe_zero]; exact List.nodup_singleton []
  | _ + 1, [], _ => List.nodup_singleton []
  | m + 1, v :: vs, hnd => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [varSublistsLe]
      refine List.nodup_append.mpr ⟨varSublistsLe_nodup (m + 1) hvs_nd, ?_, ?_⟩
      · refine List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) (varSublistsLe_nodup m hvs_nd)
      · intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨s₀, _, rfl⟩ := List.mem_map.mp hs₂
        subst heq
        have hsub := (varSublistsLe_sublist hs₁).1
        exact hv_nin (hsub.subset List.mem_cons_self)

/-- Enumerate all `2^{S.length}` partial assignments on `Fin n` with exact variable support `S`. -/
def assignsExactDom {n : Nat} : List (Fin n) → List (PartialAssign n)
  | [] => [emptyAssign n]
  | v :: vs =>
      let rest := assignsExactDom vs
      rest.map (fun ρ => assignSet ρ v false) ++ rest.map (fun ρ => assignSet ρ v true)

/-- Exact length `(assignsExactDom S).length = 2 ^ S.length`. -/
theorem assignsExactDom_length {n : Nat} (S : List (Fin n)) :
    (assignsExactDom (n := n) S).length = 2 ^ S.length := by
  induction S with
  | nil => rfl
  | cons v vs ih =>
      simp only [assignsExactDom, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.pow_succ]
      omega

private theorem assignsExactDom_isSome_iff {n : Nat} :
    ∀ {S : List (Fin n)} {ρ : PartialAssign n},
      ρ ∈ assignsExactDom (n := n) S → ∀ u : Fin n, (ρ u).isSome = true ↔ u ∈ S
  | [], ρ, hmem, u => by
      obtain rfl := List.mem_singleton.mp hmem
      simp only [emptyAssign, Option.isSome_none, Bool.false_eq_true, List.not_mem_nil]
  | v :: vs, ρ, hmem, u => by
      rcases List.mem_append.mp hmem with hF | hT
      · obtain ⟨ρ₀, hρ₀, rfl⟩ := List.mem_map.mp hF
        by_cases huv : u = v
        · subst huv; simp only [assignSet_self, Option.isSome_some, List.mem_cons, true_or]
        · simp only [assignSet_ne ρ₀ huv, assignsExactDom_isSome_iff hρ₀ u, List.mem_cons, huv, false_or]
      · obtain ⟨ρ₀, hρ₀, rfl⟩ := List.mem_map.mp hT
        by_cases huv : u = v
        · subst huv; simp only [assignSet_self, Option.isSome_some, List.mem_cons, true_or]
        · simp only [assignSet_ne ρ₀ huv, assignsExactDom_isSome_iff hρ₀ u, List.mem_cons, huv, false_or]

private theorem assignsExactDom_nodup {n : Nat} :
    ∀ {S : List (Fin n)}, S.Nodup → (assignsExactDom (n := n) S).Nodup
  | [], _ => List.nodup_singleton _
  | v :: vs, hnd => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [assignsExactDom]
      have hinj : ∀ (b : Bool) {ρ₁ ρ₂ : PartialAssign n},
          ρ₁ ∈ assignsExactDom vs → ρ₂ ∈ assignsExactDom vs →
          assignSet ρ₁ v b = assignSet ρ₂ v b → ρ₁ = ρ₂ := by
        intro b ρ₁ ρ₂ h₁ h₂ heq
        funext u
        by_cases huv : u = v
        · subst huv
          have hn₁ : ρ₁ u = none := by
            cases hru : ρ₁ u with
            | none => rfl
            | some _ =>
                have := (assignsExactDom_isSome_iff h₁ u).mp (by rw [hru]; rfl)
                exact False.elim (hv_nin this)
          have hn₂ : ρ₂ u = none := by
            cases hru : ρ₂ u with
            | none => rfl
            | some _ =>
                have := (assignsExactDom_isSome_iff h₂ u).mp (by rw [hru]; rfl)
                exact False.elim (hv_nin this)
          rw [hn₁, hn₂]
        · have hcongr := congrFun heq u
          rwa [assignSet_ne ρ₁ huv, assignSet_ne ρ₂ huv] at hcongr
      have hnd_rec := assignsExactDom_nodup hvs_nd
      have hndF : ((assignsExactDom vs).map (fun ρ => assignSet ρ v false)).Nodup := by
        rw [List.nodup_map_iff_inj_on hnd_rec]
        exact fun x hx y hy h => hinj false hx hy h
      have hndT : ((assignsExactDom vs).map (fun ρ => assignSet ρ v true)).Nodup := by
        rw [List.nodup_map_iff_inj_on hnd_rec]
        exact fun x hx y hy h => hinj true hx hy h
      refine List.nodup_append.mpr ⟨hndF, hndT, ?_⟩
      intro a ha b hb heq
      obtain ⟨ρ₁, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨ρ₂, _, rfl⟩ := List.mem_map.mp hb
      have hval := congrFun heq v
      simp only [assignSet_self] at hval
      cases hval

private theorem mem_assignsExactDom_of_dom {n : Nat} :
    ∀ (S : List (Fin n)), S.Nodup → ∀ (ρ : PartialAssign n),
      (∀ u : Fin n, (ρ u).isSome = true ↔ u ∈ S) → ρ ∈ assignsExactDom S
  | [], _, ρ, hdom => by
      have heq : ρ = emptyAssign n := by
        funext u
        cases hru : ρ u with
        | none => rfl
        | some _ =>
            have := (hdom u).mp (by rw [hru]; rfl)
            cases this
      subst heq
      exact List.mem_singleton_self _
  | v :: vs, hnd, ρ, hdom => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hv_some : (ρ v).isSome = true := (hdom v).mpr List.mem_cons_self
      let ρ₀ : PartialAssign n := fun u => if u = v then none else ρ u
      have hdom₀ : ∀ u : Fin n, (ρ₀ u).isSome = true ↔ u ∈ vs := by
        intro u
        dsimp only [ρ₀]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, hv_nin]
        · simp only [huv, ↓reduceIte, hdom u, List.mem_cons, false_or]
      have hmem₀ := mem_assignsExactDom_of_dom vs hvs_nd ρ₀ hdom₀
      cases hrv : ρ v with
      | none => rw [hrv] at hv_some; cases hv_some
      | some b =>
          have hrestore : assignSet ρ₀ v b = ρ := by
            funext u
            by_cases huv : u = v
            · subst huv; simp only [assignSet_self, hrv]
            · simp only [assignSet_ne ρ₀ huv, ρ₀, huv, ↓reduceIte]
          cases b with
          | false =>
              exact List.mem_append_left _ (List.mem_map.mpr ⟨ρ₀, hmem₀, hrestore⟩)
          | true =>
              exact List.mem_append_right _ (List.mem_map.mpr ⟨ρ₀, hmem₀, hrestore⟩)

/-- Canonical duplicate-free list of all partial assignments over `n` variables of domain
cardinality at most `m`. -/
def allPartAssignsLe (n m : Nat) : List (PartialAssign n) :=
  (varSublistsLe m (List.finRange n)).flatMap assignsExactDom

/-- Exact membership characterization: `ρ ∈ allPartAssignsLe n m ↔ assignCard ρ ≤ m`. -/
theorem mem_allPartAssignsLe_iff {n m : Nat} (ρ : PartialAssign n) :
    ρ ∈ allPartAssignsLe n m ↔ assignCard ρ ≤ m := by
  dsimp only [allPartAssignsLe]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨S, hS, hρ⟩
    obtain ⟨_, hlen⟩ := varSublistsLe_sublist hS
    have hsub : ∀ u ∈ assignDom ρ, u ∈ S := fun u hu =>
      (assignsExactDom_isSome_iff hρ u).mp ((mem_assignDom_iff ρ u).mp hu)
    exact Nat.le_trans (nodup_length_le_of_subset _ S (assignDom_nodup ρ) hsub) hlen
  · intro hle
    have hsub : List.Sublist (assignDom ρ) (List.finRange n) := List.filter_sublist
    refine ⟨assignDom ρ, mem_varSublistsLe_of_sublist hsub hle, ?_⟩
    exact mem_assignsExactDom_of_dom (assignDom ρ) (assignDom_nodup ρ) ρ
      fun u => (mem_assignDom_iff ρ u).symm

private theorem eq_of_sublist_nodup_mem_iff {α : Type} :
    ∀ {vs s₁ s₂ : List α}, vs.Nodup → List.Sublist s₁ vs → List.Sublist s₂ vs →
      (∀ x : α, x ∈ s₁ ↔ x ∈ s₂) → s₁ = s₂
  | [], s₁, s₂, _, hs₁, hs₂, _ => by
      rw [List.sublist_nil.mp hs₁, List.sublist_nil.mp hs₂]
  | v :: vs, s₁, s₂, hnd, hs₁, hs₂, hiff => by
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      cases hs₁ with
      | cons _ hs₁' =>
          cases hs₂ with
          | cons _ hs₂' =>
              exact eq_of_sublist_nodup_mem_iff hvs_nd hs₁' hs₂' hiff
          | cons_cons _ hs₂' =>
              exfalso
              have hv_s₁ := (hiff v).mpr List.mem_cons_self
              exact hv_nin (hs₁'.subset hv_s₁)
      | cons_cons _ hs₁' =>
          cases hs₂ with
          | cons _ hs₂' =>
              exfalso
              have hv_s₂ := (hiff v).mp List.mem_cons_self
              exact hv_nin (hs₂'.subset hv_s₂)
          | cons_cons _ hs₂' =>
              congr 1
              refine eq_of_sublist_nodup_mem_iff hvs_nd hs₁' hs₂' fun x => ?_
              constructor
              · intro hx
                rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem v hx)) with rfl | hx'
                · exact False.elim (hv_nin (hs₁'.subset hx))
                · exact hx'
              · intro hx
                rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem v hx)) with rfl | hx'
                · exact False.elim (hv_nin (hs₂'.subset hx))
                · exact hx'

private theorem nodup_flatMap_disjoint {α β : Type} :
    ∀ {xs : List α} {f : α → List β},
      xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ f x₁ → y ∈ f x₂ → False) →
      (xs.flatMap f).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | x :: xs, f, hnd, hall, hdisj => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr
        ⟨hall x List.mem_cons_self,
         nodup_flatMap_disjoint hxs_nd
           (fun y hy => hall y (List.mem_cons_of_mem x hy))
           (fun x₁ hx₁ x₂ hx₂ hne =>
             hdisj x₁ (List.mem_cons_of_mem x hx₁) x₂ (List.mem_cons_of_mem x hx₂) hne),
         ?_⟩
      intro y₁ hy₁ y₂ hy₂ heq
      subst heq
      obtain ⟨x₂, hx₂, hy₂'⟩ := List.mem_flatMap.mp hy₂
      have hne : x ≠ x₂ := fun he => hx_nin (he ▸ hx₂)
      exact hdisj x List.mem_cons_self x₂ (List.mem_cons_of_mem x hx₂) hne y₁ hy₁ hy₂'

/-- `allPartAssignsLe n m` contains no duplicate partial assignments. -/
theorem allPartAssignsLe_nodup (n m : Nat) : (allPartAssignsLe n m).Nodup := by
  dsimp only [allPartAssignsLe]
  have hnd_fin := List.nodup_finRange n
  refine nodup_flatMap_disjoint (varSublistsLe_nodup m hnd_fin) ?_ ?_
  · intro S hS
    exact assignsExactDom_nodup ((varSublistsLe_sublist hS).1.nodup hnd_fin)
  · intro S₁ hS₁ S₂ hS₂ hne ρ hρ₁ hρ₂
    apply hne
    refine eq_of_sublist_nodup_mem_iff hnd_fin
      (varSublistsLe_sublist hS₁).1 (varSublistsLe_sublist hS₂).1 fun u => ?_
    rw [← assignsExactDom_isSome_iff hρ₁ u, ← assignsExactDom_isSome_iff hρ₂ u]

private theorem length_flatMap_le_mul {α β : Type} (B : Nat) :
    ∀ (xs : List α) (f : α → List β),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ B * xs.length
  | [], _, _ => by simp only [List.flatMap_nil, List.length_nil, Nat.mul_zero]; exact Nat.le_refl 0
  | x :: xs, f, hB => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have hx := hB x List.mem_cons_self
      have hxs := length_flatMap_le_mul B xs f fun y hy => hB y (List.mem_cons_of_mem x hy)
      omega

/-- Exact upper bound `(allPartAssignsLe n m).length ≤ 2 ^ m * binomLe n m`. -/
theorem allPartAssignsLe_length_le (n m : Nat) :
    (allPartAssignsLe n m).length ≤ 2 ^ m * binomLe n m := by
  dsimp only [allPartAssignsLe]
  have hle := length_flatMap_le_mul (2 ^ m) (varSublistsLe m (List.finRange n)) assignsExactDom
    fun S hS => by
      rw [assignsExactDom_length]
      exact Nat.pow_le_pow_right (by decide) (varSublistsLe_sublist hS).2
  rwa [varSublistsLe_length, List.length_finRange] at hle

/-! ## Section 3: `m`-Consistency Families & Operational Existential `m`-Pebble Games -/

/-- An **Atserias–Dalmau `m`-Consistency Family (`KConsistencyFamily F m`)** for `F : CNF n`
(instantiated at `m = k + 1` for width-`k` Resolution): a non-empty set `H` of locally consistent
partial assignments of domain size `≤ m` closed under sub-assignment restriction
(`downward_closed`) and single-variable pebble extension (`forth`). -/
structure KConsistencyFamily {n : Nat} (F : CNF n) (m : Nat) where
  mem : PartialAssign n → Prop
  witness : PartialAssign n
  witness_mem : mem witness
  card_le : ∀ {ρ : PartialAssign n}, mem ρ → assignCard ρ ≤ m
  locally_consistent : ∀ {ρ : PartialAssign n}, mem ρ → LocallyConsistent F ρ
  downward_closed : ∀ {ρ' ρ : PartialAssign n}, mem ρ → SubAssign ρ' ρ → mem ρ'
  forth : ∀ {ρ : PartialAssign n} (v : Fin n),
    mem ρ → assignCard ρ + 1 ≤ m → ∃ b : Bool, mem (assignSet ρ v b)

/-- Every `KConsistencyFamily F m` contains `emptyAssign n`. -/
theorem KConsistencyFamily.emptyAssign_mem {n m : Nat} {F : CNF n}
    (H : KConsistencyFamily F m) : H.mem (emptyAssign n) :=
  H.downward_closed H.witness_mem (emptyAssign_subAssign H.witness)

/-- If `KConsistencyFamily F m` exists, the empty clause `[]` cannot belong to `F`. -/
theorem KConsistencyFamily.nil_not_mem {n m : Nat} {F : CNF n}
    (H : KConsistencyFamily F m) : [] ∉ F :=
  (locallyConsistent_emptyAssign_iff F).mp (H.locally_consistent H.emptyAssign_mem)

/-- Anti-monotonicity in pebble count: any `m₂`-consistency family restricts to an
`m₁`-consistency family whenever `m₁ ≤ m₂`. -/
def KConsistencyFamily.mono {n m₁ m₂ : Nat} {F : CNF n} (hle : m₁ ≤ m₂)
    (H : KConsistencyFamily F m₂) : KConsistencyFamily F m₁ where
  mem ρ := assignCard ρ ≤ m₁ ∧ H.mem ρ
  witness := emptyAssign n
  witness_mem := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le m₁, H.emptyAssign_mem⟩
  card_le h := h.1
  locally_consistent h := H.locally_consistent h.2
  downward_closed h hsub :=
    ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) h.1, H.downward_closed h.2 hsub⟩
  forth v h hcard := by
    obtain ⟨b, hb⟩ := H.forth v h.2 (Nat.le_trans hcard hle)
    exact ⟨b, Nat.le_trans (assignCard_assignSet_le _ v b) hcard, hb⟩

/-- Every satisfiable CNF `F` (`F.eval a = true`) admits an `m`-consistency family for every
pebble budget `m` (consisting of all partial assignments of size `≤ m` agreeing with `a`). -/
def KConsistencyFamily.ofSatisfiable {n : Nat} {F : CNF n} {a : Assignment n}
    (hsat : F.eval a = true) (m : Nat) : KConsistencyFamily F m where
  mem ρ := assignCard ρ ≤ m ∧ ∀ v b, ρ v = some b → a v = b
  witness := emptyAssign n
  witness_mem := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le m, fun _ _ h => by cases h⟩
  card_le h := h.1
  locally_consistent := by
    rintro ρ ⟨_, hagree⟩
    rw [locallyConsistent_iff]
    intro c hc
    have hce : c.eval a = true := (CNF.eval_eq_true_iff F a).mp hsat c hc
    obtain ⟨lt, hlt, hlte⟩ := (Clause.eval_eq_true_iff c a).mp hce
    cases hf : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        have hfalse := (Clause.falsifiedBy_iff ρ c).mp hf lt hlt
        have hav := hagree lt.var (!lt.sign) hfalse
        dsimp only [Lit.eval] at hlte
        rw [hav] at hlte
        cases lt.sign <;> simp at hlte
  downward_closed := by
    rintro ρ' ρ ⟨hcard, hagree⟩ hsub
    exact ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
      fun v b hv => hagree v b (hsub v b hv)⟩
  forth := by
    rintro ρ v ⟨_, hagree⟩ hcard
    refine ⟨a v, Nat.le_trans (assignCard_assignSet_le ρ v (a v)) hcard, ?_⟩
    intro u b hu
    by_cases huv : u = v
    · subst huv
      rw [assignSet_self] at hu
      exact Option.some.inj hu
    · rw [assignSet_ne ρ huv] at hu
      exact hagree u b hu

/-- Enumerate all sub-assignments `ρ' ⊆ ρ` of domain size strictly below `m`
(`assignCard ρ' + 1 ≤ m`, so at least one of the `m` pebbles is free to place). -/
def subAssignsCardLt (n m : Nat) (ρ : PartialAssign n) : List (PartialAssign n) :=
  (allPartAssignsLe n (m - 1)).filter fun ρ' =>
    decide (assignCard ρ' + 1 ≤ m) && subAssignBool ρ' ρ

/-- Exact membership characterization of `subAssignsCardLt n m ρ`. -/
theorem mem_subAssignsCardLt_iff {n m : Nat} (ρ ρ' : PartialAssign n) :
    ρ' ∈ subAssignsCardLt n m ρ ↔ assignCard ρ' + 1 ≤ m ∧ SubAssign ρ' ρ := by
  dsimp only [subAssignsCardLt]
  rw [List.mem_filter, mem_allPartAssignsLe_iff, Bool.and_eq_true, decide_eq_true_eq,
    subAssignBool_eq_true_iff]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩

/-- Operational `r`-round winning predicate `spoilerWinPos F m r ρ` for Spoiler in the
existential `m`-pebble game starting from board `ρ`:
- At `r = 0`, Spoiler has won iff `ρ` already falsifies an initial clause of `F`.
- At `r + 1`, Spoiler wins iff `ρ` already falsifies `F` or Spoiler can lift pebbles to
  some `ρ' ⊆ ρ` with `assignCard ρ' + 1 ≤ m` and pebble a variable `v : Fin n` such that
  Spoiler wins within `r` rounds against both responses `b ∈ {false, true}` of Duplicator. -/
def spoilerWinPos {n : Nat} (F : CNF n) (m : Nat) : Nat → PartialAssign n → Bool
  | 0, ρ => CNF.hasFalsifiedClause ρ F
  | r + 1, ρ =>
      CNF.hasFalsifiedClause ρ F ||
        (subAssignsCardLt n m ρ).any fun ρ' =>
          (List.finRange n).any fun v =>
            spoilerWinPos F m r (assignSet ρ' v false) &&
              spoilerWinPos F m r (assignSet ρ' v true)

/-- Logical characterization of `spoilerWinPos F m (r + 1) ρ = true`. -/
theorem spoilerWinPos_succ_eq_true_iff {n : Nat} (F : CNF n) (m r : Nat) (ρ : PartialAssign n) :
    spoilerWinPos F m (r + 1) ρ = true ↔
      CNF.hasFalsifiedClause ρ F = true ∨
        ∃ ρ' : PartialAssign n, (assignCard ρ' + 1 ≤ m ∧ SubAssign ρ' ρ) ∧
          ∃ v : Fin n,
            spoilerWinPos F m r (assignSet ρ' v false) = true ∧
            spoilerWinPos F m r (assignSet ρ' v true) = true := by
  dsimp only [spoilerWinPos]
  rw [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (hf | ⟨ρ', hmem, hv⟩)
    · exact Or.inl hf
    · obtain ⟨v, _, hboth⟩ := List.any_eq_true.mp hv
      exact Or.inr ⟨ρ', (mem_subAssignsCardLt_iff ρ ρ').mp hmem, v, Bool.and_eq_true _ _ |>.mp hboth⟩
  · rintro (hf | ⟨ρ', hsub, v, hF, hT⟩)
    · exact Or.inl hf
    · refine Or.inr ⟨ρ', (mem_subAssignsCardLt_iff ρ ρ').mpr hsub, ?_⟩
      exact List.any_eq_true.mpr ⟨v, List.mem_finRange v, (Bool.and_eq_true _ _).mpr ⟨hF, hT⟩⟩

/-- Logical characterization of `spoilerWinPos F m (r + 1) ρ = false`. -/
theorem spoilerWinPos_succ_eq_false_iff {n : Nat} (F : CNF n) (m r : Nat) (ρ : PartialAssign n) :
    spoilerWinPos F m (r + 1) ρ = false ↔
      LocallyConsistent F ρ ∧
        ∀ (ρ' : PartialAssign n), assignCard ρ' + 1 ≤ m → SubAssign ρ' ρ →
          ∀ v : Fin n, ∃ b : Bool, spoilerWinPos F m r (assignSet ρ' v b) = false := by
  cases hw : spoilerWinPos F m (r + 1) ρ with
  | false =>
      constructor
      · intro _
        have hnot : ¬ (spoilerWinPos F m (r + 1) ρ = true) := by rw [hw]; decide
        rw [spoilerWinPos_succ_eq_true_iff] at hnot
        refine ⟨?_, fun ρ' hcard hsub v => ?_⟩
        · unfold LocallyConsistent
          cases hf : CNF.hasFalsifiedClause ρ F with
          | false => rfl
          | true => exact False.elim (hnot (Or.inl hf))
        · cases hbF : spoilerWinPos F m r (assignSet ρ' v false) with
          | false => exact ⟨false, hbF⟩
          | true =>
              cases hbT : spoilerWinPos F m r (assignSet ρ' v true) with
              | false => exact ⟨true, hbT⟩
              | true =>
                  exact False.elim (hnot (Or.inr ⟨ρ', ⟨hcard, hsub⟩, v, hbF, hbT⟩))
      · intro _; rfl
  | true =>
      constructor
      · intro h; cases h
      · rintro ⟨hlc, hall⟩
        rcases (spoilerWinPos_succ_eq_true_iff F m r ρ).mp hw with hf | ⟨ρ', ⟨hcard, hsub⟩, v, hF, hT⟩
        · unfold LocallyConsistent at hlc
          rw [hlc] at hf; cases hf
        · obtain ⟨b, hb⟩ := hall ρ' hcard hsub v
          cases b
          · rw [hF] at hb; cases hb
          · rw [hT] at hb; cases hb

/-- Computable Boolean check testing whether Spoiler wins the `m`-pebble game on `F` from
`emptyAssign n` within `r` rounds. -/
def SpoilerWinsInRounds {n : Nat} (F : CNF n) (m r : Nat) : Bool :=
  spoilerWinPos F m r (emptyAssign n)

/-- Spoiler wins the existential `m`-pebble game on `F` if Spoiler forces a falsified
initial clause from `emptyAssign n` within some finite number of rounds `r`. -/
def SpoilerWinsPebbleGame {n : Nat} (F : CNF n) (m : Nat) : Prop :=
  ∃ r : Nat, SpoilerWinsInRounds F m r = true

/-- Duplicator survives all finite horizons `r : Nat` of the existential `m`-pebble game. -/
def DuplicatorSurvivesAllRounds {n : Nat} (F : CNF n) (m : Nat) : Prop :=
  ∀ r : Nat, SpoilerWinsInRounds F m r = false

/-- Explicit stateful/invariant **Duplicator Winning Strategy (`DuplicatorWinningStrategy F m`)**
in the existential `m`-pebble game: a safe position invariant `safe` containing `emptyAssign n`,
closed under pebble lifting (`SubAssign`), locally consistent with `F`, and equipped with a
concrete response function `respond ρ' v : Bool` preserving `safe` whenever `assignCard ρ' + 1 ≤ m`. -/
structure DuplicatorWinningStrategy {n : Nat} (F : CNF n) (m : Nat) where
  safe : PartialAssign n → Prop
  respond : PartialAssign n → Fin n → Bool
  init_safe : safe (emptyAssign n)
  card_le : ∀ {ρ : PartialAssign n}, safe ρ → assignCard ρ ≤ m
  locally_consistent : ∀ {ρ : PartialAssign n}, safe ρ → LocallyConsistent F ρ
  lift_safe : ∀ {ρ' ρ : PartialAssign n}, safe ρ → SubAssign ρ' ρ → safe ρ'
  step_safe : ∀ {ρ' : PartialAssign n} (v : Fin n),
    safe ρ' → assignCard ρ' + 1 ≤ m → safe (assignSet ρ' v (respond ρ' v))

/-- Every `DuplicatorWinningStrategy F m` canonically induces a `KConsistencyFamily F m`. -/
def DuplicatorWinningStrategy.toKConsistencyFamily {n m : Nat} {F : CNF n}
    (S : DuplicatorWinningStrategy F m) : KConsistencyFamily F m where
  mem := S.safe
  witness := emptyAssign n
  witness_mem := S.init_safe
  card_le := S.card_le
  locally_consistent := S.locally_consistent
  downward_closed := S.lift_safe
  forth v h hcard := ⟨S.respond _ v, S.step_safe v h hcard⟩

/-! ## Section 4: Finite Fixed-Point Saturation & Exact Game–Strategy Duality -/

/-- Monotonicity of `spoilerWinPos F m r ρ` in the round budget `r`. -/
theorem spoilerWinPos_mono_round {n : Nat} (F : CNF n) (m : Nat) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → ∀ ρ : PartialAssign n,
      spoilerWinPos F m r₁ ρ = true → spoilerWinPos F m r₂ ρ = true := by
  intro r₁
  induction r₁ with
  | zero =>
      intro r₂ _ ρ h0
      cases r₂ with
      | zero => exact h0
      | succ r₂ =>
          exact (spoilerWinPos_succ_eq_true_iff F m r₂ ρ).mpr (Or.inl h0)
  | succ r₁ ih =>
      intro r₂ hle ρ hs
      cases r₂ with
      | zero => omega
      | succ r₂ =>
          have hle' : r₁ ≤ r₂ := Nat.le_of_succ_le_succ hle
          rcases (spoilerWinPos_succ_eq_true_iff F m r₁ ρ).mp hs with hf | ⟨ρ', hsub, v, hF, hT⟩
          · exact (spoilerWinPos_succ_eq_true_iff F m r₂ ρ).mpr (Or.inl hf)
          · exact (spoilerWinPos_succ_eq_true_iff F m r₂ ρ).mpr
              (Or.inr ⟨ρ', hsub, v, ih hle' _ hF, ih hle' _ hT⟩)

/-- Monotonicity of `spoilerWinPos F m r ρ` under `SubAssign ρ₁ ρ₂`. -/
theorem spoilerWinPos_mono_subAssign {n : Nat} (F : CNF n) (m r : Nat)
    {ρ₁ ρ₂ : PartialAssign n} (hsub : SubAssign ρ₁ ρ₂)
    (h1 : spoilerWinPos F m r ρ₁ = true) : spoilerWinPos F m r ρ₂ = true := by
  cases r with
  | zero =>
      dsimp only [spoilerWinPos] at h1 ⊢
      cases h2 : CNF.hasFalsifiedClause ρ₂ F with
      | true => rfl
      | false =>
          have hlc1 : LocallyConsistent F ρ₁ := locallyConsistent_of_subAssign hsub h2
          unfold LocallyConsistent at hlc1
          rw [hlc1] at h1; cases h1
  | succ r =>
      rcases (spoilerWinPos_succ_eq_true_iff F m r ρ₁).mp h1 with hf | ⟨ρ', ⟨hc, hs'⟩, v, hF, hT⟩
      · cases h2 : CNF.hasFalsifiedClause ρ₂ F with
        | true => exact (spoilerWinPos_succ_eq_true_iff F m r ρ₂).mpr (Or.inl h2)
        | false =>
            have hlc1 : LocallyConsistent F ρ₁ := locallyConsistent_of_subAssign hsub h2
            unfold LocallyConsistent at hlc1
            rw [hlc1] at hf; cases hf
      · exact (spoilerWinPos_succ_eq_true_iff F m r ρ₂).mpr
          (Or.inr ⟨ρ', ⟨hc, hs'.trans hsub⟩, v, hF, hT⟩)

/-- Soundness of `KConsistencyFamily F m` against the operational pebble game: no position
`ρ ∈ H` is ever won by Spoiler in any finite round horizon `r`. -/
theorem kConsistencyFamily_blocks_spoilerWinPos {n m : Nat} {F : CNF n}
    (H : KConsistencyFamily F m) :
    ∀ (r : Nat) {ρ : PartialAssign n}, H.mem ρ → spoilerWinPos F m r ρ = false := by
  intro r
  induction r with
  | zero =>
      intro ρ hmem
      exact H.locally_consistent hmem
  | succ r ih =>
      intro ρ hmem
      rw [spoilerWinPos_succ_eq_false_iff]
      refine ⟨H.locally_consistent hmem, fun ρ' hcard hsub v => ?_⟩
      have hmem' : H.mem ρ' := H.downward_closed hmem hsub
      obtain ⟨b, hb⟩ := H.forth v hmem' hcard
      exact ⟨b, ih hb⟩

private theorem list_any_congr_mem {α : Type} :
    ∀ {xs : List α} {f g : α → Bool},
      (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
      simp only [List.any_cons, h x List.mem_cons_self,
        list_any_congr_mem fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem spoilerWinPos_succ_def {n : Nat} (F : CNF n) (m r : Nat) (ρ : PartialAssign n) :
    spoilerWinPos F m (r + 1) ρ =
      (CNF.hasFalsifiedClause ρ F ||
        (subAssignsCardLt n m ρ).any fun ρ' =>
          (List.finRange n).any fun v =>
            spoilerWinPos F m r (assignSet ρ' v false) &&
              spoilerWinPos F m r (assignSet ρ' v true)) := rfl

private theorem spoilerWinPos_step_of_stabilized {n : Nat} (F : CNF n) (m t : Nat)
    (hstab : ∀ ρ ∈ allPartAssignsLe n m, spoilerWinPos F m (t + 1) ρ = spoilerWinPos F m t ρ) :
    ∀ (d : Nat), ∀ ρ ∈ allPartAssignsLe n m,
      spoilerWinPos F m (t + d + 1) ρ = spoilerWinPos F m (t + d) ρ := by
  intro d
  induction d with
  | zero => exact hstab
  | succ d ih =>
      intro ρ _
      change spoilerWinPos F m ((t + d + 1) + 1) ρ = spoilerWinPos F m ((t + d) + 1) ρ
      rw [spoilerWinPos_succ_def, spoilerWinPos_succ_def]
      congr 1
      refine list_any_congr_mem fun ρ' hρ' => list_any_congr_mem fun v _ => ?_
      have hcard' := ((mem_subAssignsCardLt_iff ρ ρ').mp hρ').1
      have hmemF : assignSet ρ' v false ∈ allPartAssignsLe n m :=
        (mem_allPartAssignsLe_iff _).mpr
          (Nat.le_trans (assignCard_assignSet_le ρ' v false) hcard')
      have hmemT : assignSet ρ' v true ∈ allPartAssignsLe n m :=
        (mem_allPartAssignsLe_iff _).mpr
          (Nat.le_trans (assignCard_assignSet_le ρ' v true) hcard')
      rw [ih (assignSet ρ' v false) hmemF, ih (assignSet ρ' v true) hmemT]

private theorem spoilerWinPos_eq_of_stabilized {n : Nat} (F : CNF n) (m t : Nat)
    (hstab : ∀ ρ ∈ allPartAssignsLe n m, spoilerWinPos F m (t + 1) ρ = spoilerWinPos F m t ρ) :
    ∀ (d : Nat), ∀ ρ ∈ allPartAssignsLe n m,
      spoilerWinPos F m (t + d) ρ = spoilerWinPos F m t ρ := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
      intro ρ hρ
      rw [← Nat.add_assoc, spoilerWinPos_step_of_stabilized F m t hstab d ρ hρ, ih ρ hρ]

private theorem filter_length_le_of_imp {α : Type} :
    ∀ (xs : List α) {p q : α → Bool},
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _, _, _ => Nat.le_refl 0
  | y :: ys, p, q, himp => by
      have hy_imp := himp y List.mem_cons_self
      have hrest := filter_length_le_of_imp ys fun z hz => himp z (List.mem_cons_of_mem y hz)
      cases hpy : p y with
      | false =>
          rw [List.filter_cons_of_neg (by simp [hpy])]
          cases hqy : q y with
          | false => rw [List.filter_cons_of_neg (by simp [hqy])]; exact hrest
          | true =>
              rw [List.filter_cons_of_pos hqy, List.length_cons]
              exact Nat.le_succ_of_le hrest
      | true =>
          have hqy := hy_imp hpy
          rw [List.filter_cons_of_pos hpy, List.filter_cons_of_pos hqy,
            List.length_cons, List.length_cons]
          exact Nat.succ_le_succ hrest

private theorem filter_length_lt_of_imp_and_witness {α : Type} :
    ∀ (xs : List α) {p q : α → Bool},
      (∀ x ∈ xs, p x = true → q x = true) →
      (∃ x₀ ∈ xs, p x₀ = false ∧ q x₀ = true) →
      (xs.filter p).length + 1 ≤ (xs.filter q).length
  | [], _, _, _, ⟨_, hx, _⟩ => nomatch hx
  | x :: xs, p, q, himp, ⟨x₀, hx₀, hp₀, hq₀⟩ => by
      have himp_xs : ∀ y ∈ xs, p y = true → q y = true :=
        fun y hy => himp y (List.mem_cons_of_mem x hy)
      have hle_xs : (xs.filter p).length ≤ (xs.filter q).length :=
        filter_length_le_of_imp xs himp_xs
      rcases List.mem_cons.mp hx₀ with rfl | hmem_xs
      · rw [List.filter_cons_of_neg (by simp [hp₀]), List.filter_cons_of_pos hq₀,
          List.length_cons]
        exact Nat.succ_le_succ hle_xs
      · have ih := filter_length_lt_of_imp_and_witness xs himp_xs ⟨x₀, hmem_xs, hp₀, hq₀⟩
        cases hpx : p x with
        | false =>
            rw [List.filter_cons_of_neg (by simp [hpx])]
            cases hqx : q x with
            | false => rw [List.filter_cons_of_neg (by simp [hqx])]; exact ih
            | true =>
                rw [List.filter_cons_of_pos hqx, List.length_cons]
                exact Nat.le_succ_of_le ih
        | true =>
            have hqx := himp x List.mem_cons_self hpx
            rw [List.filter_cons_of_pos hpx, List.filter_cons_of_pos hqx,
              List.length_cons, List.length_cons]
            exact Nat.succ_le_succ ih

private def roundStabilizedAt {n : Nat} (F : CNF n) (m t : Nat) : Bool :=
  (allPartAssignsLe n m).all fun ρ =>
    spoilerWinPos F m (t + 1) ρ == spoilerWinPos F m t ρ

private theorem roundStabilizedAt_iff {n : Nat} (F : CNF n) (m t : Nat) :
    roundStabilizedAt F m t = true ↔
      ∀ ρ ∈ allPartAssignsLe n m, spoilerWinPos F m (t + 1) ρ = spoilerWinPos F m t ρ := by
  simp only [roundStabilizedAt, List.all_eq_true, beq_iff_eq]

private theorem exists_stabilized_le_length {n : Nat} (F : CNF n) (m : Nat) :
    let R := (allPartAssignsLe n m).length
    ∃ t ≤ R, ∀ ρ ∈ allPartAssignsLe n m,
      spoilerWinPos F m (t + 1) ρ = spoilerWinPos F m t ρ := by
  intro R
  cases hfind : (List.range (R + 1)).find? (roundStabilizedAt F m) with
  | some t =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hlt : t < R + 1 := List.mem_range.mp hmem
      have hst := (roundStabilizedAt_iff F m t).mp (List.find?_some hfind)
      exact ⟨t, Nat.le_of_lt_succ hlt, hst⟩
  | none =>
      exfalso
      have hnone : ∀ t ≤ R, roundStabilizedAt F m t = false := by
        intro t ht
        exact Bool.eq_false_iff.mpr
          (List.find?_eq_none.mp hfind t (List.mem_range.mpr (Nat.lt_succ_of_le ht)))
      have hcount : ∀ k : Nat, k ≤ R + 1 →
          k ≤ ((allPartAssignsLe n m).filter (spoilerWinPos F m k)).length := by
        intro k hk
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
            have hk_le : k ≤ R := Nat.le_of_succ_le_succ hk
            have ih_k := ih (Nat.le_of_lt hk)
            have hfalse := hnone k hk_le
            have hex : ∃ ρ ∈ allPartAssignsLe n m,
                spoilerWinPos F m k ρ = false ∧ spoilerWinPos F m (k + 1) ρ = true := by
              unfold roundStabilizedAt at hfalse
              cases hall : (allPartAssignsLe n m).all
                  (fun ρ => spoilerWinPos F m (k + 1) ρ == spoilerWinPos F m k ρ) with
              | true => rw [hall] at hfalse; cases hfalse
              | false =>
                  obtain ⟨ρ, hρ, hneq⟩ := List.all_eq_false.mp hall
                  simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at hneq
                  cases h0 : spoilerWinPos F m k ρ with
                  | false =>
                      cases h1 : spoilerWinPos F m (k + 1) ρ with
                      | false => rw [h0, h1] at hneq; exact False.elim (hneq rfl)
                      | true => exact ⟨ρ, hρ, h0, h1⟩
                  | true =>
                      have h1 := spoilerWinPos_mono_round F m (by omega : k ≤ k + 1) ρ h0
                      rw [h0, h1] at hneq
                      exact False.elim (hneq rfl)
            have hstep := filter_length_lt_of_imp_and_witness (allPartAssignsLe n m)
              (fun ρ _ h0 => spoilerWinPos_mono_round F m (by omega : k ≤ k + 1) ρ h0) hex
            change k + 1 ≤ ((allPartAssignsLe n m).filter (spoilerWinPos F m (k + 1))).length
            omega
      have hbig := hcount (R + 1) (Nat.le_refl _)
      have hcap : ((allPartAssignsLe n m).filter (spoilerWinPos F m (R + 1))).length ≤ R :=
        List.length_filter_le _ _
      omega

/-- Exact fixed-point saturation at `R = (allPartAssignsLe n m).length`: for every position
`ρ` of cardinality `≤ m`, `spoilerWinPos F m (R + 1) ρ = spoilerWinPos F m R ρ`, and every
finite-round win `spoilerWinPos F m r ρ = true` already holds at round `R`. -/
theorem spoilerWinPos_saturates_at_length {n : Nat} (F : CNF n) (m : Nat) :
    let R := (allPartAssignsLe n m).length
    (∀ ρ : PartialAssign n, assignCard ρ ≤ m →
      spoilerWinPos F m (R + 1) ρ = spoilerWinPos F m R ρ) ∧
    (∀ (r : Nat) (ρ : PartialAssign n), assignCard ρ ≤ m →
      spoilerWinPos F m r ρ = true → spoilerWinPos F m R ρ = true) := by
  intro R
  obtain ⟨t, htR, hstab⟩ := exists_stabilized_le_length F m
  have hR_eq : ∀ ρ ∈ allPartAssignsLe n m, spoilerWinPos F m R ρ = spoilerWinPos F m t ρ := by
    intro ρ hρ
    have hsplit : R = t + (R - t) := (Nat.add_sub_of_le htR).symm
    rw [hsplit]
    exact spoilerWinPos_eq_of_stabilized F m t hstab (R - t) ρ hρ
  have hR1_eq : ∀ ρ ∈ allPartAssignsLe n m,
      spoilerWinPos F m (R + 1) ρ = spoilerWinPos F m t ρ := by
    intro ρ hρ
    have hsplit : R + 1 = t + (R + 1 - t) := by omega
    rw [hsplit]
    exact spoilerWinPos_eq_of_stabilized F m t hstab (R + 1 - t) ρ hρ
  refine ⟨fun ρ hcard => ?_, fun r ρ hcard hr => ?_⟩
  · have hρ := (mem_allPartAssignsLe_iff ρ).mpr hcard
    rw [hR1_eq ρ hρ, hR_eq ρ hρ]
  · have hρ := (mem_allPartAssignsLe_iff ρ).mpr hcard
    by_cases hrt : r ≤ t
    · have ht_true := spoilerWinPos_mono_round F m hrt ρ hr
      rwa [hR_eq ρ hρ]
    · have hsplit : r = t + (r - t) := by omega
      rw [hsplit, spoilerWinPos_eq_of_stabilized F m t hstab (r - t) ρ hρ] at hr
      rwa [hR_eq ρ hρ]

/-- Bounded-round saturation theorem: Spoiler wins the existential `m`-pebble game on `F`
iff Spoiler wins within `2 ^ m * binomLe n m` rounds. -/
theorem spoiler_wins_iff_bounded_rounds {n : Nat} (F : CNF n) (m : Nat) :
    SpoilerWinsPebbleGame F m ↔
      SpoilerWinsInRounds F m (2 ^ m * binomLe n m) = true := by
  constructor
  · rintro ⟨r, hr⟩
    have hsat := (spoilerWinPos_saturates_at_length F m).2 r (emptyAssign n)
      (by rw [assignCard_emptyAssign]; exact Nat.zero_le m) hr
    exact spoilerWinPos_mono_round F m (allPartAssignsLe_length_le n m) (emptyAssign n) hsat
  · intro hB
    exact ⟨2 ^ m * binomLe n m, hB⟩

/-- Constructive synthesis of the maximal computable `DuplicatorWinningStrategy F m` whenever
Spoiler does not win within `(allPartAssignsLe n m).length` rounds. -/
def maximalDuplicatorStrategy {n m : Nat} (F : CNF n)
    (hsurvive : SpoilerWinsInRounds F m (allPartAssignsLe n m).length = false) :
    DuplicatorWinningStrategy F m :=
  let R := (allPartAssignsLe n m).length
  { safe := fun ρ => assignCard ρ ≤ m ∧ spoilerWinPos F m R ρ = false
    respond := fun ρ' v =>
      if spoilerWinPos F m R (assignSet ρ' v false) == false then false else true
    init_safe := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le m, hsurvive⟩
    card_le := fun h => h.1
    locally_consistent := by
      rintro ρ ⟨hcard, hfalse⟩
      have hfix := (spoilerWinPos_saturates_at_length F m).1 ρ hcard
      rw [hfalse] at hfix
      exact ((spoilerWinPos_succ_eq_false_iff F m R ρ).mp hfix).1
    lift_safe := by
      rintro ρ' ρ ⟨hcard, hfalse⟩ hsub
      refine ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard, ?_⟩
      cases hw' : spoilerWinPos F m R ρ' with
      | false => rfl
      | true =>
          have hw := spoilerWinPos_mono_subAssign F m R hsub hw'
          rw [hfalse] at hw; cases hw
    step_safe := by
      rintro ρ' v ⟨hcard', hfalse'⟩ hlt
      have hfix := (spoilerWinPos_saturates_at_length F m).1 ρ' hcard'
      rw [hfalse'] at hfix
      obtain ⟨_, hall⟩ := (spoilerWinPos_succ_eq_false_iff F m R ρ').mp hfix
      obtain ⟨b, hb⟩ := hall ρ' hlt (SubAssign.refl ρ') v
      cases hF : spoilerWinPos F m R (assignSet ρ' v false) with
      | false =>
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨Nat.le_trans (assignCard_assignSet_le ρ' v false) hlt, hF⟩
      | true =>
          simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
          cases b with
          | false => rw [hF] at hb; cases hb
          | true => exact ⟨Nat.le_trans (assignCard_assignSet_le ρ' v true) hlt, hb⟩ }

/-- Constructive synthesis of the maximal `KConsistencyFamily F m` whenever Spoiler does not
win within `(allPartAssignsLe n m).length` rounds. -/
def maximalKConsistencyFamily {n m : Nat} (F : CNF n)
    (hsurvive : SpoilerWinsInRounds F m (allPartAssignsLe n m).length = false) :
    KConsistencyFamily F m :=
  (maximalDuplicatorStrategy F hsurvive).toKConsistencyFamily

/-- **Exact Game–Strategy Duality (`duplicator_survives_all_rounds_iff_kConsistencyFamily`):**
Over `Fin n`, Duplicator survives all finite horizons of the existential `m`-pebble game on `F`
iff `Nonempty (KConsistencyFamily F m)` (and iff `Nonempty (DuplicatorWinningStrategy F m)`),
strictly within `[propext, Quot.sound]`. -/
theorem duplicator_survives_all_rounds_iff_kConsistencyFamily {n : Nat} (F : CNF n) (m : Nat) :
    (DuplicatorSurvivesAllRounds F m ↔ Nonempty (KConsistencyFamily F m)) ∧
    (Nonempty (DuplicatorWinningStrategy F m) ↔ Nonempty (KConsistencyFamily F m)) := by
  have h1 : DuplicatorSurvivesAllRounds F m → Nonempty (DuplicatorWinningStrategy F m) :=
    fun hall => ⟨maximalDuplicatorStrategy F (hall _)⟩
  have h2 : Nonempty (DuplicatorWinningStrategy F m) → Nonempty (KConsistencyFamily F m) :=
    fun ⟨S⟩ => ⟨S.toKConsistencyFamily⟩
  have h3 : Nonempty (KConsistencyFamily F m) → DuplicatorSurvivesAllRounds F m :=
    fun ⟨H⟩ r => kConsistencyFamily_blocks_spoilerWinPos H r H.emptyAssign_mem
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

/-- **Spoiler Victory & Bounded-Round Duality (`spoiler_wins_pebble_game_duality`):**
For any `F : CNF n` and `k : Nat`, Spoiler wins the existential `(k + 1)`-pebble game iff
`IsEmpty (KConsistencyFamily F (k + 1))` iff Spoiler wins within
`2 ^ (k + 1) * binomLe n (k + 1)` rounds. -/
theorem spoiler_wins_pebble_game_duality {n : Nat} (F : CNF n) (k : Nat) :
    (SpoilerWinsPebbleGame F (k + 1) ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
    (SpoilerWinsPebbleGame F (k + 1) ↔
      SpoilerWinsInRounds F (k + 1) (2 ^ (k + 1) * binomLe n (k + 1)) = true) := by
  refine ⟨?_, spoiler_wins_iff_bounded_rounds F (k + 1)⟩
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun H => ?_⟩
    have hf := kConsistencyFamily_blocks_spoilerWinPos H r H.emptyAssign_mem
    change SpoilerWinsInRounds F (k + 1) r = false at hf
    rw [hr] at hf; cases hf
  · intro hemp
    let R := (allPartAssignsLe n (k + 1)).length
    cases hw : SpoilerWinsInRounds F (k + 1) R with
    | true => exact ⟨R, hw⟩
    | false =>
        exfalso
        exact hemp.false (maximalKConsistencyFamily F hw)

end PNP.ExistentialPebbleConsistencyCore

