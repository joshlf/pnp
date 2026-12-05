/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sublists

/-!
# Vardi–Wolper (`1994`) LTL Syntax, Semantics, Fischer–Ladner Closure, and Elementary Sets

This module establishes the foundational temporal-logic and tableau core of Moshe Y. Vardi and
Pierre Wolper, *"Reasoning about infinite computations"* (*Information and Computation*
115(1):1–37, November 1994, `doi:10.1006/inco.1994.1092`).

## Main Definitions and Results

1. **Concrete Linear Temporal Logic (`LTL AP`):**
   - Primitive constructors `tt` (`⊤`), `atom p`, `neg` (`¬`), `and` (`∧`), `next` (`X`), and
     `untilU` (`U`), together with derived connectives `ff` (`⊥`), `or` (`∨`), `imp` (`→`),
     `eventually` (`F`), `globally` (`G`), and `release` (`R`).
   - Infinite-trace semantics `ltlSat π φ` over `Trace AP := ℕ → Finset AP`, including exact
     derived semantics and the `Until` one-step expansion identity `ltlSat_until_iff_expansion`.
2. **Fischer–Ladner Closure (`flClosure φ`):**
   - Computable subformula enumeration `subformulaList` / `subformulas` and single-negation closure
     `flClosureList` / `flClosure` closed under `LTL.compl`.
   - Exact linear size bound `flClosure_card_le : (flClosure φ).card ≤ 2 * φ.size`.
3. **Maximally Consistent Elementary Sets (`ElementarySet φ`):**
   - Propositional consistency (`tt`, `neg`, `and`) and local `Until` consistency (`ψ₂ ∈ A →
     ψ₁ U ψ₂ ∈ A` and `ψ₁ U ψ₂ ∈ A → ψ₂ ∉ A → ψ₁ ∈ A`), paired with the one-step tableau
     compatibility relation `ElemStep φ A B` enforcing `X`-consistency and the exact `U`-expansion
     identity `ψ₁ U ψ₂ ∈ A ↔ ψ₂ ∈ A ∨ (ψ₁ ∈ A ∧ ψ₁ U ψ₂ ∈ B)`.
   - Computable `Fintype (ElementarySet φ)` enumerated directly from the basis subformulas
     (`atom`, `next`, `untilU`) via `expandBasis`, yielding the exact exponential bound
     `elementarySet_card_le_pow_size : Fintype.card (ElementarySet φ) ≤ 2 ^ φ.size` and fast
     kernel evaluation on concrete formulas.
4. **Trace-to-Elementary-Sequence Soundness (`traceElemSeq`):**
   - Every infinite trace `π` induces a valid sequence `traceElemSeq π φ : ℕ → ElementarySet φ`
     satisfying `ElemAtomMatch`, `ElemStep`, and the Generalized Büchi `Until`-fulfillment
     condition `traceElemSeq_until_fulfilled`.
-/

namespace PNP.VW94LTLAndTableauCore

/-! ## Section 1: LTL Syntax, Derived Connectives, and Structural Measures -/

/-- Concrete syntax of Linear Temporal Logic (`LTL`) over atomic propositions `AP`. -/
inductive LTL (AP : Type) where
  | tt : LTL AP
  | atom : AP → LTL AP
  | neg : LTL AP → LTL AP
  | and : LTL AP → LTL AP → LTL AP
  | next : LTL AP → LTL AP
  | untilU : LTL AP → LTL AP → LTL AP
  deriving DecidableEq

namespace LTL

variable {AP : Type}

/-- Derived falsum `⊥ := ¬⊤`. -/
def ff : LTL AP := .neg .tt

/-- Derived disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : LTL AP) : LTL AP := .neg (.and (.neg φ) (.neg ψ))

/-- Derived implication `φ → ψ := ¬(φ ∧ ¬ψ)`. -/
def imp (φ ψ : LTL AP) : LTL AP := .neg (.and φ (.neg ψ))

/-- Derived eventually operator `F φ := ⊤ U φ`. -/
def eventually (φ : LTL AP) : LTL AP := .untilU .tt φ

/-- Derived globally operator `G φ := ¬F (¬φ)`. -/
def globally (φ : LTL AP) : LTL AP := .neg (.eventually (.neg φ))

/-- Derived release operator `φ R ψ := ¬(¬φ U ¬ψ)`. -/
def release (φ ψ : LTL AP) : LTL AP := .neg (.untilU (.neg φ) (.neg ψ))

/-- AST node count of an `LTL` formula. -/
def size : LTL AP → ℕ
  | .tt => 1
  | .atom _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .next φ => φ.size + 1
  | .untilU φ ψ => φ.size + ψ.size + 1

/-- Every `LTL` formula has positive size. -/
theorem size_pos (φ : LTL AP) : 1 ≤ φ.size := by
  cases φ <;> simp [size]

/-- Temporal operator nesting depth (`X` and `U` layers) of an `LTL` formula. -/
def tempDepth : LTL AP → ℕ
  | .tt => 0
  | .atom _ => 0
  | .neg φ => φ.tempDepth
  | .and φ ψ => max φ.tempDepth ψ.tempDepth
  | .next φ => φ.tempDepth + 1
  | .untilU φ ψ => max φ.tempDepth ψ.tempDepth + 1

/-- Boolean predicate holding iff an `LTL` formula contains no `next` (`X`) operator. -/
def isXFree : LTL AP → Bool
  | .tt => true
  | .atom _ => true
  | .neg φ => φ.isXFree
  | .and φ ψ => φ.isXFree && ψ.isXFree
  | .next _ => false
  | .untilU φ ψ => φ.isXFree && ψ.isXFree

/-- Single-negation involution on non-negated formulas (`~(¬ψ) = ψ`, `~ψ = ¬ψ`). -/
def compl : LTL AP → LTL AP
  | .neg ψ => ψ
  | ψ => .neg ψ

/-- Boolean predicate identifying tableau basis formulas (`atom`, `next`, `untilU`). -/
def isBasis : LTL AP → Bool
  | .atom _ => true
  | .next _ => true
  | .untilU _ _ => true
  | _ => false

/-- Boolean predicate identifying `untilU` formulas. -/
def isUntil : LTL AP → Bool
  | .untilU _ _ => true
  | _ => false

end LTL

/-! ## Section 2: Infinite-Trace Semantics and Derived Identities -/

/-- An infinite computation trace assigns a finite set of holding propositions to each step. -/
abbrev Trace (AP : Type) := ℕ → Finset AP

/-- The `k`-shifted suffix `π[k..]` of an infinite trace `π`. -/
def suffix {AP : Type} (π : Trace AP) (k : ℕ) : Trace AP :=
  fun n => π (k + n)

/-- Shifting by `0` leaves a trace unchanged. -/
@[simp] theorem suffix_zero {AP : Type} (π : Trace AP) : suffix π 0 = π := by
  funext n; simp [suffix]

/-- Iterated suffix shifts add. -/
@[simp] theorem suffix_suffix {AP : Type} (π : Trace AP) (k m : ℕ) :
    suffix (suffix π k) m = suffix π (k + m) := by
  funext n; simp [suffix, Nat.add_assoc]

/-- Standard infinite-trace satisfaction relation `π ⊨ φ` for `LTL`. -/
def ltlSat {AP : Type} (π : Trace AP) : LTL AP → Prop
  | .tt => True
  | .atom p => p ∈ π 0
  | .neg φ => ¬ ltlSat π φ
  | .and φ ψ => ltlSat π φ ∧ ltlSat π ψ
  | .next φ => ltlSat (suffix π 1) φ
  | .untilU φ ψ => ∃ k : ℕ, ltlSat (suffix π k) ψ ∧ ∀ j < k, ltlSat (suffix π j) φ

/-- Semantics of falsum `⊥`. -/
@[simp] theorem ltlSat_ff {AP : Type} (π : Trace AP) : ltlSat π LTL.ff ↔ False := by
  simp [LTL.ff, ltlSat]

/-- Semantics of disjunction `φ ∨ ψ`. -/
theorem ltlSat_or {AP : Type} (π : Trace AP) (φ ψ : LTL AP) :
    ltlSat π (LTL.or φ ψ) ↔ ltlSat π φ ∨ ltlSat π ψ := by
  simp only [LTL.or, ltlSat]
  tauto

/-- Semantics of implication `φ → ψ`. -/
theorem ltlSat_imp {AP : Type} (π : Trace AP) (φ ψ : LTL AP) :
    ltlSat π (LTL.imp φ ψ) ↔ (ltlSat π φ → ltlSat π ψ) := by
  simp only [LTL.imp, ltlSat]
  tauto

/-- Semantics of eventually `F φ`. -/
theorem ltlSat_eventually {AP : Type} (π : Trace AP) (φ : LTL AP) :
    ltlSat π (LTL.eventually φ) ↔ ∃ k : ℕ, ltlSat (suffix π k) φ := by
  simp [LTL.eventually, ltlSat]

/-- Semantics of globally `G φ`. -/
theorem ltlSat_globally {AP : Type} (π : Trace AP) (φ : LTL AP) :
    ltlSat π (LTL.globally φ) ↔ ∀ k : ℕ, ltlSat (suffix π k) φ := by
  simp only [LTL.globally, ltlSat, ltlSat_eventually, not_exists, not_not]

/-- Semantics of release `φ R ψ`: `ψ` holds forever or until `φ ∧ ψ` holds. -/
theorem ltlSat_release {AP : Type} (π : Trace AP) (φ ψ : LTL AP) :
    ltlSat π (LTL.release φ ψ) ↔
      (∀ k : ℕ, ltlSat (suffix π k) ψ) ∨
      (∃ k : ℕ, ltlSat (suffix π k) φ ∧ ∀ j ≤ k, ltlSat (suffix π j) ψ) := by
  simp only [LTL.release, ltlSat]
  constructor
  · intro h
    by_cases hall : ∀ k, ltlSat (suffix π k) ψ
    · exact Or.inl hall
    · right
      push Not at hall
      classical
      let k₀ := Nat.find hall
      have hk₀ : ¬ ltlSat (suffix π k₀) ψ := Nat.find_spec hall
      have hmin : ∀ j < k₀, ltlSat (suffix π j) ψ := fun j hj =>
        Classical.not_not.mp (Nat.find_min hall hj)
      have hexφ : ∃ j < k₀, ltlSat (suffix π j) φ := by
        by_contra hno
        push Not at hno
        exact h ⟨k₀, hk₀, hno⟩
      let j₀ := Nat.find hexφ
      have hj₀ : j₀ < k₀ ∧ ltlSat (suffix π j₀) φ := Nat.find_spec hexφ
      exact ⟨j₀, hj₀.2, fun i hi => hmin i (lt_of_le_of_lt hi hj₀.1)⟩
  · rintro (hall | ⟨k, hkφ, hkψ⟩) ⟨m, hmψ, hmφ⟩
    · exact hmψ (hall m)
    · by_cases hkm : k < m
      · exact hmφ k hkm hkφ
      · exact hmψ (hkψ m (Nat.le_of_not_lt hkm))

/-- One-step `Until` expansion identity: `ψ₁ U ψ₂ ↔ ψ₂ ∨ (ψ₁ ∧ X(ψ₁ U ψ₂))`. -/
theorem ltlSat_until_iff_expansion {AP : Type} (π : Trace AP) (ψ₁ ψ₂ : LTL AP) :
    ltlSat π (.untilU ψ₁ ψ₂) ↔
      ltlSat π ψ₂ ∨ (ltlSat π ψ₁ ∧ ltlSat π (.next (.untilU ψ₁ ψ₂))) := by
  constructor
  · rintro ⟨k, hk, hj⟩
    cases k with
    | zero =>
      left
      simpa using hk
    | succ k' =>
      right
      refine ⟨by simpa using hj 0 (Nat.zero_lt_succ k'), ?_⟩
      refine ⟨k', ?_, ?_⟩
      · simpa [suffix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hk
      · intro i hi
        have := hj (i + 1) (Nat.succ_lt_succ hi)
        simpa [suffix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  · rintro (h2 | ⟨h1, k, hk, hj⟩)
    · exact ⟨0, by simpa using h2, fun j hj => by omega⟩
    · refine ⟨k + 1, ?_, ?_⟩
      · simpa [suffix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hk
      · intro j hjlt
        cases j with
        | zero => simpa using h1
        | succ j' =>
          have := hj j' (Nat.lt_of_succ_lt_succ hjlt)
          simpa [suffix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

/-! ## Section 3: Subformulas and Fischer–Ladner Closure (`flClosure`) -/

section Closure

/-- Raw (possibly duplicated) list of all subformulas of `φ`, with `φ` at the head. -/
def subformulaListRaw {AP : Type} : LTL AP → List (LTL AP)
  | .tt => [.tt]
  | .atom p => [.atom p]
  | .neg ψ => .neg ψ :: subformulaListRaw ψ
  | .and ψ₁ ψ₂ => .and ψ₁ ψ₂ :: (subformulaListRaw ψ₁ ++ subformulaListRaw ψ₂)
  | .next ψ => .next ψ :: subformulaListRaw ψ
  | .untilU ψ₁ ψ₂ => .untilU ψ₁ ψ₂ :: (subformulaListRaw ψ₁ ++ subformulaListRaw ψ₂)

/-- Raw subformula list length equals `φ.size`. -/
theorem subformulaListRaw_length {AP : Type} (φ : LTL AP) : (subformulaListRaw φ).length = φ.size := by
  induction φ with
  | tt => rfl
  | atom _ => rfl
  | neg ψ ih => simp [subformulaListRaw, LTL.size, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [subformulaListRaw, LTL.size, ih₁, ih₂]
  | next ψ ih => simp [subformulaListRaw, LTL.size, ih]
  | untilU ψ₁ ψ₂ ih₁ ih₂ => simp [subformulaListRaw, LTL.size, ih₁, ih₂]

variable {AP : Type} [DecidableEq AP]

/-- Deduplicated computable list of all subformulas of `φ`. -/
def subformulaList (φ : LTL AP) : List (LTL AP) :=
  (subformulaListRaw φ).dedup

/-- Finite set of all subformulas of `φ`. -/
def subformulas (φ : LTL AP) : Finset (LTL AP) :=
  (subformulaList φ).toFinset

/-- Membership in `subformulas φ` equals membership in `subformulaListRaw φ`. -/
theorem mem_subformulas_iff (φ ψ : LTL AP) :
    ψ ∈ subformulas φ ↔ ψ ∈ subformulaListRaw φ := by
  simp [subformulas, subformulaList]

/-- Every formula belongs to its own subformula set. -/
theorem self_mem_subformulas (φ : LTL AP) : φ ∈ subformulas φ := by
  rw [mem_subformulas_iff]
  cases φ <;> simp [subformulaListRaw]

/-- `subformulas φ` is downward closed under immediate negation subformulas. -/
theorem subformulas_closed_neg {φ ψ : LTL AP} (h : .neg ψ ∈ subformulas φ) :
    ψ ∈ subformulas φ := by
  rw [mem_subformulas_iff] at h ⊢
  induction φ with
  | tt => simp [subformulaListRaw] at h
  | atom _ => simp [subformulaListRaw] at h
  | neg χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq; right; exact (mem_subformulas_iff _ _).mp (self_mem_subformulas _)
    · right; exact ih hmem
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · right; left; exact ih₁ h1
    · right; right; exact ih₂ h2
  | next χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq
    · right; exact ih hmem
  | untilU χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · right; left; exact ih₁ h1
    · right; right; exact ih₂ h2

/-- `subformulas φ` is downward closed under `and`. -/
theorem subformulas_closed_and {φ ψ₁ ψ₂ : LTL AP} (h : .and ψ₁ ψ₂ ∈ subformulas φ) :
    ψ₁ ∈ subformulas φ ∧ ψ₂ ∈ subformulas φ := by
  rw [mem_subformulas_iff, mem_subformulas_iff]
  rw [mem_subformulas_iff] at h
  induction φ with
  | tt => simp [subformulaListRaw] at h
  | atom _ => simp [subformulaListRaw] at h
  | neg χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq
    · exact ⟨Or.inr (ih hmem).1, Or.inr (ih hmem).2⟩
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
      exact ⟨Or.inr (Or.inl ((mem_subformulas_iff _ _).mp (self_mem_subformulas _))),
             Or.inr (Or.inr ((mem_subformulas_iff _ _).mp (self_mem_subformulas _)))⟩
    · exact ⟨Or.inr (Or.inl (ih₁ h1).1), Or.inr (Or.inl (ih₁ h1).2)⟩
    · exact ⟨Or.inr (Or.inr (ih₂ h2).1), Or.inr (Or.inr (ih₂ h2).2)⟩
  | next χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq
    · exact ⟨Or.inr (ih hmem).1, Or.inr (ih hmem).2⟩
  | untilU χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · exact ⟨Or.inr (Or.inl (ih₁ h1).1), Or.inr (Or.inl (ih₁ h1).2)⟩
    · exact ⟨Or.inr (Or.inr (ih₂ h2).1), Or.inr (Or.inr (ih₂ h2).2)⟩

/-- `subformulas φ` is downward closed under `next`. -/
theorem subformulas_closed_next {φ ψ : LTL AP} (h : .next ψ ∈ subformulas φ) :
    ψ ∈ subformulas φ := by
  rw [mem_subformulas_iff] at h ⊢
  induction φ with
  | tt => simp [subformulaListRaw] at h
  | atom _ => simp [subformulaListRaw] at h
  | neg χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq
    · right; exact ih hmem
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · right; left; exact ih₁ h1
    · right; right; exact ih₂ h2
  | next χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq; right; exact (mem_subformulas_iff _ _).mp (self_mem_subformulas _)
    · right; exact ih hmem
  | untilU χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · right; left; exact ih₁ h1
    · right; right; exact ih₂ h2

/-- `subformulas φ` is downward closed under `untilU`. -/
theorem subformulas_closed_until {φ ψ₁ ψ₂ : LTL AP} (h : .untilU ψ₁ ψ₂ ∈ subformulas φ) :
    ψ₁ ∈ subformulas φ ∧ ψ₂ ∈ subformulas φ := by
  rw [mem_subformulas_iff, mem_subformulas_iff]
  rw [mem_subformulas_iff] at h
  induction φ with
  | tt => simp [subformulaListRaw] at h
  | atom _ => simp [subformulaListRaw] at h
  | neg χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq
    · exact ⟨Or.inr (ih hmem).1, Or.inr (ih hmem).2⟩
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · exact ⟨Or.inr (Or.inl (ih₁ h1).1), Or.inr (Or.inl (ih₁ h1).2)⟩
    · exact ⟨Or.inr (Or.inr (ih₂ h2).1), Or.inr (Or.inr (ih₂ h2).2)⟩
  | next χ ih =>
    simp only [subformulaListRaw, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · cases heq
    · exact ⟨Or.inr (ih hmem).1, Or.inr (ih hmem).2⟩
  | untilU χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulaListRaw, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
      exact ⟨Or.inr (Or.inl ((mem_subformulas_iff _ _).mp (self_mem_subformulas _))),
             Or.inr (Or.inr ((mem_subformulas_iff _ _).mp (self_mem_subformulas _)))⟩
    · exact ⟨Or.inr (Or.inl (ih₁ h1).1), Or.inr (Or.inl (ih₁ h1).2)⟩
    · exact ⟨Or.inr (Or.inr (ih₂ h2).1), Or.inr (Or.inr (ih₂ h2).2)⟩

/-- Number of distinct subformulas is bounded by `φ.size`. -/
theorem subformulas_card_le_size (φ : LTL AP) : (subformulas φ).card ≤ φ.size := by
  calc (subformulas φ).card
      ≤ (subformulaList φ).length := List.toFinset_card_le _
    _ ≤ (subformulaListRaw φ).length := (List.dedup_sublist _).length_le
    _ = φ.size := subformulaListRaw_length φ

/-- Computable list enumerating the Fischer–Ladner single-negation closure of `φ`. -/
def flClosureList (φ : LTL AP) : List (LTL AP) :=
  (subformulaList φ ++ (subformulaList φ).map LTL.compl).dedup

/-- Fischer–Ladner closure `cl(φ)` of an `LTL` formula `φ`: all subformulas and their single negations. -/
def flClosure (φ : LTL AP) : Finset (LTL AP) :=
  (flClosureList φ).toFinset

/-- Characterization of `flClosure φ` as `subformulas φ ∪ image compl (subformulas φ)`. -/
theorem flClosure_eq_union (φ : LTL AP) :
    flClosure φ = subformulas φ ∪ (subformulas φ).image LTL.compl := by
  ext ψ
  simp [flClosure, flClosureList, subformulas]

/-- Every subformula belongs to `flClosure φ`. -/
theorem subformulas_subset_flClosure (φ : LTL AP) : subformulas φ ⊆ flClosure φ := by
  rw [flClosure_eq_union]
  exact Finset.subset_union_left

/-- Every formula belongs to its own Fischer–Ladner closure. -/
theorem self_mem_flClosure (φ : LTL AP) : φ ∈ flClosure φ :=
  subformulas_subset_flClosure φ (self_mem_subformulas φ)

/-- **Fischer–Ladner Closure Size Bound:** `|flClosure φ| ≤ 2 · size(φ)`. -/
theorem flClosure_card_le (φ : LTL AP) : (flClosure φ).card ≤ 2 * φ.size := by
  rw [flClosure_eq_union]
  calc (subformulas φ ∪ (subformulas φ).image LTL.compl).card
      ≤ (subformulas φ).card + ((subformulas φ).image LTL.compl).card :=
        Finset.card_union_le _ _
    _ ≤ (subformulas φ).card + (subformulas φ).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (subformulas φ).card := by omega
    _ ≤ 2 * φ.size := Nat.mul_le_mul_left 2 (subformulas_card_le_size φ)

/-- `flClosure φ` is closed under single negation `LTL.compl`. -/
theorem compl_mem_flClosure {φ ψ : LTL AP} (h : ψ ∈ flClosure φ) : ψ.compl ∈ flClosure φ := by
  rw [flClosure_eq_union] at h ⊢
  rcases Finset.mem_union.mp h with hsub | himg
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem LTL.compl hsub)
  · rcases Finset.mem_image.mp himg with ⟨θ, hθ, rfl⟩
    cases θ with
    | neg χ =>
      have hχ : χ ∈ subformulas φ := subformulas_closed_neg hθ
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem LTL.compl hχ)
    | tt => exact Finset.mem_union_left _ hθ
    | atom _ => exact Finset.mem_union_left _ hθ
    | and _ _ => exact Finset.mem_union_left _ hθ
    | next _ => exact Finset.mem_union_left _ hθ
    | untilU _ _ => exact Finset.mem_union_left _ hθ

/-- If `¬ψ ∈ flClosure φ`, then `ψ ∈ subformulas φ`. -/
theorem mem_subformulas_of_neg_mem_flClosure {φ ψ : LTL AP} (h : .neg ψ ∈ flClosure φ) :
    ψ ∈ subformulas φ := by
  rw [flClosure_eq_union] at h
  rcases Finset.mem_union.mp h with hsub | himg
  · exact subformulas_closed_neg hsub
  · rcases Finset.mem_image.mp himg with ⟨θ, hθ, heq⟩
    cases θ with
    | neg χ =>
      simp only [LTL.compl] at heq
      rw [heq] at hθ
      exact subformulas_closed_neg (subformulas_closed_neg hθ)
    | tt => cases heq; exact hθ
    | atom _ => cases heq; exact hθ
    | and _ _ => cases heq; exact hθ
    | next _ => cases heq; exact hθ
    | untilU _ _ => cases heq; exact hθ

/-- Any non-negated formula in `flClosure φ` already lies in `subformulas φ`. -/
theorem mem_subformulas_of_nonNeg_mem_flClosure {φ ψ : LTL AP}
    (h : ψ ∈ flClosure φ) (hnn : ∀ χ, ψ ≠ .neg χ) : ψ ∈ subformulas φ := by
  rw [flClosure_eq_union] at h
  rcases Finset.mem_union.mp h with hsub | himg
  · exact hsub
  · rcases Finset.mem_image.mp himg with ⟨θ, hθ, heq⟩
    cases θ with
    | neg χ =>
      simp only [LTL.compl] at heq
      rw [← heq]
      exact subformulas_closed_neg hθ
    | tt => exact absurd heq.symm (hnn _)
    | atom _ => exact absurd heq.symm (hnn _)
    | and _ _ => exact absurd heq.symm (hnn _)
    | next _ => exact absurd heq.symm (hnn _)
    | untilU _ _ => exact absurd heq.symm (hnn _)

/-- If `ψ₁ ∧ ψ₂ ∈ flClosure φ`, then `ψ₁, ψ₂ ∈ subformulas φ`. -/
theorem mem_subformulas_of_and_mem_flClosure {φ ψ₁ ψ₂ : LTL AP} (h : .and ψ₁ ψ₂ ∈ flClosure φ) :
    ψ₁ ∈ subformulas φ ∧ ψ₂ ∈ subformulas φ :=
  subformulas_closed_and (mem_subformulas_of_nonNeg_mem_flClosure h (by intro χ hc; cases hc))

/-- If `X ψ ∈ flClosure φ`, then `ψ ∈ subformulas φ`. -/
theorem mem_subformulas_of_next_mem_flClosure {φ ψ : LTL AP} (h : .next ψ ∈ flClosure φ) :
    ψ ∈ subformulas φ :=
  subformulas_closed_next (mem_subformulas_of_nonNeg_mem_flClosure h (by intro χ hc; cases hc))

/-- If `ψ₁ U ψ₂ ∈ flClosure φ`, then `ψ₁, ψ₂ ∈ subformulas φ`. -/
theorem mem_subformulas_of_until_mem_flClosure {φ ψ₁ ψ₂ : LTL AP}
    (h : .untilU ψ₁ ψ₂ ∈ flClosure φ) :
    ψ₁ ∈ subformulas φ ∧ ψ₂ ∈ subformulas φ :=
  subformulas_closed_until (mem_subformulas_of_nonNeg_mem_flClosure h (by intro χ hc; cases hc))

/-- Computable list of basis subformulas (`atom`, `next`, `untilU`) of `φ`. -/
def basisList (φ : LTL AP) : List (LTL AP) :=
  (subformulaList φ).filter LTL.isBasis

/-- `basisList φ` has no duplicates. -/
theorem basisList_nodup (φ : LTL AP) : (basisList φ).Nodup :=
  (List.nodup_dedup _).filter _

/-- Finite set of basis subformulas (`atom`, `next`, `untilU`) of `φ`. -/
def basisFormulas (φ : LTL AP) : Finset (LTL AP) :=
  (basisList φ).toFinset

/-- `basisFormulas φ ⊆ subformulas φ`. -/
theorem basisFormulas_subset_subformulas (φ : LTL AP) :
    basisFormulas φ ⊆ subformulas φ := by
  intro ψ hψ
  simp only [basisFormulas, basisList, subformulas, List.mem_toFinset, List.mem_filter] at hψ ⊢
  exact hψ.1

/-- `|basisFormulas φ| ≤ φ.size`. -/
theorem basisFormulas_card_le_size (φ : LTL AP) : (basisFormulas φ).card ≤ φ.size :=
  le_trans (Finset.card_le_card (basisFormulas_subset_subformulas φ)) (subformulas_card_le_size φ)

/-- Length of `basisList φ` is bounded by `φ.size`. -/
theorem basisList_length_le_size (φ : LTL AP) : (basisList φ).length ≤ φ.size := by
  calc (basisList φ).length
      ≤ (subformulaList φ).length := List.length_filter_le _ _
    _ ≤ (subformulaListRaw φ).length := (List.dedup_sublist _).length_le
    _ = φ.size := subformulaListRaw_length φ

/-- Computable deduplicated list of all `untilU` subformulas of `φ`. -/
def untilList (φ : LTL AP) : List (LTL AP) :=
  (subformulaList φ).filter LTL.isUntil

/-- `untilList φ` has no duplicates. -/
theorem untilList_nodup (φ : LTL AP) : (untilList φ).Nodup :=
  (List.nodup_dedup _).filter _

/-- Length of `untilList φ` is bounded by `φ.size`. -/
theorem untilList_length_le_size (φ : LTL AP) : (untilList φ).length ≤ φ.size := by
  calc (untilList φ).length
      ≤ (subformulaList φ).length := List.length_filter_le _ _
    _ ≤ (subformulaListRaw φ).length := (List.dedup_sublist _).length_le
    _ = φ.size := subformulaListRaw_length φ

/-- Every element of `untilList φ` is an `untilU` subformula in `subformulas φ`. -/
theorem mem_untilList_iff (φ ψ : LTL AP) :
    ψ ∈ untilList φ ↔ ψ ∈ subformulas φ ∧ ψ.isUntil = true := by
  simp [untilList, subformulas, List.mem_filter]

/-! ## Section 4: Maximally Consistent Elementary Sets (`ElementarySet φ`) -/

/-- Propositional and local `Until` consistency defining an elementary set of `cl(φ)`. -/
structure IsElementary (φ : LTL AP) (A : Finset (LTL AP)) : Prop where
  sub : A ⊆ flClosure φ
  tt_mem : .tt ∈ flClosure φ → .tt ∈ A
  neg_iff : ∀ ψ, .neg ψ ∈ flClosure φ → (.neg ψ ∈ A ↔ ψ ∉ A)
  and_iff : ∀ ψ₁ ψ₂, .and ψ₁ ψ₂ ∈ flClosure φ → (.and ψ₁ ψ₂ ∈ A ↔ ψ₁ ∈ A ∧ ψ₂ ∈ A)
  until_of_right : ∀ ψ₁ ψ₂, .untilU ψ₁ ψ₂ ∈ flClosure φ → ψ₂ ∈ A → .untilU ψ₁ ψ₂ ∈ A
  until_left_of_not_right : ∀ ψ₁ ψ₂, .untilU ψ₁ ψ₂ ∈ flClosure φ →
    .untilU ψ₁ ψ₂ ∈ A → ψ₂ ∉ A → ψ₁ ∈ A

/-- Maximally consistent elementary sets over the Fischer–Ladner closure `cl(φ)`. -/
abbrev ElementarySet (φ : LTL AP) := { A : Finset (LTL AP) // IsElementary φ A }

/-- Recursive Boolean evaluation of any `LTL` formula from a chosen subset `S` of basis formulas. -/
def evalFromBasis (S : Finset (LTL AP)) : LTL AP → Bool
  | .tt => true
  | .atom p => decide (.atom p ∈ S)
  | .neg ψ => !evalFromBasis S ψ
  | .and ψ₁ ψ₂ => evalFromBasis S ψ₁ && evalFromBasis S ψ₂
  | .next ψ => decide (.next ψ ∈ S)
  | .untilU ψ₁ ψ₂ => decide (.untilU ψ₁ ψ₂ ∈ S)

/-- Expands a basis subset `S` to a propositionally consistent subset of `flClosure φ`. -/
def expandBasis (φ : LTL AP) (S : Finset (LTL AP)) : Finset (LTL AP) :=
  (flClosure φ).filter (fun ψ => evalFromBasis S ψ = true)

/-- Executable local `Until`-consistency check on a basis subset `S`. -/
def basisLocalConsistent (φ : LTL AP) (S : Finset (LTL AP)) : Bool :=
  (untilList φ).all fun χ =>
    match χ with
    | .untilU ψ₁ ψ₂ =>
      ((!evalFromBasis S ψ₂) || decide (.untilU ψ₁ ψ₂ ∈ S)) &&
      ((!decide (.untilU ψ₁ ψ₂ ∈ S)) || evalFromBasis S ψ₂ || evalFromBasis S ψ₁)
    | _ => true

/-- On any elementary set `A`, `evalFromBasis (A ∩ basisFormulas φ)` reproduces membership on
`flClosure φ`. -/
theorem evalFromBasis_inter_eq {φ : LTL AP} {A : Finset (LTL AP)} (hA : IsElementary φ A) :
    ∀ ψ ∈ flClosure φ, evalFromBasis (A ∩ basisFormulas φ) ψ = true ↔ ψ ∈ A := by
  intro ψ
  induction ψ with
  | tt =>
    intro hmem
    simp [evalFromBasis, hA.tt_mem hmem]
  | atom p =>
    intro hmem
    have hsub : .atom p ∈ subformulas φ :=
      mem_subformulas_of_nonNeg_mem_flClosure hmem (by intro χ hc; cases hc)
    have hbas : .atom p ∈ basisFormulas φ := by
      rw [basisFormulas, List.mem_toFinset, basisList, List.mem_filter]
      exact ⟨List.mem_toFinset.mp hsub, rfl⟩
    simp [evalFromBasis, hbas]
  | neg χ ih =>
    intro hmem
    have hχ : χ ∈ flClosure φ :=
      subformulas_subset_flClosure φ (mem_subformulas_of_neg_mem_flClosure hmem)
    rw [hA.neg_iff χ hmem]
    simp only [evalFromBasis, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    exact not_congr (ih hχ)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hmem
    have ⟨h₁, h₂⟩ := mem_subformulas_of_and_mem_flClosure hmem
    rw [hA.and_iff ψ₁ ψ₂ hmem]
    simp only [evalFromBasis, Bool.and_eq_true]
    exact and_congr (ih₁ (subformulas_subset_flClosure φ h₁))
      (ih₂ (subformulas_subset_flClosure φ h₂))
  | next χ _ =>
    intro hmem
    have hsub : .next χ ∈ subformulas φ :=
      mem_subformulas_of_nonNeg_mem_flClosure hmem (by intro θ hc; cases hc)
    have hbas : .next χ ∈ basisFormulas φ := by
      rw [basisFormulas, List.mem_toFinset, basisList, List.mem_filter]
      exact ⟨List.mem_toFinset.mp hsub, rfl⟩
    simp [evalFromBasis, hbas]
  | untilU ψ₁ ψ₂ _ _ =>
    intro hmem
    have hsub : .untilU ψ₁ ψ₂ ∈ subformulas φ :=
      mem_subformulas_of_nonNeg_mem_flClosure hmem (by intro θ hc; cases hc)
    have hbas : .untilU ψ₁ ψ₂ ∈ basisFormulas φ := by
      rw [basisFormulas, List.mem_toFinset, basisList, List.mem_filter]
      exact ⟨List.mem_toFinset.mp hsub, rfl⟩
    simp [evalFromBasis, hbas]

/-- Every elementary set `A` is uniquely reconstructed from its basis slice `A ∩ basisFormulas φ`. -/
theorem expandBasis_inter_eq {φ : LTL AP} {A : Finset (LTL AP)} (hA : IsElementary φ A) :
    expandBasis φ (A ∩ basisFormulas φ) = A := by
  ext ψ
  simp only [expandBasis, Finset.mem_filter]
  constructor
  · rintro ⟨hcl, hev⟩
    exact (evalFromBasis_inter_eq hA ψ hcl).mp hev
  · intro hmem
    have hcl : ψ ∈ flClosure φ := hA.sub hmem
    exact ⟨hcl, (evalFromBasis_inter_eq hA ψ hcl).mpr hmem⟩

/-- Every elementary set has a locally consistent basis slice. -/
theorem basisLocalConsistent_of_isElementary {φ : LTL AP} {A : Finset (LTL AP)}
    (hA : IsElementary φ A) : basisLocalConsistent φ (A ∩ basisFormulas φ) = true := by
  simp only [basisLocalConsistent, List.all_eq_true]
  intro χ hχ
  have hmem : χ ∈ subformulas φ ∧ χ.isUntil = true := (mem_untilList_iff φ χ).mp hχ
  cases χ with
  | untilU ψ₁ ψ₂ =>
    have hcl : .untilU ψ₁ ψ₂ ∈ flClosure φ := subformulas_subset_flClosure φ hmem.1
    have ⟨h₁, h₂⟩ := mem_subformulas_of_until_mem_flClosure hcl
    have hcl₁ : ψ₁ ∈ flClosure φ := subformulas_subset_flClosure φ h₁
    have hcl₂ : ψ₂ ∈ flClosure φ := subformulas_subset_flClosure φ h₂
    have hevU := evalFromBasis_inter_eq hA (.untilU ψ₁ ψ₂) hcl
    have hev₁ := evalFromBasis_inter_eq hA ψ₁ hcl₁
    have hev₂ := evalFromBasis_inter_eq hA ψ₂ hcl₂
    simp only [evalFromBasis] at hevU
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · by_cases h2 : evalFromBasis (A ∩ basisFormulas φ) ψ₂ = true
      · right
        exact decide_eq_true_eq.mp (hevU.mpr (hA.until_of_right ψ₁ ψ₂ hcl (hev₂.mp h2)))
      · left
        exact Bool.eq_false_iff.mpr h2
    · by_cases hU : .untilU ψ₁ ψ₂ ∈ A ∩ basisFormulas φ
      · by_cases h2 : evalFromBasis (A ∩ basisFormulas φ) ψ₂ = true
        · left; right; exact h2
        · right
          have h2not : ψ₂ ∉ A := fun h => h2 (hev₂.mpr h)
          exact hev₁.mpr
            (hA.until_left_of_not_right ψ₁ ψ₂ hcl (hevU.mp (by simpa using hU)) h2not)
      · left; left; exact hU
  | tt => simp [LTL.isUntil] at hmem
  | atom _ => simp [LTL.isUntil] at hmem
  | neg _ => simp [LTL.isUntil] at hmem
  | and _ _ => simp [LTL.isUntil] at hmem
  | next _ => simp [LTL.isUntil] at hmem

/-- Any locally consistent basis subset `S` expands to a valid elementary set `expandBasis φ S`. -/
theorem isElementary_expandBasis {φ : LTL AP} {S : Finset (LTL AP)}
    (hcons : basisLocalConsistent φ S = true) : IsElementary φ (expandBasis φ S) where
  sub := Finset.filter_subset _ _
  tt_mem := fun h => Finset.mem_filter.mpr ⟨h, rfl⟩
  neg_iff := fun ψ h => by
    have hψ : ψ ∈ flClosure φ :=
      subformulas_subset_flClosure φ (mem_subformulas_of_neg_mem_flClosure h)
    simp [expandBasis, h, hψ, evalFromBasis]
  and_iff := fun ψ₁ ψ₂ h => by
    have ⟨h₁, h₂⟩ := mem_subformulas_of_and_mem_flClosure h
    simp [expandBasis, h, subformulas_subset_flClosure φ h₁, subformulas_subset_flClosure φ h₂,
      evalFromBasis]
  until_of_right := fun ψ₁ ψ₂ h h2 => by
    have hsub : .untilU ψ₁ ψ₂ ∈ subformulas φ :=
      mem_subformulas_of_nonNeg_mem_flClosure h (by intro χ hc; cases hc)
    have hin : .untilU ψ₁ ψ₂ ∈ untilList φ := (mem_untilList_iff φ _).mpr ⟨hsub, rfl⟩
    simp only [basisLocalConsistent, List.all_eq_true] at hcons
    have hc := hcons (.untilU ψ₁ ψ₂) hin
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    have h2ev : evalFromBasis S ψ₂ = true := (Finset.mem_filter.mp h2).2
    have hU : .untilU ψ₁ ψ₂ ∈ S := by
      rcases hc.1 with hf | hmem
      · rw [h2ev] at hf; cases hf
      · exact hmem
    exact Finset.mem_filter.mpr ⟨h, by simp [evalFromBasis, hU]⟩
  until_left_of_not_right := fun ψ₁ ψ₂ h hU h2not => by
    have hsub : .untilU ψ₁ ψ₂ ∈ subformulas φ :=
      mem_subformulas_of_nonNeg_mem_flClosure h (by intro χ hc; cases hc)
    have ⟨h₁, h₂⟩ := subformulas_closed_until hsub
    have hin : .untilU ψ₁ ψ₂ ∈ untilList φ := (mem_untilList_iff φ _).mpr ⟨hsub, rfl⟩
    simp only [basisLocalConsistent, List.all_eq_true] at hcons
    have hc := hcons (.untilU ψ₁ ψ₂) hin
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hc
    have hUin : .untilU ψ₁ ψ₂ ∈ S := by
      have := (Finset.mem_filter.mp hU).2
      simpa [evalFromBasis] using this
    have h2false : evalFromBasis S ψ₂ ≠ true := fun ht =>
      h2not (Finset.mem_filter.mpr ⟨subformulas_subset_flClosure φ h₂, ht⟩)
    have h1ev : evalFromBasis S ψ₁ = true := by
      rcases hc.2 with (hnotU | h2t) | h1t
      · exact absurd hUin hnotU
      · exact absurd h2t h2false
      · exact h1t
    exact Finset.mem_filter.mpr ⟨subformulas_subset_flClosure φ h₁, h1ev⟩

/-- Finite set of locally consistent basis subsets of `φ`. -/
def validBasisFinset (φ : LTL AP) : Finset (Finset (LTL AP)) :=
  (basisFormulas φ).powerset.filter (fun S => basisLocalConsistent φ S = true)

/-- Converts a valid basis subset into its corresponding `ElementarySet φ`. -/
def mkElementaryFromValid (φ : LTL AP) (S : { S // S ∈ validBasisFinset φ }) : ElementarySet φ :=
  ⟨expandBasis φ S.1, isElementary_expandBasis (Finset.mem_filter.mp S.2).2⟩

/-- Computable `Finset` of all elementary sets of `φ`, built from `(basisFormulas φ).powerset`. -/
def elementaryFinset (φ : LTL AP) : Finset (ElementarySet φ) :=
  (validBasisFinset φ).attach.image (mkElementaryFromValid φ)

/-- Every elementary set belongs to `elementaryFinset φ`. -/
theorem mem_elementaryFinset {φ : LTL AP} (A : ElementarySet φ) : A ∈ elementaryFinset φ := by
  simp only [elementaryFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨A.1 ∩ basisFormulas φ, ?_, ?_⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       basisLocalConsistent_of_isElementary A.2⟩
  · exact Subtype.ext (expandBasis_inter_eq A.2)

instance elementarySetFintype (φ : LTL AP) : Fintype (ElementarySet φ) where
  elems := elementaryFinset φ
  complete := mem_elementaryFinset

/-- Sharp cardinality bound: `|ElementarySet φ| ≤ 2 ^ |basisFormulas φ|`. -/
theorem elementarySet_card_le_pow_basis (φ : LTL AP) :
    Fintype.card (ElementarySet φ) ≤ 2 ^ (basisFormulas φ).card := by
  change (elementaryFinset φ).card ≤ 2 ^ (basisFormulas φ).card
  calc (elementaryFinset φ).card
      ≤ (validBasisFinset φ).attach.card := Finset.card_image_le
    _ = (validBasisFinset φ).card := Finset.card_attach
    _ ≤ (basisFormulas φ).powerset.card := Finset.card_filter_le _ _
    _ = 2 ^ (basisFormulas φ).card := Finset.card_powerset _

/-- **Elementary Set Exponential State Bound:** `|ElementarySet φ| ≤ 2 ^ size(φ)`. -/
theorem elementarySet_card_le_pow_size (φ : LTL AP) :
    Fintype.card (ElementarySet φ) ≤ 2 ^ φ.size :=
  le_trans (elementarySet_card_le_pow_basis φ)
    (Nat.pow_le_pow_right (by omega) (basisFormulas_card_le_size φ))

/-! ## Section 5: Tableau Step Consistency (`ElemStep`) and Atom Matching (`ElemAtomMatch`) -/

/-- Atom consistency between an elementary set `A` and a trace letter `σ : Finset AP`. -/
def ElemAtomMatch (φ : LTL AP) (A : ElementarySet φ) (σ : Finset AP) : Prop :=
  ∀ p : AP, .atom p ∈ flClosure φ → (.atom p ∈ A.1 ↔ p ∈ σ)

/-- Computable Boolean checker for `ElemAtomMatch`. -/
def elemAtomMatchBool (φ : LTL AP) (A : ElementarySet φ) (σ : Finset AP) : Bool :=
  (subformulaList φ).all fun χ =>
    match χ with
    | .atom p => decide (.atom p ∈ A.1) == decide (p ∈ σ)
    | _ => true

/-- `elemAtomMatchBool` decides `ElemAtomMatch`. -/
theorem elemAtomMatchBool_iff (φ : LTL AP) (A : ElementarySet φ) (σ : Finset AP) :
    elemAtomMatchBool φ A σ = true ↔ ElemAtomMatch φ A σ := by
  simp only [elemAtomMatchBool, List.all_eq_true, ElemAtomMatch]
  constructor
  · intro h p hp
    have hsub : .atom p ∈ subformulas φ :=
      mem_subformulas_of_nonNeg_mem_flClosure hp (by intro χ hc; cases hc)
    have hmem : .atom p ∈ subformulaList φ := List.mem_toFinset.mp hsub
    have heq := beq_iff_eq.mp (h (.atom p) hmem)
    simpa [decide_eq_true_eq] using congrArg (· = true) heq
  · intro h χ hχ
    cases χ with
    | atom p =>
      have hp : .atom p ∈ flClosure φ :=
        subformulas_subset_flClosure φ (List.mem_toFinset.mpr hχ)
      simpa [beq_iff_eq] using h p hp
    | tt => rfl
    | neg _ => rfl
    | and _ _ => rfl
    | next _ => rfl
    | untilU _ _ => rfl

/-- One-step tableau compatibility `ElemStep φ A B`: enforces `X`-consistency and the exact
`U`-expansion identity `ψ₁ U ψ₂ ∈ A ↔ ψ₂ ∈ A ∨ (ψ₁ ∈ A ∧ ψ₁ U ψ₂ ∈ B)`. -/
structure ElemStep (φ : LTL AP) (A B : ElementarySet φ) : Prop where
  next_iff : ∀ ψ, .next ψ ∈ flClosure φ → (.next ψ ∈ A.1 ↔ ψ ∈ B.1)
  until_iff : ∀ ψ₁ ψ₂, .untilU ψ₁ ψ₂ ∈ flClosure φ →
    (.untilU ψ₁ ψ₂ ∈ A.1 ↔ ψ₂ ∈ A.1 ∨ (ψ₁ ∈ A.1 ∧ .untilU ψ₁ ψ₂ ∈ B.1))

/-- Computable Boolean checker for `ElemStep φ A B`. -/
def elemStepBool (φ : LTL AP) (A B : ElementarySet φ) : Bool :=
  (subformulaList φ).all fun χ =>
    match χ with
    | .next ψ => decide (.next ψ ∈ A.1) == decide (ψ ∈ B.1)
    | .untilU ψ₁ ψ₂ =>
      decide (.untilU ψ₁ ψ₂ ∈ A.1) ==
        (decide (ψ₂ ∈ A.1) || (decide (ψ₁ ∈ A.1) && decide (.untilU ψ₁ ψ₂ ∈ B.1)))
    | _ => true

/-- `elemStepBool` decides `ElemStep`. -/
theorem elemStepBool_iff (φ : LTL AP) (A B : ElementarySet φ) :
    elemStepBool φ A B = true ↔ ElemStep φ A B := by
  simp only [elemStepBool, List.all_eq_true]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro ψ hψ
      have hsub : .next ψ ∈ subformulas φ :=
        mem_subformulas_of_nonNeg_mem_flClosure hψ (by intro χ hc; cases hc)
      have heq := beq_iff_eq.mp (h (.next ψ) (List.mem_toFinset.mp hsub))
      simpa [decide_eq_true_eq] using congrArg (· = true) heq
    · intro ψ₁ ψ₂ hu
      have hsub : .untilU ψ₁ ψ₂ ∈ subformulas φ :=
        mem_subformulas_of_nonNeg_mem_flClosure hu (by intro χ hc; cases hc)
      have heq := beq_iff_eq.mp (h (.untilU ψ₁ ψ₂) (List.mem_toFinset.mp hsub))
      simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using congrArg (· = true) heq
  · intro h χ hχ
    have hcl : χ ∈ flClosure φ := subformulas_subset_flClosure φ (List.mem_toFinset.mpr hχ)
    cases χ with
    | next ψ =>
      apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      simpa [decide_eq_true_eq] using h.next_iff ψ hcl
    | untilU ψ₁ ψ₂ =>
      apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h.until_iff ψ₁ ψ₂ hcl
    | tt => rfl
    | atom _ => rfl
    | neg _ => rfl
    | and _ _ => rfl

/-! ## Section 6: Trace-to-Elementary-Sequence Soundness (`traceElemSeq`) -/

/-- The elementary set of formulas in `cl(φ)` satisfied by the `n`-th suffix of trace `π`. -/
noncomputable def traceElemSeq (π : Trace AP) (φ : LTL AP) (n : ℕ) : ElementarySet φ := by
  classical
  refine ⟨(flClosure φ).filter (fun ψ => ltlSat (suffix π n) ψ), ?_⟩
  refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro htt
    exact Finset.mem_filter.mpr ⟨htt, trivial⟩
  · intro ψ hneg
    have hψ : ψ ∈ flClosure φ :=
      subformulas_subset_flClosure φ (mem_subformulas_of_neg_mem_flClosure hneg)
    simp [hneg, hψ, ltlSat]
  · intro ψ₁ ψ₂ hand
    have ⟨h₁, h₂⟩ := mem_subformulas_of_and_mem_flClosure hand
    simp [hand, subformulas_subset_flClosure φ h₁, subformulas_subset_flClosure φ h₂, ltlSat]
  · intro ψ₁ ψ₂ hu h2
    have h2sat : ltlSat (suffix π n) ψ₂ := (Finset.mem_filter.mp h2).2
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    exact (ltlSat_until_iff_expansion (suffix π n) ψ₁ ψ₂).mpr (Or.inl h2sat)
  · intro ψ₁ ψ₂ hu hU h2not
    have ⟨h₁, h₂⟩ := mem_subformulas_of_until_mem_flClosure hu
    have hUsat : ltlSat (suffix π n) (.untilU ψ₁ ψ₂) := (Finset.mem_filter.mp hU).2
    have h2nsat : ¬ ltlSat (suffix π n) ψ₂ := fun hsat =>
      h2not (Finset.mem_filter.mpr ⟨subformulas_subset_flClosure φ h₂, hsat⟩)
    rcases (ltlSat_until_iff_expansion (suffix π n) ψ₁ ψ₂).mp hUsat with h2sat | ⟨h1sat, _⟩
    · exact absurd h2sat h2nsat
    · exact Finset.mem_filter.mpr ⟨subformulas_subset_flClosure φ h₁, h1sat⟩

/-- Membership characterization for `traceElemSeq π φ n`. -/
theorem mem_traceElemSeq (π : Trace AP) (φ : LTL AP) (n : ℕ) (ψ : LTL AP) :
    ψ ∈ (traceElemSeq π φ n).1 ↔ ψ ∈ flClosure φ ∧ ltlSat (suffix π n) ψ := by
  classical
  simp [traceElemSeq]

/-- `traceElemSeq π φ n` matches the atomic propositions at position `π n`. -/
theorem traceElemSeq_atomMatch (π : Trace AP) (φ : LTL AP) (n : ℕ) :
    ElemAtomMatch φ (traceElemSeq π φ n) (π n) := by
  intro p hp
  rw [mem_traceElemSeq]
  simp [hp, ltlSat, suffix]

/-- Consecutive states of `traceElemSeq π φ` satisfy `ElemStep φ`. -/
theorem traceElemSeq_step (π : Trace AP) (φ : LTL AP) (n : ℕ) :
    ElemStep φ (traceElemSeq π φ n) (traceElemSeq π φ (n + 1)) := by
  refine ⟨?_, ?_⟩
  · intro ψ hnext
    have hψ : ψ ∈ flClosure φ :=
      subformulas_subset_flClosure φ (mem_subformulas_of_next_mem_flClosure hnext)
    rw [mem_traceElemSeq, mem_traceElemSeq]
    simp only [hnext, hψ, true_and, ltlSat, suffix_suffix]
  · intro ψ₁ ψ₂ hu
    have ⟨h₁, h₂⟩ := mem_subformulas_of_until_mem_flClosure hu
    have hcl₁ : ψ₁ ∈ flClosure φ := subformulas_subset_flClosure φ h₁
    have hcl₂ : ψ₂ ∈ flClosure φ := subformulas_subset_flClosure φ h₂
    rw [mem_traceElemSeq, mem_traceElemSeq, mem_traceElemSeq, mem_traceElemSeq]
    simp only [hu, hcl₁, hcl₂, true_and]
    rw [ltlSat_until_iff_expansion (suffix π n) ψ₁ ψ₂]
    simp only [ltlSat, suffix_suffix]

/-- Every `Until` obligation in `traceElemSeq π φ` is fulfilled infinitely often (GBA acceptance). -/
theorem traceElemSeq_until_fulfilled (π : Trace AP) (φ : LTL AP)
    {ψ₁ ψ₂ : LTL AP} (hu : .untilU ψ₁ ψ₂ ∈ flClosure φ) (N : ℕ) :
    ∃ n ≥ N, ψ₂ ∈ (traceElemSeq π φ n).1 ∨ .untilU ψ₁ ψ₂ ∉ (traceElemSeq π φ n).1 := by
  by_cases hU : .untilU ψ₁ ψ₂ ∈ (traceElemSeq π φ N).1
  · have hsat : ltlSat (suffix π N) (.untilU ψ₁ ψ₂) := ((mem_traceElemSeq π φ N _).mp hU).2
    rcases hsat with ⟨k, hk, _⟩
    have ⟨_, h₂⟩ := mem_subformulas_of_until_mem_flClosure hu
    refine ⟨N + k, Nat.le_add_right N k, Or.inl ?_⟩
    rw [mem_traceElemSeq]
    refine ⟨subformulas_subset_flClosure φ h₂, ?_⟩
    simpa [suffix_suffix] using hk
  · exact ⟨N, le_rfl, Or.inr hU⟩

end Closure

end PNP.VW94LTLAndTableauCore
