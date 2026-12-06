/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.NormNum

/-!
# Fractional-Permission Partial Heaps and Precise Assertions (O'Hearn 2007 Core)

This module develops the semantic foundation for Concurrent Separation Logic (CSL) following
Peter W. O'Hearn (*Resources, concurrency, and local reasoning*, *Theoretical Computer Science*
**375**(1–3):271–307, May 2007, `doi:10.1016/j.tcs.2006.12.035`), combined with the fractional
permission algebra of Richard Bornat, Cristiano Calcagno, Peter W. O'Hearn, and Matthew J.
Parkinson (2005).

## Main Definitions

- `Perm`, `PermCompat`, `PermAdd`, `Perm.full`, `Perm.half`, `Perm.halve`: Positive rational
  permissions in `(0, 1]` with partial addition `p₁ + p₂ ≤ 1`, arbitrary halving, write-exclusive
  `full = 1`, and concurrent read-sharing `half + half = full`.
- `Cell`, `PHeap`, `HeapCompat`, `HeapAdd`, `SubHeap`, `empHeap`, `singletonHeap`:
  Finite-domain fractional-permission partial heaps forming a cancellative, positive partial
  commutative monoid (PCM) with memory erasure `PHeap.erasePerm : PHeap → Mem`.
- `Expr`, `BExpr`, `SAssn`, `assnEmp`, `ptsTo`, `sepConj`, `sepWand`, `iterSep`, `IndepVar`:
  Expression syntax, semantic separation-logic assertions, separating conjunction `∗`, magic wand,
  iterated separating conjunction over lock sets, and semantic variable independence.
- `Precise`: O'Hearn's precision predicate requiring every containing heap to hold at most one
  subheap satisfying an assertion.

## Main Theorems

- **PCM Laws:** `heapAdd_comm`, `heapAdd_assoc_left`, `heapAdd_assoc_right`,
  `heapAdd_cancel_left`, `heapAdd_cancel_right`, `heapAdd_pos`, `heapAdd_full_left_none`,
  `heapAdd_singleton_half_half`.
- **Precision Closure & Distributivity:** `precise_emp`, `precise_ptsTo`, `precise_sepConj`,
  `precise_iterSep`, `precise_disjoint_or`, `precise_exists_ptsTo_chain`, and
  `precise_sepConj_and_distrib` (`Precise R → ((P ∧ Q) ∗ R ↔ (P ∗ R) ∧ (Q ∗ R))`).
- **Imprecision Witness:** `not_precise_emp_or_ptsTo` proving `emp ∨ (e₁ ↦_π e₂)` is not precise.

## Prior Art & Credit

Concurrent Separation Logic was introduced by Peter W. O'Hearn (CONCUR 2004; TCS 2007) with
denotational action-trace soundness by Stephen Brookes (TCS 2007), fractional permissions by
Bornat–Calcagno–O'Hearn–Parkinson (POPL 2005), and simplified operational soundness by Viktor
Vafeiadis (CONCUR 2011). Rich mechanized CSL frameworks exist in Coq (such as Iris and VST) and
Isabelle/HOL; this module provides a self-contained Lean 4 fractional-permission heap PCM and
precision library tailored to operational CSL soundness and ownership-transfer verification.
-/

namespace PNP.OH07ParallelHeapAndPermCore

/-! ## Section 1: Basic Semantic Types, Stores, and Concrete Machine Memory -/

/-- Heap memory addresses (locations). -/
abbrev Loc := Nat

/-- Runtime integer/pointer values stored in variables and heap cells. -/
abbrev Val := Nat

/-- Program variable identifiers. -/
abbrev Var := Nat

/-- Static lock (resource) identifiers. -/
abbrev LockId := Nat

/-- Program variable store mapping variables to runtime values. -/
abbrev Store := Var → Val

/-- Concrete machine memory mapping heap locations to optional stored values (no ghost permissions). -/
abbrev Mem := Loc → Option Val

/-- Update a store `s` at variable `x` to value `v`. -/
def storeUpdate (s : Store) (x : Var) (v : Val) : Store :=
  fun y => if y = x then v else s y

/-- Updating a store at `x` yields the new value when reading `x`. -/
@[simp] theorem storeUpdate_eq (s : Store) (x : Var) (v : Val) :
    storeUpdate s x v x = v := by
  simp [storeUpdate]

/-- Updating a store at `x` leaves any distinct variable `y ≠ x` unchanged. -/
@[simp] theorem storeUpdate_ne (s : Store) {x y : Var} (v : Val) (h : y ≠ x) :
    storeUpdate s x v y = s y := by
  simp [storeUpdate, h]

/-- Updating a store at `x` with its current value `s x` is the identity. -/
@[simp] theorem storeUpdate_same (s : Store) (x : Var) :
    storeUpdate s x (s x) = s := by
  funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- A second update at the same variable overwrites the first. -/
@[simp] theorem storeUpdate_overwrite (s : Store) (x : Var) (v₁ v₂ : Val) :
    storeUpdate (storeUpdate s x v₁) x v₂ = storeUpdate s x v₂ := by
  funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Updates at distinct variables commute. -/
theorem storeUpdate_comm (s : Store) {x y : Var} (vx vy : Val) (h : x ≠ y) :
    storeUpdate (storeUpdate s x vx) y vy = storeUpdate (storeUpdate s y vy) x vx := by
  funext z
  by_cases hzx : z = x
  · subst hzx; simp [h]
  · by_cases hzy : z = y
    · subst hzy; simp [Ne.symm h]
    · simp [hzx, hzy]

/-- Update concrete machine memory `m` at location `l` to `ov`. -/
def memUpdate (m : Mem) (l : Loc) (ov : Option Val) : Mem :=
  fun l' => if l' = l then ov else m l'

/-- The empty concrete machine memory with no allocated cells. -/
def emptyMem : Mem := fun _ => none

/-- Reading `memUpdate m l ov` at `l` returns `ov`. -/
@[simp] theorem memUpdate_eq (m : Mem) (l : Loc) (ov : Option Val) :
    memUpdate m l ov l = ov := by
  simp [memUpdate]

/-- Reading `memUpdate m l ov` at `l' ≠ l` returns `m l'`. -/
@[simp] theorem memUpdate_ne (m : Mem) {l l' : Loc} (ov : Option Val) (h : l' ≠ l) :
    memUpdate m l ov l' = m l' := by
  simp [memUpdate, h]

/-- Two stores agree outside a finite variable list `xs`. -/
def AgreeOutside (xs : List Var) (s₁ s₂ : Store) : Prop :=
  ∀ x, x ∉ xs → s₁ x = s₂ x

/-- Two variable lists share no common variables. -/
def DisjointVars (xs ys : List Var) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

/-- `AgreeOutside` is reflexive. -/
theorem agreeOutside_refl (xs : List Var) (s : Store) : AgreeOutside xs s s :=
  fun _ _ => rfl

/-- `AgreeOutside` is symmetric. -/
theorem agreeOutside_symm {xs : List Var} {s₁ s₂ : Store} (h : AgreeOutside xs s₁ s₂) :
    AgreeOutside xs s₂ s₁ :=
  fun x hx => (h x hx).symm

/-- `AgreeOutside` is transitive. -/
theorem agreeOutside_trans {xs : List Var} {s₁ s₂ s₃ : Store}
    (h₁ : AgreeOutside xs s₁ s₂) (h₂ : AgreeOutside xs s₂ s₃) :
    AgreeOutside xs s₁ s₃ :=
  fun x hx => (h₁ x hx).trans (h₂ x hx)

/-- `AgreeOutside` is monotone in the excluded variable list. -/
theorem agreeOutside_mono {xs ys : List Var} {s₁ s₂ : Store}
    (hsub : ∀ x, x ∈ xs → x ∈ ys) (h : AgreeOutside xs s₁ s₂) :
    AgreeOutside ys s₁ s₂ :=
  fun x hx => h x (fun hxs => hx (hsub x hxs))

/-! ## Section 2: Fractional Permission Algebra `(0, 1] ∩ ℚ` -/

/-- A fractional permission `π ∈ (0, 1] ∩ ℚ` following Bornat–Calcagno–O'Hearn–Parkinson (2005).
    Any `π > 0` permits concurrent reads; `full = 1` uniquely permits mutation and disposal. -/
structure Perm where
  -- Rational value of the permission fraction.
  val : ℚ
  -- Strictly positive read-permission witness.
  pos : 0 < val
  -- Upper bound ensuring total combined ownership never exceeds `1`.
  le_one : val ≤ 1

/-- Decidable equality on fractional permissions via their underlying rational values. -/
instance : DecidableEq Perm := fun p₁ p₂ =>
  match decEq p₁.val p₂.val with
  | isTrue h => isTrue (by cases p₁; cases p₂; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg Perm.val heq))

/-- Two permissions are equal iff their underlying rationals are equal. -/
@[ext] theorem Perm.ext {p₁ p₂ : Perm} (h : p₁.val = p₂.val) : p₁ = p₂ := by
  cases p₁; cases p₂; cases h; rfl

/-- Full exclusive read/write permission (`1`). -/
def Perm.full : Perm := ⟨1, by norm_num, by norm_num⟩

/-- Half read-only permission (`1/2`), combinable with another `half` to yield `full`. -/
def Perm.half : Perm := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Quarter read-only permission (`1/4`). -/
def Perm.quarter : Perm := ⟨1 / 4, by norm_num, by norm_num⟩

/-- Split any permission `p` into two equal halves `p / 2`. -/
def Perm.halve (p : Perm) : Perm :=
  ⟨p.val / 2, div_pos p.pos (by norm_num), by
    have h2 : (0 : ℚ) < 2 := by norm_num
    have hle : p.val / 2 ≤ p.val := by
      rw [div_le_iff₀ h2]
      have hpos : 0 ≤ p.val := le_of_lt p.pos
      calc p.val = p.val * 1 := (mul_one p.val).symm
        _ ≤ p.val * 2 := mul_le_mul_of_nonneg_left (by norm_num) hpos
    exact le_trans hle p.le_one⟩

/-- Compatibility relation: two permissions may coexist on the same cell iff their sum is `≤ 1`. -/
def PermCompat (p₁ p₂ : Perm) : Prop :=
  p₁.val + p₂.val ≤ 1

/-- `PermCompat` is decidable via rational order comparison. -/
instance (p₁ p₂ : Perm) : Decidable (PermCompat p₁ p₂) :=
  inferInstanceAs (Decidable (p₁.val + p₂.val ≤ 1))

/-- Partial addition relation on fractional permissions. -/
def PermAdd (p₁ p₂ p₃ : Perm) : Prop :=
  p₁.val + p₂.val = p₃.val

/-- `PermAdd` is decidable via rational equality. -/
instance (p₁ p₂ p₃ : Perm) : Decidable (PermAdd p₁ p₂ p₃) :=
  inferInstanceAs (Decidable (p₁.val + p₂.val = p₃.val))

/-- Constructive sum of two compatible fractional permissions. -/
def Perm.add (p₁ p₂ : Perm) (h : PermCompat p₁ p₂) : Perm :=
  ⟨p₁.val + p₂.val, add_pos p₁.pos p₂.pos, h⟩

/-- `Perm.add` satisfies `PermAdd`. -/
theorem permAdd_add (p₁ p₂ : Perm) (h : PermCompat p₁ p₂) :
    PermAdd p₁ p₂ (Perm.add p₁ p₂ h) := rfl

/-- `PermAdd` implies `PermCompat`. -/
theorem permAdd_compat {p₁ p₂ p₃ : Perm} (h : PermAdd p₁ p₂ p₃) : PermCompat p₁ p₂ := by
  unfold PermCompat
  rw [h]
  exact p₃.le_one

/-- `PermCompat` holds iff a permission sum exists. -/
theorem permCompat_iff_exists_add (p₁ p₂ : Perm) :
    PermCompat p₁ p₂ ↔ ∃ p₃, PermAdd p₁ p₂ p₃ :=
  ⟨fun h => ⟨Perm.add p₁ p₂ h, rfl⟩, fun ⟨_, h⟩ => permAdd_compat h⟩

/-- Permission addition is functional (deterministic). -/
theorem permAdd_unique {p₁ p₂ p₃ p₃' : Perm}
    (h₁ : PermAdd p₁ p₂ p₃) (h₂ : PermAdd p₁ p₂ p₃') : p₃ = p₃' :=
  Perm.ext (h₁.symm.trans h₂)

/-- Permission addition is commutative. -/
theorem permAdd_comm {p₁ p₂ p₃ : Perm} (h : PermAdd p₁ p₂ p₃) : PermAdd p₂ p₁ p₃ := by
  unfold PermAdd at *
  rw [add_comm]
  exact h

/-- Permission compatibility is symmetric. -/
theorem permCompat_comm {p₁ p₂ : Perm} (h : PermCompat p₁ p₂) : PermCompat p₂ p₁ := by
  unfold PermCompat at *
  rw [add_comm]
  exact h

/-- Permission addition is associative (left-to-right). -/
theorem permAdd_assoc_left {p₁ p₂ p₃ p₁₂ p : Perm}
    (h₁ : PermAdd p₁ p₂ p₁₂) (h₂ : PermAdd p₁₂ p₃ p) :
    ∃ p₂₃, PermAdd p₂ p₃ p₂₃ ∧ PermAdd p₁ p₂₃ p := by
  have hle : p₂.val + p₃.val ≤ 1 := by
    have hsum : p₁.val + (p₂.val + p₃.val) = p.val := by
      rw [← add_assoc, h₁, h₂]
    have hlt : p₂.val + p₃.val < p.val := by
      rw [← hsum]
      exact lt_add_of_pos_left _ p₁.pos
    exact le_trans (le_of_lt hlt) p.le_one
  refine ⟨Perm.add p₂ p₃ hle, rfl, ?_⟩
  change p₁.val + (p₂.val + p₃.val) = p.val
  rw [← add_assoc, h₁, h₂]

/-- Permission addition is associative (right-to-left). -/
theorem permAdd_assoc_right {p₁ p₂ p₃ p₂₃ p : Perm}
    (h₁ : PermAdd p₂ p₃ p₂₃) (h₂ : PermAdd p₁ p₂₃ p) :
    ∃ p₁₂, PermAdd p₁ p₂ p₁₂ ∧ PermAdd p₁₂ p₃ p := by
  rcases permAdd_assoc_left (permAdd_comm h₁) (permAdd_comm h₂) with ⟨p₁₂, hp₁₂, hp⟩
  exact ⟨p₁₂, permAdd_comm hp₁₂, permAdd_comm hp⟩

/-- Left cancellativity of permission addition. -/
theorem permAdd_cancel_left {p₁ p₂ p₂' p₃ : Perm}
    (h₁ : PermAdd p₁ p₂ p₃) (h₂ : PermAdd p₁ p₂' p₃) : p₂ = p₂' := by
  apply Perm.ext
  exact add_left_cancel (h₁.trans h₂.symm)

/-- Right cancellativity of permission addition. -/
theorem permAdd_cancel_right {p₁ p₁' p₂ p₃ : Perm}
    (h₁ : PermAdd p₁ p₂ p₃) (h₂ : PermAdd p₁' p₂ p₃) : p₁ = p₁' :=
  permAdd_cancel_left (permAdd_comm h₁) (permAdd_comm h₂)

/-- Every permission splits into two equal halves. -/
theorem permAdd_halve (p : Perm) : PermAdd p.halve p.halve p := by
  change p.val / 2 + p.val / 2 = p.val
  exact add_halves p.val

/-- Two half permissions are compatible. -/
theorem permCompat_half_half : PermCompat Perm.half Perm.half := by
  change (1 : ℚ) / 2 + 1 / 2 ≤ 1
  norm_num

/-- Two half permissions sum to full permission (`1/2 + 1/2 = 1`). -/
theorem permAdd_half_half : PermAdd Perm.half Perm.half Perm.full := by
  change (1 : ℚ) / 2 + 1 / 2 = 1
  norm_num

/-- Write exclusivity: `full` is incompatible with every permission `p` (since `1 + p > 1`). -/
theorem not_permCompat_full_left (p : Perm) : ¬ PermCompat Perm.full p := by
  intro h
  have hgt : (1 : ℚ) < 1 + p.val := lt_add_of_pos_right 1 p.pos
  exact not_lt_of_ge h hgt

/-- Symmetric write exclusivity: no permission `p` is compatible with `full`. -/
theorem not_permCompat_full_right (p : Perm) : ¬ PermCompat p Perm.full :=
  fun h => not_permCompat_full_left p (permCompat_comm h)

/-- Any summand in a valid `PermAdd` is strictly less than the sum. -/
theorem permAdd_lt_left {p₁ p₂ p₃ : Perm} (h : PermAdd p₁ p₂ p₃) : p₁.val < p₃.val := by
  rw [← h]
  exact lt_add_of_pos_right p₁.val p₂.pos

/-- Neither summand in a valid `PermAdd` can equal `full`. -/
theorem permAdd_ne_full_left {p₁ p₂ p₃ : Perm} (h : PermAdd p₁ p₂ p₃) : p₁ ≠ Perm.full := by
  intro heq
  subst heq
  exact not_permCompat_full_left p₂ (permAdd_compat h)

/-! ## Section 3: Permission Cells and Finite-Domain Permission-Heap PCM -/

/-- A single heap cell holding a fractional permission and a runtime value. -/
abbrev Cell := Perm × Val

/-- Compatibility of two optional heap cells at the same address:
    if both are present, their permissions must be compatible and their values must agree. -/
def CellCompat : Option Cell → Option Cell → Prop
  | none, _ => True
  | _, none => True
  | some (π₁, v₁), some (π₂, v₂) => PermCompat π₁ π₂ ∧ v₁ = v₂

/-- Partial addition of two optional heap cells at the same address. -/
def CellAdd : Option Cell → Option Cell → Option Cell → Prop
  | none, c, c' => c' = c
  | some c, none, c' => c' = some c
  | some (π₁, v₁), some (π₂, v₂), c' =>
      ∃ π₃, PermAdd π₁ π₂ π₃ ∧ v₁ = v₂ ∧ c' = some (π₃, v₁)

/-- Constructive combination of two compatible optional heap cells. -/
def cellCombine : (c₁ c₂ : Option Cell) → CellCompat c₁ c₂ → Option Cell
  | none, c₂, _ => c₂
  | some c₁, none, _ => some c₁
  | some (π₁, v₁), some (π₂, _), h => some (Perm.add π₁ π₂ h.1, v₁)

/-- `cellCombine` satisfies `CellAdd`. -/
theorem cellAdd_combine (c₁ c₂ : Option Cell) (h : CellCompat c₁ c₂) :
    CellAdd c₁ c₂ (cellCombine c₁ c₂ h) := by
  cases c₁ with
  | none => rfl
  | some p₁ =>
      cases c₂ with
      | none => rfl
      | some p₂ =>
          rcases p₁ with ⟨π₁, v₁⟩
          rcases p₂ with ⟨π₂, v₂⟩
          exact ⟨Perm.add π₁ π₂ h.1, rfl, h.2, rfl⟩

/-- `CellAdd` implies `CellCompat`. -/
theorem cellAdd_compat {c₁ c₂ c : Option Cell} (h : CellAdd c₁ c₂ c) : CellCompat c₁ c₂ := by
  cases c₁ with
  | none => trivial
  | some p₁ =>
      cases c₂ with
      | none => trivial
      | some p₂ =>
          rcases p₁ with ⟨π₁, v₁⟩
          rcases p₂ with ⟨π₂, v₂⟩
          rcases h with ⟨π₃, hadd, hv, _⟩
          exact ⟨permAdd_compat hadd, hv⟩

/-- `CellAdd` is functional (unique result). -/
theorem cellAdd_unique {c₁ c₂ c c' : Option Cell}
    (h₁ : CellAdd c₁ c₂ c) (h₂ : CellAdd c₁ c₂ c') : c = c' := by
  cases c₁ with
  | none => exact h₁.trans h₂.symm
  | some p₁ =>
      cases c₂ with
      | none => exact h₁.trans h₂.symm
      | some p₂ =>
          rcases p₁ with ⟨π₁, v₁⟩
          rcases p₂ with ⟨π₂, v₂⟩
          rcases h₁ with ⟨π₃, hadd₁, _, rfl⟩
          rcases h₂ with ⟨π₃', hadd₂, _, rfl⟩
          rw [permAdd_unique hadd₁ hadd₂]

/-- `CellAdd` is commutative. -/
theorem cellAdd_comm {c₁ c₂ c : Option Cell} (h : CellAdd c₁ c₂ c) : CellAdd c₂ c₁ c := by
  cases c₁ with
  | none => cases c₂ <;> exact h
  | some p₁ =>
      cases c₂ with
      | none => exact h
      | some p₂ =>
          rcases p₁ with ⟨π₁, v₁⟩
          rcases p₂ with ⟨π₂, v₂⟩
          rcases h with ⟨π₃, hadd, hv, rfl⟩
          subst hv
          exact ⟨π₃, permAdd_comm hadd, rfl, rfl⟩

/-- `CellAdd` is associative (left-to-right). -/
theorem cellAdd_assoc_left {c₁ c₂ c₃ c₁₂ c : Option Cell}
    (h₁ : CellAdd c₁ c₂ c₁₂) (h₂ : CellAdd c₁₂ c₃ c) :
    ∃ c₂₃, CellAdd c₂ c₃ c₂₃ ∧ CellAdd c₁ c₂₃ c := by
  cases c₁ with
  | none =>
      subst h₁
      exact ⟨c, h₂, rfl⟩
  | some p₁ =>
      cases c₂ with
      | none =>
          subst h₁
          exact ⟨c₃, rfl, h₂⟩
      | some p₂ =>
          rcases p₁ with ⟨π₁, v₁⟩
          rcases p₂ with ⟨π₂, v₂⟩
          rcases h₁ with ⟨π₁₂, hadd₁₂, hv₁₂, rfl⟩
          subst hv₁₂
          cases c₃ with
          | none =>
              exact ⟨some (π₂, v₁), rfl, ⟨π₁₂, hadd₁₂, rfl, h₂⟩⟩
          | some p₃ =>
              rcases p₃ with ⟨π₃, v₃⟩
              rcases h₂ with ⟨π, hadd, hv₃, rfl⟩
              subst hv₃
              rcases permAdd_assoc_left hadd₁₂ hadd with ⟨π₂₃, h₂₃, h₁₂₃⟩
              exact ⟨some (π₂₃, v₁), ⟨π₂₃, h₂₃, rfl, rfl⟩, ⟨π, h₁₂₃, rfl, rfl⟩⟩

/-- `CellAdd` is associative (right-to-left). -/
theorem cellAdd_assoc_right {c₁ c₂ c₃ c₂₃ c : Option Cell}
    (h₁ : CellAdd c₂ c₃ c₂₃) (h₂ : CellAdd c₁ c₂₃ c) :
    ∃ c₁₂, CellAdd c₁ c₂ c₁₂ ∧ CellAdd c₁₂ c₃ c := by
  rcases cellAdd_assoc_left (cellAdd_comm h₁) (cellAdd_comm h₂) with ⟨c₁₂, hc₁₂, hc⟩
  exact ⟨c₁₂, cellAdd_comm hc₁₂, cellAdd_comm hc⟩

/-- Left cancellativity of `CellAdd`. -/
theorem cellAdd_cancel_left {c₁ c₂ c₂' c : Option Cell}
    (h₁ : CellAdd c₁ c₂ c) (h₂ : CellAdd c₁ c₂' c) : c₂ = c₂' := by
  cases c₁ with
  | none => exact h₁.symm.trans h₂
  | some p₁ =>
      rcases p₁ with ⟨π₁, v₁⟩
      cases c₂ with
      | none =>
          cases c₂' with
          | none => rfl
          | some p₂' =>
              rcases p₂' with ⟨π₂', v₂'⟩
              rcases h₂ with ⟨π₃, hadd, _, hc'⟩
              have hEq : some (π₁, v₁) = some (π₃, v₁) := h₁.symm.trans hc'
              have hπ : π₁ = π₃ := congrArg Prod.fst (Option.some.inj hEq)
              have hlt : π₁.val < π₃.val := permAdd_lt_left hadd
              rw [hπ] at hlt
              exact absurd hlt (lt_irrefl _)
      | some p₂ =>
          rcases p₂ with ⟨π₂, v₂⟩
          cases c₂' with
          | none =>
              rcases h₁ with ⟨π₃, hadd, _, hc⟩
              have hEq : some (π₃, v₁) = some (π₁, v₁) := hc.symm.trans h₂
              have hπ : π₃ = π₁ := congrArg Prod.fst (Option.some.inj hEq)
              have hlt : π₁.val < π₃.val := permAdd_lt_left hadd
              rw [hπ] at hlt
              exact absurd hlt (lt_irrefl _)
          | some p₂' =>
              rcases p₂' with ⟨π₂', v₂'⟩
              rcases h₁ with ⟨π₃, hadd₁, hv₁, hc₁⟩
              rcases h₂ with ⟨π₃', hadd₂, hv₂, hc₂⟩
              have hEq : some (π₃, v₁) = some (π₃', v₁) := hc₁.symm.trans hc₂
              have hπ₃ : π₃ = π₃' := congrArg Prod.fst (Option.some.inj hEq)
              subst hπ₃; subst hv₁; subst hv₂
              rw [permAdd_cancel_left hadd₁ hadd₂]

/-- Right cancellativity of `CellAdd`. -/
theorem cellAdd_cancel_right {c₁ c₁' c₂ c : Option Cell}
    (h₁ : CellAdd c₁ c₂ c) (h₂ : CellAdd c₁' c₂ c) : c₁ = c₁' :=
  cellAdd_cancel_left (cellAdd_comm h₁) (cellAdd_comm h₂)

/-- Positivity of `CellAdd`: if `c₁ ⊕ c₂ = none`, then `c₁ = none` and `c₂ = none`. -/
theorem cellAdd_eq_none {c₁ c₂ : Option Cell} (h : CellAdd c₁ c₂ none) :
    c₁ = none ∧ c₂ = none := by
  cases c₁ with
  | none => exact ⟨rfl, h.symm⟩
  | some p₁ =>
      cases c₂ with
      | none => exact absurd h (by simp [CellAdd])
      | some p₂ =>
          rcases p₁ with ⟨π₁, v₁⟩
          rcases p₂ with ⟨π₂, v₂⟩
          rcases h with ⟨_, _, _, hc⟩
          exact absurd hc (by simp)

/-- Write exclusivity at the cell level: a `full` cell on the left forces `none` on the right. -/
theorem cellAdd_full_left_none {v : Val} {c₂ c : Option Cell}
    (h : CellAdd (some (Perm.full, v)) c₂ c) : c₂ = none ∧ c = some (Perm.full, v) := by
  cases c₂ with
  | none => exact ⟨rfl, h⟩
  | some p₂ =>
      rcases p₂ with ⟨π₂, v₂⟩
      rcases h with ⟨_, hadd, _, _⟩
      exact absurd (permAdd_compat hadd) (not_permCompat_full_left π₂)

/-- Finite-domain fractional-permission partial heap.
    Finiteness guarantees every heap admits a fresh unallocated address for `alloc`. -/
structure PHeap where
  -- Cell map assigning each location an optional `(Perm, Val)` pair.
  map : Loc → Option Cell
  -- Finite-support witness ensuring all locations above some threshold `N` are unallocated.
  finite : ∃ N : Loc, ∀ l, N ≤ l → map l = none

/-- Extensionality for permission heaps: equal cell maps define equal heaps. -/
@[ext] theorem PHeap.ext {h₁ h₂ : PHeap} (h : ∀ l, h₁.map l = h₂.map l) : h₁ = h₂ := by
  cases h₁; cases h₂
  simp only [PHeap.mk.injEq]
  exact funext h

/-- The empty permission heap (`empHeap`). -/
def empHeap : PHeap :=
  ⟨fun _ => none, ⟨0, fun _ _ => rfl⟩⟩

/-- Lookup in `empHeap` is always `none`. -/
@[simp] theorem empHeap_map (l : Loc) : empHeap.map l = none := rfl

/-- Singleton permission heap assigning location `l` permission `π` and value `v`. -/
def singletonHeap (l : Loc) (π : Perm) (v : Val) : PHeap :=
  ⟨fun l' => if l' = l then some (π, v) else none,
   ⟨l + 1, fun l' hge => by
     have hne : l' ≠ l := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self l) hge)
     simp [hne]⟩⟩

/-- Lookup in `singletonHeap l π v` at `l` yields `some (π, v)`. -/
@[simp] theorem singletonHeap_map_eq (l : Loc) (π : Perm) (v : Val) :
    (singletonHeap l π v).map l = some (π, v) := by
  simp [singletonHeap]

/-- Lookup in `singletonHeap l π v` at `l' ≠ l` yields `none`. -/
@[simp] theorem singletonHeap_map_ne {l l' : Loc} (π : Perm) (v : Val) (h : l' ≠ l) :
    (singletonHeap l π v).map l' = none := by
  simp [singletonHeap, h]

/-- A singleton heap is never equal to `empHeap`. -/
theorem singletonHeap_ne_emp (l : Loc) (π : Perm) (v : Val) :
    singletonHeap l π v ≠ empHeap := by
  intro h
  have h0 := congrArg (fun x => x.map l) h
  simp at h0

/-- Allocate or overwrite a cell at location `l` with permission `π` and value `v`. -/
def PHeap.setCell (h : PHeap) (l : Loc) (π : Perm) (v : Val) : PHeap :=
  ⟨fun l' => if l' = l then some (π, v) else h.map l', by
    rcases h.finite with ⟨N, hN⟩
    refine ⟨max N (l + 1), fun l' hge => ?_⟩
    have hne : l' ≠ l := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self l)
      (le_trans (le_max_right N (l + 1)) hge))
    simp [hne, hN l' (le_trans (le_max_left N (l + 1)) hge)]⟩

/-- Mutate location `l` to value `v` with `full` permission. -/
def PHeap.write (h : PHeap) (l : Loc) (v : Val) : PHeap :=
  h.setCell l Perm.full v

/-- Deallocate (free) location `l`, removing its cell from the heap. -/
def PHeap.freeCell (h : PHeap) (l : Loc) : PHeap :=
  ⟨fun l' => if l' = l then none else h.map l', by
    rcases h.finite with ⟨N, hN⟩
    refine ⟨N, fun l' hge => ?_⟩
    by_cases heq : l' = l
    · simp [heq]
    · simp [heq, hN l' hge]⟩

/-- Erase ghost fractional permissions to obtain the concrete machine memory `Mem`. -/
def PHeap.erasePerm (h : PHeap) : Mem :=
  fun l => (h.map l).map Prod.snd

/-- Erasing permissions from `empHeap` yields `emptyMem`. -/
@[simp] theorem erasePerm_empHeap : empHeap.erasePerm = emptyMem := rfl

/-- Erasing permissions from `singletonHeap l π v` yields `memUpdate emptyMem l (some v)`. -/
theorem erasePerm_singletonHeap (l : Loc) (π : Perm) (v : Val) :
    (singletonHeap l π v).erasePerm = memUpdate emptyMem l (some v) := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [PHeap.erasePerm, memUpdate]
  · simp [PHeap.erasePerm, memUpdate, emptyMem, h]

/-- Erasing permissions after `PHeap.write` matches `memUpdate` with `some v`. -/
theorem erasePerm_write (h : PHeap) (l : Loc) (v : Val) :
    (h.write l v).erasePerm = memUpdate h.erasePerm l (some v) := by
  funext l'
  by_cases heq : l' = l
  · subst heq; simp [PHeap.write, PHeap.setCell, PHeap.erasePerm, memUpdate]
  · simp [PHeap.write, PHeap.setCell, PHeap.erasePerm, memUpdate, heq]

/-- Erasing permissions after `PHeap.setCell` matches `memUpdate` with `some v`. -/
theorem erasePerm_setCell (h : PHeap) (l : Loc) (π : Perm) (v : Val) :
    (h.setCell l π v).erasePerm = memUpdate h.erasePerm l (some v) := by
  funext l'
  by_cases heq : l' = l
  · subst heq; simp [PHeap.setCell, PHeap.erasePerm, memUpdate]
  · simp [PHeap.setCell, PHeap.erasePerm, memUpdate, heq]

/-- Erasing permissions after `PHeap.freeCell` matches `memUpdate` with `none`. -/
theorem erasePerm_freeCell (h : PHeap) (l : Loc) :
    (h.freeCell l).erasePerm = memUpdate h.erasePerm l none := by
  funext l'
  by_cases heq : l' = l
  · subst heq; simp [PHeap.freeCell, PHeap.erasePerm, memUpdate]
  · simp [PHeap.freeCell, PHeap.erasePerm, memUpdate, heq]

/-- Every finite-domain permission heap has a fresh unallocated location. -/
theorem exists_fresh_loc (h : PHeap) : ∃ l : Loc, h.map l = none := by
  rcases h.finite with ⟨N, hN⟩
  exact ⟨N, hN N (le_refl N)⟩

/-- Pointwise compatibility of two permission heaps. -/
def HeapCompat (h₁ h₂ : PHeap) : Prop :=
  ∀ l, CellCompat (h₁.map l) (h₂.map l)

/-- Partial addition (`h₁ ⊕ h₂ = h`) of two permission heaps. -/
def HeapAdd (h₁ h₂ h : PHeap) : Prop :=
  ∀ l, CellAdd (h₁.map l) (h₂.map l) (h.map l)

/-- Constructive union of two compatible permission heaps. -/
def PHeap.combine (h₁ h₂ : PHeap) (hc : HeapCompat h₁ h₂) : PHeap :=
  ⟨fun l => cellCombine (h₁.map l) (h₂.map l) (hc l), by
    rcases h₁.finite with ⟨N₁, hN₁⟩
    rcases h₂.finite with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun l hge => ?_⟩
    have hm₁ : h₁.map l = none := hN₁ l (le_trans (le_max_left N₁ N₂) hge)
    have hm₂ : h₂.map l = none := hN₂ l (le_trans (le_max_right N₁ N₂) hge)
    have hadd := cellAdd_combine (h₁.map l) (h₂.map l) (hc l)
    have hnone : CellAdd (h₁.map l) (h₂.map l) none := by rw [hm₁, hm₂]; rfl
    exact cellAdd_unique hadd hnone⟩

/-- `PHeap.combine` witnesses `HeapAdd`. -/
theorem heapAdd_combine (h₁ h₂ : PHeap) (hc : HeapCompat h₁ h₂) :
    HeapAdd h₁ h₂ (h₁.combine h₂ hc) :=
  fun l => cellAdd_combine (h₁.map l) (h₂.map l) (hc l)

/-- `HeapAdd` implies `HeapCompat`. -/
theorem heapAdd_compat {h₁ h₂ h : PHeap} (hadd : HeapAdd h₁ h₂ h) : HeapCompat h₁ h₂ :=
  fun l => cellAdd_compat (hadd l)

/-- `HeapCompat` holds iff a combined heap exists. -/
theorem heapCompat_iff_exists_heapAdd (h₁ h₂ : PHeap) :
    HeapCompat h₁ h₂ ↔ ∃ h, HeapAdd h₁ h₂ h :=
  ⟨fun hc => ⟨h₁.combine h₂ hc, heapAdd_combine h₁ h₂ hc⟩,
   fun ⟨_, hadd⟩ => heapAdd_compat hadd⟩

/-- Left unit law: `empHeap ⊕ h = h`. -/
theorem heapAdd_emp_left (h : PHeap) : HeapAdd empHeap h h :=
  fun _ => rfl

/-- Right unit law: `h ⊕ empHeap = h`. -/
theorem heapAdd_emp_right (h : PHeap) : HeapAdd h empHeap h :=
  fun l => by cases h.map l <;> rfl

/-- Functionality (determinism) of heap addition. -/
theorem heapAdd_unique {h₁ h₂ h h' : PHeap}
    (ha : HeapAdd h₁ h₂ h) (hb : HeapAdd h₁ h₂ h') : h = h' :=
  PHeap.ext (fun l => cellAdd_unique (ha l) (hb l))

/-- Commutativity of heap addition. -/
theorem heapAdd_comm {h₁ h₂ h : PHeap} (ha : HeapAdd h₁ h₂ h) : HeapAdd h₂ h₁ h :=
  fun l => cellAdd_comm (ha l)

/-- Associativity of heap addition (left-to-right). -/
theorem heapAdd_assoc_left {h₁ h₂ h₃ h₁₂ h : PHeap}
    (ha : HeapAdd h₁ h₂ h₁₂) (hb : HeapAdd h₁₂ h₃ h) :
    ∃ h₂₃, HeapAdd h₂ h₃ h₂₃ ∧ HeapAdd h₁ h₂₃ h := by
  have hc₂₃ : HeapCompat h₂ h₃ := fun l => by
    rcases cellAdd_assoc_left (ha l) (hb l) with ⟨_, h₂₃, _⟩
    exact cellAdd_compat h₂₃
  refine ⟨h₂.combine h₃ hc₂₃, heapAdd_combine h₂ h₃ hc₂₃, fun l => ?_⟩
  rcases cellAdd_assoc_left (ha l) (hb l) with ⟨c₂₃, hc₂₃', h₁₂₃⟩
  have heq : (h₂.combine h₃ hc₂₃).map l = c₂₃ :=
    cellAdd_unique (cellAdd_combine (h₂.map l) (h₃.map l) (hc₂₃ l)) hc₂₃'
  rw [heq]
  exact h₁₂₃

/-- Associativity of heap addition (right-to-left). -/
theorem heapAdd_assoc_right {h₁ h₂ h₃ h₂₃ h : PHeap}
    (ha : HeapAdd h₂ h₃ h₂₃) (hb : HeapAdd h₁ h₂₃ h) :
    ∃ h₁₂, HeapAdd h₁ h₂ h₁₂ ∧ HeapAdd h₁₂ h₃ h := by
  rcases heapAdd_assoc_left (heapAdd_comm ha) (heapAdd_comm hb) with ⟨h₁₂, h₁₂a, h₁₂b⟩
  exact ⟨h₁₂, heapAdd_comm h₁₂a, heapAdd_comm h₁₂b⟩

/-- Left cancellativity of heap addition (`h₁ ⊕ h₂ = h₁ ⊕ h₂' → h₂ = h₂'`). -/
theorem heapAdd_cancel_left {h₁ h₂ h₂' h : PHeap}
    (ha : HeapAdd h₁ h₂ h) (hb : HeapAdd h₁ h₂' h) : h₂ = h₂' :=
  PHeap.ext (fun l => cellAdd_cancel_left (ha l) (hb l))

/-- Right cancellativity of heap addition (`h₁ ⊕ h₂ = h₁' ⊕ h₂ → h₁ = h₁'`). -/
theorem heapAdd_cancel_right {h₁ h₁' h₂ h : PHeap}
    (ha : HeapAdd h₁ h₂ h) (hb : HeapAdd h₁' h₂ h) : h₁ = h₁' :=
  heapAdd_cancel_left (heapAdd_comm ha) (heapAdd_comm hb)

/-- Positivity of the permission-heap PCM: only `empHeap ⊕ empHeap` equals `empHeap`. -/
theorem heapAdd_pos {h₁ h₂ : PHeap} (ha : HeapAdd h₁ h₂ empHeap) :
    h₁ = empHeap ∧ h₂ = empHeap := by
  constructor
  · exact PHeap.ext (fun l => (cellAdd_eq_none (ha l)).1)
  · exact PHeap.ext (fun l => (cellAdd_eq_none (ha l)).2)

/-- Write exclusivity in `PHeap`: if `h₁` owns `full` at `l` and `h₁ ⊕ h₂ = h`,
    then `h₂` has `none` at `l` and `h` has `some (full, v)` at `l`. -/
theorem heapAdd_full_left_none {h₁ h₂ h : PHeap} {l : Loc} {v : Val}
    (ha : HeapAdd h₁ h₂ h) (hfull : h₁.map l = some (Perm.full, v)) :
    h₂.map l = none ∧ h.map l = some (Perm.full, v) := by
  have hl := ha l
  rw [hfull] at hl
  exact cellAdd_full_left_none hl

/-- Symmetric write exclusivity when `h₂` owns `full` at `l`. -/
theorem heapAdd_full_right_none {h₁ h₂ h : PHeap} {l : Loc} {v : Val}
    (ha : HeapAdd h₁ h₂ h) (hfull : h₂.map l = some (Perm.full, v)) :
    h₁.map l = none ∧ h.map l = some (Perm.full, v) :=
  heapAdd_full_left_none (heapAdd_comm ha) hfull

/-- Concurrent read-sharing: two `half` singletons at `(l, v)` add to a `full` singleton. -/
theorem heapAdd_singleton_half_half (l : Loc) (v : Val) :
    HeapAdd (singletonHeap l Perm.half v) (singletonHeap l Perm.half v)
      (singletonHeap l Perm.full v) := by
  intro l'
  by_cases h : l' = l
  · subst h
    simp only [singletonHeap_map_eq]
    exact ⟨Perm.full, permAdd_half_half, rfl, rfl⟩
  · simp [singletonHeap_map_ne, h, CellAdd]

/-- General permission splitting for singleton heaps. -/
theorem heapAdd_singleton_add {π₁ π₂ π₃ : Perm} (hadd : PermAdd π₁ π₂ π₃) (l : Loc) (v : Val) :
    HeapAdd (singletonHeap l π₁ v) (singletonHeap l π₂ v) (singletonHeap l π₃ v) := by
  intro l'
  by_cases h : l' = l
  · subst h
    simp only [singletonHeap_map_eq]
    exact ⟨π₃, hadd, rfl, rfl⟩
  · simp [singletonHeap_map_ne, h, CellAdd]

/-- Any positive-permission read cell on the left yields the same stored value in `erasePerm h`. -/
theorem heapAdd_erasePerm_read_left {h₁ h₂ h : PHeap} {l : Loc} {π : Perm} {v : Val}
    (ha : HeapAdd h₁ h₂ h) (hread : h₁.map l = some (π, v)) :
    h.erasePerm l = some v := by
  have hl := ha l
  rw [hread] at hl
  cases h₂l : h₂.map l with
  | none =>
      rw [h₂l] at hl
      change h.map l = some (π, v) at hl
      simp [PHeap.erasePerm, hl]
  | some p₂ =>
      rcases p₂ with ⟨π₂, v₂⟩
      rw [h₂l] at hl
      rcases hl with ⟨π₃, _, _, hc⟩
      simp [PHeap.erasePerm, hc]

/-- Frame-preserving mutation: updating a `full`-owned cell in `h₁` preserves `HeapAdd` with `h₂`. -/
theorem heapAdd_write_left {h₁ h₂ h : PHeap} {l : Loc} {v v' : Val}
    (ha : HeapAdd h₁ h₂ h) (hfull : h₁.map l = some (Perm.full, v)) :
    HeapAdd (h₁.write l v') h₂ (h.write l v') := by
  have ⟨h₂none, _⟩ := heapAdd_full_left_none ha hfull
  intro l'
  by_cases heq : l' = l
  · subst heq
    simp [PHeap.write, PHeap.setCell, h₂none, CellAdd]
  · simpa [PHeap.write, PHeap.setCell, heq] using ha l'

/-- Frame-preserving allocation: allocating a fresh location `l` (`h.map l = none`) in `h₁`
    preserves `HeapAdd` with `h₂`. -/
theorem heapAdd_alloc_left {h₁ h₂ h : PHeap} {l : Loc} {π : Perm} {v : Val}
    (ha : HeapAdd h₁ h₂ h) (hfresh : h.map l = none) :
    HeapAdd (h₁.setCell l π v) h₂ (h.setCell l π v) := by
  have ⟨_, h₂none⟩ := cellAdd_eq_none (hfresh ▸ ha l)
  intro l'
  by_cases heq : l' = l
  · subst heq
    simp [PHeap.setCell, h₂none, CellAdd]
  · simpa [PHeap.setCell, heq] using ha l'

/-- Frame-preserving disposal: freeing a `full`-owned cell in `h₁` preserves `HeapAdd` with `h₂`. -/
theorem heapAdd_freeCell_left {h₁ h₂ h : PHeap} {l : Loc} {v : Val}
    (ha : HeapAdd h₁ h₂ h) (hfull : h₁.map l = some (Perm.full, v)) :
    HeapAdd (h₁.freeCell l) h₂ (h.freeCell l) := by
  have ⟨h₂none, _⟩ := heapAdd_full_left_none ha hfull
  intro l'
  by_cases heq : l' = l
  · subst heq
    simp [PHeap.freeCell, h₂none, CellAdd]
  · simpa [PHeap.freeCell, heq] using ha l'

/-- Subheap partial order: `h₀` is a subheap of `h` iff some complementary heap `h₁` completes it. -/
def SubHeap (h₀ h : PHeap) : Prop :=
  ∃ h₁, HeapAdd h₀ h₁ h

/-- `SubHeap` is reflexive. -/
theorem subHeap_refl (h : PHeap) : SubHeap h h :=
  ⟨empHeap, heapAdd_emp_right h⟩

/-- `SubHeap` is transitive. -/
theorem subHeap_trans {h₁ h₂ h₃ : PHeap}
    (h₁₂ : SubHeap h₁ h₂) (h₂₃ : SubHeap h₂ h₃) : SubHeap h₁ h₃ := by
  rcases h₁₂ with ⟨a, ha⟩
  rcases h₂₃ with ⟨b, hb⟩
  rcases heapAdd_assoc_left ha hb with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

/-- `SubHeap` is antisymmetric. -/
theorem subHeap_antisymm {h₁ h₂ : PHeap}
    (h₁₂ : SubHeap h₁ h₂) (h₂₁ : SubHeap h₂ h₁) : h₁ = h₂ := by
  rcases h₁₂ with ⟨a, ha⟩
  rcases h₂₁ with ⟨b, hb⟩
  rcases heapAdd_assoc_left ha hb with ⟨c, hc, hsum⟩
  have hcemp : c = empHeap := heapAdd_cancel_left hsum (heapAdd_emp_right h₁)
  subst hcemp
  have ⟨haemp, _⟩ := heapAdd_pos hc
  subst haemp
  exact heapAdd_unique (heapAdd_emp_right h₁) ha

/-- `empHeap` is a subheap of every heap. -/
theorem subHeap_emp (h : PHeap) : SubHeap empHeap h :=
  ⟨h, heapAdd_emp_left h⟩

/-- If `singletonHeap l π v` is a subheap of `h`, then `h.erasePerm l = some v`. -/
theorem subHeap_singleton_erasePerm {h : PHeap} {l : Loc} {π : Perm} {v : Val}
    (hsub : SubHeap (singletonHeap l π v) h) : h.erasePerm l = some v := by
  rcases hsub with ⟨h₁, ha⟩
  exact heapAdd_erasePerm_read_left ha (singletonHeap_map_eq l π v)

/-- Deterministic single-cell permission synchronization after a concrete memory step `m_old → m_new`.
    Used by Vafeiadis operational soundness to prove the Conjunction Rule under precise invariants. -/
def syncCell (oldCell : Option Cell) (oldMem newMem : Option Val) : Option Cell :=
  if newMem = oldMem then oldCell
  else match newMem with
    | none => none
    | some v' => some (Perm.full, v')

/-- Deterministic heap synchronization predicate relating `h_old` and `h_new` across `m_old → m_new`. -/
def SyncPHeap (h_old h_new : PHeap) (m_old m_new : Mem) : Prop :=
  ∀ l, h_new.map l = syncCell (h_old.map l) (m_old l) (m_new l)

/-- `SyncPHeap` determines `h_new` uniquely from `(h_old, m_old, m_new)`. -/
theorem syncPHeap_unique {h_old h₁ h₂ : PHeap} {m_old m_new : Mem}
    (hs₁ : SyncPHeap h_old h₁ m_old m_new) (hs₂ : SyncPHeap h_old h₂ m_old m_new) :
    h₁ = h₂ :=
  PHeap.ext (fun l => (hs₁ l).trans (hs₂ l).symm)

/-- When memory does not change (`m_new = m_old`), `SyncPHeap` holds reflexively (`h_new = h_old`). -/
theorem syncPHeap_refl (h : PHeap) (m : Mem) : SyncPHeap h h m m :=
  fun l => by simp [syncCell]

/-- `SyncPHeap` for a `full`-owned cell mutation. -/
theorem syncPHeap_write {h h_F h_tot : PHeap} {l : Loc} {v v' : Val}
    (ha : HeapAdd h h_F h_tot) (hfull : h.map l = some (Perm.full, v)) :
    SyncPHeap h (h.write l v') h_tot.erasePerm (memUpdate h_tot.erasePerm l (some v')) := by
  have ⟨_, htotl⟩ := heapAdd_full_left_none ha hfull
  intro l'
  by_cases heq : l' = l
  · subst heq
    simp only [PHeap.write, PHeap.setCell, ite_true, memUpdate_eq, syncCell, PHeap.erasePerm, htotl,
      Option.map_some]
    by_cases hv : some v' = some v
    · have hvv : v' = v := Option.some.inj hv
      subst hvv
      simp [hfull]
    · simp [hv]
  · simp [PHeap.write, PHeap.setCell, heq, memUpdate_ne, syncCell]

/-- `SyncPHeap` for fresh allocation at `l` (`h_tot.erasePerm l = none`). -/
theorem syncPHeap_alloc {h h_F h_tot : PHeap} {l : Loc} {v : Val}
    (ha : HeapAdd h h_F h_tot) (hfresh : h_tot.erasePerm l = none) :
    SyncPHeap h (h.setCell l Perm.full v) h_tot.erasePerm (memUpdate h_tot.erasePerm l (some v)) := by
  have _ := ha
  intro l'
  by_cases heq : l' = l
  · subst heq
    simp [PHeap.setCell, memUpdate_eq, hfresh, syncCell]
  · simp [PHeap.setCell, heq, memUpdate_ne, syncCell]

/-- `SyncPHeap` for disposal of a `full`-owned cell. -/
theorem syncPHeap_free {h h_F h_tot : PHeap} {l : Loc} {v : Val}
    (ha : HeapAdd h h_F h_tot) (hfull : h.map l = some (Perm.full, v)) :
    SyncPHeap h (h.freeCell l) h_tot.erasePerm (memUpdate h_tot.erasePerm l none) := by
  have ⟨_, htotl⟩ := heapAdd_full_left_none ha hfull
  intro l'
  by_cases heq : l' = l
  · subst heq
    simp [PHeap.freeCell, memUpdate_eq, PHeap.erasePerm, htotl, syncCell]
  · simp [PHeap.freeCell, heq, memUpdate_ne, syncCell]

/-- Framing compatibility of `SyncPHeap`: adding a read-only frame heap `h₂` preserves `SyncPHeap`. -/
theorem syncPHeap_frame {h₁ h₁' h₂ h h' h_F h_tot' : PHeap} {m m' : Mem}
    (hs : SyncPHeap h₁ h₁' m m')
    (ha : HeapAdd h₁ h₂ h)
    (ha' : HeapAdd h₁' h₂ h')
    (hF' : HeapAdd h' h_F h_tot')
    (hm' : h_tot'.erasePerm = m') :
    SyncPHeap h h' m m' := by
  intro l
  have hsl := hs l
  by_cases hmeq : m' l = m l
  · simp only [syncCell, hmeq, ite_true] at hsl ⊢
    have h1eq : h₁'.map l = h₁.map l := hsl
    have hal := ha l
    have hal' := ha' l
    rw [h1eq] at hal'
    exact cellAdd_unique hal' hal
  · simp only [syncCell, hmeq, ite_false] at hsl ⊢
    cases hm'l : m' l with
    | none =>
        have htot_none : h_tot'.map l = none := by
          have := congrFun hm' l
          rw [hm'l] at this
          cases htl : h_tot'.map l with
          | none => rfl
          | some p => simp [PHeap.erasePerm, htl] at this
        have h'none : h'.map l = none := (cellAdd_eq_none (htot_none ▸ hF' l)).1
        exact h'none
    | some v' =>
        rw [hm'l] at hsl
        have ⟨_, h'l⟩ := cellAdd_full_left_none (ha' l |> fun x => hsl ▸ x)
        exact h'l

/-! ## Section 4: Expressions, Boolean Guards, and Separation-Logic Assertions -/

/-- Arithmetic expressions over program variables and natural-number constants. -/
inductive Expr where
  -- Constant value literal.
  | lit (v : Val) : Expr
  -- Variable lookup.
  | var (x : Var) : Expr
  -- Addition of two expressions.
  | add (e₁ e₂ : Expr) : Expr
  -- Truncated natural-number subtraction of two expressions.
  | sub (e₁ e₂ : Expr) : Expr
  -- Multiplication of two expressions.
  | mul (e₁ e₂ : Expr) : Expr
  deriving DecidableEq, Repr

/-- Evaluate an arithmetic expression in a store. -/
def evalExpr : Expr → Store → Val
  | .lit v, _ => v
  | .var x, s => s x
  | .add e₁ e₂, s => evalExpr e₁ s + evalExpr e₂ s
  | .sub e₁ e₂, s => evalExpr e₁ s - evalExpr e₂ s
  | .mul e₁ e₂, s => evalExpr e₁ s * evalExpr e₂ s

/-- Syntactic list of variables occurring in an expression. -/
def exprVars : Expr → List Var
  | .lit _ => []
  | .var x => [x]
  | .add e₁ e₂ => exprVars e₁ ++ exprVars e₂
  | .sub e₁ e₂ => exprVars e₁ ++ exprVars e₂
  | .mul e₁ e₂ => exprVars e₁ ++ exprVars e₂

/-- Store coincidence for arithmetic expressions. -/
theorem evalExpr_agreeOn (e : Expr) {s₁ s₂ : Store}
    (h : ∀ x, x ∈ exprVars e → s₁ x = s₂ x) :
    evalExpr e s₁ = evalExpr e s₂ := by
  induction e with
  | lit v => rfl
  | var x => exact h x (by simp [exprVars])
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      rw [ih₁ (fun x hx => h x (by simp [exprVars, hx])),
          ih₂ (fun x hx => h x (by simp [exprVars, hx]))]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      rw [ih₁ (fun x hx => h x (by simp [exprVars, hx])),
          ih₂ (fun x hx => h x (by simp [exprVars, hx]))]
  | mul e₁ e₂ ih₁ ih₂ =>
      simp only [evalExpr]
      rw [ih₁ (fun x hx => h x (by simp [exprVars, hx])),
          ih₂ (fun x hx => h x (by simp [exprVars, hx]))]

/-- Updating a variable not in `exprVars e` leaves `evalExpr e` unchanged. -/
theorem evalExpr_storeUpdate_ne (e : Expr) (s : Store) {x : Var} (v : Val)
    (hx : x ∉ exprVars e) :
    evalExpr e (storeUpdate s x v) = evalExpr e s :=
  evalExpr_agreeOn e (fun _ hy => storeUpdate_ne s v (fun heq => hx (heq ▸ hy)))

/-- Boolean expressions used in conditionals, loops, and critical-region guards. -/
inductive BExpr where
  -- Constant true guard.
  | btrue : BExpr
  -- Constant false guard.
  | bfalse : BExpr
  -- Equality test `e₁ = e₂`.
  | eq (e₁ e₂ : Expr) : BExpr
  -- Strict less-than test `e₁ < e₂`.
  | lt (e₁ e₂ : Expr) : BExpr
  -- Boolean negation.
  | not (b : BExpr) : BExpr
  -- Boolean conjunction.
  | and (b₁ b₂ : BExpr) : BExpr
  -- Boolean disjunction.
  | or (b₁ b₂ : BExpr) : BExpr
  deriving DecidableEq, Repr

/-- Evaluate a Boolean expression in a store. -/
def evalBExpr : BExpr → Store → Bool
  | .btrue, _ => true
  | .bfalse, _ => false
  | .eq e₁ e₂, s => decide (evalExpr e₁ s = evalExpr e₂ s)
  | .lt e₁ e₂, s => decide (evalExpr e₁ s < evalExpr e₂ s)
  | .not b, s => !(evalBExpr b s)
  | .and b₁ b₂, s => evalBExpr b₁ s && evalBExpr b₂ s
  | .or b₁ b₂, s => evalBExpr b₁ s || evalBExpr b₂ s

/-- Syntactic list of variables occurring in a Boolean expression. -/
def bexprVars : BExpr → List Var
  | .btrue => []
  | .bfalse => []
  | .eq e₁ e₂ => exprVars e₁ ++ exprVars e₂
  | .lt e₁ e₂ => exprVars e₁ ++ exprVars e₂
  | .not b => bexprVars b
  | .and b₁ b₂ => bexprVars b₁ ++ bexprVars b₂
  | .or b₁ b₂ => bexprVars b₁ ++ bexprVars b₂

/-- Store coincidence for Boolean expressions. -/
theorem evalBExpr_agreeOn (b : BExpr) {s₁ s₂ : Store}
    (h : ∀ x, x ∈ bexprVars b → s₁ x = s₂ x) :
    evalBExpr b s₁ = evalBExpr b s₂ := by
  induction b with
  | btrue => rfl
  | bfalse => rfl
  | eq e₁ e₂ =>
      simp only [evalBExpr]
      rw [evalExpr_agreeOn e₁ (fun x hx => h x (by simp [bexprVars, hx])),
          evalExpr_agreeOn e₂ (fun x hx => h x (by simp [bexprVars, hx]))]
  | lt e₁ e₂ =>
      simp only [evalBExpr]
      rw [evalExpr_agreeOn e₁ (fun x hx => h x (by simp [bexprVars, hx])),
          evalExpr_agreeOn e₂ (fun x hx => h x (by simp [bexprVars, hx]))]
  | not b ih =>
      simp only [evalBExpr]
      rw [ih (fun x hx => h x hx)]
  | and b₁ b₂ ih₁ ih₂ =>
      simp only [evalBExpr]
      rw [ih₁ (fun x hx => h x (by simp [bexprVars, hx])),
          ih₂ (fun x hx => h x (by simp [bexprVars, hx]))]
  | or b₁ b₂ ih₁ ih₂ =>
      simp only [evalBExpr]
      rw [ih₁ (fun x hx => h x (by simp [bexprVars, hx])),
          ih₂ (fun x hx => h x (by simp [bexprVars, hx]))]

/-- Updating a variable not in `bexprVars b` leaves `evalBExpr b` unchanged. -/
theorem evalBExpr_storeUpdate_ne (b : BExpr) (s : Store) {x : Var} (v : Val)
    (hx : x ∉ bexprVars b) :
    evalBExpr b (storeUpdate s x v) = evalBExpr b s :=
  evalBExpr_agreeOn b (fun _ hy => storeUpdate_ne s v (fun heq => hx (heq ▸ hy)))

/-- Semantic separation-logic assertion over a store and a fractional-permission partial heap. -/
abbrev SAssn := Store → PHeap → Prop

/-- Empty-heap assertion `emp`. -/
def assnEmp : SAssn := fun _ h => h = empHeap

/-- Always-true assertion `True`. -/
def assnTrue : SAssn := fun _ _ => True

/-- Always-false assertion `False`. -/
def assnFalse : SAssn := fun _ _ => False

/-- Store-only proposition lifted to any heap (`⌜φ⌝`). -/
def assnProp (φ : Store → Prop) : SAssn := fun s _ => φ s

/-- Pure empty-heap assertion (`φ ∧ emp`). -/
def assnPure (φ : Store → Prop) : SAssn := fun s h => φ s ∧ h = empHeap

/-- Boolean guard assertion (`⌜evalBExpr b s = true⌝`) lifted to any heap. -/
def assnBool (b : BExpr) : SAssn := fun s _ => evalBExpr b s = true

/-- Fractional points-to assertion `e₁ ↦_π e₂` holding on the exact singleton heap. -/
def ptsTo (π : Perm) (e₁ e₂ : Expr) : SAssn :=
  fun s h => h = singletonHeap (evalExpr e₁ s) π (evalExpr e₂ s)

/-- Existential fractional points-to assertion `e₁ ↦_π -`. -/
def ptsToAny (π : Perm) (e₁ : Expr) : SAssn :=
  fun s h => ∃ v, h = singletonHeap (evalExpr e₁ s) π v

/-- Separating conjunction `P ∗ Q`. -/
def sepConj (P Q : SAssn) : SAssn :=
  fun s h => ∃ h₁ h₂, HeapAdd h₁ h₂ h ∧ P s h₁ ∧ Q s h₂

/-- Separating implication (magic wand) `P -∗ Q`. -/
def sepWand (P Q : SAssn) : SAssn :=
  fun s h => ∀ h₁ h₂, HeapAdd h h₁ h₂ → P s h₁ → Q s h₂

/-- Classical conjunction `P ∧ Q` on the same heap. -/
def assnAnd (P Q : SAssn) : SAssn := fun s h => P s h ∧ Q s h

/-- Classical disjunction `P ∨ Q` on the same heap. -/
def assnOr (P Q : SAssn) : SAssn := fun s h => P s h ∨ Q s h

/-- Classical implication `P → Q`. -/
def assnImp (P Q : SAssn) : SAssn := fun s h => P s h → Q s h

/-- Existential quantification over an arbitrary type `α`. -/
def assnExists {α : Type} (P : α → SAssn) : SAssn := fun s h => ∃ a, P a s h

/-- Universal quantification over an arbitrary type `α`. -/
def assnForall {α : Type} (P : α → SAssn) : SAssn := fun s h => ∀ a, P a s h

/-- Semantic substitution `P[e / x]` in an assertion. -/
def assnSubst (P : SAssn) (x : Var) (e : Expr) : SAssn :=
  fun s h => P (storeUpdate s x (evalExpr e s)) h

/-- Semantic entailment `P ⊢ Q`. -/
def assnEntails (P Q : SAssn) : Prop := ∀ s h, P s h → Q s h

/-- Semantic equivalence `P ↔ Q`. -/
def assnEquiv (P Q : SAssn) : Prop := ∀ s h, P s h ↔ Q s h

/-- Iterated separating conjunction `⊛_{r ∈ L} Γ r` over a finite list of lock IDs. -/
def iterSep (L : List LockId) (Γ : LockId → SAssn) : SAssn :=
  match L with
  | [] => assnEmp
  | r :: rs => sepConj (Γ r) (iterSep rs Γ)

/-! ## Section 5: Semantic Variable Independence -/

/-- An assertion `P` is semantically independent of variable `x` (`x ∉ fv P`). -/
def IndepVar (P : SAssn) (x : Var) : Prop :=
  ∀ s v h, P (storeUpdate s x v) h ↔ P s h

/-- An assertion `P` is independent of every variable in `xs`. -/
def IndepVars (P : SAssn) (xs : List Var) : Prop :=
  ∀ x, x ∈ xs → IndepVar P x

/-- If `P` is independent of all variables in `xs`, then `P` takes the same truth value on any
    two stores agreeing outside `xs`. -/
theorem indepVars_agreeOutside {P : SAssn} {xs : List Var}
    (hind : IndepVars P xs) {s₁ s₂ : Store} (hagree : AgreeOutside xs s₁ s₂) (h : PHeap) :
    P s₁ h ↔ P s₂ h := by
  induction xs generalizing s₁ with
  | nil =>
      have heq : s₁ = s₂ := funext (fun x => hagree x (by simp))
      subst heq
      exact Iff.rfl
  | cons x xs ih =>
      have hx : IndepVar P x := hind x (by simp)
      have hxs : IndepVars P xs := fun y hy => hind y (by simp [hy])
      have hagree' : AgreeOutside xs (storeUpdate s₁ x (s₂ x)) s₂ := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, hagree y (by simp [hyx, hy])]
      exact (hx s₁ (s₂ x) h).symm.trans (ih hxs hagree')

/-- `assnEmp` is independent of every variable. -/
theorem indepVar_emp (x : Var) : IndepVar assnEmp x :=
  fun _ _ _ => Iff.rfl

/-- `assnTrue` is independent of every variable. -/
theorem indepVar_true (x : Var) : IndepVar assnTrue x :=
  fun _ _ _ => Iff.rfl

/-- `assnFalse` is independent of every variable. -/
theorem indepVar_false (x : Var) : IndepVar assnFalse x :=
  fun _ _ _ => Iff.rfl

/-- `assnProp φ` is independent of `x` whenever `φ` is invariant under updating `x`. -/
theorem indepVar_prop {φ : Store → Prop} {x : Var}
    (hφ : ∀ s v, φ (storeUpdate s x v) ↔ φ s) : IndepVar (assnProp φ) x :=
  fun s v _ => hφ s v

/-- `assnPure φ` is independent of `x` whenever `φ` is invariant under updating `x`. -/
theorem indepVar_pure {φ : Store → Prop} {x : Var}
    (hφ : ∀ s v, φ (storeUpdate s x v) ↔ φ s) : IndepVar (assnPure φ) x :=
  fun s v _ => and_congr (hφ s v) Iff.rfl

/-- `assnBool b` is independent of any variable not occurring in `b`. -/
theorem indepVar_bool {b : BExpr} {x : Var} (hx : x ∉ bexprVars b) :
    IndepVar (assnBool b) x :=
  fun s v _ => by simp [assnBool, evalBExpr_storeUpdate_ne b s v hx]

/-- `ptsTo π e₁ e₂` is independent of any variable not occurring in `e₁` or `e₂`. -/
theorem indepVar_ptsTo {π : Perm} {e₁ e₂ : Expr} {x : Var}
    (h₁ : x ∉ exprVars e₁) (h₂ : x ∉ exprVars e₂) :
    IndepVar (ptsTo π e₁ e₂) x :=
  fun s v _ => by
    simp [ptsTo, evalExpr_storeUpdate_ne e₁ s v h₁, evalExpr_storeUpdate_ne e₂ s v h₂]

/-- `ptsToAny π e₁` is independent of any variable not occurring in `e₁`. -/
theorem indepVar_ptsToAny {π : Perm} {e₁ : Expr} {x : Var} (h₁ : x ∉ exprVars e₁) :
    IndepVar (ptsToAny π e₁) x :=
  fun s v _ => by simp [ptsToAny, evalExpr_storeUpdate_ne e₁ s v h₁]

/-- `sepConj` preserves variable independence. -/
theorem indepVar_sepConj {P Q : SAssn} {x : Var}
    (hP : IndepVar P x) (hQ : IndepVar Q x) : IndepVar (sepConj P Q) x :=
  fun s v _ =>
    exists_congr (fun h₁ => exists_congr (fun h₂ =>
      and_congr Iff.rfl (and_congr (hP s v h₁) (hQ s v h₂))))

/-- `assnAnd` preserves variable independence. -/
theorem indepVar_and {P Q : SAssn} {x : Var}
    (hP : IndepVar P x) (hQ : IndepVar Q x) : IndepVar (assnAnd P Q) x :=
  fun s v h => and_congr (hP s v h) (hQ s v h)

/-- `assnOr` preserves variable independence. -/
theorem indepVar_or {P Q : SAssn} {x : Var}
    (hP : IndepVar P x) (hQ : IndepVar Q x) : IndepVar (assnOr P Q) x :=
  fun s v h => or_congr (hP s v h) (hQ s v h)

/-- `assnExists` preserves variable independence. -/
theorem indepVar_exists {α : Type} {P : α → SAssn} {x : Var}
    (hP : ∀ a, IndepVar (P a) x) : IndepVar (assnExists P) x :=
  fun s v h => exists_congr (fun a => hP a s v h)

/-- `iterSep` preserves variable independence when every lock invariant in `L` is independent of `x`. -/
theorem indepVar_iterSep {L : List LockId} {Γ : LockId → SAssn} {x : Var}
    (hΓ : ∀ r ∈ L, IndepVar (Γ r) x) : IndepVar (iterSep L Γ) x := by
  induction L with
  | nil => exact indepVar_emp x
  | cons r rs ih =>
      exact indepVar_sepConj (hΓ r (by simp)) (ih (fun r' hr' => hΓ r' (by simp [hr'])))

/-- `assnSubst P y e` is independent of `x` whenever `P` is independent of `x` and `x ∉ exprVars e`
    (or when `x = y` and `x ∉ exprVars e`). -/
theorem indepVar_subst_ne {P : SAssn} {x y : Var} {e : Expr}
    (hne : x ≠ y) (hP : IndepVar P x) (he : x ∉ exprVars e) :
    IndepVar (assnSubst P y e) x := by
  intro s v h
  unfold assnSubst
  rw [evalExpr_storeUpdate_ne e s v he, storeUpdate_comm s v (evalExpr e s) hne]
  exact hP (storeUpdate s y (evalExpr e s)) v h

/-- `assnSubst P x e` is independent of `x` whenever `x ∉ exprVars e`. -/
theorem indepVar_subst_eq {P : SAssn} {x : Var} {e : Expr} (he : x ∉ exprVars e) :
    IndepVar (assnSubst P x e) x := by
  intro s v h
  unfold assnSubst
  rw [evalExpr_storeUpdate_ne e s v he, storeUpdate_overwrite]

/-! ## Section 6: Separation-Logic Connective Algebra & `iterSep` Lemmas -/

/-- Entailment is reflexive. -/
theorem assnEntails_refl (P : SAssn) : assnEntails P P :=
  fun _ _ h => h

/-- Entailment is transitive. -/
theorem assnEntails_trans {P Q R : SAssn}
    (h₁ : assnEntails P Q) (h₂ : assnEntails Q R) : assnEntails P R :=
  fun s h hp => h₂ s h (h₁ s h hp)

/-- Commutativity of separating conjunction. -/
theorem sepConj_comm (P Q : SAssn) : assnEquiv (sepConj P Q) (sepConj Q P) := by
  intro s h
  constructor <;> rintro ⟨h₁, h₂, ha, hp, hq⟩ <;> exact ⟨h₂, h₁, heapAdd_comm ha, hq, hp⟩

/-- Associativity of separating conjunction. -/
theorem sepConj_assoc (P Q R : SAssn) :
    assnEquiv (sepConj (sepConj P Q) R) (sepConj P (sepConj Q R)) := by
  intro s h
  constructor
  · rintro ⟨h₁₂, h₃, ha, ⟨h₁, h₂, hb, hp, hq⟩, hr⟩
    rcases heapAdd_assoc_left hb ha with ⟨h₂₃, hc, hd⟩
    exact ⟨h₁, h₂₃, hd, hp, ⟨h₂, h₃, hc, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, ha, hp, ⟨h₂, h₃, hb, hq, hr⟩⟩
    rcases heapAdd_assoc_right hb ha with ⟨h₁₂, hc, hd⟩
    exact ⟨h₁₂, h₃, hd, ⟨h₁, h₂, hc, hp, hq⟩, hr⟩

/-- Left unit law for separating conjunction (`emp ∗ P ↔ P`). -/
theorem sepConj_emp_left (P : SAssn) : assnEquiv (sepConj assnEmp P) P := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, ha, rfl, hp⟩
    have heq : h₂ = h := heapAdd_unique (heapAdd_emp_left h₂) ha
    exact heq ▸ hp
  · intro hp
    exact ⟨empHeap, h, heapAdd_emp_left h, rfl, hp⟩

/-- Right unit law for separating conjunction (`P ∗ emp ↔ P`). -/
theorem sepConj_emp_right (P : SAssn) : assnEquiv (sepConj P assnEmp) P :=
  fun s h => (sepConj_comm P assnEmp s h).trans (sepConj_emp_left P s h)

/-- Monotonicity of separating conjunction. -/
theorem sepConj_mono {P₁ P₂ Q₁ Q₂ : SAssn}
    (hP : assnEntails P₁ P₂) (hQ : assnEntails Q₁ Q₂) :
    assnEntails (sepConj P₁ Q₁) (sepConj P₂ Q₂) := by
  rintro s h ⟨h₁, h₂, ha, hp, hq⟩
  exact ⟨h₁, h₂, ha, hP s h₁ hp, hQ s h₂ hq⟩

/-- Separating conjunction distributes over disjunction on the left. -/
theorem sepConj_or_left (P₁ P₂ R : SAssn) :
    assnEquiv (sepConj (assnOr P₁ P₂) R) (assnOr (sepConj P₁ R) (sepConj P₂ R)) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, ha, hp | hp, hr⟩
    · exact Or.inl ⟨h₁, h₂, ha, hp, hr⟩
    · exact Or.inr ⟨h₁, h₂, ha, hp, hr⟩
  · rintro (⟨h₁, h₂, ha, hp, hr⟩ | ⟨h₁, h₂, ha, hp, hr⟩)
    · exact ⟨h₁, h₂, ha, Or.inl hp, hr⟩
    · exact ⟨h₁, h₂, ha, Or.inr hp, hr⟩

/-- Separating conjunction commutes with existential quantification on the left. -/
theorem sepConj_exists_left {α : Type} (P : α → SAssn) (R : SAssn) :
    assnEquiv (sepConj (assnExists P) R) (assnExists (fun a => sepConj (P a) R)) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, ha, ⟨a, hp⟩, hr⟩
    exact ⟨a, h₁, h₂, ha, hp, hr⟩
  · rintro ⟨a, h₁, h₂, ha, hp, hr⟩
    exact ⟨h₁, h₂, ha, ⟨a, hp⟩, hr⟩

/-- Fractional points-to splitting for arbitrary compatible permissions `π₁ + π₂ = π₃`. -/
theorem ptsTo_split_add {π₁ π₂ π₃ : Perm} (hadd : PermAdd π₁ π₂ π₃) (e₁ e₂ : Expr) :
    assnEquiv (ptsTo π₃ e₁ e₂) (sepConj (ptsTo π₁ e₁ e₂) (ptsTo π₂ e₁ e₂)) := by
  intro s h
  constructor
  · intro hp
    rw [ptsTo] at hp
    subst hp
    exact ⟨singletonHeap (evalExpr e₁ s) π₁ (evalExpr e₂ s),
           singletonHeap (evalExpr e₁ s) π₂ (evalExpr e₂ s),
           heapAdd_singleton_add hadd _ _, rfl, rfl⟩
  · rintro ⟨h₁, h₂, ha, rfl, rfl⟩
    exact heapAdd_unique ha (heapAdd_singleton_add hadd _ _)

/-- Splitting full points-to ownership into two half read-sharing permissions. -/
theorem ptsTo_split_half (e₁ e₂ : Expr) :
    assnEntails (ptsTo Perm.full e₁ e₂)
      (sepConj (ptsTo Perm.half e₁ e₂) (ptsTo Perm.half e₁ e₂)) :=
  fun s h hp => (ptsTo_split_add permAdd_half_half e₁ e₂ s h).mp hp

/-- Recombining two half points-to permissions at the same location yields full ownership
    (and forces the stored values to agree). -/
theorem ptsTo_combine_half (e₁ e₂ e₃ : Expr) :
    assnEntails (sepConj (ptsTo Perm.half e₁ e₂) (ptsTo Perm.half e₁ e₃))
      (assnAnd (ptsTo Perm.full e₁ e₂) (assnProp (fun s => evalExpr e₂ s = evalExpr e₃ s))) := by
  rintro s h ⟨h₁, h₂, ha, rfl, rfl⟩
  have hl := ha (evalExpr e₁ s)
  simp only [singletonHeap_map_eq, CellAdd] at hl
  rcases hl with ⟨π₃, hadd, hv, _⟩
  have hfull : π₃ = Perm.full := permAdd_unique hadd permAdd_half_half
  subst hfull
  refine ⟨?_, hv⟩
  rw [ptsTo]
  have hadd' : HeapAdd (singletonHeap (evalExpr e₁ s) Perm.half (evalExpr e₂ s))
      (singletonHeap (evalExpr e₁ s) Perm.half (evalExpr e₂ s))
      (singletonHeap (evalExpr e₁ s) Perm.full (evalExpr e₂ s)) :=
    heapAdd_singleton_half_half _ _
  rw [← hv] at ha
  exact heapAdd_unique ha hadd'

/-- Two `full` points-to assertions at the same location are mutually exclusive (`False`). -/
theorem ptsTo_full_sepConj_false (e₁ e₂ e₃ : Expr) :
    assnEntails (sepConj (ptsTo Perm.full e₁ e₂) (ptsTo Perm.full e₁ e₃)) assnFalse := by
  rintro s h ⟨h₁, h₂, ha, rfl, rfl⟩
  have ⟨hnone, _⟩ := heapAdd_full_left_none ha (singletonHeap_map_eq (evalExpr e₁ s) Perm.full (evalExpr e₂ s))
  simp at hnone

/-- `iterSep` is invariant under list permutations. -/
theorem iterSep_perm {L₁ L₂ : List LockId} (hperm : L₁.Perm L₂) (Γ : LockId → SAssn) :
    assnEquiv (iterSep L₁ Γ) (iterSep L₂ Γ) := by
  induction hperm with
  | nil => exact fun _ _ => Iff.rfl
  | cons r _ ih =>
      intro s h
      constructor <;> rintro ⟨h₁, h₂, ha, hr, hrs⟩
      · exact ⟨h₁, h₂, ha, hr, (ih s h₂).mp hrs⟩
      · exact ⟨h₁, h₂, ha, hr, (ih s h₂).mpr hrs⟩
  | swap r₁ r₂ L =>
      intro s h
      constructor
      · rintro ⟨h₁, h₂₃, ha, hr₁, ⟨h₂, h₃, hb, hr₂, hL⟩⟩
        rcases heapAdd_assoc_right hb ha with ⟨h₁₂, hc, hd⟩
        rcases heapAdd_assoc_left (heapAdd_comm hc) hd with ⟨h₁₃, he, hf⟩
        exact ⟨h₂, h₁₃, hf, hr₂, ⟨h₁, h₃, he, hr₁, hL⟩⟩
      · rintro ⟨h₂, h₁₃, ha, hr₂, ⟨h₁, h₃, hb, hr₁, hL⟩⟩
        rcases heapAdd_assoc_right hb ha with ⟨h₂₁, hc, hd⟩
        rcases heapAdd_assoc_left (heapAdd_comm hc) hd with ⟨h₂₃, he, hf⟩
        exact ⟨h₁, h₂₃, hf, hr₁, ⟨h₂, h₃, he, hr₂, hL⟩⟩
  | trans _ _ ih₁ ih₂ =>
      exact fun s h => (ih₁ s h).trans (ih₂ s h)

/-- Extracting a single lock `r ∈ L` from `iterSep L Γ` (for `Nodup` lists). -/
theorem iterSep_extract {L : List LockId} {r : LockId} (hr : r ∈ L) (Γ : LockId → SAssn) :
    assnEquiv (iterSep L Γ) (sepConj (Γ r) (iterSep (L.erase r) Γ)) := by
  have hperm : L.Perm (r :: L.erase r) := List.perm_cons_erase hr
  exact iterSep_perm hperm Γ

/-! ## Section 7: Precision (`Precise`) and Exact Distributivity Over Conjunction -/

/-- O'Hearn's precision predicate: for every store `s` and containing heap `h`, there is at most
    one subheap `h₀ ⊆ h` satisfying `R s h₀`. -/
def Precise (R : SAssn) : Prop :=
  ∀ s h h₁ h₂, SubHeap h₁ h → SubHeap h₂ h → R s h₁ → R s h₂ → h₁ = h₂

/-- `emp` is precise. -/
theorem precise_emp : Precise assnEmp := by
  intro _ _ _ _ _ _ h₁ h₂
  exact h₁.trans h₂.symm

/-- Every pure empty-heap assertion `assnPure φ` is precise. -/
theorem precise_pure (φ : Store → Prop) : Precise (assnPure φ) := by
  intro _ _ _ _ _ _ h₁ h₂
  exact h₁.2.trans h₂.2.symm

/-- Every fractional points-to assertion `e₁ ↦_π e₂` is precise. -/
theorem precise_ptsTo (π : Perm) (e₁ e₂ : Expr) : Precise (ptsTo π e₁ e₂) := by
  intro _ _ _ _ _ _ h₁ h₂
  exact h₁.trans h₂.symm

/-- Existential fractional points-to `e₁ ↦_π -` is precise (the containing heap pins the value). -/
theorem precise_ptsToAny (π : Perm) (e₁ : Expr) : Precise (ptsToAny π e₁) := by
  intro s h h₁ h₂ hsub₁ hsub₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
  subst hv₁; subst hv₂
  have hm₁ := subHeap_singleton_erasePerm hsub₁
  have hm₂ := subHeap_singleton_erasePerm hsub₂
  have hv : v₁ = v₂ := Option.some.inj (hm₁.symm.trans hm₂)
  subst hv
  rfl

/-- Precision is closed under separating conjunction (`Precise P → Precise Q → Precise (P ∗ Q)`). -/
theorem precise_sepConj {P Q : SAssn} (hP : Precise P) (hQ : Precise Q) :
    Precise (sepConj P Q) := by
  intro s h h₁ h₂ hsub₁ hsub₂ ⟨a₁, b₁, ha₁, hp₁, hq₁⟩ ⟨a₂, b₂, ha₂, hp₂, hq₂⟩
  have hsub_a₁ : SubHeap a₁ h := subHeap_trans ⟨b₁, ha₁⟩ hsub₁
  have hsub_a₂ : SubHeap a₂ h := subHeap_trans ⟨b₂, ha₂⟩ hsub₂
  have hsub_b₁ : SubHeap b₁ h := subHeap_trans ⟨a₁, heapAdd_comm ha₁⟩ hsub₁
  have hsub_b₂ : SubHeap b₂ h := subHeap_trans ⟨a₂, heapAdd_comm ha₂⟩ hsub₂
  have ha_eq : a₁ = a₂ := hP s h a₁ a₂ hsub_a₁ hsub_a₂ hp₁ hp₂
  have hb_eq : b₁ = b₂ := hQ s h b₁ b₂ hsub_b₁ hsub_b₂ hq₁ hq₂
  subst ha_eq; subst hb_eq
  exact heapAdd_unique ha₁ ha₂

/-- Iterated separating conjunction of precise invariants is precise. -/
theorem precise_iterSep {L : List LockId} {Γ : LockId → SAssn}
    (hΓ : ∀ r ∈ L, Precise (Γ r)) : Precise (iterSep L Γ) := by
  induction L with
  | nil => exact precise_emp
  | cons r rs ih =>
      exact precise_sepConj (hΓ r (by simp)) (ih (fun r' hr' => hΓ r' (by simp [hr'])))

/-- Strengthening a precise assertion by classical conjunction on the left remains precise. -/
theorem precise_and_left {P Q : SAssn} (hP : Precise P) : Precise (assnAnd P Q) :=
  fun s h h₁ h₂ hs₁ hs₂ ⟨hp₁, _⟩ ⟨hp₂, _⟩ => hP s h h₁ h₂ hs₁ hs₂ hp₁ hp₂

/-- Strengthening a precise assertion by classical conjunction on the right remains precise. -/
theorem precise_and_right {P Q : SAssn} (hQ : Precise Q) : Precise (assnAnd P Q) :=
  fun s h h₁ h₂ hs₁ hs₂ ⟨_, hq₁⟩ ⟨_, hq₂⟩ => hQ s h h₁ h₂ hs₁ hs₂ hq₁ hq₂

/-- Disjunction of two precise assertions guarded by mutually exclusive store predicates is precise. -/
theorem precise_disjoint_or {φ₁ φ₂ : Store → Prop} {P Q : SAssn}
    (hdisj : ∀ s, φ₁ s → ¬ φ₂ s) (hP : Precise P) (hQ : Precise Q) :
    Precise (assnOr (assnAnd (assnProp φ₁) P) (assnAnd (assnProp φ₂) Q)) := by
  intro s h h₁ h₂ hs₁ hs₂ hr₁ hr₂
  rcases hr₁ with ⟨hφ₁, hp₁⟩ | ⟨hφ₂, hq₁⟩ <;> rcases hr₂ with ⟨hφ₁', hp₂⟩ | ⟨hφ₂', hq₂⟩
  · exact hP s h h₁ h₂ hs₁ hs₂ hp₁ hp₂
  · exact absurd hφ₂' (hdisj s hφ₁)
  · exact absurd hφ₂ (hdisj s hφ₁')
  · exact hQ s h h₁ h₂ hs₁ hs₂ hq₁ hq₂

/-- A two-hop pointer chain `∃ p v, (e ↦_full p) ∗ (p ↦_full v)` is precise:
    the containing heap uniquely determines the intermediate pointer `p` and payload `v`. -/
theorem precise_exists_ptsTo_chain (e : Expr) :
    Precise (assnExists (fun p => assnExists (fun v =>
      sepConj (ptsTo Perm.full e (Expr.lit p)) (ptsTo Perm.full (Expr.lit p) (Expr.lit v))))) := by
  intro s h h₁ h₂ hs₁ hs₂ ⟨p₁, v₁, a₁, b₁, ha₁, hpa₁, hpb₁⟩ ⟨p₂, v₂, a₂, b₂, ha₂, hpa₂, hpb₂⟩
  rw [ptsTo] at hpa₁ hpb₁ hpa₂ hpb₂
  subst hpa₁; subst hpb₁; subst hpa₂; subst hpb₂
  have hsub_a₁ : SubHeap (singletonHeap (evalExpr e s) Perm.full p₁) h :=
    subHeap_trans ⟨singletonHeap p₁ Perm.full v₁, ha₁⟩ hs₁
  have hsub_a₂ : SubHeap (singletonHeap (evalExpr e s) Perm.full p₂) h :=
    subHeap_trans ⟨singletonHeap p₂ Perm.full v₂, ha₂⟩ hs₂
  have hp : p₁ = p₂ :=
    Option.some.inj ((subHeap_singleton_erasePerm hsub_a₁).symm.trans
      (subHeap_singleton_erasePerm hsub_a₂))
  subst hp
  have hsub_b₁ : SubHeap (singletonHeap p₁ Perm.full v₁) h :=
    subHeap_trans ⟨singletonHeap (evalExpr e s) Perm.full p₁, heapAdd_comm ha₁⟩ hs₁
  have hsub_b₂ : SubHeap (singletonHeap p₁ Perm.full v₂) h :=
    subHeap_trans ⟨singletonHeap (evalExpr e s) Perm.full p₁, heapAdd_comm ha₂⟩ hs₂
  have hv : v₁ = v₂ :=
    Option.some.inj ((subHeap_singleton_erasePerm hsub_b₁).symm.trans
      (subHeap_singleton_erasePerm hsub_b₂))
  subst hv
  exact heapAdd_unique ha₁ ha₂

/-- **O'Hearn's Precise Distributivity Theorem:**
    Whenever `R` is precise, separating conjunction with `R` distributes over classical
    conjunction: `((P ∧ Q) ∗ R) ↔ ((P ∗ R) ∧ (Q ∗ R))`. -/
theorem precise_sepConj_and_distrib {P Q R : SAssn} (hR : Precise R) :
    assnEquiv (sepConj (assnAnd P Q) R) (assnAnd (sepConj P R) (sepConj Q R)) := by
  intro s h
  constructor
  · rintro ⟨h₁, hr, ha, ⟨hp, hq⟩, hrr⟩
    exact ⟨⟨h₁, hr, ha, hp, hrr⟩, ⟨h₁, hr, ha, hq, hrr⟩⟩
  · rintro ⟨⟨h₁, r₁, ha₁, hp, hr₁⟩, ⟨h₂, r₂, ha₂, hq, hr₂⟩⟩
    have hsub₁ : SubHeap r₁ h := ⟨h₁, heapAdd_comm ha₁⟩
    have hsub₂ : SubHeap r₂ h := ⟨h₂, heapAdd_comm ha₂⟩
    have hreq : r₁ = r₂ := hR s h r₁ r₂ hsub₁ hsub₂ hr₁ hr₂
    subst hreq
    have h12eq : h₁ = h₂ := heapAdd_cancel_right ha₁ ha₂
    subst h12eq
    exact ⟨h₁, r₁, ha₁, ⟨hp, hq⟩, hr₁⟩

/-- Symmetric precise distributivity on the left: `(R ∗ (P ∧ Q)) ↔ ((R ∗ P) ∧ (R ∗ Q))`. -/
theorem precise_sepConj_and_distrib_left {P Q R : SAssn} (hR : Precise R) :
    assnEquiv (sepConj R (assnAnd P Q)) (assnAnd (sepConj R P) (sepConj R Q)) := by
  intro s h
  constructor
  · intro hL
    have hR' := (precise_sepConj_and_distrib hR s h).mp ((sepConj_comm R (assnAnd P Q) s h).mp hL)
    exact ⟨(sepConj_comm P R s h).mp hR'.1, (sepConj_comm Q R s h).mp hR'.2⟩
  · rintro ⟨h₁, h₂⟩
    have hM := (precise_sepConj_and_distrib hR s h).mpr
      ⟨(sepConj_comm R P s h).mp h₁, (sepConj_comm R Q s h).mp h₂⟩
    exact (sepConj_comm (assnAnd P Q) R s h).mp hM

/-- **Imprecision Witness:** `emp ∨ (e₁ ↦_π e₂)` is NOT precise: inside the singleton heap
    `{e₁ ↦_π e₂}`, both `empHeap` and the full singleton heap satisfy the assertion. -/
theorem not_precise_emp_or_ptsTo (π : Perm) (e₁ e₂ : Expr) :
    ¬ Precise (assnOr assnEmp (ptsTo π e₁ e₂)) := by
  intro hprec
  let s : Store := fun _ => 0
  let h : PHeap := singletonHeap (evalExpr e₁ s) π (evalExpr e₂ s)
  have heq : empHeap = h :=
    hprec s h empHeap h (subHeap_emp h) (subHeap_refl h) (Or.inl rfl) (Or.inr rfl)
  exact singletonHeap_ne_emp (evalExpr e₁ s) π (evalExpr e₂ s) heq.symm

end PNP.OH07ParallelHeapAndPermCore
