/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Partial-Heap PCM & Bunched-Implications (`BI`) Algebra of Separation Logic (Reynolds 2002)

This module mechanizes the semantic foundations of John C. Reynolds's Separation Logic
(*Separation logic: a logic for shared mutable data structures*, LICS 2002, pp. 55–74,
`doi:10.1109/lics.2002.1029817`), building on the local-reasoning foundations of O'Hearn,
Reynolds, and Yang (2001) and the BI-pointer semantics of Ishtiaq and O'Hearn (2001).

## Main Components

1. **Stores, Expressions, and Finite-Domain Partial Heaps (`Section 1`):**
   - Natural-number program variables (`Var`), values (`Val`), memory addresses (`Loc`, with `0`
     reserved as the null pointer), variable stores (`Store := Var → Val`), and functional store
     updates (`updateStore`).
   - Arithmetic expressions (`Expr`) and Boolean expressions (`BExpr`) with evaluators (`Expr.eval`,
     `BExpr.eval`), syntactic free-variable predicates (`Expr.FreeIn`, `BExpr.FreeIn`), and
     capture-free substitution (`Expr.subst`).
   - Finite-domain partial heaps (`Heap`: partial map `val : Loc → Option Val` together with a
     finite-support witness `∃ B, ∀ l ≥ B, val l = none`), ensuring extensional equality
     (`Heap.ext`) and unconditional fresh-cell existence (`Heap.exists_fresh`,
     `Heap.exists_fresh_pair`).
   - Full partial commutative monoid (PCM) algebra: empty heap `empHeap`, singleton cell
     `singletonHeap l v`, heap disjointness (`HeapDisj`), disjoint union (`heapUnion`), in-place
     cell update (`updateHeap`), cell deallocation (`removeHeap`), and subheap order (`HeapSub`),
     satisfying commutativity, associativity, left/right units, disjointness symmetry, and
     left/right cancellativity.
2. **Separation Logic Assertion Algebra (`Section 2`):**
   - Assertions `SAssn := Store → Heap → Prop`, semantic entailment (`⊢ₛ`), and equivalence
     (`≡ₛ`).
   - Connectives: `sEmp` (`emp`), `sPtsTo` (`e₁ ↦ e₂`), `sPtsToAny` (`e ↦ _`), heap-independent
     pure assertions (`sPure`, `sPureProp`), classical connectives (`sTrue`, `sFalse`, `sAnd`,
     `sOr`, `sImp`, `sNot`, `sExists`, `sForall`), **Separating Conjunction** (`sepConj`, `∗`),
     **Separating Implication / Magic Wand** (`sepWand`, `-∗`), and iterated separating
     conjunction (`bigSep`).
   - Store substitution (`assnSubst`) and semantic variable independence (`AssnIndep`, `AssnFV`).
   - Semantic assertion classes from Reynolds (2002, §2.3–§3): `IsPure`, `IsIntuitionistic`
     (with characterization `IsIntuitionistic P ↔ (P ∗ True ≡ₛ P)`), `IsPrecise` (with closure
     under `∗` and distributivity over `∧`), and `IsStrictlyExact`.
3. **Flagship Theorem 1 — Bunched-Implications (`BI`) Algebra (`Section 3`):**
   - Commutative monoid laws for `(SAssn, ∗, emp)` up to `≡ₛ`, monotonicity, distributivity over
     `∃` and `∨`, `(∗, -∗)` adjunction (`(P ∗ Q ⊢ₛ R) ↔ (P ⊢ₛ Q -∗ R)`), modus ponens,
     **Non-Aliasing Law** (`(e₁ ↦ v₁ ∗ e₂ ↦ v₂) ⊢ₛ ⌜e₁ ≠ e₂⌝`), and **Failure of Contraction &
     Weakening** (`l ↦ v ⊬ (l ↦ v) ∗ (l ↦ v)` and `(l₁ ↦ v₁) ∗ (l₂ ↦ v₂) ⊬ l₁ ↦ v₁`),
     bundled in `reynolds02_bi_algebra_theorem`.

## Prior Art

Separation logic and its BI-pointer model were developed by Ishtiaq and O'Hearn (2001),
O'Hearn, Reynolds, and Yang (2001), Reynolds (2002), and Yang and O'Hearn (2002). Influential
prior mechanizations include Iris, VST, Bedrock, and Charge! in Coq, Isabelle/HOL separation
logic libraries, and Lean 4 separation-logic frameworks.
-/

set_option autoImplicit false

namespace PNP.Reynolds02HeapAndSepConjCore

/-! ## Section 1: Variables, Stores, Expressions, and Partial-Heap PCM -/

/-- Program variables indexed by natural numbers. -/
abbrev Var : Type := Nat

/-- Stored integer/pointer values represented as natural numbers (with `0` denoting null). -/
abbrev Val : Type := Nat

/-- Heap memory addresses (with `0` reserved for the null pointer in linked structures). -/
abbrev Loc : Type := Nat

/-- Variable store mapping each program variable to its current value. -/
abbrev Store : Type := Var → Val

/-- Functional store update setting variable `x` to `v`. -/
def updateStore (s : Store) (x : Var) (v : Val) : Store :=
  fun y => if y = x then v else s y

/-- Reading the updated variable returns the newly written value. -/
@[simp] theorem updateStore_self (s : Store) (x : Var) (v : Val) :
    updateStore s x v x = v := by
  simp [updateStore]

/-- Updating `x` leaves any distinct variable `y ≠ x` unchanged. -/
@[simp] theorem updateStore_ne (s : Store) {x y : Var} (h : y ≠ x) (v : Val) :
    updateStore s x v y = s y := by
  simp [updateStore, h]

/-- Consecutive updates to the same variable keep only the outer update. -/
@[simp] theorem updateStore_idem (s : Store) (x : Var) (v₁ v₂ : Val) :
    updateStore (updateStore s x v₁) x v₂ = updateStore s x v₂ := by
  funext y
  by_cases h : y = x <;> simp [updateStore, h]

/-- Updating a variable to its existing value is the identity on stores. -/
@[simp] theorem updateStore_same (s : Store) (x : Var) :
    updateStore s x (s x) = s := by
  funext y
  by_cases h : y = x <;> simp [updateStore, h]

/-- Updates to distinct variables commute. -/
theorem updateStore_comm (s : Store) {x y : Var} (h : x ≠ y) (v₁ v₂ : Val) :
    updateStore (updateStore s x v₁) y v₂ = updateStore (updateStore s y v₂) x v₁ := by
  funext z
  by_cases hzx : z = x
  · subst hzx
    simp [updateStore, h]
  · by_cases hzy : z = y
    · subst hzy
      simp [updateStore, Ne.symm h]
    · simp [updateStore, hzx, hzy]

/-- Arithmetic expressions of the pointer language (pure, heap-independent). -/
inductive Expr : Type where
  | const (n : Val) : Expr
  | var (x : Var) : Expr
  | add (e₁ e₂ : Expr) : Expr
  | sub (e₁ e₂ : Expr) : Expr
  | mul (e₁ e₂ : Expr) : Expr
  deriving DecidableEq, Repr

/-- Evaluate an arithmetic expression in a store `s`. -/
def Expr.eval : Expr → Store → Val
  | .const n, _ => n
  | .var x, s => s x
  | .add e₁ e₂, s => e₁.eval s + e₂.eval s
  | .sub e₁ e₂, s => e₁.eval s - e₂.eval s
  | .mul e₁ e₂, s => e₁.eval s * e₂.eval s

/-- Evaluation of a constant expression. -/
@[simp] theorem Expr.eval_const (n : Val) (s : Store) : (Expr.const n).eval s = n := rfl

/-- Evaluation of a variable expression. -/
@[simp] theorem Expr.eval_var (x : Var) (s : Store) : (Expr.var x).eval s = s x := rfl

/-- Evaluation of an addition expression. -/
@[simp] theorem Expr.eval_add (e₁ e₂ : Expr) (s : Store) :
    (Expr.add e₁ e₂).eval s = e₁.eval s + e₂.eval s := rfl

/-- Evaluation of a subtraction expression. -/
@[simp] theorem Expr.eval_sub (e₁ e₂ : Expr) (s : Store) :
    (Expr.sub e₁ e₂).eval s = e₁.eval s - e₂.eval s := rfl

/-- Evaluation of a multiplication expression. -/
@[simp] theorem Expr.eval_mul (e₁ e₂ : Expr) (s : Store) :
    (Expr.mul e₁ e₂).eval s = e₁.eval s * e₂.eval s := rfl

/-- Syntactic occurrence of variable `x` in expression `e`. -/
def Expr.FreeIn (x : Var) : Expr → Prop
  | .const _ => False
  | .var y => x = y
  | .add e₁ e₂ => e₁.FreeIn x ∨ e₂.FreeIn x
  | .sub e₁ e₂ => e₁.FreeIn x ∨ e₂.FreeIn x
  | .mul e₁ e₂ => e₁.FreeIn x ∨ e₂.FreeIn x

/-- Updating a variable not occurring in `e` does not change `e.eval`. -/
theorem Expr.eval_updateStore_of_not_freeIn {e : Expr} {x : Var} (h : ¬ e.FreeIn x)
    (s : Store) (v : Val) : e.eval (updateStore s x v) = e.eval s := by
  induction e with
  | const n => rfl
  | var y =>
    simp only [Expr.FreeIn] at h
    have hne : y ≠ x := fun hyx => h hyx.symm
    simp [Expr.eval, updateStore_ne s hne]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.FreeIn, not_or] at h
    simp [Expr.eval, ih₁ h.1, ih₂ h.2]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.FreeIn, not_or] at h
    simp [Expr.eval, ih₁ h.1, ih₂ h.2]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.FreeIn, not_or] at h
    simp [Expr.eval, ih₁ h.1, ih₂ h.2]

/-- Syntactic substitution of expression `e'` for variable `x` inside `e`. -/
def Expr.subst : Expr → Var → Expr → Expr
  | .const n, _, _ => .const n
  | .var y, x, e' => if y = x then e' else .var y
  | .add e₁ e₂, x, e' => .add (e₁.subst x e') (e₂.subst x e')
  | .sub e₁ e₂, x, e' => .sub (e₁.subst x e') (e₂.subst x e')
  | .mul e₁ e₂, x, e' => .mul (e₁.subst x e') (e₂.subst x e')

/-- Syntactic substitution agrees with semantic store update. -/
theorem Expr.eval_subst (e : Expr) (x : Var) (e' : Expr) (s : Store) :
    (e.subst x e').eval s = e.eval (updateStore s x (e'.eval s)) := by
  induction e with
  | const n => rfl
  | var y =>
    by_cases h : y = x <;> simp [Expr.subst, Expr.eval, updateStore, h]
  | add e₁ e₂ ih₁ ih₂ => simp [Expr.subst, Expr.eval, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [Expr.subst, Expr.eval, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ => simp [Expr.subst, Expr.eval, ih₁, ih₂]

/-- Boolean expressions of the pointer language (pure, heap-independent). -/
inductive BExpr : Type where
  | btrue : BExpr
  | bfalse : BExpr
  | eq (e₁ e₂ : Expr) : BExpr
  | lt (e₁ e₂ : Expr) : BExpr
  | not (b : BExpr) : BExpr
  | and (b₁ b₂ : BExpr) : BExpr
  | or (b₁ b₂ : BExpr) : BExpr
  deriving DecidableEq, Repr

/-- Evaluate a Boolean expression in a store `s`. -/
def BExpr.eval : BExpr → Store → Bool
  | .btrue, _ => true
  | .bfalse, _ => false
  | .eq e₁ e₂, s => decide (e₁.eval s = e₂.eval s)
  | .lt e₁ e₂, s => decide (e₁.eval s < e₂.eval s)
  | .not b, s => !(b.eval s)
  | .and b₁ b₂, s => b₁.eval s && b₂.eval s
  | .or b₁ b₂, s => b₁.eval s || b₂.eval s

/-- Syntactic occurrence of variable `x` in Boolean expression `b`. -/
def BExpr.FreeIn (x : Var) : BExpr → Prop
  | .btrue => False
  | .bfalse => False
  | .eq e₁ e₂ => e₁.FreeIn x ∨ e₂.FreeIn x
  | .lt e₁ e₂ => e₁.FreeIn x ∨ e₂.FreeIn x
  | .not b => b.FreeIn x
  | .and b₁ b₂ => b₁.FreeIn x ∨ b₂.FreeIn x
  | .or b₁ b₂ => b₁.FreeIn x ∨ b₂.FreeIn x

/-- Updating a variable not occurring in `b` preserves `b.eval`. -/
theorem BExpr.eval_updateStore_of_not_freeIn {b : BExpr} {x : Var} (h : ¬ b.FreeIn x)
    (s : Store) (v : Val) : b.eval (updateStore s x v) = b.eval s := by
  induction b with
  | btrue => rfl
  | bfalse => rfl
  | eq e₁ e₂ =>
    simp only [BExpr.FreeIn, not_or] at h
    simp [BExpr.eval, Expr.eval_updateStore_of_not_freeIn h.1,
      Expr.eval_updateStore_of_not_freeIn h.2]
  | lt e₁ e₂ =>
    simp only [BExpr.FreeIn, not_or] at h
    simp [BExpr.eval, Expr.eval_updateStore_of_not_freeIn h.1,
      Expr.eval_updateStore_of_not_freeIn h.2]
  | not b ih =>
    simp only [BExpr.FreeIn] at h
    simp [BExpr.eval, ih h]
  | and b₁ b₂ ih₁ ih₂ =>
    simp only [BExpr.FreeIn, not_or] at h
    simp [BExpr.eval, ih₁ h.1, ih₂ h.2]
  | or b₁ b₂ ih₁ ih₂ =>
    simp only [BExpr.FreeIn, not_or] at h
    simp [BExpr.eval, ih₁ h.1, ih₂ h.2]

/-! ### Finite-Domain Partial Heaps (`Heap`) -/

/-- A finite-domain partial heap mapping memory addresses (`Loc`) to optional values (`Val`).
Finite support (`∃ B, ∀ l ≥ B, val l = none`) matches Reynolds (2002, §2.1) and guarantees
both extensional equality (`Heap.ext`) and unconditional existence of fresh addresses for
allocation, which is required for Safety Monotonicity. -/
structure Heap where
  -- Partial memory map from locations to values.
  val : Loc → Option Val
  -- Finite-domain witness: every address at or above `B` is unallocated.
  finite : ∃ B : Loc, ∀ l : Loc, B ≤ l → val l = none

/-- Extensionality for finite-domain heaps: equality is determined purely by `val`. -/
@[ext] theorem Heap.ext {h₁ h₂ : Heap} (h : ∀ l : Loc, h₁.val l = h₂.val l) : h₁ = h₂ := by
  cases h₁
  cases h₂
  congr
  funext l
  exact h l

/-- Every finite-domain heap admits a fresh nonzero address. -/
theorem Heap.exists_fresh (h : Heap) : ∃ l : Loc, l ≠ 0 ∧ h.val l = none := by
  rcases h.finite with ⟨B, hB⟩
  refine ⟨B + 1, Nat.succ_ne_zero B, hB (B + 1) (Nat.le_succ B)⟩

/-- Every finite-domain heap admits a fresh contiguous pair `(l, l + 1)` with `l ≠ 0`. -/
theorem Heap.exists_fresh_pair (h : Heap) :
    ∃ l : Loc, l ≠ 0 ∧ h.val l = none ∧ h.val (l + 1) = none := by
  rcases h.finite with ⟨B, hB⟩
  refine ⟨B + 1, Nat.succ_ne_zero B, hB (B + 1) (Nat.le_succ B),
    hB (B + 2) (Nat.le_trans (Nat.le_succ B) (Nat.le_succ (B + 1)))⟩

/-- The empty partial heap with empty domain. -/
def empHeap : Heap where
  val := fun _ => none
  finite := ⟨0, fun _ _ => rfl⟩

/-- Every lookup in `empHeap` returns `none`. -/
@[simp] theorem empHeap_val (l : Loc) : empHeap.val l = none := rfl

/-- Singleton heap mapping address `l` to value `v` and all other addresses to `none`. -/
def singletonHeap (l : Loc) (v : Val) : Heap where
  val := fun a => if a = l then some v else none
  finite := ⟨l + 1, fun a ha => by
    have hne : a ≠ l := Nat.ne_of_gt ha
    simp [hne]⟩

/-- Lookup at the singleton address returns `some v`. -/
@[simp] theorem singletonHeap_val_self (l : Loc) (v : Val) :
    (singletonHeap l v).val l = some v := by
  simp [singletonHeap]

/-- Lookup at any address distinct from `l` returns `none`. -/
@[simp] theorem singletonHeap_val_ne {l a : Loc} (h : a ≠ l) (v : Val) :
    (singletonHeap l v).val a = none := by
  simp [singletonHeap, h]

/-- Equality of singleton heaps characterizes equality of both address and value. -/
theorem singletonHeap_inj {l₁ l₂ : Loc} {v₁ v₂ : Val}
    (h : singletonHeap l₁ v₁ = singletonHeap l₂ v₂) : l₁ = l₂ ∧ v₁ = v₂ := by
  have h1 : (singletonHeap l₁ v₁).val l₁ = (singletonHeap l₂ v₂).val l₁ := by rw [h]
  simp only [singletonHeap] at h1
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [↓reduceIte, Option.some.injEq] at h1
    exact ⟨rfl, h1⟩
  · simp [hl] at h1

/-- A singleton heap is never equal to the empty heap. -/
theorem singletonHeap_ne_empHeap (l : Loc) (v : Val) : singletonHeap l v ≠ empHeap := by
  intro h
  have h1 : (singletonHeap l v).val l = empHeap.val l := by rw [h]
  simp [singletonHeap, empHeap] at h1

/-- Pointwise update of heap `h` setting address `l` to `some v`. -/
def updateHeap (h : Heap) (l : Loc) (v : Val) : Heap where
  val := fun a => if a = l then some v else h.val a
  finite := by
    rcases h.finite with ⟨B, hB⟩
    refine ⟨max B (l + 1), fun a ha => ?_⟩
    have hne : a ≠ l := Nat.ne_of_gt (Nat.le_trans (Nat.le_max_right B (l + 1)) ha)
    have hBa : B ≤ a := Nat.le_trans (Nat.le_max_left B (l + 1)) ha
    simp [hne, hB a hBa]

/-- Reading the updated location returns `some v`. -/
@[simp] theorem updateHeap_val_self (h : Heap) (l : Loc) (v : Val) :
    (updateHeap h l v).val l = some v := by
  simp [updateHeap]

/-- Reading any other location preserves the old heap entry. -/
@[simp] theorem updateHeap_val_ne (h : Heap) {l a : Loc} (hne : a ≠ l) (v : Val) :
    (updateHeap h l v).val a = h.val a := by
  simp [updateHeap, hne]

/-- Updating `empHeap` at `l` yields `singletonHeap l v`. -/
@[simp] theorem updateHeap_empHeap (l : Loc) (v : Val) :
    updateHeap empHeap l v = singletonHeap l v := by
  ext a
  by_cases ha : a = l <;> simp [updateHeap, singletonHeap, ha]

/-- Removing address `l` from heap `h` (deallocation). -/
def removeHeap (h : Heap) (l : Loc) : Heap where
  val := fun a => if a = l then none else h.val a
  finite := by
    rcases h.finite with ⟨B, hB⟩
    refine ⟨B, fun a ha => ?_⟩
    by_cases hEq : a = l <;> simp [hEq, hB a ha]

/-- Reading a removed location returns `none`. -/
@[simp] theorem removeHeap_val_self (h : Heap) (l : Loc) :
    (removeHeap h l).val l = none := by
  simp [removeHeap]

/-- Reading any location other than `l` is unchanged by `removeHeap`. -/
@[simp] theorem removeHeap_val_ne (h : Heap) {l a : Loc} (hne : a ≠ l) :
    (removeHeap h l).val a = h.val a := by
  simp [removeHeap, hne]

/-- Removing the unique cell of a singleton heap yields `empHeap`. -/
@[simp] theorem removeHeap_singleton (l : Loc) (v : Val) :
    removeHeap (singletonHeap l v) l = empHeap := by
  ext a
  by_cases ha : a = l <;> simp [removeHeap, singletonHeap, ha]

/-- Two heaps are disjoint when no address is allocated in both. -/
def HeapDisj (h₁ h₂ : Heap) : Prop :=
  ∀ l : Loc, h₁.val l = none ∨ h₂.val l = none

/-- Left-biased heap union (exact disjoint union whenever `HeapDisj h₁ h₂`). -/
def heapUnion (h₁ h₂ : Heap) : Heap where
  val := fun l => match h₁.val l with
    | some v => some v
    | none => h₂.val l
  finite := by
    rcases h₁.finite with ⟨B₁, hB₁⟩
    rcases h₂.finite with ⟨B₂, hB₂⟩
    refine ⟨max B₁ B₂, fun l hl => ?_⟩
    have h1 : B₁ ≤ l := Nat.le_trans (Nat.le_max_left B₁ B₂) hl
    have h2 : B₂ ≤ l := Nat.le_trans (Nat.le_max_right B₁ B₂) hl
    simp [hB₁ l h1, hB₂ l h2]

/-- Subheap ordering: every cell present in `h₁` is present with the same value in `h₂`. -/
def HeapSub (h₁ h₂ : Heap) : Prop :=
  ∀ l v, h₁.val l = some v → h₂.val l = some v

/-- Pointwise evaluation of `heapUnion` when `h₁` allocates `l`. -/
theorem heapUnion_val_of_left {h₁ h₂ : Heap} {l : Loc} {v : Val} (h : h₁.val l = some v) :
    (heapUnion h₁ h₂).val l = some v := by
  simp [heapUnion, h]

/-- Pointwise evaluation of `heapUnion` when `h₁` does not allocate `l`. -/
theorem heapUnion_val_of_left_none {h₁ h₂ : Heap} {l : Loc} (h : h₁.val l = none) :
    (heapUnion h₁ h₂).val l = h₂.val l := by
  simp [heapUnion, h]

/-- Pointwise evaluation of `heapUnion` when `h₂` allocates `l` under disjointness. -/
theorem heapUnion_val_of_right {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) {l : Loc} {v : Val}
    (h : h₂.val l = some v) : (heapUnion h₁ h₂).val l = some v := by
  rcases hd l with h1 | h2
  · simp [heapUnion, h1, h]
  · rw [h2] at h; cases h

/-- A location is unallocated in `heapUnion h₁ h₂` iff it is unallocated in both heaps. -/
theorem heapUnion_val_none_iff (h₁ h₂ : Heap) (l : Loc) :
    (heapUnion h₁ h₂).val l = none ↔ h₁.val l = none ∧ h₂.val l = none := by
  unfold heapUnion
  cases h1 : h₁.val l with
  | none => simp [h1]
  | some v => simp [h1]

/-- Disjointness is symmetric. -/
theorem heapDisj_symm {h₁ h₂ : Heap} (h : HeapDisj h₁ h₂) : HeapDisj h₂ h₁ :=
  fun l => (h l).symm

/-- Disjointness symmetry as an equivalence. -/
theorem heapDisj_comm (h₁ h₂ : Heap) : HeapDisj h₁ h₂ ↔ HeapDisj h₂ h₁ :=
  ⟨heapDisj_symm, heapDisj_symm⟩

/-- Disjoint heaps never both allocate the same location. -/
theorem heapDisj_not_both_some {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) {l : Loc} {v₁ v₂ : Val}
    (h1 : h₁.val l = some v₁) (h2 : h₂.val l = some v₂) : False := by
  rcases hd l with hn | hn
  · rw [hn] at h1; cases h1
  · rw [hn] at h2; cases h2

/-- `empHeap` is disjoint from every heap on the left. -/
@[simp] theorem heapDisj_emp_left (h : Heap) : HeapDisj empHeap h :=
  fun _ => Or.inl rfl

/-- `empHeap` is disjoint from every heap on the right. -/
@[simp] theorem heapDisj_emp_right (h : Heap) : HeapDisj h empHeap :=
  fun _ => Or.inr rfl

/-- `empHeap` is a left unit for `heapUnion`. -/
@[simp] theorem heapUnion_emp_left (h : Heap) : heapUnion empHeap h = h := by
  apply Heap.ext; intro l
  simp [heapUnion]

/-- `empHeap` is a right unit for `heapUnion`. -/
@[simp] theorem heapUnion_emp_right (h : Heap) : heapUnion h empHeap = h := by
  apply Heap.ext; intro l
  simp only [heapUnion]
  cases h.val l <;> rfl

/-- `heapUnion` is commutative on disjoint heaps. -/
theorem heapUnion_comm {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) :
    heapUnion h₁ h₂ = heapUnion h₂ h₁ := by
  apply Heap.ext; intro l
  simp only [heapUnion]
  rcases hd l with h1 | h2
  · simp only [h1]
    cases h₂.val l <;> rfl
  · simp only [h2]
    cases h₁.val l <;> rfl

/-- `heapUnion` is unconditionally associative. -/
theorem heapUnion_assoc (h₁ h₂ h₃ : Heap) :
    heapUnion (heapUnion h₁ h₂) h₃ = heapUnion h₁ (heapUnion h₂ h₃) := by
  apply Heap.ext; intro l
  simp only [heapUnion]
  cases h₁.val l with
  | some v => rfl
  | none => cases h₂.val l <;> rfl

/-- Disjointness against a union on the left decomposes conjunctively. -/
theorem heapDisj_union_left_iff (h₁ h₂ h₃ : Heap) :
    HeapDisj (heapUnion h₁ h₂) h₃ ↔ HeapDisj h₁ h₃ ∧ HeapDisj h₂ h₃ := by
  constructor
  · intro hd
    refine ⟨fun l => ?_, fun l => ?_⟩
    · rcases hd l with h12 | h3
      · exact Or.inl ((heapUnion_val_none_iff h₁ h₂ l).mp h12).1
      · exact Or.inr h3
    · rcases hd l with h12 | h3
      · exact Or.inl ((heapUnion_val_none_iff h₁ h₂ l).mp h12).2
      · exact Or.inr h3
  · rintro ⟨hd1, hd2⟩ l
    rcases hd1 l with h1 | h3
    · rcases hd2 l with h2 | h3'
      · exact Or.inl ((heapUnion_val_none_iff h₁ h₂ l).mpr ⟨h1, h2⟩)
      · exact Or.inr h3'
    · exact Or.inr h3

/-- Disjointness against a union on the right decomposes conjunctively. -/
theorem heapDisj_union_right_iff (h₁ h₂ h₃ : Heap) :
    HeapDisj h₁ (heapUnion h₂ h₃) ↔ HeapDisj h₁ h₂ ∧ HeapDisj h₁ h₃ := by
  rw [heapDisj_comm, heapDisj_union_left_iff, heapDisj_comm h₂ h₁, heapDisj_comm h₃ h₁]

/-- Left cancellativity of disjoint heap union: `h ∪ h₁ = h ∪ h₂` implies `h₁ = h₂`. -/
theorem heapUnion_cancel_left {h h₁ h₂ : Heap}
    (hd₁ : HeapDisj h h₁) (hd₂ : HeapDisj h h₂)
    (heq : heapUnion h h₁ = heapUnion h h₂) : h₁ = h₂ := by
  apply Heap.ext
  intro l
  have hl : (heapUnion h h₁).val l = (heapUnion h h₂).val l := by rw [heq]
  cases h0 : h.val l with
  | none =>
    simpa [heapUnion, h0] using hl
  | some v =>
    rcases hd₁ l with hn | h1n
    · rw [hn] at h0; cases h0
    · rcases hd₂ l with hn | h2n
      · rw [hn] at h0; cases h0
      · rw [h1n, h2n]

/-- Right cancellativity of disjoint heap union: `h₁ ∪ h = h₂ ∪ h` implies `h₁ = h₂`. -/
theorem heapUnion_cancel_right {h₁ h₂ h : Heap}
    (hd₁ : HeapDisj h₁ h) (hd₂ : HeapDisj h₂ h)
    (heq : heapUnion h₁ h = heapUnion h₂ h) : h₁ = h₂ := by
  apply heapUnion_cancel_left (heapDisj_symm hd₁) (heapDisj_symm hd₂)
  rw [heapUnion_comm (heapDisj_symm hd₁), heapUnion_comm (heapDisj_symm hd₂), heq]

/-- If `heapUnion h₁ h₂ = empHeap`, then both `h₁` and `h₂` are `empHeap`. -/
theorem heapUnion_eq_emp_iff (h₁ h₂ : Heap) :
    heapUnion h₁ h₂ = empHeap ↔ h₁ = empHeap ∧ h₂ = empHeap := by
  constructor
  · intro heq
    constructor
    · apply Heap.ext
      intro l
      have hl : (heapUnion h₁ h₂).val l = none := by rw [heq]; rfl
      exact ((heapUnion_val_none_iff h₁ h₂ l).mp hl).1
    · apply Heap.ext
      intro l
      have hl : (heapUnion h₁ h₂).val l = none := by rw [heq]; rfl
      exact ((heapUnion_val_none_iff h₁ h₂ l).mp hl).2
  · rintro ⟨rfl, rfl⟩
    exact heapUnion_emp_left empHeap

/-- A singleton heap is disjoint from `h` iff `h` does not allocate its location. -/
theorem heapDisj_singleton_left_iff (l : Loc) (v : Val) (h : Heap) :
    HeapDisj (singletonHeap l v) h ↔ h.val l = none := by
  constructor
  · intro hd
    rcases hd l with hs | hh
    · simp [singletonHeap] at hs
    · exact hh
  · intro hh a
    by_cases ha : a = l
    · subst ha; exact Or.inr hh
    · exact Or.inl (singletonHeap_val_ne ha v)

/-- `h` is disjoint from a singleton heap iff `h` does not allocate its location. -/
theorem heapDisj_singleton_right_iff (h : Heap) (l : Loc) (v : Val) :
    HeapDisj h (singletonHeap l v) ↔ h.val l = none := by
  rw [heapDisj_comm, heapDisj_singleton_left_iff]

/-- Two singleton heaps are disjoint iff their addresses are distinct. -/
theorem heapDisj_singleton_singleton_iff (l₁ l₂ : Loc) (v₁ v₂ : Val) :
    HeapDisj (singletonHeap l₁ v₁) (singletonHeap l₂ v₂) ↔ l₁ ≠ l₂ := by
  rw [heapDisj_singleton_left_iff]
  by_cases h : l₁ = l₂
  · subst h; simp [singletonHeap]
  · simp [singletonHeap, h]

/-- Union with a fresh singleton equals `updateHeap`. -/
theorem heapUnion_singleton_eq_updateHeap {h : Heap} {l : Loc} (hl : h.val l = none) (v : Val) :
    heapUnion (singletonHeap l v) h = updateHeap h l v := by
  ext a
  by_cases ha : a = l
  · subst ha; simp [heapUnion, singletonHeap, updateHeap]
  · simp [heapUnion, singletonHeap, updateHeap, ha]

/-- Updating an already-allocated cell of `h₁` preserves disjointness with `h₂`. -/
theorem heapDisj_updateHeap_left {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) {l : Loc} {v₀ : Val}
    (hl : h₁.val l = some v₀) (v : Val) : HeapDisj (updateHeap h₁ l v) h₂ := by
  intro a
  by_cases ha : a = l
  · subst ha
    rcases hd a with h1 | h2
    · rw [h1] at hl; cases hl
    · exact Or.inr h2
  · simp only [updateHeap_val_ne h₁ ha]
    exact hd a

/-- Updating an already-allocated cell of `h₁` commutes with `heapUnion`. -/
theorem updateHeap_heapUnion_left {h₁ h₂ : Heap} {l : Loc} {v₀ : Val}
    (hl : h₁.val l = some v₀) (v : Val) :
    updateHeap (heapUnion h₁ h₂) l v = heapUnion (updateHeap h₁ l v) h₂ := by
  ext a
  by_cases ha : a = l
  · subst ha; simp [updateHeap, heapUnion]
  · simp [updateHeap, heapUnion, ha]

/-- Updating a fresh cell of `h₁` that is also absent from `h₂` preserves disjointness. -/
theorem heapDisj_updateHeap_fresh {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) {l : Loc}
    (h2 : h₂.val l = none) (v : Val) : HeapDisj (updateHeap h₁ l v) h₂ := by
  intro a
  by_cases ha : a = l
  · subst ha; exact Or.inr h2
  · simp only [updateHeap_val_ne h₁ ha]
    exact hd a

/-- Updating a cell absent from `h₂` commutes with `heapUnion` on the left. -/
theorem updateHeap_heapUnion_fresh {h₁ h₂ : Heap} {l : Loc}
    (v : Val) :
    updateHeap (heapUnion h₁ h₂) l v = heapUnion (updateHeap h₁ l v) h₂ := by
  ext a
  by_cases ha : a = l
  · subst ha; simp [updateHeap, heapUnion]
  · simp [updateHeap, heapUnion, ha]

/-- Removing a cell from `h₁` preserves disjointness with `h₂`. -/
theorem heapDisj_removeHeap_left {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) (l : Loc) :
    HeapDisj (removeHeap h₁ l) h₂ := by
  intro a
  by_cases ha : a = l
  · subst ha; exact Or.inl (removeHeap_val_self h₁ a)
  · simp only [removeHeap_val_ne h₁ ha]
    exact hd a

/-- Removing a cell allocated in `h₁` commutes with disjoint `heapUnion`. -/
theorem removeHeap_heapUnion_left {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) {l : Loc} {v₀ : Val}
    (hl : h₁.val l = some v₀) :
    removeHeap (heapUnion h₁ h₂) l = heapUnion (removeHeap h₁ l) h₂ := by
  ext a
  by_cases ha : a = l
  · subst ha
    rcases hd a with h1 | h2
    · rw [h1] at hl; cases hl
    · simp [removeHeap, heapUnion, h2]
  · simp [removeHeap, heapUnion, ha]

/-- Splitting off an allocated cell `(l, v)` yields a disjoint singleton and remainder. -/
theorem heap_split_cell {h : Heap} {l : Loc} {v : Val} (hl : h.val l = some v) :
    HeapDisj (singletonHeap l v) (removeHeap h l) ∧
      h = heapUnion (singletonHeap l v) (removeHeap h l) := by
  refine ⟨(heapDisj_singleton_left_iff l v (removeHeap h l)).mpr (removeHeap_val_self h l), ?_⟩
  ext a
  by_cases ha : a = l
  · subst ha; simp [heapUnion, singletonHeap, hl]
  · simp [heapUnion, singletonHeap, removeHeap, ha]

/-- Left operand of a heap union is a subheap of the union. -/
theorem heapSub_union_left (h₁ h₂ : Heap) : HeapSub h₁ (heapUnion h₁ h₂) :=
  fun _ _ h => heapUnion_val_of_left h

/-- Right operand of a disjoint heap union is a subheap of the union. -/
theorem heapSub_union_right {h₁ h₂ : Heap} (hd : HeapDisj h₁ h₂) :
    HeapSub h₂ (heapUnion h₁ h₂) :=
  fun _ _ h => heapUnion_val_of_right hd h

/-- `HeapSub` is reflexive. -/
theorem heapSub_refl (h : Heap) : HeapSub h h := fun _ _ hv => hv

/-- `HeapSub` is transitive. -/
theorem heapSub_trans {h₁ h₂ h₃ : Heap} (h12 : HeapSub h₁ h₂) (h23 : HeapSub h₂ h₃) :
    HeapSub h₁ h₃ :=
  fun l v hv => h23 l v (h12 l v hv)

/-- `empHeap` is a subheap of every heap. -/
theorem heapSub_emp (h : Heap) : HeapSub empHeap h :=
  fun _ _ hv => by cases hv

/-- Full partial commutative monoid (PCM) summary for `(Heap, HeapDisj, heapUnion, empHeap)`. -/
theorem heap_pcm_laws :
    (∀ h : Heap, HeapDisj empHeap h ∧ heapUnion empHeap h = h) ∧
    (∀ h : Heap, HeapDisj h empHeap ∧ heapUnion h empHeap = h) ∧
    (∀ h₁ h₂ : Heap, HeapDisj h₁ h₂ → HeapDisj h₂ h₁ ∧ heapUnion h₁ h₂ = heapUnion h₂ h₁) ∧
    (∀ h₁ h₂ h₃ : Heap, heapUnion (heapUnion h₁ h₂) h₃ = heapUnion h₁ (heapUnion h₂ h₃)) ∧
    (∀ h h₁ h₂ : Heap, HeapDisj h h₁ → HeapDisj h h₂ →
      heapUnion h h₁ = heapUnion h h₂ → h₁ = h₂) :=
  ⟨fun h => ⟨heapDisj_emp_left h, heapUnion_emp_left h⟩,
   fun h => ⟨heapDisj_emp_right h, heapUnion_emp_right h⟩,
   fun _ _ hd => ⟨heapDisj_symm hd, heapUnion_comm hd⟩,
   heapUnion_assoc,
   fun _ _ _ hd₁ hd₂ heq => heapUnion_cancel_left hd₁ hd₂ heq⟩

/-! ## Section 2: Separation Logic Assertion Algebra (`SAssn`) -/

/-- A Separation Logic assertion is a predicate on store-heap states `(s, h)`. -/
abbrev SAssn : Type := Store → Heap → Prop

/-- Semantic entailment between Separation Logic assertions (`P ⊢ₛ Q`). -/
def entails (P Q : SAssn) : Prop :=
  ∀ s h, P s h → Q s h

/-- Semantic equivalence between Separation Logic assertions (`P ≡ₛ Q`). -/
def assnEquiv (P Q : SAssn) : Prop :=
  ∀ s h, P s h ↔ Q s h

-- Local infix notation for semantic entailment.
scoped infix:40 " ⊢ₛ " => entails

-- Local infix notation for semantic equivalence.
scoped infix:40 " ≡ₛ " => assnEquiv

/-- Entailment is reflexive. -/
theorem entails_refl (P : SAssn) : P ⊢ₛ P := fun _ _ hp => hp

/-- Entailment is transitive. -/
theorem entails_trans {P Q R : SAssn} (h1 : P ⊢ₛ Q) (h2 : Q ⊢ₛ R) : P ⊢ₛ R :=
  fun s h hp => h2 s h (h1 s h hp)

/-- Equivalence holds iff both directions of entailment hold. -/
theorem assnEquiv_iff_entails (P Q : SAssn) : (P ≡ₛ Q) ↔ (P ⊢ₛ Q) ∧ (Q ⊢ₛ P) :=
  ⟨fun h => ⟨fun s hp hP => (h s hp).mp hP, fun s hp hQ => (h s hp).mpr hQ⟩,
   fun ⟨h1, h2⟩ s hp => ⟨h1 s hp, h2 s hp⟩⟩

/-- Equivalence is reflexive. -/
theorem assnEquiv_refl (P : SAssn) : P ≡ₛ P := fun _ _ => Iff.rfl

/-- Equivalence is symmetric. -/
theorem assnEquiv_symm {P Q : SAssn} (h : P ≡ₛ Q) : Q ≡ₛ P := fun s hp => (h s hp).symm

/-- Equivalence is transitive. -/
theorem assnEquiv_trans {P Q R : SAssn} (h1 : P ≡ₛ Q) (h2 : Q ≡ₛ R) : P ≡ₛ R :=
  fun s hp => (h1 s hp).trans (h2 s hp)

/-- Empty-heap assertion (`emp`): holds iff the heap is empty. -/
def sEmp : SAssn := fun _ h => h = empHeap

/-- Exact points-to assertion (`e₁ ↦ e₂`): holds iff the heap is the singleton `[e₁ ↦ e₂]`. -/
def sPtsTo (e₁ e₂ : Expr) : SAssn :=
  fun s h => h = singletonHeap (e₁.eval s) (e₂.eval s)

/-- Existential points-to assertion (`e ↦ _`): holds iff the heap is a singleton at `e`. -/
def sPtsToAny (e : Expr) : SAssn :=
  fun s h => ∃ v : Val, h = singletonHeap (e.eval s) v

/-- Heap-independent pure assertion parameterized by the store (`⌜φ⌝`). -/
def sPure (φ : Store → Prop) : SAssn := fun s _ => φ s

/-- Heap- and store-independent pure proposition (`⌜P⌝`). -/
def sPureProp (P : Prop) : SAssn := fun _ _ => P

/-- Truth assertion holding on every store and heap. -/
def sTrue : SAssn := fun _ _ => True

/-- Falsity assertion holding on no store or heap. -/
def sFalse : SAssn := fun _ _ => False

/-- Classical conjunction (`P ∧ Q`) on the same heap. -/
def sAnd (P Q : SAssn) : SAssn := fun s h => P s h ∧ Q s h

/-- Classical disjunction (`P ∨ Q`) on the same heap. -/
def sOr (P Q : SAssn) : SAssn := fun s h => P s h ∨ Q s h

/-- Classical implication (`P → Q`) on the same heap. -/
def sImp (P Q : SAssn) : SAssn := fun s h => P s h → Q s h

/-- Classical negation (`¬ P`). -/
def sNot (P : SAssn) : SAssn := fun s h => ¬ P s h

/-- Existential quantification over an arbitrary type `α`. -/
def sExists {α : Type} (P : α → SAssn) : SAssn := fun s h => ∃ a, P a s h

/-- Universal quantification over an arbitrary type `α`. -/
def sForall {α : Type} (P : α → SAssn) : SAssn := fun s h => ∀ a, P a s h

/-- **Separating Conjunction (`P ∗ Q`):** the heap splits into two disjoint subheaps satisfying
`P` and `Q` respectively under the same store `s`. -/
def sepConj (P Q : SAssn) : SAssn :=
  fun s h => ∃ h₁ h₂ : Heap, HeapDisj h₁ h₂ ∧ h = heapUnion h₁ h₂ ∧ P s h₁ ∧ Q s h₂

/-- **Separating Implication / Magic Wand (`P -∗ Q`):** extending the heap with any disjoint
subheap satisfying `P` yields a combined heap satisfying `Q`. -/
def sepWand (P Q : SAssn) : SAssn :=
  fun s h => ∀ h₁ : Heap, HeapDisj h h₁ → P s h₁ → Q s (heapUnion h h₁)

-- Local infix notation for separating conjunction.
scoped infixr:65 " ∗ " => sepConj

-- Local infix notation for separating implication (magic wand).
scoped infixr:60 " -∗ " => sepWand

/-- Iterated separating conjunction over a finite list of assertions. -/
def bigSep : List SAssn → SAssn
  | [] => sEmp
  | P :: Ps => sepConj P (bigSep Ps)

/-- Semantic store substitution `P[e/x]`. -/
def assnSubst (P : SAssn) (x : Var) (e : Expr) : SAssn :=
  fun s h => P (updateStore s x (e.eval s)) h

/-- Semantic independence: assertion `P` does not depend on variable `x`. -/
def AssnIndep (P : SAssn) (x : Var) : Prop :=
  ∀ s h v, P (updateStore s x v) h ↔ P s h

/-- Semantic free-variable predicate: `x` is free in `P` iff `P` is not independent of `x`. -/
def AssnFV (P : SAssn) (x : Var) : Prop :=
  ¬ AssnIndep P x

/-- `sEmp` is independent of every variable. -/
theorem assnIndep_emp (x : Var) : AssnIndep sEmp x :=
  fun _ _ _ => Iff.rfl

/-- `sPureProp` is independent of every variable. -/
theorem assnIndep_pureProp (P : Prop) (x : Var) : AssnIndep (sPureProp P) x :=
  fun _ _ _ => Iff.rfl

/-- `sTrue` is independent of every variable. -/
theorem assnIndep_true (x : Var) : AssnIndep sTrue x :=
  fun _ _ _ => Iff.rfl

/-- `sFalse` is independent of every variable. -/
theorem assnIndep_false (x : Var) : AssnIndep sFalse x :=
  fun _ _ _ => Iff.rfl

/-- `sPtsTo e₁ e₂` is independent of any variable not occurring in `e₁` or `e₂`. -/
theorem assnIndep_ptsTo {e₁ e₂ : Expr} {x : Var} (h1 : ¬ e₁.FreeIn x) (h2 : ¬ e₂.FreeIn x) :
    AssnIndep (sPtsTo e₁ e₂) x := by
  intro s h v
  simp [sPtsTo, Expr.eval_updateStore_of_not_freeIn h1, Expr.eval_updateStore_of_not_freeIn h2]

/-- `sPtsToAny e` is independent of any variable not occurring in `e`. -/
theorem assnIndep_ptsToAny {e : Expr} {x : Var} (h : ¬ e.FreeIn x) :
    AssnIndep (sPtsToAny e) x := by
  intro s h' v
  simp [sPtsToAny, Expr.eval_updateStore_of_not_freeIn h]

/-- `sAnd` preserves variable independence. -/
theorem assnIndep_and {P Q : SAssn} {x : Var} (hP : AssnIndep P x) (hQ : AssnIndep Q x) :
    AssnIndep (sAnd P Q) x :=
  fun s h v => and_congr (hP s h v) (hQ s h v)

/-- `sOr` preserves variable independence. -/
theorem assnIndep_or {P Q : SAssn} {x : Var} (hP : AssnIndep P x) (hQ : AssnIndep Q x) :
    AssnIndep (sOr P Q) x :=
  fun s h v => or_congr (hP s h v) (hQ s h v)

/-- `sImp` preserves variable independence. -/
theorem assnIndep_imp {P Q : SAssn} {x : Var} (hP : AssnIndep P x) (hQ : AssnIndep Q x) :
    AssnIndep (sImp P Q) x :=
  fun s h v => imp_congr (hP s h v) (hQ s h v)

/-- `sExists` preserves variable independence. -/
theorem assnIndep_exists {α : Type} {P : α → SAssn} {x : Var} (hP : ∀ a, AssnIndep (P a) x) :
    AssnIndep (sExists P) x :=
  fun s h v => exists_congr fun a => hP a s h v

/-- `sForall` preserves variable independence. -/
theorem assnIndep_forall {α : Type} {P : α → SAssn} {x : Var} (hP : ∀ a, AssnIndep (P a) x) :
    AssnIndep (sForall P) x :=
  fun s h v => forall_congr' fun a => hP a s h v

/-- `sepConj` preserves variable independence. -/
theorem assnIndep_sepConj {P Q : SAssn} {x : Var} (hP : AssnIndep P x) (hQ : AssnIndep Q x) :
    AssnIndep (sepConj P Q) x := by
  intro s h v
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hd, rfl, (hP s h₁ v).mp hp, (hQ s h₂ v).mp hq⟩
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hd, rfl, (hP s h₁ v).mpr hp, (hQ s h₂ v).mpr hq⟩

/-- `sepWand` preserves variable independence. -/
theorem assnIndep_sepWand {P Q : SAssn} {x : Var} (hP : AssnIndep P x) (hQ : AssnIndep Q x) :
    AssnIndep (sepWand P Q) x := by
  intro s h v
  constructor
  · intro hw h₁ hd hp
    exact (hQ s (heapUnion h h₁) v).mp (hw h₁ hd ((hP s h₁ v).mpr hp))
  · intro hw h₁ hd hp
    exact (hQ s (heapUnion h h₁) v).mpr (hw h₁ hd ((hP s h₁ v).mp hp))

/-- Substituting a constant for `x` produces an assertion independent of `x`. -/
theorem assnIndep_subst_const (P : SAssn) (x : Var) (c : Val) :
    AssnIndep (assnSubst P x (.const c)) x := by
  intro s h v
  simp [assnSubst]

/-! ### Semantic Assertion Classes (Pure, Intuitionistic, Precise, Strictly Exact) -/

/-- A pure assertion depends only on the store, never on the heap (Reynolds 2002, §2.3). -/
def IsPure (P : SAssn) : Prop :=
  ∀ s h₁ h₂, P s h₁ ↔ P s h₂

/-- An intuitionistic assertion is closed under arbitrary disjoint heap extension
(Ishtiaq–O'Hearn 2001; Reynolds 2002, §2.3). -/
def IsIntuitionistic (P : SAssn) : Prop :=
  ∀ s h₁ h₂, HeapDisj h₁ h₂ → P s h₁ → P s (heapUnion h₁ h₂)

/-- A precise assertion uniquely determines at most one satisfying subheap inside any
ambient heap `h` (O'Hearn–Yang–Reynolds; Reynolds 2002). -/
def IsPrecise (P : SAssn) : Prop :=
  ∀ s h h₁ h₂, HeapSub h₁ h → HeapSub h₂ h → P s h₁ → P s h₂ → h₁ = h₂

/-- A strictly exact assertion determines at most one satisfying heap per store. -/
def IsStrictlyExact (P : SAssn) : Prop :=
  ∀ s h₁ h₂, P s h₁ → P s h₂ → h₁ = h₂

/-- Every `sPure φ` is pure. -/
theorem isPure_sPure (φ : Store → Prop) : IsPure (sPure φ) :=
  fun _ _ _ => Iff.rfl

/-- Every pure assertion is intuitionistic. -/
theorem isPure_imp_isIntuitionistic {P : SAssn} (h : IsPure P) : IsIntuitionistic P :=
  fun s h₁ h₂ _ hp => (h s h₁ (heapUnion h₁ h₂)).mp hp

/-- Every strictly exact assertion is precise. -/
theorem isStrictlyExact_imp_isPrecise {P : SAssn} (h : IsStrictlyExact P) : IsPrecise P :=
  fun s _ h₁ h₂ _ _ hp₁ hp₂ => h s h₁ h₂ hp₁ hp₂

/-- `sEmp` is strictly exact (and hence precise). -/
theorem isStrictlyExact_emp : IsStrictlyExact sEmp :=
  fun _ _ _ h1 h2 => h1.trans h2.symm

/-- `sPtsTo e₁ e₂` is strictly exact (and hence precise). -/
theorem isStrictlyExact_ptsTo (e₁ e₂ : Expr) : IsStrictlyExact (sPtsTo e₁ e₂) :=
  fun _ _ _ h1 h2 => h1.trans h2.symm

/-- `sPtsToAny e` is precise: inside an ambient heap `h`, the value at `e.eval s` is unique. -/
theorem isPrecise_ptsToAny (e : Expr) : IsPrecise (sPtsToAny e) := by
  rintro s h h₁ h₂ hs₁ hs₂ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
  have h1 : h.val (e.eval s) = some v₁ := hs₁ (e.eval s) v₁ (singletonHeap_val_self _ _)
  have h2 : h.val (e.eval s) = some v₂ := hs₂ (e.eval s) v₂ (singletonHeap_val_self _ _)
  rw [h1] at h2
  cases h2
  rfl

/-- Precision is closed under separating conjunction. -/
theorem isPrecise_sepConj {P Q : SAssn} (hP : IsPrecise P) (hQ : IsPrecise Q) :
    IsPrecise (sepConj P Q) := by
  rintro s h _ _ hs₁ hs₂ ⟨a₁, b₁, hd₁, rfl, hp₁, hq₁⟩ ⟨a₂, b₂, hd₂, rfl, hp₂, hq₂⟩
  have ha : a₁ = a₂ := hP s h a₁ a₂
    (heapSub_trans (heapSub_union_left a₁ b₁) hs₁)
    (heapSub_trans (heapSub_union_left a₂ b₂) hs₂) hp₁ hp₂
  have hb : b₁ = b₂ := hQ s h b₁ b₂
    (heapSub_trans (heapSub_union_right hd₁) hs₁)
    (heapSub_trans (heapSub_union_right hd₂) hs₂) hq₁ hq₂
  rw [ha, hb]

/-- Strict exactness is closed under separating conjunction. -/
theorem isStrictlyExact_sepConj {P Q : SAssn} (hP : IsStrictlyExact P) (hQ : IsStrictlyExact Q) :
    IsStrictlyExact (sepConj P Q) := by
  rintro s _ _ ⟨a₁, b₁, _, rfl, hp₁, hq₁⟩ ⟨a₂, b₂, _, rfl, hp₂, hq₂⟩
  rw [hP s a₁ a₂ hp₁ hp₂, hQ s b₁ b₂ hq₁ hq₂]

/-- `P ∗ True` is always intuitionistic. -/
theorem isIntuitionistic_sepConj_true (P : SAssn) : IsIntuitionistic (sepConj P sTrue) := by
  rintro s _ h₃ hd ⟨h₁, h₂, hd12, rfl, hp, _⟩
  rw [heapDisj_union_left_iff] at hd
  refine ⟨h₁, heapUnion h₂ h₃, (heapDisj_union_right_iff h₁ h₂ h₃).mpr ⟨hd12, hd.1⟩,
    heapUnion_assoc h₁ h₂ h₃, hp, trivial⟩

/-- Characterization of intuitionistic assertions: `IsIntuitionistic P ↔ (P ∗ True ≡ₛ P)`. -/
theorem isIntuitionistic_iff_sepConj_true (P : SAssn) :
    IsIntuitionistic P ↔ (sepConj P sTrue ≡ₛ P) := by
  constructor
  · intro hint s h
    constructor
    · rintro ⟨h₁, h₂, hd, rfl, hp, _⟩
      exact hint s h₁ h₂ hd hp
    · intro hp
      exact ⟨h, empHeap, heapDisj_emp_right h, (heapUnion_emp_right h).symm, hp, trivial⟩
  · intro heq s h₁ h₂ hd hp
    exact (heq s (heapUnion h₁ h₂)).mp ⟨h₁, h₂, hd, rfl, hp, trivial⟩

/-- Precision distributes separating conjunction over classical conjunction:
if `P` is precise, then `P ∗ (Q ∧ R) ≡ₛ (P ∗ Q) ∧ (P ∗ R)`. -/
theorem sepConj_and_of_isPrecise {P : SAssn} (hP : IsPrecise P) (Q R : SAssn) :
    sepConj P (sAnd Q R) ≡ₛ sAnd (sepConj P Q) (sepConj P R) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq, hr⟩
    exact ⟨⟨h₁, h₂, hd, rfl, hp, hq⟩, ⟨h₁, h₂, hd, rfl, hp, hr⟩⟩
  · rintro ⟨⟨a₁, b₁, hd₁, heq₁, hp₁, hq₁⟩, ⟨a₂, b₂, hd₂, heq₂, hp₂, hr₂⟩⟩
    have hs₁ : HeapSub a₁ h := by rw [heq₁]; exact heapSub_union_left a₁ b₁
    have hs₂ : HeapSub a₂ h := by rw [heq₂]; exact heapSub_union_left a₂ b₂
    have ha : a₁ = a₂ := hP s h a₁ a₂ hs₁ hs₂ hp₁ hp₂
    subst ha
    have hb : b₁ = b₂ := heapUnion_cancel_left hd₁ hd₂ (heq₁.symm.trans heq₂)
    subst hb
    exact ⟨a₁, b₁, hd₁, heq₁, hp₁, hq₁, hr₂⟩

/-! ## Section 3: Flagship Theorem 1 — Bunched-Implications (`BI`) Algebra -/

/-- Commutativity of separating conjunction (`P ∗ Q ≡ₛ Q ∗ P`). -/
theorem sepConj_comm (P Q : SAssn) : sepConj P Q ≡ₛ sepConj Q P := by
  intro s h
  constructor <;>
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, heapDisj_symm hd, heapUnion_comm hd, hq, hp⟩

/-- Associativity of separating conjunction (`(P ∗ Q) ∗ R ≡ₛ P ∗ (Q ∗ R)`). -/
theorem sepConj_assoc (P Q R : SAssn) :
    sepConj (sepConj P Q) R ≡ₛ sepConj P (sepConj Q R) := by
  intro s h
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd12, rfl, hp, hq⟩, hr⟩
    have ⟨hd13, hd23⟩ := (heapDisj_union_left_iff h₁ h₂ h₃).mp hd12_3
    exact ⟨h₁, heapUnion h₂ h₃, (heapDisj_union_right_iff h₁ h₂ h₃).mpr ⟨hd12, hd13⟩,
      heapUnion_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd23, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd23, rfl, hq, hr⟩⟩
    have ⟨hd12, hd13⟩ := (heapDisj_union_right_iff h₁ h₂ h₃).mp hd1_23
    exact ⟨heapUnion h₁ h₂, h₃, (heapDisj_union_left_iff h₁ h₂ h₃).mpr ⟨hd13, hd23⟩,
      (heapUnion_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd12, rfl, hp, hq⟩, hr⟩

/-- Left unit law for separating conjunction (`emp ∗ P ≡ₛ P`). -/
theorem sepConj_emp_left (P : SAssn) : sepConj sEmp P ≡ₛ P := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa [heapUnion_emp_left] using hp
  · intro hp
    exact ⟨empHeap, h, heapDisj_emp_left h, (heapUnion_emp_left h).symm, rfl, hp⟩

/-- Right unit law for separating conjunction (`P ∗ emp ≡ₛ P`). -/
theorem sepConj_emp_right (P : SAssn) : sepConj P sEmp ≡ₛ P :=
  assnEquiv_trans (sepConj_comm P sEmp) (sepConj_emp_left P)

/-- Monotonicity of separating conjunction in both arguments. -/
theorem sepConj_mono {P₁ P₂ Q₁ Q₂ : SAssn} (hP : P₁ ⊢ₛ P₂) (hQ : Q₁ ⊢ₛ Q₂) :
    sepConj P₁ Q₁ ⊢ₛ sepConj P₂ Q₂ := by
  rintro s h ⟨h₁, h₂, hd, rfl, hp, hq⟩
  exact ⟨h₁, h₂, hd, rfl, hP s h₁ hp, hQ s h₂ hq⟩

/-- Equivalence congruence for separating conjunction. -/
theorem sepConj_congr {P₁ P₂ Q₁ Q₂ : SAssn} (hP : P₁ ≡ₛ P₂) (hQ : Q₁ ≡ₛ Q₂) :
    sepConj P₁ Q₁ ≡ₛ sepConj P₂ Q₂ :=
  (assnEquiv_iff_entails _ _).mpr
    ⟨sepConj_mono ((assnEquiv_iff_entails _ _).mp hP).1 ((assnEquiv_iff_entails _ _).mp hQ).1,
     sepConj_mono ((assnEquiv_iff_entails _ _).mp hP).2 ((assnEquiv_iff_entails _ _).mp hQ).2⟩

/-- Distributivity of separating conjunction over existential quantification on the left. -/
theorem sepConj_exists_left {α : Type} (P : α → SAssn) (Q : SAssn) :
    sepConj (sExists P) Q ≡ₛ sExists (fun a => sepConj (P a) Q) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨a, hp⟩, hq⟩
    exact ⟨a, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨a, h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hd, rfl, ⟨a, hp⟩, hq⟩

/-- Distributivity of separating conjunction over existential quantification on the right. -/
theorem sepConj_exists_right {α : Type} (P : SAssn) (Q : α → SAssn) :
    sepConj P (sExists Q) ≡ₛ sExists (fun a => sepConj P (Q a)) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, ⟨a, hq⟩⟩
    exact ⟨a, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨a, h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hd, rfl, hp, ⟨a, hq⟩⟩

/-- Distributivity of separating conjunction over disjunction on the left. -/
theorem sepConj_or_left (P₁ P₂ Q : SAssn) :
    sepConj (sOr P₁ P₂) Q ≡ₛ sOr (sepConj P₁ Q) (sepConj P₂ Q) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp | hp, hq⟩
    · exact Or.inl ⟨h₁, h₂, hd, rfl, hp, hq⟩
    · exact Or.inr ⟨h₁, h₂, hd, rfl, hp, hq⟩
  · rintro (⟨h₁, h₂, hd, rfl, hp, hq⟩ | ⟨h₁, h₂, hd, rfl, hp, hq⟩)
    · exact ⟨h₁, h₂, hd, rfl, Or.inl hp, hq⟩
    · exact ⟨h₁, h₂, hd, rfl, Or.inr hp, hq⟩

/-- Distributivity of separating conjunction over disjunction on the right. -/
theorem sepConj_or_right (P Q₁ Q₂ : SAssn) :
    sepConj P (sOr Q₁ Q₂) ≡ₛ sOr (sepConj P Q₁) (sepConj P Q₂) :=
  assnEquiv_trans (sepConj_comm P (sOr Q₁ Q₂))
    (assnEquiv_trans (sepConj_or_left Q₁ Q₂ P)
      (fun s h => or_congr (sepConj_comm Q₁ P s h) (sepConj_comm Q₂ P s h)))

/-- Pulling a pure assertion out of a separating conjunction. -/
theorem sepConj_pure_left (φ : Store → Prop) (P Q : SAssn) :
    sepConj (sAnd (sPure φ) P) Q ≡ₛ sAnd (sPure φ) (sepConj P Q) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨hφ, hp⟩, hq⟩
    exact ⟨hφ, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨hφ, h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hd, rfl, ⟨hφ, hp⟩, hq⟩

/-- Empty heap conjoined with a pure assertion acts as a pure guard under `∗`. -/
theorem sepConj_emp_pure (φ : Store → Prop) (P : SAssn) :
    sepConj (sAnd sEmp (sPure φ)) P ≡ₛ sAnd P (sPure φ) := by
  intro s h
  constructor
  · rintro ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩
    exact ⟨by simpa [heapUnion_emp_left] using hp, hφ⟩
  · rintro ⟨hp, hφ⟩
    exact ⟨empHeap, h, heapDisj_emp_left h, (heapUnion_emp_left h).symm, ⟨rfl, hφ⟩, hp⟩

/-- **`(∗, -∗)` Adjunction (BI Residuated Monoid Law):**
`P ∗ Q ⊢ₛ R` holds if and only if `P ⊢ₛ Q -∗ R`. -/
theorem sepConj_sepWand_adjunction (P Q R : SAssn) :
    (sepConj P Q ⊢ₛ R) ↔ (P ⊢ₛ sepWand Q R) := by
  constructor
  · intro h s h₁ hp h₂ hd hq
    exact h s (heapUnion h₁ h₂) ⟨h₁, h₂, hd, rfl, hp, hq⟩
  · rintro h s _ ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact h s h₁ hp h₂ hd hq

/-- **Magic-Wand Modus Ponens (Counit):** `P ∗ (P -∗ Q) ⊢ₛ Q`. -/
theorem sepConj_sepWand_mp (P Q : SAssn) :
    sepConj P (sepWand P Q) ⊢ₛ Q := by
  rintro s _ ⟨h₁, h₂, hd, rfl, hp, hw⟩
  rw [heapUnion_comm hd]
  exact hw h₁ (heapDisj_symm hd) hp

/-- **Magic-Wand Unit (Introduction):** `P ⊢ₛ Q -∗ (P ∗ Q)`. -/
theorem sepWand_intro (P Q : SAssn) :
    P ⊢ₛ sepWand Q (sepConj P Q) :=
  (sepConj_sepWand_adjunction P Q (sepConj P Q)).mp (entails_refl (sepConj P Q))

/-- Variance of magic wand: contravariant in the antecedent, covariant in the consequent. -/
theorem sepWand_mono {P₁ P₂ Q₁ Q₂ : SAssn} (hP : P₂ ⊢ₛ P₁) (hQ : Q₁ ⊢ₛ Q₂) :
    sepWand P₁ Q₁ ⊢ₛ sepWand P₂ Q₂ :=
  fun s h hw h₁ hd hp₂ => hQ s (heapUnion h h₁) (hw h₁ hd (hP s h₁ hp₂))

/-- Currying for magic wand: `(P ∗ Q) -∗ R ≡ₛ P -∗ (Q -∗ R)`. -/
theorem sepWand_curry (P Q R : SAssn) :
    sepWand (sepConj P Q) R ≡ₛ sepWand P (sepWand Q R) := by
  intro s h
  constructor
  · intro hw h₁ hd1 hp h₂ hd2 hq
    have ⟨hd_h2, hd_12⟩ := (heapDisj_union_left_iff h h₁ h₂).mp hd2
    have hdisj : HeapDisj h (heapUnion h₁ h₂) :=
      (heapDisj_union_right_iff h h₁ h₂).mpr ⟨hd1, hd_h2⟩
    rw [heapUnion_assoc]
    exact hw (heapUnion h₁ h₂) hdisj ⟨h₁, h₂, hd_12, rfl, hp, hq⟩
  · rintro hw _ hd ⟨h₁, h₂, hd12, rfl, hp, hq⟩
    have ⟨hd_h1, hd_h2⟩ := (heapDisj_union_right_iff h h₁ h₂).mp hd
    have hd_u2 : HeapDisj (heapUnion h h₁) h₂ :=
      (heapDisj_union_left_iff h h₁ h₂).mpr ⟨hd_h2, hd12⟩
    rw [← heapUnion_assoc]
    exact hw h₁ hd_h1 hp h₂ hd_u2 hq

/-- **Non-Aliasing Law:** `(e₁ ↦ e₂) ∗ (e₃ ↦ e₄) ⊢ₛ ⌜e₁ ≠ e₃⌝`. -/
theorem sepConj_ptsTo_non_aliasing (e₁ e₂ e₃ e₄ : Expr) :
    sepConj (sPtsTo e₁ e₂) (sPtsTo e₃ e₄) ⊢ₛ sPure (fun s => e₁.eval s ≠ e₃.eval s) := by
  rintro s _ ⟨h₁, h₂, hd, _, rfl, rfl⟩
  exact (heapDisj_singleton_singleton_iff (e₁.eval s) (e₃.eval s) (e₂.eval s) (e₄.eval s)).mp hd

/-- **Failure of Contraction (Substructurality of `∗`):**
a singleton points-to assertion `l ↦ v` never entails `(l ↦ v) ∗ (l ↦ v)`. -/
theorem sepConj_no_contraction (l : Loc) (v : Val) :
    ¬ (sPtsTo (.const l) (.const v) ⊢ₛ
        sepConj (sPtsTo (.const l) (.const v)) (sPtsTo (.const l) (.const v))) := by
  intro hcontr
  have hne : l ≠ l :=
    sepConj_ptsTo_non_aliasing (.const l) (.const v) (.const l) (.const v)
      (fun _ => 0) (singletonHeap l v)
      (hcontr (fun _ => 0) (singletonHeap l v) rfl)
  exact hne rfl

/-- **Failure of Weakening (Exactness of `∗`):**
for distinct locations `l₁ ≠ l₂`, `(l₁ ↦ v₁) ∗ (l₂ ↦ v₂)` does not entail `l₁ ↦ v₁`. -/
theorem sepConj_no_weakening {l₁ l₂ : Loc} (hne : l₁ ≠ l₂) (v₁ v₂ : Val) :
    ¬ (sepConj (sPtsTo (.const l₁) (.const v₁)) (sPtsTo (.const l₂) (.const v₂)) ⊢ₛ
        sPtsTo (.const l₁) (.const v₁)) := by
  intro hweak
  let h := heapUnion (singletonHeap l₁ v₁) (singletonHeap l₂ v₂)
  have hd : HeapDisj (singletonHeap l₁ v₁) (singletonHeap l₂ v₂) :=
    (heapDisj_singleton_singleton_iff l₁ l₂ v₁ v₂).mpr hne
  have heq : h = singletonHeap l₁ v₁ :=
    hweak (fun _ => 0) h ⟨singletonHeap l₁ v₁, singletonHeap l₂ v₂, hd, rfl, rfl, rfl⟩
  have hl₂ : h.val l₂ = (singletonHeap l₁ v₁).val l₂ := by rw [heq]
  have hleft : h.val l₂ = some v₂ := heapUnion_val_of_right hd (singletonHeap_val_self l₂ v₂)
  have hright : (singletonHeap l₁ v₁).val l₂ = none := singletonHeap_val_ne hne.symm v₁
  rw [hleft, hright] at hl₂
  cases hl₂

/-- `bigSep` on an empty list is `sEmp`. -/
@[simp] theorem bigSep_nil : bigSep [] = sEmp := rfl

/-- `bigSep` on a cons list unfolds to `sepConj`. -/
@[simp] theorem bigSep_cons (P : SAssn) (Ps : List SAssn) :
    bigSep (P :: Ps) = sepConj P (bigSep Ps) := rfl

/-- `bigSep` distributes over list append as separating conjunction. -/
theorem bigSep_append (Ps Qs : List SAssn) :
    bigSep (Ps ++ Qs) ≡ₛ sepConj (bigSep Ps) (bigSep Qs) := by
  induction Ps with
  | nil =>
    simpa [bigSep] using assnEquiv_symm (sepConj_emp_left (bigSep Qs))
  | cons P Ps ih =>
    simp only [List.cons_append, bigSep]
    exact assnEquiv_trans (sepConj_congr (assnEquiv_refl P) ih)
      (assnEquiv_symm (sepConj_assoc P (bigSep Ps) (bigSep Qs)))

/-- **Flagship Theorem 1 (Bunched-Implications `BI` Algebra of Separation Logic):**
Bundles the commutative monoid laws for `(SAssn, ∗, emp)`, monotonicity, `∃`/`∨`
distributivity, `(∗, -∗)` adjunction and modus ponens, non-aliasing, and substructural
failure of both contraction and weakening. -/
theorem reynolds02_bi_algebra_theorem :
    (∀ P Q : SAssn, sepConj P Q ≡ₛ sepConj Q P) ∧
    (∀ P Q R : SAssn, sepConj (sepConj P Q) R ≡ₛ sepConj P (sepConj Q R)) ∧
    (∀ P : SAssn, sepConj sEmp P ≡ₛ P ∧ sepConj P sEmp ≡ₛ P) ∧
    (∀ P Q R : SAssn, (sepConj P Q ⊢ₛ R) ↔ (P ⊢ₛ sepWand Q R)) ∧
    (∀ P Q : SAssn, sepConj P (sepWand P Q) ⊢ₛ Q) ∧
    (∀ e₁ e₂ e₃ e₄ : Expr,
      sepConj (sPtsTo e₁ e₂) (sPtsTo e₃ e₄) ⊢ₛ sPure (fun s => e₁.eval s ≠ e₃.eval s)) ∧
    (∀ l v, ¬ (sPtsTo (.const l) (.const v) ⊢ₛ
      sepConj (sPtsTo (.const l) (.const v)) (sPtsTo (.const l) (.const v)))) ∧
    (∀ l₁ l₂ v₁ v₂, l₁ ≠ l₂ →
      ¬ (sepConj (sPtsTo (.const l₁) (.const v₁)) (sPtsTo (.const l₂) (.const v₂)) ⊢ₛ
        sPtsTo (.const l₁) (.const v₁))) :=
  ⟨sepConj_comm,
   sepConj_assoc,
   fun P => ⟨sepConj_emp_left P, sepConj_emp_right P⟩,
   sepConj_sepWand_adjunction,
   sepConj_sepWand_mp,
   sepConj_ptsTo_non_aliasing,
   sepConj_no_contraction,
   fun _ _ v₁ v₂ hne => sepConj_no_weakening hne v₁ v₂⟩

end PNP.Reynolds02HeapAndSepConjCore
