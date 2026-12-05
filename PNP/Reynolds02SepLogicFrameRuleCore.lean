/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Reynolds02HeapAndSepConjCore

/-!
# Fault-Avoiding Pointer Semantics, Safety Monotonicity, Frame Property, & Separation Logic Soundness

This module mechanizes the imperative pointer language, fault-avoiding operational semantics,
locality properties (Safety Monotonicity and the Frame Property), small-footprint Separation Logic
proof system, soundness theorem, and derived backwards-reasoning magic-wand axioms from John C.
Reynolds (*Separation logic: a logic for shared mutable data structures*, LICS 2002, pp. 55–74,
`doi:10.1109/lics.2002.1029817`) and Yang & O'Hearn (2002).

## Main Components

1. **Imperative Pointer Language & Fault-Avoiding Semantics (`Section 1`):**
   - `HeapCmd`: `skip`, stack assignment (`x := e`), heap lookup (`x := [e]`), heap mutation
     (`[e₁] := e₂`), single-cell allocation (`x := alloc(e)`), two-cell cons allocation
     (`x := cons(e₁, e₂)`), heap deallocation (`dispose(e)`), sequential composition (`;`),
     conditionals (`if`), and loops (`while`).
   - Syntactic modified-variable list `modVars` and semantic frame side condition
     `AssnDisjModVars c R` (`∀ x ∈ modVars c, AssnIndep R x`).
   - Fault-avoiding big-step operational semantics `HeapEval c s h out` producing either
     `HeapOutcome.ok s' h'` or `HeapOutcome.fault` on dangling dereference, mutation, or
     deallocation, with safety predicate `Safe c s h := ¬ HeapEval c s h .fault`.
   - **Locality Theorems (Yang–O'Hearn 2002 / Reynolds 2002, §4):**
     - `reynolds02_locality`: joint induction proving both Safety Monotonicity and the Frame
       Property in one pass,
     - `reynolds02_safety_monotonicity`: safe execution from `(s, h₁)` remains safe from
       `(s, h₁ ∪ h₂)` for any disjoint frame `h₂`,
     - `reynolds02_frame_property`: any terminating run from `(s, h₁ ∪ h₂)` starting from a
       safe `(s, h₁)` leaves `h₂` untouched and projects to a run `(s, h₁) ⇓ (s', h₁')`.
2. **Small-Footprint Separation Logic & Soundness (`Section 2`):**
   - Semantic fault-avoiding partial correctness `SepValid P c Q`: every state satisfying `P`
     executes safely (zero memory faults) and, upon termination, satisfies `Q`.
   - Small-footprint proof system `SepHoare P c Q` with small local axioms for `skip`, `assign`,
     `lookup`, `mutate`, `alloc`, `allocCons`, and `dispose`, structural rules (`seq`, `ite`,
     `whileLoop`, `conseq`, `existsElim`), and **The Frame Rule** (`SepHoare.frame`).
   - **Flagship Theorem 2 (`reynolds02_sepHoare_sound`):** every derivable Separation Logic
     judgment `SepHoare P c Q` is semantically sound (`SepValid P c Q`).
3. **Derived Local & Backwards-Reasoning Magic-Wand Axioms (`Section 3`):**
   - Non-aliasing local rules (`sepHoare_lookup_local`, `sepHoare_alloc_local`,
     `sepHoare_allocCons_local`) and disjunction rule (`sepHoare_disj`).
   - Reynolds's global / backwards weakest-precondition axioms derived purely inside `SepHoare`
     from the small axioms, the Frame Rule, and the `(∗, -∗)` adjunction:
     - `sepHoare_mutate_backwards`: `{(e₁ ↦ _) ∗ ((e₁ ↦ e₂) -∗ Q)} [e₁] := e₂ {Q}`,
     - `sepHoare_dispose_backwards`: `{(e ↦ _) ∗ Q} dispose(e) {Q}`,
     - `sepHoare_alloc_backwards`: `{∀ l ≠ 0, (l ↦ e) -∗ Q[l/x]} x := alloc(e) {Q}`,
     - `sepHoare_lookup_backwards`: `{∃ v, (e ↦ v) ∗ ((e ↦ v) -∗ Q[v/x])} x := [e] {Q}`.

## Prior Art

The fault-avoiding semantics, Safety Monotonicity, Frame Property, and small-axiom presentation
follow O'Hearn, Reynolds, and Yang (2001), Reynolds (2002), and Yang and O'Hearn (2002). Prior
mechanizations of Separation Logic soundness and the Frame Rule include VST, Bedrock, Iris, and
Charge! in Coq, Isabelle/HOL Separation Logic, and Lean 4 separation-logic libraries.
-/

set_option autoImplicit false

namespace PNP.Reynolds02SepLogicFrameRuleCore

open PNP.Reynolds02HeapAndSepConjCore

/-! ## Section 1: Imperative Pointer Language, Fault-Avoiding Semantics, & Locality -/

/-- Imperative pointer-manipulating commands (Reynolds 2002, §2.1). -/
inductive HeapCmd : Type where
  | skip : HeapCmd
  | assign (x : Var) (e : Expr) : HeapCmd
  | lookup (x : Var) (e : Expr) : HeapCmd
  | mutate (e₁ e₂ : Expr) : HeapCmd
  | alloc (x : Var) (e : Expr) : HeapCmd
  | allocCons (x : Var) (e₁ e₂ : Expr) : HeapCmd
  | dispose (e : Expr) : HeapCmd
  | seq (c₁ c₂ : HeapCmd) : HeapCmd
  | ite (b : BExpr) (c₁ c₂ : HeapCmd) : HeapCmd
  | whileLoop (b : BExpr) (body : HeapCmd) : HeapCmd
  deriving DecidableEq, Repr

/-- Syntactic list of program variables potentially modified by command `c`. -/
def modVars : HeapCmd → List Var
  | .skip => []
  | .assign x _ => [x]
  | .lookup x _ => [x]
  | .mutate _ _ => []
  | .alloc x _ => [x]
  | .allocCons x _ _ => [x]
  | .dispose _ => []
  | .seq c₁ c₂ => modVars c₁ ++ modVars c₂
  | .ite _ c₁ c₂ => modVars c₁ ++ modVars c₂
  | .whileLoop _ body => modVars body

/-- Frame-rule side condition: no variable modified by `c` occurs free in assertion `R`. -/
def AssnDisjModVars (c : HeapCmd) (R : SAssn) : Prop :=
  ∀ x : Var, x ∈ modVars c → AssnIndep R x

/-- Equivalent formulation of `AssnDisjModVars` in terms of `AssnFV`. -/
theorem assnDisjModVars_iff_not_fv (c : HeapCmd) (R : SAssn) :
    AssnDisjModVars c R ↔ ∀ x : Var, x ∈ modVars c → ¬ AssnFV R x := by
  constructor
  · intro h x hx hfv
    exact hfv (h x hx)
  · intro h x hx
    exact Classical.byContradiction (h x hx)

/-- `AssnDisjModVars` holds trivially for commands with empty `modVars`. -/
theorem assnDisjModVars_of_nil {c : HeapCmd} (h : modVars c = []) (R : SAssn) :
    AssnDisjModVars c R := by
  intro x hx
  rw [h] at hx
  cases hx

/-- `AssnDisjModVars` decomposes over sequential composition. -/
theorem assnDisjModVars_seq_left {c₁ c₂ : HeapCmd} {R : SAssn}
    (h : AssnDisjModVars (.seq c₁ c₂) R) : AssnDisjModVars c₁ R :=
  fun x hx => h x (List.mem_append_left _ hx)

/-- Right projection of `AssnDisjModVars` over sequential composition. -/
theorem assnDisjModVars_seq_right {c₁ c₂ : HeapCmd} {R : SAssn}
    (h : AssnDisjModVars (.seq c₁ c₂) R) : AssnDisjModVars c₂ R :=
  fun x hx => h x (List.mem_append_right _ hx)

/-- Left-branch projection of `AssnDisjModVars` over conditionals. -/
theorem assnDisjModVars_ite_left {b : BExpr} {c₁ c₂ : HeapCmd} {R : SAssn}
    (h : AssnDisjModVars (.ite b c₁ c₂) R) : AssnDisjModVars c₁ R :=
  fun x hx => h x (List.mem_append_left _ hx)

/-- Right-branch projection of `AssnDisjModVars` over conditionals. -/
theorem assnDisjModVars_ite_right {b : BExpr} {c₁ c₂ : HeapCmd} {R : SAssn}
    (h : AssnDisjModVars (.ite b c₁ c₂) R) : AssnDisjModVars c₂ R :=
  fun x hx => h x (List.mem_append_right _ hx)

/-- Outcome of executing a heap-manipulating command: either a normal state `(s, h)` or a
memory fault (dereferencing, mutating, or disposing an unallocated address). -/
inductive HeapOutcome : Type where
  | ok (s : Store) (h : Heap) : HeapOutcome
  | fault : HeapOutcome

/-- Fault-avoiding big-step operational semantics for `HeapCmd`.
Allocation (`alloc`, `allocCons`) nondeterministically selects any fresh nonzero address
(resp. contiguous nonzero pair `(l, l + 1)`), following Reynolds (2002, §2.1) so that the
Frame Property holds unconditionally. -/
inductive HeapEval : HeapCmd → Store → Heap → HeapOutcome → Prop where
  | skip (s : Store) (h : Heap) :
      HeapEval .skip s h (.ok s h)
  | assign (x : Var) (e : Expr) (s : Store) (h : Heap) :
      HeapEval (.assign x e) s h (.ok (updateStore s x (e.eval s)) h)
  | lookup_ok (x : Var) (e : Expr) (s : Store) (h : Heap) (v : Val)
      (hl : h.val (e.eval s) = some v) :
      HeapEval (.lookup x e) s h (.ok (updateStore s x v) h)
  | lookup_fault (x : Var) (e : Expr) (s : Store) (h : Heap)
      (hl : h.val (e.eval s) = none) :
      HeapEval (.lookup x e) s h .fault
  | mutate_ok (e₁ e₂ : Expr) (s : Store) (h : Heap) (v₀ : Val)
      (hl : h.val (e₁.eval s) = some v₀) :
      HeapEval (.mutate e₁ e₂) s h (.ok s (updateHeap h (e₁.eval s) (e₂.eval s)))
  | mutate_fault (e₁ e₂ : Expr) (s : Store) (h : Heap)
      (hl : h.val (e₁.eval s) = none) :
      HeapEval (.mutate e₁ e₂) s h .fault
  | alloc_ok (x : Var) (e : Expr) (s : Store) (h : Heap) (l : Loc)
      (hl0 : l ≠ 0) (hf : h.val l = none) :
      HeapEval (.alloc x e) s h (.ok (updateStore s x l) (updateHeap h l (e.eval s)))
  | allocCons_ok (x : Var) (e₁ e₂ : Expr) (s : Store) (h : Heap) (l : Loc)
      (hl0 : l ≠ 0) (hf₁ : h.val l = none) (hf₂ : h.val (l + 1) = none) :
      HeapEval (.allocCons x e₁ e₂) s h
        (.ok (updateStore s x l)
             (updateHeap (updateHeap h l (e₁.eval s)) (l + 1) (e₂.eval s)))
  | dispose_ok (e : Expr) (s : Store) (h : Heap) (v₀ : Val)
      (hl : h.val (e.eval s) = some v₀) :
      HeapEval (.dispose e) s h (.ok s (removeHeap h (e.eval s)))
  | dispose_fault (e : Expr) (s : Store) (h : Heap)
      (hl : h.val (e.eval s) = none) :
      HeapEval (.dispose e) s h .fault
  | seq_fault (c₁ c₂ : HeapCmd) (s : Store) (h : Heap)
      (h1 : HeapEval c₁ s h .fault) :
      HeapEval (.seq c₁ c₂) s h .fault
  | seq_ok (c₁ c₂ : HeapCmd) (s s₁ : Store) (h h₁ : Heap) (out : HeapOutcome)
      (h1 : HeapEval c₁ s h (.ok s₁ h₁))
      (h2 : HeapEval c₂ s₁ h₁ out) :
      HeapEval (.seq c₁ c₂) s h out
  | ite_true (b : BExpr) (c₁ c₂ : HeapCmd) (s : Store) (h : Heap) (out : HeapOutcome)
      (hb : b.eval s = true) (h1 : HeapEval c₁ s h out) :
      HeapEval (.ite b c₁ c₂) s h out
  | ite_false (b : BExpr) (c₁ c₂ : HeapCmd) (s : Store) (h : Heap) (out : HeapOutcome)
      (hb : b.eval s = false) (h2 : HeapEval c₂ s h out) :
      HeapEval (.ite b c₁ c₂) s h out
  | while_false (b : BExpr) (body : HeapCmd) (s : Store) (h : Heap)
      (hb : b.eval s = false) :
      HeapEval (.whileLoop b body) s h (.ok s h)
  | while_true_fault (b : BExpr) (body : HeapCmd) (s : Store) (h : Heap)
      (hb : b.eval s = true) (h1 : HeapEval body s h .fault) :
      HeapEval (.whileLoop b body) s h .fault
  | while_true_ok (b : BExpr) (body : HeapCmd) (s s₁ : Store) (h h₁ : Heap)
      (out : HeapOutcome) (hb : b.eval s = true)
      (h1 : HeapEval body s h (.ok s₁ h₁))
      (h2 : HeapEval (.whileLoop b body) s₁ h₁ out) :
      HeapEval (.whileLoop b body) s h out

/-- A command `c` is memory-safe from state `(s, h)` if it cannot evaluate to `fault`. -/
def Safe (c : HeapCmd) (s : Store) (h : Heap) : Prop :=
  ¬ HeapEval c s h .fault

/-- Execution of `c` leaves every variable not in `modVars c` unchanged in the store. -/
theorem heapEval_preserves_unmodified {c : HeapCmd} {s : Store} {h : Heap} {out : HeapOutcome}
    (heval : HeapEval c s h out) :
    ∀ {s' : Store} {h' : Heap}, out = .ok s' h' →
      ∀ x : Var, x ∉ modVars c → s' x = s x := by
  induction heval with
  | skip =>
    intro s' h' heq x _
    cases heq; rfl
  | assign y e s h =>
    intro s' h' heq x hx
    cases heq
    have hne : x ≠ y := fun hxy => hx (by simp [modVars, hxy])
    exact updateStore_ne s hne (e.eval s)
  | lookup_ok y e s h v _ =>
    intro s' h' heq x hx
    cases heq
    have hne : x ≠ y := fun hxy => hx (by simp [modVars, hxy])
    exact updateStore_ne s hne v
  | lookup_fault => intro _ _ heq; cases heq
  | mutate_ok => intro s' h' heq x _; cases heq; rfl
  | mutate_fault => intro _ _ heq; cases heq
  | alloc_ok y e s h l _ _ =>
    intro s' h' heq x hx
    cases heq
    have hne : x ≠ y := fun hxy => hx (by simp [modVars, hxy])
    exact updateStore_ne s hne l
  | allocCons_ok y e₁ e₂ s h l _ _ _ =>
    intro s' h' heq x hx
    cases heq
    have hne : x ≠ y := fun hxy => hx (by simp [modVars, hxy])
    exact updateStore_ne s hne l
  | dispose_ok => intro s' h' heq x _; cases heq; rfl
  | dispose_fault => intro _ _ heq; cases heq
  | seq_fault => intro _ _ heq; cases heq
  | seq_ok c₁ c₂ s s₁ h h₁ out _ _ ih₁ ih₂ =>
    intro s' h' heq x hx
    have hx1 : x ∉ modVars c₁ := fun hm => hx (List.mem_append_left _ hm)
    have hx2 : x ∉ modVars c₂ := fun hm => hx (List.mem_append_right _ hm)
    exact (ih₂ heq x hx2).trans (ih₁ rfl x hx1)
  | ite_true b c₁ c₂ s h out _ _ ih =>
    intro s' h' heq x hx
    exact ih heq x (fun hm => hx (List.mem_append_left _ hm))
  | ite_false b c₁ c₂ s h out _ _ ih =>
    intro s' h' heq x hx
    exact ih heq x (fun hm => hx (List.mem_append_right _ hm))
  | while_false => intro s' h' heq x _; cases heq; rfl
  | while_true_fault => intro _ _ heq; cases heq
  | while_true_ok b body s s₁ h h₁ out _ _ _ ih₁ ih₂ =>
    intro s' h' heq x hx
    exact (ih₂ heq x hx).trans (ih₁ rfl x hx)

/-- Execution of `c` preserves any assertion `R` satisfying `AssnDisjModVars c R`. -/
theorem heapEval_preserves_indep {c : HeapCmd} {s : Store} {h : Heap} {out : HeapOutcome}
    (heval : HeapEval c s h out) :
    ∀ {s' : Store} {h' : Heap}, out = .ok s' h' →
      ∀ (R : SAssn), AssnDisjModVars c R → ∀ h₂ : Heap, R s h₂ ↔ R s' h₂ := by
  induction heval with
  | skip => intro _ _ heq _ _ _; cases heq; exact Iff.rfl
  | assign y e s h =>
    intro _ _ heq R hR h₂
    cases heq
    exact (hR y (List.mem_singleton_self y) s h₂ (e.eval s)).symm
  | lookup_ok y e s h v _ =>
    intro _ _ heq R hR h₂
    cases heq
    exact (hR y (List.mem_singleton_self y) s h₂ v).symm
  | lookup_fault => intro _ _ heq; cases heq
  | mutate_ok => intro _ _ heq _ _ _; cases heq; exact Iff.rfl
  | mutate_fault => intro _ _ heq; cases heq
  | alloc_ok y e s h l _ _ =>
    intro _ _ heq R hR h₂
    cases heq
    exact (hR y (List.mem_singleton_self y) s h₂ l).symm
  | allocCons_ok y e₁ e₂ s h l _ _ _ =>
    intro _ _ heq R hR h₂
    cases heq
    exact (hR y (List.mem_singleton_self y) s h₂ l).symm
  | dispose_ok => intro _ _ heq _ _ _; cases heq; exact Iff.rfl
  | dispose_fault => intro _ _ heq; cases heq
  | seq_fault => intro _ _ heq; cases heq
  | seq_ok c₁ c₂ s s₁ h h₁ out _ _ ih₁ ih₂ =>
    intro _ _ heq R hR h₂
    exact (ih₁ rfl R (assnDisjModVars_seq_left hR) h₂).trans
      (ih₂ heq R (assnDisjModVars_seq_right hR) h₂)
  | ite_true b c₁ c₂ s h out _ _ ih =>
    intro _ _ heq R hR h₂
    exact ih heq R (assnDisjModVars_ite_left hR) h₂
  | ite_false b c₁ c₂ s h out _ _ ih =>
    intro _ _ heq R hR h₂
    exact ih heq R (assnDisjModVars_ite_right hR) h₂
  | while_false => intro _ _ heq _ _ _; cases heq; exact Iff.rfl
  | while_true_fault => intro _ _ heq; cases heq
  | while_true_ok b body s s₁ h h₁ out _ _ _ ih₁ ih₂ =>
    intro _ _ heq R hR h₂
    exact (ih₁ rfl R hR h₂).trans (ih₂ heq R hR h₂)

/-- **Joint Locality Theorem (Safety Monotonicity + Frame Property; Yang–O'Hearn 2002 /
Reynolds 2002, §4):**
If `c` evaluates from `(s, h₁ ∪ h₂)` with `HeapDisj h₁ h₂` and `Safe c s h₁`, then:
1. `c` cannot fault (`out ≠ .fault`), and
2. whenever `out = .ok s' h'`, there exists `h₁'` disjoint from `h₂` such that `h' = h₁' ∪ h₂`
   and `HeapEval c s h₁ (.ok s' h₁')`. -/
theorem reynolds02_locality {c : HeapCmd} {s : Store} {h : Heap} {out : HeapOutcome}
    (heval : HeapEval c s h out) :
    ∀ {h₁ h₂ : Heap}, HeapDisj h₁ h₂ → h = heapUnion h₁ h₂ → Safe c s h₁ →
      out ≠ .fault ∧
      ∀ s' h', out = .ok s' h' →
        ∃ h₁' : Heap, HeapDisj h₁' h₂ ∧ h' = heapUnion h₁' h₂ ∧
          HeapEval c s h₁ (.ok s' h₁') := by
  induction heval with
  | skip s h =>
    intro h₁ h₂ hd rfl _
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    exact ⟨h₁, hd, rfl, .skip s h₁⟩
  | assign x e s h =>
    intro h₁ h₂ hd rfl _
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    exact ⟨h₁, hd, rfl, .assign x e s h₁⟩
  | lookup_ok x e s h v hl =>
    intro h₁ h₂ hd rfl hsafe
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    cases h1 : h₁.val (e.eval s) with
    | none =>
      exact False.elim (hsafe (.lookup_fault x e s h₁ h1))
    | some v₁ =>
      have hu : (heapUnion h₁ h₂).val (e.eval s) = some v₁ := heapUnion_val_of_left h1
      rw [hl] at hu
      cases hu
      exact ⟨h₁, hd, rfl, .lookup_ok x e s h₁ v h1⟩
  | lookup_fault x e s h hl =>
    intro h₁ h₂ _ rfl hsafe
    have h1 : h₁.val (e.eval s) = none := ((heapUnion_val_none_iff h₁ h₂ (e.eval s)).mp hl).1
    exact False.elim (hsafe (.lookup_fault x e s h₁ h1))
  | mutate_ok e₁ e₂ s h v₀ hl =>
    intro h₁ h₂ hd rfl hsafe
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    cases h1 : h₁.val (e₁.eval s) with
    | none =>
      exact False.elim (hsafe (.mutate_fault e₁ e₂ s h₁ h1))
    | some v₁ =>
      exact ⟨updateHeap h₁ (e₁.eval s) (e₂.eval s),
        heapDisj_updateHeap_left hd h1 (e₂.eval s),
        updateHeap_heapUnion_left h1 (e₂.eval s),
        .mutate_ok e₁ e₂ s h₁ v₁ h1⟩
  | mutate_fault e₁ e₂ s h hl =>
    intro h₁ h₂ _ rfl hsafe
    have h1 : h₁.val (e₁.eval s) = none := ((heapUnion_val_none_iff h₁ h₂ (e₁.eval s)).mp hl).1
    exact False.elim (hsafe (.mutate_fault e₁ e₂ s h₁ h1))
  | alloc_ok x e s h l hl0 hf =>
    intro h₁ h₂ hd rfl _
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    have ⟨hf1, hf2⟩ := (heapUnion_val_none_iff h₁ h₂ l).mp hf
    exact ⟨updateHeap h₁ l (e.eval s),
      heapDisj_updateHeap_fresh hd hf2 (e.eval s),
      updateHeap_heapUnion_fresh (e.eval s),
      .alloc_ok x e s h₁ l hl0 hf1⟩
  | allocCons_ok x e₁ e₂ s h l hl0 hf₁ hf₂ =>
    intro h₁ h₂ hd rfl _
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    have ⟨h1a, h2a⟩ := (heapUnion_val_none_iff h₁ h₂ l).mp hf₁
    have ⟨h1b, h2b⟩ := (heapUnion_val_none_iff h₁ h₂ (l + 1)).mp hf₂
    have hd1 : HeapDisj (updateHeap h₁ l (e₁.eval s)) h₂ :=
      heapDisj_updateHeap_fresh hd h2a (e₁.eval s)
    have hd2 : HeapDisj (updateHeap (updateHeap h₁ l (e₁.eval s)) (l + 1) (e₂.eval s)) h₂ :=
      heapDisj_updateHeap_fresh hd1 h2b (e₂.eval s)
    have hu : updateHeap (updateHeap (heapUnion h₁ h₂) l (e₁.eval s)) (l + 1) (e₂.eval s) =
        heapUnion (updateHeap (updateHeap h₁ l (e₁.eval s)) (l + 1) (e₂.eval s)) h₂ := by
      rw [updateHeap_heapUnion_fresh (h₁ := h₁) (h₂ := h₂) (l := l) (e₁.eval s),
          updateHeap_heapUnion_fresh (h₁ := updateHeap h₁ l (e₁.eval s)) (h₂ := h₂)
            (l := l + 1) (e₂.eval s)]
    exact ⟨updateHeap (updateHeap h₁ l (e₁.eval s)) (l + 1) (e₂.eval s), hd2, hu,
      .allocCons_ok x e₁ e₂ s h₁ l hl0 h1a h1b⟩
  | dispose_ok e s h v₀ hl =>
    intro h₁ h₂ hd rfl hsafe
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    cases h1 : h₁.val (e.eval s) with
    | none =>
      exact False.elim (hsafe (.dispose_fault e s h₁ h1))
    | some v₁ =>
      exact ⟨removeHeap h₁ (e.eval s),
        heapDisj_removeHeap_left hd (e.eval s),
        removeHeap_heapUnion_left hd h1,
        .dispose_ok e s h₁ v₁ h1⟩
  | dispose_fault e s h hl =>
    intro h₁ h₂ _ rfl hsafe
    have h1 : h₁.val (e.eval s) = none := ((heapUnion_val_none_iff h₁ h₂ (e.eval s)).mp hl).1
    exact False.elim (hsafe (.dispose_fault e s h₁ h1))
  | seq_fault c₁ c₂ s h _ ih₁ =>
    intro h₁ h₂ hd rfl hsafe
    have hsafe1 : Safe c₁ s h₁ := fun hf => hsafe (.seq_fault c₁ c₂ s h₁ hf)
    exact False.elim ((ih₁ hd rfl hsafe1).1 rfl)
  | seq_ok c₁ c₂ s s₁ h h_mid out _ _ ih₁ ih₂ =>
    intro h₁ h₂ hd rfl hsafe
    have hsafe1 : Safe c₁ s h₁ := fun hf => hsafe (.seq_fault c₁ c₂ s h₁ hf)
    rcases (ih₁ hd rfl hsafe1).2 s₁ h_mid rfl with ⟨h₁_mid, hd_mid, heq_mid, heval₁⟩
    have hsafe2 : Safe c₂ s₁ h₁_mid := fun hf => hsafe (.seq_ok c₁ c₂ s s₁ h₁ h₁_mid .fault heval₁ hf)
    rcases ih₂ hd_mid heq_mid hsafe2 with ⟨hnf, hframe⟩
    refine ⟨hnf, fun s' h' heq => ?_⟩
    rcases hframe s' h' heq with ⟨h₁', hd', heq', heval₂⟩
    exact ⟨h₁', hd', heq', .seq_ok c₁ c₂ s s₁ h₁ h₁_mid (.ok s' h₁') heval₁ heval₂⟩
  | ite_true b c₁ c₂ s h out hb _ ih =>
    intro h₁ h₂ hd rfl hsafe
    have hsafe1 : Safe c₁ s h₁ := fun hf => hsafe (.ite_true b c₁ c₂ s h₁ .fault hb hf)
    rcases ih hd rfl hsafe1 with ⟨hnf, hframe⟩
    refine ⟨hnf, fun s' h' heq => ?_⟩
    rcases hframe s' h' heq with ⟨h₁', hd', heq', heval₁⟩
    exact ⟨h₁', hd', heq', .ite_true b c₁ c₂ s h₁ (.ok s' h₁') hb heval₁⟩
  | ite_false b c₁ c₂ s h out hb _ ih =>
    intro h₁ h₂ hd rfl hsafe
    have hsafe2 : Safe c₂ s h₁ := fun hf => hsafe (.ite_false b c₁ c₂ s h₁ .fault hb hf)
    rcases ih hd rfl hsafe2 with ⟨hnf, hframe⟩
    refine ⟨hnf, fun s' h' heq => ?_⟩
    rcases hframe s' h' heq with ⟨h₁', hd', heq', heval₂⟩
    exact ⟨h₁', hd', heq', .ite_false b c₁ c₂ s h₁ (.ok s' h₁') hb heval₂⟩
  | while_false b body s h hb =>
    intro h₁ h₂ hd rfl _
    refine ⟨(fun hf => by cases hf), fun s' h' heq => ?_⟩
    cases heq
    exact ⟨h₁, hd, rfl, .while_false b body s h₁ hb⟩
  | while_true_fault b body s h hb _ ih =>
    intro h₁ h₂ hd rfl hsafe
    have hsafeB : Safe body s h₁ := fun hf => hsafe (.while_true_fault b body s h₁ hb hf)
    exact False.elim ((ih hd rfl hsafeB).1 rfl)
  | while_true_ok b body s s₁ h h_mid out hb _ _ ihB ihW =>
    intro h₁ h₂ hd rfl hsafe
    have hsafeB : Safe body s h₁ := fun hf => hsafe (.while_true_fault b body s h₁ hb hf)
    rcases (ihB hd rfl hsafeB).2 s₁ h_mid rfl with ⟨h₁_mid, hd_mid, heq_mid, hevalB⟩
    have hsafeW : Safe (.whileLoop b body) s₁ h₁_mid :=
      fun hf => hsafe (.while_true_ok b body s s₁ h₁ h₁_mid .fault hb hevalB hf)
    rcases ihW hd_mid heq_mid hsafeW with ⟨hnf, hframe⟩
    refine ⟨hnf, fun s' h' heq => ?_⟩
    rcases hframe s' h' heq with ⟨h₁', hd', heq', hevalW⟩
    exact ⟨h₁', hd', heq', .while_true_ok b body s s₁ h₁ h₁_mid (.ok s' h₁') hb hevalB hevalW⟩

/-- **Safety Monotonicity (Yang–O'Hearn 2002; Reynolds 2002, §4):**
If `c` is safe from `(s, h₁)` and `HeapDisj h₁ h₂`, then `c` is safe from `(s, h₁ ∪ h₂)`. -/
theorem reynolds02_safety_monotonicity {c : HeapCmd} {s : Store} {h₁ h₂ : Heap}
    (hsafe : Safe c s h₁) (hd : HeapDisj h₁ h₂) : Safe c s (heapUnion h₁ h₂) :=
  fun hfault => (reynolds02_locality hfault hd rfl hsafe).1 rfl

/-- **The Frame Property (Yang–O'Hearn 2002; Reynolds 2002, §4):**
If `c` is safe from `(s, h₁)`, `HeapDisj h₁ h₂`, and `(s, h₁ ∪ h₂)` evaluates to `(s', h')`,
then `h'` splits as `h₁' ∪ h₂` (with `h₂` untouched) where `(s, h₁)` evaluates to `(s', h₁')`. -/
theorem reynolds02_frame_property {c : HeapCmd} {s s' : Store} {h₁ h₂ h' : Heap}
    (hsafe : Safe c s h₁) (hd : HeapDisj h₁ h₂)
    (heval : HeapEval c s (heapUnion h₁ h₂) (.ok s' h')) :
    ∃ h₁' : Heap, HeapDisj h₁' h₂ ∧ h' = heapUnion h₁' h₂ ∧
      HeapEval c s h₁ (.ok s' h₁') :=
  (reynolds02_locality heval hd rfl hsafe).2 s' h' rfl

/-! ## Section 2: Small-Footprint Separation Logic (`SepHoare`) & Soundness -/

/-- Semantic validity of a fault-avoiding Separation Logic triple `{P} c {Q}`:
starting from any `(s, h)` satisfying `P`, command `c` is memory-safe (`Safe c s h`) and
every terminating execution lands in a state satisfying `Q`. -/
def SepValid (P : SAssn) (c : HeapCmd) (Q : SAssn) : Prop :=
  ∀ s h, P s h →
    Safe c s h ∧ ∀ s' h', HeapEval c s h (.ok s' h') → Q s' h'

/-- **Small-Footprint Separation Logic Proof System (`SepHoare P c Q`):**
Syntactic Hoare-style proof system featuring Reynolds's small local heap axioms, standard
control-flow and consequence rules, existential elimination, and the **Frame Rule**. -/
inductive SepHoare : SAssn → HeapCmd → SAssn → Prop where
  | skip (P : SAssn) :
      SepHoare P .skip P
  | assign (x : Var) (e : Expr) (Q : SAssn) :
      SepHoare (assnSubst Q x e) (.assign x e) Q
  | lookup (x : Var) (e : Expr) (l v : Val) :
      SepHoare (sAnd (sPure (fun s => e.eval s = l)) (sPtsTo (.const l) (.const v)))
        (.lookup x e)
        (sAnd (sPure (fun s => s x = v)) (sPtsTo (.const l) (.const v)))
  | mutate (e₁ e₂ : Expr) :
      SepHoare (sPtsToAny e₁) (.mutate e₁ e₂) (sPtsTo e₁ e₂)
  | alloc (x : Var) (e : Expr) (v : Val) :
      SepHoare (sAnd sEmp (sPure (fun s => e.eval s = v)))
        (.alloc x e)
        (sAnd (sPtsTo (.var x) (.const v)) (sPure (fun s => s x ≠ 0)))
  | allocCons (x : Var) (e₁ e₂ : Expr) (v₁ v₂ : Val) :
      SepHoare (sAnd sEmp (sPure (fun s => e₁.eval s = v₁ ∧ e₂.eval s = v₂)))
        (.allocCons x e₁ e₂)
        (sAnd (sepConj (sPtsTo (.var x) (.const v₁))
                       (sPtsTo (.add (.var x) (.const 1)) (.const v₂)))
              (sPure (fun s => s x ≠ 0)))
  | dispose (e : Expr) :
      SepHoare (sPtsToAny e) (.dispose e) sEmp
  | seq {P R Q : SAssn} {c₁ c₂ : HeapCmd}
      (h1 : SepHoare P c₁ R) (h2 : SepHoare R c₂ Q) :
      SepHoare P (.seq c₁ c₂) Q
  | ite {P Q : SAssn} {b : BExpr} {c₁ c₂ : HeapCmd}
      (h1 : SepHoare (sAnd P (sPure (fun s => b.eval s = true))) c₁ Q)
      (h2 : SepHoare (sAnd P (sPure (fun s => b.eval s = false))) c₂ Q) :
      SepHoare P (.ite b c₁ c₂) Q
  | whileLoop {I : SAssn} {b : BExpr} {body : HeapCmd}
      (hbody : SepHoare (sAnd I (sPure (fun s => b.eval s = true))) body I) :
      SepHoare I (.whileLoop b body) (sAnd I (sPure (fun s => b.eval s = false)))
  | conseq {P' P Q Q' : SAssn} {c : HeapCmd}
      (hpre : P' ⊢ₛ P) (hc : SepHoare P c Q) (hpost : Q ⊢ₛ Q') :
      SepHoare P' c Q'
  | existsElim {α : Type} {P : α → SAssn} {Q : SAssn} {c : HeapCmd}
      (h : ∀ a : α, SepHoare (P a) c Q) :
      SepHoare (sExists P) c Q
  | frame {P Q R : SAssn} {c : HeapCmd}
      (hc : SepHoare P c Q) (hdisj : AssnDisjModVars c R) :
      SepHoare (sepConj P R) c (sepConj Q R)

private theorem whileLoop_eval_sound {b : BExpr} {body : HeapCmd} {I : SAssn}
    (hbody : SepValid (sAnd I (sPure (fun s => b.eval s = true))) body I) :
    ∀ {c : HeapCmd} {s : Store} {h : Heap} {out : HeapOutcome},
      HeapEval c s h out → c = .whileLoop b body → I s h →
        out ≠ .fault ∧ ∀ s' h', out = .ok s' h' → I s' h' ∧ b.eval s' = false := by
  intro c s h out heval
  induction heval with
  | while_false b' body' s h hb =>
    intro heq hI
    cases heq
    refine ⟨(fun hf => by cases hf), fun s' h' hok => ?_⟩
    cases hok
    exact ⟨hI, hb⟩
  | while_true_fault b' body' s h hb hfault _ =>
    intro heq hI
    cases heq
    exact False.elim ((hbody s h ⟨hI, hb⟩).1 hfault)
  | while_true_ok b' body' s s₁ h h₁ out hb hstep _ _ ihW =>
    intro heq hI
    cases heq
    have hI₁ : I s₁ h₁ := (hbody s h ⟨hI, hb⟩).2 s₁ h₁ hstep
    exact ihW rfl hI₁
  | skip => intro heq; cases heq
  | assign => intro heq; cases heq
  | lookup_ok => intro heq; cases heq
  | lookup_fault => intro heq; cases heq
  | mutate_ok => intro heq; cases heq
  | mutate_fault => intro heq; cases heq
  | alloc_ok => intro heq; cases heq
  | allocCons_ok => intro heq; cases heq
  | dispose_ok => intro heq; cases heq
  | dispose_fault => intro heq; cases heq
  | seq_fault => intro heq; cases heq
  | seq_ok => intro heq; cases heq
  | ite_true => intro heq; cases heq
  | ite_false => intro heq; cases heq

/-- **Flagship Theorem 2 (Soundness of Separation Logic & The Frame Rule; Reynolds 2002):**
Every derivable small-footprint Separation Logic triple `SepHoare P c Q` is semantically sound
(`SepValid P c Q`), guaranteeing BOTH complete memory safety (zero dangling-pointer faults)
AND postcondition `Q` on every terminating run. -/
theorem reynolds02_sepHoare_sound {P : SAssn} {c : HeapCmd} {Q : SAssn}
    (h : SepHoare P c Q) : SepValid P c Q := by
  induction h with
  | skip P =>
    intro s h hP
    refine ⟨(fun hf => by cases hf), fun s' h' heval => ?_⟩
    cases heval; exact hP
  | assign x e Q =>
    intro s h hQ
    refine ⟨(fun hf => by cases hf), fun s' h' heval => ?_⟩
    cases heval; exact hQ
  | lookup x e l v =>
    rintro s _ ⟨he, rfl⟩
    dsimp only [sPure] at he
    refine ⟨?_, ?_⟩
    · intro hf
      cases hf with
      | lookup_fault _ _ _ _ hnone =>
        simp only [Expr.eval_const] at hnone
        rw [he, singletonHeap_val_self] at hnone
        cases hnone
    · intro s' h' heval
      cases heval with
      | lookup_ok _ _ _ _ v' hsome =>
        simp only [Expr.eval_const] at hsome
        rw [he, singletonHeap_val_self] at hsome
        cases hsome
        exact ⟨updateStore_self s x v, rfl⟩
  | mutate e₁ e₂ =>
    rintro s _ ⟨v₀, rfl⟩
    refine ⟨?_, ?_⟩
    · intro hf
      cases hf with
      | mutate_fault _ _ _ _ hnone =>
        rw [singletonHeap_val_self] at hnone
        cases hnone
    · intro s' h' heval
      cases heval with
      | mutate_ok _ _ _ _ _ _ =>
        apply Heap.ext; intro a
        by_cases ha : a = e₁.eval s
        · subst ha; simp [updateHeap, singletonHeap]
        · simp [updateHeap, singletonHeap, ha]
  | alloc x e v =>
    rintro s _ ⟨rfl, hv⟩
    dsimp only [sPure] at hv
    refine ⟨(fun hf => by cases hf), fun s' h' heval => ?_⟩
    cases heval with
    | alloc_ok _ _ _ _ l hl0 _ =>
      refine ⟨?_, by dsimp only [sPure]; simp [updateStore_self, hl0]⟩
      simp only [sPtsTo, Expr.eval_var, Expr.eval_const, updateStore_self, hv, updateHeap_empHeap]
  | allocCons x e₁ e₂ v₁ v₂ =>
    rintro s _ ⟨rfl, hv₁, hv₂⟩
    refine ⟨(fun hf => by cases hf), fun s' h' heval => ?_⟩
    cases heval with
    | allocCons_ok _ _ _ _ _ l hl0 _ _ =>
      refine ⟨?_, by dsimp only [sPure]; simp [updateStore_self, hl0]⟩
      have hne : l ≠ l + 1 := Nat.ne_of_lt (Nat.lt_succ_self l)
      have hd : HeapDisj (singletonHeap l v₁) (singletonHeap (l + 1) v₂) :=
        (heapDisj_singleton_singleton_iff l (l + 1) v₁ v₂).mpr hne
      refine ⟨singletonHeap l v₁, singletonHeap (l + 1) v₂, hd, ?_, ?_, ?_⟩
      · apply Heap.ext; intro a
        by_cases ha1 : a = l + 1
        · subst ha1
          simp [updateHeap, heapUnion, singletonHeap, hv₂]
        · by_cases ha0 : a = l
          · subst ha0
            simp [updateHeap, heapUnion, singletonHeap, hv₁]
          · simp [updateHeap, heapUnion, singletonHeap, empHeap, ha0, ha1]
      · simp [sPtsTo, updateStore_self]
      · simp [sPtsTo, updateStore_self]
  | dispose e =>
    rintro s _ ⟨v₀, rfl⟩
    refine ⟨?_, ?_⟩
    · intro hf
      cases hf with
      | dispose_fault _ _ _ hnone =>
        rw [singletonHeap_val_self] at hnone
        cases hnone
    · intro s' h' heval
      cases heval with
      | dispose_ok _ _ _ _ _ =>
        exact removeHeap_singleton (e.eval s) v₀
  | seq _ _ ih₁ ih₂ =>
    intro s h hP
    rcases ih₁ s h hP with ⟨hsafe1, hpost1⟩
    refine ⟨?_, ?_⟩
    · intro hf
      cases hf with
      | seq_fault _ _ _ _ hf1 => exact hsafe1 hf1
      | seq_ok _ _ _ s₁ _ h₁ _ hstep1 hf2 =>
        exact (ih₂ s₁ h₁ (hpost1 s₁ h₁ hstep1)).1 hf2
    · intro s' h' heval
      cases heval with
      | seq_ok _ _ _ s₁ _ h₁ _ hstep1 hstep2 =>
        exact (ih₂ s₁ h₁ (hpost1 s₁ h₁ hstep1)).2 s' h' hstep2
  | @ite _ _ b _ _ _ _ ih₁ ih₂ =>
    intro s h hP
    cases hb : b.eval s with
    | true =>
      rcases ih₁ s h ⟨hP, hb⟩ with ⟨hsafe1, hpost1⟩
      refine ⟨?_, ?_⟩
      · intro hf
        cases hf with
        | ite_true _ _ _ _ _ _ _ hf1 => exact hsafe1 hf1
        | ite_false _ _ _ _ _ _ hb' _ => rw [hb] at hb'; cases hb'
      · intro s' h' heval
        cases heval with
        | ite_true _ _ _ _ _ _ _ hstep1 => exact hpost1 s' h' hstep1
        | ite_false _ _ _ _ _ _ hb' _ => rw [hb] at hb'; cases hb'
    | false =>
      rcases ih₂ s h ⟨hP, hb⟩ with ⟨hsafe2, hpost2⟩
      refine ⟨?_, ?_⟩
      · intro hf
        cases hf with
        | ite_true _ _ _ _ _ _ hb' _ => rw [hb] at hb'; cases hb'
        | ite_false _ _ _ _ _ _ _ hf2 => exact hsafe2 hf2
      · intro s' h' heval
        cases heval with
        | ite_true _ _ _ _ _ _ hb' _ => rw [hb] at hb'; cases hb'
        | ite_false _ _ _ _ _ _ _ hstep2 => exact hpost2 s' h' hstep2
  | whileLoop _ ihB =>
    intro s h hI
    refine ⟨fun hf => (whileLoop_eval_sound ihB hf rfl hI).1 rfl,
            fun s' h' heval => (whileLoop_eval_sound ihB heval rfl hI).2 s' h' rfl⟩
  | conseq hpre _ hpost ih =>
    intro s h hP'
    rcases ih s h (hpre s h hP') with ⟨hsafe, hres⟩
    exact ⟨hsafe, fun s' h' heval => hpost s' h' (hres s' h' heval)⟩
  | existsElim _ ih =>
    rintro s h ⟨a, hPa⟩
    exact ih a s h hPa
  | frame _ hdisj ih =>
    rintro s _ ⟨h₁, h₂, hd, rfl, hP, hR⟩
    rcases ih s h₁ hP with ⟨hsafe1, hpost1⟩
    refine ⟨reynolds02_safety_monotonicity hsafe1 hd, ?_⟩
    intro s' h' heval
    rcases reynolds02_frame_property hsafe1 hd heval with ⟨h₁', hd', rfl, heval₁⟩
    have hQ : _ := hpost1 s' h₁' heval₁
    have hR' : _ := (heapEval_preserves_indep heval₁ rfl _ hdisj h₂).mp hR
    exact ⟨h₁', h₂, hd', rfl, hQ, hR'⟩

/-! ## Section 3: Derived Local Rules & Backwards Magic-Wand Axioms -/

/-- Derived disjunction rule for Separation Logic (via `existsElim` over `Bool`). -/
theorem sepHoare_disj {P₁ P₂ Q : SAssn} {c : HeapCmd}
    (h1 : SepHoare P₁ c Q) (h2 : SepHoare P₂ c Q) :
    SepHoare (sOr P₁ P₂) c Q := by
  refine SepHoare.conseq (P := sExists (fun b : Bool => if b then P₁ else P₂)) ?_ ?_
    (entails_refl Q)
  · rintro s h (hp1 | hp2)
    · exact ⟨true, hp1⟩
    · exact ⟨false, hp2⟩
  · exact SepHoare.existsElim fun b => by cases b <;> assumption

/-- Derived local non-aliasing lookup axiom when `x` does not occur free in `e`:
`{e ↦ v} x := [e] {(e ↦ v) ∧ (x = v)}`. -/
theorem sepHoare_lookup_local {x : Var} {e : Expr} {v : Val} (hx : ¬ e.FreeIn x) :
    SepHoare (sPtsTo e (.const v)) (.lookup x e)
      (sAnd (sPtsTo e (.const v)) (sPure (fun s => s x = v))) := by
  refine SepHoare.conseq
    (P := sExists (fun l : Val =>
      sAnd (sPure (fun s => e.eval s = l)) (sPtsTo (.const l) (.const v))))
    ?_ ?_ (entails_refl _)
  · intro s h hp
    exact ⟨e.eval s, rfl, hp⟩
  · refine SepHoare.existsElim fun l => ?_
    have hframe : AssnDisjModVars (.lookup x e) (sAnd sEmp (sPure (fun s => e.eval s = l))) := by
      intro y hy
      simp only [modVars, List.mem_singleton] at hy
      subst y
      refine assnIndep_and (assnIndep_emp x) ?_
      intro s h' v'
      simp [sPure, Expr.eval_updateStore_of_not_freeIn hx]
    refine SepHoare.conseq ?_ (SepHoare.frame (SepHoare.lookup x e l v) hframe) ?_
    · rintro s h ⟨he, hpts⟩
      exact ⟨h, empHeap, heapDisj_emp_right h, (heapUnion_emp_right h).symm,
        ⟨he, hpts⟩, ⟨rfl, he⟩⟩
    · rintro s _ ⟨h₁, h₂, _, rfl, ⟨hsx, hpts⟩, ⟨rfl, he⟩⟩
      rw [heapUnion_emp_right]
      dsimp only [sPure] at he
      refine ⟨?_, hsx⟩
      unfold sPtsTo at hpts ⊢
      simp only [Expr.eval_const] at hpts ⊢
      rw [he]
      exact hpts

/-- Derived local allocation axiom when `x` does not occur free in `e`:
`{emp} x := alloc(e) {(x ↦ e) ∧ (x ≠ 0)}`. -/
theorem sepHoare_alloc_local {x : Var} {e : Expr} (hx : ¬ e.FreeIn x) :
    SepHoare sEmp (.alloc x e)
      (sAnd (sPtsTo (.var x) e) (sPure (fun s => s x ≠ 0))) := by
  refine SepHoare.conseq
    (P := sExists (fun v : Val => sAnd sEmp (sPure (fun s => e.eval s = v))))
    (fun s h hemp => ⟨e.eval s, hemp, rfl⟩) ?_ (entails_refl _)
  refine SepHoare.existsElim fun v => ?_
  have hframe : AssnDisjModVars (.alloc x e) (sAnd sEmp (sPure (fun s => e.eval s = v))) := by
    intro y hy
    simp only [modVars, List.mem_singleton] at hy
    subst y
    refine assnIndep_and (assnIndep_emp x) ?_
    intro s h' w
    simp [sPure, Expr.eval_updateStore_of_not_freeIn hx]
  refine SepHoare.conseq ?_ (SepHoare.frame (SepHoare.alloc x e v) hframe) ?_
  · rintro s h ⟨rfl, hv⟩
    exact ⟨empHeap, empHeap, heapDisj_emp_left empHeap, (heapUnion_emp_left empHeap).symm,
      ⟨rfl, hv⟩, ⟨rfl, hv⟩⟩
  · rintro s _ ⟨h₁, h₂, _, rfl, ⟨hpts, hne⟩, ⟨rfl, hv⟩⟩
    rw [heapUnion_emp_right]
    dsimp only [sPure] at hv
    refine ⟨?_, hne⟩
    unfold sPtsTo at hpts ⊢
    simp only [Expr.eval_const] at hpts
    rw [hv]
    exact hpts

/-- Derived local 2-cell `cons` allocation axiom when `x` does not occur free in `e₁` or `e₂`:
`{emp} x := cons(e₁, e₂) {(x ↦ e₁ ∗ (x + 1) ↦ e₂) ∧ (x ≠ 0)}`. -/
theorem sepHoare_allocCons_local {x : Var} {e₁ e₂ : Expr}
    (hx₁ : ¬ e₁.FreeIn x) (hx₂ : ¬ e₂.FreeIn x) :
    SepHoare sEmp (.allocCons x e₁ e₂)
      (sAnd (sepConj (sPtsTo (.var x) e₁) (sPtsTo (.add (.var x) (.const 1)) e₂))
            (sPure (fun s => s x ≠ 0))) := by
  refine SepHoare.conseq
    (P := sExists (fun p : Val × Val =>
      sAnd sEmp (sPure (fun s => e₁.eval s = p.1 ∧ e₂.eval s = p.2))))
    (fun s h hemp => ⟨(e₁.eval s, e₂.eval s), hemp, rfl, rfl⟩) ?_ (entails_refl _)
  refine SepHoare.existsElim fun ⟨v₁, v₂⟩ => ?_
  have hframe : AssnDisjModVars (.allocCons x e₁ e₂)
      (sAnd sEmp (sPure (fun s => e₁.eval s = v₁ ∧ e₂.eval s = v₂))) := by
    intro y hy
    simp only [modVars, List.mem_singleton] at hy
    subst y
    refine assnIndep_and (assnIndep_emp x) ?_
    intro s h' w
    simp [sPure, Expr.eval_updateStore_of_not_freeIn hx₁, Expr.eval_updateStore_of_not_freeIn hx₂]
  refine SepHoare.conseq ?_ (SepHoare.frame (SepHoare.allocCons x e₁ e₂ v₁ v₂) hframe) ?_
  · rintro s h ⟨rfl, hv₁, hv₂⟩
    exact ⟨empHeap, empHeap, heapDisj_emp_left empHeap, (heapUnion_emp_left empHeap).symm,
      ⟨rfl, hv₁, hv₂⟩, ⟨rfl, hv₁, hv₂⟩⟩
  · rintro s _ ⟨h₁, h₂, _, rfl, ⟨⟨a, b, hd, rfl, ha, hb⟩, hne⟩, ⟨rfl, hv₁, hv₂⟩⟩
    rw [heapUnion_emp_right]
    refine ⟨⟨a, b, hd, rfl, ?_, ?_⟩, hne⟩
    · unfold sPtsTo at ha ⊢
      simp only [Expr.eval_const] at ha
      rw [hv₁]; exact ha
    · unfold sPtsTo at hb ⊢
      simp only [Expr.eval_const] at hb
      rw [hv₂]; exact hb

/-- **Reynolds's Global / Backwards Mutation Axiom (derived via Frame Rule + `-∗`):**
`{(e₁ ↦ _) ∗ ((e₁ ↦ e₂) -∗ Q)} [e₁] := e₂ {Q}`. -/
theorem sepHoare_mutate_backwards (e₁ e₂ : Expr) (Q : SAssn) :
    SepHoare (sepConj (sPtsToAny e₁) (sepWand (sPtsTo e₁ e₂) Q))
      (.mutate e₁ e₂) Q :=
  SepHoare.conseq
    (entails_refl _)
    (SepHoare.frame (SepHoare.mutate e₁ e₂) (assnDisjModVars_of_nil rfl _))
    (sepConj_sepWand_mp (sPtsTo e₁ e₂) Q)

/-- **Reynolds's Global / Backwards Deallocation Axiom (derived via Frame Rule):**
`{(e ↦ _) ∗ Q} dispose(e) {Q}`. -/
theorem sepHoare_dispose_backwards (e : Expr) (Q : SAssn) :
    SepHoare (sepConj (sPtsToAny e) Q) (.dispose e) Q :=
  SepHoare.conseq
    (entails_refl _)
    (SepHoare.frame (SepHoare.dispose e) (assnDisjModVars_of_nil rfl Q))
    ((assnEquiv_iff_entails _ _).mp (sepConj_emp_left Q)).1

/-- **Reynolds's Global / Backwards Allocation Axiom (derived via Frame Rule + `-∗`):**
When `x` does not occur free in `e`,
`{∀ l, (l ≠ 0) → ((l ↦ e) -∗ Q[l/x])} x := alloc(e) {Q}`. -/
theorem sepHoare_alloc_backwards {x : Var} {e : Expr} (hx : ¬ e.FreeIn x) (Q : SAssn) :
    SepHoare
      (sForall (fun l : Loc =>
        sImp (sPureProp (l ≠ 0)) (sepWand (sPtsTo (.const l) e) (assnSubst Q x (.const l)))))
      (.alloc x e) Q := by
  let Pback : SAssn :=
    sForall (fun l : Loc =>
      sImp (sPureProp (l ≠ 0)) (sepWand (sPtsTo (.const l) e) (assnSubst Q x (.const l))))
  have hPback_indep : AssnIndep Pback x := by
    refine assnIndep_forall fun l => assnIndep_imp (assnIndep_pureProp _ x) ?_
    exact assnIndep_sepWand (assnIndep_ptsTo (by simp [Expr.FreeIn]) hx)
      (assnIndep_subst_const Q x l)
  refine SepHoare.conseq
    (P := sExists (fun v : Val => sAnd Pback (sPure (fun s => e.eval s = v))))
    (fun s h hp => ⟨e.eval s, hp, rfl⟩) ?_ (entails_refl Q)
  refine SepHoare.existsElim fun v => ?_
  have hR_disj : AssnDisjModVars (.alloc x e) (sAnd Pback (sPure (fun s => e.eval s = v))) := by
    intro y hy
    simp only [modVars, List.mem_singleton] at hy
    subst y
    refine assnIndep_and hPback_indep ?_
    intro s h' w
    simp [sPure, Expr.eval_updateStore_of_not_freeIn hx]
  refine SepHoare.conseq ?_ (SepHoare.frame (SepHoare.alloc x e v) hR_disj) ?_
  · rintro s h ⟨hp, hv⟩
    exact ⟨empHeap, h, heapDisj_emp_left h, (heapUnion_emp_left h).symm, ⟨rfl, hv⟩, ⟨hp, hv⟩⟩
  · rintro s _ ⟨h₁, h₂, hd, rfl, ⟨hpts, hne⟩, ⟨hp, hv⟩⟩
    dsimp only [sPure] at hv hne
    have hwand := hp (s x) hne
    have hpts' : sPtsTo (.const (s x)) e s h₁ := by
      unfold sPtsTo at hpts ⊢
      simp only [Expr.eval_const, Expr.eval_var] at hpts ⊢
      rw [hv]; exact hpts
    have hqsub : assnSubst Q x (.const (s x)) s (heapUnion h₂ h₁) :=
      hwand h₁ (heapDisj_symm hd) hpts'
    rw [heapUnion_comm (heapDisj_symm hd)] at hqsub
    simpa [assnSubst, updateStore_same] using hqsub

/-- **Reynolds's Global / Backwards Lookup Axiom (derived via Frame Rule + `-∗`):**
When `x` does not occur free in `e`,
`{∃ v, (e ↦ v) ∗ ((e ↦ v) -∗ Q[v/x])} x := [e] {Q}`. -/
theorem sepHoare_lookup_backwards {x : Var} {e : Expr} (hx : ¬ e.FreeIn x) (Q : SAssn) :
    SepHoare
      (sExists (fun v : Val =>
        sepConj (sPtsTo e (.const v)) (sepWand (sPtsTo e (.const v)) (assnSubst Q x (.const v)))))
      (.lookup x e) Q := by
  refine SepHoare.existsElim fun v => ?_
  have hR_disj : AssnDisjModVars (.lookup x e)
      (sepWand (sPtsTo e (.const v)) (assnSubst Q x (.const v))) := by
    intro y hy
    simp only [modVars, List.mem_singleton] at hy
    subst y
    exact assnIndep_sepWand (assnIndep_ptsTo hx (by simp [Expr.FreeIn]))
      (assnIndep_subst_const Q x v)
  refine SepHoare.conseq (entails_refl _)
    (SepHoare.frame (sepHoare_lookup_local (v := v) hx) hR_disj) ?_
  rintro s _ ⟨h₁, h₂, hd, rfl, ⟨hpts, hsx⟩, hwand⟩
  dsimp only [sPure] at hsx
  have hqsub : assnSubst Q x (.const v) s (heapUnion h₂ h₁) :=
    hwand h₁ (heapDisj_symm hd) hpts
  rw [heapUnion_comm (heapDisj_symm hd)] at hqsub
  unfold assnSubst at hqsub
  simp only [Expr.eval_const] at hqsub
  rw [← hsx, updateStore_same] at hqsub
  exact hqsub

/-- **Combined Flagship Summary for Module 2 (Locality, Soundness, & Backwards Axioms):**
Unites Safety Monotonicity, the Frame Property, full Separation Logic soundness (including
the Frame Rule), and Reynolds's derived backwards mutation, deallocation, allocation, and
lookup axioms. -/
theorem reynolds02_sepLogic_frame_and_wand_theorem :
    (∀ c s h₁ h₂, Safe c s h₁ → HeapDisj h₁ h₂ → Safe c s (heapUnion h₁ h₂)) ∧
    (∀ c s s' h₁ h₂ h', Safe c s h₁ → HeapDisj h₁ h₂ →
      HeapEval c s (heapUnion h₁ h₂) (.ok s' h') →
      ∃ h₁', HeapDisj h₁' h₂ ∧ h' = heapUnion h₁' h₂ ∧ HeapEval c s h₁ (.ok s' h₁')) ∧
    (∀ P c Q, SepHoare P c Q → SepValid P c Q) ∧
    (∀ e₁ e₂ Q, SepHoare (sepConj (sPtsToAny e₁) (sepWand (sPtsTo e₁ e₂) Q))
      (.mutate e₁ e₂) Q) ∧
    (∀ e Q, SepHoare (sepConj (sPtsToAny e) Q) (.dispose e) Q) ∧
    (∀ x e Q, ¬ e.FreeIn x →
      SepHoare
        (sForall (fun l : Loc =>
          sImp (sPureProp (l ≠ 0)) (sepWand (sPtsTo (.const l) e) (assnSubst Q x (.const l)))))
        (.alloc x e) Q) :=
  ⟨fun _ _ _ _ hs hd => reynolds02_safety_monotonicity hs hd,
   fun _ _ _ _ _ _ hs hd he => reynolds02_frame_property hs hd he,
   fun _ _ _ h => reynolds02_sepHoare_sound h,
   sepHoare_mutate_backwards,
   sepHoare_dispose_backwards,
   fun _ _ Q hx => sepHoare_alloc_backwards hx Q⟩

end PNP.Reynolds02SepLogicFrameRuleCore
