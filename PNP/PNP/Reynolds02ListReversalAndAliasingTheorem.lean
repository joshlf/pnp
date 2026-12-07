/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Reynolds02HeapAndSepConjCore
import PNP.Reynolds02SepLogicFrameRuleCore

/-!
# Singly-Linked Lists, In-Place `reverseList` Verification, & Aliasing / Frame Sharpness

This module mechanizes Reynolds's flagship Separation Logic verification benchmark — in-place
pointer-reversing singly-linked list reversal — together with sharp semantic counterexamples
establishing the necessity of the Frame Rule's modified-variable side condition and the
aliasing separation between classical and separating conjunction (John C. Reynolds, *Separation
logic: a logic for shared mutable data structures*, LICS 2002, pp. 55–74,
`doi:10.1109/lics.2002.1029817`).

## Main Components

1. **Inductive Separation-Logic Linked-List Segments (`Section 1`):**
   - Acyclic two-cell linked-list segment predicate `listSegVal x y xs` and lifted expression
     predicates `listSeg e₁ e₂ xs` and null-terminated `sll e xs` (`listSeg e 0 xs`).
   - Structural laws: `listSeg_nil`, `listSeg_cons`, `listSeg_append`, `listSeg_split`,
     null-pointer characterization `sll_null_iff` (`sll 0 xs ↔ xs = [] ∧ emp`), precision
     (`isPrecise_sll`), and disjoint-list non-aliasing (`sll_sepConj_non_aliasing`).
2. **Flagship Theorem 3 — In-Place `reverseList` Verification (`Section 2`):**
   - Reynolds's canonical in-place pointer-reversal loop `reverseList`:
     `j := 0; while i ≠ 0 do k := [i+1]; [i+1] := j; j := i; i := k od`.
   - Full Separation Logic derivation `reynolds02_reverseList_spec`:
     `{sll i xs} reverseList {sll j xs.reverse}` via loop invariant
     `∃ ys zs, sll i ys ∗ sll j zs ∧ ⌜ys.reverse ++ zs = xs.reverse⌝`.
   - Framed composition `reynolds02_reverseList_framed`:
     `{sll i xs ∗ sll r ws} reverseList {sll j xs.reverse ∗ sll r ws}`, preserving any disjoint
     list `r` untouched.
   - Semantic safety & functional-correctness corollary `reynolds02_reverseList_sound`.
3. **Sharpness Counterexamples (`Section 3`):**
   - **Frame-Rule Side-Condition Necessity (`frame_rule_unsound_without_modvar_check`):**
     dropping `AssnDisjModVars c R` renders the Frame Rule unsound by deriving
     `{emp ∧ x = 0} x := 1 {False}` (and `{emp} x := 1 {x = 1 ∧ x = 0}` under initial `x = 0`).
   - **Classical vs. Separating Conjunction Aliasing Separation
     (`reynolds02_aliasing_separation`):** `{x ↦ 1 ∧ y ↦ 1} [x] := 2 {y ↦ 1}` fails when
     `x = y`, whereas `{x ↦ 1 ∗ y ↦ 1} [x] := 2 {x ↦ 2 ∗ y ↦ 1}` holds unconditionally.
4. **Kernel-Checked Executable Heap Trace (`Section 4`):**
   - Computable finite-heap interpreter `evalFinFuel` with soundness theorem `evalFinFuel_sound`
     into `HeapEval`.
   - `decide` / `rfl` concrete execution witness (`reynolds02_reverseList_concrete_trace`)
     reversing `[10, 20, 30] ↦ [30, 20, 10]` in place while preserving a disjoint frame cell
     `50 ↦ 999`.

## Prior Art

The in-place list-reversal specification and proof originate in Burstall (1972) and Reynolds
(2000, 2002) and became the canonical benchmark across VST, Bedrock, Iris, Charge! (Coq),
Isabelle/HOL Separation Logic, and Lean 4 separation-logic frameworks.
-/

set_option autoImplicit false

namespace PNP.Reynolds02ListReversalAndAliasingTheorem

open PNP.Reynolds02HeapAndSepConjCore
open PNP.Reynolds02SepLogicFrameRuleCore

/-! ## Section 1: Inductive Singly-Linked List Segments (`listSeg` & `sll`) -/

/-- Acyclic singly-linked list segment on explicit start/end locations `x, y`:
empty lists occupy `empHeap` with `x = y`; nonempty lists allocate a nonzero 2-cell node
`(x ↦ v) ∗ ((x + 1) ↦ p)` disjoint from the tail segment `listSegVal p y vs`. -/
def listSegVal : Loc → Loc → List Val → SAssn
  | x, y, [] => sAnd sEmp (sPureProp (x = y))
  | x, y, v :: vs =>
      sAnd (sPureProp (x ≠ 0))
        (sExists fun p : Loc =>
          sepConj (sPtsTo (.const x) (.const v))
            (sepConj (sPtsTo (.const (x + 1)) (.const p))
                     (listSegVal p y vs)))

/-- `listSegVal` is store-independent for every variable `z`. -/
theorem assnIndep_listSegVal (x y : Loc) (xs : List Val) (z : Var) :
    AssnIndep (listSegVal x y xs) z := by
  induction xs generalizing x with
  | nil =>
    exact assnIndep_and (assnIndep_emp z) (assnIndep_pureProp _ z)
  | cons v vs ih =>
    refine assnIndep_and (assnIndep_pureProp _ z) (assnIndep_exists fun p => ?_)
    exact assnIndep_sepConj
      (assnIndep_ptsTo (by simp [Expr.FreeIn]) (by simp [Expr.FreeIn]))
      (assnIndep_sepConj
        (assnIndep_ptsTo (by simp [Expr.FreeIn]) (by simp [Expr.FreeIn]))
        (ih p))

/-- Singly-linked list segment parameterized by pointer expressions `e₁, e₂`. -/
def listSeg (e₁ e₂ : Expr) (xs : List Val) : SAssn :=
  fun s h => listSegVal (e₁.eval s) (e₂.eval s) xs s h

/-- Null-terminated singly-linked list (`sll e xs := listSeg e 0 xs`). -/
def sll (e : Expr) (xs : List Val) : SAssn :=
  listSeg e (.const 0) xs

/-- `listSeg e₁ e₂ xs` is independent of any variable not free in `e₁` or `e₂`. -/
theorem assnIndep_listSeg {e₁ e₂ : Expr} {xs : List Val} {z : Var}
    (h1 : ¬ e₁.FreeIn z) (h2 : ¬ e₂.FreeIn z) :
    AssnIndep (listSeg e₁ e₂ xs) z := by
  intro s h v
  unfold listSeg
  rw [Expr.eval_updateStore_of_not_freeIn h1, Expr.eval_updateStore_of_not_freeIn h2]
  exact assnIndep_listSegVal (e₁.eval s) (e₂.eval s) xs z s h v

/-- `sll e xs` is independent of any variable not free in `e`. -/
theorem assnIndep_sll {e : Expr} {xs : List Val} {z : Var} (h : ¬ e.FreeIn z) :
    AssnIndep (sll e xs) z :=
  assnIndep_listSeg h (by simp [Expr.FreeIn])

/-- Empty list segment characterization: `listSeg e₁ e₂ [] ≡ₛ emp ∧ (e₁ = e₂)`. -/
theorem listSeg_nil (e₁ e₂ : Expr) :
    listSeg e₁ e₂ [] ≡ₛ sAnd sEmp (sPure (fun s => e₁.eval s = e₂.eval s)) :=
  fun _ _ => Iff.rfl

/-- Cons list segment characterization. -/
theorem listSeg_cons (e₁ e₂ : Expr) (v : Val) (vs : List Val) :
    listSeg e₁ e₂ (v :: vs) ≡ₛ
      sAnd (sPure (fun s => e₁.eval s ≠ 0))
        (sExists fun p : Loc =>
          sepConj (sPtsTo e₁ (.const v))
            (sepConj (sPtsTo (.add e₁ (.const 1)) (.const p))
                     (listSeg (.const p) e₂ vs))) := by
  intro s h
  rfl

/-- Null-pointer separation for `sll`: a null pointer represents a list iff the list is empty
and the heap is `empHeap`. -/
theorem sll_null_iff (xs : List Val) :
    sll (.const 0) xs ≡ₛ sAnd sEmp (sPureProp (xs = [])) := by
  intro s h
  cases xs with
  | nil =>
    constructor
    · rintro ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
  | cons v vs =>
    constructor
    · rintro ⟨h0, _⟩; exact False.elim (h0 rfl)
    · rintro ⟨_, hnil⟩; cases hnil

/-- If `e.eval s = 0`, then `sll e xs s h` iff `xs = [] ∧ h = empHeap`. -/
theorem sll_zero_iff {e : Expr} {xs : List Val} {s : Store} {h : Heap} (hz : e.eval s = 0) :
    sll e xs s h ↔ xs = [] ∧ h = empHeap := by
  unfold sll listSeg
  rw [hz]
  cases xs with
  | nil =>
    constructor
    · rintro ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | cons v vs =>
    constructor
    · rintro ⟨h0, _⟩; exact False.elim (h0 rfl)
    · rintro ⟨hnil, _⟩; cases hnil

/-- If `e.eval s ≠ 0` and `sll e xs s h`, then `xs` is nonempty (`∃ v vs, xs = v :: vs`). -/
theorem sll_nonzero_cons {e : Expr} {xs : List Val} {s : Store} {h : Heap}
    (hne : e.eval s ≠ 0) (hsll : sll e xs s h) : ∃ v vs, xs = v :: vs := by
  cases xs with
  | nil =>
    rcases hsll with ⟨_, heq⟩
    exact False.elim (hne heq)
  | cons v vs =>
    exact ⟨v, vs, rfl⟩

/-- Concatenation (append) law on raw `listSegVal`:
`listSegVal x y xs ∗ listSegVal y z ys ⊢ₛ listSegVal x z (xs ++ ys)`. -/
theorem listSegVal_append (x y z : Loc) (xs ys : List Val) :
    sepConj (listSegVal x y xs) (listSegVal y z ys) ⊢ₛ listSegVal x z (xs ++ ys) := by
  induction xs generalizing x with
  | nil =>
    rintro s _ ⟨h₁, h₂, _, rfl, ⟨rfl, rfl⟩, hys⟩
    simpa [heapUnion_emp_left] using hys
  | cons v vs ih =>
    rintro s _ ⟨h₁, h₂, hd12, rfl, ⟨hx0, p, h_v, h_nr, hd_vnr, rfl, hv, ⟨h_n, h_r, hd_nr, rfl, hn, hr⟩⟩, hys⟩
    have ⟨hd_v2, hd_nr2⟩ := (heapDisj_union_left_iff h_v (heapUnion h_n h_r) h₂).mp hd12
    have ⟨hd_n2, hd_r2⟩ := (heapDisj_union_left_iff h_n h_r h₂).mp hd_nr2
    have ⟨hd_vn, hd_vr⟩ := (heapDisj_union_right_iff h_v h_n h_r).mp hd_vnr
    have htail : listSegVal p z (vs ++ ys) s (heapUnion h_r h₂) :=
      ih p s (heapUnion h_r h₂) ⟨h_r, h₂, hd_r2, rfl, hr, hys⟩
    have hd_n_r2 : HeapDisj h_n (heapUnion h_r h₂) :=
      (heapDisj_union_right_iff h_n h_r h₂).mpr ⟨hd_nr, hd_n2⟩
    have hd_v_nr2 : HeapDisj h_v (heapUnion h_n (heapUnion h_r h₂)) :=
      (heapDisj_union_right_iff h_v h_n (heapUnion h_r h₂)).mpr
        ⟨hd_vn, (heapDisj_union_right_iff h_v h_r h₂).mpr ⟨hd_vr, hd_v2⟩⟩
    refine ⟨hx0, p, h_v, heapUnion h_n (heapUnion h_r h₂), hd_v_nr2, ?_, hv,
      ⟨h_n, heapUnion h_r h₂, hd_n_r2, rfl, hn, htail⟩⟩
    rw [heapUnion_assoc, heapUnion_assoc]

/-- Concatenation (append) law for expression-indexed `listSeg`:
`listSeg e₁ e₂ xs ∗ listSeg e₂ e₃ ys ⊢ₛ listSeg e₁ e₃ (xs ++ ys)`. -/
theorem listSeg_append (e₁ e₂ e₃ : Expr) (xs ys : List Val) :
    sepConj (listSeg e₁ e₂ xs) (listSeg e₂ e₃ ys) ⊢ₛ listSeg e₁ e₃ (xs ++ ys) :=
  fun s h hsep => listSegVal_append (e₁.eval s) (e₂.eval s) (e₃.eval s) xs ys s h hsep

/-- Splitting law on raw `listSegVal`:
`listSegVal x z (xs ++ ys) ⊢ₛ ∃ y, listSegVal x y xs ∗ listSegVal y z ys`. -/
theorem listSegVal_split (x z : Loc) (xs ys : List Val) :
    listSegVal x z (xs ++ ys) ⊢ₛ
      sExists fun y : Loc => sepConj (listSegVal x y xs) (listSegVal y z ys) := by
  induction xs generalizing x with
  | nil =>
    intro s h hys
    exact ⟨x, empHeap, h, heapDisj_emp_left h, (heapUnion_emp_left h).symm, ⟨rfl, rfl⟩, hys⟩
  | cons v vs ih =>
    rintro s _ ⟨hx0, p, h_v, h_nr, hd_vnr, rfl, hv, ⟨h_n, h_r, hd_nr, rfl, hn, hrest⟩⟩
    rcases ih p s h_r hrest with ⟨y, h_r1, h_r2, hd_r12, rfl, hvs, hys⟩
    have ⟨hd_nr1, hd_nr2⟩ := (heapDisj_union_right_iff h_n h_r1 h_r2).mp hd_nr
    have ⟨hd_vn, hd_vr12⟩ := (heapDisj_union_right_iff h_v h_n (heapUnion h_r1 h_r2)).mp hd_vnr
    have ⟨hd_vr1, hd_vr2⟩ := (heapDisj_union_right_iff h_v h_r1 h_r2).mp hd_vr12
    have hd_v_nr1 : HeapDisj h_v (heapUnion h_n h_r1) :=
      (heapDisj_union_right_iff h_v h_n h_r1).mpr ⟨hd_vn, hd_vr1⟩
    have hd_left_r2 : HeapDisj (heapUnion h_v (heapUnion h_n h_r1)) h_r2 :=
      (heapDisj_union_left_iff h_v (heapUnion h_n h_r1) h_r2).mpr
        ⟨hd_vr2, (heapDisj_union_left_iff h_n h_r1 h_r2).mpr ⟨hd_nr2, hd_r12⟩⟩
    refine ⟨y, heapUnion h_v (heapUnion h_n h_r1), h_r2, hd_left_r2, ?_,
      ⟨hx0, p, h_v, heapUnion h_n h_r1, hd_v_nr1, rfl, hv, ⟨h_n, h_r1, hd_nr1, rfl, hn, hvs⟩⟩, hys⟩
    rw [heapUnion_assoc, heapUnion_assoc]

/-- Splitting law for expression-indexed `listSeg`. -/
theorem listSeg_split (e₁ e₃ : Expr) (xs ys : List Val) :
    listSeg e₁ e₃ (xs ++ ys) ⊢ₛ
      sExists fun y : Loc => sepConj (listSeg e₁ (.const y) xs) (listSeg (.const y) e₃ ys) :=
  fun s h hseg => listSegVal_split (e₁.eval s) (e₃.eval s) xs ys s h hseg

/-- A nonempty `listSegVal` allocates its head cell `(x ↦ v)` and next-pointer cell `(x + 1)`. -/
theorem listSegVal_head_allocated {x y : Loc} {v : Val} {vs : List Val} {s : Store} {h : Heap}
    (hseg : listSegVal x y (v :: vs) s h) :
    h.val x = some v ∧ ∃ p : Loc, h.val (x + 1) = some p := by
  rcases hseg with ⟨_, p, h_v, h_nr, hd_vnr, rfl, rfl, ⟨h_n, h_r, _, rfl, rfl, _⟩⟩
  refine ⟨heapUnion_val_of_left (singletonHeap_val_self x v), p, ?_⟩
  exact heapUnion_val_of_right hd_vnr (heapUnion_val_of_left (singletonHeap_val_self (x + 1) p))

/-- **Non-Aliasing of Disjoint Singly-Linked Lists:**
Separating conjunction of two nonempty lists `sll e₁ (v :: vs) ∗ sll e₂ (w :: ws)`
guarantees both distinct head addresses (`e₁ ≠ e₂`) and disjoint subheaps. -/
theorem sll_sepConj_non_aliasing (e₁ e₂ : Expr) (v w : Val) (vs ws : List Val) :
    sepConj (sll e₁ (v :: vs)) (sll e₂ (w :: ws)) ⊢ₛ
      sPure (fun s => e₁.eval s ≠ e₂.eval s ∧ e₁.eval s ≠ e₂.eval s + 1 ∧ e₁.eval s + 1 ≠ e₂.eval s) := by
  rintro s _ ⟨h₁, h₂, hd, _, hs1, hs2⟩
  rcases listSegVal_head_allocated hs1 with ⟨hv1, p₁, hn1⟩
  rcases listSegVal_head_allocated hs2 with ⟨hv2, p₂, hn2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    rw [heq] at hv1
    exact heapDisj_not_both_some hd hv1 hv2
  · intro heq
    rw [heq] at hv1
    exact heapDisj_not_both_some hd hv1 hn2
  · intro heq
    rw [heq] at hn1
    exact heapDisj_not_both_some hd hn1 hv2

/-- **Precision of `sll`:** inside any ambient heap `H`, a null-terminated list `sll e xs`
uniquely determines its exact subheap. -/
theorem isPrecise_listSegVal_zero (x : Loc) (xs : List Val) :
    IsPrecise (listSegVal x 0 xs) := by
  induction xs generalizing x with
  | nil =>
    rintro s _ _ _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    rfl
  | cons v vs ih =>
    rintro s H h₁ h₂ hs₁ hs₂
      ⟨_, p₁, h_v₁, h_nr₁, hd_vnr₁, rfl, rfl, ⟨h_n₁, h_r₁, hd_nr₁, rfl, rfl, hr₁⟩⟩
      ⟨_, p₂, h_v₂, h_nr₂, hd_vnr₂, rfl, rfl, ⟨h_n₂, h_r₂, hd_nr₂, rfl, rfl, hr₂⟩⟩
    have hp1 : H.val (x + 1) = some p₁ :=
      hs₁ (x + 1) p₁ (heapUnion_val_of_right hd_vnr₁ (heapUnion_val_of_left (singletonHeap_val_self _ _)))
    have hp2 : H.val (x + 1) = some p₂ :=
      hs₂ (x + 1) p₂ (heapUnion_val_of_right hd_vnr₂ (heapUnion_val_of_left (singletonHeap_val_self _ _)))
    rw [hp1] at hp2
    cases hp2
    have hsub1 : HeapSub h_r₁ H :=
      heapSub_trans (heapSub_union_right hd_nr₁) (heapSub_trans (heapSub_union_right hd_vnr₁) hs₁)
    have hsub2 : HeapSub h_r₂ H :=
      heapSub_trans (heapSub_union_right hd_nr₂) (heapSub_trans (heapSub_union_right hd_vnr₂) hs₂)
    have heq_r : h_r₁ = h_r₂ := ih p₁ s H h_r₁ h_r₂ hsub1 hsub2 hr₁ hr₂
    rw [heq_r]

/-- Every `sll e xs` assertion is precise. -/
theorem isPrecise_sll (e : Expr) (xs : List Val) : IsPrecise (sll e xs) :=
  fun s H h₁ h₂ hs₁ hs₂ h1 h2 => isPrecise_listSegVal_zero (e.eval s) xs s H h₁ h₂ hs₁ hs₂ h1 h2

/-! ## Section 2: Flagship Theorem 3 — In-Place `reverseList` Verification -/

/-- Variable `i` (head of the remaining input suffix) in `reverseList`. -/
def varI : Var := 0

/-- Variable `j` (head of the accumulated reversed prefix) in `reverseList`. -/
def varJ : Var := 1

/-- Variable `k` (temporary next-pointer register) in `reverseList`. -/
def varK : Var := 2

/-- Variable `r` (pointer to an untouched disjoint framed list). -/
def varR : Var := 3

/-- Loop guard `i ≠ 0` of Reynolds's in-place list reversal. -/
def revGuard : BExpr := .not (.eq (.var varI) (.const 0))

/-- Loop body of Reynolds's in-place list reversal:
`k := [i + 1]; [i + 1] := j; j := i; i := k`. -/
def reverseListBody : HeapCmd :=
  .seq (.lookup varK (.add (.var varI) (.const 1)))
    (.seq (.mutate (.add (.var varI) (.const 1)) (.var varJ))
      (.seq (.assign varJ (.var varI))
            (.assign varI (.var varK))))

/-- While loop of `reverseList`. -/
def reverseListLoop : HeapCmd :=
  .whileLoop revGuard reverseListBody

/-- **Reynolds's Canonical In-Place List Reversal Program (`reverseList`):**
`j := 0; while i ≠ 0 do k := [i + 1]; [i + 1] := j; j := i; i := k od`. -/
def reverseList : HeapCmd :=
  .seq (.assign varJ (.const 0)) reverseListLoop

/-- Loop invariant for `reverseList`:
`∃ ys zs, (sll i ys ∗ sll j zs) ∧ ⌜ys.reverse ++ zs = xs.reverse⌝`. -/
def revInv (xs : List Val) : SAssn :=
  sExists fun ys : List Val =>
    sExists fun zs : List Val =>
      sAnd (sepConj (sll (.var varI) ys) (sll (.var varJ) zs))
           (sPureProp (ys.reverse ++ zs = xs.reverse))

private theorem revGuard_eval_true_iff (s : Store) :
    revGuard.eval s = true ↔ s varI ≠ 0 := by
  by_cases h : s varI = 0 <;> simp [revGuard, BExpr.eval, h]

private theorem revGuard_eval_false_iff (s : Store) :
    revGuard.eval s = false ↔ s varI = 0 := by
  by_cases h : s varI = 0 <;> simp [revGuard, BExpr.eval, h]

private theorem reverseListBody_spec_step (xs : List Val) (v : Val) (vs zs : List Val) (p : Loc)
    (hrev : (v :: vs).reverse ++ zs = xs.reverse) :
    SepHoare
      (sepConj (sPtsTo (.add (.var varI) (.const 1)) (.const p))
        (sAnd (sPure (fun s => s varI ≠ 0))
          (sepConj (sPtsTo (.var varI) (.const v))
            (sepConj (sll (.const p) vs) (sll (.var varJ) zs)))))
      reverseListBody
      (revInv xs) := by
  let Frame1 : SAssn :=
    sAnd (sPure (fun s => s varI ≠ 0))
      (sepConj (sPtsTo (.var varI) (.const v))
        (sepConj (sll (.const p) vs) (sll (.var varJ) zs)))
  have hK_not_i1 : ¬ (Expr.add (.var varI) (.const 1)).FreeIn varK := by
    simp [Expr.FreeIn, varK, varI]
  have hFrame1_disj : AssnDisjModVars (.lookup varK (.add (.var varI) (.const 1))) Frame1 := by
    intro y hy
    simp only [modVars, List.mem_singleton] at hy
    subst y
    refine assnIndep_and ?_ (assnIndep_sepConj ?_ (assnIndep_sepConj ?_ ?_))
    · intro s h w; simp [sPure, updateStore, varI, varK]
    · exact assnIndep_ptsTo (by simp [Expr.FreeIn, varI, varK]) (by simp [Expr.FreeIn])
    · exact assnIndep_sll (by simp [Expr.FreeIn])
    · exact assnIndep_sll (by simp [Expr.FreeIn, varJ, varK])
  -- Step 1: `k := [i + 1]`
  have hStep1 :
      SepHoare
        (sepConj (sPtsTo (.add (.var varI) (.const 1)) (.const p)) Frame1)
        (.lookup varK (.add (.var varI) (.const 1)))
        (sepConj (sPtsToAny (.add (.var varI) (.const 1)))
          (sAnd (sPure (fun s => s varK = p)) Frame1)) := by
    refine SepHoare.conseq (entails_refl _)
      (SepHoare.frame (sepHoare_lookup_local (v := p) hK_not_i1) hFrame1_disj) ?_
    rintro s _ ⟨h₁, h₂, hd, rfl, ⟨hpts, hsk⟩, hf1⟩
    exact ⟨h₁, h₂, hd, rfl, ⟨p, hpts⟩, ⟨hsk, hf1⟩⟩
  -- Step 2: `[i + 1] := j`
  let Frame2 : SAssn := sAnd (sPure (fun s => s varK = p)) Frame1
  have hStep2 :
      SepHoare
        (sepConj (sPtsToAny (.add (.var varI) (.const 1))) Frame2)
        (.mutate (.add (.var varI) (.const 1)) (.var varJ))
        (sepConj (sll (.var varK) vs) (sll (.var varI) (v :: zs))) := by
    refine SepHoare.conseq (entails_refl _)
      (SepHoare.frame (SepHoare.mutate (.add (.var varI) (.const 1)) (.var varJ))
        (assnDisjModVars_of_nil rfl Frame2)) ?_
    rintro s _ ⟨h_next, h_f2, hd_nf2, rfl, hpts_next, ⟨hsk, hi0, h_v, h_rest, hd_vr, rfl, hpts_v,
      ⟨h_vs, h_zs, hd_vz, rfl, hsll_vs, hsll_zs⟩⟩⟩
    dsimp only [sPure] at hsk hi0
    have ⟨hd_nv, hd_n_vz⟩ := (heapDisj_union_right_iff h_next h_v (heapUnion h_vs h_zs)).mp hd_nf2
    have ⟨hd_nvs, hd_nzs⟩ := (heapDisj_union_right_iff h_next h_vs h_zs).mp hd_n_vz
    have ⟨hd_v_vs, hd_v_zs⟩ := (heapDisj_union_right_iff h_v h_vs h_zs).mp hd_vr
    have hd_n_zs : HeapDisj h_next h_zs := hd_nzs
    have hd_v_nzs : HeapDisj h_v (heapUnion h_next h_zs) :=
      (heapDisj_union_right_iff h_v h_next h_zs).mpr ⟨heapDisj_symm hd_nv, hd_v_zs⟩
    have hd_vs_node : HeapDisj h_vs (heapUnion h_v (heapUnion h_next h_zs)) :=
      (heapDisj_union_right_iff h_vs h_v (heapUnion h_next h_zs)).mpr
        ⟨heapDisj_symm hd_v_vs,
         (heapDisj_union_right_iff h_vs h_next h_zs).mpr ⟨heapDisj_symm hd_nvs, hd_vz⟩⟩
    have hheap :
        heapUnion h_next (heapUnion h_v (heapUnion h_vs h_zs)) =
          heapUnion h_vs (heapUnion h_v (heapUnion h_next h_zs)) := by
      have h1 : heapUnion h_next (heapUnion h_v (heapUnion h_vs h_zs)) =
          heapUnion (heapUnion h_next h_v) (heapUnion h_vs h_zs) := (heapUnion_assoc _ _ _).symm
      rw [h1, heapUnion_comm hd_nv, heapUnion_assoc]
      have hd_n_vs : HeapDisj h_next h_vs := hd_nvs
      have h2 : heapUnion h_next (heapUnion h_vs h_zs) =
          heapUnion h_vs (heapUnion h_next h_zs) := by
        rw [← heapUnion_assoc, heapUnion_comm hd_n_vs, heapUnion_assoc]
      rw [h2, ← heapUnion_assoc, heapUnion_comm hd_v_vs, heapUnion_assoc]
    refine ⟨h_vs, heapUnion h_v (heapUnion h_next h_zs), hd_vs_node, hheap, ?_, ?_⟩
    · unfold sll listSeg at hsll_vs ⊢
      simp only [Expr.eval_var, Expr.eval_const] at hsll_vs ⊢
      rw [hsk]
      exact hsll_vs
    · refine ⟨hi0, s varJ, h_v, heapUnion h_next h_zs, hd_v_nzs, rfl, ?_,
        ⟨h_next, h_zs, hd_n_zs, rfl, ?_, hsll_zs⟩⟩
      · simpa [sPtsTo] using hpts_v
      · simpa [sPtsTo] using hpts_next
  -- Step 3: `j := i`
  have hStep3 :
      SepHoare
        (sepConj (sll (.var varK) vs) (sll (.var varI) (v :: zs)))
        (.assign varJ (.var varI))
        (sepConj (sll (.var varK) vs) (sll (.var varJ) (v :: zs))) := by
    refine SepHoare.conseq ?_ (SepHoare.assign varJ (.var varI)
      (sepConj (sll (.var varK) vs) (sll (.var varJ) (v :: zs)))) (entails_refl _)
    rintro s h ⟨h₁, h₂, hd, rfl, hk, hi⟩
    refine ⟨h₁, h₂, hd, rfl, ?_, ?_⟩
    · exact (assnIndep_sll (by simp [Expr.FreeIn, varK, varJ]) s h₁ (s varI)).mpr hk
    · unfold sll listSeg at hi ⊢
      simp only [Expr.eval_var, Expr.eval_const, updateStore_self] at hi ⊢
      exact (assnIndep_listSegVal (s varI) 0 (v :: zs) varJ s h₂ (s varI)).mpr hi
  -- Step 4: `i := k`
  have hStep4 :
      SepHoare
        (sepConj (sll (.var varK) vs) (sll (.var varJ) (v :: zs)))
        (.assign varI (.var varK))
        (revInv xs) := by
    refine SepHoare.conseq ?_ (SepHoare.assign varI (.var varK) (revInv xs)) (entails_refl _)
    rintro s h ⟨h₁, h₂, hd, rfl, hk, hj⟩
    have hrev' : vs.reverse ++ (v :: zs) = xs.reverse := by
      simpa [List.reverse_cons, List.append_assoc] using hrev
    refine ⟨vs, v :: zs, ⟨h₁, h₂, hd, rfl, ?_, ?_⟩, hrev'⟩
    · unfold sll listSeg at hk ⊢
      simp only [Expr.eval_var, Expr.eval_const, updateStore_self] at hk ⊢
      exact (assnIndep_listSegVal (s varK) 0 vs varI s h₁ (s varK)).mpr hk
    · exact (assnIndep_sll (by simp [Expr.FreeIn, varJ, varI]) s h₂ (s varK)).mpr hj
  exact SepHoare.seq hStep1 (SepHoare.seq hStep2 (SepHoare.seq hStep3 hStep4))

/-- Loop-body invariance proof for `reverseListLoop`. -/
theorem reverseListBody_invariant (xs : List Val) :
    SepHoare
      (sAnd (revInv xs) (sPure (fun s => revGuard.eval s = true)))
      reverseListBody
      (revInv xs) := by
  refine SepHoare.conseq
    (P := sExists fun t : (Val × List Val × List Val × Loc) =>
      sAnd (sPureProp ((t.1 :: t.2.1).reverse ++ t.2.2.1 = xs.reverse))
        (sepConj (sPtsTo (.add (.var varI) (.const 1)) (.const t.2.2.2))
          (sAnd (sPure (fun s => s varI ≠ 0))
            (sepConj (sPtsTo (.var varI) (.const t.1))
              (sepConj (sll (.const t.2.2.2) t.2.1) (sll (.var varJ) t.2.2.1))))))
    ?_ ?_ (entails_refl _)
  · rintro s h ⟨⟨ys, zs, ⟨h_i, h_j, hd_ij, rfl, hsll_i, hsll_j⟩, hrev⟩, hguard⟩
    have hi0 : s varI ≠ 0 := (revGuard_eval_true_iff s).mp hguard
    rcases sll_nonzero_cons (e := .var varI) hi0 hsll_i with ⟨v, vs, rfl⟩
    rcases hsll_i with ⟨_, p, h_v, h_nr, hd_vnr, rfl, hv, ⟨h_n, h_r, hd_nr, rfl, hn, hr⟩⟩
    have ⟨hd_vj, hd_nrj⟩ := (heapDisj_union_left_iff h_v (heapUnion h_n h_r) h_j).mp hd_ij
    have ⟨hd_nj, hd_rj⟩ := (heapDisj_union_left_iff h_n h_r h_j).mp hd_nrj
    have ⟨hd_vn, hd_vr⟩ := (heapDisj_union_right_iff h_v h_n h_r).mp hd_vnr
    have hd_v_rj : HeapDisj h_v (heapUnion h_r h_j) :=
      (heapDisj_union_right_iff h_v h_r h_j).mpr ⟨hd_vr, hd_vj⟩
    have hd_n_vrj : HeapDisj h_n (heapUnion h_v (heapUnion h_r h_j)) :=
      (heapDisj_union_right_iff h_n h_v (heapUnion h_r h_j)).mpr
        ⟨heapDisj_symm hd_vn, (heapDisj_union_right_iff h_n h_r h_j).mpr ⟨hd_nr, hd_nj⟩⟩
    have hheap :
        heapUnion (heapUnion h_v (heapUnion h_n h_r)) h_j =
          heapUnion h_n (heapUnion h_v (heapUnion h_r h_j)) := by
      rw [heapUnion_assoc, heapUnion_assoc]
      have h1 : heapUnion h_v (heapUnion h_n (heapUnion h_r h_j)) =
          heapUnion (heapUnion h_v h_n) (heapUnion h_r h_j) := (heapUnion_assoc _ _ _).symm
      rw [h1, heapUnion_comm hd_vn, heapUnion_assoc]
    refine ⟨(v, vs, zs, p), hrev, h_n, heapUnion h_v (heapUnion h_r h_j), hd_n_vrj, hheap, ?_,
      hi0, h_v, heapUnion h_r h_j, hd_v_rj, rfl, ?_, ⟨h_r, h_j, hd_rj, rfl, hr, hsll_j⟩⟩
    · simpa [sPtsTo] using hn
    · simpa [sPtsTo] using hv
  · refine SepHoare.existsElim fun ⟨v, vs, zs, p⟩ => ?_
    refine SepHoare.conseq
      (P := sExists fun _ : PLift ((v :: vs).reverse ++ zs = xs.reverse) =>
        sepConj (sPtsTo (.add (.var varI) (.const 1)) (.const p))
          (sAnd (sPure (fun s => s varI ≠ 0))
            (sepConj (sPtsTo (.var varI) (.const v))
              (sepConj (sll (.const p) vs) (sll (.var varJ) zs)))))
      (fun s h ⟨hrev, hrest⟩ => ⟨⟨hrev⟩, hrest⟩) ?_ (entails_refl _)
    exact SepHoare.existsElim fun ⟨hrev⟩ => reverseListBody_spec_step xs v vs zs p hrev

/-- **Flagship Theorem 3 (Reynolds 2002 In-Place List Reversal Specification):**
`{sll i xs} reverseList {sll j xs.reverse}` is derivable in small-footprint Separation Logic. -/
theorem reynolds02_reverseList_spec (xs : List Val) :
    SepHoare (sll (.var varI) xs) reverseList (sll (.var varJ) xs.reverse) := by
  have hInit : SepHoare (sll (.var varI) xs) (.assign varJ (.const 0)) (revInv xs) := by
    refine SepHoare.conseq ?_ (SepHoare.assign varJ (.const 0) (revInv xs)) (entails_refl _)
    intro s h hi
    refine ⟨xs, [], ⟨h, empHeap, heapDisj_emp_right h, (heapUnion_emp_right h).symm, ?_, ?_⟩,
      by simp [sPureProp]⟩
    · exact (assnIndep_sll (by simp [Expr.FreeIn, varI, varJ]) s h 0).mpr hi
    · exact ⟨rfl, by simp [sPureProp, Expr.eval_var, Expr.eval_const, updateStore_self]⟩
  have hLoop : SepHoare (revInv xs) reverseListLoop (sll (.var varJ) xs.reverse) := by
    refine SepHoare.conseq (entails_refl _)
      (SepHoare.whileLoop (reverseListBody_invariant xs)) ?_
    rintro s _ ⟨⟨ys, zs, ⟨h₁, h₂, _, rfl, hsll_y, hsll_z⟩, hrev⟩, hguard⟩
    have hi0 : s varI = 0 := (revGuard_eval_false_iff s).mp hguard
    rcases (sll_zero_iff (e := .var varI) hi0).mp hsll_y with ⟨rfl, rfl⟩
    rw [heapUnion_emp_left]
    simp only [List.reverse_nil, List.nil_append] at hrev
    rw [← hrev]
    exact hsll_z
  exact SepHoare.seq hInit hLoop

/-- **`reverseList` Framed Composition (Local Reasoning):**
Composing `reverseList` with any disjoint untouched linked list `sll r ws` via the Frame Rule
yields `{sll i xs ∗ sll r ws} reverseList {sll j xs.reverse ∗ sll r ws}`. -/
theorem reynolds02_reverseList_framed (xs ws : List Val) :
    SepHoare
      (sepConj (sll (.var varI) xs) (sll (.var varR) ws))
      reverseList
      (sepConj (sll (.var varJ) xs.reverse) (sll (.var varR) ws)) := by
  have hdisj : AssnDisjModVars reverseList (sll (.var varR) ws) := by
    intro y hy
    have hne : y ≠ varR := by
      simp only [reverseList, reverseListLoop, reverseListBody, modVars,
        List.nil_append, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> decide
    exact assnIndep_sll (by simp [Expr.FreeIn, hne])
  exact SepHoare.frame (reynolds02_reverseList_spec xs) hdisj

/-- Semantic soundness corollary for `reverseList` and its framed composition:
zero memory faults (no null dereferences, no dangling writes) and exact list reversal with
every disjoint frame list preserved verbatim. -/
theorem reynolds02_reverseList_sound (xs ws : List Val) :
    SepValid (sll (.var varI) xs) reverseList (sll (.var varJ) xs.reverse) ∧
    SepValid
      (sepConj (sll (.var varI) xs) (sll (.var varR) ws))
      reverseList
      (sepConj (sll (.var varJ) xs.reverse) (sll (.var varR) ws)) :=
  ⟨reynolds02_sepHoare_sound (reynolds02_reverseList_spec xs),
   reynolds02_sepHoare_sound (reynolds02_reverseList_framed xs ws)⟩

/-! ## Section 3: Sharpness & Counterexamples (Modvar Necessity & Aliasing Separation) -/

/-- Hypothetical Separation Logic proof system obtained by dropping the modified-variable
side condition `AssnDisjModVars c R` from the Frame Rule. -/
inductive SepHoareUnchecked : SAssn → HeapCmd → SAssn → Prop where
  | of_sepHoare {P Q : SAssn} {c : HeapCmd} (h : SepHoare P c Q) :
      SepHoareUnchecked P c Q
  | conseq {P' P Q Q' : SAssn} {c : HeapCmd}
      (hpre : P' ⊢ₛ P) (hc : SepHoareUnchecked P c Q) (hpost : Q ⊢ₛ Q') :
      SepHoareUnchecked P' c Q'
  | frame_unchecked {P Q R : SAssn} {c : HeapCmd} (hc : SepHoareUnchecked P c Q) :
      SepHoareUnchecked (sepConj P R) c (sepConj Q R)

/-- **Frame-Rule Side-Condition Necessity:**
Omitting `modVars c ∩ fv R = ∅` makes the Frame Rule unsound: `SepHoareUnchecked` derives
`{emp ∧ x = 0} x := 1 {x = 1 ∧ x = 0}` (and hence `{emp ∧ x = 0} x := 1 {False}`), whose
semantic validity is refutable on `(fun _ => 0, empHeap)`. -/
theorem frame_rule_unsound_without_modvar_check :
    let P_init : SAssn := sAnd sEmp (sPure (fun s => s 0 = 0))
    let Q_bad : SAssn := sAnd (sPure (fun s => s 0 = 1)) (sPure (fun s => s 0 = 0))
    SepHoareUnchecked P_init (.assign 0 (.const 1)) Q_bad ∧
    ¬ SepValid P_init (.assign 0 (.const 1)) Q_bad ∧
    (∃ P c Q, SepHoareUnchecked P c Q ∧ ¬ SepValid P c Q) := by
  intro P_init Q_bad
  have hBase : SepHoare sEmp (.assign 0 (.const 1)) (sAnd sEmp (sPure (fun s => s 0 = 1))) := by
    refine SepHoare.conseq ?_ (SepHoare.assign 0 (.const 1) (sAnd sEmp (sPure (fun s => s 0 = 1))))
      (entails_refl _)
    intro s h hemp
    exact ⟨hemp, by simp [sPure, updateStore]⟩
  have hUnchecked : SepHoareUnchecked P_init (.assign 0 (.const 1)) Q_bad := by
    refine SepHoareUnchecked.conseq ?_
      (SepHoareUnchecked.frame_unchecked (R := P_init) (SepHoareUnchecked.of_sepHoare hBase)) ?_
    · rintro s h ⟨rfl, h0⟩
      exact ⟨empHeap, empHeap, heapDisj_emp_left empHeap, (heapUnion_emp_left empHeap).symm,
        rfl, ⟨rfl, h0⟩⟩
    · rintro s _ ⟨_, _, _, _, ⟨_, h1⟩, ⟨_, h0⟩⟩
      exact ⟨h1, h0⟩
  have hNotValid : ¬ SepValid P_init (.assign 0 (.const 1)) Q_bad := by
    intro hv
    have hpost := (hv (fun _ => 0) empHeap ⟨rfl, rfl⟩).2
      (updateStore (fun _ => 0) 0 1) empHeap (.assign 0 (.const 1) (fun _ => 0) empHeap)
    rcases hpost with ⟨_, h0⟩
    simp [sPure, updateStore] at h0
  exact ⟨hUnchecked, hNotValid, ⟨P_init, .assign 0 (.const 1), Q_bad, hUnchecked, hNotValid⟩⟩

/-- **Classical vs. Separating Conjunction Aliasing Separation:**
Under classical conjunction (`∧`), `{x ↦ 1 ∧ y ↦ 1} [x] := 2 {y ↦ 1}` fails whenever `x` and
`y` alias (`x = y`), whereas under separating conjunction (`∗`),
`{x ↦ 1 ∗ y ↦ 1} [x] := 2 {x ↦ 2 ∗ y ↦ 1}` is derivable and semantically valid unconditionally. -/
theorem reynolds02_aliasing_separation :
    ¬ SepValid
        (sAnd (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
        (.mutate (.var 0) (.const 2))
        (sPtsTo (.var 1) (.const 1)) ∧
    SepHoare
        (sepConj (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
        (.mutate (.var 0) (.const 2))
        (sepConj (sPtsTo (.var 0) (.const 2)) (sPtsTo (.var 1) (.const 1))) ∧
    SepValid
        (sepConj (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
        (.mutate (.var 0) (.const 2))
        (sepConj (sPtsTo (.var 0) (.const 2)) (sPtsTo (.var 1) (.const 1))) := by
  have hFail :
      ¬ SepValid
          (sAnd (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
          (.mutate (.var 0) (.const 2))
          (sPtsTo (.var 1) (.const 1)) := by
    intro hv
    let s : Store := fun _ => 10
    let h : Heap := singletonHeap 10 1
    have hpre : sAnd (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)) s h := ⟨rfl, rfl⟩
    have hstep : HeapEval (.mutate (.var 0) (.const 2)) s h (.ok s (updateHeap h 10 2)) :=
      .mutate_ok (.var 0) (.const 2) s h 1 (singletonHeap_val_self 10 1)
    have hpost : updateHeap h 10 2 = singletonHeap 10 1 := (hv s h hpre).2 s _ hstep
    have hval : (updateHeap h 10 2).val 10 = (singletonHeap 10 1).val 10 := by rw [hpost]
    simp [updateHeap_val_self, singletonHeap_val_self] at hval
  have hSep :
      SepHoare
        (sepConj (sPtsTo (.var 0) (.const 1)) (sPtsTo (.var 1) (.const 1)))
        (.mutate (.var 0) (.const 2))
        (sepConj (sPtsTo (.var 0) (.const 2)) (sPtsTo (.var 1) (.const 1))) := by
    refine SepHoare.conseq ?_
      (SepHoare.frame (SepHoare.mutate (.var 0) (.const 2))
        (assnDisjModVars_of_nil rfl (sPtsTo (.var 1) (.const 1))))
      (entails_refl _)
    exact sepConj_mono (fun s h hp => ⟨1, hp⟩) (entails_refl _)
  exact ⟨hFail, hSep, reynolds02_sepHoare_sound hSep⟩

/-! ## Section 4: Kernel-Checked Executable Concrete Heap Trace -/

/-- Computable association-list representation of a finite partial heap. -/
abbrev FinHeap : Type := List (Loc × Val)

/-- Lookup address `l` in a computable finite heap `fh`. -/
def finHeapLookup : FinHeap → Loc → Option Val
  | [], _ => none
  | (a, v) :: rest, l => if l = a then some v else finHeapLookup rest l

/-- Update (or insert) `(l, v)` at the front of a computable finite heap. -/
def finHeapUpdate (fh : FinHeap) (l : Loc) (v : Val) : FinHeap :=
  (l, v) :: fh

/-- Remove all bindings for address `l` from a computable finite heap. -/
def finHeapRemove (fh : FinHeap) (l : Loc) : FinHeap :=
  fh.filter (fun p => decide (p.1 ≠ l))

/-- Upper bound strictly above every address stored in `fh` (and at least `1`). -/
def finHeapFreshLoc : FinHeap → Loc
  | [] => 1
  | (a, _) :: rest => max (a + 1) (finHeapFreshLoc rest)

private theorem finHeapLookup_none_of_ge : ∀ (fh : FinHeap) (l : Loc),
    finHeapFreshLoc fh ≤ l → finHeapLookup fh l = none
  | [], _, _ => rfl
  | (a, _) :: rest, l, hle => by
    simp only [finHeapFreshLoc] at hle
    have h1 : a + 1 ≤ l := Nat.le_trans (Nat.le_max_left _ _) hle
    have h2 : finHeapFreshLoc rest ≤ l := Nat.le_trans (Nat.le_max_right _ _) hle
    have hne : l ≠ a := Nat.ne_of_gt h1
    simp [finHeapLookup, hne, finHeapLookup_none_of_ge rest l h2]

private theorem finHeapFreshLoc_ne_zero : ∀ fh : FinHeap, finHeapFreshLoc fh ≠ 0
  | [] => Nat.one_ne_zero
  | (a, _) :: rest => by
    simp only [finHeapFreshLoc]
    have h : 1 ≤ max (a + 1) (finHeapFreshLoc rest) :=
      Nat.le_trans (Nat.succ_le_succ (Nat.zero_le a)) (Nat.le_max_left _ _)
    exact Nat.ne_of_gt h

/-- Convert a computable `FinHeap` into a semantic finite-domain `Heap`. -/
def finHeapToHeap (fh : FinHeap) : Heap where
  val := finHeapLookup fh
  finite := ⟨finHeapFreshLoc fh, finHeapLookup_none_of_ge fh⟩

private theorem finHeapToHeap_update (fh : FinHeap) (l : Loc) (v : Val) :
    finHeapToHeap (finHeapUpdate fh l v) = updateHeap (finHeapToHeap fh) l v := by
  apply Heap.ext; intro a
  by_cases ha : a = l <;> simp [finHeapToHeap, finHeapUpdate, finHeapLookup, updateHeap, ha]

private theorem finHeapLookup_remove (fh : FinHeap) (l a : Loc) :
    finHeapLookup (finHeapRemove fh l) a = if a = l then none else finHeapLookup fh a := by
  induction fh with
  | nil =>
    by_cases ha : a = l <;> simp [finHeapRemove, finHeapLookup, ha]
  | cons p rest ih =>
    rcases p with ⟨b, v⟩
    simp only [finHeapRemove, List.filter_cons]
    by_cases hbl : b = l
    · subst hbl
      simp only [ne_eq, not_true_eq_false, decide_false]
      by_cases hab : a = b
      · subst hab; simpa [finHeapRemove] using ih
      · simpa [finHeapRemove, finHeapLookup, hab] using ih
    · simp only [ne_eq, hbl, not_false_eq_true, decide_true]
      by_cases hab : a = b
      · subst hab
        have hal : a ≠ l := hbl
        simp [finHeapLookup, hal]
      · simpa [finHeapRemove, finHeapLookup, hab] using ih

private theorem finHeapToHeap_remove (fh : FinHeap) (l : Loc) :
    finHeapToHeap (finHeapRemove fh l) = removeHeap (finHeapToHeap fh) l := by
  apply Heap.ext; intro a
  by_cases ha : a = l <;> simp [finHeapToHeap, finHeapLookup_remove, removeHeap, ha]

/-- Computable fuel-bounded operational interpreter over `FinHeap`. -/
def evalFinFuel : Nat → HeapCmd → Store → FinHeap → Option (Store × FinHeap)
  | 0, _, _, _ => none
  | fuel + 1, c, s, fh =>
    match c with
    | .skip => some (s, fh)
    | .assign x e => some (updateStore s x (e.eval s), fh)
    | .lookup x e =>
      match finHeapLookup fh (e.eval s) with
      | some v => some (updateStore s x v, fh)
      | none => none
    | .mutate e₁ e₂ =>
      match finHeapLookup fh (e₁.eval s) with
      | some _ => some (s, finHeapUpdate fh (e₁.eval s) (e₂.eval s))
      | none => none
    | .alloc x e =>
      let l := finHeapFreshLoc fh
      some (updateStore s x l, finHeapUpdate fh l (e.eval s))
    | .allocCons x e₁ e₂ =>
      let l := finHeapFreshLoc fh
      some (updateStore s x l,
            finHeapUpdate (finHeapUpdate fh l (e₁.eval s)) (l + 1) (e₂.eval s))
    | .dispose e =>
      match finHeapLookup fh (e.eval s) with
      | some _ => some (s, finHeapRemove fh (e.eval s))
      | none => none
    | .seq c₁ c₂ =>
      match evalFinFuel fuel c₁ s fh with
      | some (s₁, fh₁) => evalFinFuel fuel c₂ s₁ fh₁
      | none => none
    | .ite b c₁ c₂ =>
      if b.eval s then evalFinFuel fuel c₁ s fh else evalFinFuel fuel c₂ s fh
    | .whileLoop b body =>
      if b.eval s then
        match evalFinFuel fuel body s fh with
        | some (s₁, fh₁) => evalFinFuel fuel (.whileLoop b body) s₁ fh₁
        | none => none
      else
        some (s, fh)

/-- **Soundness of the Computable Interpreter:** every terminating `evalFinFuel` run yields a
genuine `HeapEval` derivation on the corresponding semantic `Heap`. -/
theorem evalFinFuel_sound :
    ∀ (fuel : Nat) (c : HeapCmd) (s s' : Store) (fh fh' : FinHeap),
      evalFinFuel fuel c s fh = some (s', fh') →
      HeapEval c s (finHeapToHeap fh) (.ok s' (finHeapToHeap fh'))
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, c, s, s', fh, fh', h => by
    cases c with
    | skip =>
      simp only [evalFinFuel, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .skip s (finHeapToHeap fh)
    | assign x e =>
      simp only [evalFinFuel, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact .assign x e s (finHeapToHeap fh)
    | lookup x e =>
      simp only [evalFinFuel] at h
      cases hlu : finHeapLookup fh (e.eval s) with
      | none => simp [hlu] at h
      | some v =>
        simp only [hlu, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .lookup_ok x e s (finHeapToHeap fh) v hlu
    | mutate e₁ e₂ =>
      simp only [evalFinFuel] at h
      cases hlu : finHeapLookup fh (e₁.eval s) with
      | none => simp [hlu] at h
      | some v =>
        simp only [hlu, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [finHeapToHeap_update]
        exact .mutate_ok e₁ e₂ s (finHeapToHeap fh) v hlu
    | alloc x e =>
      simp only [evalFinFuel, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [finHeapToHeap_update]
      exact .alloc_ok x e s (finHeapToHeap fh) (finHeapFreshLoc fh)
        (finHeapFreshLoc_ne_zero fh)
        (finHeapLookup_none_of_ge fh (finHeapFreshLoc fh) (Nat.le_refl _))
    | allocCons x e₁ e₂ =>
      simp only [evalFinFuel, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [finHeapToHeap_update, finHeapToHeap_update]
      exact .allocCons_ok x e₁ e₂ s (finHeapToHeap fh) (finHeapFreshLoc fh)
        (finHeapFreshLoc_ne_zero fh)
        (finHeapLookup_none_of_ge fh (finHeapFreshLoc fh) (Nat.le_refl _))
        (finHeapLookup_none_of_ge fh (finHeapFreshLoc fh + 1) (Nat.le_succ _))
    | dispose e =>
      simp only [evalFinFuel] at h
      cases hlu : finHeapLookup fh (e.eval s) with
      | none => simp [hlu] at h
      | some v =>
        simp only [hlu, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [finHeapToHeap_remove]
        exact .dispose_ok e s (finHeapToHeap fh) v hlu
    | seq c₁ c₂ =>
      simp only [evalFinFuel] at h
      cases h1 : evalFinFuel fuel c₁ s fh with
      | none => simp [h1] at h
      | some res =>
        rcases res with ⟨s₁, fh₁⟩
        simp only [h1] at h
        exact .seq_ok c₁ c₂ s s₁ (finHeapToHeap fh) (finHeapToHeap fh₁)
          (.ok s' (finHeapToHeap fh'))
          (evalFinFuel_sound fuel c₁ s s₁ fh fh₁ h1)
          (evalFinFuel_sound fuel c₂ s₁ s' fh₁ fh' h)
    | ite b c₁ c₂ =>
      simp only [evalFinFuel] at h
      cases hb : b.eval s with
      | true =>
        simp only [hb, ↓reduceIte] at h
        exact .ite_true b c₁ c₂ s (finHeapToHeap fh) (.ok s' (finHeapToHeap fh')) hb
          (evalFinFuel_sound fuel c₁ s s' fh fh' h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        exact .ite_false b c₁ c₂ s (finHeapToHeap fh) (.ok s' (finHeapToHeap fh')) hb
          (evalFinFuel_sound fuel c₂ s s' fh fh' h)
    | whileLoop b body =>
      simp only [evalFinFuel] at h
      cases hb : b.eval s with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .while_false b body s (finHeapToHeap fh) hb
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases h1 : evalFinFuel fuel body s fh with
        | none => simp [h1] at h
        | some res =>
          rcases res with ⟨s₁, fh₁⟩
          simp only [h1] at h
          exact .while_true_ok b body s s₁ (finHeapToHeap fh) (finHeapToHeap fh₁)
            (.ok s' (finHeapToHeap fh')) hb
            (evalFinFuel_sound fuel body s s₁ fh fh₁ h1)
            (evalFinFuel_sound fuel (.whileLoop b body) s₁ s' fh₁ fh' h)

/-- Initial store for the 3-element reversal witness (`i = 10`, `j = 0`, `k = 0`, `r = 50`). -/
def demoInitStore : Store :=
  fun x => if x = varI then 10 else if x = varR then 50 else 0

/-- Initial concrete finite heap encoding `[10, 20, 30]` at nodes `10 → 20 → 30 → 0`
together with an untouched disjoint frame cell `50 ↦ 999`. -/
def demoInitHeap : FinHeap :=
  [(10, 10), (11, 20), (20, 20), (21, 30), (30, 30), (31, 0), (50, 999)]

/-- Observable summary extracted after running `reverseList` on `(demoInitStore, demoInitHeap)`:
returns `(i, j, r, [30], [31], [20], [21], [10], [11], [50])`. -/
def demoReverseSummary : Option (Val × Val × Val × List (Option Val)) :=
  match evalFinFuel 20 reverseList demoInitStore demoInitHeap with
  | none => none
  | some (s', fh') =>
    some (s' varI, s' varJ, s' varR,
      [finHeapLookup fh' 30, finHeapLookup fh' 31,
       finHeapLookup fh' 20, finHeapLookup fh' 21,
       finHeapLookup fh' 10, finHeapLookup fh' 11,
       finHeapLookup fh' 50])

/-- **Kernel-Verified Concrete Execution Trace (`decide` / `rfl`):**
Running `reverseList` on `[10, 20, 30]` (nodes `10 → 20 → 30 → 0`) plus disjoint frame cell
`50 ↦ 999` reverses all next-pointers in place to `30 → 20 → 10 → 0` (`j = 30`, `i = 0`),
leaves `r = 50` and `50 ↦ 999` untouched, and yields a genuine `HeapEval` derivation. -/
theorem reynolds02_reverseList_concrete_trace :
    demoReverseSummary =
      some (0, 30, 50,
        [some 30, some 20, some 20, some 10, some 10, some 0, some 999]) ∧
    ∃ s' fh',
      evalFinFuel 20 reverseList demoInitStore demoInitHeap = some (s', fh') ∧
      HeapEval reverseList demoInitStore (finHeapToHeap demoInitHeap)
        (.ok s' (finHeapToHeap fh')) ∧
      s' varI = 0 ∧ s' varJ = 30 ∧ s' varR = 50 ∧
      (finHeapToHeap fh').val 30 = some 30 ∧
      (finHeapToHeap fh').val 31 = some 20 ∧
      (finHeapToHeap fh').val 20 = some 20 ∧
      (finHeapToHeap fh').val 21 = some 10 ∧
      (finHeapToHeap fh').val 10 = some 10 ∧
      (finHeapToHeap fh').val 11 = some 0 ∧
      (finHeapToHeap fh').val 50 = some 999 := by
  have hsum : demoReverseSummary =
      some (0, 30, 50,
        [some 30, some 20, some 20, some 10, some 10, some 0, some 999]) := by
    decide
  refine ⟨hsum, ?_⟩
  cases hrun : evalFinFuel 20 reverseList demoInitStore demoInitHeap with
  | none =>
    simp [demoReverseSummary, hrun] at hsum
  | some res =>
    rcases res with ⟨s', fh'⟩
    simp only [demoReverseSummary, hrun, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
      and_true] at hsum
    rcases hsum with ⟨hi, hj, hr, h30, h31, h20, h21, h10, h11, h50⟩
    exact ⟨s', fh', rfl, evalFinFuel_sound 20 reverseList demoInitStore s' demoInitHeap fh' hrun,
      hi, hj, hr, h30, h31, h20, h21, h10, h11, h50⟩

end PNP.Reynolds02ListReversalAndAliasingTheorem
