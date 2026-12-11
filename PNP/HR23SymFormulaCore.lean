/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# He–Rossman (2023) Formula Core: Symmetric `TC`/`AC` Formulas, Stabilizers, and Upper Bounds

This module formalizes the foundational formula models, group-action stabilizer theory, and
`S_n^{k-1}`-invariant divide-and-conquer upper bounds of William He and Benjamin Rossman,
*Symmetric Formulas for Products of Permutations* (ITCS 2023, LIPIcs vol. 251, pp. 68:1–68:23,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.68`; full version arXiv:2211.15520,
`https://doi.org/10.48550/arXiv.2211.15520`):

1. **Strictly Positive Unordered Formula Quotients (`Section 1`):**
   - Defines strictly positive `RawSymFormula Op m` with `List` children and quotients by unordered
     labeled rooted-tree isomorphism (`SymFormula Op m`), instantiating both `TCFormula m`
     (`Op = Unit`, majority gates) and `ACFormula m` (`Op = ACGate`, `and`/`or` gates).
   - Proves injectivity of the multiset gate constructor (`SymFormula.gate_inj`), De Morgan
     negation (`SymFormula.neg`), and leaf-size/depth/symmetry-preserving simulation of `AC`
     formulas by `TC` formulas (`SymFormula.toTCFormula`).
2. **Permutation Actions, Stabilizers, & `Word_{G, k}` (`Section 2`):**
   - Defines the left `Equiv.Perm (Fin m)` action on inputs and formulas, syntactic stabilizers
     `formulaStab Q Φ`, semantic stabilizers `funcStab Q Ω f`, coordinate stabilizers
     `coordStab Q i`, the permutation word problem `Word_{G, k}` (`wordFn`), and its shifted-
     diagonal invariance group `G^{k-1}`.
3. **Matching `S_n^{k-1}`-Invariant Upper Bounds (`Section 3`):**
   - Proves `Lemma 7` (`hr23_lemma7_upper_bound`) via mutually recursive equivariant `Σ_{d+1}`
     and `Π_{d+1}` divide-and-conquer formulas of exact leaf size `k * n^{d(k^{1/d} - 1)}`.
   - Proves `Corollary 8` (`hr23_corollary8_upper_bound`, `hr23_corollary8_log_depth`) for
     arbitrary `k, d ≥ 1` via identity-matrix padding.

The subgroup-lattice complexity game `β_{Q, Ω, d}`, `Lemma 10`, and repaired integer-`m` `Lemma 11`
are formalized in `PNP.HR23ComplexityGameCore`.
-/

set_option autoImplicit false

namespace PNP.HR23SymFormulaCore

/-! ## Section 1: Strictly Positive Unordered `TC` and `AC` Formula Quotients -/

/-- Unbounded fan-in gate kind for `AC` formulas (`and` or `or`). -/
inductive ACGate : Type where
  | and : ACGate
  | or : ACGate
  deriving DecidableEq

/-- Dualizes an `ACGate` (`and ↔ or`) for De Morgan negation. -/
def ACGate.dual : ACGate → ACGate
  | .and => .or
  | .or => .and

/-- `ACGate.dual` is an involution. -/
@[simp] theorem ACGate.dual_dual (op : ACGate) : op.dual.dual = op := by
  cases op <;> rfl

/-- Strictly positive raw ordered tree representation of an `m`-variable formula with gate labels
in `Op` and `List` children (avoiding nested recursion through `Multiset`/`Quot`). -/
inductive RawSymFormula (Op : Type) (m : Nat) : Type where
  | const (b : Bool) : RawSymFormula Op m
  | lit (i : Fin m) (pol : Bool) : RawSymFormula Op m
  | gate (op : Op) (children : List (RawSymFormula Op m)) : RawSymFormula Op m

/-- Raw `TC` formula (`Op = Unit`, majority gates). -/
abbrev RawTCFormula (m : Nat) : Type := RawSymFormula Unit m

/-- Raw `AC` formula (`Op = ACGate`, `and`/`or` gates). -/
abbrev RawACFormula (m : Nat) : Type := RawSymFormula ACGate m

/-- Gate semantics for `TC` majority gates: outputs `true` iff strictly more than half of the
child outputs are `true`. -/
def tcGateEval : Unit → List Bool → Bool
  | (), bs => decide (bs.length < 2 * bs.count true)

/-- Gate semantics for `AC` `and`/`or` gates. -/
def acGateEval : ACGate → List Bool → Bool
  | .and, bs => bs.all id
  | .or, bs => bs.any id

/-- Evaluates a `RawSymFormula` under a gate semantics `opEval : Op → List Bool → Bool`. -/
@[simp] def RawSymFormula.eval {Op : Type} {m : Nat} (opEval : Op → List Bool → Bool) :
    RawSymFormula Op m → (Fin m → Bool) → Bool
  | .const b, _ => b
  | .lit i pol, x => if pol then x i else !(x i)
  | .gate op cs, x => opEval op (cs.map (fun c => eval opEval c x))

/-- Leaf size of a `RawSymFormula` (number of literal leaves; constants contribute `0`). -/
@[simp] def RawSymFormula.leafSize {Op : Type} {m : Nat} : RawSymFormula Op m → Nat
  | .const _ => 0
  | .lit _ _ => 1
  | .gate _ cs => (cs.map leafSize).sum

/-- Gate depth of a `RawSymFormula` (maximum number of gates on any root-to-leaf path). -/
@[simp] def RawSymFormula.depth {Op : Type} {m : Nat} : RawSymFormula Op m → Nat
  | .const _ => 0
  | .lit _ _ => 0
  | .gate _ cs => 1 + (cs.map depth).foldr max 0

/-- Relabels input literal indices in a `RawSymFormula` by `π : Equiv.Perm (Fin m)`. -/
@[simp] def RawSymFormula.relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m)) :
    RawSymFormula Op m → RawSymFormula Op m
  | .const b => .const b
  | .lit i pol => .lit (π i) pol
  | .gate op cs => .gate op (cs.map (relab π))

/-- Substitutes every literal `(i, pol)` in a `RawSymFormula` via `f`. -/
@[simp] def RawSymFormula.substLit {Op : Type} {m m' : Nat}
    (f : Fin m → Bool → RawSymFormula Op m') :
    RawSymFormula Op m → RawSymFormula Op m'
  | .const b => .const b
  | .lit i pol => f i pol
  | .gate op cs => .gate op (cs.map (substLit f))

/-- Unordered labeled rooted-tree isomorphism on `RawSymFormula Op m` (bijection `e` carried as a
direct constructor argument to stay strictly positive without nested `Exists`). -/
inductive RawSymFormula.TreeIso {Op : Type} {m : Nat} :
    RawSymFormula Op m → RawSymFormula Op m → Prop where
  | const (b : Bool) : TreeIso (.const b) (.const b)
  | lit (i : Fin m) (pol : Bool) : TreeIso (.lit i pol) (.lit i pol)
  | gate (op : Op) {cs₁ cs₂ : List (RawSymFormula Op m)}
      (e : Fin cs₁.length ≃ Fin cs₂.length)
      (h : ∀ idx : Fin cs₁.length, TreeIso (cs₁[idx]) (cs₂[e idx])) :
      TreeIso (.gate op cs₁) (.gate op cs₂)

/-- Well-founded structural induction principle for nested inductive `RawSymFormula Op m`. -/
@[elab_as_elim]
theorem RawSymFormula.ind {Op : Type} {m : Nat} {P : RawSymFormula Op m → Prop}
    (const : ∀ b, P (.const b))
    (lit : ∀ i pol, P (.lit i pol))
    (gate : ∀ op cs, (∀ c ∈ cs, P c) → P (.gate op cs)) :
    ∀ φ, P φ
  | .const b => const b
  | .lit i pol => lit i pol
  | .gate op cs => gate op cs (fun c _hc => ind const lit gate c)
termination_by φ => sizeOf φ
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem _hc
  omega

/-- Reflexivity of `RawSymFormula.TreeIso`. -/
theorem RawSymFormula.TreeIso.refl {Op : Type} {m : Nat} (φ : RawSymFormula Op m) :
    TreeIso φ φ := by
  induction φ using RawSymFormula.ind with
  | const b => exact .const b
  | lit i pol => exact .lit i pol
  | gate op cs ih => exact .gate op (Equiv.refl _) (fun idx => ih _ (List.getElem_mem idx.2))

/-- Symmetry of `RawSymFormula.TreeIso`. -/
theorem RawSymFormula.TreeIso.symm {Op : Type} {m : Nat} {φ₁ φ₂ : RawSymFormula Op m}
    (h : TreeIso φ₁ φ₂) : TreeIso φ₂ φ₁ := by
  induction h with
  | const b => exact .const b
  | lit i pol => exact .lit i pol
  | gate op e _ ih =>
    refine .gate op e.symm fun idx => ?_
    have h1 := ih (e.symm idx)
    simpa [Equiv.apply_symm_apply] using h1

/-- Transitivity of `RawSymFormula.TreeIso`. -/
theorem RawSymFormula.TreeIso.trans {Op : Type} {m : Nat} {φ₁ φ₂ φ₃ : RawSymFormula Op m}
    (h₁₂ : TreeIso φ₁ φ₂) (h₂₃ : TreeIso φ₂ φ₃) : TreeIso φ₁ φ₃ := by
  induction h₁₂ generalizing φ₃ with
  | const b => exact h₂₃
  | lit i pol => exact h₂₃
  | gate op e₁ _ ih =>
    cases h₂₃ with
    | gate _ e₂ h2 =>
      exact .gate op (e₁.trans e₂) (fun idx => ih idx (h2 (e₁ idx)))

/-- `Setoid` on `RawSymFormula Op m` induced by unordered labeled tree isomorphism. -/
def symTreeIsoSetoid (Op : Type) (m : Nat) : Setoid (RawSymFormula Op m) where
  r := RawSymFormula.TreeIso
  iseqv := ⟨RawSymFormula.TreeIso.refl, RawSymFormula.TreeIso.symm, RawSymFormula.TreeIso.trans⟩

/-- Unordered `m`-variable formula with gate labels in `Op` (`RawSymFormula Op m` modulo tree
isomorphism). -/
def SymFormula (Op : Type) (m : Nat) : Type := Quotient (symTreeIsoSetoid Op m)

/-- Unordered `m`-variable `TC` formula (`Op = Unit`). -/
abbrev TCFormula (m : Nat) : Type := SymFormula Unit m

/-- Unordered `m`-variable `AC` formula (`Op = ACGate`). -/
abbrev ACFormula (m : Nat) : Type := SymFormula ACGate m

private theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → Nat) :
    (l.map f).sum = ∑ idx : Fin l.length, f (l[idx]) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change f a + ∑ idx : Fin t.length, f (t[idx]) = ∑ idx : Fin (t.length + 1), f ((a :: t)[idx])
    rw [Fin.sum_univ_succ]; rfl

private theorem list_foldr_max_eq_fin_sup {α : Type*} (l : List α) (f : α → Nat) :
    (l.map f).foldr max 0 = Finset.univ.sup (fun idx : Fin l.length => f (l[idx])) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    apply le_antisymm
    · refine max_le ?_ ?_
      · exact Finset.le_sup (f := fun idx : Fin (t.length + 1) => f ((a :: t)[idx]))
          (Finset.mem_univ (0 : Fin (t.length + 1)))
      · refine Finset.sup_le fun idx _ => ?_
        exact Finset.le_sup (f := fun idx : Fin (t.length + 1) => f ((a :: t)[idx]))
          (Finset.mem_univ idx.succ)
    · refine Finset.sup_le fun idx _ => ?_
      refine Fin.cases (le_max_left _ _) (fun j => ?_) idx
      exact le_trans (Finset.le_sup (f := fun k : Fin t.length => f (t[k])) (Finset.mem_univ j))
        (le_max_right _ _)

private theorem multiset_ofList_eq_fin_sum {α : Type*} (l : List α) :
    (l : Multiset α) = ∑ idx : Fin l.length, ({l[idx]} : Multiset α) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (a :: t : Multiset α) = ∑ idx : Fin (t.length + 1), ({(a :: t)[idx]} : Multiset α)
    rw [Fin.sum_univ_succ, show (∑ x : Fin t.length, ({(a :: t)[x.succ]} : Multiset α)) =
      ∑ x : Fin t.length, ({t[x]} : Multiset α) from rfl, ← ih]
    rfl

private def finConsEquiv {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) :
    Fin (n₁ + 1) ≃ Fin (n₂ + 1) where
  toFun := Fin.cases 0 (fun j => (e j).succ)
  invFun := Fin.cases 0 (fun j => (e.symm j).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv j := by refine Fin.cases ?_ ?_ j <;> simp

private theorem list_perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons _ _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨finConsEquiv e, fun i => ?_⟩
    refine Fin.cases rfl (fun j => by simpa [finConsEquiv] using he j) i
  | swap _ _ l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), fun i => ?_⟩
    refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun k => ?_) j) i
    have h0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have h1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := fun heq =>
      Fin.succ_ne_zero _ (Fin.succ_inj.mp heq)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private theorem multiset_eq_of_fin_equiv {α : Type*} {l₁ l₂ : List α}
    (e : Fin l₁.length ≃ Fin l₂.length) (h : ∀ i : Fin l₁.length, l₁[i] = l₂[e i]) :
    (l₁ : Multiset α) = (l₂ : Multiset α) := by
  rw [multiset_ofList_eq_fin_sum l₁, multiset_ofList_eq_fin_sum l₂]
  exact Fintype.sum_equiv e _ _ (fun i => by rw [h i])

private theorem list_perm_of_fin_equiv {α : Type*} {l₁ l₂ : List α}
    (e : Fin l₁.length ≃ Fin l₂.length) (h : ∀ i : Fin l₁.length, l₁[i] = l₂[e i]) :
    l₁.Perm l₂ :=
  Multiset.coe_eq_coe.mp (multiset_eq_of_fin_equiv e h)

/-- `tcGateEval` is invariant under list permutations. -/
theorem tcGateEval_perm (op : Unit) {bs₁ bs₂ : List Bool} (h : bs₁.Perm bs₂) :
    tcGateEval op bs₁ = tcGateEval op bs₂ := by
  cases op
  simp [tcGateEval, h.length_eq, h.count_eq]

/-- `acGateEval` is invariant under list permutations. -/
theorem acGateEval_perm (op : ACGate) {bs₁ bs₂ : List Bool} (h : bs₁.Perm bs₂) :
    acGateEval op bs₁ = acGateEval op bs₂ := by
  cases op with
  | and =>
    rw [Bool.eq_iff_iff]
    simp only [acGateEval, List.all_eq_true, id_eq]
    exact ⟨fun ha b hb => ha b (h.mem_iff.mpr hb), fun ha b hb => ha b (h.mem_iff.mp hb)⟩
  | or =>
    rw [Bool.eq_iff_iff]
    simp only [acGateEval, List.any_eq_true, id_eq]
    exact ⟨fun ⟨b, hb, ht⟩ => ⟨b, h.mem_iff.mp hb, ht⟩,
      fun ⟨b, hb, ht⟩ => ⟨b, h.mem_iff.mpr hb, ht⟩⟩

/-- Tree-isomorphic `RawSymFormula`s compute identical functions under any permutation-invariant
gate semantics `opEval`. -/
theorem RawSymFormula.TreeIso.eval_eq {Op : Type} {m : Nat}
    (opEval : Op → List Bool → Bool)
    (hperm : ∀ op {bs₁ bs₂ : List Bool}, bs₁.Perm bs₂ → opEval op bs₁ = opEval op bs₂)
    {φ₁ φ₂ : RawSymFormula Op m} (h : TreeIso φ₁ φ₂) (x : Fin m → Bool) :
    φ₁.eval opEval x = φ₂.eval opEval x := by
  induction h with
  | const _ => rfl
  | lit _ _ => rfl
  | gate op e _ ih =>
    simp only [RawSymFormula.eval]
    refine hperm op (list_perm_of_fin_equiv
      ((Fin.castOrderIso (List.length_map _)).toEquiv.trans
        (e.trans (Fin.castOrderIso (List.length_map _)).symm.toEquiv)) fun idx => ?_)
    simpa using ih (Fin.cast (List.length_map _) idx)

/-- Tree-isomorphic `RawSymFormula`s have identical leaf size. -/
theorem RawSymFormula.TreeIso.leafSize_eq {Op : Type} {m : Nat} {φ₁ φ₂ : RawSymFormula Op m}
    (h : TreeIso φ₁ φ₂) : φ₁.leafSize = φ₂.leafSize := by
  induction h with
  | const _ => rfl
  | lit _ _ => rfl
  | gate _ e _ ih =>
    simp only [RawSymFormula.leafSize]
    rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
    exact Fintype.sum_equiv e _ _ ih

/-- Tree-isomorphic `RawSymFormula`s have identical depth. -/
theorem RawSymFormula.TreeIso.depth_eq {Op : Type} {m : Nat} {φ₁ φ₂ : RawSymFormula Op m}
    (h : TreeIso φ₁ φ₂) : φ₁.depth = φ₂.depth := by
  induction h with
  | const _ => rfl
  | lit _ _ => rfl
  | @gate _ cs₁ cs₂ e _ ih =>
    simp only [RawSymFormula.depth]
    congr 1
    rw [list_foldr_max_eq_fin_sup, list_foldr_max_eq_fin_sup]
    apply le_antisymm
    · refine Finset.sup_le fun idx _ => ?_
      rw [ih idx]
      exact Finset.le_sup (f := fun j : Fin cs₂.length => (cs₂[j]).depth) (Finset.mem_univ (e idx))
    · refine Finset.sup_le fun idx _ => ?_
      have h1 : (cs₁[e.symm idx]).depth = (cs₂[idx]).depth := by
        simpa [e.apply_symm_apply] using ih (e.symm idx)
      rw [← h1]
      exact Finset.le_sup (f := fun j : Fin cs₁.length => (cs₁[j]).depth)
        (Finset.mem_univ (e.symm idx))

/-- Relabeling preserves `RawSymFormula.TreeIso`. -/
theorem RawSymFormula.TreeIso.relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    {φ₁ φ₂ : RawSymFormula Op m} (h : TreeIso φ₁ φ₂) :
    TreeIso (φ₁.relab π) (φ₂.relab π) := by
  induction h with
  | const b => simp; exact .const b
  | lit i pol => simp; exact .lit (π i) pol
  | gate op e _ ih =>
    simp only [RawSymFormula.relab]
    refine .gate op ((Fin.castOrderIso (List.length_map _)).toEquiv.trans
      (e.trans (Fin.castOrderIso (List.length_map _)).symm.toEquiv)) fun idx => ?_
    simpa using ih (Fin.cast (List.length_map _) idx)

/-- Literal substitution preserves `RawSymFormula.TreeIso`. -/
theorem RawSymFormula.TreeIso.substLit {Op : Type} {m m' : Nat}
    (f : Fin m → Bool → RawSymFormula Op m')
    {φ₁ φ₂ : RawSymFormula Op m} (h : TreeIso φ₁ φ₂) :
    TreeIso (φ₁.substLit f) (φ₂.substLit f) := by
  induction h with
  | const b => simp; exact .const b
  | lit i pol => simp; exact .refl (f i pol)
  | gate op e _ ih =>
    simp only [RawSymFormula.substLit]
    refine .gate op ((Fin.castOrderIso (List.length_map _)).toEquiv.trans
      (e.trans (Fin.castOrderIso (List.length_map _)).symm.toEquiv)) fun idx => ?_
    simpa using ih (Fin.cast (List.length_map _) idx)

/-- Constant `SymFormula`. -/
def SymFormula.const {Op : Type} {m : Nat} (b : Bool) : SymFormula Op m :=
  Quotient.mk _ (.const b)

/-- Signed literal `SymFormula`. -/
def SymFormula.lit {Op : Type} {m : Nat} (i : Fin m) (pol : Bool) : SymFormula Op m :=
  Quotient.mk _ (.lit i pol)

/-- Canonical quotient constructor `RawSymFormula Op m → SymFormula Op m`. -/
def SymFormula.mk {Op : Type} {m : Nat} (φ : RawSymFormula Op m) : SymFormula Op m :=
  Quotient.mk (symTreeIsoSetoid Op m) φ

/-- Canonical raw representative of an unordered formula. -/
noncomputable def SymFormula.rep {Op : Type} {m : Nat} (Φ : SymFormula Op m) :
    RawSymFormula Op m :=
  Quotient.out Φ

/-- Quotienting `Φ.rep` recovers `Φ`. -/
@[simp] theorem SymFormula.mk_rep {Op : Type} {m : Nat} (Φ : SymFormula Op m) :
    SymFormula.mk Φ.rep = Φ :=
  Quotient.out_eq Φ

/-- Soundness for `SymFormula.mk`. -/
theorem SymFormula.sound {Op : Type} {m : Nat} {φ₁ φ₂ : RawSymFormula Op m}
    (h : φ₁.TreeIso φ₂) : SymFormula.mk φ₁ = SymFormula.mk φ₂ :=
  Quotient.sound h

/-- Exactness for `SymFormula.mk`. -/
theorem SymFormula.exact {Op : Type} {m : Nat} {φ₁ φ₂ : RawSymFormula Op m}
    (h : SymFormula.mk φ₁ = SymFormula.mk φ₂) : φ₁.TreeIso φ₂ :=
  Quotient.exact h

/-- Unordered multiset gate constructor on `SymFormula Op m`. -/
noncomputable def SymFormula.gate {Op : Type} {m : Nat} (op : Op)
    (I : Multiset (SymFormula Op m)) : SymFormula Op m :=
  Quot.liftOn I (fun l => SymFormula.mk (.gate op (l.map SymFormula.rep)))
    (fun _ _ hp => by
      apply SymFormula.sound
      rcases list_perm_exists_equiv (hp.map SymFormula.rep) with ⟨e, he⟩
      exact .gate op e (fun idx => by rw [he idx]; exact .refl _))

/-- Unordered multiset `maj` gate constructor on `TCFormula m`. -/
noncomputable abbrev TCFormula.maj {m : Nat} (I : Multiset (TCFormula m)) : TCFormula m :=
  SymFormula.gate () I

/-- Evaluates a `SymFormula` under a permutation-invariant gate semantics. -/
def SymFormula.evalWith {Op : Type} {m : Nat} (opEval : Op → List Bool → Bool)
    (hperm : ∀ op {bs₁ bs₂ : List Bool}, bs₁.Perm bs₂ → opEval op bs₁ = opEval op bs₂)
    (Φ : SymFormula Op m) (x : Fin m → Bool) : Bool :=
  Quotient.liftOn Φ (fun φ => φ.eval opEval x) (fun _ _ h => h.eval_eq opEval hperm x)

/-- Evaluates a `TCFormula` on `x : Fin m → Bool`. -/
def SymFormula.evalTC {m : Nat} (Φ : TCFormula m) (x : Fin m → Bool) : Bool :=
  SymFormula.evalWith tcGateEval tcGateEval_perm Φ x

/-- Evaluates an `ACFormula` on `x : Fin m → Bool`. -/
def SymFormula.evalAC {m : Nat} (Φ : ACFormula m) (x : Fin m → Bool) : Bool :=
  SymFormula.evalWith acGateEval acGateEval_perm Φ x

/-- Leaf size of a `SymFormula`. -/
def SymFormula.leafSize {Op : Type} {m : Nat} (Φ : SymFormula Op m) : Nat :=
  Quotient.liftOn Φ RawSymFormula.leafSize (fun _ _ h => h.leafSize_eq)

/-- Depth of a `SymFormula`. -/
def SymFormula.depth {Op : Type} {m : Nat} (Φ : SymFormula Op m) : Nat :=
  Quotient.liftOn Φ RawSymFormula.depth (fun _ _ h => h.depth_eq)

/-- Relabels input literals of a `SymFormula` by `π : Equiv.Perm (Fin m)`. -/
def SymFormula.relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (Φ : SymFormula Op m) : SymFormula Op m :=
  Quotient.liftOn Φ (fun φ => Quotient.mk _ (φ.relab π))
    (fun _ _ h => Quotient.sound (h.relab π))

/-- Substitutes literals of a `SymFormula` via `f`. -/
def SymFormula.substLit {Op : Type} {m m' : Nat}
    (f : Fin m → Bool → RawSymFormula Op m') (Φ : SymFormula Op m) : SymFormula Op m' :=
  Quotient.liftOn Φ (fun φ => Quotient.mk _ (φ.substLit f))
    (fun _ _ h => Quotient.sound (h.substLit f))

/-- Identity law for `RawSymFormula.relab`. -/
theorem RawSymFormula.relab_one {Op : Type} {m : Nat} (φ : RawSymFormula Op m) :
    φ.relab 1 = φ := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit _ _ => simp
  | gate _ cs ih =>
    simp only [relab, gate.injEq, true_and]
    simpa using List.map_congr_left ih

/-- Composition law for `RawSymFormula.relab`. -/
theorem RawSymFormula.relab_mul {Op : Type} {m : Nat} (π₁ π₂ : Equiv.Perm (Fin m))
    (φ : RawSymFormula Op m) :
    φ.relab (π₁ * π₂) = (φ.relab π₂).relab π₁ := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit _ _ => simp
  | gate _ cs ih =>
    simp only [relab, gate.injEq, true_and, List.map_map]
    exact List.map_congr_left ih

/-- Left `MulAction` of `Equiv.Perm (Fin m)` on `SymFormula Op m` by literal relabeling. -/
instance symFormulaMulAction (Op : Type) (m : Nat) :
    MulAction (Equiv.Perm (Fin m)) (SymFormula Op m) where
  smul := SymFormula.relab
  one_smul Φ := Quotient.inductionOn Φ fun φ =>
    congrArg (Quotient.mk _) (RawSymFormula.relab_one φ)
  mul_smul π₁ π₂ Φ := Quotient.inductionOn Φ fun φ =>
    congrArg (Quotient.mk _) (RawSymFormula.relab_mul π₁ π₂ φ)

/-- Relabeling preserves leaf size of a `RawSymFormula`. -/
theorem RawSymFormula.leafSize_relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (φ : RawSymFormula Op m) : (φ.relab π).leafSize = φ.leafSize := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit _ _ => simp
  | gate _ cs ih =>
    simp only [relab, leafSize, List.map_map]
    congr 1; exact List.map_congr_left ih

/-- Relabeling preserves leaf size of a `SymFormula`. -/
@[simp] theorem SymFormula.leafSize_relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (Φ : SymFormula Op m) : (π • Φ).leafSize = Φ.leafSize :=
  Quotient.inductionOn Φ fun φ => RawSymFormula.leafSize_relab π φ

/-- Relabeling preserves depth of a `RawSymFormula`. -/
theorem RawSymFormula.depth_relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (φ : RawSymFormula Op m) : (φ.relab π).depth = φ.depth := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit _ _ => simp
  | gate _ cs ih =>
    simp only [relab, depth, List.map_map]
    congr 2; exact List.map_congr_left ih

/-- Relabeling preserves depth of a `SymFormula`. -/
@[simp] theorem SymFormula.depth_relab {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (Φ : SymFormula Op m) : (π • Φ).depth = Φ.depth :=
  Quotient.inductionOn Φ fun φ => RawSymFormula.depth_relab π φ

/-- `SymFormula.gate` of a quotiented list equals the quotient of `RawSymFormula.gate`. -/
theorem SymFormula.gate_ofList {Op : Type} {m : Nat} (op : Op) (cs : List (RawSymFormula Op m)) :
    SymFormula.gate op (Multiset.ofList (cs.map SymFormula.mk)) =
      SymFormula.mk (RawSymFormula.gate op cs) := by
  change SymFormula.mk (RawSymFormula.gate op ((cs.map SymFormula.mk).map SymFormula.rep)) =
    SymFormula.mk (RawSymFormula.gate op cs)
  apply SymFormula.sound
  have hlen : ((cs.map SymFormula.mk).map SymFormula.rep).length = cs.length := by simp
  refine .gate op (Fin.castOrderIso hlen).toEquiv fun idx => ?_
  have hlt : idx.1 < cs.length := hlen ▸ idx.2
  have heq1 : ((cs.map SymFormula.mk).map SymFormula.rep)[idx] =
      (SymFormula.mk (cs[idx.1]'hlt)).rep := by simp
  rw [heq1]
  exact SymFormula.exact (SymFormula.mk_rep _)

/-- `SymFormula.gate` is injective in its gate label and child multiset. -/
theorem SymFormula.gate_inj {Op : Type} {m : Nat} {op₁ op₂ : Op}
    {I₁ I₂ : Multiset (SymFormula Op m)}
    (h : SymFormula.gate op₁ I₁ = SymFormula.gate op₂ I₂) : op₁ = op₂ ∧ I₁ = I₂ := by
  induction I₁ using Quot.inductionOn with
  | _ l₁ =>
    induction I₂ using Quot.inductionOn with
    | _ l₂ =>
      have hiso : RawSymFormula.TreeIso (RawSymFormula.gate op₁ (l₁.map SymFormula.rep))
          (RawSymFormula.gate op₂ (l₂.map SymFormula.rep)) := SymFormula.exact h
      cases hiso with
      | gate _ e hchild =>
        refine ⟨rfl, ?_⟩
        let e' : Fin l₁.length ≃ Fin l₂.length :=
          (Fin.castOrderIso (List.length_map _).symm).toEquiv.trans
            (e.trans (Fin.castOrderIso (List.length_map _)).toEquiv)
        refine multiset_eq_of_fin_equiv e' fun i => ?_
        have hq := SymFormula.sound (hchild (Fin.cast (List.length_map _).symm i))
        simpa [e', SymFormula.mk_rep] using hq

/-- `TCFormula.maj` is injective on unordered child multisets. -/
theorem TCFormula.maj_inj {m : Nat} {I₁ I₂ : Multiset (TCFormula m)}
    (h : TCFormula.maj I₁ = TCFormula.maj I₂) : I₁ = I₂ :=
  (SymFormula.gate_inj h).2

/-- Exhaustive case split on `SymFormula Op m`: constant, signed literal, or multiset gate. -/
theorem SymFormula.cases {Op : Type} {m : Nat} (Φ : SymFormula Op m) :
    (∃ b, Φ = SymFormula.const b) ∨
    (∃ i pol, Φ = SymFormula.lit i pol) ∨
    (∃ op I, Φ = SymFormula.gate op I) := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    cases φ with
    | const b => exact Or.inl ⟨b, rfl⟩
    | lit i pol => exact Or.inr (Or.inl ⟨i, pol, rfl⟩)
    | gate op cs =>
      exact Or.inr (Or.inr ⟨op, Multiset.ofList (cs.map SymFormula.mk),
        (SymFormula.gate_ofList op cs).symm⟩)

/-- `SymFormula.lit` is injective in its variable index and polarity. -/
theorem SymFormula.lit_inj {Op : Type} {m : Nat} {i₁ i₂ : Fin m} {p₁ p₂ : Bool}
    (h : (SymFormula.lit i₁ p₁ : SymFormula Op m) = SymFormula.lit i₂ p₂) :
    i₁ = i₂ ∧ p₁ = p₂ := by
  have hiso : RawSymFormula.TreeIso (Op := Op) (.lit i₁ p₁) (.lit i₂ p₂) := Quotient.exact h
  cases hiso
  exact ⟨rfl, rfl⟩

/-- Leaf size of a constant formula is `0`. -/
@[simp] theorem SymFormula.leafSize_const {Op : Type} {m : Nat} (b : Bool) :
    (SymFormula.const b : SymFormula Op m).leafSize = 0 := by
  change (RawSymFormula.const b : RawSymFormula Op m).leafSize = 0; simp

/-- Leaf size of a literal formula is `1`. -/
@[simp] theorem SymFormula.leafSize_lit {Op : Type} {m : Nat} (i : Fin m) (pol : Bool) :
    (SymFormula.lit i pol : SymFormula Op m).leafSize = 1 := by
  change (RawSymFormula.lit i pol : RawSymFormula Op m).leafSize = 1; simp

/-- Depth of a constant formula is `0`. -/
@[simp] theorem SymFormula.depth_const {Op : Type} {m : Nat} (b : Bool) :
    (SymFormula.const b : SymFormula Op m).depth = 0 := by
  change (RawSymFormula.const b : RawSymFormula Op m).depth = 0; simp

/-- Depth of a literal formula is `0`. -/
@[simp] theorem SymFormula.depth_lit {Op : Type} {m : Nat} (i : Fin m) (pol : Bool) :
    (SymFormula.lit i pol : SymFormula Op m).depth = 0 := by
  change (RawSymFormula.lit i pol : RawSymFormula Op m).depth = 0; simp

/-- Relabeling fixes constants. -/
@[simp] theorem SymFormula.smul_const {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m)) (b : Bool) :
    π • (SymFormula.const b : SymFormula Op m) = SymFormula.const b := by
  change Quotient.mk _ ((RawSymFormula.const b : RawSymFormula Op m).relab π) = Quotient.mk _ _
  simp

/-- Relabeling permutes literal indices. -/
@[simp] theorem SymFormula.smul_lit {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (i : Fin m) (pol : Bool) :
    π • (SymFormula.lit i pol : SymFormula Op m) = SymFormula.lit (π i) pol := by
  change Quotient.mk _ ((RawSymFormula.lit i pol : RawSymFormula Op m).relab π) = Quotient.mk _ _
  simp

/-- Evaluating a constant `TCFormula`. -/
@[simp] theorem SymFormula.evalTC_const {m : Nat} (b : Bool) (x : Fin m → Bool) :
    (SymFormula.const b : TCFormula m).evalTC x = b := by
  change (RawSymFormula.const b : RawTCFormula m).eval tcGateEval x = b; simp

/-- Evaluating a literal `TCFormula`. -/
@[simp] theorem SymFormula.evalTC_lit {m : Nat} (i : Fin m) (pol : Bool) (x : Fin m → Bool) :
    (SymFormula.lit i pol : TCFormula m).evalTC x = (if pol then x i else !x i) := by
  change (RawSymFormula.lit i pol : RawTCFormula m).eval tcGateEval x = _; simp

/-- Evaluating a constant `ACFormula`. -/
@[simp] theorem SymFormula.evalAC_const {m : Nat} (b : Bool) (x : Fin m → Bool) :
    (SymFormula.const b : ACFormula m).evalAC x = b := by
  change (RawSymFormula.const b : RawACFormula m).eval acGateEval x = b; simp

/-- Evaluating a literal `ACFormula`. -/
@[simp] theorem SymFormula.evalAC_lit {m : Nat} (i : Fin m) (pol : Bool) (x : Fin m → Bool) :
    (SymFormula.lit i pol : ACFormula m).evalAC x = (if pol then x i else !x i) := by
  change (RawSymFormula.lit i pol : RawACFormula m).eval acGateEval x = _; simp

/-- Relabeling maps across the child multiset of `SymFormula.gate`. -/
@[simp] theorem SymFormula.smul_gate {Op : Type} {m : Nat} (π : Equiv.Perm (Fin m))
    (op : Op) (I : Multiset (SymFormula Op m)) :
    π • SymFormula.gate op I = SymFormula.gate op (I.map (π • ·)) := by
  induction I using Quot.inductionOn with
  | _ l =>
    change SymFormula.mk ((RawSymFormula.gate op (l.map SymFormula.rep)).relab π) =
      SymFormula.mk (RawSymFormula.gate op ((l.map (π • ·)).map SymFormula.rep))
    simp only [RawSymFormula.relab]
    apply SymFormula.sound
    have hlen : ((l.map SymFormula.rep).map (RawSymFormula.relab π)).length =
        ((l.map (π • ·)).map SymFormula.rep).length := by simp
    refine .gate op (Fin.castOrderIso hlen).toEquiv fun idx => ?_
    have hlt : idx.1 < l.length := by simpa using idx.2
    have h1 : ((l.map SymFormula.rep).map (RawSymFormula.relab π))[idx] =
        (l[idx.1]'hlt).rep.relab π := by simp
    have h2 : ((l.map (π • ·)).map SymFormula.rep)[(Fin.castOrderIso hlen).toEquiv idx] =
        (π • l[idx.1]'hlt).rep := by simp
    rw [h1, h2]
    have hq : SymFormula.mk ((l[idx.1]'hlt).rep.relab π) =
        SymFormula.mk (π • l[idx.1]'hlt).rep := by
      rw [SymFormula.mk_rep]
      change π • SymFormula.mk (l[idx.1]'hlt).rep = _
      rw [SymFormula.mk_rep]
    exact SymFormula.exact hq

/-- Leaf size of `SymFormula.gate op I` equals the sum of child leaf sizes. -/
theorem SymFormula.leafSize_gate {Op : Type} {m : Nat} (op : Op)
    (I : Multiset (SymFormula Op m)) :
    (SymFormula.gate op I).leafSize = (I.map SymFormula.leafSize).sum := by
  induction I using Quot.inductionOn with
  | _ l =>
    change (RawSymFormula.gate op (l.map SymFormula.rep)).leafSize = (l.map SymFormula.leafSize).sum
    simp only [RawSymFormula.leafSize]
    congr 1
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨congrArg SymFormula.leafSize (SymFormula.mk_rep a), ih⟩

/-- Depth of `SymFormula.gate op I` is at most `d + 1` when every child has depth `≤ d`. -/
theorem SymFormula.depth_gate_le {Op : Type} {m : Nat} (op : Op)
    (I : Multiset (SymFormula Op m)) (d : Nat) (h : ∀ Ψ ∈ I, Ψ.depth ≤ d) :
    (SymFormula.gate op I).depth ≤ d + 1 := by
  induction I using Quot.inductionOn with
  | _ l =>
    change (RawSymFormula.gate op (l.map SymFormula.rep)).depth ≤ d + 1
    simp only [RawSymFormula.depth]
    rw [list_foldr_max_eq_fin_sup]
    have hsup : Finset.univ.sup (fun idx : Fin (l.map SymFormula.rep).length =>
        ((l.map SymFormula.rep)[idx]).depth) ≤ d := by
      refine Finset.sup_le fun idx _ => ?_
      have hlt : idx.1 < l.length := by simpa using idx.2
      have hmem : l[idx.1]'hlt ∈ l := List.getElem_mem hlt
      have heq : (l[idx.1]'hlt).rep.depth = (l[idx.1]'hlt).depth :=
        congrArg SymFormula.depth (SymFormula.mk_rep _)
      simpa [heq] using h _ hmem
    omega

/-- Depth of every child of `SymFormula.gate op I` is strictly less than the gate depth. -/
theorem SymFormula.depth_lt_depth_gate {Op : Type} {m : Nat} (op : Op)
    {I : Multiset (SymFormula Op m)} {Ψ : SymFormula Op m} (hΨ : Ψ ∈ I) :
    Ψ.depth < (SymFormula.gate op I).depth := by
  induction I using Quot.inductionOn with
  | _ l =>
    change Ψ.depth < (RawSymFormula.gate op (l.map SymFormula.rep)).depth
    simp only [RawSymFormula.depth]
    have hmem : Ψ ∈ l := hΨ
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    rw [list_foldr_max_eq_fin_sup]
    have hk' : k < (l.map SymFormula.rep).length := by simpa using hk
    have hle : (l[k].rep).depth ≤
        Finset.univ.sup (fun idx : Fin (l.map SymFormula.rep).length =>
          ((l.map SymFormula.rep)[idx]).depth) := by
      have := Finset.le_sup
        (f := fun idx : Fin (l.map SymFormula.rep).length => ((l.map SymFormula.rep)[idx]).depth)
        (Finset.mem_univ (⟨k, hk'⟩ : Fin (l.map SymFormula.rep).length))
      simpa using this
    have heq : (l[k].rep).depth = l[k].depth := congrArg SymFormula.depth (SymFormula.mk_rep l[k])
    omega

/-- Evaluation of `TCFormula.maj I` depends solely on `I.card` and the count of `true` children. -/
theorem TCFormula.eval_maj {m : Nat} (I : Multiset (TCFormula m)) (x : Fin m → Bool) :
    (TCFormula.maj I).evalTC x =
      decide (I.card < 2 * (I.filter (fun Ψ => Ψ.evalTC x = true)).card) := by
  induction I using Quot.inductionOn with
  | _ l =>
    change (RawSymFormula.gate () (l.map SymFormula.rep)).eval tcGateEval x =
      decide (l.length < 2 * (l.filter (fun Ψ => Ψ.evalTC x == true)).length)
    simp only [RawSymFormula.eval, tcGateEval, List.length_map]
    have hcnt :
        ((l.map SymFormula.rep).map (fun c => c.eval tcGateEval x)).count true =
        (l.filter (fun Ψ => Ψ.evalTC x == true)).length := by
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a.rep.eval tcGateEval x = a.evalTC x :=
          congrArg (fun f => SymFormula.evalTC f x) (SymFormula.mk_rep a)
        rw [List.map_cons, List.map_cons, List.count_cons, List.filter_cons, ha, ih]
        cases a.evalTC x <;> simp [Nat.add_comm]
    rw [hcnt]

/-- Evaluation of `ACFormula` `and` gate. -/
theorem ACFormula.eval_gate_and {m : Nat} (I : Multiset (ACFormula m)) (x : Fin m → Bool) :
    (SymFormula.gate ACGate.and I).evalAC x = true ↔ ∀ Ψ ∈ I, Ψ.evalAC x = true := by
  induction I using Quot.inductionOn with
  | _ l =>
    change (RawSymFormula.gate ACGate.and (l.map SymFormula.rep)).eval acGateEval x = true ↔
      ∀ Ψ ∈ l, Ψ.evalAC x = true
    simp only [RawSymFormula.eval, acGateEval, List.all_eq_true, id_eq]
    constructor
    · intro h Ψ hΨ
      have h1 := h _ (List.mem_map.mpr ⟨Ψ.rep, List.mem_map.mpr ⟨Ψ, hΨ, rfl⟩, rfl⟩)
      have heq : Ψ.rep.eval acGateEval x = Ψ.evalAC x :=
        congrArg (fun f => SymFormula.evalAC f x) (SymFormula.mk_rep Ψ)
      simpa [heq] using h1
    · intro h b hb
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hc with ⟨Ψ, hΨ, rfl⟩
      have heq : Ψ.rep.eval acGateEval x = Ψ.evalAC x :=
        congrArg (fun f => SymFormula.evalAC f x) (SymFormula.mk_rep Ψ)
      simpa [heq] using h Ψ hΨ

/-- Evaluation of `ACFormula` `or` gate. -/
theorem ACFormula.eval_gate_or {m : Nat} (I : Multiset (ACFormula m)) (x : Fin m → Bool) :
    (SymFormula.gate ACGate.or I).evalAC x = true ↔ ∃ Ψ ∈ I, Ψ.evalAC x = true := by
  induction I using Quot.inductionOn with
  | _ l =>
    change (RawSymFormula.gate ACGate.or (l.map SymFormula.rep)).eval acGateEval x = true ↔
      ∃ Ψ ∈ l, Ψ.evalAC x = true
    simp only [RawSymFormula.eval, acGateEval, List.any_eq_true, id_eq]
    constructor
    · rintro ⟨b, hb, htrue⟩
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hc with ⟨Ψ, hΨ, rfl⟩
      have heq : Ψ.rep.eval acGateEval x = Ψ.evalAC x :=
        congrArg (fun f => SymFormula.evalAC f x) (SymFormula.mk_rep Ψ)
      exact ⟨Ψ, hΨ, by simpa [heq] using htrue⟩
    · rintro ⟨Ψ, hΨ, htrue⟩
      have heq : Ψ.rep.eval acGateEval x = Ψ.evalAC x :=
        congrArg (fun f => SymFormula.evalAC f x) (SymFormula.mk_rep Ψ)
      exact ⟨_, List.mem_map.mpr ⟨Ψ.rep, List.mem_map.mpr ⟨Ψ, hΨ, rfl⟩, rfl⟩,
        by simpa [heq] using htrue⟩

/-! ### De Morgan Negation and `AC`-to-`TC` Simulation -/

/-- De Morgan negation of a `RawACFormula` (pushes negations down to literals). -/
@[simp] def RawACFormula.neg {m : Nat} : RawACFormula m → RawACFormula m
  | .const b => .const (!b)
  | .lit i pol => .lit i (!pol)
  | .gate op cs => .gate op.dual (cs.map neg)

/-- De Morgan negation preserves `RawSymFormula.TreeIso`. -/
theorem RawACFormula.TreeIso.neg {m : Nat} {φ₁ φ₂ : RawACFormula m}
    (h : RawSymFormula.TreeIso φ₁ φ₂) :
    RawSymFormula.TreeIso (RawACFormula.neg φ₁) (RawACFormula.neg φ₂) := by
  induction h with
  | const b => simp; exact .const (!b)
  | lit i pol => simp; exact .lit i (!pol)
  | gate op e _ ih =>
    simp only [RawACFormula.neg]
    refine .gate op.dual ((Fin.castOrderIso (List.length_map _)).toEquiv.trans
      (e.trans (Fin.castOrderIso (List.length_map _)).symm.toEquiv)) fun idx => ?_
    simpa using ih (Fin.cast (List.length_map _) idx)

/-- De Morgan negation on unordered `ACFormula`. -/
def SymFormula.neg {m : Nat} (Φ : ACFormula m) : ACFormula m :=
  Quotient.liftOn Φ (fun φ => Quotient.mk _ (RawACFormula.neg φ))
    (fun _ _ h => Quotient.sound (RawACFormula.TreeIso.neg h))

/-- `RawACFormula.neg` negates evaluation. -/
theorem RawACFormula.eval_neg {m : Nat} (x : Fin m → Bool) (φ : RawACFormula m) :
    (RawACFormula.neg φ).eval acGateEval x = !(φ.eval acGateEval x) := by
  induction φ using RawSymFormula.ind with
  | const _ => simp
  | lit _ pol => cases pol <;> simp
  | gate op cs ih =>
    cases op with
    | and =>
      rw [Bool.eq_iff_iff]
      simp only [RawACFormula.neg, ACGate.dual, RawSymFormula.eval, acGateEval, List.map_map,
        List.any_eq_true, Bool.not_eq_true', List.all_eq_false, List.mem_map, id_eq,
        Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hb⟩
        refine ⟨c.eval acGateEval x, ⟨c, hc, rfl⟩, ?_⟩
        rw [ih c hc] at hb; simpa using hb
      · rintro ⟨_, ⟨c, hc, rfl⟩, hb⟩
        refine ⟨(RawACFormula.neg c).eval acGateEval x, ⟨c, hc, rfl⟩, ?_⟩
        rw [ih c hc]; cases h : c.eval acGateEval x <;> simp_all
    | or =>
      rw [Bool.eq_iff_iff]
      simp only [RawACFormula.neg, ACGate.dual, RawSymFormula.eval, acGateEval, List.map_map,
        List.all_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_map, id_eq,
        Function.comp_apply]
      constructor
      · intro hall b hb
        rcases hb with ⟨c, hc, rfl⟩
        have h1 := hall _ ⟨c, hc, rfl⟩
        rw [ih c hc] at h1; simpa using h1
      · intro hall b hb
        rcases hb with ⟨c, hc, rfl⟩
        have h1 := hall _ ⟨c, hc, rfl⟩
        rw [ih c hc]; simpa using h1

/-- De Morgan negation negates `SymFormula.evalAC`. -/
@[simp] theorem ACFormula.eval_neg {m : Nat} (Φ : ACFormula m) (x : Fin m → Bool) :
    Φ.neg.evalAC x = !(Φ.evalAC x) :=
  Quotient.inductionOn Φ fun φ => RawACFormula.eval_neg x φ

/-- De Morgan negation preserves `leafSize`. -/
@[simp] theorem ACFormula.leafSize_neg {m : Nat} (Φ : ACFormula m) :
    Φ.neg.leafSize = Φ.leafSize := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (RawACFormula.neg φ).leafSize = φ.leafSize
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate _ cs ih =>
      simp only [RawACFormula.neg, RawSymFormula.leafSize, List.map_map]
      congr 1; exact List.map_congr_left (fun c hc => ih c hc)

/-- De Morgan negation preserves `depth`. -/
@[simp] theorem ACFormula.depth_neg {m : Nat} (Φ : ACFormula m) :
    Φ.neg.depth = Φ.depth := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (RawACFormula.neg φ).depth = φ.depth
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate _ cs ih =>
      simp only [RawACFormula.neg, RawSymFormula.depth, List.map_map]
      congr 2; exact List.map_congr_left (fun c hc => ih c hc)

/-- De Morgan negation commutes with permutation relabeling. -/
@[simp] theorem ACFormula.neg_smul {m : Nat} (π : Equiv.Perm (Fin m)) (Φ : ACFormula m) :
    (π • Φ).neg = π • Φ.neg := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change Quotient.mk _ (RawACFormula.neg (φ.relab π)) =
      Quotient.mk _ ((RawACFormula.neg φ).relab π)
    congr 1
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate _ cs ih =>
      simp only [RawACFormula.neg, RawSymFormula.relab, RawSymFormula.gate.injEq, true_and,
        List.map_map]
      exact List.map_congr_left (fun c hc => ih c hc)

/-- Simulates a `RawACFormula` by a `RawTCFormula` of identical leaf size and depth `≤` via
constant padding (`n - 1` copies of `false` for `and`; `n` copies of `true` for `or`). -/
@[simp] def RawACFormula.toRawTC {m : Nat} : RawACFormula m → RawTCFormula m
  | .const b => .const b
  | .lit i pol => .lit i pol
  | .gate .and cs =>
    if cs.isEmpty then .const true
    else .gate () (cs.map toRawTC ++ List.replicate (cs.length - 1) (.const false))
  | .gate .or cs =>
    if cs.isEmpty then .const false
    else .gate () (cs.map toRawTC ++ List.replicate cs.length (.const true))

private theorem rawTC_treeIso_append_replicate {m : Nat} {l₁ l₂ : List (RawTCFormula m)}
    (k : Nat) (c : RawTCFormula m)
    (e : Fin l₁.length ≃ Fin l₂.length)
    (he : ∀ i : Fin l₁.length, RawSymFormula.TreeIso (l₁[i]) (l₂[e i])) :
    RawSymFormula.TreeIso (.gate () (l₁ ++ List.replicate k c))
      (.gate () (l₂ ++ List.replicate k c)) := by
  have hlen : l₁.length = l₂.length := by
    have := Fintype.card_congr e; simpa using this
  let eqv : Fin (l₁ ++ List.replicate k c).length ≃ Fin (l₂ ++ List.replicate k c).length :=
    { toFun := fun idx =>
        if hlt : idx.1 < l₁.length then
          ⟨(e ⟨idx.1, hlt⟩).1, by simp; omega⟩
        else
          ⟨idx.1, by have := idx.2; simp at this ⊢; omega⟩
      invFun := fun idx =>
        if hlt : idx.1 < l₂.length then
          ⟨(e.symm ⟨idx.1, hlt⟩).1, by simp; omega⟩
        else
          ⟨idx.1, by have := idx.2; simp at this ⊢; omega⟩
      left_inv := fun idx => by
        apply Fin.ext
        by_cases hlt : idx.1 < l₁.length
        · have h2 : (e ⟨idx.1, hlt⟩).1 < l₂.length := (e ⟨idx.1, hlt⟩).2
          simp [hlt, h2]
        · have h2 : ¬ idx.1 < l₂.length := by omega
          simp [hlt, h2]
      right_inv := fun idx => by
        apply Fin.ext
        by_cases hlt : idx.1 < l₂.length
        · have h1 : (e.symm ⟨idx.1, hlt⟩).1 < l₁.length := (e.symm ⟨idx.1, hlt⟩).2
          simp [hlt, h1]
        · have h1 : ¬ idx.1 < l₁.length := by omega
          simp [hlt, h1] }
  refine .gate () eqv fun idx => ?_
  by_cases hlt : idx.1 < l₁.length
  · have h2 : (e ⟨idx.1, hlt⟩).1 < l₂.length := (e ⟨idx.1, hlt⟩).2
    have heqv_val : (eqv idx).1 = (e ⟨idx.1, hlt⟩).1 := by simp [eqv, hlt]
    have hl : (l₁ ++ List.replicate k c)[idx] = l₁[idx.1] := List.getElem_append_left hlt
    have hr : (l₂ ++ List.replicate k c)[eqv idx] = l₂[e ⟨idx.1, hlt⟩] := by
      change (l₂ ++ List.replicate k c)[(eqv idx).1]'(eqv idx).2 = _
      simp only [heqv_val]
      exact List.getElem_append_left h2
    rw [hl, hr]; exact he ⟨idx.1, hlt⟩
  · have hge : l₁.length ≤ idx.1 := Nat.le_of_not_lt hlt
    have heqv_val : (eqv idx).1 = idx.1 := by simp [eqv, hlt]
    have hl : (l₁ ++ List.replicate k c)[idx] = c := by
      change (l₁ ++ List.replicate k c)[idx.1]'idx.2 = c
      rw [List.getElem_append_right hge]; simp
    have hr : (l₂ ++ List.replicate k c)[eqv idx] = c := by
      change (l₂ ++ List.replicate k c)[(eqv idx).1]'(eqv idx).2 = c
      simp only [heqv_val]
      rw [List.getElem_append_right (by omega)]; simp
    rw [hl, hr]; exact .refl c

/-- `RawACFormula.toRawTC` respects unordered tree isomorphism. -/
theorem RawACFormula.TreeIso.toRawTC {m : Nat} {φ₁ φ₂ : RawACFormula m}
    (h : RawSymFormula.TreeIso φ₁ φ₂) :
    RawSymFormula.TreeIso (RawACFormula.toRawTC φ₁) (RawACFormula.toRawTC φ₂) := by
  induction h with
  | const b => simp; exact .const b
  | lit i pol => simp; exact .lit i pol
  | @gate op cs₁ cs₂ e _ ih =>
    have hlen : cs₁.length = cs₂.length := by simpa using Fintype.card_congr e
    have hemp : cs₁.isEmpty = cs₂.isEmpty := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen]
    cases op <;> (
      simp only [RawACFormula.toRawTC, hemp, hlen]
      split_ifs
      · exact .const _
      · refine rawTC_treeIso_append_replicate _ _
          ((Fin.castOrderIso (List.length_map _)).toEquiv.trans
            (e.trans (Fin.castOrderIso (List.length_map _)).symm.toEquiv)) fun idx => ?_
        simpa using ih (Fin.cast (List.length_map _) idx))

/-- Lifts `AC`-to-`TC` simulation to unordered `ACFormula m → TCFormula m`. -/
def SymFormula.toTCFormula {m : Nat} (Φ : ACFormula m) : TCFormula m :=
  Quotient.liftOn Φ (fun φ => Quotient.mk _ (RawACFormula.toRawTC φ))
    (fun _ _ h => Quotient.sound (RawACFormula.TreeIso.toRawTC h))

private theorem list_count_true_eq_length_iff (l : List Bool) :
    l.count true = l.length ↔ l.all id = true := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b with
    | false =>
      have hle := List.count_le_length (a := true) (l := t)
      simp only [List.count_cons, List.length_cons, List.all_cons, id_eq, Bool.false_and]
      have hbeq : (false == true) = false := rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      constructor
      · intro heq; omega
      · intro h; cases h
    | true =>
      simp only [List.count_cons, List.length_cons, List.all_cons, id_eq, Bool.true_and]
      have hbeq : (true == true) = true := rfl
      simp only [hbeq, ↓reduceIte, Nat.add_right_cancel_iff]
      exact ih

private theorem list_count_true_pos_iff (l : List Bool) :
    0 < l.count true ↔ l.any id = true := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih]

/-- `SymFormula.toTCFormula` preserves evaluation identically. -/
@[simp] theorem ACFormula.eval_toTCFormula {m : Nat} (Φ : ACFormula m) (x : Fin m → Bool) :
    Φ.toTCFormula.evalTC x = Φ.evalAC x := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (RawACFormula.toRawTC φ).eval tcGateEval x = φ.eval acGateEval x
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate op cs ih =>
      cases op <;> cases cs with
      | nil => simp [acGateEval]
      | cons c t =>
        simp only [RawACFormula.toRawTC, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          RawSymFormula.eval, tcGateEval, acGateEval, List.length_append, List.length_map,
          List.length_replicate, List.length_cons, Nat.add_sub_cancel, List.map_append,
          List.count_append, List.map_replicate, List.count_replicate, List.map_map]
        have hmap : (c :: t).map (fun a => (RawACFormula.toRawTC a).eval tcGateEval x) =
            (c :: t).map (fun a => a.eval acGateEval x) :=
          List.map_congr_left (fun a ha => ih a ha)
        rw [show (fun x_1 => RawSymFormula.eval tcGateEval x_1 x) ∘ RawACFormula.toRawTC =
            (fun a => (RawACFormula.toRawTC a).eval tcGateEval x) from rfl, hmap]
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        first
        | (rw [← list_count_true_eq_length_iff]
           have hle := List.count_le_length (a := true) (l := (c :: t).map (fun a => a.eval acGateEval x))
           have hbf : (false == true) = false := rfl
           simp only [List.length_map, List.length_cons, hbf, Bool.false_eq_true, ↓reduceIte,
             Nat.add_zero] at hle ⊢
           omega)
        | (rw [← list_count_true_pos_iff]
           have hbt : (true == true) = true := rfl
           simp only [hbt, ↓reduceIte]
           omega)

/-- `SymFormula.toTCFormula` preserves exact leaf size. -/
@[simp] theorem ACFormula.leafSize_toTCFormula {m : Nat} (Φ : ACFormula m) :
    Φ.toTCFormula.leafSize = Φ.leafSize := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (RawACFormula.toRawTC φ).leafSize = φ.leafSize
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate op cs ih =>
      cases op <;> cases cs with
      | nil => simp
      | cons c t =>
        simp only [RawACFormula.toRawTC, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          RawSymFormula.leafSize, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, smul_eq_mul, mul_zero, Nat.add_zero, List.map_map]
        congr 1; exact List.map_congr_left (fun a ha => ih a ha)

private theorem foldr_max_append (l₁ l₂ : List Nat) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

private theorem foldr_max_replicate_zero (k : Nat) :
    (List.replicate k 0).foldr max 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- `SymFormula.toTCFormula` never increases depth. -/
theorem ACFormula.depth_toTCFormula_le {m : Nat} (Φ : ACFormula m) :
    Φ.toTCFormula.depth ≤ Φ.depth := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (RawACFormula.toRawTC φ).depth ≤ φ.depth
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate op cs ih =>
      cases op <;> cases cs with
      | nil => simp
      | cons c t =>
        simp only [RawACFormula.toRawTC, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          RawSymFormula.depth, List.map_append, foldr_max_append, List.map_replicate,
          foldr_max_replicate_zero, Nat.max_zero]
        have hle : ((c :: t).map RawACFormula.toRawTC |>.map RawSymFormula.depth).foldr max 0 ≤
            ((c :: t).map RawSymFormula.depth).foldr max 0 := by
          rw [List.map_map, list_foldr_max_eq_fin_sup, list_foldr_max_eq_fin_sup]
          refine Finset.sup_le fun idx _ =>
            le_trans (ih _ (List.getElem_mem _))
              (Finset.le_sup (f := fun k : Fin (c :: t).length => ((c :: t)[k]).depth)
                (Finset.mem_univ idx))
        omega

/-- `SymFormula.toTCFormula` is `Equiv.Perm (Fin m)`-equivariant. -/
@[simp] theorem ACFormula.toTCFormula_smul {m : Nat} (π : Equiv.Perm (Fin m)) (Φ : ACFormula m) :
    (π • Φ).toTCFormula = π • Φ.toTCFormula := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change Quotient.mk _ (RawACFormula.toRawTC (φ.relab π)) =
      Quotient.mk _ ((RawACFormula.toRawTC φ).relab π)
    congr 1
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate op cs ih =>
      cases op <;> cases cs with
      | nil => simp
      | cons c t =>
        simp only [RawSymFormula.relab, RawACFormula.toRawTC, List.map_cons, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map, List.map_append,
          List.map_replicate, RawSymFormula.gate.injEq, true_and, List.append_cancel_right_eq,
          List.map_map]
        exact List.map_congr_left (fun a ha => ih a ha)

/-! ## Section 2: Permutation Actions, Stabilizers, and `Word_{G, k}` -/

/-- Left permutation action on Boolean input vectors `(π • x)_i = x_{π⁻¹ i}`. -/
def permActInput {m : Nat} (π : Equiv.Perm (Fin m)) (x : Fin m → Bool) : Fin m → Bool :=
  fun i => x (π⁻¹ i)

/-- Identity law for `permActInput`. -/
@[simp] theorem permActInput_one {m : Nat} (x : Fin m → Bool) : permActInput 1 x = x := rfl

/-- Composition law for `permActInput`. -/
@[simp] theorem permActInput_mul {m : Nat} (π₁ π₂ : Equiv.Perm (Fin m)) (x : Fin m → Bool) :
    permActInput (π₁ * π₂) x = permActInput π₁ (permActInput π₂ x) := by
  funext i; simp [permActInput]

/-- Left inverse cancellation for `permActInput`. -/
@[simp] theorem permActInput_inv_self {m : Nat} (π : Equiv.Perm (Fin m)) (x : Fin m → Bool) :
    permActInput π⁻¹ (permActInput π x) = x := by
  rw [← permActInput_mul, inv_mul_cancel, permActInput_one]

/-- Right inverse cancellation for `permActInput`. -/
@[simp] theorem permActInput_self_inv {m : Nat} (π : Equiv.Perm (Fin m)) (x : Fin m → Bool) :
    permActInput π (permActInput π⁻¹ x) = x := by
  rw [← permActInput_mul, mul_inv_cancel, permActInput_one]

/-- Equivariance of `SymFormula.evalWith` under relabeling and `permActInput`. -/
theorem SymFormula.evalWith_smul {Op : Type} {m : Nat} (opEval : Op → List Bool → Bool)
    (hperm : ∀ op {bs₁ bs₂ : List Bool}, bs₁.Perm bs₂ → opEval op bs₁ = opEval op bs₂)
    (π : Equiv.Perm (Fin m)) (Φ : SymFormula Op m) (x : Fin m → Bool) :
    (π • Φ).evalWith opEval hperm (permActInput π x) = Φ.evalWith opEval hperm x := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.relab π).eval opEval (permActInput π x) = φ.eval opEval x
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit i pol => simp [permActInput]
    | gate op cs ih =>
      simp only [RawSymFormula.relab, RawSymFormula.eval, List.map_map]
      congr 1; exact List.map_congr_left (fun c hc => ih c hc)

/-- Evaluation of `π • Φ` at `x` equals evaluation of `Φ` at `permActInput π⁻¹ x` (`TCFormula`). -/
theorem TCFormula.eval_smul_eq {m : Nat} (π : Equiv.Perm (Fin m)) (Φ : TCFormula m)
    (x : Fin m → Bool) : (π • Φ).evalTC x = Φ.evalTC (permActInput π⁻¹ x) := by
  have h := SymFormula.evalWith_smul tcGateEval tcGateEval_perm π Φ (permActInput π⁻¹ x)
  rwa [permActInput_self_inv] at h

/-- Evaluation of `π • Φ` at `x` equals evaluation of `Φ` at `permActInput π⁻¹ x` (`ACFormula`). -/
theorem ACFormula.eval_smul_eq {m : Nat} (π : Equiv.Perm (Fin m)) (Φ : ACFormula m)
    (x : Fin m → Bool) : (π • Φ).evalAC x = Φ.evalAC (permActInput π⁻¹ x) := by
  have h := SymFormula.evalWith_smul acGateEval acGateEval_perm π Φ (permActInput π⁻¹ x)
  rwa [permActInput_self_inv] at h

/-- Syntactic coordinate stabilizer `Stab_Q(i) = {q ∈ Q | q i = i}`. -/
def coordStab {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m))) (i : Fin m) : Subgroup Q where
  carrier := {q : Q | q.1 i = i}
  mul_mem' {a b} ha hb := by change (a.1 * b.1) i = i; rw [Equiv.Perm.mul_apply, hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := (Equiv.Perm.inv_eq_iff_eq).mpr ha.symm

/-- Syntactic `Q`-stabilizer `Stab_Q(Φ) = {q ∈ Q | q • Φ = Φ}` of any `SymFormula`. -/
def formulaStab {Op : Type} {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Φ : SymFormula Op m) : Subgroup Q where
  carrier := {q : Q | q.1 • Φ = Φ}
  mul_mem' {a b} ha hb := by change (a.1 * b.1) • Φ = Φ; rw [mul_smul, hb, ha]
  one_mem' := one_smul _ _
  inv_mem' {a} ha := by
    change a.1⁻¹ • Φ = Φ
    calc a.1⁻¹ • Φ = a.1⁻¹ • (a.1 • Φ) := by rw [ha]
      _ = (a.1⁻¹ * a.1) • Φ := by rw [← mul_smul]
      _ = Φ := by rw [inv_mul_cancel, one_smul]

/-- Predicate that a domain `Ω ⊆ {0, 1}^m` is invariant under `Q ≤ S_m`. -/
def IsDomainInvariant {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) : Prop :=
  ∀ q : Q, ∀ x ∈ Ω, permActInput q.1 x ∈ Ω

/-- Semantic `Q`-stabilizer `Stab_Q(f|_Ω)` of an arbitrary function `f : (Fin m → Bool) → α`. -/
def funcStab {m : Nat} {α : Type*} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω)
    (f : (Fin m → Bool) → α) : Subgroup Q where
  carrier := {q : Q | ∀ x ∈ Ω, f (permActInput q.1 x) = f x}
  mul_mem' {a b} ha hb x hx := by
    change f (permActInput (a.1 * b.1) x) = f x
    rw [permActInput_mul, ha _ (hΩ b x hx), hb x hx]
  one_mem' _ _ := by simp
  inv_mem' {a} ha x hx := by
    have h1 := ha (permActInput a.1⁻¹ x) (hΩ a⁻¹ x hx)
    change f (permActInput a.1⁻¹ x) = f x
    simpa [permActInput_self_inv] using h1.symm

/-- Family `B_{Q, Ω}` of `Q`-stabilizers of Boolean functions on `Ω`. -/
def BoolStabs {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) : Set (Subgroup Q) :=
  {K | ∃ f : (Fin m → Bool) → Bool, K = funcStab Q Ω hΩ f}

/-- Family `N_{Q, Ω}` of `Q`-stabilizers of `Nat`-valued functions on `Ω`. -/
def NatStabs {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) : Set (Subgroup Q) :=
  {L | ∃ f : (Fin m → Bool) → Nat, L = funcStab Q Ω hΩ f}

/-- Every Boolean-function stabilizer belongs to `NatStabs Q Ω`. -/
theorem boolStabs_subset_natStabs {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) :
    BoolStabs Q Ω hΩ ⊆ NatStabs Q Ω hΩ := by
  rintro K ⟨f, rfl⟩
  refine ⟨fun x => if f x then 1 else 0, ?_⟩
  ext q
  change (∀ x ∈ Ω, f (permActInput q.1 x) = f x) ↔
    (∀ x ∈ Ω, (if f (permActInput q.1 x) then 1 else 0) = (if f x then 1 else 0))
  refine ⟨fun h x hx => by rw [h x hx], fun h x hx => ?_⟩
  have h1 := h x hx
  cases hfx : f (permActInput q.1 x) <;> cases hfx' : f x <;> simp [hfx, hfx'] at h1 ⊢

/-- Syntactic stabilizer always refines semantic stabilizer: `Stab_Q(Φ) ≤ Stab_Q(⟦Φ⟧|_Ω)`. -/
theorem formulaStab_le_funcStab {m : Nat} (Q : Subgroup (Equiv.Perm (Fin m)))
    (Ω : Set (Fin m → Bool)) (hΩ : IsDomainInvariant Q Ω) (Φ : TCFormula m) :
    formulaStab Q Φ ≤ funcStab Q Ω hΩ Φ.evalTC := by
  intro q hq x _
  have hact : q.1 • Φ = Φ := hq
  calc Φ.evalTC (permActInput q.1 x)
      = (q.1 • Φ).evalTC (permActInput q.1 x) := by rw [hact]
    _ = Φ.evalTC x := SymFormula.evalWith_smul tcGateEval tcGateEval_perm q.1 Φ x

/-- Syntactic `P`-invariance predicate (`∀ π ∈ P, π • Φ = Φ`). -/
def SymFormula.IsInvariant {Op : Type} {m : Nat} (P : Subgroup (Equiv.Perm (Fin m)))
    (Φ : SymFormula Op m) : Prop :=
  ∀ π : Equiv.Perm (Fin m), π ∈ P → π • Φ = Φ

/-- `AC`-to-`TC` simulation preserves syntactic `P`-invariance. -/
theorem ACFormula.IsInvariant.toTCFormula {m : Nat} {P : Subgroup (Equiv.Perm (Fin m))}
    {Φ : ACFormula m} (h : Φ.IsInvariant P) : Φ.toTCFormula.IsInvariant P := by
  intro π hπ
  rw [← ACFormula.toTCFormula_smul, h π hπ]

/-! ### The Iterated Permutation Multiplication Problem `Word_{G, k}` -/

/-- Canonical variable bijection `Fin k × Fin n × Fin n ≃ Fin (k * n * n)`. -/
def wordVarEquiv (k n : Nat) : Fin k × Fin n × Fin n ≃ Fin (k * n * n) :=
  (Equiv.prodAssoc (Fin k) (Fin n) (Fin n)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finProdFinEquiv)

/-- Entry `(a, b)` of the permutation matrix `M(g)` (`1` iff `a = g b`). -/
def permMatrix {n : Nat} (g : Equiv.Perm (Fin n)) (a b : Fin n) : Bool :=
  decide (a = g b)

/-- Encodes a `k`-tuple of permutations `M : Fin k → S_n` as a Boolean vector in `{0, 1}^{k n^2}`. -/
def wordInput {k n : Nat} (M : Fin k → Equiv.Perm (Fin n)) : Fin (k * n * n) → Bool :=
  fun idx =>
    let p := (wordVarEquiv k n).symm idx
    permMatrix (M p.1) p.2.1 p.2.2

/-- Evaluating `wordInput M` at `wordVarEquiv k n (j, a, b)` yields `decide (a = M j b)`. -/
@[simp] theorem wordInput_apply {k n : Nat} (M : Fin k → Equiv.Perm (Fin n))
    (j : Fin k) (a b : Fin n) :
    wordInput M (wordVarEquiv k n (j, a, b)) = decide (a = M j b) := by
  simp [wordInput, permMatrix]

/-- Domain `Ω = G^k ⊆ {0, 1}^{k n^2}` for a permutation group `G ≤ S_n`. -/
def wordDomain {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    Set (Fin (k * n * n) → Bool) :=
  {x | ∃ M : Fin k → G, x = wordInput (fun j => (M j).1)}

/-- Iterated product `M_0 * M_1 * ... * M_{k-1}` of a `k`-tuple of permutations. -/
def wordPermProd {k n : Nat} (M : Fin k → Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (List.ofFn M).prod

/-- `(u₀, uₖ)`-entry of the iterated matrix product `M_0 · ... · M_{k-1}`. -/
def wordFnEntry {k n : Nat} (u₀ uₖ : Fin n) (M : Fin k → Equiv.Perm (Fin n)) : Bool :=
  decide (u₀ = wordPermProd M uₖ)

/-- Standard length-`k` word problem `Word_{G, k}`: `(0, 0)`-entry of `M_0 · ... · M_{k-1}`. -/
def wordFn {k n : Nat} [NeZero n] (M : Fin k → Equiv.Perm (Fin n)) : Bool :=
  wordFnEntry 0 0 M

/-- Full `(k + 1)`-boundary permutation action on `Fin (k * n * n)`: `(h_0, ..., h_k)` maps
`(j, a, b) ↦ (j, h_j a, h_{j+1} b)`. -/
def fullShiftPerm {k n : Nat} (h : Fin (k + 1) → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (k * n * n)) :=
  (wordVarEquiv k n).permCongr
    { toFun := fun p => (p.1, h p.1.castSucc p.2.1, h p.1.succ p.2.2)
      invFun := fun p => (p.1, (h p.1.castSucc)⁻¹ p.2.1, (h p.1.succ)⁻¹ p.2.2)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }

/-- Evaluation of `fullShiftPerm h` on `wordVarEquiv k n (j, a, b)`. -/
@[simp] theorem fullShiftPerm_apply {k n : Nat} (h : Fin (k + 1) → Equiv.Perm (Fin n))
    (j : Fin k) (a b : Fin n) :
    fullShiftPerm h (wordVarEquiv k n (j, a, b)) =
      wordVarEquiv k n (j, h j.castSucc a, h j.succ b) := by
  simp [fullShiftPerm]

/-- `fullShiftPerm h` acts on `wordInput M` by conjugating each matrix `M_j` to
`h_j * M_j * h_{j+1}⁻¹`. -/
theorem permActInput_fullShiftPerm {k n : Nat} (h : Fin (k + 1) → Equiv.Perm (Fin n))
    (M : Fin k → Equiv.Perm (Fin n)) :
    permActInput (fullShiftPerm h) (wordInput M) =
      wordInput (fun j => h j.castSucc * M j * (h j.succ)⁻¹) := by
  funext idx
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  have hinv : (fullShiftPerm h)⁻¹ (wordVarEquiv k n (j, a, b)) =
      wordVarEquiv k n (j, (h j.castSucc)⁻¹ a, (h j.succ)⁻¹ b) := by
    apply (fullShiftPerm h).injective
    simp [fullShiftPerm_apply]
  simp only [permActInput, hinv, wordInput_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Equiv.Perm.mul_apply]
  exact ⟨fun heq => by rw [← heq]; simp, fun heq => by simp [heq]⟩

/-- Telescoping product law:
`∏_{j=0}^{k-1} (h_j * M_j * h_{j+1}⁻¹) = h_0 * (∏_{j=0}^{k-1} M_j) * h_k⁻¹`. -/
theorem wordPermProd_fullShift {k n : Nat} (h : Fin (k + 1) → Equiv.Perm (Fin n))
    (M : Fin k → Equiv.Perm (Fin n)) :
    wordPermProd (fun j => h j.castSucc * M j * (h j.succ)⁻¹) =
      h 0 * wordPermProd M * (h (Fin.last k))⁻¹ := by
  induction k with
  | zero => simp [wordPermProd, Fin.last]
  | succ k ih =>
    have hsplit : ∀ (f : Fin (k + 1) → Equiv.Perm (Fin n)),
        wordPermProd f = f 0 * wordPermProd (fun j : Fin k => f j.succ) := fun f => by
      simp [wordPermProd, List.ofFn_succ]
    rw [hsplit, hsplit M]
    have htail := ih (fun j : Fin (k + 1) => h j.succ) (fun j : Fin k => M j.succ)
    change h 0 * M 0 * (h 1)⁻¹ *
        wordPermProd (fun j : Fin k => h j.succ.castSucc * M j.succ * (h j.succ.succ)⁻¹) = _
    have hcast : (fun j : Fin k => h j.succ.castSucc * M j.succ * (h j.succ.succ)⁻¹) =
        (fun j : Fin k => h j.castSucc.succ * M j.succ * (h j.succ.succ)⁻¹) := rfl
    rw [hcast, htail]
    have h1 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [h1, hlast]; group

/-- Extends interior symmetries `h : Fin (k - 1) → S_n` by `1` at endpoints `0` and `k`. -/
def extendBoundaryOnes {k n : Nat} (h : Fin (k - 1) → Equiv.Perm (Fin n)) :
    Fin (k + 1) → Equiv.Perm (Fin n) :=
  fun i => if _ : i.1 = 0 then 1 else if hk : i.1 < k then h ⟨i.1 - 1, by omega⟩ else 1

/-- Shifted-diagonal permutation on `Fin (k * n * n)` induced by `h : Fin (k - 1) → S_n`. -/
def shiftedDiagPerm {k n : Nat} (h : Fin (k - 1) → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (k * n * n)) :=
  fullShiftPerm (extendBoundaryOnes h)

/-- Shifted-diagonal group homomorphism `(Fin (k - 1) → G) →* Equiv.Perm (Fin (k * n * n))`. -/
def shiftedDiagHom {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    (Fin (k - 1) → G) →* Equiv.Perm (Fin (k * n * n)) where
  toFun h := shiftedDiagPerm (fun i => (h i).1)
  map_one' := by
    ext idx
    obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
    simp only [shiftedDiagPerm, fullShiftPerm_apply, extendBoundaryOnes, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> rfl
  map_mul' h₁ h₂ := by
    ext idx
    obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
    simp only [shiftedDiagPerm, Equiv.Perm.mul_apply, fullShiftPerm_apply, extendBoundaryOnes]
    split_ifs <;> simp

/-- Shifted-diagonal invariance subgroup `G^{k-1} ≤ S_{k n^2}`. -/
def shiftedDiagGroup {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    Subgroup (Equiv.Perm (Fin (k * n * n))) where
  carrier := Set.range (shiftedDiagHom G k)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
  one_mem' := ⟨1, map_one _⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv _ a⟩

/-- Subgroup monotonicity: `H ≤ G` implies `shiftedDiagGroup H k ≤ shiftedDiagGroup G k`. -/
theorem shiftedDiagGroup_mono {n : Nat} {H G : Subgroup (Equiv.Perm (Fin n))} (hHG : H ≤ G)
    (k : Nat) : shiftedDiagGroup H k ≤ shiftedDiagGroup G k := by
  rintro _ ⟨h, rfl⟩; exact ⟨fun i => ⟨(h i).1, hHG (h i).2⟩, rfl⟩

/-- `wordDomain G k` is invariant under `shiftedDiagGroup G k`. -/
theorem wordDomain_shiftedDiag_invariant {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    IsDomainInvariant (shiftedDiagGroup G k) (wordDomain G k) := by
  rintro ⟨_, ⟨h, rfl⟩⟩ _ ⟨M, rfl⟩
  have hmem : ∀ i : Fin (k + 1), extendBoundaryOnes (fun r => (h r).1) i ∈ G := by
    intro i; simp only [extendBoundaryOnes]; split_ifs
    · exact G.one_mem
    · exact (h _).2
    · exact G.one_mem
  exact ⟨fun j => ⟨_, G.mul_mem (G.mul_mem (hmem _) (M j).2) (G.inv_mem (hmem _))⟩,
    permActInput_fullShiftPerm _ _⟩

/-- `wordPermProd` is invariant under every shifted-diagonal symmetry. -/
theorem wordPermProd_shiftedDiag {k n : Nat} (h : Fin (k - 1) → Equiv.Perm (Fin n))
    (M : Fin k → Equiv.Perm (Fin n)) :
    wordPermProd (fun j => extendBoundaryOnes h j.castSucc * M j *
      (extendBoundaryOnes h j.succ)⁻¹) = wordPermProd M := by
  rw [wordPermProd_fullShift]
  have h0 : extendBoundaryOnes h 0 = 1 := by simp [extendBoundaryOnes]
  have hk : extendBoundaryOnes h (Fin.last k) = 1 := by
    simp only [extendBoundaryOnes, Fin.val_last]; split_ifs <;> first | rfl | omega
  rw [h0, hk]; simp

/-! ## Section 3: Matching `S_n^{k-1}`-Invariant Upper Bounds (`Lemma 7` & `Corollary 8`) -/

/-- Shifts an `ACFormula` on `ℓ * n * n` variables into block `j : Fin b` of `(b * ℓ) * n * n`
variables. -/
def embedBlock {b ℓ n : Nat} (j : Fin b) :
    ACFormula (ℓ * n * n) → ACFormula ((b * ℓ) * n * n) :=
  SymFormula.substLit fun idx pol =>
    let p := (wordVarEquiv ℓ n).symm idx
    .lit (wordVarEquiv (b * ℓ) n (⟨j.1 * ℓ + p.1.1, by
      have h2 : (j.1 + 1) * ℓ ≤ b * ℓ := Nat.mul_le_mul_right ℓ j.2
      rw [Nat.add_mul, Nat.one_mul] at h2; omega⟩, p.2.1, p.2.2)) pol

/-- Slices a `b * ℓ`-tuple of permutations to block `j : Fin b`. -/
def slicePermBlock {b ℓ n : Nat} (M : Fin (b * ℓ) → Equiv.Perm (Fin n)) (j : Fin b) :
    Fin ℓ → Equiv.Perm (Fin n) :=
  fun r => M ⟨j.1 * ℓ + r.1, by
    have h1 : (j.1 + 1) * ℓ ≤ b * ℓ := Nat.mul_le_mul_right ℓ j.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Slices a `(b * ℓ + 1)`-tuple of boundary permutations to block `j : Fin b`. -/
def sliceBoundaryBlock {b ℓ n : Nat} (h : Fin (b * ℓ + 1) → Equiv.Perm (Fin n)) (j : Fin b) :
    Fin (ℓ + 1) → Equiv.Perm (Fin n) :=
  fun r => h ⟨j.1 * ℓ + r.1, by
    have h1 : (j.1 + 1) * ℓ ≤ b * ℓ := Nat.mul_le_mul_right ℓ j.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Product of `b * ℓ` permutations factors as the product of its `b` block products. -/
theorem wordPermProd_mul_blocks {b ℓ n : Nat} (M : Fin (b * ℓ) → Equiv.Perm (Fin n)) :
    wordPermProd M = wordPermProd (fun j : Fin b => wordPermProd (slicePermBlock M j)) := by
  induction b with
  | zero => simp [wordPermProd]
  | succ b ih =>
    have hlen : (b + 1) * ℓ = ℓ + b * ℓ := by ring
    let M' : Fin (ℓ + b * ℓ) → Equiv.Perm (Fin n) := fun i => M (Fin.cast hlen.symm i)
    have hcast_prod : wordPermProd M = wordPermProd M' := by
      unfold wordPermProd; congr 1
      refine List.ext_getElem (by simp [hlen]) fun i _ _ => by simp [M']
    have hsplit : wordPermProd M' =
        wordPermProd (fun r : Fin ℓ => M' (Fin.castAdd (b * ℓ) r)) *
        wordPermProd (fun r : Fin (b * ℓ) => M' (Fin.natAdd ℓ r)) := by
      unfold wordPermProd; rw [← List.prod_append]; congr 1
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · simp [Fin.castAdd]
      · simp only [Fin.natAdd]; congr 1; apply Fin.ext; simp; omega
    rw [hcast_prod, hsplit]
    have h0 : (fun r : Fin ℓ => M' (Fin.castAdd (b * ℓ) r)) = slicePermBlock M 0 := by
      funext r
      simp only [M', slicePermBlock, Fin.castAdd, Fin.val_zero, zero_mul, zero_add]
      congr 1
    have htail_eq : ∀ j : Fin b,
        slicePermBlock (fun r : Fin (b * ℓ) => M' (Fin.natAdd ℓ r)) j = slicePermBlock M j.succ := by
      intro j; funext r
      simp only [M', slicePermBlock, Fin.natAdd, Fin.val_succ]
      congr 1; apply Fin.ext; simp; ring
    rw [h0, ih (fun r : Fin (b * ℓ) => M' (Fin.natAdd ℓ r))]
    simp_rw [htail_eq]; simp [wordPermProd, List.ofFn_succ]

/-- `embedBlock` preserves evaluation against `slicePermBlock`. -/
theorem ACFormula.eval_embedBlock {b ℓ n : Nat} (j : Fin b)
    (M : Fin (b * ℓ) → Equiv.Perm (Fin n)) (Φ : ACFormula (ℓ * n * n)) :
    (embedBlock j Φ).evalAC (wordInput M) = Φ.evalAC (wordInput (slicePermBlock M j)) := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit _).eval acGateEval (wordInput M) =
      φ.eval acGateEval (wordInput (slicePermBlock M j))
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit idx pol =>
      obtain ⟨⟨r, a, c⟩, rfl⟩ := (wordVarEquiv ℓ n).surjective idx
      simp only [RawSymFormula.substLit, RawSymFormula.eval, Equiv.symm_apply_apply,
        wordInput_apply, slicePermBlock]
      rfl
    | gate op cs ih =>
      cases op <;> (
        simp only [RawSymFormula.substLit, RawSymFormula.eval, acGateEval, List.map_map]
        congr 1; exact List.map_congr_left (fun c hc => ih c hc))

/-- `embedBlock` preserves exact leaf size. -/
@[simp] theorem ACFormula.leafSize_embedBlock {b ℓ n : Nat} (j : Fin b)
    (Φ : ACFormula (ℓ * n * n)) : (embedBlock j Φ).leafSize = Φ.leafSize := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit _).leafSize = φ.leafSize
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.leafSize, List.map_map]
      congr 1; exact List.map_congr_left (fun c hc => ih c hc)

/-- `embedBlock` preserves exact depth. -/
@[simp] theorem ACFormula.depth_embedBlock {b ℓ n : Nat} (j : Fin b)
    (Φ : ACFormula (ℓ * n * n)) : (embedBlock j Φ).depth = Φ.depth := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit _).depth = φ.depth
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ => simp
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.depth, List.map_map]
      congr 2; exact List.map_congr_left (fun c hc => ih c hc)

/-- `embedBlock` intertwines `fullShiftPerm h` with `fullShiftPerm (sliceBoundaryBlock h j)`. -/
theorem ACFormula.smul_embedBlock {b ℓ n : Nat} (j : Fin b)
    (h : Fin (b * ℓ + 1) → Equiv.Perm (Fin n)) (Φ : ACFormula (ℓ * n * n)) :
    fullShiftPerm h • embedBlock j Φ =
      embedBlock j (fullShiftPerm (sliceBoundaryBlock h j) • Φ) := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change Quotient.mk _ ((φ.substLit _).relab (fullShiftPerm h)) =
      Quotient.mk _ ((φ.relab (fullShiftPerm (sliceBoundaryBlock h j))).substLit _)
    congr 1
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit idx pol =>
      obtain ⟨⟨r, a, c⟩, rfl⟩ := (wordVarEquiv ℓ n).surjective idx
      simp only [RawSymFormula.substLit, RawSymFormula.relab, fullShiftPerm_apply,
        Equiv.symm_apply_apply, sliceBoundaryBlock, RawSymFormula.lit.injEq, and_true]
      refine congrArg (wordVarEquiv (b * ℓ) n) (Prod.ext rfl (Prod.ext rfl ?_))
      congr 2
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.relab, RawSymFormula.gate.injEq,
        true_and, List.map_map]
      exact List.map_congr_left (fun c hc => ih c hc)

/-- Extends interior path endpoints `v : Fin (b - 1) → Fin n` with fixed endpoints `u₀, uₖ`. -/
def pathEndpoint {b n : Nat} (hb : 1 ≤ b) (u₀ uₖ : Fin n)
    (v : Fin (b - 1) → Fin n) (i : Fin (b + 1)) : Fin n :=
  if _ : i.1 = 0 then u₀ else if hk : i.1 < b then v ⟨i.1 - 1, by omega⟩ else uₖ

/-- Existential path characterization of `wordFnEntry`. -/
theorem exists_pathEndpoint_iff_wordFnEntry {b n : Nat} (hb : 1 ≤ b) (u₀ uₖ : Fin n)
    (M : Fin b → Equiv.Perm (Fin n)) :
    (∃ v : Fin (b - 1) → Fin n,
      ∀ j : Fin b, pathEndpoint hb u₀ uₖ v j.castSucc = M j (pathEndpoint hb u₀ uₖ v j.succ)) ↔
    wordFnEntry u₀ uₖ M = true := by
  simp only [wordFnEntry, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv⟩
    have hstep : ∀ (t : Nat), t ≤ b →
        pathEndpoint hb u₀ uₖ v ⟨b - t, by omega⟩ =
          ((List.ofFn M).drop (b - t)).prod uₖ := by
      intro t
      induction t with
      | zero =>
        intro _
        have hdrop0 : (List.ofFn M).drop b = [] := List.drop_of_length_le (by simp)
        simp only [Nat.sub_zero, hdrop0, List.prod_nil, Equiv.Perm.coe_one, id_eq, pathEndpoint]
        split_ifs <;> first | rfl | omega
      | succ t iht =>
        intro ht
        let j : Fin b := ⟨b - (t + 1), by omega⟩
        have hj := hv j
        have hsucc : j.succ = ⟨b - t, by omega⟩ := Fin.ext (by simp [j]; omega)
        have hcast : j.castSucc = ⟨b - (t + 1), by omega⟩ := rfl
        rw [hcast, hsucc, iht (by omega)] at hj
        rw [hj]
        have hdrop : (List.ofFn M).drop (b - (t + 1)) = M j :: (List.ofFn M).drop (b - t) := by
          have h1 : b - t = (b - (t + 1)) + 1 := by omega
          rw [h1, List.drop_eq_getElem_cons (by simp; omega)]; simp [j]
        rw [hdrop, List.prod_cons, Equiv.Perm.mul_apply]
    have h0 := hstep b le_rfl
    simp only [Nat.sub_self, List.drop_zero] at h0
    have he0 : pathEndpoint hb u₀ uₖ v ⟨0, by omega⟩ = u₀ := by simp [pathEndpoint]
    rw [← he0]; exact h0
  · intro heq
    refine ⟨fun r => ((List.ofFn M).drop (r.1 + 1)).prod uₖ, fun j => ?_⟩
    have hdrop : (List.ofFn M).drop j.1 = M j :: (List.ofFn M).drop (j.1 + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]; simp
    have hl : pathEndpoint hb u₀ uₖ (fun r => ((List.ofFn M).drop (r.1 + 1)).prod uₖ) j.castSucc =
        ((List.ofFn M).drop j.1).prod uₖ := by
      simp only [pathEndpoint, Fin.val_castSucc]
      split_ifs with h0 hk
      · rw [h0, List.drop_zero]; exact heq
      · simp [show j.1 - 1 + 1 = j.1 by omega]
      · omega
    have hr : pathEndpoint hb u₀ uₖ (fun r => ((List.ofFn M).drop (r.1 + 1)).prod uₖ) j.succ =
        ((List.ofFn M).drop (j.1 + 1)).prod uₖ := by
      simp only [pathEndpoint, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte]
      by_cases hk : j.1 + 1 < b
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        have hdrop0 : (List.ofFn M).drop b = [] := List.drop_of_length_le (by simp)
        rw [show j.1 + 1 = b by omega, hdrop0]; rfl
    rw [hl, hr, hdrop, List.prod_cons, Equiv.Perm.mul_apply]

/-- Embeds `Fin (b - 1)` into `Fin b` when `1 ≤ b`. -/
def finPredToFin {b : Nat} (hb : 1 ≤ b) (j : Fin (b - 1)) : Fin b := ⟨j.1, by omega⟩

/-- Universal implication characterization of `wordFnEntry`. -/
theorem forall_pathEndpoint_iff_wordFnEntry {b n : Nat} (hb : 1 ≤ b) (u₀ uₖ : Fin n)
    (M : Fin b → Equiv.Perm (Fin n)) :
    (∀ v : Fin (b - 1) → Fin n,
      (∃ j : Fin (b - 1),
        pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc ≠
          M (finPredToFin hb j) (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)) ∨
      pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩ = M ⟨b - 1, by omega⟩ uₖ) ↔
    wordFnEntry u₀ uₖ M = true := by
  constructor
  · intro hall
    rw [← exists_pathEndpoint_iff_wordFnEntry hb u₀ uₖ M]
    let pref : Nat → Fin n := fun t => Nat.rec u₀ (fun s acc =>
      if hs : s < b then (M ⟨s, hs⟩)⁻¹ acc else acc) t
    let v : Fin (b - 1) → Fin n := fun r => pref (r.1 + 1)
    have hpref_step : ∀ j : Fin (b - 1),
        pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc =
          M (finPredToFin hb j) (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ) := by
      intro j
      have hl : pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc = pref j.1 := by
        simp only [pathEndpoint, Fin.val_castSucc, finPredToFin]
        by_cases h0 : j.1 = 0
        · simp [h0]; rfl
        · have hk : j.1 < b := by omega
          simp [h0, hk, v, show j.1 - 1 + 1 = j.1 by omega]
      have hr : pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ = pref (j.1 + 1) := by
        have hk : j.1 + 1 < b := by omega
        simp [pathEndpoint, finPredToFin, hk, v]
      rw [hl, hr]
      have hsucc_pref : pref (j.1 + 1) = (M (finPredToFin hb j))⁻¹ (pref j.1) := by
        simp [pref, finPredToFin, show j.1 < b by omega]
      rw [hsucc_pref]; simp
    refine ⟨v, fun j => ?_⟩
    by_cases hlt : j.1 < b - 1
    · have hj_eq : finPredToFin hb ⟨j.1, hlt⟩ = j := Fin.ext rfl
      simpa [hj_eq] using hpref_step ⟨j.1, hlt⟩
    · have hjval : j.1 = b - 1 := by omega
      have hj : j = ⟨b - 1, by omega⟩ := Fin.ext hjval
      rw [hj]
      rcases hall v with ⟨r, hr⟩ | hlast
      · exact absurd (hpref_step r) hr
      · have hsucc : pathEndpoint hb u₀ uₖ v (⟨b - 1, by omega⟩ : Fin b).succ = uₖ := by
          have hnotlt : ¬ (b - 1 + 1 < b) := by omega
          simp [pathEndpoint, hnotlt]
        rw [hsucc]; exact hlast
  · intro hword v
    rw [← exists_pathEndpoint_iff_wordFnEntry hb u₀ uₖ M] at hword
    rcases hword with ⟨v', hv'⟩
    by_cases hne : ∃ j : Fin (b - 1),
        pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc ≠
          M (finPredToFin hb j) (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)
    · exact Or.inl hne
    · refine Or.inr ?_
      push Not at hne
      have heq_prefix : ∀ (t : Nat) (ht : t ≤ b - 1),
          pathEndpoint hb u₀ uₖ v ⟨t, by omega⟩ = pathEndpoint hb u₀ uₖ v' ⟨t, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; simp [pathEndpoint]
        | succ t iht =>
          intro ht
          have h1 := hne ⟨t, by omega⟩
          have h2 := hv' ⟨t, by omega⟩
          have hprev := iht (by omega)
          change pathEndpoint hb u₀ uₖ v ⟨t, by omega⟩ =
            M ⟨t, by omega⟩ (pathEndpoint hb u₀ uₖ v ⟨t + 1, by omega⟩) at h1
          change pathEndpoint hb u₀ uₖ v' ⟨t, by omega⟩ =
            M ⟨t, by omega⟩ (pathEndpoint hb u₀ uₖ v' ⟨t + 1, by omega⟩) at h2
          rw [hprev] at h1
          exact (M ⟨t, by omega⟩).injective (h1.symm.trans h2)
      have hlast := hv' ⟨b - 1, by omega⟩
      have hsucc : pathEndpoint hb u₀ uₖ v' (⟨b - 1, by omega⟩ : Fin b).succ = uₖ := by
        have hnotlt : ¬ (b - 1 + 1 < b) := by omega
        simp [pathEndpoint, hnotlt]
      rw [heq_prefix (b - 1) le_rfl]; rw [hsucc] at hlast; exact hlast

private theorem multiset_map_bijective_eq {α β : Type*} [Fintype α]
    (e : α ≃ α) (f : α → β) :
    Finset.univ.val.map (fun a => f (e a)) = Finset.univ.val.map f := by
  have h1 : Finset.univ.val.map e = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  calc Finset.univ.val.map (fun a => f (e a))
      = (Finset.univ.val.map e).map f := by rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map f := by rw [h1]

private theorem multiset_sum_const_map {α : Type*} [Fintype α] (f : α → Nat) (c : Nat)
    (hc : ∀ a, f a = c) : (Finset.univ.val.map f).sum = Fintype.card α * c := by
  have h : Finset.univ.val.map f = Multiset.replicate (Fintype.card α) c := by
    calc Finset.univ.val.map f
        = Finset.univ.val.map (fun _ => c) := Multiset.map_congr rfl (fun a _ => hc a)
      _ = Multiset.replicate Finset.univ.val.card c := Multiset.map_const' _ _
      _ = Multiset.replicate (Fintype.card α) c := rfl
  rw [h, Multiset.sum_replicate, smul_eq_mul]

/-- Base-level `Σ_2` child multiset for `Word_{S_n, b}^{(u₀, uₖ)}`. -/
noncomputable def lemma7BaseSig (b n : Nat) (hb : 1 ≤ b) (u₀ uₖ : Fin n) :
    Multiset (ACFormula (b * n * n)) :=
  Finset.univ.val.map fun (v : Fin (b - 1) → Fin n) =>
    SymFormula.gate ACGate.and <| Finset.univ.val.map fun (j : Fin b) =>
      SymFormula.lit (wordVarEquiv b n
        (j, pathEndpoint hb u₀ uₖ v j.castSucc, pathEndpoint hb u₀ uₖ v j.succ)) true

/-- Base-level `Π_2` child multiset for `Word_{S_n, b}^{(u₀, uₖ)}`. -/
noncomputable def lemma7BasePi (b n : Nat) (hb : 1 ≤ b) (u₀ uₖ : Fin n) :
    Multiset (ACFormula (b * n * n)) :=
  Finset.univ.val.map fun (v : Fin (b - 1) → Fin n) =>
    SymFormula.gate ACGate.or <|
      (Finset.univ.val.map fun (j : Fin (b - 1)) =>
        SymFormula.lit (wordVarEquiv b n
          (finPredToFin hb j, pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc,
           pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)) false) +
      {SymFormula.lit (wordVarEquiv b n
        (⟨b - 1, by omega⟩, pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩, uₖ)) true}

/-- Inductive `Σ`-step combining `b` blocks of length `ℓ` via flattened `Π`-children. -/
noncomputable def lemma7StepSig (b ℓ n : Nat) (hb : 1 ≤ b)
    (recPi : Fin n → Fin n → Multiset (ACFormula (ℓ * n * n))) (u₀ uₖ : Fin n) :
    Multiset (ACFormula ((b * ℓ) * n * n)) :=
  Finset.univ.val.map fun (v : Fin (b - 1) → Fin n) =>
    SymFormula.gate ACGate.and <| Finset.univ.val.bind fun (j : Fin b) =>
      (recPi (pathEndpoint hb u₀ uₖ v j.castSucc) (pathEndpoint hb u₀ uₖ v j.succ)).map
        (embedBlock j)

/-- Inductive `Π`-step combining `b - 1` negated `Π`-blocks and one `Σ`-block via flattened
`or`-children. -/
noncomputable def lemma7StepPi (b ℓ n : Nat) (hb : 1 ≤ b)
    (recSig recPi : Fin n → Fin n → Multiset (ACFormula (ℓ * n * n))) (u₀ uₖ : Fin n) :
    Multiset (ACFormula ((b * ℓ) * n * n)) :=
  Finset.univ.val.map fun (v : Fin (b - 1) → Fin n) =>
    SymFormula.gate ACGate.or <|
      (Finset.univ.val.bind fun (j : Fin (b - 1)) =>
        (recPi (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc)
          (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)).map
          (fun Φ => (embedBlock (finPredToFin hb j) Φ).neg)) +
      (recSig (pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩) uₖ).map
        (embedBlock ⟨b - 1, by omega⟩)

/-- Cast-free specification bundle for a pair `(sig, pi)` of depth-`(d+1)` child multisets
computing `Word_{S_n, k}^{(u₀, uₖ)}` with leaf size `sz` and full `(k+1)`-boundary equivariance. -/
def Lemma7LayerValid (k n d sz : Nat)
    (sig pi : Fin n → Fin n → Multiset (ACFormula (k * n * n))) : Prop :=
  (∀ u₀ uₖ (M : Fin k → Equiv.Perm (Fin n)),
    (SymFormula.gate ACGate.or (sig u₀ uₖ)).evalAC (wordInput M) = wordFnEntry u₀ uₖ M ∧
    (SymFormula.gate ACGate.and (pi u₀ uₖ)).evalAC (wordInput M) = wordFnEntry u₀ uₖ M) ∧
  (∀ u₀ uₖ,
    (∀ Φ ∈ sig u₀ uₖ, Φ.depth ≤ d) ∧ (∀ Φ ∈ pi u₀ uₖ, Φ.depth ≤ d)) ∧
  (∀ u₀ uₖ,
    (SymFormula.gate ACGate.or (sig u₀ uₖ)).leafSize = sz ∧
    (SymFormula.gate ACGate.and (pi u₀ uₖ)).leafSize = sz) ∧
  (∀ u₀ uₖ (h : Fin (k + 1) → Equiv.Perm (Fin n)),
    (sig u₀ uₖ).map (fullShiftPerm h • ·) = sig (h 0 u₀) (h (Fin.last k) uₖ) ∧
    (pi u₀ uₖ).map (fullShiftPerm h • ·) = pi (h 0 u₀) (h (Fin.last k) uₖ))

/-- Base-case validity (`d = 1`, `k = b`, `sz = b * n ^ (b - 1)`) for `lemma7BaseSig/Pi`. -/
theorem lemma7Base_valid (b n : Nat) (hb : 1 ≤ b) :
    Lemma7LayerValid b n 1 (b * n ^ (b - 1))
      (lemma7BaseSig b n hb) (lemma7BasePi b n hb) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u₀ uₖ M
    constructor
    · rw [Bool.eq_iff_iff, ACFormula.eval_gate_or]
      simp only [lemma7BaseSig, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        exists_exists_eq_and, ACFormula.eval_gate_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      have hlit : ∀ v j,
          (SymFormula.lit (wordVarEquiv b n
            (j, pathEndpoint hb u₀ uₖ v j.castSucc, pathEndpoint hb u₀ uₖ v j.succ)) true :
            ACFormula (b * n * n)).evalAC (wordInput M) = true ↔
          pathEndpoint hb u₀ uₖ v j.castSucc = M j (pathEndpoint hb u₀ uₖ v j.succ) := fun v j => by
        simp [SymFormula.evalAC_lit]
      simp_rw [hlit]
      exact exists_pathEndpoint_iff_wordFnEntry hb u₀ uₖ M
    · rw [Bool.eq_iff_iff, ACFormula.eval_gate_and]
      simp only [lemma7BasePi, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, ACFormula.eval_gate_or, Multiset.mem_add,
        Multiset.mem_singleton]
      have hbody : ∀ v,
          (∃ Ψ, ((∃ j : Fin (b - 1),
            SymFormula.lit (wordVarEquiv b n
              (finPredToFin hb j, pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc,
               pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)) false = Ψ) ∨
            Ψ = SymFormula.lit (wordVarEquiv b n
              (⟨b - 1, by omega⟩, pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩, uₖ)) true) ∧
            Ψ.evalAC (wordInput M) = true) ↔
          ((∃ j : Fin (b - 1),
            pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc ≠
              M (finPredToFin hb j) (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)) ∨
            pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩ = M ⟨b - 1, by omega⟩ uₖ) := by
        intro v
        constructor
        · rintro ⟨Ψ, (⟨j, rfl⟩ | rfl), htrue⟩
          · refine Or.inl ⟨j, ?_⟩
            simpa [SymFormula.evalAC_lit] using htrue
          · refine Or.inr ?_
            simpa [SymFormula.evalAC_lit] using htrue
        · rintro (⟨j, hne⟩ | heq)
          · refine ⟨_, Or.inl ⟨j, rfl⟩, ?_⟩
            simpa [SymFormula.evalAC_lit] using hne
          · refine ⟨_, Or.inr rfl, ?_⟩
            simpa [SymFormula.evalAC_lit] using heq
      simp_rw [hbody]
      exact forall_pathEndpoint_iff_wordFnEntry hb u₀ uₖ M
  · intro u₀ uₖ
    constructor
    · intro Φ hΦ
      rcases Multiset.mem_map.mp hΦ with ⟨v, _, rfl⟩
      refine SymFormula.depth_gate_le ACGate.and _ 0 fun Ψ hΨ => ?_
      rcases Multiset.mem_map.mp hΨ with ⟨j, _, rfl⟩; simp
    · intro Φ hΦ
      rcases Multiset.mem_map.mp hΦ with ⟨v, _, rfl⟩
      refine SymFormula.depth_gate_le ACGate.or _ 0 fun Ψ hΨ => ?_
      rcases Multiset.mem_add.mp hΨ with h1 | h2
      · rcases Multiset.mem_map.mp h1 with ⟨j, _, rfl⟩; simp
      · rw [Multiset.mem_singleton.mp h2]; simp
  · intro u₀ uₖ
    constructor
    · rw [SymFormula.leafSize_gate, lemma7BaseSig, Multiset.map_map]
      rw [multiset_sum_const_map _ b]
      · simp [Fintype.card_pi, Nat.mul_comm]
      · intro v
        simp only [Function.comp_apply, SymFormula.leafSize_gate, Multiset.map_map]
        rw [multiset_sum_const_map _ 1 (fun _ => by simp)]; simp
    · rw [SymFormula.leafSize_gate, lemma7BasePi, Multiset.map_map]
      rw [multiset_sum_const_map _ b]
      · simp [Fintype.card_pi, Nat.mul_comm]
      · intro v
        simp only [Function.comp_apply, SymFormula.leafSize_gate, Multiset.map_add,
          Multiset.sum_add, Multiset.map_map, Multiset.map_singleton, Multiset.sum_singleton]
        rw [multiset_sum_const_map _ 1 (fun _ => by simp)]
        simp only [Fintype.card_fin, mul_one, SymFormula.leafSize_lit]; omega
  · intro u₀ uₖ h
    let eV : (Fin (b - 1) → Fin n) ≃ (Fin (b - 1) → Fin n) :=
      Equiv.piCongrRight fun r => h ⟨r.1 + 1, by omega⟩
    have hpe : ∀ v (i : Fin (b + 1)),
        h i (pathEndpoint hb u₀ uₖ v i) =
          pathEndpoint hb (h 0 u₀) (h (Fin.last b) uₖ) (eV v) i := by
      intro v i
      simp only [pathEndpoint, eV, Equiv.piCongrRight_apply]
      split_ifs with h0 hk
      · rw [show i = 0 from Fin.ext h0]
      · congr 2; apply Fin.ext; simp; omega
      · rw [show i = Fin.last b from Fin.ext (by simp; omega)]
    constructor
    · simp only [lemma7BaseSig, Multiset.map_map]
      let fSig : (Fin (b - 1) → Fin n) → ACFormula (b * n * n) := fun v =>
        SymFormula.gate ACGate.and (Finset.univ.val.map fun j : Fin b =>
          SymFormula.lit (wordVarEquiv b n
            (j, pathEndpoint hb (h 0 u₀) (h (Fin.last b) uₖ) v j.castSucc,
             pathEndpoint hb (h 0 u₀) (h (Fin.last b) uₖ) v j.succ)) true)
      have hfn : ((fullShiftPerm h • ·) ∘ fun v : Fin (b - 1) → Fin n =>
          SymFormula.gate ACGate.and (Finset.univ.val.map fun j : Fin b =>
            SymFormula.lit (wordVarEquiv b n
              (j, pathEndpoint hb u₀ uₖ v j.castSucc, pathEndpoint hb u₀ uₖ v j.succ)) true)) =
        fun v => fSig (eV v) := by
        funext v
        simp only [Function.comp_apply, fSig, SymFormula.smul_gate, Multiset.map_map]
        congr 1; refine Multiset.map_congr rfl fun j _ => ?_
        simp only [SymFormula.smul_lit, fullShiftPerm_apply, hpe v j.castSucc, hpe v j.succ]
      rw [hfn]; exact multiset_map_bijective_eq eV fSig
    · simp only [lemma7BasePi, Multiset.map_map]
      let fPi : (Fin (b - 1) → Fin n) → ACFormula (b * n * n) := fun v =>
        SymFormula.gate ACGate.or (
          (Finset.univ.val.map fun j : Fin (b - 1) =>
            SymFormula.lit (wordVarEquiv b n
              (finPredToFin hb j,
               pathEndpoint hb (h 0 u₀) (h (Fin.last b) uₖ) v (finPredToFin hb j).castSucc,
               pathEndpoint hb (h 0 u₀) (h (Fin.last b) uₖ) v (finPredToFin hb j).succ)) false) +
          {SymFormula.lit (wordVarEquiv b n
            (⟨b - 1, by omega⟩, pathEndpoint hb (h 0 u₀) (h (Fin.last b) uₖ) v ⟨b - 1, by omega⟩,
             h (Fin.last b) uₖ)) true})
      have hfn : ((fullShiftPerm h • ·) ∘ fun v : Fin (b - 1) → Fin n =>
          SymFormula.gate ACGate.or (
            (Finset.univ.val.map fun j : Fin (b - 1) =>
              SymFormula.lit (wordVarEquiv b n
                (finPredToFin hb j, pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc,
                 pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)) false) +
            {SymFormula.lit (wordVarEquiv b n
              (⟨b - 1, by omega⟩, pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩, uₖ)) true})) =
        fun v => fPi (eV v) := by
        funext v
        simp only [Function.comp_apply, fPi, SymFormula.smul_gate, Multiset.map_add,
          Multiset.map_map, Multiset.map_singleton]
        apply congrArg (SymFormula.gate ACGate.or)
        congr 1
        · refine Multiset.map_congr rfl fun j _ => ?_
          simp only [SymFormula.smul_lit, fullShiftPerm_apply,
            hpe v (finPredToFin hb j).castSucc, hpe v (finPredToFin hb j).succ]
        · congr 1
          simp only [SymFormula.smul_lit, fullShiftPerm_apply]
          have hlast_eq : (⟨b - 1, by omega⟩ : Fin b).succ = Fin.last b := Fin.ext (by simp; omega)
          have hcast_eq : (⟨b - 1, by omega⟩ : Fin b).castSucc = ⟨b - 1, by omega⟩ := rfl
          rw [hlast_eq, hcast_eq, hpe v ⟨b - 1, by omega⟩]
      rw [hfn]; exact multiset_map_bijective_eq eV fPi

/-- Inductive step validity for `lemma7StepSig/Pi`: lifts `(ℓ, d, sz)` to
`(b * ℓ, d + 1, b * n ^ (b - 1) * sz)`. -/
theorem lemma7Step_valid {b ℓ n d sz : Nat} (hb : 1 ≤ b)
    {recSig recPi : Fin n → Fin n → Multiset (ACFormula (ℓ * n * n))}
    (hrec : Lemma7LayerValid ℓ n d sz recSig recPi) :
    Lemma7LayerValid (b * ℓ) n (d + 1) (b * n ^ (b - 1) * sz)
      (lemma7StepSig b ℓ n hb recPi) (lemma7StepPi b ℓ n hb recSig recPi) := by
  rcases hrec with ⟨ih_eval, ih_dep, ih_sz, ih_eqv⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u₀ uₖ M
    let Mblk : Fin b → Equiv.Perm (Fin n) := fun j => wordPermProd (slicePermBlock M j)
    have hprod : wordFnEntry u₀ uₖ M = wordFnEntry u₀ uₖ Mblk := by
      simp [wordFnEntry, Mblk, wordPermProd_mul_blocks]
    rw [hprod]
    constructor
    · rw [Bool.eq_iff_iff, ACFormula.eval_gate_or]
      simp only [lemma7StepSig, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        exists_exists_eq_and, ACFormula.eval_gate_and, Multiset.mem_bind]
      have hblock : ∀ v,
          (∀ Ψ, (∃ j : Fin b, ∃ Φ ∈ recPi (pathEndpoint hb u₀ uₖ v j.castSucc)
              (pathEndpoint hb u₀ uₖ v j.succ), embedBlock j Φ = Ψ) →
            Ψ.evalAC (wordInput M) = true) ↔
          (∀ j : Fin b, pathEndpoint hb u₀ uₖ v j.castSucc =
            Mblk j (pathEndpoint hb u₀ uₖ v j.succ)) := by
        intro v
        constructor
        · intro h j
          have hpi : (SymFormula.gate ACGate.and (recPi (pathEndpoint hb u₀ uₖ v j.castSucc)
              (pathEndpoint hb u₀ uₖ v j.succ))).evalAC (wordInput (slicePermBlock M j)) = true := by
            rw [ACFormula.eval_gate_and]
            intro Φ hΦ
            rw [← ACFormula.eval_embedBlock j M Φ]
            exact h _ ⟨j, Φ, hΦ, rfl⟩
          rw [(ih_eval _ _ _).2] at hpi
          simpa [wordFnEntry, Mblk] using hpi
        · rintro h Ψ ⟨j, Φ, hΦ, rfl⟩
          rw [ACFormula.eval_embedBlock]
          have hpi : (SymFormula.gate ACGate.and (recPi (pathEndpoint hb u₀ uₖ v j.castSucc)
              (pathEndpoint hb u₀ uₖ v j.succ))).evalAC (wordInput (slicePermBlock M j)) = true := by
            rw [(ih_eval _ _ _).2]; simpa [wordFnEntry, Mblk] using h j
          exact (ACFormula.eval_gate_and _ _).mp hpi Φ hΦ
      simp_rw [hblock]
      exact exists_pathEndpoint_iff_wordFnEntry hb u₀ uₖ Mblk
    · rw [Bool.eq_iff_iff, ACFormula.eval_gate_and]
      simp only [lemma7StepPi, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, ACFormula.eval_gate_or, Multiset.mem_add,
        Multiset.mem_bind]
      have hblock : ∀ v,
          (∃ Ψ, ((∃ j : Fin (b - 1),
                ∃ Φ ∈ recPi (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc)
                  (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ),
                  (embedBlock (finPredToFin hb j) Φ).neg = Ψ) ∨
              ∃ Φ ∈ recSig (pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩) uₖ,
                embedBlock ⟨b - 1, by omega⟩ Φ = Ψ) ∧
            Ψ.evalAC (wordInput M) = true) ↔
          ((∃ j : Fin (b - 1),
            pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc ≠
              Mblk (finPredToFin hb j) (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)) ∨
            pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩ = Mblk ⟨b - 1, by omega⟩ uₖ) := by
        intro v
        constructor
        · rintro ⟨Ψ, (⟨j, Φ, hΦ, rfl⟩ | ⟨Φ, hΦ, rfl⟩), htrue⟩
          · refine Or.inl ⟨j, ?_⟩
            rw [ACFormula.eval_neg, ACFormula.eval_embedBlock, Bool.not_eq_true'] at htrue
            intro heq
            have hpi : (SymFormula.gate ACGate.and
                (recPi (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc)
                  (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ))).evalAC
                (wordInput (slicePermBlock M (finPredToFin hb j))) = true := by
              rw [(ih_eval _ _ _).2]; simpa [wordFnEntry, Mblk] using heq
            have hΦt := (ACFormula.eval_gate_and _ _).mp hpi Φ hΦ
            rw [htrue] at hΦt; cases hΦt
          · refine Or.inr ?_
            rw [ACFormula.eval_embedBlock] at htrue
            have hsig : (SymFormula.gate ACGate.or
                (recSig (pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩) uₖ)).evalAC
                (wordInput (slicePermBlock M ⟨b - 1, by omega⟩)) = true :=
              (ACFormula.eval_gate_or _ _).mpr ⟨Φ, hΦ, htrue⟩
            rw [(ih_eval _ _ _).1] at hsig
            simpa [wordFnEntry, Mblk] using hsig
        · rintro (⟨j, hne⟩ | heq)
          · have hpi : (SymFormula.gate ACGate.and
                (recPi (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc)
                  (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ))).evalAC
                (wordInput (slicePermBlock M (finPredToFin hb j))) ≠ true := by
              rw [(ih_eval _ _ _).2]; simpa [wordFnEntry, Mblk] using hne
            rw [ne_eq, ACFormula.eval_gate_and] at hpi
            push Not at hpi
            rcases hpi with ⟨Φ, hΦ, hΦf⟩
            have hΦb : Φ.evalAC (wordInput (slicePermBlock M (finPredToFin hb j))) = false := by
              cases h : Φ.evalAC (wordInput (slicePermBlock M (finPredToFin hb j)))
              · rfl
              · exact absurd h hΦf
            refine ⟨(embedBlock (finPredToFin hb j) Φ).neg, Or.inl ⟨j, Φ, hΦ, rfl⟩, ?_⟩
            rw [ACFormula.eval_neg, ACFormula.eval_embedBlock, hΦb]; rfl
          · have hsig : (SymFormula.gate ACGate.or
                (recSig (pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩) uₖ)).evalAC
                (wordInput (slicePermBlock M ⟨b - 1, by omega⟩)) = true := by
              rw [(ih_eval _ _ _).1]; simpa [wordFnEntry, Mblk] using heq
            rcases (ACFormula.eval_gate_or _ _).mp hsig with ⟨Φ, hΦ, hΦt⟩
            refine ⟨embedBlock ⟨b - 1, by omega⟩ Φ, Or.inr ⟨Φ, hΦ, rfl⟩, ?_⟩
            rw [ACFormula.eval_embedBlock]; exact hΦt
      simp_rw [hblock]
      exact forall_pathEndpoint_iff_wordFnEntry hb u₀ uₖ Mblk
  · intro u₀ uₖ
    constructor
    · intro Φ hΦ
      rcases Multiset.mem_map.mp hΦ with ⟨v, _, rfl⟩
      refine SymFormula.depth_gate_le ACGate.and _ d fun Ψ hΨ => ?_
      rcases Multiset.mem_bind.mp hΨ with ⟨j, _, hΨ'⟩
      rcases Multiset.mem_map.mp hΨ' with ⟨χ, hχ, rfl⟩
      rw [ACFormula.depth_embedBlock]; exact (ih_dep _ _).2 χ hχ
    · intro Φ hΦ
      rcases Multiset.mem_map.mp hΦ with ⟨v, _, rfl⟩
      refine SymFormula.depth_gate_le ACGate.or _ d fun Ψ hΨ => ?_
      rcases Multiset.mem_add.mp hΨ with h1 | h2
      · rcases Multiset.mem_bind.mp h1 with ⟨j, _, hΨ'⟩
        rcases Multiset.mem_map.mp hΨ' with ⟨χ, hχ, rfl⟩
        rw [ACFormula.depth_neg, ACFormula.depth_embedBlock]; exact (ih_dep _ _).2 χ hχ
      · rcases Multiset.mem_map.mp h2 with ⟨χ, hχ, rfl⟩
        rw [ACFormula.depth_embedBlock]; exact (ih_dep _ _).1 χ hχ
  · intro u₀ uₖ
    have hpi_sum : ∀ w₁ w₂, ((recPi w₁ w₂).map SymFormula.leafSize).sum = sz := fun w₁ w₂ => by
      rw [← SymFormula.leafSize_gate ACGate.and]; exact (ih_sz w₁ w₂).2
    have hsig_sum : ∀ w₁ w₂, ((recSig w₁ w₂).map SymFormula.leafSize).sum = sz := fun w₁ w₂ => by
      rw [← SymFormula.leafSize_gate ACGate.or]; exact (ih_sz w₁ w₂).1
    constructor
    · rw [SymFormula.leafSize_gate, lemma7StepSig, Multiset.map_map]
      rw [multiset_sum_const_map _ (b * sz)]
      · simp [Fintype.card_pi]; ring
      · intro v
        simp only [Function.comp_apply, SymFormula.leafSize_gate, Multiset.map_bind,
          Multiset.sum_bind, Multiset.map_map]
        rw [multiset_sum_const_map _ sz]
        · simp
        · intro j
          simp only [ACFormula.leafSize_embedBlock]
          exact hpi_sum _ _
    · rw [SymFormula.leafSize_gate, lemma7StepPi, Multiset.map_map]
      rw [multiset_sum_const_map _ (b * sz)]
      · simp [Fintype.card_pi]; ring
      · intro v
        simp only [Function.comp_apply, SymFormula.leafSize_gate, Multiset.map_add,
          Multiset.sum_add, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]
        rw [multiset_sum_const_map _ sz]
        · simp only [ACFormula.leafSize_embedBlock, hsig_sum, Fintype.card_fin]
          calc (b - 1) * sz + sz = (b - 1 + 1) * sz := by ring
            _ = b * sz := by rw [show b - 1 + 1 = b by omega]
        · intro j
          simp only [ACFormula.leafSize_neg, ACFormula.leafSize_embedBlock]
          exact hpi_sum _ _
  · intro u₀ uₖ h
    let eV : (Fin (b - 1) → Fin n) ≃ (Fin (b - 1) → Fin n) :=
      Equiv.piCongrRight fun r =>
        h ⟨(r.1 + 1) * ℓ, by
          have h1 : (r.1 + 1) * ℓ ≤ b * ℓ := Nat.mul_le_mul_right ℓ (by omega)
          omega⟩
    have hpe_blk : ∀ v (j : Fin b),
        sliceBoundaryBlock h j 0 (pathEndpoint hb u₀ uₖ v j.castSucc) =
          pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) (eV v) j.castSucc ∧
        sliceBoundaryBlock h j (Fin.last ℓ) (pathEndpoint hb u₀ uₖ v j.succ) =
          pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) (eV v) j.succ := by
      intro v j
      constructor
      · simp only [sliceBoundaryBlock, pathEndpoint, eV, Equiv.piCongrRight_apply,
          Fin.val_zero, Nat.add_zero, Fin.val_castSucc]
        split_ifs with h0 hk
        · simp [h0]
        · congr 2; apply Fin.ext; simp [show j.1 - 1 + 1 = j.1 by omega]
        · omega
      · unfold sliceBoundaryBlock pathEndpoint
        have h0' : ¬ (j.succ : Fin (b + 1)).1 = 0 := by simp
        simp only [h0', ↓reduceDIte, Fin.val_last]
        by_cases hk : j.1 + 1 < b
        · have hk' : (j.succ : Fin (b + 1)).1 < b := by simpa using hk
          simp only [hk', ↓reduceDIte, eV, Equiv.piCongrRight_apply]
          congr 2; apply Fin.ext; simp [Nat.add_mul]
        · have hk' : ¬ (j.succ : Fin (b + 1)).1 < b := by simpa using hk
          simp only [hk', ↓reduceDIte]
          have hjb : j.1 + 1 = b := by omega
          congr 2; apply Fin.ext
          simp only [Fin.val_last]
          calc j.1 * ℓ + ℓ = (j.1 + 1) * ℓ := by ring
            _ = b * ℓ := by rw [hjb]
    constructor
    · simp only [lemma7StepSig, Multiset.map_map]
      let fSig : (Fin (b - 1) → Fin n) → ACFormula ((b * ℓ) * n * n) := fun v =>
        SymFormula.gate ACGate.and (Finset.univ.val.bind fun j : Fin b =>
          (recPi (pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) v j.castSucc)
            (pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) v j.succ)).map
            (embedBlock j))
      have hfn : ((fullShiftPerm h • ·) ∘ fun v : Fin (b - 1) → Fin n =>
          SymFormula.gate ACGate.and (Finset.univ.val.bind fun j : Fin b =>
            (recPi (pathEndpoint hb u₀ uₖ v j.castSucc) (pathEndpoint hb u₀ uₖ v j.succ)).map
              (embedBlock j))) =
        fun v => fSig (eV v) := by
        funext v
        simp only [Function.comp_apply, fSig, SymFormula.smul_gate, Multiset.map_bind]
        congr 1; refine Multiset.bind_congr fun j _ => ?_
        rw [Multiset.map_map]
        have hcomp : ((fullShiftPerm h • ·) ∘ @embedBlock b ℓ n j) =
            (@embedBlock b ℓ n j ∘ (fullShiftPerm (sliceBoundaryBlock h j) • ·)) := by
          funext Φ; exact ACFormula.smul_embedBlock j h Φ
        rw [hcomp, ← Multiset.map_map, (ih_eqv _ _ (sliceBoundaryBlock h j)).2,
          (hpe_blk v j).1, (hpe_blk v j).2]
      rw [hfn]; exact multiset_map_bijective_eq eV fSig
    · simp only [lemma7StepPi, Multiset.map_map]
      let fPi : (Fin (b - 1) → Fin n) → ACFormula ((b * ℓ) * n * n) := fun v =>
        SymFormula.gate ACGate.or (
          (Finset.univ.val.bind fun j : Fin (b - 1) =>
            (recPi (pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) v
                (finPredToFin hb j).castSucc)
              (pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) v
                (finPredToFin hb j).succ)).map
              (fun Φ => (embedBlock (finPredToFin hb j) Φ).neg)) +
          (recSig (pathEndpoint hb (h 0 u₀) (h (Fin.last (b * ℓ)) uₖ) v ⟨b - 1, by omega⟩)
            (h (Fin.last (b * ℓ)) uₖ)).map
            (embedBlock ⟨b - 1, by omega⟩))
      have hfn : ((fullShiftPerm h • ·) ∘ fun v : Fin (b - 1) → Fin n =>
          SymFormula.gate ACGate.or (
            (Finset.univ.val.bind fun j : Fin (b - 1) =>
              (recPi (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).castSucc)
                (pathEndpoint hb u₀ uₖ v (finPredToFin hb j).succ)).map
                (fun Φ => (embedBlock (finPredToFin hb j) Φ).neg)) +
            (recSig (pathEndpoint hb u₀ uₖ v ⟨b - 1, by omega⟩) uₖ).map
              (embedBlock ⟨b - 1, by omega⟩))) =
        fun v => fPi (eV v) := by
        funext v
        simp only [Function.comp_apply, fPi, SymFormula.smul_gate, Multiset.map_add,
          Multiset.map_bind]
        apply congrArg (SymFormula.gate ACGate.or)
        congr 1
        · refine Multiset.bind_congr fun j _ => ?_
          rw [Multiset.map_map]
          have hcomp : ((fullShiftPerm h • ·) ∘
              fun Φ : ACFormula (ℓ * n * n) => (embedBlock (finPredToFin hb j) Φ).neg) =
              ((fun Φ : ACFormula (ℓ * n * n) => (embedBlock (finPredToFin hb j) Φ).neg) ∘
                (fullShiftPerm (sliceBoundaryBlock h (finPredToFin hb j)) • ·)) := by
            funext Φ
            simp only [Function.comp_apply, ← ACFormula.neg_smul, ACFormula.smul_embedBlock]
          rw [hcomp, ← Multiset.map_map, (ih_eqv _ _ (sliceBoundaryBlock h (finPredToFin hb j))).2,
            (hpe_blk v (finPredToFin hb j)).1, (hpe_blk v (finPredToFin hb j)).2]
        · rw [Multiset.map_map]
          let lastB : Fin b := ⟨b - 1, by omega⟩
          have hcomp : ((fullShiftPerm h • ·) ∘ @embedBlock b ℓ n lastB) =
              (@embedBlock b ℓ n lastB ∘ (fullShiftPerm (sliceBoundaryBlock h lastB) • ·)) := by
            funext Φ; exact ACFormula.smul_embedBlock lastB h Φ
          rw [hcomp, ← Multiset.map_map, (ih_eqv _ _ (sliceBoundaryBlock h lastB)).1]
          have hlast_eq : sliceBoundaryBlock h lastB (Fin.last ℓ) = h (Fin.last (b * ℓ)) := by
            simp only [sliceBoundaryBlock, Fin.val_last, lastB]
            congr 1; apply Fin.ext; simp only [Fin.val_last]
            calc (b - 1) * ℓ + ℓ = (b - 1 + 1) * ℓ := by ring
              _ = b * ℓ := by rw [show b - 1 + 1 = b by omega]
          have hcast_last : (⟨b - 1, by omega⟩ : Fin (b + 1)) = lastB.castSucc := rfl
          rw [hcast_last, (hpe_blk v lastB).1, hlast_eq]
      rw [hfn]; exact multiset_map_bijective_eq eV fPi

/-- Existence of valid `Lemma7LayerValid` divide-and-conquer formulas for every `d ≥ 1` and `k = b^d`. -/
theorem lemma7Layer_exists (b n : Nat) (hb : 1 ≤ b) :
    ∀ d' : Nat, ∃ sig pi : Fin n → Fin n → Multiset (ACFormula (b ^ (d' + 1) * n * n)),
      Lemma7LayerValid (b ^ (d' + 1)) n (d' + 1) (b ^ (d' + 1) * n ^ ((d' + 1) * (b - 1))) sig pi := by
  intro d'
  induction d' with
  | zero =>
    have hb1 : b ^ 1 = b := pow_one b
    have hsz : b ^ 1 * n ^ (1 * (b - 1)) = b * n ^ (b - 1) := by simp
    rw [hsz]
    refine hb1.symm ▸ ⟨lemma7BaseSig b n hb, lemma7BasePi b n hb, lemma7Base_valid b n hb⟩
  | succ d' ih =>
    rcases ih with ⟨sig, pi, hvalid⟩
    have hstep := lemma7Step_valid hb hvalid
    have hk : b ^ (d' + 2) = b * b ^ (d' + 1) := by rw [pow_succ, Nat.mul_comm]
    have hsz : b * n ^ (b - 1) * (b ^ (d' + 1) * n ^ ((d' + 1) * (b - 1))) =
        b * b ^ (d' + 1) * n ^ ((d' + 2) * (b - 1)) := by
      rw [show (d' + 2) * (b - 1) = (b - 1) + (d' + 1) * (b - 1) by ring, pow_add]; ring
    rw [hsz] at hstep
    exact hk.symm ▸ ⟨lemma7StepSig b (b ^ (d' + 1)) n hb pi,
      lemma7StepPi b (b ^ (d' + 1)) n hb sig pi, hstep⟩

/-- **He–Rossman (2023) Lemma 7 (`hr23_lemma7_upper_bound`):**
For all `n, b, d ≥ 1` with `k = b ^ d`, there exist `S_n^{k-1}`-invariant `Σ_{d+1}` and `Π_{d+1}`
`ACFormula`s computing `Word_{S_n, k}` on `S_n^k` of depth `≤ d + 1` and exact leaf size
`k * n ^ (d * (b - 1))`. -/
theorem hr23_lemma7_upper_bound (n b d : Nat) [NeZero n] (hb : 1 ≤ b) (hd : 1 ≤ d) :
    ∃ Φ_sig Φ_pi : ACFormula (b ^ d * n * n),
      Φ_sig.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) (b ^ d)) ∧
      Φ_pi.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) (b ^ d)) ∧
      Φ_sig.depth ≤ d + 1 ∧ Φ_pi.depth ≤ d + 1 ∧
      Φ_sig.leafSize = b ^ d * n ^ (d * (b - 1)) ∧
      Φ_pi.leafSize = b ^ d * n ^ (d * (b - 1)) ∧
      (∀ M : Fin (b ^ d) → Equiv.Perm (Fin n),
        Φ_sig.evalAC (wordInput M) = wordFn M ∧ Φ_pi.evalAC (wordInput M) = wordFn M) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨sig, pi, hvalid⟩ := lemma7Layer_exists b n hb d'
  refine ⟨SymFormula.gate ACGate.or (sig 0 0), SymFormula.gate ACGate.and (pi 0 0),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨h, rfl⟩
    simp only [SymFormula.smul_gate, shiftedDiagHom, MonoidHom.coe_mk, OneHom.coe_mk,
      shiftedDiagPerm]
    rw [(hvalid.2.2.2 0 0 (extendBoundaryOnes (fun i => (h i).1))).1]
    have h0 : extendBoundaryOnes (fun i => (h i).1) 0 = 1 := by simp [extendBoundaryOnes]
    have hk : extendBoundaryOnes (fun i => (h i).1) (Fin.last (b ^ (d' + 1))) = 1 := by
      simp only [extendBoundaryOnes, Fin.val_last]; split_ifs <;> first | rfl | omega
    rw [h0, hk]; rfl
  · rintro _ ⟨h, rfl⟩
    simp only [SymFormula.smul_gate, shiftedDiagHom, MonoidHom.coe_mk, OneHom.coe_mk,
      shiftedDiagPerm]
    rw [(hvalid.2.2.2 0 0 (extendBoundaryOnes (fun i => (h i).1))).2]
    have h0 : extendBoundaryOnes (fun i => (h i).1) 0 = 1 := by simp [extendBoundaryOnes]
    have hk : extendBoundaryOnes (fun i => (h i).1) (Fin.last (b ^ (d' + 1))) = 1 := by
      simp only [extendBoundaryOnes, Fin.val_last]; split_ifs <;> first | rfl | omega
    rw [h0, hk]; rfl
  · exact SymFormula.depth_gate_le ACGate.or _ (d' + 1) (hvalid.2.1 0 0).1
  · exact SymFormula.depth_gate_le ACGate.and _ (d' + 1) (hvalid.2.1 0 0).2
  · exact (hvalid.2.2.1 0 0).1
  · exact (hvalid.2.2.1 0 0).2
  · intro M; exact hvalid.1 0 0 M

/-- Truncates an `ACFormula` on `K * n * n` variables to `k * n * n` variables (`k ≤ K`) by
substituting the identity permutation matrix `I_n` on blocks `j ≥ k`. -/
def padIdentitySubst {k K n : Nat} (_hkK : k ≤ K) :
    Fin (K * n * n) → Bool → RawACFormula (k * n * n) :=
  fun idx pol =>
    let p := (wordVarEquiv K n).symm idx
    if hlt : p.1.1 < k then
      .lit (wordVarEquiv k n (⟨p.1.1, hlt⟩, p.2.1, p.2.2)) pol
    else
      .const (if pol then decide (p.2.1 = p.2.2) else !decide (p.2.1 = p.2.2))

/-- Pads a `k`-tuple of permutations to length `K ≥ k` with identity permutations. -/
def padPermTuple {k K n : Nat} (M : Fin k → Equiv.Perm (Fin n)) : Fin K → Equiv.Perm (Fin n) :=
  fun j => if hlt : j.1 < k then M ⟨j.1, hlt⟩ else 1

/-- Padding by identity permutations preserves `wordPermProd`. -/
theorem wordPermProd_padPermTuple {k K n : Nat} (hkK : k ≤ K)
    (M : Fin k → Equiv.Perm (Fin n)) :
    wordPermProd (padPermTuple (K := K) M) = wordPermProd M := by
  unfold wordPermProd
  have hsplit : List.ofFn (padPermTuple (K := K) M) =
      List.ofFn M ++ List.replicate (K - k) (1 : Equiv.Perm (Fin n)) := by
    refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
    simp only [List.getElem_ofFn, padPermTuple, List.getElem_append, List.length_ofFn]
    split_ifs <;> simp [List.getElem_replicate]
  rw [hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one]

/-- `padIdentitySubst` preserves evaluation against `padPermTuple`. -/
theorem ACFormula.eval_padIdentitySubst {k K n : Nat} (hkK : k ≤ K)
    (M : Fin k → Equiv.Perm (Fin n)) (Φ : ACFormula (K * n * n)) :
    (Φ.substLit (padIdentitySubst hkK)).evalAC (wordInput M) =
      Φ.evalAC (wordInput (padPermTuple (K := K) M)) := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit (padIdentitySubst hkK)).eval acGateEval (wordInput M) =
      φ.eval acGateEval (wordInput (padPermTuple (K := K) M))
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit idx pol =>
      obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv K n).surjective idx
      simp only [RawSymFormula.substLit, padIdentitySubst, Equiv.symm_apply_apply]
      by_cases hlt : j.1 < k
      · simp [hlt, padPermTuple]
      · cases pol <;> simp [hlt, padPermTuple]
    | gate op cs ih =>
      cases op <;> (
        simp only [RawSymFormula.substLit, RawSymFormula.eval, acGateEval, List.map_map]
        congr 1; exact List.map_congr_left (fun c hc => ih c hc))

/-- `padIdentitySubst` never increases leaf size. -/
theorem ACFormula.leafSize_padIdentitySubst_le {k K n : Nat} (hkK : k ≤ K)
    (Φ : ACFormula (K * n * n)) :
    (Φ.substLit (padIdentitySubst hkK)).leafSize ≤ Φ.leafSize := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit (padIdentitySubst hkK)).leafSize ≤ φ.leafSize
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ =>
      simp only [RawSymFormula.substLit, padIdentitySubst, RawSymFormula.leafSize]
      split_ifs <;> simp [RawSymFormula.leafSize]
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.leafSize, List.map_map]
      rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
      exact Finset.sum_le_sum fun idx _ => ih _ (List.getElem_mem _)

/-- `padIdentitySubst` never increases depth. -/
theorem ACFormula.depth_padIdentitySubst_le {k K n : Nat} (hkK : k ≤ K)
    (Φ : ACFormula (K * n * n)) :
    (Φ.substLit (padIdentitySubst hkK)).depth ≤ Φ.depth := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change (φ.substLit (padIdentitySubst hkK)).depth ≤ φ.depth
    induction φ using RawSymFormula.ind with
    | const _ => simp
    | lit _ _ =>
      simp only [RawSymFormula.substLit, padIdentitySubst, RawSymFormula.depth]
      split_ifs <;> simp [RawSymFormula.depth]
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.depth, List.map_map]
      have hsup : ((cs.map (RawSymFormula.depth ∘
            RawSymFormula.substLit (padIdentitySubst hkK))).foldr max 0) ≤
          (cs.map RawSymFormula.depth).foldr max 0 := by
        rw [list_foldr_max_eq_fin_sup, list_foldr_max_eq_fin_sup]
        refine Finset.sup_le fun idx _ =>
          le_trans (ih _ (List.getElem_mem _))
            (Finset.le_sup (f := fun j : Fin cs.length => cs[j].depth) (Finset.mem_univ idx))
      omega

/-- `padIdentitySubst` converts `S_n^{K-1}`-invariance into `S_n^{k-1}`-invariance. -/
theorem ACFormula.isInvariant_padIdentitySubst {k K n : Nat} (hkK : k ≤ K)
    {Φ : ACFormula (K * n * n)}
    (hinv : Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) K)) :
    (Φ.substLit (padIdentitySubst hkK)).IsInvariant
      (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) k) := by
  rintro _ ⟨h, rfl⟩
  let hK : Fin (K - 1) → (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
    fun i => if hi : i.1 < k - 1 then h ⟨i.1, hi⟩ else 1
  have hcomm : ∀ ψ : RawACFormula (K * n * n),
      (ψ.substLit (padIdentitySubst hkK)).relab (shiftedDiagHom ⊤ k h) =
      (ψ.relab (shiftedDiagHom ⊤ K hK)).substLit (padIdentitySubst hkK) := by
    intro ψ
    induction ψ using RawSymFormula.ind with
    | const _ => simp
    | lit idx pol =>
      obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv K n).surjective idx
      have hext : ∀ (t : Nat) (htK : t < K + 1),
          extendBoundaryOnes (fun i => (hK i).1) ⟨t, htK⟩ =
            if htk : t < k + 1 then extendBoundaryOnes (fun i => (h i).1) ⟨t, htk⟩ else 1 := by
        intro t htK
        simp only [extendBoundaryOnes, hK]
        split_ifs <;> first | rfl | omega
      by_cases hlt : j.1 < k
      · simp only [RawSymFormula.substLit, padIdentitySubst, Equiv.symm_apply_apply,
          hlt, ↓reduceDIte, RawSymFormula.relab, shiftedDiagHom, MonoidHom.coe_mk, OneHom.coe_mk,
          shiftedDiagPerm, fullShiftPerm_apply, RawSymFormula.lit.injEq, and_true]
        congr 1
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · dsimp only
          have h1 : extendBoundaryOnes (fun i => (hK i).1) j.castSucc =
              extendBoundaryOnes (fun i => (h i).1) (⟨j.1, hlt⟩ : Fin k).castSucc := by
            have := hext j.1 (by omega)
            rw [show j.castSucc = ⟨j.1, by omega⟩ from rfl]
            simpa [show j.1 < k + 1 by omega] using this
          rw [h1]
        · dsimp only
          have h2 : extendBoundaryOnes (fun i => (hK i).1) j.succ =
              extendBoundaryOnes (fun i => (h i).1) (⟨j.1, hlt⟩ : Fin k).succ := by
            have := hext (j.1 + 1) (by omega)
            rw [show j.succ = ⟨j.1 + 1, by omega⟩ from rfl]
            simpa [show j.1 + 1 < k + 1 by omega] using this
          rw [h2]
      · simp only [RawSymFormula.substLit, padIdentitySubst, Equiv.symm_apply_apply,
          hlt, ↓reduceDIte, RawSymFormula.relab, shiftedDiagHom, MonoidHom.coe_mk, OneHom.coe_mk,
          shiftedDiagPerm, fullShiftPerm_apply]
        have hleft : extendBoundaryOnes (fun i => (hK i).1) j.castSucc = 1 := by
          simp only [extendBoundaryOnes, hK, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
        have hright : extendBoundaryOnes (fun i => (hK i).1) j.succ = 1 := by
          simp only [extendBoundaryOnes, hK, Fin.val_succ]; split_ifs <;> first | rfl | omega
        rw [hleft, hright]; simp; rfl
    | gate _ cs ih =>
      simp only [RawSymFormula.substLit, RawSymFormula.relab, RawSymFormula.gate.injEq,
        true_and, List.map_map]
      exact List.map_congr_left (fun c hc => ih c hc)
  have hQ : shiftedDiagHom ⊤ K hK • Φ = Φ := hinv _ ⟨hK, rfl⟩
  have hsubst : ∀ Ψ : ACFormula (K * n * n),
      shiftedDiagHom ⊤ k h • Ψ.substLit (padIdentitySubst hkK) =
      (shiftedDiagHom ⊤ K hK • Ψ).substLit (padIdentitySubst hkK) := fun Ψ =>
    Quotient.inductionOn Ψ fun ψ => congrArg (Quotient.mk _) (hcomm ψ)
  rw [hsubst Φ, hQ]

/-- **He–Rossman (2023) Corollary 8 (`hr23_corollary8_upper_bound`):**
For ALL `n, k, d, b ≥ 1` with `k ≤ b ^ d`, there exist `S_n^{k-1}`-invariant `ACFormula`s of
depth `≤ d + 1` and leaf size `≤ b ^ d * n ^ (d * (b - 1))` computing `Word_{S_n, k}`. -/
theorem hr23_corollary8_upper_bound (n k d b : Nat) [NeZero n] (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hkbd : k ≤ b ^ d) :
    ∃ Φ_sig Φ_pi : ACFormula (k * n * n),
      Φ_sig.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) k) ∧
      Φ_pi.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) k) ∧
      Φ_sig.depth ≤ d + 1 ∧ Φ_pi.depth ≤ d + 1 ∧
      Φ_sig.leafSize ≤ b ^ d * n ^ (d * (b - 1)) ∧
      Φ_pi.leafSize ≤ b ^ d * n ^ (d * (b - 1)) ∧
      (∀ M : Fin k → Equiv.Perm (Fin n),
        Φ_sig.evalAC (wordInput M) = wordFn M ∧ Φ_pi.evalAC (wordInput M) = wordFn M) := by
  obtain ⟨Φ_sig, Φ_pi, hinvSig, hinvPi, hdepSig, hdepPi, hszSig, hszPi, heval⟩ :=
    hr23_lemma7_upper_bound n b d hb hd
  refine ⟨Φ_sig.substLit (padIdentitySubst hkbd), Φ_pi.substLit (padIdentitySubst hkbd),
    ACFormula.isInvariant_padIdentitySubst hkbd hinvSig,
    ACFormula.isInvariant_padIdentitySubst hkbd hinvPi,
    le_trans (ACFormula.depth_padIdentitySubst_le hkbd Φ_sig) hdepSig,
    le_trans (ACFormula.depth_padIdentitySubst_le hkbd Φ_pi) hdepPi,
    le_trans (ACFormula.leafSize_padIdentitySubst_le hkbd Φ_sig) (le_of_eq hszSig),
    le_trans (ACFormula.leafSize_padIdentitySubst_le hkbd Φ_pi) (le_of_eq hszPi),
    fun M => ?_⟩
  rw [ACFormula.eval_padIdentitySubst, ACFormula.eval_padIdentitySubst]
  have hpad : wordFn (padPermTuple (K := b ^ d) M) = wordFn M := by
    simp [wordFn, wordFnEntry, wordPermProd_padPermTuple hkbd]
  rw [← hpad]; exact heval (padPermTuple (K := b ^ d) M)

/-- Unbounded-depth `n^{O(log k)}` specialization of `Corollary 8`. -/
theorem hr23_corollary8_log_depth (n k : Nat) [NeZero n] :
    let d := max 1 (Nat.clog 2 k)
    ∃ Φ : ACFormula (k * n * n),
      Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) k) ∧
      Φ.depth ≤ d + 1 ∧
      Φ.leafSize ≤ 2 ^ d * n ^ d ∧
      (∀ M : Fin k → Equiv.Perm (Fin n), Φ.evalAC (wordInput M) = wordFn M) := by
  intro d
  have hd : 1 ≤ d := le_max_left 1 _
  have hkbd : k ≤ 2 ^ d := le_trans (Nat.le_pow_clog (by decide) k)
    (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))
  obtain ⟨Φ_sig, _, hinv, _, hdep, _, hsz, _, heval⟩ :=
    hr23_corollary8_upper_bound n k d 2 (by decide) hd hkbd
  exact ⟨Φ_sig, hinv, hdep, by simpa using hsz, fun M => (heval M).1⟩

end PNP.HR23SymFormulaCore
