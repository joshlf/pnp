/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.DeepInferenceCalculusOfStructuresCore

/-!
# Linear Rewriting Systems for Boolean Logic: Relation Webs, Minterms, and Read-Once Functions (DS16, Sections 2–4)

This module formalizes Sections 2–4 of Anupam Das and Lutz Straßburger,
*"On linear rewriting systems for Boolean logic and some applications to proof theory"*,
*Logical Methods in Computer Science* 12(4:9):1–27, 2016
(`https://doi.org/10.2168/LMCS-12(4:9)2016`, `https://doi.org/10.48550/arXiv.1610.08772`;
conference version *RTA 2015*, `https://doi.org/10.4230/LIPIcs.RTA.2015.127`).

## Main Components

1. **Constant-Free Linear Terms (`LTerm`) & `KSForm` Embedding (Section 2):**
   - `LTerm` models negation-free constant-free Boolean terms over `{∧, ∨}`, embedded via
     `LTerm.toKSForm` into `PNP.DeepInference.KSForm` and equipped with single-hole contexts
     `LCtx` and `AC`-equivalence `ACEq` (embedded into pure `CoSDeriv .ks`).
2. **Relation Webs & Cograph Characterization (Section 3):**
   - `andEdge` / `orEdge` give the complete `{∧, ∨}`-labelled relation web `W(t)`, proving
     Proposition 3.3 (`eAnd t + eOr t = n (n - 1) / 2`), Proposition 3.5 (`ACEq` iff identical
     relation web), and a self-contained proof of Proposition 3.6 (`P_4`-free graphs are exactly
     relation webs of constant-free linear terms, via Seinsche's cograph split).
3. **Minterms, Maxterms, and Read-Once Functions (Section 4):**
   - Repaired `IsMaxterm` (`[DS16-E1]`, minimal `0`-forcing sets `f(X \ T) = false`, with
     explicit refutation `ds16_E1_literal_maxterm_degenerate` of the literal `"minimal Y with
     f(Y) = 0"` typo in Definition 4.2), Observation 4.3, Proposition 4.4, Proposition 4.5
     (with linearity guard `[DS16-E3]` and nonlinear counterexample `x ∨ (x ∧ y)`), Theorem 4.6
     (minterms/maxterms = maximal `∧`/`∨`-cliques), Theorem 4.8 (Folklore `AC`-uniqueness),
     and a fully self-contained proof of both directions of Gurvich's Theorem 4.10
     (`|S ∩ T| = 1`).
   - Example 3.2 and Example 4.11 with repaired threshold read-once criterion (`[DS16-E2]`:
     `k = 1` or `k = |X|` for `1 ≤ k ≤ |X|`) and explicit `MAJ_3` refutation of `k = |X| - 1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DS16LinearRewriting

open PNP.DeepInference

/-! ## Section 1: Negation-Free Constant-Free Linear Terms (`LTerm`) and `AC` Equivalence -/

/-- Constant-free negation-free propositional terms over `{∧, ∨}` and `Nat`-indexed variables. -/
inductive LTerm where
  | var (v : Nat)
  | and (a b : LTerm)
  | or (a b : LTerm)
  deriving DecidableEq, Repr, Inhabited

namespace LTerm

/-- Embed a constant-free negation-free `LTerm` into `PNP.DeepInference.KSForm`. -/
def toKSForm : LTerm → KSForm
  | .var v => .pos v
  | .and a b => .and a.toKSForm b.toKSForm
  | .or a b => .or a.toKSForm b.toKSForm

/-- Finite set of propositional variables occurring in an `LTerm`. -/
def vars : LTerm → Finset Nat
  | .var v => {v}
  | .and a b => a.vars ∪ b.vars
  | .or a b => a.vars ∪ b.vars

/-- Every constant-free term contains at least one variable. -/
theorem vars_nonempty : ∀ t : LTerm, t.vars.Nonempty
  | .var v => ⟨v, Finset.mem_singleton_self v⟩
  | .and a _ => (vars_nonempty a).mono Finset.subset_union_left
  | .or a _ => (vars_nonempty a).mono Finset.subset_union_left

/-- Positive variable count of a constant-free term. -/
theorem vars_card_pos (t : LTerm) : 0 < t.vars.card :=
  Finset.card_pos.mpr t.vars_nonempty

/-- Syntactic linearity: each variable occurs at most once (disjoint subterm variable sets). -/
def IsLinear : LTerm → Prop
  | .var _ => True
  | .and a b => a.IsLinear ∧ b.IsLinear ∧ Disjoint a.vars b.vars
  | .or a b => a.IsLinear ∧ b.IsLinear ∧ Disjoint a.vars b.vars

/-- Decidable syntactic linearity checker on `LTerm`. -/
def isLinearB : LTerm → Bool
  | .var _ => true
  | .and a b => a.isLinearB && b.isLinearB && decide (Disjoint a.vars b.vars)
  | .or a b => a.isLinearB && b.isLinearB && decide (Disjoint a.vars b.vars)

/-- Soundness and completeness of `isLinearB` for `IsLinear`. -/
theorem isLinearB_eq_true_iff : ∀ t : LTerm, t.isLinearB = true ↔ t.IsLinear
  | .var _ => by simp [isLinearB, IsLinear]
  | .and a b => by
      simp [isLinearB, IsLinear, isLinearB_eq_true_iff a, isLinearB_eq_true_iff b, and_assoc]
  | .or a b => by
      simp [isLinearB, IsLinear, isLinearB_eq_true_iff a, isLinearB_eq_true_iff b, and_assoc]

/-- Number of `∧` connectives `#_∧(t)` in an `LTerm`. -/
def numAnd : LTerm → Nat
  | .var _ => 0
  | .and a b => a.numAnd + b.numAnd + 1
  | .or a b => a.numAnd + b.numAnd

/-- Number of `∨` connectives `#_∨(t)` in an `LTerm`. -/
def numOr : LTerm → Nat
  | .var _ => 0
  | .and a b => a.numOr + b.numOr
  | .or a b => a.numOr + b.numOr + 1

/-- Total AST node count of an `LTerm` (matching `KSForm.size`). -/
def size : LTerm → Nat
  | .var _ => 1
  | .and a b => a.size + b.size + 1
  | .or a b => a.size + b.size + 1

/-- `LTerm.size` agrees with `KSForm.size` under `toKSForm`. -/
theorem size_toKSForm : ∀ t : LTerm, t.toKSForm.size = t.size
  | .var _ => rfl
  | .and a b => by simp [toKSForm, KSForm.size, size, size_toKSForm a, size_toKSForm b]
  | .or a b => by simp [toKSForm, KSForm.size, size, size_toKSForm a, size_toKSForm b]

/-- For every linear `LTerm`, `#_∧(t) + #_∨(t) + 1 = |Var(t)|`. -/
theorem numAnd_add_numOr_add_one : ∀ {t : LTerm}, t.IsLinear →
    t.numAnd + t.numOr + 1 = t.vars.card
  | .var _, _ => by simp [numAnd, numOr, vars]
  | .and a b, ⟨ha, hb, hdisj⟩ => by
      have iha := numAnd_add_numOr_add_one ha
      have ihb := numAnd_add_numOr_add_one hb
      have hcard : (a.vars ∪ b.vars).card = a.vars.card + b.vars.card :=
        Finset.card_union_of_disjoint hdisj
      simp only [numAnd, numOr, vars, hcard]
      omega
  | .or a b, ⟨ha, hb, hdisj⟩ => by
      have iha := numAnd_add_numOr_add_one ha
      have ihb := numAnd_add_numOr_add_one hb
      have hcard : (a.vars ∪ b.vars).card = a.vars.card + b.vars.card :=
        Finset.card_union_of_disjoint hdisj
      simp only [numAnd, numOr, vars, hcard]
      omega

/-- Exact size identity for a linear `LTerm`: `size t = 2 * |Var(t)| - 1`. -/
theorem size_eq_two_mul_vars_sub_one : ∀ {t : LTerm}, t.IsLinear →
    t.size + 1 = 2 * t.vars.card
  | .var _, _ => by simp [size, vars]
  | .and a b, ⟨ha, hb, hdisj⟩ => by
      have iha := size_eq_two_mul_vars_sub_one ha
      have ihb := size_eq_two_mul_vars_sub_one hb
      have hcard := Finset.card_union_of_disjoint hdisj
      simp only [size, vars, hcard]; omega
  | .or a b, ⟨ha, hb, hdisj⟩ => by
      have iha := size_eq_two_mul_vars_sub_one ha
      have ihb := size_eq_two_mul_vars_sub_one hb
      have hcard := Finset.card_union_of_disjoint hdisj
      simp only [size, vars, hcard]; omega

/-- Boolean evaluation of an `LTerm` under truth assignment `α : Nat → Bool`. -/
def eval (α : Nat → Bool) : LTerm → Bool
  | .var v => α v
  | .and a b => a.eval α && b.eval α
  | .or a b => a.eval α || b.eval α

/-- `LTerm.eval` coincides identically with `KSForm.eval` on `toKSForm`. -/
@[simp] theorem eval_toKSForm (α : Nat → Bool) : ∀ t : LTerm, t.toKSForm.eval α = t.eval α
  | .var _ => rfl
  | .and a b => by simp [toKSForm, KSForm.eval, eval, eval_toKSForm α a, eval_toKSForm α b]
  | .or a b => by simp [toKSForm, KSForm.eval, eval, eval_toKSForm α a, eval_toKSForm α b]

/-- Evaluation depends only on variables in `t.vars`. -/
theorem eval_congr {α β : Nat → Bool} :
    ∀ t : LTerm, (∀ v ∈ t.vars, α v = β v) → t.eval α = t.eval β
  | .var v, h => h v (Finset.mem_singleton_self v)
  | .and a b, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (Finset.mem_union_left _ hv)),
          eval_congr b (fun v hv => h v (Finset.mem_union_right _ hv))]
  | .or a b, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (Finset.mem_union_left _ hv)),
          eval_congr b (fun v hv => h v (Finset.mem_union_right _ hv))]

/-- Subset evaluation `t.evalSet Y` assigns `true` to variables in `Y` and `false` outside. -/
def evalSet (t : LTerm) (Y : Finset Nat) : Bool :=
  t.eval (fun v => decide (v ∈ Y))

/-- Every `LTerm` computes a monotone Boolean function. -/
theorem eval_mono {α β : Nat → Bool} (h : ∀ v, α v = true → β v = true) :
    ∀ t : LTerm, t.eval α = true → t.eval β = true
  | .var v, hv => h v hv
  | .and a b, hab => by
      simp only [eval, Bool.and_eq_true] at hab ⊢
      exact ⟨eval_mono h a hab.1, eval_mono h b hab.2⟩
  | .or a b, hab => by
      simp only [eval, Bool.or_eq_true] at hab ⊢
      exact hab.elim (fun ha => Or.inl (eval_mono h a ha)) (fun hb => Or.inr (eval_mono h b hb))

/-- Subset monotonicity of `evalSet`. -/
theorem evalSet_mono {t : LTerm} {Y₁ Y₂ : Finset Nat} (hsub : Y₁ ⊆ Y₂)
    (h1 : t.evalSet Y₁ = true) : t.evalSet Y₂ = true :=
  eval_mono (fun _ hv => decide_eq_true (hsub (of_decide_eq_true hv))) t h1

/-- Constant-free `LTerm`s evaluate to `false` on the empty set. -/
@[simp] theorem evalSet_empty : ∀ t : LTerm, t.evalSet ∅ = false
  | .var _ => by simp [evalSet, eval]
  | .and a b => by
      change (a.evalSet ∅ && b.evalSet ∅) = false
      rw [evalSet_empty a, evalSet_empty b]; rfl
  | .or a b => by
      change (a.evalSet ∅ || b.evalSet ∅) = false
      rw [evalSet_empty a, evalSet_empty b]; rfl

/-- Constant-free `LTerm`s evaluate to `true` on any superset of `t.vars`. -/
theorem evalSet_of_vars_subset {t : LTerm} {Y : Finset Nat} (h : t.vars ⊆ Y) :
    t.evalSet Y = true := by
  induction t with
  | var v =>
      simp only [evalSet, eval, decide_eq_true_eq]
      exact h (Finset.mem_singleton_self v)
  | and a b iha ihb =>
      simp only [vars, Finset.union_subset_iff] at h
      simp only [evalSet, eval, Bool.and_eq_true]
      exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb =>
      simp only [vars, Finset.union_subset_iff] at h
      simp only [evalSet, eval, Bool.or_eq_true]
      exact Or.inl (iha h.1)

/-- Constant-free `LTerm`s evaluate to `true` on `t.vars`. -/
@[simp] theorem evalSet_vars (t : LTerm) : t.evalSet t.vars = true :=
  evalSet_of_vars_subset (Finset.Subset.refl _)

/-- `evalSet` depends only on `Y ∩ t.vars`. -/
theorem evalSet_inter_vars (t : LTerm) (Y : Finset Nat) :
    t.evalSet (Y ∩ t.vars) = t.evalSet Y :=
  eval_congr t fun v hv => by simp [hv]

/-- Evaluation of `a.and b` on a subset `Y`. -/
@[simp] theorem evalSet_and (a b : LTerm) (Y : Finset Nat) :
    (LTerm.and a b).evalSet Y = (a.evalSet Y && b.evalSet Y) := rfl

/-- Evaluation of `a.or b` on a subset `Y`. -/
@[simp] theorem evalSet_or (a b : LTerm) (Y : Finset Nat) :
    (LTerm.or a b).evalSet Y = (a.evalSet Y || b.evalSet Y) := rfl

/-- Evaluation of `var v` on a subset `Y`. -/
@[simp] theorem evalSet_var (v : Nat) (Y : Finset Nat) :
    (LTerm.var v).evalSet Y = decide (v ∈ Y) := rfl

/-- Connective-swapping De Morgan dual on `LTerm` (`∧ ↔ ∨`, preserving variable names). -/
def dualOp : LTerm → LTerm
  | .var v => .var v
  | .and a b => .or a.dualOp b.dualOp
  | .or a b => .and a.dualOp b.dualOp

/-- `dualOp` is involutive. -/
@[simp] theorem dualOp_dualOp : ∀ t : LTerm, t.dualOp.dualOp = t
  | .var _ => rfl
  | .and a b => by simp [dualOp, dualOp_dualOp a, dualOp_dualOp b]
  | .or a b => by simp [dualOp, dualOp_dualOp a, dualOp_dualOp b]

/-- `dualOp` preserves `vars`. -/
@[simp] theorem vars_dualOp : ∀ t : LTerm, t.dualOp.vars = t.vars
  | .var _ => rfl
  | .and a b => by simp [dualOp, vars, vars_dualOp a, vars_dualOp b]
  | .or a b => by simp [dualOp, vars, vars_dualOp a, vars_dualOp b]

/-- `dualOp` preserves `IsLinear`. -/
theorem isLinear_dualOp : ∀ {t : LTerm}, t.IsLinear → t.dualOp.IsLinear
  | .var _, _ => trivial
  | .and a b, ⟨ha, hb, hd⟩ => ⟨isLinear_dualOp ha, isLinear_dualOp hb, by simpa using hd⟩
  | .or a b, ⟨ha, hb, hd⟩ => ⟨isLinear_dualOp ha, isLinear_dualOp hb, by simpa using hd⟩

/-- Semantic duality of `dualOp`: `t.dualOp.eval (fun v => !α v) = !(t.eval α)`. -/
theorem eval_dualOp (α : Nat → Bool) : ∀ t : LTerm,
    t.dualOp.eval (fun v => !(α v)) = !(t.eval α)
  | .var _ => rfl
  | .and a b => by simp [dualOp, eval, eval_dualOp α a, eval_dualOp α b]
  | .or a b => by simp [dualOp, eval, eval_dualOp α a, eval_dualOp α b]

/-- Subset duality of `dualOp`: `t.dualOp.evalSet Y = !(t.evalSet (X \ Y))` for `t.vars ⊆ X`. -/
theorem evalSet_dualOp {X : Finset Nat} {t : LTerm} (hsub : t.vars ⊆ X) (Y : Finset Nat) :
    t.dualOp.evalSet Y = !(t.evalSet (X \ Y)) := by
  have h1 : t.dualOp.evalSet Y = t.dualOp.eval (fun v => !(decide (v ∈ X \ Y))) :=
    eval_congr t.dualOp fun v hv => by
      have hvX : v ∈ X := hsub (by simpa using hv)
      by_cases hY : v ∈ Y <;> simp [hvX, hY]
  rw [h1, eval_dualOp]; rfl

end LTerm

/-- Single-hole deep contexts for constant-free linear terms `LTerm`. -/
inductive LCtx where
  | hole
  | andL (C : LCtx) (R : LTerm)
  | andR (L : LTerm) (C : LCtx)
  | orL (C : LCtx) (R : LTerm)
  | orR (L : LTerm) (C : LCtx)
  deriving DecidableEq, Repr, Inhabited

namespace LCtx

/-- Plug an `LTerm` into the hole of an `LCtx`. -/
def fill : LCtx → LTerm → LTerm
  | .hole, t => t
  | .andL C R, t => .and (C.fill t) R
  | .andR L C, t => .and L (C.fill t)
  | .orL C R, t => .or (C.fill t) R
  | .orR L C, t => .or L (C.fill t)

/-- Embed an `LCtx` into `PNP.DeepInference.KSCtx`. -/
def toKSCtx : LCtx → KSCtx
  | .hole => .hole
  | .andL C R => .andL C.toKSCtx R.toKSForm
  | .andR L C => .andR L.toKSForm C.toKSCtx
  | .orL C R => .orL C.toKSCtx R.toKSForm
  | .orR L C => .orR L.toKSForm C.toKSCtx

/-- Context embedding commutes with `fill`. -/
theorem fill_toKSForm (C : LCtx) (t : LTerm) :
    (C.fill t).toKSForm = C.toKSCtx.fill t.toKSForm := by
  induction C with
  | hole => rfl
  | andL C R ih => simp [fill, toKSCtx, LTerm.toKSForm, ih]
  | andR L C ih => simp [fill, toKSCtx, LTerm.toKSForm, ih]
  | orL C R ih => simp [fill, toKSCtx, LTerm.toKSForm, ih]
  | orR L C ih => simp [fill, toKSCtx, LTerm.toKSForm, ih]

/-- Compose two `LCtx` contexts. -/
def comp : LCtx → LCtx → LCtx
  | .hole, C₂ => C₂
  | .andL C₁ R, C₂ => .andL (C₁.comp C₂) R
  | .andR L C₁, C₂ => .andR L (C₁.comp C₂)
  | .orL C₁ R, C₂ => .orL (C₁.comp C₂) R
  | .orR L C₁, C₂ => .orR L (C₁.comp C₂)

/-- Composition law for `LCtx.fill`. -/
theorem fill_comp (C₁ C₂ : LCtx) (t : LTerm) :
    (C₁.comp C₂).fill t = C₁.fill (C₂.fill t) := by
  induction C₁ with
  | hole => rfl
  | andL C R ih => simp [comp, fill, ih]
  | andR L C ih => simp [comp, fill, ih]
  | orL C R ih => simp [comp, fill, ih]
  | orR L C ih => simp [comp, fill, ih]

end LCtx

/-- Associativity-commutativity (`AC`) equivalence on constant-free terms `LTerm`, closed under
reflexivity, symmetry, transitivity, and congruence. -/
inductive ACEq : LTerm → LTerm → Prop where
  | refl (t : LTerm) : ACEq t t
  | symm {s t : LTerm} : ACEq s t → ACEq t s
  | trans {s t u : LTerm} : ACEq s t → ACEq t u → ACEq s u
  | andCong {a₁ a₂ b₁ b₂ : LTerm} : ACEq a₁ a₂ → ACEq b₁ b₂ → ACEq (.and a₁ b₁) (.and a₂ b₂)
  | orCong {a₁ a₂ b₁ b₂ : LTerm} : ACEq a₁ a₂ → ACEq b₁ b₂ → ACEq (.or a₁ b₁) (.or a₂ b₂)
  | andComm (a b : LTerm) : ACEq (.and a b) (.and b a)
  | orComm (a b : LTerm) : ACEq (.or a b) (.or b a)
  | andAssoc (a b c : LTerm) : ACEq (.and (.and a b) c) (.and a (.and b c))
  | orAssoc (a b c : LTerm) : ACEq (.or (.or a b) c) (.or a (.or b c))

namespace ACEq

/-- `AC` equivalence is closed under arbitrary deep contexts `LCtx`. -/
theorem inCtx (C : LCtx) {s t : LTerm} (h : ACEq s t) : ACEq (C.fill s) (C.fill t) := by
  induction C with
  | hole => exact h
  | andL C R ih => exact .andCong ih (.refl R)
  | andR L C ih => exact .andCong (.refl L) ih
  | orL C R ih => exact .orCong ih (.refl R)
  | orR L C ih => exact .orCong (.refl L) ih

/-- `AC` equivalence preserves the variable set `vars`. -/
theorem vars_eq {s t : LTerm} (h : ACEq s t) : s.vars = t.vars := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | andCong _ _ ih1 ih2 => simp [LTerm.vars, ih1, ih2]
  | orCong _ _ ih1 ih2 => simp [LTerm.vars, ih1, ih2]
  | andComm a b => exact Finset.union_comm a.vars b.vars
  | orComm a b => exact Finset.union_comm a.vars b.vars
  | andAssoc a b c => exact Finset.union_assoc a.vars b.vars c.vars
  | orAssoc a b c => exact Finset.union_assoc a.vars b.vars c.vars

/-- `AC` equivalence preserves syntactic linearity `IsLinear`. -/
theorem isLinear_iff {s t : LTerm} (h : ACEq s t) : s.IsLinear ↔ t.IsLinear := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | andCong h1 h2 ih1 ih2 =>
      simp only [LTerm.IsLinear, ih1, ih2, h1.vars_eq, h2.vars_eq]
  | orCong h1 h2 ih1 ih2 =>
      simp only [LTerm.IsLinear, ih1, ih2, h1.vars_eq, h2.vars_eq]
  | andComm a b =>
      simp only [LTerm.IsLinear]
      exact ⟨fun ⟨ha, hb, hd⟩ => ⟨hb, ha, hd.symm⟩, fun ⟨hb, ha, hd⟩ => ⟨ha, hb, hd.symm⟩⟩
  | orComm a b =>
      simp only [LTerm.IsLinear]
      exact ⟨fun ⟨ha, hb, hd⟩ => ⟨hb, ha, hd.symm⟩, fun ⟨hb, ha, hd⟩ => ⟨ha, hb, hd.symm⟩⟩
  | andAssoc a b c =>
      simp only [LTerm.IsLinear, LTerm.vars, Finset.disjoint_union_left,
        Finset.disjoint_union_right]
      constructor
      · rintro ⟨⟨ha, hb, hab⟩, hc, hac, hbc⟩; exact ⟨ha, ⟨hb, hc, hbc⟩, hab, hac⟩
      · rintro ⟨ha, ⟨hb, hc, hbc⟩, hab, hac⟩; exact ⟨⟨ha, hb, hab⟩, hc, hac, hbc⟩
  | orAssoc a b c =>
      simp only [LTerm.IsLinear, LTerm.vars, Finset.disjoint_union_left,
        Finset.disjoint_union_right]
      constructor
      · rintro ⟨⟨ha, hb, hab⟩, hc, hac, hbc⟩; exact ⟨ha, ⟨hb, hc, hbc⟩, hab, hac⟩
      · rintro ⟨ha, ⟨hb, hc, hbc⟩, hab, hac⟩; exact ⟨⟨ha, hb, hab⟩, hc, hac, hbc⟩

/-- `AC` equivalence preserves Boolean evaluation. -/
theorem eval_eq {s t : LTerm} (h : ACEq s t) (α : Nat → Bool) : s.eval α = t.eval α := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | andCong _ _ ih1 ih2 => simp [LTerm.eval, ih1, ih2]
  | orCong _ _ ih1 ih2 => simp [LTerm.eval, ih1, ih2]
  | andComm _ _ => exact Bool.and_comm _ _
  | orComm _ _ => exact Bool.or_comm _ _
  | andAssoc _ _ _ => exact Bool.and_assoc _ _ _
  | orAssoc _ _ _ => exact Bool.or_assoc _ _ _

/-- `AC` equivalence preserves `evalSet`. -/
theorem evalSet_eq {s t : LTerm} (h : ACEq s t) (Y : Finset Nat) :
    s.evalSet Y = t.evalSet Y :=
  h.eval_eq _

/-- `AC` equivalence preserves `#_∧`. -/
theorem numAnd_eq {s t : LTerm} (h : ACEq s t) : s.numAnd = t.numAnd := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | andCong _ _ ih1 ih2 => simp [LTerm.numAnd, ih1, ih2]
  | orCong _ _ ih1 ih2 => simp [LTerm.numAnd, ih1, ih2]
  | andComm _ _ => simp [LTerm.numAnd]; omega
  | orComm _ _ => simp [LTerm.numAnd]; omega
  | andAssoc _ _ _ => simp [LTerm.numAnd]; omega
  | orAssoc _ _ _ => simp [LTerm.numAnd]; omega

/-- `AC` equivalence preserves `#_∨`. -/
theorem numOr_eq {s t : LTerm} (h : ACEq s t) : s.numOr = t.numOr := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | andCong _ _ ih1 ih2 => simp [LTerm.numOr, ih1, ih2]
  | orCong _ _ ih1 ih2 => simp [LTerm.numOr, ih1, ih2]
  | andComm _ _ => simp [LTerm.numOr]; omega
  | orComm _ _ => simp [LTerm.numOr]; omega
  | andAssoc _ _ _ => simp [LTerm.numOr]; omega
  | orAssoc _ _ _ => simp [LTerm.numOr]; omega

/-- `AC` equivalence embeds into pure `CoSDeriv .ks` derivations (using only `AC` local rules). -/
theorem toCoSDeriv_nonempty {s t : LTerm} (h : ACEq s t) :
    Nonempty (CoSDeriv .ks s.toKSForm t.toKSForm) := by
  have hsym : ∀ {a b : LTerm}, ACEq a b →
      Nonempty (CoSDeriv .ks a.toKSForm b.toKSForm) ∧
      Nonempty (CoSDeriv .ks b.toKSForm a.toKSForm) := by
    intro a b hab
    induction hab with
    | refl x => exact ⟨⟨.refl _⟩, ⟨.refl _⟩⟩
    | symm _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ ih1 ih2 =>
        obtain ⟨⟨d1⟩, ⟨e1⟩⟩ := ih1
        obtain ⟨⟨d2⟩, ⟨e2⟩⟩ := ih2
        exact ⟨⟨d1.trans d2⟩, ⟨e2.trans e1⟩⟩
    | andCong _ _ ih1 ih2 =>
        obtain ⟨⟨d1⟩, ⟨e1⟩⟩ := ih1
        obtain ⟨⟨d2⟩, ⟨e2⟩⟩ := ih2
        exact ⟨⟨d1.andCong d2⟩, ⟨e1.andCong e2⟩⟩
    | orCong _ _ ih1 ih2 =>
        obtain ⟨⟨d1⟩, ⟨e1⟩⟩ := ih1
        obtain ⟨⟨d2⟩, ⟨e2⟩⟩ := ih2
        exact ⟨⟨d1.orCong d2⟩, ⟨e1.orCong e2⟩⟩
    | andComm x y =>
        exact ⟨⟨ksStep (.andComm x.toKSForm y.toKSForm) rfl⟩,
          ⟨ksStep (.andComm y.toKSForm x.toKSForm) rfl⟩⟩
    | orComm x y =>
        exact ⟨⟨ksStep (.orComm x.toKSForm y.toKSForm) rfl⟩,
          ⟨ksStep (.orComm y.toKSForm x.toKSForm) rfl⟩⟩
    | andAssoc x y z =>
        exact ⟨⟨ksStep (.andAssocL x.toKSForm y.toKSForm z.toKSForm) rfl⟩,
          ⟨ksStep (.andAssocR x.toKSForm y.toKSForm z.toKSForm) rfl⟩⟩
    | orAssoc x y z =>
        exact ⟨⟨ksStep (.orAssocL x.toKSForm y.toKSForm z.toKSForm) rfl⟩,
          ⟨ksStep (.orAssocR x.toKSForm y.toKSForm z.toKSForm) rfl⟩⟩
  exact (hsym h).1

/-- `ACEq` commutes with `LTerm.dualOp`. -/
theorem dualOp {s t : LTerm} (h : ACEq s t) : ACEq s.dualOp t.dualOp := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | andCong _ _ ih1 ih2 => exact .orCong ih1 ih2
  | orCong _ _ ih1 ih2 => exact .andCong ih1 ih2
  | andComm _ _ => exact .orComm _ _
  | orComm _ _ => exact .andComm _ _
  | andAssoc _ _ _ => exact .orAssoc _ _ _
  | orAssoc _ _ _ => exact .andAssoc _ _ _

end ACEq

/-! ## Section 2: Relation Webs (`W(t)`), Restrictions, and Propositions 3.3, 3.5, 3.6 -/

namespace LTerm

/-- Decidable `∧`-edge relation of the relation web `W(t)` (Definition 3.1): `andEdgeB t x y`
holds iff `x ≠ y` occur in `t` and their least common connective in `t` is `∧`. -/
def andEdgeB : LTerm → Nat → Nat → Bool
  | .var _, _, _ => false
  | .and a b, x, y =>
      (decide (x ∈ a.vars) && decide (y ∈ b.vars)) ||
      (decide (x ∈ b.vars) && decide (y ∈ a.vars)) ||
      andEdgeB a x y || andEdgeB b x y
  | .or a b, x, y => andEdgeB a x y || andEdgeB b x y

/-- Decidable `∨`-edge relation of the relation web `W(t)` (Definition 3.1): `orEdgeB t x y`
holds iff `x ≠ y` occur in `t` and their least common connective in `t` is `∨`. -/
def orEdgeB : LTerm → Nat → Nat → Bool
  | .var _, _, _ => false
  | .and a b, x, y => orEdgeB a x y || orEdgeB b x y
  | .or a b, x, y =>
      (decide (x ∈ a.vars) && decide (y ∈ b.vars)) ||
      (decide (x ∈ b.vars) && decide (y ∈ a.vars)) ||
      orEdgeB a x y || orEdgeB b x y

/-- Propositional `∧`-edge predicate in the relation web `W(t)`. -/
abbrev andEdge (t : LTerm) (x y : Nat) : Prop := t.andEdgeB x y = true

/-- Propositional `∨`-edge predicate in the relation web `W(t)`. -/
abbrev orEdge (t : LTerm) (x y : Nat) : Prop := t.orEdgeB x y = true

/-- Any `∧`-edge endpoint belongs to `t.vars`. -/
theorem andEdge_mem_vars : ∀ {t : LTerm} {x y : Nat},
    t.andEdge x y → x ∈ t.vars ∧ y ∈ t.vars
  | .var _, _, _, h => by simp [andEdge, andEdgeB] at h
  | .and a b, x, y, h => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (((⟨hx, hy⟩ | ⟨hx, hy⟩) | ha) | hb)
      · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ hy⟩
      · exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_left _ hy⟩
      · have ⟨hx, hy⟩ := andEdge_mem_vars ha
        exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
      · have ⟨hx, hy⟩ := andEdge_mem_vars hb
        exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩
  | .or a b, x, y, h => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true] at h
      rcases h with ha | hb
      · have ⟨hx, hy⟩ := andEdge_mem_vars ha
        exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
      · have ⟨hx, hy⟩ := andEdge_mem_vars hb
        exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy⟩

/-- `dualOp` swaps `andEdge` and `orEdge`. -/
theorem andEdge_dualOp (t : LTerm) (x y : Nat) : t.dualOp.andEdge x y ↔ t.orEdge x y := by
  induction t with
  | var _ => simp [dualOp, andEdge, andEdgeB, orEdge, orEdgeB]
  | and a b iha ihb => simp [dualOp, andEdge, andEdgeB, orEdge, orEdgeB, iha, ihb]
  | or a b iha ihb => simp [dualOp, andEdge, andEdgeB, orEdge, orEdgeB, iha, ihb]

/-- `dualOp` swaps `orEdge` and `andEdge`. -/
theorem orEdge_dualOp (t : LTerm) (x y : Nat) : t.dualOp.orEdge x y ↔ t.andEdge x y := by
  simpa [dualOp_dualOp] using (andEdge_dualOp t.dualOp x y).symm

/-- Any `∨`-edge endpoint belongs to `t.vars`. -/
theorem orEdge_mem_vars {t : LTerm} {x y : Nat} (h : t.orEdge x y) :
    x ∈ t.vars ∧ y ∈ t.vars := by
  simpa [vars_dualOp] using andEdge_mem_vars ((andEdge_dualOp t x y).mpr h)

/-- Symmetry of `andEdge`. -/
theorem andEdge_symm : ∀ {t : LTerm} {x y : Nat}, t.andEdge x y → t.andEdge y x
  | .var _, _, _, h => by simp [andEdge, andEdgeB] at h
  | .and a b, x, y, h => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      rcases h with (((⟨hx, hy⟩ | ⟨hx, hy⟩) | ha) | hb)
      · exact Or.inl (Or.inl (Or.inr ⟨hy, hx⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hy, hx⟩))
      · exact Or.inl (Or.inr (andEdge_symm ha))
      · exact Or.inr (andEdge_symm hb)
  | .or a b, x, y, h => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true] at h ⊢
      exact h.elim (fun ha => Or.inl (andEdge_symm ha)) (fun hb => Or.inr (andEdge_symm hb))

/-- Symmetry of `orEdge`. -/
theorem orEdge_symm {t : LTerm} {x y : Nat} (h : t.orEdge x y) : t.orEdge y x :=
  (andEdge_dualOp t y x).mp (andEdge_symm ((andEdge_dualOp t x y).mpr h))

/-- Irreflexivity of `andEdge` for linear terms. -/
theorem andEdge_irrefl : ∀ {t : LTerm}, t.IsLinear → ∀ x, ¬ t.andEdge x x
  | .var _, _, _, h => by simp [andEdge, andEdgeB] at h
  | .and a b, ⟨ha, hb, hd⟩, x, h => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ha') | hb')
      · exact Finset.disjoint_left.mp hd h1 h2
      · exact Finset.disjoint_left.mp hd h2 h1
      · exact andEdge_irrefl ha x ha'
      · exact andEdge_irrefl hb x hb'
  | .or a b, ⟨ha, hb, _⟩, x, h => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true] at h
      exact h.elim (andEdge_irrefl ha x) (andEdge_irrefl hb x)

/-- Irreflexivity of `orEdge` for linear terms. -/
theorem orEdge_irrefl {t : LTerm} (ht : t.IsLinear) (x : Nat) : ¬ t.orEdge x x :=
  fun h => andEdge_irrefl (isLinear_dualOp ht) x ((andEdge_dualOp t x x).mpr h)

private theorem andEdge_or_orEdge_aux : ∀ {t : LTerm},
    ∀ {x y : Nat}, x ∈ t.vars → y ∈ t.vars → x ≠ y → t.andEdge x y ∨ t.orEdge x y
  | .var _, _, _, hx, hy, hne => by
      simp only [vars, Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim
  | .and a b, x, y, hx, hy, hne => by
      simp only [vars, Finset.mem_union] at hx hy
      rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact (andEdge_or_orEdge_aux hxa hya hne).imp
          (fun h => by simp [andEdge, andEdgeB, h]) (fun h => by simp [orEdge, orEdgeB, h])
      · exact Or.inl (by simp [andEdge, andEdgeB, hxa, hyb])
      · exact Or.inl (by simp [andEdge, andEdgeB, hxb, hya])
      · exact (andEdge_or_orEdge_aux hxb hyb hne).imp
          (fun h => by simp [andEdge, andEdgeB, h]) (fun h => by simp [orEdge, orEdgeB, h])
  | .or a b, x, y, hx, hy, hne => by
      simp only [vars, Finset.mem_union] at hx hy
      rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact (andEdge_or_orEdge_aux hxa hya hne).imp
          (fun h => by simp [andEdge, andEdgeB, h]) (fun h => by simp [orEdge, orEdgeB, h])
      · exact Or.inr (by simp [orEdge, orEdgeB, hxa, hyb])
      · exact Or.inr (by simp [orEdge, orEdgeB, hxb, hya])
      · exact (andEdge_or_orEdge_aux hxb hyb hne).imp
          (fun h => by simp [andEdge, andEdgeB, h]) (fun h => by simp [orEdge, orEdgeB, h])

private theorem not_andEdge_and_orEdge : ∀ {t : LTerm}, t.IsLinear →
    ∀ {x y : Nat}, ¬ (t.andEdge x y ∧ t.orEdge x y)
  | .var _, _, _, _, ⟨ha, _⟩ => by simp [andEdge, andEdgeB] at ha
  | .and a b, ⟨ha, hb, hd⟩, x, y, ⟨hand, hor⟩ => by
      simp only [orEdge, orEdgeB, Bool.or_eq_true] at hor
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hand
      rcases hor with hoa | hob
      · have hxa := (orEdge_mem_vars hoa).1; have hya := (orEdge_mem_vars hoa).2
        rcases hand with (((⟨_, h⟩ | ⟨h, _⟩) | haa) | hbb)
        · exact Finset.disjoint_left.mp hd hya h
        · exact Finset.disjoint_left.mp hd hxa h
        · exact not_andEdge_and_orEdge ha ⟨haa, hoa⟩
        · exact Finset.disjoint_left.mp hd hxa (andEdge_mem_vars hbb).1
      · have hxb := (orEdge_mem_vars hob).1; have hyb := (orEdge_mem_vars hob).2
        rcases hand with (((⟨h, _⟩ | ⟨_, h⟩) | haa) | hbb)
        · exact Finset.disjoint_left.mp hd h hxb
        · exact Finset.disjoint_left.mp hd h hyb
        · exact Finset.disjoint_left.mp hd (andEdge_mem_vars haa).1 hxb
        · exact not_andEdge_and_orEdge hb ⟨hbb, hob⟩
  | .or a b, ⟨ha, hb, hd⟩, x, y, ⟨hand, hor⟩ => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true] at hand
      simp only [orEdge, orEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hor
      rcases hand with haa | hab
      · have hxa := (andEdge_mem_vars haa).1; have hya := (andEdge_mem_vars haa).2
        rcases hor with (((⟨_, h⟩ | ⟨h, _⟩) | hoa) | hob)
        · exact Finset.disjoint_left.mp hd hya h
        · exact Finset.disjoint_left.mp hd hxa h
        · exact not_andEdge_and_orEdge ha ⟨haa, hoa⟩
        · exact Finset.disjoint_left.mp hd hxa (orEdge_mem_vars hob).1
      · have hxb := (andEdge_mem_vars hab).1; have hyb := (andEdge_mem_vars hab).2
        rcases hor with (((⟨h, _⟩ | ⟨_, h⟩) | hoa) | hob)
        · exact Finset.disjoint_left.mp hd h hxb
        · exact Finset.disjoint_left.mp hd h hyb
        · exact Finset.disjoint_left.mp hd (orEdge_mem_vars hoa).1 hxb
        · exact not_andEdge_and_orEdge hb ⟨hab, hob⟩

/-- Dichotomy of relation webs: for distinct `x, y ∈ t.vars` of a linear term `t`, exactly one
of `andEdge t x y` and `orEdge t x y` holds. -/
theorem andEdge_or_orEdge {t : LTerm} (ht : t.IsLinear)
    {x y : Nat} (hx : x ∈ t.vars) (hy : y ∈ t.vars) (hne : x ≠ y) :
    (t.andEdge x y ∧ ¬ t.orEdge x y) ∨ (t.orEdge x y ∧ ¬ t.andEdge x y) :=
  (andEdge_or_orEdge_aux hx hy hne).imp
    (fun h => ⟨h, fun ho => not_andEdge_and_orEdge ht ⟨h, ho⟩⟩)
    (fun h => ⟨h, fun ha => not_andEdge_and_orEdge ht ⟨ha, h⟩⟩)

/-- On distinct variables of a linear term, `orEdge t x y ↔ ¬ andEdge t x y`. -/
theorem orEdge_iff_not_andEdge {t : LTerm} (ht : t.IsLinear) {x y : Nat}
    (hx : x ∈ t.vars) (hy : y ∈ t.vars) (hne : x ≠ y) :
    t.orEdge x y ↔ ¬ t.andEdge x y := by
  rcases andEdge_or_orEdge ht hx hy hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => (h2 h).elim, fun h => (h h1).elim⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩

/-- Finset of canonical ordered pairs `(x, y)` with `x < y` in `t.vars`. -/
def webPairs (X : Finset Nat) : Finset (Nat × Nat) :=
  (X ×ˢ X).filter fun p => p.1 < p.2

/-- Exact cardinality of `webPairs X`: `|X| * (|X| - 1) / 2`. -/
theorem card_webPairs (X : Finset Nat) :
    (webPairs X).card = X.card * (X.card - 1) / 2 := by
  have hdisj : Disjoint (webPairs X) ((X ×ˢ X).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [webPairs, Finset.mem_filter] at h1 h2
    omega
  have hdiag : Disjoint (webPairs X ∪ (X ×ˢ X).filter fun p => p.2 < p.1)
      ((X ×ˢ X).filter fun p => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [webPairs, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hunion : (webPairs X ∪ (X ×ˢ X).filter fun p => p.2 < p.1) ∪
      (X ×ˢ X).filter (fun p => p.1 = p.2) = X ×ˢ X := by
    ext ⟨a, b⟩
    simp only [webPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  have hswap : ((X ×ˢ X).filter fun p => p.2 < p.1).card = (webPairs X).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [webPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl
    · intro ⟨a, b⟩ hab
      simp only [webPairs, Finset.mem_filter, Finset.mem_product] at hab
      exact ⟨(b, a), by simp [hab.1.1, hab.1.2, hab.2], rfl⟩
  have hdiag_card : ((X ×ˢ X).filter fun p => p.1 = p.2).card = X.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Finset.mem_filter] at h1 h2; dsimp only at heq
      subst heq; rw [← h1.2, ← h2.2]
    · intro a ha; exact ⟨(a, a), by simp [ha], rfl⟩
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdiag, Finset.card_union_of_disjoint hdisj, hswap, hdiag_card,
      Finset.card_product] at htot
  have hmul : X.card * (X.card - 1) = X.card * X.card - X.card := by
    cases h : X.card with
    | zero => simp
    | succ k => rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Number of `∧`-labelled edges `e_∧(t)` in the relation web `W(t)`. -/
def eAnd (t : LTerm) : Nat :=
  ((webPairs t.vars).filter fun p => t.andEdgeB p.1 p.2).card

/-- Number of `∨`-labelled edges `e_∨(t)` in the relation web `W(t)`. -/
def eOr (t : LTerm) : Nat :=
  ((webPairs t.vars).filter fun p => t.orEdgeB p.1 p.2).card

/-- **DS16 Proposition 3.3:** For every constant-free negation-free linear term `t` on `n`
variables, `e_∧(t) + e_∨(t) = n (n - 1) / 2`, and hence `e_∧(t), e_∨(t) ≤ n (n - 1) / 2`. -/
theorem ds16_prop3_3 {t : LTerm} (ht : t.IsLinear) :
    t.eAnd + t.eOr = t.vars.card * (t.vars.card - 1) / 2 ∧
    t.eAnd ≤ t.vars.card * (t.vars.card - 1) / 2 ∧
    t.eOr ≤ t.vars.card * (t.vars.card - 1) / 2 := by
  have hdisj : Disjoint ((webPairs t.vars).filter fun p => t.andEdgeB p.1 p.2)
      ((webPairs t.vars).filter fun p => t.orEdgeB p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [webPairs, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hne : p.1 ≠ p.2 := Nat.ne_of_lt h1.1.2
    exact (orEdge_iff_not_andEdge ht h1.1.1.1 h1.1.1.2 hne).mp h2.2 h1.2
  have hunion : (webPairs t.vars).filter (fun p => t.andEdgeB p.1 p.2) ∪
      (webPairs t.vars).filter (fun p => t.orEdgeB p.1 p.2) = webPairs t.vars := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hp' := hp
      simp only [webPairs, Finset.mem_filter, Finset.mem_product] at hp'
      rcases andEdge_or_orEdge ht hp'.1.1 hp'.1.2 (Nat.ne_of_lt hp'.2) with ⟨ha, _⟩ | ⟨ho, _⟩
      · exact Or.inl ⟨hp, ha⟩
      · exact Or.inr ⟨hp, ho⟩
  have hsum : t.eAnd + t.eOr = t.vars.card * (t.vars.card - 1) / 2 := by
    unfold eAnd eOr
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_webPairs]
  exact ⟨hsum, by omega, by omega⟩

/-- `ACEq` preserves `andEdge`. -/
theorem andEdge_of_acEq {s t : LTerm} (h : ACEq s t) (x y : Nat) :
    s.andEdge x y ↔ t.andEdge x y := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | andCong h1 h2 ih1 ih2 =>
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        h1.vars_eq, h2.vars_eq, ih1, ih2]
  | orCong _ _ ih1 ih2 =>
      simp only [andEdge, andEdgeB, Bool.or_eq_true, ih1, ih2]
  | andComm a b =>
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; tauto
  | orComm a b =>
      simp only [andEdge, andEdgeB, Bool.or_eq_true]; tauto
  | andAssoc a b c =>
      simp only [andEdge, andEdgeB, vars, Finset.mem_union, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; tauto
  | orAssoc a b c =>
      simp only [andEdge, andEdgeB, Bool.or_eq_true]; tauto

/-- `ACEq` preserves `eAnd` and `eOr`. -/
theorem eAnd_eq_of_acEq {s t : LTerm} (h : ACEq s t) : s.eAnd = t.eAnd := by
  unfold eAnd
  rw [h.vars_eq]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => andEdge_of_acEq h p.1 p.2

/-- Restrict an `LTerm` to variables in `U`, dropping leaves outside `U` and collapsing unary
connectives. Returns `none` iff `t.vars ∩ U = ∅`. -/
def restrictOpt (U : Finset Nat) : LTerm → Option LTerm
  | .var v => if v ∈ U then some (.var v) else none
  | .and a b =>
      match restrictOpt U a, restrictOpt U b with
      | some a', some b' => some (.and a' b')
      | some a', none => some a'
      | none, some b' => some b'
      | none, none => none
  | .or a b =>
      match restrictOpt U a, restrictOpt U b with
      | some a', some b' => some (.or a' b')
      | some a', none => some a'
      | none, some b' => some b'
      | none, none => none

/-- `restrictOpt U t = none` iff `Disjoint t.vars U`. -/
theorem restrictOpt_eq_none_iff (U : Finset Nat) : ∀ t : LTerm,
    t.restrictOpt U = none ↔ Disjoint t.vars U
  | .var v => by
      simp [restrictOpt, vars]
  | .and a b => by
      have iha := restrictOpt_eq_none_iff U a
      have ihb := restrictOpt_eq_none_iff U b
      simp only [restrictOpt, vars, Finset.disjoint_union_left]
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;>
        simp_all
  | .or a b => by
      have iha := restrictOpt_eq_none_iff U a
      have ihb := restrictOpt_eq_none_iff U b
      simp only [restrictOpt, vars, Finset.disjoint_union_left]
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;>
        simp_all

/-- Whenever `restrictOpt U t = some r`, we have `r.vars = t.vars ∩ U`. -/
theorem restrictOpt_vars {U : Finset Nat} : ∀ {t r : LTerm},
    t.restrictOpt U = some r → r.vars = t.vars ∩ U
  | .var v, r, h => by
      simp only [restrictOpt] at h
      split at h
      · next hv => injection h with h; subst h; simp [vars, hv]
      · cases h
  | .and a b, r, h => by
      simp only [restrictOpt] at h
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;> rw [ha, hb] at h
      · cases h
      · injection h with h; subst h
        have hda := (restrictOpt_eq_none_iff U a).mp ha
        have hvb := restrictOpt_vars hb
        rw [hvb, vars, Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hda, Finset.empty_union]
      · injection h with h; subst h
        have hdb := (restrictOpt_eq_none_iff U b).mp hb
        have hva := restrictOpt_vars ha
        rw [hva, vars, Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hdb, Finset.union_empty]
      · injection h with h; subst h
        rw [vars, vars, restrictOpt_vars ha, restrictOpt_vars hb, Finset.union_inter_distrib_right]
  | .or a b, r, h => by
      simp only [restrictOpt] at h
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;> rw [ha, hb] at h
      · cases h
      · injection h with h; subst h
        have hda := (restrictOpt_eq_none_iff U a).mp ha
        have hvb := restrictOpt_vars hb
        rw [hvb, vars, Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hda, Finset.empty_union]
      · injection h with h; subst h
        have hdb := (restrictOpt_eq_none_iff U b).mp hb
        have hva := restrictOpt_vars ha
        rw [hva, vars, Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hdb, Finset.union_empty]
      · injection h with h; subst h
        rw [vars, vars, restrictOpt_vars ha, restrictOpt_vars hb, Finset.union_inter_distrib_right]

/-- `restrictOpt` preserves syntactic linearity. -/
theorem restrictOpt_isLinear {U : Finset Nat} : ∀ {t r : LTerm},
    t.IsLinear → t.restrictOpt U = some r → r.IsLinear
  | .var _, r, _, h => by
      simp only [restrictOpt] at h; split at h
      · injection h with h; subst h; trivial
      · cases h
  | .and a b, r, ⟨haL, hbL, hdisj⟩, h => by
      simp only [restrictOpt] at h
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;> rw [ha, hb] at h
      · cases h
      · injection h with h; subst h; exact restrictOpt_isLinear hbL hb
      · injection h with h; subst h; exact restrictOpt_isLinear haL ha
      · injection h with h; subst h
        refine ⟨restrictOpt_isLinear haL ha, restrictOpt_isLinear hbL hb, ?_⟩
        rw [restrictOpt_vars ha, restrictOpt_vars hb]
        exact hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  | .or a b, r, ⟨haL, hbL, hdisj⟩, h => by
      simp only [restrictOpt] at h
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;> rw [ha, hb] at h
      · cases h
      · injection h with h; subst h; exact restrictOpt_isLinear hbL hb
      · injection h with h; subst h; exact restrictOpt_isLinear haL ha
      · injection h with h; subst h
        refine ⟨restrictOpt_isLinear haL ha, restrictOpt_isLinear hbL hb, ?_⟩
        rw [restrictOpt_vars ha, restrictOpt_vars hb]
        exact hdisj.mono Finset.inter_subset_left Finset.inter_subset_left

/-- `restrictOpt U t` induces the exact subgraph of `W(t)` on `t.vars ∩ U`. -/
theorem andEdge_restrictOpt {U : Finset Nat} : ∀ {t r : LTerm},
    t.restrictOpt U = some r → ∀ {x y : Nat}, x ∈ U → y ∈ U →
      (r.andEdge x y ↔ t.andEdge x y)
  | .var _, r, h, x, y, _, _ => by
      simp only [restrictOpt] at h; split at h
      · injection h with h; subst h; rfl
      · cases h
  | .and a b, r, h, x, y, hxU, hyU => by
      simp only [restrictOpt] at h
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;> rw [ha, hb] at h
      · cases h
      · injection h with h; subst h
        have hda := (restrictOpt_eq_none_iff U a).mp ha
        have hxna : x ∉ a.vars := fun hx => Finset.disjoint_left.mp hda hx hxU
        have hyna : y ∉ a.vars := fun hy => Finset.disjoint_left.mp hda hy hyU
        have hna : ¬ a.andEdge x y := fun h' => hxna (andEdge_mem_vars h').1
        rw [andEdge_restrictOpt hb hxU hyU]
        simp [andEdge, andEdgeB, hxna, hyna, show a.andEdgeB x y = false by
          cases h' : a.andEdgeB x y with | false => rfl | true => exact (hna h').elim]
      · injection h with h; subst h
        have hdb := (restrictOpt_eq_none_iff U b).mp hb
        have hxnb : x ∉ b.vars := fun hx => Finset.disjoint_left.mp hdb hx hxU
        have hynb : y ∉ b.vars := fun hy => Finset.disjoint_left.mp hdb hy hyU
        have hnb : ¬ b.andEdge x y := fun h' => hxnb (andEdge_mem_vars h').1
        rw [andEdge_restrictOpt ha hxU hyU]
        simp [andEdge, andEdgeB, hxnb, hynb, show b.andEdgeB x y = false by
          cases h' : b.andEdgeB x y with | false => rfl | true => exact (hnb h').elim]
      · injection h with h; subst h
        have iha := andEdge_restrictOpt ha hxU hyU
        have ihb := andEdge_restrictOpt hb hxU hyU
        simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          restrictOpt_vars ha, restrictOpt_vars hb, Finset.mem_inter, hxU, hyU, and_true] at iha ihb ⊢
        rw [iha, ihb]
  | .or a b, r, h, x, y, hxU, hyU => by
      simp only [restrictOpt] at h
      cases ha : a.restrictOpt U <;> cases hb : b.restrictOpt U <;> rw [ha, hb] at h
      · cases h
      · injection h with h; subst h
        have hda := (restrictOpt_eq_none_iff U a).mp ha
        have hxna : x ∉ a.vars := fun hx => Finset.disjoint_left.mp hda hx hxU
        have hna : ¬ a.andEdge x y := fun h' => hxna (andEdge_mem_vars h').1
        rw [andEdge_restrictOpt hb hxU hyU]
        simp [andEdge, andEdgeB, show a.andEdgeB x y = false by
          cases h' : a.andEdgeB x y with | false => rfl | true => exact (hna h').elim]
      · injection h with h; subst h
        have hdb := (restrictOpt_eq_none_iff U b).mp hb
        have hxnb : x ∉ b.vars := fun hx => Finset.disjoint_left.mp hdb hx hxU
        have hnb : ¬ b.andEdge x y := fun h' => hxnb (andEdge_mem_vars h').1
        rw [andEdge_restrictOpt ha hxU hyU]
        simp [andEdge, andEdgeB, show b.andEdgeB x y = false by
          cases h' : b.andEdgeB x y with | false => rfl | true => exact (hnb h').elim]
      · injection h with h; subst h
        have iha := andEdge_restrictOpt ha hxU hyU
        have ihb := andEdge_restrictOpt hb hxU hyU
        simp only [andEdge, andEdgeB, Bool.or_eq_true] at iha ihb ⊢
        rw [iha, ihb]

/-- When `t.vars ⊆ U`, `restrictOpt U t = some t`. -/
theorem restrictOpt_of_subset {U : Finset Nat} : ∀ {t : LTerm},
    t.vars ⊆ U → t.restrictOpt U = some t
  | .var v, h => by simp [restrictOpt, h (Finset.mem_singleton_self v)]
  | .and a b, h => by
      simp only [vars, Finset.union_subset_iff] at h
      simp [restrictOpt, restrictOpt_of_subset h.1, restrictOpt_of_subset h.2]
  | .or a b, h => by
      simp only [vars, Finset.union_subset_iff] at h
      simp [restrictOpt, restrictOpt_of_subset h.1, restrictOpt_of_subset h.2]

/-- Total restriction `restrictTerm U t` returning an `LTerm` (guaranteed valid when
`(t.vars ∩ U).Nonempty`). -/
def restrictTerm (U : Finset Nat) (t : LTerm) : LTerm :=
  (t.restrictOpt U).getD t

/-- Whenever `(t.vars ∩ U).Nonempty`, `t.restrictOpt U = some (t.restrictTerm U)`. -/
theorem restrictOpt_eq_some_restrictTerm {U : Finset Nat} {t : LTerm}
    (hne : (t.vars ∩ U).Nonempty) :
    t.restrictOpt U = some (t.restrictTerm U) := by
  cases h : t.restrictOpt U with
  | none =>
      exfalso
      have hd := (restrictOpt_eq_none_iff U t).mp h
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hne
      exact Finset.not_nonempty_empty hne
  | some r => simp [restrictTerm, h]

/-- Combine two `Option LTerm` values with `LTerm.or` (matching `restrictOpt` on `.or`). -/
private def orOpt : Option LTerm → Option LTerm → Option LTerm
  | some a, some b => some (.or a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

/-- `ACEq`-lift to `Option LTerm` (`none` iff `none`, `some` iff `ACEq`). -/
private def acEqOpt : Option LTerm → Option LTerm → Prop
  | none, none => True
  | some a, some b => ACEq a b
  | _, _ => False

/-- `orOpt` respects `acEqOpt` and satisfies `AC` associativity and commutativity. -/
private theorem acEqOpt_orOpt_comm (x y : Option LTerm) :
    acEqOpt (orOpt x y) (orOpt y x) := by
  cases x <;> cases y <;> simp [orOpt, acEqOpt]
  · exact .refl _
  · exact .refl _
  · exact .orComm _ _

/-- `orOpt` is associative up to `acEqOpt`. -/
private theorem acEqOpt_orOpt_assoc (x y z : Option LTerm) :
    acEqOpt (orOpt (orOpt x y) z) (orOpt x (orOpt y z)) := by
  cases x <;> cases y <;> cases z <;> simp [orOpt, acEqOpt]
  all_goals first | exact .refl _ | exact .orAssoc _ _ _

/-- `orOpt` is a congruence for `acEqOpt`. -/
private theorem acEqOpt_orOpt_cong {x₁ x₂ y₁ y₂ : Option LTerm}
    (hx : acEqOpt x₁ x₂) (hy : acEqOpt y₁ y₂) :
    acEqOpt (orOpt x₁ y₁) (orOpt x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp [acEqOpt, orOpt] at hx hy ⊢
  all_goals first | exact hx | exact hy | exact .orCong hx hy

/-- `acEqOpt` is transitive. -/
private theorem acEqOpt_trans {x y z : Option LTerm}
    (h1 : acEqOpt x y) (h2 : acEqOpt y z) : acEqOpt x z := by
  cases x <;> cases y <;> cases z <;> simp [acEqOpt] at h1 h2 ⊢
  exact h1.trans h2

/-- `acEqOpt` is symmetric. -/
private theorem acEqOpt_symm {x y : Option LTerm} (h : acEqOpt x y) : acEqOpt y x := by
  cases x <;> cases y <;> simp [acEqOpt] at h ⊢
  exact h.symm

/-- Unified option-level split: if `s.vars ⊆ U₁ ∪ U₂` (disjoint) with no `∧`-edge between `U₁`
and `U₂`, then `some s =_{AC} orOpt (s.restrictOpt U₁) (s.restrictOpt U₂)`. -/
private theorem acEqOpt_or_split {U₁ U₂ : Finset Nat} :
    ∀ {s : LTerm}, s.IsLinear → Disjoint U₁ U₂ → s.vars ⊆ U₁ ∪ U₂ →
      (∀ x ∈ U₁, ∀ y ∈ U₂, ¬ s.andEdge x y) →
      acEqOpt (some s) (orOpt (s.restrictOpt U₁) (s.restrictOpt U₂))
  | .var v, _, hdisj, hsub, _ => by
      have hv : v ∈ U₁ ∪ U₂ := hsub (Finset.mem_singleton_self v)
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · have hv2 : v ∉ U₂ := Finset.disjoint_left.mp hdisj hv1
        simp [restrictOpt, hv1, hv2, orOpt, acEqOpt]; exact .refl _
      · have hv1 : v ∉ U₁ := Finset.disjoint_right.mp hdisj hv2
        simp [restrictOpt, hv1, hv2, orOpt, acEqOpt]; exact .refl _
  | .and a b, ⟨_, _, _⟩, hdisj, hsub, hno => by
      simp only [vars, Finset.union_subset_iff] at hsub
      by_cases h1 : a.vars ⊆ U₁
      · have hb1 : b.vars ⊆ U₁ := fun y hy =>
          (Finset.mem_union.mp (hsub.2 hy)).resolve_right fun hy2 => by
            obtain ⟨x, hx⟩ := a.vars_nonempty
            exact hno x (h1 hx) y hy2 (by simp [andEdge, andEdgeB, hx, hy])
        have hU1 : (LTerm.and a b).vars ⊆ U₁ := Finset.union_subset h1 hb1
        have hdisj2 : Disjoint (LTerm.and a b).vars U₂ := hdisj.mono_left hU1
        rw [restrictOpt_of_subset hU1, (restrictOpt_eq_none_iff U₂ _).mpr hdisj2]
        exact .refl _
      · have ha2 : a.vars ⊆ U₂ := by
          obtain ⟨y0, hy0a, hy0n1⟩ := Finset.not_subset.mp h1
          have hy02 : y0 ∈ U₂ := (Finset.mem_union.mp (hsub.1 hy0a)).resolve_left hy0n1
          have hb2 : b.vars ⊆ U₂ := fun z hz =>
            (Finset.mem_union.mp (hsub.2 hz)).resolve_left fun hz1 =>
              hno z hz1 y0 hy02 (by simp [andEdge, andEdgeB, hz, hy0a])
          exact fun x hx => (Finset.mem_union.mp (hsub.1 hx)).resolve_left fun hx1 => by
            obtain ⟨z, hz⟩ := b.vars_nonempty
            exact hno x hx1 z (hb2 hz) (by simp [andEdge, andEdgeB, hx, hz])
        have hb2 : b.vars ⊆ U₂ := fun z hz =>
          (Finset.mem_union.mp (hsub.2 hz)).resolve_left fun hz1 => by
            obtain ⟨x, hx⟩ := a.vars_nonempty
            exact hno z hz1 x (ha2 hx) (by simp [andEdge, andEdgeB, hx, hz])
        have hU2 : (LTerm.and a b).vars ⊆ U₂ := Finset.union_subset ha2 hb2
        have hdisj1 : Disjoint (LTerm.and a b).vars U₁ := hdisj.symm.mono_left hU2
        rw [(restrictOpt_eq_none_iff U₁ _).mpr hdisj1, restrictOpt_of_subset hU2]
        exact .refl _
  | .or a b, ⟨haL, hbL, _⟩, hdisj, hsub, hno => by
      simp only [vars, Finset.union_subset_iff] at hsub
      have iha := acEqOpt_or_split haL hdisj hsub.1 (fun x hx y hy h => hno x hx y hy (by simp [andEdge, andEdgeB, h]))
      have ihb := acEqOpt_or_split hbL hdisj hsub.2 (fun x hx y hy h => hno x hx y hy (by simp [andEdge, andEdgeB, h]))
      change acEqOpt (orOpt (some a) (some b))
        (orOpt (orOpt (a.restrictOpt U₁) (b.restrictOpt U₁))
               (orOpt (a.restrictOpt U₂) (b.restrictOpt U₂)))
      refine acEqOpt_trans (acEqOpt_orOpt_cong iha ihb) ?_
      refine acEqOpt_trans (acEqOpt_orOpt_assoc _ _ _) ?_
      refine acEqOpt_trans (acEqOpt_orOpt_cong (by cases a.restrictOpt U₁ <;> simp [acEqOpt]; exact .refl _)
        (acEqOpt_trans (acEqOpt_symm (acEqOpt_orOpt_assoc _ _ _))
          (acEqOpt_trans (acEqOpt_orOpt_cong (acEqOpt_orOpt_comm _ _)
            (by cases b.restrictOpt U₂ <;> simp [acEqOpt]; exact .refl _))
            (acEqOpt_orOpt_assoc _ _ _)))) (acEqOpt_symm (acEqOpt_orOpt_assoc _ _ _))

/-- If `s.vars ⊆ U₁ ∪ U₂` (disjoint, both met by `s`) with no `∧`-edge between `U₁` and `U₂`,
then `s =_{AC} (s|_{U₁}) ∨ (s|_{U₂})`. -/
theorem acEq_or_of_no_andEdge {U₁ U₂ : Finset Nat} {s : LTerm}
    (hs : s.IsLinear) (hdisj : Disjoint U₁ U₂) (hsub : s.vars ⊆ U₁ ∪ U₂)
    (h1 : (s.vars ∩ U₁).Nonempty) (h2 : (s.vars ∩ U₂).Nonempty)
    (hno : ∀ x ∈ U₁, ∀ y ∈ U₂, ¬ s.andEdge x y) :
    ACEq s (.or (s.restrictTerm U₁) (s.restrictTerm U₂)) := by
  have h := acEqOpt_or_split hs hdisj hsub hno
  rw [restrictOpt_eq_some_restrictTerm h1, restrictOpt_eq_some_restrictTerm h2] at h
  exact h

/-- `restrictOpt` commutes with `dualOp`. -/
theorem restrictOpt_dualOp (U : Finset Nat) : ∀ t : LTerm,
    t.dualOp.restrictOpt U = (t.restrictOpt U).map LTerm.dualOp
  | .var v => by simp [dualOp, restrictOpt]
  | .and a b => by
      simp only [dualOp, restrictOpt, restrictOpt_dualOp U a, restrictOpt_dualOp U b]
      cases a.restrictOpt U <;> cases b.restrictOpt U <;> rfl
  | .or a b => by
      simp only [dualOp, restrictOpt, restrictOpt_dualOp U a, restrictOpt_dualOp U b]
      cases a.restrictOpt U <;> cases b.restrictOpt U <;> rfl

/-- `restrictTerm` commutes with `dualOp`. -/
theorem restrictTerm_dualOp (U : Finset Nat) (t : LTerm) :
    t.dualOp.restrictTerm U = (t.restrictTerm U).dualOp := by
  simp only [restrictTerm, restrictOpt_dualOp]
  cases t.restrictOpt U <;> rfl

/-- Dual of `acEq_or_of_no_andEdge`: if `s.vars ⊆ U₁ ∪ U₂` (disjoint, both met) and every pair
between `U₁` and `U₂` is a `∧`-edge (i.e. no `∨`-edge between `U₁` and `U₂`), then
`s =_{AC} (s|_{U₁}) ∧ (s|_{U₂})`. -/
theorem acEq_and_of_no_orEdge {U₁ U₂ : Finset Nat} {s : LTerm}
    (hs : s.IsLinear) (hdisj : Disjoint U₁ U₂) (hsub : s.vars ⊆ U₁ ∪ U₂)
    (h1 : (s.vars ∩ U₁).Nonempty) (h2 : (s.vars ∩ U₂).Nonempty)
    (hno : ∀ x ∈ U₁, ∀ y ∈ U₂, ¬ s.orEdge x y) :
    ACEq s (.and (s.restrictTerm U₁) (s.restrictTerm U₂)) := by
  have hdual := acEq_or_of_no_andEdge (isLinear_dualOp hs) hdisj
    (by simpa using hsub) (by simpa using h1) (by simpa using h2)
    (fun x hx y hy h => hno x hx y hy ((andEdge_dualOp s x y).mp h))
  have h' := hdual.dualOp
  simpa [dualOp, restrictTerm_dualOp, dualOp_dualOp] using h'

/-- **DS16 Proposition 3.5:** Constant-free negation-free linear terms `s, t` are `AC`-equivalent
iff they have the same relation web (`s.vars = t.vars` and identical `∧`-edges). -/
theorem ds16_prop3_5 {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear) :
    ACEq s t ↔ s.vars = t.vars ∧ ∀ x y, s.andEdge x y ↔ t.andEdge x y := by
  have hsub_edge : ∀ {s t₁ t₂ : LTerm} {r : LTerm},
      Disjoint t₁.vars t₂.vars → s.restrictOpt t₁.vars = some r → r.vars = t₁.vars →
      (∀ x y, s.andEdge x y ↔ (LTerm.and t₁ t₂).andEdge x y) →
      ∀ x y, r.andEdge x y ↔ t₁.andEdge x y := by
    intro s t₁ t₂ r hdt hr hv hedge x y
    by_cases hx : x ∈ t₁.vars <;> by_cases hy : y ∈ t₁.vars
    · rw [andEdge_restrictOpt hr hx hy, hedge x y]
      simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hx2 : x ∉ t₂.vars := Finset.disjoint_left.mp hdt hx
      have hy2 : y ∉ t₂.vars := Finset.disjoint_left.mp hdt hy
      have hn2 : ¬ t₂.andEdge x y := fun h => hx2 (andEdge_mem_vars h).1
      simp [hx2, hy2, show t₂.andEdgeB x y = false by
        cases h' : t₂.andEdgeB x y with | false => rfl | true => exact (hn2 h').elim]
    · exact ⟨fun h => (hy (hv ▸ (andEdge_mem_vars h).2)).elim, fun h => (hy (andEdge_mem_vars h).2).elim⟩
    · exact ⟨fun h => (hx (hv ▸ (andEdge_mem_vars h).1)).elim, fun h => (hx (andEdge_mem_vars h).1).elim⟩
    · exact ⟨fun h => (hx (hv ▸ (andEdge_mem_vars h).1)).elim, fun h => (hx (andEdge_mem_vars h).1).elim⟩
  have hsub_edge_or : ∀ {s t₁ t₂ : LTerm} {r : LTerm},
      Disjoint t₁.vars t₂.vars → s.restrictOpt t₁.vars = some r → r.vars = t₁.vars →
      (∀ x y, s.andEdge x y ↔ (LTerm.or t₁ t₂).andEdge x y) →
      ∀ x y, r.andEdge x y ↔ t₁.andEdge x y := by
    intro s t₁ t₂ r hdt hr hv hedge x y
    by_cases hx : x ∈ t₁.vars <;> by_cases hy : y ∈ t₁.vars
    · rw [andEdge_restrictOpt hr hx hy, hedge x y]
      simp only [andEdge, andEdgeB, Bool.or_eq_true]
      have hx2 : x ∉ t₂.vars := Finset.disjoint_left.mp hdt hx
      have hn2 : ¬ t₂.andEdge x y := fun h => hx2 (andEdge_mem_vars h).1
      simp [show t₂.andEdgeB x y = false by
        cases h' : t₂.andEdgeB x y with | false => rfl | true => exact (hn2 h').elim]
    · exact ⟨fun h => (hy (hv ▸ (andEdge_mem_vars h).2)).elim, fun h => (hy (andEdge_mem_vars h).2).elim⟩
    · exact ⟨fun h => (hx (hv ▸ (andEdge_mem_vars h).1)).elim, fun h => (hx (andEdge_mem_vars h).1).elim⟩
    · exact ⟨fun h => (hx (hv ▸ (andEdge_mem_vars h).1)).elim, fun h => (hx (andEdge_mem_vars h).1).elim⟩
  constructor
  · intro h; exact ⟨h.vars_eq, andEdge_of_acEq h⟩
  · rintro ⟨hvars, hedge⟩
    induction t generalizing s with
    | var v =>
        cases s with
        | var u => simp only [vars, Finset.singleton_inj] at hvars; subst hvars; exact .refl _
        | and a b =>
            exfalso; have hcard := congrArg Finset.card hvars
            simp only [vars, Finset.card_singleton] at hcard
            rw [Finset.card_union_of_disjoint hs.2.2] at hcard
            have := a.vars_card_pos; have := b.vars_card_pos; omega
        | or a b =>
            exfalso; have hcard := congrArg Finset.card hvars
            simp only [vars, Finset.card_singleton] at hcard
            rw [Finset.card_union_of_disjoint hs.2.2] at hcard
            have := a.vars_card_pos; have := b.vars_card_pos; omega
    | and t₁ t₂ ih₁ ih₂ =>
        rcases ht with ⟨ht₁, ht₂, hdt⟩
        have hno : ∀ x ∈ t₁.vars, ∀ y ∈ t₂.vars, ¬ s.orEdge x y := fun x hx y hy ho =>
          (orEdge_iff_not_andEdge hs (hvars.symm ▸ Finset.mem_union_left _ hx)
            (hvars.symm ▸ Finset.mem_union_right _ hy)
            (fun (heq : x = y) => Finset.disjoint_left.mp hdt hx (heq ▸ hy))).mp ho
            ((hedge x y).mpr (by simp [andEdge, andEdgeB, hx, hy]))
        have h1ne : (s.vars ∩ t₁.vars).Nonempty := by
          rw [hvars, vars, Finset.union_inter_cancel_left]; exact t₁.vars_nonempty
        have h2ne : (s.vars ∩ t₂.vars).Nonempty := by
          rw [hvars, vars, Finset.union_inter_cancel_right]; exact t₂.vars_nonempty
        have hsplit := acEq_and_of_no_orEdge hs hdt (by rw [hvars]; exact Finset.Subset.refl _) h1ne h2ne hno
        have hr1 := restrictOpt_eq_some_restrictTerm h1ne
        have hr2 := restrictOpt_eq_some_restrictTerm h2ne
        have hv1 : (s.restrictTerm t₁.vars).vars = t₁.vars := by
          rw [restrictOpt_vars hr1, hvars, vars, Finset.union_inter_cancel_left]
        have hv2 : (s.restrictTerm t₂.vars).vars = t₂.vars := by
          rw [restrictOpt_vars hr2, hvars, vars, Finset.union_inter_cancel_right]
        have hedge' : ∀ x y, s.andEdge x y ↔ (LTerm.and t₂ t₁).andEdge x y :=
          fun x y => (hedge x y).trans (andEdge_of_acEq (.andComm t₁ t₂) x y)
        exact hsplit.trans (.andCong
          (ih₁ (restrictOpt_isLinear hs hr1) ht₁ hv1 (hsub_edge hdt hr1 hv1 hedge))
          (ih₂ (restrictOpt_isLinear hs hr2) ht₂ hv2 (hsub_edge hdt.symm hr2 hv2 hedge')))
    | or t₁ t₂ ih₁ ih₂ =>
        rcases ht with ⟨ht₁, ht₂, hdt⟩
        have hno : ∀ x ∈ t₁.vars, ∀ y ∈ t₂.vars, ¬ s.andEdge x y := fun x hx y hy ha => by
          have h := (hedge x y).mp ha; simp only [andEdge, andEdgeB, Bool.or_eq_true] at h
          exact h.elim (fun h1 => Finset.disjoint_left.mp hdt (andEdge_mem_vars h1).2 hy)
            (fun h2 => Finset.disjoint_left.mp hdt hx (andEdge_mem_vars h2).1)
        have h1ne : (s.vars ∩ t₁.vars).Nonempty := by
          rw [hvars, vars, Finset.union_inter_cancel_left]; exact t₁.vars_nonempty
        have h2ne : (s.vars ∩ t₂.vars).Nonempty := by
          rw [hvars, vars, Finset.union_inter_cancel_right]; exact t₂.vars_nonempty
        have hsplit := acEq_or_of_no_andEdge hs hdt (by rw [hvars]; exact Finset.Subset.refl _) h1ne h2ne hno
        have hr1 := restrictOpt_eq_some_restrictTerm h1ne
        have hr2 := restrictOpt_eq_some_restrictTerm h2ne
        have hv1 : (s.restrictTerm t₁.vars).vars = t₁.vars := by
          rw [restrictOpt_vars hr1, hvars, vars, Finset.union_inter_cancel_left]
        have hv2 : (s.restrictTerm t₂.vars).vars = t₂.vars := by
          rw [restrictOpt_vars hr2, hvars, vars, Finset.union_inter_cancel_right]
        have hedge' : ∀ x y, s.andEdge x y ↔ (LTerm.or t₂ t₁).andEdge x y :=
          fun x y => (hedge x y).trans (andEdge_of_acEq (.orComm t₁ t₂) x y)
        exact hsplit.trans (.orCong
          (ih₁ (restrictOpt_isLinear hs hr1) ht₁ hv1 (hsub_edge_or hdt hr1 hv1 hedge))
          (ih₂ (restrictOpt_isLinear hs hr2) ht₂ hv2 (hsub_edge_or hdt.symm hr2 hv2 hedge')))

end LTerm

/-! ### `P_4`-Freeness and Seinsche's Cograph Theorem (DS16 Proposition 3.6) -/

/-- A simple undirected graph `E` on vertex set `X` is `P_4`-free (a cograph) iff no four pairwise
distinct vertices `w, x, y, z ∈ X` induce a `4`-vertex path `w - x - y - z` (`E w x ∧ E x y ∧ E y z`
with `¬ E w y ∧ ¬ E w z ∧ ¬ E x z`). -/
def IsP4Free (X : Finset Nat) (E : Nat → Nat → Prop) : Prop :=
  ∀ w ∈ X, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    w ≠ y → w ≠ z → x ≠ z → E w x → E x y → E y z → E w y ∨ E w z ∨ E x z

/-- Forward direction of Proposition 3.6: every relation web `W(t)` of a linear `LTerm` is
`P_4`-free. -/
theorem LTerm.andEdge_P4_free : ∀ {t : LTerm}, t.IsLinear →
    IsP4Free t.vars t.andEdge
  | .var _, _, _, _, _, _, _, _, _, _, _, _, _, hwx, _, _ => by simp [andEdge, andEdgeB] at hwx
  | .and a b, ⟨ha, hb, hd⟩, w, hw, x, hx, y, hy, z, hz, hwy, hwz, hxz, hwx, hxy, hyz => by
      simp only [vars, Finset.mem_union] at hw hx hy hz
      rcases hw with hwa | hwb <;> rcases hx with hxa | hxb <;>
        rcases hy with hya | hyb <;> rcases hz with hza | hzb
      · have hwxa : a.andEdge w x := by
          simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwx
          rcases hwx with (((⟨_, h⟩ | ⟨h, _⟩) | ha') | hb')
          · exact (Finset.disjoint_left.mp hd hxa h).elim
          · exact (Finset.disjoint_left.mp hd hwa h).elim
          · exact ha'
          · exact (Finset.disjoint_left.mp hd hwa (andEdge_mem_vars hb').1).elim
        have hxya : a.andEdge x y := by
          simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
          rcases hxy with (((⟨_, h⟩ | ⟨h, _⟩) | ha') | hb')
          · exact (Finset.disjoint_left.mp hd hya h).elim
          · exact (Finset.disjoint_left.mp hd hxa h).elim
          · exact ha'
          · exact (Finset.disjoint_left.mp hd hxa (andEdge_mem_vars hb').1).elim
        have hyza : a.andEdge y z := by
          simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyz
          rcases hyz with (((⟨_, h⟩ | ⟨h, _⟩) | ha') | hb')
          · exact (Finset.disjoint_left.mp hd hza h).elim
          · exact (Finset.disjoint_left.mp hd hya h).elim
          · exact ha'
          · exact (Finset.disjoint_left.mp hd hya (andEdge_mem_vars hb').1).elim
        rcases andEdge_P4_free ha w hwa x hxa y hya z hza hwy hwz hxz hwxa hxya hyza with h | h | h
        · exact Or.inl (by simp [andEdge, andEdgeB, h])
        · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, h]))
        · exact Or.inr (Or.inr (by simp [andEdge, andEdgeB, h]))
      · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, hwa, hzb]))
      · exact Or.inl (by simp [andEdge, andEdgeB, hwa, hyb])
      · exact Or.inl (by simp [andEdge, andEdgeB, hwa, hyb])
      · exact Or.inr (Or.inr (by simp [andEdge, andEdgeB, hxb, hza]))
      · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, hwa, hzb]))
      · exact Or.inl (by simp [andEdge, andEdgeB, hwa, hyb])
      · exact Or.inl (by simp [andEdge, andEdgeB, hwa, hyb])
      · exact Or.inl (by simp [andEdge, andEdgeB, hwb, hya])
      · exact Or.inl (by simp [andEdge, andEdgeB, hwb, hya])
      · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, hwb, hza]))
      · exact Or.inr (Or.inr (by simp [andEdge, andEdgeB, hxa, hzb]))
      · exact Or.inl (by simp [andEdge, andEdgeB, hwb, hya])
      · exact Or.inl (by simp [andEdge, andEdgeB, hwb, hya])
      · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, hwb, hza]))
      · have hwxb : b.andEdge w x := by
          simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwx
          rcases hwx with (((⟨h, _⟩ | ⟨_, h⟩) | ha') | hb')
          · exact (Finset.disjoint_left.mp hd h hwb).elim
          · exact (Finset.disjoint_left.mp hd h hxb).elim
          · exact (Finset.disjoint_left.mp hd (andEdge_mem_vars ha').1 hwb).elim
          · exact hb'
        have hxyb : b.andEdge x y := by
          simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
          rcases hxy with (((⟨h, _⟩ | ⟨_, h⟩) | ha') | hb')
          · exact (Finset.disjoint_left.mp hd h hxb).elim
          · exact (Finset.disjoint_left.mp hd h hyb).elim
          · exact (Finset.disjoint_left.mp hd (andEdge_mem_vars ha').1 hxb).elim
          · exact hb'
        have hyzb : b.andEdge y z := by
          simp only [andEdge, andEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyz
          rcases hyz with (((⟨h, _⟩ | ⟨_, h⟩) | ha') | hb')
          · exact (Finset.disjoint_left.mp hd h hyb).elim
          · exact (Finset.disjoint_left.mp hd h hzb).elim
          · exact (Finset.disjoint_left.mp hd (andEdge_mem_vars ha').1 hyb).elim
          · exact hb'
        rcases andEdge_P4_free hb w hwb x hxb y hyb z hzb hwy hwz hxz hwxb hxyb hyzb with h | h | h
        · exact Or.inl (by simp [andEdge, andEdgeB, h])
        · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, h]))
        · exact Or.inr (Or.inr (by simp [andEdge, andEdgeB, h]))
  | .or a b, ⟨ha, hb, hd⟩, w, _, x, _, y, _, z, _, hwy, hwz, hxz, hwx, hxy, hyz => by
      simp only [andEdge, andEdgeB, Bool.or_eq_true] at hwx hxy hyz
      rcases hwx with hwxa | hwxb
      · have hxa := (andEdge_mem_vars hwxa).2
        have hxya : a.andEdge x y := hxy.resolve_right fun h =>
          Finset.disjoint_left.mp hd hxa (andEdge_mem_vars h).1
        have hya := (andEdge_mem_vars hxya).2
        have hyza : a.andEdge y z := hyz.resolve_right fun h =>
          Finset.disjoint_left.mp hd hya (andEdge_mem_vars h).1
        rcases andEdge_P4_free ha w (andEdge_mem_vars hwxa).1 x hxa y hya
          z (andEdge_mem_vars hyza).2 hwy hwz hxz hwxa hxya hyza with h | h | h
        · exact Or.inl (by simp [andEdge, andEdgeB, h])
        · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, h]))
        · exact Or.inr (Or.inr (by simp [andEdge, andEdgeB, h]))
      · have hxb := (andEdge_mem_vars hwxb).2
        have hxyb : b.andEdge x y := hxy.resolve_left fun h =>
          Finset.disjoint_left.mp hd (andEdge_mem_vars h).1 hxb
        have hyb := (andEdge_mem_vars hxyb).2
        have hyzb : b.andEdge y z := hyz.resolve_left fun h =>
          Finset.disjoint_left.mp hd (andEdge_mem_vars h).1 hyb
        rcases andEdge_P4_free hb w (andEdge_mem_vars hwxb).1 x hxb y hyb
          z (andEdge_mem_vars hyzb).2 hwy hwz hxz hwxb hxyb hyzb with h | h | h
        · exact Or.inl (by simp [andEdge, andEdgeB, h])
        · exact Or.inr (Or.inl (by simp [andEdge, andEdgeB, h]))
        · exact Or.inr (Or.inr (by simp [andEdge, andEdgeB, h]))

/-- Complement of a `P_4`-free symmetric irreflexive graph on `X` is also `P_4`-free. -/
theorem isP4Free_compl {X : Finset Nat} {E : Nat → Nat → Prop}
    (hsym : ∀ x ∈ X, ∀ y ∈ X, E x y → E y x)
    (hp4 : IsP4Free X E) :
    IsP4Free X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ E x y) := by
  intro w hw x hx y hy z hz hwy hwz hxz hwx hxy hyz
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnwy, hnwz, hnxz⟩
  have hewy : E w y := hnwy hw hy hwy
  have hewz : E w z := hnwz hw hz hwz
  have hexz : E x z := hnxz hx hz hxz
  have hres := hp4 y hy w hw z hz x hx hyz.2.2.1 hxy.2.2.1.symm hwx.2.2.1
    (hsym w hw y hy hewy) hewz (hsym x hx z hz hexz)
  rcases hres with h1 | h2 | h3
  · exact hyz.2.2.2 h1
  · exact hxy.2.2.2 (hsym y hy x hx h2)
  · exact hwx.2.2.2 h3

/-- Reachability inside a subset `S` along a graph `E`. -/
def GraphReach (S : Finset Nat) (E : Nat → Nat → Prop) : Nat → Nat → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ E a b)

/-- Symmetry of `GraphReach` for symmetric `E`. -/
theorem graphReach_symm {S : Finset Nat} {E : Nat → Nat → Prop}
    (hsym : ∀ x ∈ S, ∀ y ∈ S, E x y → E y x) {a b : Nat}
    (h : GraphReach S E a b) : GraphReach S E b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hsym _ hstep.1 _ hstep.2.1 hstep.2.2⟩ ih

/-- Edge-crossing lemma on a connected component: if `P x` and `¬ P y` with `GraphReach S E x y`,
then some `E`-edge inside `S` crosses from `P` to `¬ P` within the component of `x`. -/
theorem graphReach_crossing {S : Finset Nat} {E : Nat → Nat → Prop} {P : Nat → Prop}
    {x y : Nat} (hr : GraphReach S E x y) (hPx : P x) (hPy : ¬ P y) :
    ∃ a b, GraphReach S E x a ∧ GraphReach S E x b ∧ a ∈ S ∧ b ∈ S ∧ E a b ∧ P a ∧ ¬ P b := by
  induction hr with
  | refl => exact (hPy hPx).elim
  | @tail c d hxc hcd ih =>
      by_cases hPc : P c
      · exact ⟨c, d, hxc, Relation.ReflTransGen.tail hxc hcd, hcd.1, hcd.2.1, hcd.2.2, hPc, hPy⟩
      · exact ih hPc

/-- One-sided Seinsche step: if `X' = X.erase v` has a nontrivial `E`-disconnected partition, then
`X` has either a nontrivial `E`-disconnected partition or a nontrivial `E`-join partition. -/
private theorem seinsche_step_one {X : Finset Nat} {E : Nat → Nat → Prop}
    (hsym : ∀ x ∈ X, ∀ y ∈ X, E x y → E y x)
    (_hirr : ∀ x ∈ X, ¬ E x x)
    (hp4 : IsP4Free X E)
    {v : Nat} (hv : v ∈ X)
    {A B : Finset Nat} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hdisj : Disjoint A B) (hAB : A ∪ B = X.erase v)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ E a b) :
    (∃ P Q : Finset Nat, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = X ∧
      ∀ a ∈ P, ∀ b ∈ Q, ¬ E a b) ∨
    (∃ P Q : Finset Nat, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = X ∧
      ∀ a ∈ P, ∀ b ∈ Q, E a b) := by
  classical
  set X' := X.erase v
  have hX'_sub : X' ⊆ X := Finset.erase_subset v X
  have hsym' : ∀ x ∈ X', ∀ y ∈ X', E x y → E y x :=
    fun x hx y hy => hsym x (hX'_sub hx) y (hX'_sub hy)
  let comp (u : Nat) : Finset Nat := X'.filter fun w => GraphReach X' E u w
  have hcomp_no_exit : ∀ u ∈ X', ∀ a ∈ comp u, ∀ b ∈ X' \ comp u, ¬ E a b := by
    intro u _ a ha b hb hab
    simp only [comp, Finset.mem_filter, Finset.mem_sdiff] at ha hb
    exact hb.2 ⟨hb.1, Relation.ReflTransGen.tail ha.2 ⟨ha.1, hb.1, hab⟩⟩
  have hcomp_ne_X' : ∀ u ∈ X', (X' \ comp u).Nonempty := by
    intro u hu
    have huAB : u ∈ A ∪ B := hAB.symm ▸ hu
    rcases Finset.mem_union.mp huAB with huA | huB
    · obtain ⟨b, hbB⟩ := hBne
      have hbX' : b ∈ X' := hAB ▸ Finset.mem_union_right _ hbB
      refine ⟨b, Finset.mem_sdiff.mpr ⟨hbX', fun hbc => ?_⟩⟩
      simp only [comp, Finset.mem_filter] at hbc
      have hreach_in_A : ∀ w, GraphReach X' E u w → w ∈ A := by
        intro w hr; induction hr with
        | refl => exact huA
        | @tail c d _ hcd ihc =>
            have hdAB : d ∈ A ∪ B := hAB.symm ▸ hcd.2.1
            exact (Finset.mem_union.mp hdAB).resolve_right fun hdB => hno c ihc d hdB hcd.2.2
      exact Finset.disjoint_left.mp hdisj (hreach_in_A b hbc.2) hbB
    · obtain ⟨a, haA⟩ := hAne
      have haX' : a ∈ X' := hAB ▸ Finset.mem_union_left _ haA
      refine ⟨a, Finset.mem_sdiff.mpr ⟨haX', fun hac => ?_⟩⟩
      simp only [comp, Finset.mem_filter] at hac
      have hreach_in_B : ∀ w, GraphReach X' E u w → w ∈ B := by
        intro w hr; induction hr with
        | refl => exact huB
        | @tail c d _ hcd ihc =>
            have hdAB : d ∈ A ∪ B := hAB.symm ▸ hcd.2.1
            exact (Finset.mem_union.mp hdAB).resolve_left fun hdA =>
              hno d hdA c ihc (hsym' c hcd.1 d hcd.2.1 hcd.2.2)
      exact Finset.disjoint_left.mp hdisj haA (hreach_in_B a hac.2)
  by_cases h_iso : ∃ u ∈ X', ∀ a ∈ comp u, ¬ E v a
  · obtain ⟨u, hu, hnov⟩ := h_iso
    left
    refine ⟨comp u, X \ comp u, ⟨u, Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩, ⟨v, ?_⟩,
      Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ((Finset.filter_subset _ _).trans hX'_sub),
      ?_⟩
    · simp only [Finset.mem_sdiff, comp, Finset.mem_filter, X', Finset.mem_erase]
      exact ⟨hv, fun h => h.1.1 rfl⟩
    · intro a ha b hb
      simp only [Finset.mem_sdiff] at hb
      by_cases hbv : b = v
      · rw [hbv]; exact fun h => hnov a ha (hsym a (hX'_sub (Finset.mem_filter.mp ha).1) v hv h)
      · have hbX' : b ∈ X' := Finset.mem_erase.mpr ⟨hbv, hb.1⟩
        exact hcomp_no_exit u hu a ha b (Finset.mem_sdiff.mpr ⟨hbX', hb.2⟩)
  · push Not at h_iso
    by_cases hall : ∀ w ∈ X', E v w
    · right
      obtain ⟨a0, ha0⟩ := hAne
      refine ⟨{v}, X', Finset.singleton_nonempty v, ⟨a0, hAB ▸ Finset.mem_union_left _ ha0⟩,
        by simp [X'], by simp [X', Finset.insert_erase hv], ?_⟩
      intro a ha b hb
      simp only [Finset.mem_singleton] at ha; subst ha; exact hall b hb
    · push Not at hall
      obtain ⟨y, hyX', hnv_y⟩ := hall
      obtain ⟨x, hxC, hevx⟩ := h_iso y hyX'
      have hxy : GraphReach X' E x y :=
        graphReach_symm hsym' (Finset.mem_filter.mp hxC).2
      obtain ⟨a, b, hxa, hxb, haX', hbX', hab, heva, hnvb⟩ :=
        graphReach_crossing hxy hevx hnv_y
      have haC : a ∈ comp y :=
        Finset.mem_filter.mpr ⟨haX', (Finset.mem_filter.mp hxC).2.trans hxa⟩
      have hbC : b ∈ comp y :=
        Finset.mem_filter.mpr ⟨hbX', (Finset.mem_filter.mp hxC).2.trans hxb⟩
      obtain ⟨w, hwS⟩ := hcomp_ne_X' y hyX'
      have hwX' : w ∈ X' := (Finset.mem_sdiff.mp hwS).1
      have hwNC : w ∉ comp y := (Finset.mem_sdiff.mp hwS).2
      obtain ⟨c, hcCw, hevc⟩ := h_iso w hwX'
      have hcX' : c ∈ X' := (Finset.mem_filter.mp hcCw).1
      have hcNC : c ∉ comp y := by
        intro hcCy
        have hwc : GraphReach X' E w c := (Finset.mem_filter.mp hcCw).2
        have hyc : GraphReach X' E y c := (Finset.mem_filter.mp hcCy).2
        exact hwNC (Finset.mem_filter.mpr ⟨hwX', hyc.trans (graphReach_symm hsym' hwc)⟩)
      have hnca : ¬ E c a := fun h =>
        hcomp_no_exit y hyX' a haC c (Finset.mem_sdiff.mpr ⟨hcX', hcNC⟩) (hsym' c hcX' a haX' h)
      have hncb : ¬ E c b := fun h =>
        hcomp_no_exit y hyX' b hbC c (Finset.mem_sdiff.mpr ⟨hcX', hcNC⟩) (hsym' c hcX' b hbX' h)
      have hca_ne : c ≠ a := fun h => hcNC (h ▸ haC)
      have hcb_ne : c ≠ b := fun h => hcNC (h ▸ hbC)
      have hvb_ne : v ≠ b := fun h => (Finset.mem_erase.mp hbX').1 h.symm
      rcases hp4 c (hX'_sub hcX') v hv a (hX'_sub haX') b (hX'_sub hbX')
        hca_ne hcb_ne hvb_ne (hsym v hv c (hX'_sub hcX') hevc) heva hab with h | h | h
      · exact (hnca h).elim
      · exact (hncb h).elim
      · exact (hnvb h).elim

/-- **Seinsche's Cograph Theorem (1974):** Every symmetric irreflexive `P_4`-free graph `E` on a
finite vertex set `X` with `|X| ≥ 2` admits a nontrivial partition `X = P ⊔ Q` that is either a
disjoint union (no `E`-edges between `P` and `Q`) or a complete join (all `E`-edges between `P`
and `Q`). -/
theorem seinsche_split {X : Finset Nat} {E : Nat → Nat → Prop}
    (hsym : ∀ x ∈ X, ∀ y ∈ X, E x y → E y x)
    (hirr : ∀ x ∈ X, ¬ E x x)
    (hp4 : IsP4Free X E) (hcard : 2 ≤ X.card) :
    (∃ P Q : Finset Nat, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = X ∧
      ∀ a ∈ P, ∀ b ∈ Q, ¬ E a b) ∨
    (∃ P Q : Finset Nat, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = X ∧
      ∀ a ∈ P, ∀ b ∈ Q, E a b) := by
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
      subst hn
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      set X' := X.erase v
      have hcard' : X'.card = X.card - 1 := Finset.card_erase_of_mem hv
      by_cases h2 : X.card = 2
      · have hX'1 : X'.card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hX'1
        have huX' : u ∈ X' := hu ▸ Finset.mem_singleton_self u
        have huv : u ≠ v := (Finset.mem_erase.mp huX').1
        have hUX : ({v} : Finset Nat) ∪ {u} = X := by
          rw [← hu, Finset.singleton_union, Finset.insert_erase hv]
        have hdisj : Disjoint ({v} : Finset Nat) {u} := by simp [huv.symm]
        by_cases he : E v u
        · right
          refine ⟨{v}, {u}, Finset.singleton_nonempty v, Finset.singleton_nonempty u, hdisj, hUX, ?_⟩
          intro a ha b hb
          simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact he
        · left
          refine ⟨{v}, {u}, Finset.singleton_nonempty v, Finset.singleton_nonempty u, hdisj, hUX, ?_⟩
          intro a ha b hb
          simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact he
      · have hX'ge2 : 2 ≤ X'.card := by omega
        have hX'_sub : X' ⊆ X := Finset.erase_subset v X
        have hsym' : ∀ x ∈ X', ∀ y ∈ X', E x y → E y x :=
          fun x hx y hy => hsym x (hX'_sub hx) y (hX'_sub hy)
        have hirr' : ∀ x ∈ X', ¬ E x x := fun x hx => hirr x (hX'_sub hx)
        have hp4' : IsP4Free X' E :=
          fun w hw x hx y hy z hz => hp4 w (hX'_sub hw) x (hX'_sub hx) y (hX'_sub hy) z (hX'_sub hz)
        rcases ih X'.card (by omega) hsym' hirr' hp4' hX'ge2 rfl with
          ⟨A, B, hA, hB, hd, hAB, hno⟩ | ⟨A, B, hA, hB, hd, hAB, hall⟩
        · exact seinsche_step_one hsym hirr hp4 hv hA hB hd hAB hno
        · -- Apply `seinsche_step_one` to the complement graph `Ec` on `X`!
          let Ec (a b : Nat) : Prop := a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ¬ E a b
          have hsymC : ∀ x ∈ X, ∀ y ∈ X, Ec x y → Ec y x :=
            fun x hx y hy h => ⟨hy, hx, h.2.2.1.symm, fun he => h.2.2.2 (hsym y hy x hx he)⟩
          have hirrC : ∀ x ∈ X, ¬ Ec x x := fun _ _ h => h.2.2.1 rfl
          have hp4C : IsP4Free X Ec := isP4Free_compl hsym hp4
          have hnoC : ∀ a ∈ A, ∀ b ∈ B, ¬ Ec a b := fun a ha b hb hc => hc.2.2.2 (hall a ha b hb)
          rcases seinsche_step_one hsymC hirrC hp4C hv hA hB hd hAB hnoC with
            ⟨P, Q, hP, hQ, hdPQ, hPQ, hnoPQ⟩ | ⟨P, Q, hP, hQ, hdPQ, hPQ, hallPQ⟩
          · right
            refine ⟨P, Q, hP, hQ, hdPQ, hPQ, fun a ha b hb => ?_⟩
            by_contra hne
            have haX : a ∈ X := hPQ ▸ Finset.mem_union_left _ ha
            have hbX : b ∈ X := hPQ ▸ Finset.mem_union_right _ hb
            have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hdPQ ha (heq ▸ hb)
            exact hnoPQ a ha b hb ⟨haX, hbX, hab, hne⟩
          · left
            exact ⟨P, Q, hP, hQ, hdPQ, hPQ, fun a ha b hb => (hallPQ a ha b hb).2.2.2⟩

/-- **DS16 Proposition 3.6 (self-contained cograph realization):** A symmetric irreflexive graph
`E` on a nonempty finite set `X` is the relation web `W(t)` of some constant-free negation-free
linear term `t` on `X` if and only if `E` is `P_4`-free. -/
theorem ds16_prop3_6 {X : Finset Nat} (hX : X.Nonempty) {E : Nat → Nat → Prop}
    (hsym : ∀ x ∈ X, ∀ y ∈ X, E x y → E y x)
    (hirr : ∀ x ∈ X, ¬ E x x) :
    (∃ t : LTerm, t.IsLinear ∧ t.vars = X ∧ ∀ x ∈ X, ∀ y ∈ X, t.andEdge x y ↔ E x y) ↔
      IsP4Free X E := by
  constructor
  · rintro ⟨t, htL, hvars, hedge⟩ w hw x hx y hy z hz hwy hwz hxz hwx hxy hyz
    have h := LTerm.andEdge_P4_free htL w (hvars.symm ▸ hw) x (hvars.symm ▸ hx)
      y (hvars.symm ▸ hy) z (hvars.symm ▸ hz) hwy hwz hxz
      ((hedge w hw x hx).mpr hwx) ((hedge x hx y hy).mpr hxy) ((hedge y hy z hz).mpr hyz)
    rcases h with h1 | h2 | h3
    · exact Or.inl ((hedge w hw y hy).mp h1)
    · exact Or.inr (Or.inl ((hedge w hw z hz).mp h2))
    · exact Or.inr (Or.inr ((hedge x hx z hz).mp h3))
  · intro hp4
    induction hn : X.card using Nat.strong_induction_on generalizing X with
    | _ n ih =>
        subst hn
        by_cases h1 : X.card = 1
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
          refine ⟨.var v, trivial, rfl, fun x hx y hy => ?_⟩
          simp only [Finset.mem_singleton] at hx hy; subst x; subst y
          exact ⟨fun h => by simp [LTerm.andEdge, LTerm.andEdgeB] at h,
            fun h => (hirr v (Finset.mem_singleton_self v) h).elim⟩
        · have hge2 : 2 ≤ X.card := by have := Finset.card_pos.mpr hX; omega
          have hrec : ∀ {R : Finset Nat}, R ⊆ X → R.Nonempty → R.card < X.card →
              ∃ tR : LTerm, tR.IsLinear ∧ tR.vars = R ∧ ∀ x ∈ R, ∀ y ∈ R, tR.andEdge x y ↔ E x y :=
            fun {R} hR hRne hRlt => ih R.card hRlt hRne
              (fun x hx y hy => hsym x (hR hx) y (hR hy)) (fun x hx => hirr x (hR hx))
              (fun w hw x hx y hy z hz => hp4 w (hR hw) x (hR hx) y (hR hy) z (hR hz)) rfl
          rcases seinsche_split hsym hirr hp4 hge2 with
            ⟨P, Q, hPne, hQne, hdisj, hPQ, hno⟩ | ⟨P, Q, hPne, hQne, hdisj, hPQ, hall⟩
          · have hcardPQ : P.card + Q.card = X.card := by rw [← Finset.card_union_of_disjoint hdisj, hPQ]
            obtain ⟨tP, htPL, htPv, htPe⟩ := hrec (hPQ ▸ Finset.subset_union_left) hPne
              (by have := Finset.card_pos.mpr hQne; omega)
            obtain ⟨tQ, htQL, htQv, htQe⟩ := hrec (hPQ ▸ Finset.subset_union_right) hQne
              (by have := Finset.card_pos.mpr hPne; omega)
            refine ⟨.or tP tQ, ⟨htPL, htQL, by rw [htPv, htQv]; exact hdisj⟩,
              by simp [LTerm.vars, htPv, htQv, hPQ], fun x hx y hy => ?_⟩
            simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true]
            rcases Finset.mem_union.mp (hPQ.symm ▸ hx) with hxP | hxQ <;>
              rcases Finset.mem_union.mp (hPQ.symm ▸ hy) with hyP | hyQ
            · exact ⟨fun h => h.elim (htPe x hxP y hyP).mp
                (fun h' => (Finset.disjoint_left.mp hdisj hxP (htQv ▸ (LTerm.andEdge_mem_vars h').1)).elim),
                fun h => Or.inl ((htPe x hxP y hyP).mpr h)⟩
            · exact ⟨fun h => h.elim
                (fun h' => (Finset.disjoint_left.mp hdisj (htPv ▸ (LTerm.andEdge_mem_vars h').2) hyQ).elim)
                (fun h' => (Finset.disjoint_left.mp hdisj hxP (htQv ▸ (LTerm.andEdge_mem_vars h').1)).elim),
                fun h => (hno x hxP y hyQ h).elim⟩
            · exact ⟨fun h => h.elim
                (fun h' => (Finset.disjoint_left.mp hdisj (htPv ▸ (LTerm.andEdge_mem_vars h').1) hxQ).elim)
                (fun h' => (Finset.disjoint_left.mp hdisj hyP (htQv ▸ (LTerm.andEdge_mem_vars h').2)).elim),
                fun h => (hno y hyP x hxQ (hsym x hx y hy h)).elim⟩
            · exact ⟨fun h => h.elim
                (fun h' => (Finset.disjoint_left.mp hdisj (htPv ▸ (LTerm.andEdge_mem_vars h').1) hxQ).elim)
                (htQe x hxQ y hyQ).mp, fun h => Or.inr ((htQe x hxQ y hyQ).mpr h)⟩
          · have hcardPQ : P.card + Q.card = X.card := by rw [← Finset.card_union_of_disjoint hdisj, hPQ]
            obtain ⟨tP, htPL, htPv, htPe⟩ := hrec (hPQ ▸ Finset.subset_union_left) hPne
              (by have := Finset.card_pos.mpr hQne; omega)
            obtain ⟨tQ, htQL, htQv, htQe⟩ := hrec (hPQ ▸ Finset.subset_union_right) hQne
              (by have := Finset.card_pos.mpr hPne; omega)
            refine ⟨.and tP tQ, ⟨htPL, htQL, by rw [htPv, htQv]; exact hdisj⟩,
              by simp [LTerm.vars, htPv, htQv, hPQ], fun x hx y hy => ?_⟩
            simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq, htPv, htQv]
            rcases Finset.mem_union.mp (hPQ.symm ▸ hx) with hxP | hxQ <;>
              rcases Finset.mem_union.mp (hPQ.symm ▸ hy) with hyP | hyQ
            · refine ⟨?_, fun h => Or.inl (Or.inr ((htPe x hxP y hyP).mpr h))⟩
              rintro (((⟨_, h⟩ | ⟨h, _⟩) | h) | h)
              · exact (Finset.disjoint_left.mp hdisj hyP h).elim
              · exact (Finset.disjoint_left.mp hdisj hxP h).elim
              · exact (htPe x hxP y hyP).mp h
              · exact (Finset.disjoint_left.mp hdisj hxP (htQv ▸ (LTerm.andEdge_mem_vars h).1)).elim
            · exact ⟨fun _ => hall x hxP y hyQ, fun _ => Or.inl (Or.inl (Or.inl ⟨hxP, hyQ⟩))⟩
            · exact ⟨fun _ => hsym y hy x hx (hall y hyP x hxQ),
                fun _ => Or.inl (Or.inl (Or.inr ⟨hxQ, hyP⟩))⟩
            · refine ⟨?_, fun h => Or.inr ((htQe x hxQ y hyQ).mpr h)⟩
              rintro (((⟨h, _⟩ | ⟨_, h⟩) | h) | h)
              · exact (Finset.disjoint_left.mp hdisj h hxQ).elim
              · exact (Finset.disjoint_left.mp hdisj h hyQ).elim
              · exact (Finset.disjoint_left.mp hdisj (htPv ▸ (LTerm.andEdge_mem_vars h).1) hxQ).elim
              · exact (htQe x hxQ y hyQ).mp h

/-! ## Section 3: Monotone Boolean Functions, Repaired `MIN`/`MAX` (`[DS16-E1]`), and Theorems 4.4–4.10 -/

/-- Monotonicity of a Boolean function `f : Finset Nat → Bool` on variable set `X` (Definition 4.1). -/
def IsMonotoneOn (X : Finset Nat) (f : Finset Nat → Bool) : Prop :=
  ∀ Y₁ Y₂ : Finset Nat, Y₁ ⊆ Y₂ → Y₂ ⊆ X → f Y₁ = true → f Y₂ = true

/-- Semantic entailment `f ≤ g` on `X`: `f Y = true → g Y = true` for all `Y ⊆ X`. -/
def FnLe (X : Finset Nat) (f g : Finset Nat → Bool) : Prop :=
  ∀ Y : Finset Nat, Y ⊆ X → f Y = true → g Y = true

/-- Strict semantic entailment `f < g` on `X`. -/
def FnLt (X : Finset Nat) (f g : Finset Nat → Bool) : Prop :=
  FnLe X f g ∧ ∃ Y : Finset Nat, Y ⊆ X ∧ f Y = false ∧ g Y = true

/-- Minterm of a monotone Boolean function `f` on `X` (Definition 4.2): a minimal `S ⊆ X` with
`f S = true`. -/
def IsMinterm (X : Finset Nat) (f : Finset Nat → Bool) (S : Finset Nat) : Prop :=
  S ⊆ X ∧ f S = true ∧ ∀ S' : Finset Nat, S' ⊂ S → f S' = false

/-- Corrected maxterm of a monotone Boolean function `f` on `X` (`[DS16-E1]` repair of Definition
4.2): a minimal `0`-forcing set `T ⊆ X`, i.e. `f (X \ T) = false` and `f (X \ T') = true` for
every proper subset `T' ⊂ T`. -/
def IsMaxterm (X : Finset Nat) (f : Finset Nat → Bool) (T : Finset Nat) : Prop :=
  T ⊆ X ∧ f (X \ T) = false ∧ ∀ T' : Finset Nat, T' ⊂ T → f (X \ T') = true

/-- **Erratum `[DS16-E1]` Refutation:** The literal wording of DS16 Definition 4.2 ("minimal `Y`
such that `f(Y) = 0`") degenerates to `{∅}` on every monotone function with `f(∅) = false`
(including every constant-free linear term), contradicting Proposition 4.4 and Theorem 4.10. -/
theorem ds16_E1_literal_maxterm_degenerate {X : Finset Nat} {f : Finset Nat → Bool}
    (hf0 : f ∅ = false) (T : Finset Nat) :
    (T ⊆ X ∧ f T = false ∧ ∀ T' : Finset Nat, T' ⊂ T → f T' = true) ↔ T = ∅ := by
  constructor
  · rintro ⟨_, _, hmin⟩
    by_contra hne
    have hsub : (∅ : Finset Nat) ⊂ T := Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have h1 := hmin ∅ hsub
    rw [hf0] at h1; cases h1
  · rintro rfl
    exact ⟨Finset.empty_subset X, hf0, fun T' hT' => (Finset.not_ssubset_empty T' hT').elim⟩

/-- Existence of a minterm below any `1`-input (DS16 Observation 4.3, first half). -/
theorem exists_minterm_subset {X : Finset Nat} {f : Finset Nat → Bool}
    {Y : Finset Nat} (hYX : Y ⊆ X) (hfY : f Y = true) :
    ∃ S : Finset Nat, IsMinterm X f S ∧ S ⊆ Y := by
  induction hn : Y.card using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
      subst hn
      by_cases hmin : ∀ S' : Finset Nat, S' ⊂ Y → f S' = false
      · exact ⟨Y, ⟨hYX, hfY, hmin⟩, Finset.Subset.refl _⟩
      · push Not at hmin
        obtain ⟨S', hS'ss, hS'ne⟩ := hmin
        have hS't : f S' = true := Bool.eq_true_of_not_eq_false hS'ne
        have hlt : S'.card < Y.card := Finset.card_lt_card hS'ss
        obtain ⟨S, hSmin, hSS'⟩ := ih S'.card hlt (hS'ss.subset.trans hYX) hS't rfl
        exact ⟨S, hSmin, hSS'.trans hS'ss.subset⟩

/-- Existence of a maxterm below any `0`-forcing set `T₀ ⊆ X` with `f (X \ T₀) = false`
(DS16 Observation 4.3, dual half). -/
theorem exists_maxterm_subset {X : Finset Nat} {f : Finset Nat → Bool}
    {T₀ : Finset Nat} (hTX : T₀ ⊆ X) (hfT : f (X \ T₀) = false) :
    ∃ T : Finset Nat, IsMaxterm X f T ∧ T ⊆ T₀ := by
  induction hn : T₀.card using Nat.strong_induction_on generalizing T₀ with
  | _ n ih =>
      subst hn
      by_cases hmin : ∀ T' : Finset Nat, T' ⊂ T₀ → f (X \ T') = true
      · exact ⟨T₀, ⟨hTX, hfT, hmin⟩, Finset.Subset.refl _⟩
      · push Not at hmin
        obtain ⟨T', hT'ss, hT'ne⟩ := hmin
        have hT'f : f (X \ T') = false := Bool.eq_false_of_not_eq_true hT'ne
        have hlt : T'.card < T₀.card := Finset.card_lt_card hT'ss
        obtain ⟨T, hTmax, hTT'⟩ := ih T'.card hlt (hT'ss.subset.trans hTX) hT'f rfl
        exact ⟨T, hTmax, hTT'.trans hT'ss.subset⟩

/-- Every `0`-input `Y ⊆ X` is disjoint from some maxterm `T ∈ MAX(f)` (equivalently `T ⊆ X \ Y`). -/
theorem exists_maxterm_disjoint {X : Finset Nat} {f : Finset Nat → Bool}
    {Y : Finset Nat} (hYX : Y ⊆ X) (hfY : f Y = false) :
    ∃ T : Finset Nat, IsMaxterm X f T ∧ Disjoint T Y := by
  have hsdiff : X \ (X \ Y) = Y := Finset.sdiff_sdiff_eq_self hYX
  have hf' : f (X \ (X \ Y)) = false := by rw [hsdiff]; exact hfY
  obtain ⟨T, hT, hTsub⟩ := exists_maxterm_subset Finset.sdiff_subset hf'
  exact ⟨T, hT, Finset.disjoint_left.mpr fun x hxT hxY => (Finset.mem_sdiff.mp (hTsub hxT)).2 hxY⟩

/-- Every minterm and every maxterm of a monotone Boolean function must intersect. -/
theorem minterm_inter_maxterm_nonempty {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) {S T : Finset Nat}
    (hS : IsMinterm X f S) (hT : IsMaxterm X f T) : (S ∩ T).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsub : S ⊆ X \ T := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hS.1 hx, fun hxT => ?_⟩
    have : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
    rw [h] at this; exact Finset.notMem_empty x this
  have h1 := hm S (X \ T) hsub Finset.sdiff_subset hS.2.1
  rw [hT.2.1] at h1; cases h1

/-- **DS16 Proposition 4.4:** For monotone Boolean functions `f, g` on `X`, entailment `f ≤ g` is
equivalent to the minterm order and to the dual maxterm order. -/
theorem ds16_prop4_4 {X : Finset Nat} {f g : Finset Nat → Bool}
    (hf : IsMonotoneOn X f) (hg : IsMonotoneOn X g) :
    (FnLe X f g ↔ ∀ S, IsMinterm X f S → ∃ S', IsMinterm X g S' ∧ S' ⊆ S) ∧
    (FnLe X f g ↔ ∀ T, IsMaxterm X g T → ∃ T', IsMaxterm X f T' ∧ T' ⊆ T) := by
  constructor
  · constructor
    · intro hle S hS
      exact exists_minterm_subset hS.1 (hle S hS.1 hS.2.1)
    · intro hmin Y hYX hfY
      obtain ⟨S, hS, hSY⟩ := exists_minterm_subset hYX hfY
      obtain ⟨S', hS', hS'S⟩ := hmin S hS
      exact hg S' Y (hS'S.trans hSY) hYX hS'.2.1
  · constructor
    · intro hle T hT
      have hfT : f (X \ T) = false := by
        cases h : f (X \ T) with
        | false => rfl
        | true =>
            have h1 := hle (X \ T) Finset.sdiff_subset h
            rw [hT.2.1] at h1; cases h1
      exact exists_maxterm_subset hT.1 hfT
    · intro hmax Y hYX hfY
      by_contra hgn
      have hgY : g Y = false := Bool.eq_false_of_not_eq_true hgn
      obtain ⟨T, hT, hdisj⟩ := exists_maxterm_disjoint hYX hgY
      obtain ⟨T', hT', hT'T⟩ := hmax T hT
      have hYsub : Y ⊆ X \ T' := fun x hxY =>
        Finset.mem_sdiff.mpr ⟨hYX hxY, fun hxT' => Finset.disjoint_left.mp hdisj (hT'T hxT') hxY⟩
      have h1 := hf Y (X \ T') hYsub Finset.sdiff_subset hfY
      rw [hT'.2.1] at h1; cases h1

/-- **DS16 Observation 4.3 (unique determination):** Monotone functions on `X` agree on all
`Y ⊆ X` iff they have the same minterms iff they have the same maxterms. -/
theorem ds16_obs4_3 {X : Finset Nat} {f g : Finset Nat → Bool}
    (hf : IsMonotoneOn X f) (hg : IsMonotoneOn X g) :
    ((∀ Y, Y ⊆ X → f Y = g Y) ↔ (∀ S, IsMinterm X f S ↔ IsMinterm X g S)) ∧
    ((∀ Y, Y ⊆ X → f Y = g Y) ↔ (∀ T, IsMaxterm X f T ↔ IsMaxterm X g T)) := by
  have heq_iff_le : (∀ Y, Y ⊆ X → f Y = g Y) ↔ FnLe X f g ∧ FnLe X g f := by
    constructor
    · intro h; exact ⟨fun Y hY h1 => by rw [← h Y hY]; exact h1,
        fun Y hY h1 => by rw [h Y hY]; exact h1⟩
    · rintro ⟨h1, h2⟩ Y hY
      cases hfY : f Y <;> cases hgY : g Y
      · rfl
      · exfalso; have := h2 Y hY hgY; rw [hfY] at this; cases this
      · exfalso; have := h1 Y hY hfY; rw [hgY] at this; cases this
      · rfl
  constructor
  · constructor
    · intro h S
      simp only [IsMinterm]
      constructor
      · rintro ⟨hSX, hfS, hmin⟩
        exact ⟨hSX, by rw [← h S hSX]; exact hfS,
          fun S' hss => by rw [← h S' (hss.subset.trans hSX)]; exact hmin S' hss⟩
      · rintro ⟨hSX, hgS, hmin⟩
        exact ⟨hSX, by rw [h S hSX]; exact hgS,
          fun S' hss => by rw [h S' (hss.subset.trans hSX)]; exact hmin S' hss⟩
    · intro hmin
      rw [heq_iff_le]
      exact ⟨(ds16_prop4_4 hf hg).1.mpr fun S hS => ⟨S, (hmin S).mp hS, Finset.Subset.refl _⟩,
        (ds16_prop4_4 hg hf).1.mpr fun S hS => ⟨S, (hmin S).mpr hS, Finset.Subset.refl _⟩⟩
  · constructor
    · intro h T
      simp only [IsMaxterm]
      constructor
      · rintro ⟨hTX, hfT, hmin⟩
        exact ⟨hTX, by rw [← h (X \ T) Finset.sdiff_subset]; exact hfT,
          fun T' hss => by rw [← h (X \ T') Finset.sdiff_subset]; exact hmin T' hss⟩
      · rintro ⟨hTX, hgT, hmin⟩
        exact ⟨hTX, by rw [h (X \ T) Finset.sdiff_subset]; exact hgT,
          fun T' hss => by rw [h (X \ T') Finset.sdiff_subset]; exact hmin T' hss⟩
    · intro hmax
      rw [heq_iff_le]
      exact ⟨(ds16_prop4_4 hf hg).2.mpr fun T hT => ⟨T, (hmax T).mpr hT, Finset.Subset.refl _⟩,
        (ds16_prop4_4 hg hf).2.mpr fun T hT => ⟨T, (hmax T).mp hT, Finset.Subset.refl _⟩⟩

/-- Dual maxterm characterization via `LTerm.dualOp`: `T` is a maxterm of `t` iff `T` is a minterm
of `t.dualOp`. -/
theorem isMaxterm_iff_isMinterm_dualOp {t : LTerm} {T : Finset Nat} :
    IsMaxterm t.vars t.evalSet T ↔ IsMinterm t.vars t.dualOp.evalSet T := by
  simp only [IsMaxterm, IsMinterm]
  constructor
  · rintro ⟨hT, hf, hmin⟩
    refine ⟨hT, ?_, fun T' hss => ?_⟩
    · rw [LTerm.evalSet_dualOp (Finset.Subset.refl _) T, hf]; rfl
    · rw [LTerm.evalSet_dualOp (Finset.Subset.refl _) T', hmin T' hss]; rfl
  · rintro ⟨hT, ht, hmin⟩
    refine ⟨hT, ?_, fun T' hss => ?_⟩
    · rw [LTerm.evalSet_dualOp (Finset.Subset.refl _) T] at ht
      cases h : t.evalSet (t.vars \ T) <;> simp_all
    · have := hmin T' hss
      rw [LTerm.evalSet_dualOp (Finset.Subset.refl _) T'] at this
      cases h : t.evalSet (t.vars \ T') <;> simp_all

/-- **DS16 Proposition 4.5 (with `[DS16-E3]` linearity guard):** Inductive characterization of
minterms and maxterms for constant-free negation-free linear terms. -/
theorem ds16_prop4_5_minterm :
    (∀ v S, IsMinterm (LTerm.var v).vars (LTerm.var v).evalSet S ↔ S = {v}) ∧
    (∀ {a b : LTerm}, (LTerm.or a b).IsLinear → ∀ S,
      IsMinterm (LTerm.or a b).vars (LTerm.or a b).evalSet S ↔
        IsMinterm a.vars a.evalSet S ∨ IsMinterm b.vars b.evalSet S) ∧
    (∀ {a b : LTerm}, (LTerm.and a b).IsLinear → ∀ S,
      IsMinterm (LTerm.and a b).vars (LTerm.and a b).evalSet S ↔
        ∃ S₁ S₂, IsMinterm a.vars a.evalSet S₁ ∧ IsMinterm b.vars b.evalSet S₂ ∧ S = S₁ ∪ S₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v S
    simp only [IsMinterm, LTerm.vars, LTerm.evalSet_var, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨hsub, hv, _⟩
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hv)
    · rintro rfl
      refine ⟨Finset.Subset.refl _, Finset.mem_singleton_self v, fun S' hss hv => ?_⟩
      exact hss.not_subset (Finset.singleton_subset_iff.mpr hv)
  · intro a b ⟨_, _, hdisj⟩ S
    constructor
    · rintro ⟨hsub, hev, hmin⟩
      simp only [LTerm.evalSet_or, Bool.or_eq_true] at hev
      rcases hev with ha | hb
      · left
        have hSa : S ⊆ a.vars := by
          by_contra hnsub
          have hss : S ∩ a.vars ⊂ S :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
              hnsub (heq ▸ Finset.inter_subset_right)⟩
          have hf := hmin (S ∩ a.vars) hss
          simp only [LTerm.evalSet_or, Bool.or_eq_false_iff, LTerm.evalSet_inter_vars] at hf
          rw [ha] at hf; cases hf.1
        refine ⟨hSa, ha, fun S' hss => ?_⟩
        have hf := hmin S' hss
        simp only [LTerm.evalSet_or, Bool.or_eq_false_iff] at hf; exact hf.1
      · right
        have hSb : S ⊆ b.vars := by
          by_contra hnsub
          have hss : S ∩ b.vars ⊂ S :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
              hnsub (heq ▸ Finset.inter_subset_right)⟩
          have hf := hmin (S ∩ b.vars) hss
          simp only [LTerm.evalSet_or, Bool.or_eq_false_iff, LTerm.evalSet_inter_vars] at hf
          rw [hb] at hf; cases hf.2
        refine ⟨hSb, hb, fun S' hss => ?_⟩
        have hf := hmin S' hss
        simp only [LTerm.evalSet_or, Bool.or_eq_false_iff] at hf; exact hf.2
    · rintro (⟨hSa, ha, hmin⟩ | ⟨hSb, hb, hmin⟩)
      · refine ⟨hSa.trans Finset.subset_union_left, by simp [ha], fun S' hss => ?_⟩
        have hf1 := hmin S' hss
        have hdisj' : Disjoint S' b.vars :=
          hdisj.mono (hss.subset.trans hSa) (Finset.Subset.refl _)
        have hf2 : b.evalSet S' = false := by
          rw [← LTerm.evalSet_inter_vars, Finset.disjoint_iff_inter_eq_empty.mp hdisj',
              LTerm.evalSet_empty]
        simp [hf1, hf2]
      · refine ⟨hSb.trans Finset.subset_union_right, by simp [hb], fun S' hss => ?_⟩
        have hf2 := hmin S' hss
        have hdisj' : Disjoint S' a.vars :=
          hdisj.symm.mono (hss.subset.trans hSb) (Finset.Subset.refl _)
        have hf1 : a.evalSet S' = false := by
          rw [← LTerm.evalSet_inter_vars, Finset.disjoint_iff_inter_eq_empty.mp hdisj',
              LTerm.evalSet_empty]
        simp [hf1, hf2]
  · intro a b ⟨_, _, hdisj⟩ S
    constructor
    · rintro ⟨hsub, hev, hmin⟩
      simp only [LTerm.evalSet_and, Bool.and_eq_true] at hev
      have ha1 : a.evalSet (S ∩ a.vars) = true := by rw [LTerm.evalSet_inter_vars]; exact hev.1
      have hb1 : b.evalSet (S ∩ b.vars) = true := by rw [LTerm.evalSet_inter_vars]; exact hev.2
      have hSa : IsMinterm a.vars a.evalSet (S ∩ a.vars) := by
        refine ⟨Finset.inter_subset_right, ha1, fun S₁ hss => ?_⟩
        have hssU : S₁ ∪ (S ∩ b.vars) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.union_subset (hss.subset.trans Finset.inter_subset_left) Finset.inter_subset_left, ?_⟩
          intro heq
          obtain ⟨x, hxSa, hxS1⟩ := Finset.exists_of_ssubset hss
          have hxS : x ∈ S := (Finset.mem_inter.mp hxSa).1
          have hxa : x ∈ a.vars := (Finset.mem_inter.mp hxSa).2
          rw [← heq, Finset.mem_union] at hxS
          rcases hxS with h1 | h2
          · exact hxS1 h1
          · exact Finset.disjoint_left.mp hdisj hxa (Finset.mem_inter.mp h2).2
        have hf := hmin (S₁ ∪ (S ∩ b.vars)) hssU
        simp only [LTerm.evalSet_and, Bool.and_eq_false_iff] at hf
        have hS1a : a.evalSet (S₁ ∪ (S ∩ b.vars)) = a.evalSet S₁ := by
          rw [← LTerm.evalSet_inter_vars a (S₁ ∪ (S ∩ b.vars)), Finset.union_inter_distrib_right,
              Finset.inter_assoc, Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm,
              Finset.inter_empty, Finset.union_empty, LTerm.evalSet_inter_vars]
        have hS2b : b.evalSet (S₁ ∪ (S ∩ b.vars)) = true :=
          LTerm.evalSet_mono Finset.subset_union_right hb1
        rcases hf with h1 | h2
        · rw [hS1a] at h1; exact h1
        · rw [hS2b] at h2; cases h2
      have hSb : IsMinterm b.vars b.evalSet (S ∩ b.vars) := by
        refine ⟨Finset.inter_subset_right, hb1, fun S₂ hss => ?_⟩
        have hssU : (S ∩ a.vars) ∪ S₂ ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.union_subset Finset.inter_subset_left (hss.subset.trans Finset.inter_subset_left), ?_⟩
          intro heq
          obtain ⟨x, hxSb, hxS2⟩ := Finset.exists_of_ssubset hss
          have hxS : x ∈ S := (Finset.mem_inter.mp hxSb).1
          have hxb : x ∈ b.vars := (Finset.mem_inter.mp hxSb).2
          rw [← heq, Finset.mem_union] at hxS
          rcases hxS with h1 | h2
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 hxb
          · exact hxS2 h2
        have hf := hmin ((S ∩ a.vars) ∪ S₂) hssU
        simp only [LTerm.evalSet_and, Bool.and_eq_false_iff] at hf
        have hS1a : a.evalSet ((S ∩ a.vars) ∪ S₂) = true :=
          LTerm.evalSet_mono Finset.subset_union_left ha1
        have hS2b : b.evalSet ((S ∩ a.vars) ∪ S₂) = b.evalSet S₂ := by
          rw [← LTerm.evalSet_inter_vars b ((S ∩ a.vars) ∪ S₂), Finset.union_inter_distrib_right,
              Finset.inter_assoc, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
              Finset.inter_empty, Finset.empty_union, LTerm.evalSet_inter_vars]
        rcases hf with h1 | h2
        · rw [hS1a] at h1; cases h1
        · rw [hS2b] at h2; exact h2
      refine ⟨S ∩ a.vars, S ∩ b.vars, hSa, hSb, ?_⟩
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr hsub).symm
    · rintro ⟨S₁, S₂, hS₁, hS₂, rfl⟩
      refine ⟨Finset.union_subset_union hS₁.1 hS₂.1, ?_, fun S' hss => ?_⟩
      · simp only [LTerm.evalSet_and, Bool.and_eq_true]
        exact ⟨LTerm.evalSet_mono Finset.subset_union_left hS₁.2.1,
          LTerm.evalSet_mono Finset.subset_union_right hS₂.2.1⟩
      · obtain ⟨x, hxU, hxS'⟩ := Finset.exists_of_ssubset hss
        simp only [LTerm.evalSet_and, Bool.and_eq_false_iff]
        rcases Finset.mem_union.mp hxU with hx1 | hx2
        · left
          have hss1 : S' ∩ a.vars ⊂ S₁ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_, fun heq => ?_⟩
            · have hy12 := hss.subset (Finset.mem_inter.mp hy).1
              have hya := (Finset.mem_inter.mp hy).2
              exact (Finset.mem_union.mp hy12).resolve_right fun hy2 =>
                Finset.disjoint_left.mp hdisj hya (hS₂.1 hy2)
            · have : x ∈ S' ∩ a.vars := by rw [heq]; exact hx1
              exact hxS' (Finset.mem_inter.mp this).1
          rw [← LTerm.evalSet_inter_vars]; exact hS₁.2.2 _ hss1
        · right
          have hss2 : S' ∩ b.vars ⊂ S₂ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_, fun heq => ?_⟩
            · have hy12 := hss.subset (Finset.mem_inter.mp hy).1
              have hyb := (Finset.mem_inter.mp hy).2
              exact (Finset.mem_union.mp hy12).resolve_left fun hy1 =>
                Finset.disjoint_left.mp hdisj (hS₁.1 hy1) hyb
            · have : x ∈ S' ∩ b.vars := by rw [heq]; exact hx2
              exact hxS' (Finset.mem_inter.mp this).1
          rw [← LTerm.evalSet_inter_vars]; exact hS₂.2.2 _ hss2

/-- **DS16 Proposition 4.5 (dual maxterms, with `[DS16-E3]` linearity guard).** -/
theorem ds16_prop4_5_maxterm :
    (∀ v T, IsMaxterm (LTerm.var v).vars (LTerm.var v).evalSet T ↔ T = {v}) ∧
    (∀ {a b : LTerm}, (LTerm.and a b).IsLinear → ∀ T,
      IsMaxterm (LTerm.and a b).vars (LTerm.and a b).evalSet T ↔
        IsMaxterm a.vars a.evalSet T ∨ IsMaxterm b.vars b.evalSet T) ∧
    (∀ {a b : LTerm}, (LTerm.or a b).IsLinear → ∀ T,
      IsMaxterm (LTerm.or a b).vars (LTerm.or a b).evalSet T ↔
        ∃ T₁ T₂, IsMaxterm a.vars a.evalSet T₁ ∧ IsMaxterm b.vars b.evalSet T₂ ∧ T = T₁ ∪ T₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v T
    rw [isMaxterm_iff_isMinterm_dualOp]; exact ds16_prop4_5_minterm.1 v T
  · intro a b hab T
    rw [isMaxterm_iff_isMinterm_dualOp]
    have hL : (LTerm.and a b).dualOp.IsLinear := LTerm.isLinear_dualOp hab
    have h := ds16_prop4_5_minterm.2.1 hL T
    simpa only [LTerm.dualOp, LTerm.vars, LTerm.vars_dualOp, isMaxterm_iff_isMinterm_dualOp] using h
  · intro a b hab T
    rw [isMaxterm_iff_isMinterm_dualOp]
    have hL : (LTerm.or a b).dualOp.IsLinear := LTerm.isLinear_dualOp hab
    have h := ds16_prop4_5_minterm.2.2 hL T
    simpa only [LTerm.dualOp, LTerm.vars, LTerm.vars_dualOp, isMaxterm_iff_isMinterm_dualOp] using h

/-- **Erratum `[DS16-E3]` Refutation:** Without the linearity hypothesis in Proposition 4.5,
the formula `x ∨ (x ∧ y)` has `{x, y}` as a minterm of `x ∧ y`, yet `{x, y}` is NOT a minterm
of `x ∨ (x ∧ y)` (since `{x} ⊂ {x, y}` already evaluates to `true`). -/
theorem ds16_E3_prop4_5_nonlinear_counterexample :
    let t := LTerm.or (.var 0) (.and (.var 0) (.var 1))
    IsMinterm (LTerm.and (.var 0) (.var 1)).vars (LTerm.and (.var 0) (.var 1)).evalSet {0, 1} ∧
    ¬ IsMinterm t.vars t.evalSet {0, 1} := by
  dsimp only
  constructor
  · have hlin : (LTerm.and (.var 0) (.var 1)).IsLinear := by simp [LTerm.IsLinear, LTerm.vars]
    rw [ds16_prop4_5_minterm.2.2 hlin]
    exact ⟨{0}, {1}, (ds16_prop4_5_minterm.1 0 {0}).mpr rfl,
      (ds16_prop4_5_minterm.1 1 {1}).mpr rfl, rfl⟩
  · intro hmin
    have hss : ({0} : Finset Nat) ⊂ {0, 1} := by decide
    have hf := hmin.2.2 {0} hss
    have ht : (LTerm.or (.var 0) (.and (.var 0) (.var 1))).evalSet {0} = true := by decide
    rw [ht] at hf; cases hf

/-- A `∧`-clique of a graph `E` on `X`: `S ⊆ X` and every distinct pair in `S` has an `E`-edge. -/
def IsCliqueOn (X : Finset Nat) (E : Nat → Nat → Prop) (S : Finset Nat) : Prop :=
  S ⊆ X ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y

/-- A maximal `E`-clique on `X`: an `E`-clique not properly contained in any larger `E`-clique. -/
def IsMaxCliqueOn (X : Finset Nat) (E : Nat → Nat → Prop) (S : Finset Nat) : Prop :=
  IsCliqueOn X E S ∧ ∀ S' : Finset Nat, IsCliqueOn X E S' → S ⊆ S' → S' = S

/-- Every clique on a finite set `X` extends to a maximal clique on `X`. -/
theorem exists_maxClique_superset {X : Finset Nat} {E : Nat → Nat → Prop}
    {S : Finset Nat} (hS : IsCliqueOn X E S) :
    ∃ M : Finset Nat, IsMaxCliqueOn X E M ∧ S ⊆ M := by
  induction hn : X.card - S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
      subst hn
      by_cases hmax : ∀ S' : Finset Nat, IsCliqueOn X E S' → S ⊆ S' → S' = S
      · exact ⟨S, ⟨hS, hmax⟩, Finset.Subset.refl _⟩
      · push Not at hmax
        obtain ⟨S', hS'c, hSS', hne⟩ := hmax
        have hss : S ⊂ S' := Finset.ssubset_iff_subset_ne.mpr ⟨hSS', hne.symm⟩
        have hlt1 : S.card < S'.card := Finset.card_lt_card hss
        have hle2 : S'.card ≤ X.card := Finset.card_le_card hS'c.1
        obtain ⟨M, hMmax, hS'M⟩ := ih (X.card - S'.card) (by omega) hS'c rfl
        exact ⟨M, hMmax, hSS'.trans hS'M⟩

/-- **DS16 Theorem 4.6:** For every constant-free negation-free linear term `t`, a set `S` is a
minterm (resp. maxterm) of `t` iff `S` is a maximal `∧`-clique (resp. maximal `∨`-clique) in the
relation web `W(t)`. -/
theorem ds16_thm4_6_minterm : ∀ {t : LTerm}, t.IsLinear → ∀ S : Finset Nat,
    IsMinterm t.vars t.evalSet S ↔ IsMaxCliqueOn t.vars t.andEdge S
  | .var v, _, S => by
      rw [ds16_prop4_5_minterm.1]
      constructor
      · rintro rfl
        refine ⟨⟨Finset.Subset.refl _, fun x hx y hy hne => ?_⟩, fun S' hS' hsub => ?_⟩
        · simp only [Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim
        · exact Finset.Subset.antisymm hS'.1 hsub
      · rintro ⟨⟨hsub, _⟩, hmax⟩
        have hc : IsCliqueOn {v} (LTerm.var v).andEdge {v} :=
          ⟨Finset.Subset.refl _, fun x hx y hy hne => by
            simp only [Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim⟩
        exact (hmax {v} hc hsub).symm
  | .or a b, ⟨ha, hb, hdisj⟩, S => by
      rw [ds16_prop4_5_minterm.2.1 ⟨ha, hb, hdisj⟩,
          ds16_thm4_6_minterm ha S, ds16_thm4_6_minterm hb S]
      have hcl_split : ∀ C, IsCliqueOn (a.vars ∪ b.vars) (LTerm.or a b).andEdge C ↔
          IsCliqueOn a.vars a.andEdge C ∨ IsCliqueOn b.vars b.andEdge C := by
        intro C
        constructor
        · rintro ⟨hCsub, hCe⟩
          by_cases hCa : C ⊆ a.vars
          · left
            refine ⟨hCa, fun x hx y hy hne => ?_⟩
            have h := hCe x hx y hy hne
            simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h
            exact h.resolve_right fun h' =>
              Finset.disjoint_left.mp hdisj (hCa hx) (LTerm.andEdge_mem_vars h').1
          · right
            have hCb : C ⊆ b.vars := by
              intro x hx
              rcases Finset.mem_union.mp (hCsub hx) with hxa | hxb
              · exfalso
                obtain ⟨y, hyC, hnya⟩ := Finset.not_subset.mp hCa
                have hyb : y ∈ b.vars := (Finset.mem_union.mp (hCsub hyC)).resolve_left hnya
                have hne : x ≠ y := fun heq => hnya (heq ▸ hxa)
                have h := hCe x hx y hyC hne
                simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h
                rcases h with h' | h'
                · exact Finset.disjoint_left.mp hdisj (LTerm.andEdge_mem_vars h').2 hyb
                · exact Finset.disjoint_left.mp hdisj hxa (LTerm.andEdge_mem_vars h').1
              · exact hxb
            refine ⟨hCb, fun x hx y hy hne => ?_⟩
            have h := hCe x hx y hy hne
            simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true] at h
            exact h.resolve_left fun h' =>
              Finset.disjoint_left.mp hdisj (LTerm.andEdge_mem_vars h').1 (hCb hx)
        · rintro (⟨hCa, hCe⟩ | ⟨hCb, hCe⟩)
          · exact ⟨hCa.trans Finset.subset_union_left, fun x hx y hy hne => by
              simp [LTerm.andEdge, LTerm.andEdgeB, hCe x hx y hy hne]⟩
          · exact ⟨hCb.trans Finset.subset_union_right, fun x hx y hy hne => by
              simp [LTerm.andEdge, LTerm.andEdgeB, hCe x hx y hy hne]⟩
      constructor
      · have hne_cl : ∀ {t : LTerm} {C : Finset Nat}, IsMaxCliqueOn t.vars t.andEdge C → C.Nonempty := by
          intro t C ⟨_, hmax⟩; by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
          obtain ⟨v, hv⟩ := t.vars_nonempty
          exact Finset.singleton_ne_empty v (hmax {v} ⟨Finset.singleton_subset_iff.mpr hv,
            fun x hx y hy hne => by simp only [Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim⟩
            (Finset.empty_subset _))
        rintro (hM | hM)
        · refine ⟨(hcl_split S).mpr (Or.inl hM.1), fun S' hS' hsub => (hcl_split S').mp hS' |>.elim
            (fun h => hM.2 S' h hsub) (fun h => by
              obtain ⟨x, hx⟩ := hne_cl hM; exact (Finset.disjoint_left.mp hdisj (hM.1.1 hx) (h.1 (hsub hx))).elim)⟩
        · refine ⟨(hcl_split S).mpr (Or.inr hM.1), fun S' hS' hsub => (hcl_split S').mp hS' |>.elim
            (fun h => by
              obtain ⟨x, hx⟩ := hne_cl hM; exact (Finset.disjoint_left.mp hdisj (h.1 (hsub hx)) (hM.1.1 hx)).elim)
            (fun h => hM.2 S' h hsub)⟩
      · rintro ⟨hSc, hSmax⟩
        rcases (hcl_split S).mp hSc with hSa | hSb
        · left
          exact ⟨hSa, fun S' hS' hsub => hSmax S' ((hcl_split S').mpr (Or.inl hS')) hsub⟩
        · right
          exact ⟨hSb, fun S' hS' hsub => hSmax S' ((hcl_split S').mpr (Or.inr hS')) hsub⟩
  | .and a b, ⟨ha, hb, hdisj⟩, S => by
      rw [ds16_prop4_5_minterm.2.2 ⟨ha, hb, hdisj⟩]
      have hcl_iff : ∀ C, IsCliqueOn (a.vars ∪ b.vars) (LTerm.and a b).andEdge C ↔
          C ⊆ a.vars ∪ b.vars ∧
          IsCliqueOn a.vars a.andEdge (C ∩ a.vars) ∧ IsCliqueOn b.vars b.andEdge (C ∩ b.vars) := by
        intro C
        constructor
        · rintro ⟨hCsub, hCe⟩
          refine ⟨hCsub, ⟨Finset.inter_subset_right, fun x hx y hy hne => ?_⟩,
            ⟨Finset.inter_subset_right, fun x hx y hy hne => ?_⟩⟩
          · have h := hCe x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne
            simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at h
            rcases h with (((⟨_, h'⟩ | ⟨h', _⟩) | ha') | hb')
            · exact (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hy).2 h').elim
            · exact (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).2 h').elim
            · exact ha'
            · exact (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).2
                (LTerm.andEdge_mem_vars hb').1).elim
          · have h := hCe x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne
            simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at h
            rcases h with (((⟨h', _⟩ | ⟨_, h'⟩) | ha') | hb')
            · exact (Finset.disjoint_left.mp hdisj h' (Finset.mem_inter.mp hx).2).elim
            · exact (Finset.disjoint_left.mp hdisj h' (Finset.mem_inter.mp hy).2).elim
            · exact (Finset.disjoint_left.mp hdisj (LTerm.andEdge_mem_vars ha').1
                (Finset.mem_inter.mp hx).2).elim
            · exact hb'
        · rintro ⟨hCsub, hCa, hCb⟩
          refine ⟨hCsub, fun x hx y hy hne => ?_⟩
          rcases Finset.mem_union.mp (hCsub hx) with hxa | hxb <;>
            rcases Finset.mem_union.mp (hCsub hy) with hya | hyb
          · simp [LTerm.andEdge, LTerm.andEdgeB,
              hCa.2 x (Finset.mem_inter.mpr ⟨hx, hxa⟩) y (Finset.mem_inter.mpr ⟨hy, hya⟩) hne]
          · simp [LTerm.andEdge, LTerm.andEdgeB, hxa, hyb]
          · simp [LTerm.andEdge, LTerm.andEdgeB, hxb, hya]
          · simp [LTerm.andEdge, LTerm.andEdgeB,
              hCb.2 x (Finset.mem_inter.mpr ⟨hx, hxb⟩) y (Finset.mem_inter.mpr ⟨hy, hyb⟩) hne]
      have hUI : ∀ {A B P Q : Finset Nat}, Disjoint A B → P ⊆ A → Q ⊆ B → (P ∪ Q) ∩ A = P :=
        fun hd hP hQ => by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hP,
              Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono hQ (Finset.Subset.refl _)), Finset.union_empty]
      constructor
      · rintro ⟨S₁, S₂, hS₁, hS₂, rfl⟩
        rw [ds16_thm4_6_minterm ha S₁] at hS₁; rw [ds16_thm4_6_minterm hb S₂] at hS₂
        have h1 : (S₁ ∪ S₂) ∩ a.vars = S₁ := hUI hdisj hS₁.1.1 hS₂.1.1
        have h2 : (S₁ ∪ S₂) ∩ b.vars = S₂ := by rw [Finset.union_comm]; exact hUI hdisj.symm hS₂.1.1 hS₁.1.1
        refine ⟨(hcl_iff (S₁ ∪ S₂)).mpr ⟨Finset.union_subset_union hS₁.1.1 hS₂.1.1,
          by rw [h1]; exact hS₁.1, by rw [h2]; exact hS₂.1⟩, fun S' hS' hsub => ?_⟩
        obtain ⟨hS'sub, hS'a, hS'b⟩ := (hcl_iff S').mp hS'
        rw [← hS₁.2 _ hS'a (h1 ▸ Finset.inter_subset_inter_right hsub),
            ← hS₂.2 _ hS'b (h2 ▸ Finset.inter_subset_inter_right hsub), ← Finset.inter_union_distrib_left]
        exact (Finset.inter_eq_left.mpr hS'sub).symm
      · rintro ⟨hSc, hSmax⟩
        obtain ⟨hSsub, hSa, hSb⟩ := (hcl_iff S).mp hSc
        refine ⟨S ∩ a.vars, S ∩ b.vars, ?_, ?_,
          by rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hSsub).symm⟩
        · rw [ds16_thm4_6_minterm ha]; refine ⟨hSa, fun S₁' hS₁' hsub1 => ?_⟩
          have h1 : (S₁' ∪ (S ∩ b.vars)) ∩ a.vars = S₁' :=
            hUI hdisj hS₁'.1 Finset.inter_subset_right
          have h2 : (S₁' ∪ (S ∩ b.vars)) ∩ b.vars = S ∩ b.vars := by
            rw [Finset.union_comm]; exact hUI hdisj.symm Finset.inter_subset_right hS₁'.1
          have hUcl := (hcl_iff _).mpr ⟨Finset.union_subset_union hS₁'.1 Finset.inter_subset_right,
            h1.symm ▸ hS₁', h2.symm ▸ hSb⟩
          have hSsubU : S ⊆ S₁' ∪ (S ∩ b.vars) := fun x hx =>
            (Finset.mem_union.mp (hSsub hx)).elim
              (fun hxa => Finset.mem_union_left _ (hsub1 (Finset.mem_inter.mpr ⟨hx, hxa⟩)))
              (fun hxb => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxb⟩))
          simpa [h1] using congrArg (· ∩ a.vars) (hSmax _ hUcl hSsubU)
        · rw [ds16_thm4_6_minterm hb]; refine ⟨hSb, fun S₂' hS₂' hsub2 => ?_⟩
          have h1 : ((S ∩ a.vars) ∪ S₂') ∩ a.vars = S ∩ a.vars :=
            hUI hdisj Finset.inter_subset_right hS₂'.1
          have h2 : ((S ∩ a.vars) ∪ S₂') ∩ b.vars = S₂' := by
            rw [Finset.union_comm]; exact hUI hdisj.symm hS₂'.1 Finset.inter_subset_right
          have hUcl := (hcl_iff _).mpr ⟨Finset.union_subset_union Finset.inter_subset_right hS₂'.1,
            h1.symm ▸ hSa, h2.symm ▸ hS₂'⟩
          have hSsubU : S ⊆ (S ∩ a.vars) ∪ S₂' := fun x hx =>
            (Finset.mem_union.mp (hSsub hx)).elim
              (fun hxa => Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxa⟩))
              (fun hxb => Finset.mem_union_right _ (hsub2 (Finset.mem_inter.mpr ⟨hx, hxb⟩)))
          simpa [h2] using congrArg (· ∩ b.vars) (hSmax _ hUcl hSsubU)

/-- **DS16 Theorem 4.6 (dual maxterms):** `T` is a maxterm of linear `t` iff `T` is a maximal
`∨`-clique in `W(t)`. -/
theorem ds16_thm4_6_maxterm {t : LTerm} (ht : t.IsLinear) (T : Finset Nat) :
    IsMaxterm t.vars t.evalSet T ↔ IsMaxCliqueOn t.vars t.orEdge T := by
  rw [isMaxterm_iff_isMinterm_dualOp, ← LTerm.vars_dualOp t,
      ds16_thm4_6_minterm (LTerm.isLinear_dualOp ht) T]
  simp only [IsMaxCliqueOn, IsCliqueOn, LTerm.vars_dualOp, LTerm.andEdge_dualOp]

/-- **DS16 Theorem 4.8 (Folklore):** Constant-free negation-free linear terms on the same variable
set compute the same Boolean function iff they are `AC`-equivalent. -/
theorem ds16_thm4_8 {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) :
    (∀ Y : Finset Nat, Y ⊆ s.vars → s.evalSet Y = t.evalSet Y) ↔ ACEq s t := by
  have hedge_imp : ∀ {a b : LTerm}, a.IsLinear → b.IsLinear → a.vars = b.vars →
      (∀ M, IsMinterm a.vars a.evalSet M → IsMinterm b.vars b.evalSet M) →
      ∀ x y, a.andEdge x y → b.andEdge x y := by
    intro a b ha hb hv hmin x y hxy
    obtain ⟨hx, hy⟩ := LTerm.andEdge_mem_vars hxy
    have hne : x ≠ y := fun h => LTerm.andEdge_irrefl ha x (h ▸ hxy)
    have hcl : IsCliqueOn a.vars a.andEdge {x, y} := by
      refine ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), fun u hu v hv' huv => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv'
      rcases hu with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact (huv rfl).elim
      · exact hxy
      · exact LTerm.andEdge_symm hxy
      · exact (huv rfl).elim
    obtain ⟨M, hMmax, hxyM⟩ := exists_maxClique_superset hcl
    have hMb := hmin M ((ds16_thm4_6_minterm ha M).mpr hMmax)
    exact ((ds16_thm4_6_minterm hb M).mp hMb).1.2 x (hxyM (Finset.mem_insert_self x {y}))
      y (hxyM (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hne
  constructor
  · intro heval
    have hms : IsMonotoneOn s.vars s.evalSet := fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2
    have hmt : IsMonotoneOn s.vars t.evalSet := fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2
    have hmin := (ds16_obs4_3 hms hmt).1.mp heval
    rw [LTerm.ds16_prop3_5 hs ht]
    exact ⟨hvars, fun x y => ⟨hedge_imp hs ht hvars (fun M h => hvars ▸ (hmin M).mp h) x y,
      hedge_imp ht hs hvars.symm (fun M h => (hmin M).mpr (hvars ▸ h)) x y⟩⟩
  · intro hac Y _; exact hac.evalSet_eq Y

/-- Every variable in a constant-free linear term `t` is semantically essential (flipping `v` flips
some evaluation). -/
theorem LTerm.var_essential {t : LTerm} (ht : t.IsLinear) {v : Nat} (hv : v ∈ t.vars) :
    ∃ Y : Finset Nat, v ∉ Y ∧ t.evalSet Y = false ∧ t.evalSet (insert v Y) = true := by
  have hcl : IsCliqueOn t.vars t.andEdge {v} :=
    ⟨Finset.singleton_subset_iff.mpr hv, fun x hx y hy hne => by
      simp only [Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim⟩
  obtain ⟨S, hSmax, hvS⟩ := exists_maxClique_superset hcl
  have hSmin : IsMinterm t.vars t.evalSet S := (ds16_thm4_6_minterm ht S).mpr hSmax
  have hvmem : v ∈ S := hvS (Finset.mem_singleton_self v)
  refine ⟨S.erase v, Finset.notMem_erase v S, hSmin.2.2 (S.erase v) (Finset.erase_ssubset hvmem), ?_⟩
  rw [Finset.insert_erase hvmem]; exact hSmin.2.1

/-! ## Section 4: Self-Contained Proof of Gurvich's Theorem 4.10 -/

/-- A Boolean function `f` on `X` is read-once (Definition 4.7) iff it is computed on `X` by some
constant-free negation-free linear term `t` with `t.vars ⊆ X`, or is constant (`true` or `false`). -/
def IsReadOnceOn (X : Finset Nat) (f : Finset Nat → Bool) : Prop :=
  (∀ Y, Y ⊆ X → f Y = false) ∨
  (∀ Y, Y ⊆ X → f Y = true) ∨
  (∃ t : LTerm, t.IsLinear ∧ t.vars ⊆ X ∧ ∀ Y, Y ⊆ X → t.evalSet Y = f Y)

/-- Gurvich's singleton-intersection property `|S ∩ T| = 1` for all minterms `S` and maxterms `T`. -/
def GurvichProp (X : Finset Nat) (f : Finset Nat → Bool) : Prop :=
  ∀ S T : Finset Nat, IsMinterm X f S → IsMaxterm X f T → (S ∩ T).card = 1

/-- Restriction `f|_{u = 0}` on `X.erase u`. -/
def restrictZero (f : Finset Nat → Bool) (Y : Finset Nat) : Bool := f Y

/-- Restriction `f|_{u = 1}` on `X.erase u`. -/
def restrictOne (u : Nat) (f : Finset Nat → Bool) (Y : Finset Nat) : Bool := f (insert u Y)

/-- `restrictZero` preserves monotonicity on `X.erase u`. -/
theorem isMonotoneOn_restrictZero {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (u : Nat) : IsMonotoneOn (X.erase u) (restrictZero f) :=
  fun Y₁ Y₂ h12 h2 => hm Y₁ Y₂ h12 (h2.trans (Finset.erase_subset u X))

/-- `restrictOne` preserves monotonicity on `X.erase u`. -/
theorem isMonotoneOn_restrictOne {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) {u : Nat} (hu : u ∈ X) :
    IsMonotoneOn (X.erase u) (restrictOne u f) :=
  fun Y₁ Y₂ h12 h2 => hm (insert u Y₁) (insert u Y₂) (Finset.insert_subset_insert u h12)
    (Finset.insert_subset hu (h2.trans (Finset.erase_subset u X)))

/-- Minterms of `f|_{u=0}` are precisely minterms of `f` not containing `u`. -/
theorem isMinterm_restrictZero_iff {X : Finset Nat} {f : Finset Nat → Bool}
    (u : Nat) (S : Finset Nat) :
    IsMinterm (X.erase u) (restrictZero f) S ↔ IsMinterm X f S ∧ u ∉ S := by
  simp only [IsMinterm, restrictZero, Finset.subset_erase]
  tauto

/-- Maxterms of `f|_{u=1}` are precisely maxterms of `f` not containing `u`. -/
theorem isMaxterm_restrictOne_iff {X : Finset Nat} {f : Finset Nat → Bool}
    {u : Nat} (hu : u ∈ X) (T : Finset Nat) :
    IsMaxterm (X.erase u) (restrictOne u f) T ↔ IsMaxterm X f T ∧ u ∉ T := by
  have hsdiff : ∀ A : Finset Nat, A ⊆ X.erase u → insert u (X.erase u \ A) = X \ A := by
    intro A hA
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
    have huA : u ∉ A := fun h => (Finset.mem_erase.mp (hA h)).1 rfl
    by_cases hxu : x = u
    · subst hxu; simp [hu, huA]
    · simp [hxu]
  constructor
  · rintro ⟨hT, hf, hmin⟩
    have huT : u ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
    refine ⟨⟨hT.trans (Finset.erase_subset u X), ?_, fun T' hss => ?_⟩, huT⟩
    · simpa [restrictOne, hsdiff T hT] using hf
    · have hT' : T' ⊆ X.erase u := hss.subset.trans hT
      simpa [restrictOne, hsdiff T' hT'] using hmin T' hss
  · rintro ⟨⟨hT, hf, hmin⟩, huT⟩
    have hTe : T ⊆ X.erase u := Finset.subset_erase.mpr ⟨hT, huT⟩
    refine ⟨hTe, ?_, fun T' hss => ?_⟩
    · simpa [restrictOne, hsdiff T hTe] using hf
    · have hT' : T' ⊆ X.erase u := hss.subset.trans hTe
      simpa [restrictOne, hsdiff T' hT'] using hmin T' hss

/-- Every maxterm `T'` of `f|_{u=0}` is `T.erase u` for some maxterm `T` of `f`. -/
theorem isMaxterm_restrictZero_of_mono {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) {u : Nat} (hu : u ∈ X) {T' : Finset Nat}
    (hT' : IsMaxterm (X.erase u) (restrictZero f) T') :
    ∃ T : Finset Nat, IsMaxterm X f T ∧ T.erase u = T' := by
  have hsdiff : X \ insert u T' = X.erase u \ T' := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  obtain ⟨T, hTmax, hTsub⟩ := exists_maxterm_subset
    (Finset.insert_subset hu (hT'.1.trans (Finset.erase_subset u X)))
    (by rw [hsdiff]; exact hT'.2.1)
  have hsubE : T.erase u ⊆ T' := fun x hx =>
    (Finset.mem_insert.mp (hTsub (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
  refine ⟨T, hTmax, Finset.Subset.antisymm hsubE ?_⟩
  by_contra hnsub
  have hss : T.erase u ⊂ T' :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubE, fun heq => hnsub (heq ▸ Finset.Subset.refl _)⟩
  have ht1 := hT'.2.2 (T.erase u) hss
  have hsub4 : X.erase u \ T.erase u ⊆ X \ T := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
    exact ⟨hx.1.2, fun hxT => hx.2 ⟨hx.1.1, hxT⟩⟩
  have h1 := hm _ _ hsub4 Finset.sdiff_subset ht1
  have h0 : f (X \ T) = false := hTmax.2.1
  rw [h0] at h1; cases h1

/-- Dual of `isMaxterm_restrictZero_of_mono`: every minterm `S'` of `f|_{u=1}` is `S.erase u` for
some minterm `S` of `f`. -/
theorem isMinterm_restrictOne_of_mono {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) {u : Nat} (hu : u ∈ X) {S' : Finset Nat}
    (hS' : IsMinterm (X.erase u) (restrictOne u f) S') :
    ∃ S : Finset Nat, IsMinterm X f S ∧ S.erase u = S' := by
  obtain ⟨S, hSmin, hSsub⟩ := exists_minterm_subset
    (Finset.insert_subset hu (hS'.1.trans (Finset.erase_subset u X))) hS'.2.1
  have hsubE : S.erase u ⊆ S' := fun x hx =>
    (Finset.mem_insert.mp (hSsub (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
  refine ⟨S, hSmin, Finset.Subset.antisymm hsubE ?_⟩
  by_contra hnsub
  have hss : S.erase u ⊂ S' :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubE, fun heq => hnsub (heq ▸ Finset.Subset.refl _)⟩
  have hf1 := hS'.2.2 (S.erase u) hss
  have hsub4 : S ⊆ insert u (S.erase u) := fun x hx => by
    by_cases hxu : x = u
    · subst hxu; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hx⟩)
  have h1 := hm _ _ hsub4
    (Finset.insert_subset hu ((Finset.erase_subset u S).trans hSmin.1)) hSmin.2.1
  rw [restrictOne] at hf1; rw [hf1] at h1; cases h1

/-- `restrictZero` preserves `GurvichProp`. -/
theorem gurvichProp_restrictZero {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (hg : GurvichProp X f) {u : Nat} (hu : u ∈ X) :
    GurvichProp (X.erase u) (restrictZero f) := by
  intro S T' hS hT'
  obtain ⟨hSf, huS⟩ := (isMinterm_restrictZero_iff u S).mp hS
  obtain ⟨T, hTf, rfl⟩ := isMaxterm_restrictZero_of_mono hm hu hT'
  have heq : S ∩ T.erase u = S ∩ T := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hxS, _, hxT⟩ => ⟨hxS, hxT⟩, fun ⟨hxS, hxT⟩ => ⟨hxS, fun h => huS (h ▸ hxS), hxT⟩⟩
  rw [heq]; exact hg S T hSf hTf

/-- `restrictOne` preserves `GurvichProp`. -/
theorem gurvichProp_restrictOne {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (hg : GurvichProp X f) {u : Nat} (hu : u ∈ X) :
    GurvichProp (X.erase u) (restrictOne u f) := by
  intro S' T hS' hT
  obtain ⟨hTf, huT⟩ := (isMaxterm_restrictOne_iff hu T).mp hT
  obtain ⟨S, hSf, rfl⟩ := isMinterm_restrictOne_of_mono hm hu hS'
  have heq : S.erase u ∩ T = S ∩ T := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hxS⟩, hxT⟩ => ⟨hxS, hxT⟩, fun ⟨hxS, hxT⟩ => ⟨⟨fun h => huT (h ▸ hxT), hxS⟩, hxT⟩⟩
  rw [heq]; exact hg S T hSf hTf

/-- Co-occurrence `∧`-relation of a Boolean function `f` on `X`: distinct `x, y ∈ X` sharing a
minterm. -/
def FnAndEdge (X : Finset Nat) (f : Finset Nat → Bool) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ S : Finset Nat, IsMinterm X f S ∧ x ∈ S ∧ y ∈ S

/-- Co-occurrence `∨`-relation of a Boolean function `f` on `X`: distinct `x, y ∈ X` sharing a
maxterm. -/
def FnOrEdge (X : Finset Nat) (f : Finset Nat → Bool) (x y : Nat) : Prop :=
  x ≠ y ∧ ∃ T : Finset Nat, IsMaxterm X f T ∧ x ∈ T ∧ y ∈ T

/-- Under `GurvichProp`, `FnAndEdge` and `FnOrEdge` are disjoint. -/
theorem fnAndEdge_disjoint_fnOrEdge {X : Finset Nat} {f : Finset Nat → Bool}
    (hg : GurvichProp X f) {x y : Nat} (ha : FnAndEdge X f x y) (ho : FnOrEdge X f x y) :
    False := by
  obtain ⟨hne, S, hS, hxS, hyS⟩ := ha
  obtain ⟨_, T, hT, hxT, hyT⟩ := ho
  have hsub : ({x, y} : Finset Nat) ⊆ S ∩ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxS, hxT⟩
    · exact Finset.mem_inter.mpr ⟨hyS, hyT⟩
  have h2 : 2 ≤ (S ∩ T).card := by
    calc 2 = ({x, y} : Finset Nat).card := (Finset.card_pair hne).symm
      _ ≤ (S ∩ T).card := Finset.card_le_card hsub
  have h1 := hg S T hS hT
  omega

/-- Variable `x ∈ X` is essential in `f` iff `x` belongs to some minterm of `f`. -/
def IsEssentialVar (X : Finset Nat) (f : Finset Nat → Bool) (x : Nat) : Prop :=
  ∃ S : Finset Nat, IsMinterm X f S ∧ x ∈ S

/-- For monotone `f`, `x` belongs to some minterm iff `x` belongs to some maxterm. -/
theorem isEssentialVar_iff_exists_maxterm {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (x : Nat) :
    IsEssentialVar X f x ↔ ∃ T : Finset Nat, IsMaxterm X f T ∧ x ∈ T := by
  constructor
  · rintro ⟨S, hS, hxS⟩
    have hf0 := hS.2.2 (S.erase x) (Finset.erase_ssubset hxS)
    obtain ⟨T, hT, hdisj⟩ := exists_maxterm_disjoint ((Finset.erase_subset x S).trans hS.1) hf0
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hS hT
    have hzS := (Finset.mem_inter.mp hz).1
    have hzT := (Finset.mem_inter.mp hz).2
    have hzx : z = x := by
      by_contra hne
      exact Finset.disjoint_left.mp hdisj hzT (Finset.mem_erase.mpr ⟨hne, hzS⟩)
    exact ⟨T, hT, hzx ▸ hzT⟩
  · rintro ⟨T, hT, hxT⟩
    have ht1 := hT.2.2 (T.erase x) (Finset.erase_ssubset hxT)
    obtain ⟨S, hS, hSsub⟩ := exists_minterm_subset Finset.sdiff_subset ht1
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hS hT
    have hzS := (Finset.mem_inter.mp hz).1
    have hzT := (Finset.mem_inter.mp hz).2
    have hzx : z = x := by
      by_contra hne
      exact (Finset.mem_sdiff.mp (hSsub hzS)).2 (Finset.mem_erase.mpr ⟨hne, hzT⟩)
    exact ⟨S, hS, hzx ▸ hzS⟩

/-- **Gurvich Dichotomy (Claim B):** Under `GurvichProp`, every pair of distinct essential
variables `x ≠ y` in `X` either shares a minterm (`FnAndEdge`) or shares a maxterm (`FnOrEdge`). -/
theorem gurvich_pair_dichotomy {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (hg : GurvichProp X f) {x y : Nat}
    (hne : x ≠ y) (hx : IsEssentialVar X f x) (hy : IsEssentialVar X f y) :
    FnAndEdge X f x y ∨ FnOrEdge X f x y := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hna, hno⟩
  obtain ⟨Sx, hSx, hxSx⟩ := hx
  obtain ⟨Sy, hSy, hySy⟩ := hy
  have hy_nSx : y ∉ Sx := fun h => hna ⟨hne, Sx, hSx, hxSx, h⟩
  have hx_nSy : x ∉ Sy := fun h => hna ⟨hne, Sy, hSy, h, hySy⟩
  -- Build Tx disjoint from Sx \ {x}, hence Tx ∩ Sx = {x}
  have hfSx0 := hSx.2.2 (Sx.erase x) (Finset.erase_ssubset hxSx)
  obtain ⟨Tx, hTx, hTx_disj⟩ := exists_maxterm_disjoint ((Finset.erase_subset x Sx).trans hSx.1) hfSx0
  have hxTx : x ∈ Tx := by
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hSx hTx
    have hzx : z = x := by
      by_contra h
      exact Finset.disjoint_left.mp hTx_disj (Finset.mem_inter.mp hz).2
        (Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hz).1⟩)
    exact hzx ▸ (Finset.mem_inter.mp hz).2
  have hy_nTx : y ∉ Tx := fun h => hno ⟨hne, Tx, hTx, hxTx, h⟩
  -- Unique w ∈ Sy ∩ Tx
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hg Sy Tx hSy hTx)
  have hwSy : w ∈ Sy := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
  have hwTx : w ∈ Tx := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
  have hwy : w ≠ y := fun h => hy_nTx (h ▸ hwTx)
  have hwx : w ≠ x := fun h => hx_nSy (h ▸ hwSy)
  have hw_nSx : w ∉ Sx := fun h =>
    Finset.disjoint_left.mp hTx_disj hwTx (Finset.mem_erase.mpr ⟨hwx, h⟩)
  -- Symmetric: Ty disjoint from Sy \ {y}, unique v ∈ Sx ∩ Ty
  have hfSy0 := hSy.2.2 (Sy.erase y) (Finset.erase_ssubset hySy)
  obtain ⟨Ty, hTy, hTy_disj⟩ := exists_maxterm_disjoint ((Finset.erase_subset y Sy).trans hSy.1) hfSy0
  have hyTy : y ∈ Ty := by
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hSy hTy
    have hzy : z = y := by
      by_contra h
      exact Finset.disjoint_left.mp hTy_disj (Finset.mem_inter.mp hz).2
        (Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hz).1⟩)
    exact hzy ▸ (Finset.mem_inter.mp hz).2
  have hx_nTy : x ∉ Ty := fun h => hno ⟨hne, Ty, hTy, h, hyTy⟩
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (hg Sx Ty hSx hTy)
  have hvSx : v ∈ Sx := (Finset.mem_inter.mp (hv_eq ▸ Finset.mem_singleton_self v)).1
  have hvTy : v ∈ Ty := (Finset.mem_inter.mp (hv_eq ▸ Finset.mem_singleton_self v)).2
  have hvx : v ≠ x := fun h => hx_nTy (h ▸ hvTy)
  have hvy : v ≠ y := fun h => hy_nSx (h ▸ hvSx)
  have hvw : v ≠ w := fun h => hw_nSx (h ▸ hvSx)
  -- Step 1: U = (Sx \ {x}) ∪ (Sy \ {y}) must satisfy f(U) = true
  let U := Sx.erase x ∪ Sy.erase y
  have hUX : U ⊆ X :=
    Finset.union_subset ((Finset.erase_subset x Sx).trans hSx.1)
      ((Finset.erase_subset y Sy).trans hSy.1)
  have hfU : f U = true := by
    by_contra hfU0
    obtain ⟨T, hT, hTU⟩ := exists_maxterm_disjoint hUX (Bool.eq_false_of_not_eq_true hfU0)
    have hxT : x ∈ T := by
      obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hSx hT
      have hzx : z = x := by
        by_contra h
        exact Finset.disjoint_left.mp hTU (Finset.mem_inter.mp hz).2
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hz).1⟩))
      exact hzx ▸ (Finset.mem_inter.mp hz).2
    have hyT : y ∈ T := by
      obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hSy hT
      have hzy : z = y := by
        by_contra h
        exact Finset.disjoint_left.mp hTU (Finset.mem_inter.mp hz).2
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hz).1⟩))
      exact hzy ▸ (Finset.mem_inter.mp hz).2
    exact hno ⟨hne, T, hT, hxT, hyT⟩
  obtain ⟨S0, hS0, hS0U⟩ := exists_minterm_subset hUX hfU
  have hwS0 : w ∈ S0 := by
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hS0 hTx
    have hzS0 := (Finset.mem_inter.mp hz).1
    have hzTx := (Finset.mem_inter.mp hz).2
    have hzU := hS0U hzS0
    have hzSy : z ∈ Sy := by
      rcases Finset.mem_union.mp hzU with hz1 | hz2
      · exact (Finset.disjoint_left.mp hTx_disj hzTx hz1).elim
      · exact (Finset.mem_erase.mp hz2).2
    have hzw : z = w := by
      have : z ∈ Sy ∩ Tx := Finset.mem_inter.mpr ⟨hzSy, hzTx⟩
      rw [hw_eq, Finset.mem_singleton] at this; exact this
    exact hzw ▸ hzS0
  have hvS0 : v ∈ S0 := by
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hS0 hTy
    have hzS0 := (Finset.mem_inter.mp hz).1
    have hzTy := (Finset.mem_inter.mp hz).2
    have hzU := hS0U hzS0
    have hzSx : z ∈ Sx := by
      rcases Finset.mem_union.mp hzU with hz1 | hz2
      · exact (Finset.mem_erase.mp hz1).2
      · exact (Finset.disjoint_left.mp hTy_disj hzTy hz2).elim
    have hzv : z = v := by
      have : z ∈ Sx ∩ Ty := Finset.mem_inter.mpr ⟨hzSx, hzTy⟩
      rw [hv_eq, Finset.mem_singleton] at this; exact this
    exact hzv ▸ hzS0
  -- Step 2: T0 = (Tx \ {x}) ∪ (Ty \ {y}) must satisfy f(X \ T0) = false
  let T0 := Tx.erase x ∪ Ty.erase y
  have hT0X : T0 ⊆ X :=
    Finset.union_subset ((Finset.erase_subset x Tx).trans hTx.1)
      ((Finset.erase_subset y Ty).trans hTy.1)
  have hfT0 : f (X \ T0) = false := by
    by_contra hfT01
    obtain ⟨S', hS', hS'sub⟩ := exists_minterm_subset Finset.sdiff_subset
      (Bool.eq_true_of_not_eq_false hfT01)
    have hxS' : x ∈ S' := by
      obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hS' hTx
      have hzx : z = x := by
        by_contra h
        exact (Finset.mem_sdiff.mp (hS'sub (Finset.mem_inter.mp hz).1)).2
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hz).2⟩))
      exact hzx ▸ (Finset.mem_inter.mp hz).1
    have hyS' : y ∈ S' := by
      obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hS' hTy
      have hzy : z = y := by
        by_contra h
        exact (Finset.mem_sdiff.mp (hS'sub (Finset.mem_inter.mp hz).1)).2
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hz).2⟩))
      exact hzy ▸ (Finset.mem_inter.mp hz).1
    exact hna ⟨hne, S', hS', hxS', hyS'⟩
  obtain ⟨T', hT', hT'T0⟩ := exists_maxterm_subset hT0X hfT0
  have hvT' : v ∈ T' := by
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hSx hT'
    have hzSx := (Finset.mem_inter.mp hz).1
    have hzT' := (Finset.mem_inter.mp hz).2
    have hzTy : z ∈ Ty := by
      rcases Finset.mem_union.mp (hT'T0 hzT') with hz1 | hz2
      · exfalso
        have ⟨hzx, hzTx⟩ := Finset.mem_erase.mp hz1
        exact Finset.disjoint_left.mp hTx_disj hzTx (Finset.mem_erase.mpr ⟨hzx, hzSx⟩)
      · exact (Finset.mem_erase.mp hz2).2
    have hzv : z = v := by
      have : z ∈ Sx ∩ Ty := Finset.mem_inter.mpr ⟨hzSx, hzTy⟩
      rw [hv_eq, Finset.mem_singleton] at this; exact this
    exact hzv ▸ hzT'
  have hwT' : w ∈ T' := by
    obtain ⟨z, hz⟩ := minterm_inter_maxterm_nonempty hm hSy hT'
    have hzSy := (Finset.mem_inter.mp hz).1
    have hzT' := (Finset.mem_inter.mp hz).2
    have hzTx : z ∈ Tx := by
      rcases Finset.mem_union.mp (hT'T0 hzT') with hz1 | hz2
      · exact (Finset.mem_erase.mp hz1).2
      · exfalso
        have ⟨hzy, hzTy⟩ := Finset.mem_erase.mp hz2
        exact Finset.disjoint_left.mp hTy_disj hzTy (Finset.mem_erase.mpr ⟨hzy, hzSy⟩)
    have hzw : z = w := by
      have : z ∈ Sy ∩ Tx := Finset.mem_inter.mpr ⟨hzSy, hzTx⟩
      rw [hw_eq, Finset.mem_singleton] at this; exact this
    exact hzw ▸ hzT'
  exact fnAndEdge_disjoint_fnOrEdge hg ⟨hvw, S0, hS0, hvS0, hwS0⟩ ⟨hvw, T', hT', hvT', hwT'⟩

/-- Subset of essential variables of `f` on `X`, together with preservation of minterms, maxterms,
monotonicity, `GurvichProp`, and evaluation independence of inessential variables. -/
private theorem essential_subset_props {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (hg : GurvichProp X f) :
    ∃ Xe : Finset Nat, Xe ⊆ X ∧
      (∀ a, a ∈ Xe ↔ a ∈ X ∧ IsEssentialVar X f a) ∧
      (∀ Y, Y ⊆ X → f (Y ∩ Xe) = f Y) ∧
      (∀ S, IsMinterm Xe f S ↔ IsMinterm X f S) ∧
      (∀ T, IsMaxterm Xe f T ↔ IsMaxterm X f T) ∧
      IsMonotoneOn Xe f ∧ GurvichProp Xe f ∧ (∀ a ∈ Xe, IsEssentialVar Xe f a) := by
  classical
  let Xe := X.filter fun a => @decide (IsEssentialVar X f a) (Classical.propDecidable _)
  have hXe_sub : Xe ⊆ X := Finset.filter_subset _ _
  have hmem : ∀ a, a ∈ Xe ↔ a ∈ X ∧ IsEssentialVar X f a := fun a => by
    simp [Xe]
  have hmin_eq : ∀ S, IsMinterm Xe f S ↔ IsMinterm X f S := fun S =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.trans hXe_sub, h2, h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨fun a ha => (hmem a).mpr ⟨h1 ha, ⟨S, ⟨h1, h2, h3⟩, ha⟩⟩, h2, h3⟩⟩
  have hindep : ∀ Y, Y ⊆ X → f (Y ∩ Xe) = f Y := by
    intro Y hY
    cases h : f Y with
    | false =>
        cases h' : f (Y ∩ Xe) with
        | false => rfl
        | true => have := hm _ _ Finset.inter_subset_left hY h'; rw [h] at this; cases this
    | true =>
        obtain ⟨S, hS, hSY⟩ := exists_minterm_subset hY h
        exact hm S (Y ∩ Xe) (Finset.subset_inter hSY ((hmin_eq S).mpr hS).1)
          (Finset.inter_subset_left.trans hY) hS.2.1
  have hmax_eq : ∀ T, IsMaxterm Xe f T ↔ IsMaxterm X f T := by
    intro T
    have hsd : ∀ A, A ⊆ Xe → Xe \ A = (X \ A) ∩ Xe := by
      intro A _; ext a; simp only [Finset.mem_sdiff, Finset.mem_inter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hXe_sub h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    constructor
    · rintro ⟨hT, h0, hmin⟩
      refine ⟨hT.trans hXe_sub, ?_, fun T' hss => ?_⟩
      · rw [← hindep _ Finset.sdiff_subset, ← hsd T hT]; exact h0
      · rw [← hindep _ Finset.sdiff_subset, ← hsd T' (hss.subset.trans hT)]; exact hmin T' hss
    · rintro ⟨hT, h0, hmin⟩
      have hTXe : T ⊆ Xe := fun a ha => (hmem a).mpr
        ⟨hT ha, (isEssentialVar_iff_exists_maxterm hm a).mpr ⟨T, ⟨hT, h0, hmin⟩, ha⟩⟩
      refine ⟨hTXe, ?_, fun T' hss => ?_⟩
      · rw [hsd T hTXe, hindep _ Finset.sdiff_subset]; exact h0
      · rw [hsd T' (hss.subset.trans hTXe), hindep _ Finset.sdiff_subset]; exact hmin T' hss
  refine ⟨Xe, hXe_sub, hmem, hindep, hmin_eq, hmax_eq,
    fun Y₁ Y₂ h12 h2 => hm Y₁ Y₂ h12 (h2.trans hXe_sub),
    fun S T hS hT => hg S T ((hmin_eq S).mp hS) ((hmax_eq T).mp hT),
    fun a ha => by
      obtain ⟨S, hS, haS⟩ := ((hmem a).mp ha).2
      exact ⟨S, (hmin_eq S).mpr hS, haS⟩⟩

/-- Under `GurvichProp`, if every variable in `X` is essential, then `FnAndEdge X f` is `P_4`-free! -/
theorem gurvich_fnAndEdge_P4_free {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) (hg : GurvichProp X f)
    (hess : ∀ x ∈ X, IsEssentialVar X f x) :
    IsP4Free X (FnAndEdge X f) := by
  induction hn : X.card using Nat.strong_induction_on generalizing X f with
  | _ n ih =>
      subst hn
      intro w hw x hx y hy z hz hwy hwz hxz hwx hxy hyz
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨hnwy, hnwz, hnxz⟩
      have hwx_ne : w ≠ x := hwx.1
      have hxy_ne : x ≠ y := hxy.1
      have hyz_ne : y ≠ z := hyz.1
      have hPsub : ({w, x, y, z} : Finset Nat) ⊆ X := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      by_cases h4 : X = {w, x, y, z}
      · -- Base case X = {w, x, y, z}: {x, y} hits every minterm, giving a maxterm T ⊆ {x, y}
        have hfx : f (X \ {x, y}) = false := by
          by_contra hf1
          obtain ⟨S, hS, hSsub⟩ := exists_minterm_subset Finset.sdiff_subset
            (Bool.eq_true_of_not_eq_false hf1)
          have hSwz : S ⊆ {w, z} := by
            intro u hu
            have h1 := Finset.mem_sdiff.mp (hSsub hu)
            have h2 := h1.1
            rw [h4] at h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
            rcases h2 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (h1.2 (Finset.mem_insert_self _ _)).elim
            · exact (h1.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
            · exact Or.inr rfl
          have hSne : S.Nonempty := by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
            obtain ⟨T, hT, _⟩ := (isEssentialVar_iff_exists_maxterm hm w).mp (hess w hw)
            have h := hg ∅ T hS hT; simp at h
          -- S cannot contain both w and z (since ¬ FnAndEdge w z)
          have hnot_both : ¬ (w ∈ S ∧ z ∈ S) := fun ⟨hwS, hzS⟩ => hnwz ⟨hwz, S, hS, hwS, hzS⟩
          -- So S = {w} or S = {z}, contradicting S ⊊ Swx (minterm containing w, x) or Syz!
          obtain ⟨u, huS⟩ := hSne
          rcases Finset.mem_insert.mp (hSwz huS) with hwu | hzu
          · subst u
            have hSeq : S = {w} := Finset.Subset.antisymm (fun a ha => by
              rcases Finset.mem_insert.mp (hSwz ha) with rfl | haz
              · exact Finset.mem_singleton_self _
              · exact (hnot_both ⟨huS, (Finset.mem_singleton.mp haz) ▸ ha⟩).elim)
              (Finset.singleton_subset_iff.mpr huS)
            obtain ⟨_, Swx, hSwx, hwSwx, hxSwx⟩ := hwx
            have hss : S ⊂ Swx := Finset.ssubset_iff_subset_ne.mpr
              ⟨hSeq ▸ Finset.singleton_subset_iff.mpr hwSwx, fun heq =>
                hwx_ne.symm (Finset.mem_singleton.mp (hSeq ▸ heq ▸ hxSwx))⟩
            have hf := hSwx.2.2 S hss
            rw [hS.2.1] at hf; cases hf
          · have rfl_u : u = z := Finset.mem_singleton.mp hzu
            subst u
            have hSeq : S = {z} := Finset.Subset.antisymm (fun a ha => by
              rcases Finset.mem_insert.mp (hSwz ha) with rfl | haz
              · exact (hnot_both ⟨ha, huS⟩).elim
              · exact haz)
              (Finset.singleton_subset_iff.mpr huS)
            obtain ⟨_, Syz, hSyz, hySyz, hzSyz⟩ := hyz
            have hss : S ⊂ Syz := Finset.ssubset_iff_subset_ne.mpr
              ⟨hSeq ▸ Finset.singleton_subset_iff.mpr hzSyz, fun heq =>
                hyz_ne (Finset.mem_singleton.mp (hSeq ▸ heq ▸ hySyz))⟩
            have hf := hSyz.2.2 S hss
            rw [hS.2.1] at hf; cases hf
        obtain ⟨T, hT, hTxy⟩ := exists_maxterm_subset
          (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) hfx
        obtain ⟨_, Swx, hSwx, hwSwx, hxSwx⟩ := hwx
        obtain ⟨_, Syz, hSyz, hySyz, hzSyz⟩ := hyz
        have hxT : x ∈ T := by
          obtain ⟨a, ha⟩ := minterm_inter_maxterm_nonempty hm hSwx hT
          have haT := (Finset.mem_inter.mp ha).2
          rcases Finset.mem_insert.mp (hTxy haT) with rfl | hay
          · exact haT
          · exfalso
            have rfl_a : a = y := Finset.mem_singleton.mp hay
            exact hnwy ⟨hwy, Swx, hSwx, hwSwx, rfl_a ▸ (Finset.mem_inter.mp ha).1⟩
        have hyT : y ∈ T := by
          obtain ⟨a, ha⟩ := minterm_inter_maxterm_nonempty hm hSyz hT
          have haT := (Finset.mem_inter.mp ha).2
          rcases Finset.mem_insert.mp (hTxy haT) with rfl | hay
          · exact (hnxz ⟨hxz, Syz, hSyz, (Finset.mem_inter.mp ha).1, hzSyz⟩).elim
          · exact (Finset.mem_singleton.mp hay) ▸ haT
        exact fnAndEdge_disjoint_fnOrEdge hg hxy ⟨hxy_ne, T, hT, hxT, hyT⟩
      · -- Inductive step: ∃ u ∈ X \ {w, x, y, z}. Either all 4 remain essential in f|_{u=0}
        -- or all 4 remain essential in f|_{u=1}!
        have hss : ({w, x, y, z} : Finset Nat) ⊂ X :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hPsub, fun heq => h4 heq.symm⟩
        obtain ⟨u, huX, huP⟩ := Finset.exists_of_ssubset hss
        have huw : u ≠ w := fun h => huP (by simp [h])
        have hux : u ≠ x := fun h => huP (by simp [h])
        have huy : u ≠ y := fun h => huP (by simp [h])
        have huz : u ≠ z := fun h => huP (by simp [h])
        have h_sym_and : ∀ a b, FnAndEdge X f a b → FnAndEdge X f b a :=
          fun _ _ ⟨h1, S, hS, h2, h3⟩ => ⟨h1.symm, S, hS, h3, h2⟩
        have h_sym_or : ∀ a b, FnOrEdge X f a b → FnOrEdge X f b a :=
          fun _ _ ⟨h1, T, hT, h2, h3⟩ => ⟨h1.symm, T, hT, h3, h2⟩
        -- Helper: if `a ∈ P` becomes inessential in `f|_{u=0}`, then `u` is in EVERY minterm containing `a`!
        have h_dom_min : ∀ a ∈ ({w, x, y, z} : Finset Nat),
            ¬ IsEssentialVar (X.erase u) (restrictZero f) a →
            ∀ b ∈ ({w, x, y, z} : Finset Nat), (b = a ∨ FnAndEdge X f a b) → FnAndEdge X f u b := by
          intro a haP hness b hbP hab
          have hbu : u ≠ b := fun h => huP (h ▸ hbP)
          rcases hab with hba | ⟨_, S, hS, haS, hbS⟩
          · subst b
            obtain ⟨S, hS, haS⟩ := hess a (hPsub haP)
            have huS : u ∈ S := by
              by_contra huS
              exact hness ⟨S, (isMinterm_restrictZero_iff u S).mpr ⟨hS, huS⟩, haS⟩
            exact ⟨hbu, S, hS, huS, haS⟩
          · have huS : u ∈ S := by
              by_contra huS
              exact hness ⟨S, (isMinterm_restrictZero_iff u S).mpr ⟨hS, huS⟩, haS⟩
            exact ⟨hbu, S, hS, huS, hbS⟩
        -- Helper: if `a ∈ P` becomes inessential in `f|_{u=1}`, then `u` is in EVERY maxterm containing `a`!
        have h_dom_max : ∀ a ∈ ({w, x, y, z} : Finset Nat),
            ¬ IsEssentialVar (X.erase u) (restrictOne u f) a →
            ∀ b ∈ ({w, x, y, z} : Finset Nat), (b = a ∨ FnOrEdge X f a b) → FnOrEdge X f u b := by
          intro a haP hness b hbP hab
          have hbu : u ≠ b := fun h => huP (h ▸ hbP)
          have hness' : ¬ ∃ T, IsMaxterm (X.erase u) (restrictOne u f) T ∧ a ∈ T := by
            rw [← isEssentialVar_iff_exists_maxterm (isMonotoneOn_restrictOne hm huX)]; exact hness
          rcases hab with hba | ⟨_, T, hT, haT, hbT⟩
          · subst b
            obtain ⟨T, hT, haT⟩ := (isEssentialVar_iff_exists_maxterm hm a).mp (hess a (hPsub haP))
            have huT : u ∈ T := by
              by_contra huT
              exact hness' ⟨T, (isMaxterm_restrictOne_iff huX T).mpr ⟨hT, huT⟩, haT⟩
            exact ⟨hbu, T, hT, huT, haT⟩
          · have huT : u ∈ T := by
              by_contra huT
              exact hness' ⟨T, (isMaxterm_restrictOne_iff huX T).mpr ⟨hT, huT⟩, haT⟩
            exact ⟨hbu, T, hT, huT, hbT⟩
        have howy : FnOrEdge X f w y :=
          (gurvich_pair_dichotomy hm hg hwy (hess w hw) (hess y hy)).resolve_left hnwy
        have howz : FnOrEdge X f w z :=
          (gurvich_pair_dichotomy hm hg hwz (hess w hw) (hess z hz)).resolve_left hnwz
        have hoxz : FnOrEdge X f x z :=
          (gurvich_pair_dichotomy hm hg hxz (hess x hx) (hess z hz)).resolve_left hnxz
        -- Check that at least one of f|_{u=0} or f|_{u=1} keeps all 4 of {w, x, y, z} essential!
        have h_one_keeps : (∀ a ∈ ({w, x, y, z} : Finset Nat), IsEssentialVar (X.erase u) (restrictZero f) a) ∨
            (∀ a ∈ ({w, x, y, z} : Finset Nat), IsEssentialVar (X.erase u) (restrictOne u f) a) := by
          by_contra hboth
          push Not at hboth
          obtain ⟨⟨a, haP, ha0⟩, ⟨b, hbP, hb1⟩⟩ := hboth
          have hwP : w ∈ ({w, x, y, z} : Finset Nat) := by simp
          have hxP : x ∈ ({w, x, y, z} : Finset Nat) := by simp
          have hyP : y ∈ ({w, x, y, z} : Finset Nat) := by simp
          have hzP : z ∈ ({w, x, y, z} : Finset Nat) := by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at haP hbP
          rcases haP with ha_eq | ha_eq | ha_eq | ha_eq <;>
            rcases hbP with hb_eq | hb_eq | hb_eq | hb_eq <;> (subst a; subst b)
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min w hwP ha0 w hwP (Or.inl rfl))
              (h_dom_max w hwP hb1 w hwP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min w hwP ha0 x hxP (Or.inr hwx))
              (h_dom_max x hxP hb1 x hxP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min w hwP ha0 w hwP (Or.inl rfl))
              (h_dom_max y hyP hb1 w hwP (Or.inr (h_sym_or _ _ howy)))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min w hwP ha0 w hwP (Or.inl rfl))
              (h_dom_max z hzP hb1 w hwP (Or.inr (h_sym_or _ _ howz)))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min x hxP ha0 w hwP (Or.inr (h_sym_and _ _ hwx)))
              (h_dom_max w hwP hb1 w hwP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min x hxP ha0 x hxP (Or.inl rfl))
              (h_dom_max x hxP hb1 x hxP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min x hxP ha0 y hyP (Or.inr hxy))
              (h_dom_max y hyP hb1 y hyP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min x hxP ha0 x hxP (Or.inl rfl))
              (h_dom_max z hzP hb1 x hxP (Or.inr (h_sym_or _ _ hoxz)))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min y hyP ha0 y hyP (Or.inl rfl))
              (h_dom_max w hwP hb1 y hyP (Or.inr howy))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min y hyP ha0 x hxP (Or.inr (h_sym_and _ _ hxy)))
              (h_dom_max x hxP hb1 x hxP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min y hyP ha0 y hyP (Or.inl rfl))
              (h_dom_max y hyP hb1 y hyP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min y hyP ha0 z hzP (Or.inr hyz))
              (h_dom_max z hzP hb1 z hzP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min z hzP ha0 z hzP (Or.inl rfl))
              (h_dom_max w hwP hb1 z hzP (Or.inr howz))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min z hzP ha0 z hzP (Or.inl rfl))
              (h_dom_max x hxP hb1 z hzP (Or.inr hoxz))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min z hzP ha0 y hyP (Or.inr (h_sym_and _ _ hyz)))
              (h_dom_max y hyP hb1 y hyP (Or.inl rfl))
          · exact fnAndEdge_disjoint_fnOrEdge hg (h_dom_min z hzP ha0 z hzP (Or.inl rfl))
              (h_dom_max z hzP hb1 z hzP (Or.inl rfl))
        -- Restrict to the essential subset of whichever restriction kept {w, x, y, z} essential!
        have hlt_erase : (X.erase u).card < X.card := Finset.card_erase_lt_of_mem huX
        have hwP : w ∈ ({w, x, y, z} : Finset Nat) := by simp
        have hxP : x ∈ ({w, x, y, z} : Finset Nat) := by simp
        have hyP : y ∈ ({w, x, y, z} : Finset Nat) := by simp
        have hzP : z ∈ ({w, x, y, z} : Finset Nat) := by simp
        rcases h_one_keeps with hkeep0 | hkeep1
        · let g := restrictZero f
          obtain ⟨Xg, hXg_sub, hmemXg_iff, _, hmin_eq, hmax_eq, hmg', hgg', hess'⟩ :=
            essential_subset_props (isMonotoneOn_restrictZero hm u) (gurvichProp_restrictZero hm hg huX)
          have hP4g := ih Xg.card (Nat.lt_of_le_of_lt (Finset.card_le_card hXg_sub) hlt_erase) hmg' hgg' hess' rfl
          have hmemXg : ∀ a ∈ ({w, x, y, z} : Finset Nat), a ∈ Xg := fun a haP =>
            (hmemXg_iff a).mpr ⟨Finset.mem_erase.mpr ⟨fun h => huP (h ▸ haP), hPsub haP⟩, hkeep0 a haP⟩
          have h_and_to_g : ∀ a ∈ ({w, x, y, z} : Finset Nat), ∀ b ∈ ({w, x, y, z} : Finset Nat),
              FnAndEdge X f a b → FnAndEdge Xg g a b := by
            intro a haP b hbP hab
            rcases gurvich_pair_dichotomy hmg' hgg' hab.1 (hess' a (hmemXg a haP))
                (hess' b (hmemXg b hbP)) with h1 | h2
            · exact h1
            · exfalso
              obtain ⟨_, T', hT', haT', hbT'⟩ := h2
              obtain ⟨T, hTf, rfl⟩ := isMaxterm_restrictZero_of_mono hm huX ((hmax_eq T').mp hT')
              exact fnAndEdge_disjoint_fnOrEdge hg hab
                ⟨hab.1, T, hTf, (Finset.mem_erase.mp haT').2, (Finset.mem_erase.mp hbT').2⟩
          have h_g_to_f : ∀ a b, FnAndEdge Xg g a b → FnAndEdge X f a b := by
            rintro a b ⟨hne, S, hS, haS, hbS⟩
            exact ⟨hne, S, ((isMinterm_restrictZero_iff u S).mp ((hmin_eq S).mp hS)).1, haS, hbS⟩
          rcases hP4g w (hmemXg w hwP) x (hmemXg x hxP) y (hmemXg y hyP) z (hmemXg z hzP)
            hwy hwz hxz (h_and_to_g w hwP x hxP hwx) (h_and_to_g x hxP y hyP hxy)
            (h_and_to_g y hyP z hzP hyz) with h1 | h2 | h3
          · exact hnwy (h_g_to_f _ _ h1)
          · exact hnwz (h_g_to_f _ _ h2)
          · exact hnxz (h_g_to_f _ _ h3)
        · let g := restrictOne u f
          obtain ⟨Xg, hXg_sub, hmemXg_iff, _, hmin_eq, hmax_eq, hmg', hgg', hess'⟩ :=
            essential_subset_props (isMonotoneOn_restrictOne hm huX) (gurvichProp_restrictOne hm hg huX)
          have hP4g := ih Xg.card (Nat.lt_of_le_of_lt (Finset.card_le_card hXg_sub) hlt_erase) hmg' hgg' hess' rfl
          have hmemXg : ∀ a ∈ ({w, x, y, z} : Finset Nat), a ∈ Xg := fun a haP =>
            (hmemXg_iff a).mpr ⟨Finset.mem_erase.mpr ⟨fun h => huP (h ▸ haP), hPsub haP⟩, hkeep1 a haP⟩
          have h_and_to_g : ∀ a ∈ ({w, x, y, z} : Finset Nat), ∀ b ∈ ({w, x, y, z} : Finset Nat),
              FnAndEdge X f a b → FnAndEdge Xg g a b := by
            intro a haP b hbP hab
            rcases gurvich_pair_dichotomy hmg' hgg' hab.1 (hess' a (hmemXg a haP))
                (hess' b (hmemXg b hbP)) with h1 | h2
            · exact h1
            · exfalso
              obtain ⟨_, T, hT, haT, hbT⟩ := h2
              exact fnAndEdge_disjoint_fnOrEdge hg hab
                ⟨hab.1, T, ((isMaxterm_restrictOne_iff huX T).mp ((hmax_eq T).mp hT)).1, haT, hbT⟩
          have h_g_to_f : ∀ a b, FnAndEdge Xg g a b → FnAndEdge X f a b := by
            rintro a b ⟨hne, S', hS', haS', hbS'⟩
            obtain ⟨S, hSf, rfl⟩ := isMinterm_restrictOne_of_mono hm huX ((hmin_eq S').mp hS')
            exact ⟨hne, S, hSf, (Finset.mem_erase.mp haS').2, (Finset.mem_erase.mp hbS').2⟩
          rcases hP4g w (hmemXg w hwP) x (hmemXg x hxP) y (hmemXg y hyP) z (hmemXg z hzP)
            hwy hwz hxz (h_and_to_g w hwP x hxP hwx) (h_and_to_g x hxP y hyP hxy)
            (h_and_to_g y hyP z hzP hyz) with h1 | h2 | h3
          · exact hnwy (h_g_to_f _ _ h1)
          · exact hnwz (h_g_to_f _ _ h2)
          · exact hnxz (h_g_to_f _ _ h3)

/-- **DS16 Theorem 4.10 (Gurvich 1977, full both directions, self-contained):** A monotone Boolean
function `f` on a finite variable set `X` is read-once if and only if every minterm `S` and every
maxterm `T` satisfy `|S ∩ T| = 1`. -/
theorem ds16_thm4_10 {X : Finset Nat} {f : Finset Nat → Bool}
    (hm : IsMonotoneOn X f) :
    IsReadOnceOn X f ↔ GurvichProp X f := by
  constructor
  · rintro (hf0 | hf1 | ⟨t, htL, htX, hteval⟩)
    · intro S _ hS; have h1 := hS.2.1; rw [hf0 S hS.1] at h1; cases h1
    · intro _ T _ hT; have h1 := hT.2.1; rw [hf1 (X \ T) Finset.sdiff_subset] at h1; cases h1
    · intro S T hS hT
      have hSt : IsMinterm t.vars t.evalSet S := by
        have hSsub : S ⊆ t.vars := by
          by_contra hns
          have hss : S ∩ t.vars ⊂ S :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
              hns (heq ▸ Finset.inter_subset_right)⟩
          have hf := hS.2.2 (S ∩ t.vars) hss
          rw [← hteval _ (hss.subset.trans hS.1), LTerm.evalSet_inter_vars, hteval S hS.1] at hf
          rw [hS.2.1] at hf; cases hf
        exact ⟨hSsub, by rw [hteval S hS.1]; exact hS.2.1, fun S' hss => by
          rw [hteval S' (hss.subset.trans hS.1)]; exact hS.2.2 S' hss⟩
      have hTt : IsMaxterm t.vars t.evalSet T := by
        have hsdiff_eq : ∀ A, A ⊆ t.vars → t.evalSet (t.vars \ A) = t.evalSet (X \ A) := by
          intro A _
          rw [← LTerm.evalSet_inter_vars t (X \ A)]
          congr 1; ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨fun ⟨hvt, hvA⟩ => ⟨⟨htX hvt, hvA⟩, hvt⟩, fun ⟨⟨_, hvA⟩, hvt⟩ => ⟨hvt, hvA⟩⟩
        have hTsub : T ⊆ t.vars := by
          by_contra hns
          have hss : T ∩ t.vars ⊂ T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
              hns (heq ▸ Finset.inter_subset_right)⟩
          have ht1 := hT.2.2 (T ∩ t.vars) hss
          rw [← hteval _ Finset.sdiff_subset, ← hsdiff_eq _ Finset.inter_subset_right] at ht1
          have hsd : t.vars \ (T ∩ t.vars) = t.vars \ T := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          have hsd2 : (X \ T) ∩ t.vars = t.vars \ T := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨htX h1, h2⟩, h1⟩⟩
          rw [hsd, ← hsd2, LTerm.evalSet_inter_vars, hteval _ Finset.sdiff_subset, hT.2.1] at ht1
          cases ht1
        exact ⟨hTsub, by rw [hsdiff_eq T hTsub, hteval _ Finset.sdiff_subset]; exact hT.2.1,
          fun T' hss => by
            rw [hsdiff_eq T' (hss.subset.trans hTsub), hteval _ Finset.sdiff_subset]
            exact hT.2.2 T' hss⟩
      have hScl := ((ds16_thm4_6_minterm htL S).mp hSt).1
      have hTcl := ((ds16_thm4_6_maxterm htL T).mp hTt).1
      obtain ⟨x, hx⟩ := minterm_inter_maxterm_nonempty hm hS hT
      have hST_eq : S ∩ T = {x} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          by_contra hne
          have hand := hScl.2 y (Finset.mem_inter.mp hy).1 x (Finset.mem_inter.mp hx).1 hne
          have hor := hTcl.2 y (Finset.mem_inter.mp hy).2 x (Finset.mem_inter.mp hx).2 hne
          exact (LTerm.orEdge_iff_not_andEdge htL (hScl.1 (Finset.mem_inter.mp hy).1)
            (hScl.1 (Finset.mem_inter.mp hx).1) hne).mp hor hand
        · rintro rfl; exact hx
      rw [hST_eq, Finset.card_singleton]
  · intro hg
    classical
    -- Reduce to the essential variable subset `Xe ⊆ X`
    by_cases hf0 : f X = false
    · left; intro Y hY
      cases h : f Y with
      | false => rfl
      | true => have := hm Y X hY (Finset.Subset.refl _) h; rw [hf0] at this; cases this
    · by_cases hf1 : f ∅ = true
      · right; left; intro Y hY
        exact hm ∅ Y (Finset.empty_subset Y) hY hf1
      · right; right
        have hfXt : f X = true := Bool.eq_true_of_not_eq_false hf0
        have hf0f : f ∅ = false := Bool.eq_false_of_not_eq_true hf1
        obtain ⟨Xe, hXe_sub, hmemXe, h_indep, _, _, hmXe, hgXe, hessXe⟩ :=
          essential_subset_props hm hg
        have hXe_ne : Xe.Nonempty := by
          obtain ⟨S, hS, _⟩ := exists_minterm_subset (Finset.Subset.refl X) hfXt
          have hSne : S.Nonempty := by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
            have h1 := hS.2.1; rw [hf0f] at h1; cases h1
          obtain ⟨a, haS⟩ := hSne
          exact ⟨a, (hmemXe a).mpr ⟨hS.1 haS, ⟨S, hS, haS⟩⟩⟩
        suffices hmain : ∀ (n : Nat) (U : Finset Nat) (g : Finset Nat → Bool),
            U.card = n → U.Nonempty → IsMonotoneOn U g → GurvichProp U g →
            (∀ a ∈ U, IsEssentialVar U g a) →
            ∃ t : LTerm, t.IsLinear ∧ t.vars = U ∧ ∀ Y, Y ⊆ U → t.evalSet Y = g Y by
          obtain ⟨t, htL, htv, hte⟩ := hmain Xe.card Xe f rfl hXe_ne hmXe hgXe hessXe
          refine ⟨t, htL, htv ▸ hXe_sub, fun Y hY => ?_⟩
          rw [← LTerm.evalSet_inter_vars, htv, hte (Y ∩ Xe) Finset.inter_subset_right, h_indep Y hY]
        -- Prove `hmain` by strong induction on `n = U.card` using `gurvich_fnAndEdge_P4_free` + `seinsche_split`!
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
            intro U g hcard hUne hmg hgg hess
            by_cases h1 : U.card = 1
            · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
              obtain ⟨S, hS, hvS⟩ := hess v (Finset.mem_singleton_self v)
              have hSeq : S = {v} := Finset.Subset.antisymm hS.1 (Finset.singleton_subset_iff.mpr hvS)
              have hg1 : g {v} = true := hSeq ▸ hS.2.1
              have hg0 : g ∅ = false := hS.2.2 ∅ (hSeq ▸ Finset.empty_ssubset.mpr (Finset.singleton_nonempty v))
              refine ⟨.var v, trivial, rfl, fun Y hY => ?_⟩
              rcases Finset.subset_singleton_iff.mp hY with rfl | rfl
              · simp [hg0]
              · simp [hg1]
            · have hge2 : 2 ≤ U.card := by have := Finset.card_pos.mpr hUne; omega
              have hsym : ∀ a ∈ U, ∀ b ∈ U, FnAndEdge U g a b → FnAndEdge U g b a :=
                fun _ _ _ _ ⟨h1, S, hS, h2, h3⟩ => ⟨h1.symm, S, hS, h3, h2⟩
              have hirr : ∀ a ∈ U, ¬ FnAndEdge U g a a := fun _ _ h => h.1 rfl
              have hp4 : IsP4Free U (FnAndEdge U g) := gurvich_fnAndEdge_P4_free hmg hgg hess
              rcases seinsche_split hsym hirr hp4 hge2 with
                ⟨A, B, hAne, hBne, hdisj, hAB, hno⟩ | ⟨A, B, hAne, hBne, hdisj, hAB, hall⟩
              · -- Disconnected in FnAndEdge => every minterm lies inside A or inside B => g = g|_A ∨ g|_B!
                have hAsub : A ⊆ U := hAB ▸ Finset.subset_union_left
                have hBsub : B ⊆ U := hAB ▸ Finset.subset_union_right
                have hcardAB : A.card + B.card = U.card := by
                  rw [← Finset.card_union_of_disjoint hdisj, hAB]
                have hmin_split : ∀ S, IsMinterm U g S → S ⊆ A ∨ S ⊆ B := by
                  intro S hS
                  by_contra hnb
                  push Not at hnb
                  obtain ⟨a, haS, haNB⟩ := Finset.not_subset.mp hnb.2
                  obtain ⟨b, hbS, hbNA⟩ := Finset.not_subset.mp hnb.1
                  have haA : a ∈ A := (Finset.mem_union.mp (hAB.symm ▸ hS.1 haS)).resolve_right haNB
                  have hbB : b ∈ B := (Finset.mem_union.mp (hAB.symm ▸ hS.1 hbS)).resolve_left hbNA
                  have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj haA (heq ▸ hbB)
                  exact hno a haA b hbB ⟨hab, S, hS, haS, hbS⟩
                have hg_or : ∀ Y, Y ⊆ U → g Y = (g (Y ∩ A) || g (Y ∩ B)) := by
                  intro Y hY
                  cases h : g Y with
                  | false =>
                      have hfa : ∀ R, g (Y ∩ R) = false := fun R => Bool.eq_false_iff.mpr fun h' => by
                        have := hmg _ _ Finset.inter_subset_left hY h'; rw [h] at this; cases this
                      simp [hfa A, hfa B]
                  | true =>
                      obtain ⟨S, hS, hSY⟩ := exists_minterm_subset hY h
                      rcases hmin_split S hS with hSA | hSB
                      · simp [hmg S (Y ∩ A) (Finset.subset_inter hSY hSA)
                          (Finset.inter_subset_left.trans hY) hS.2.1]
                      · simp [hmg S (Y ∩ B) (Finset.subset_inter hSY hSB)
                          (Finset.inter_subset_left.trans hY) hS.2.1]
                -- Helper to lift GurvichProp & essentiality to g on A (resp. B)
                have h_sub_or : ∀ (P Q : Finset Nat), P.Nonempty → Q.Nonempty → Disjoint P Q →
                    P ∪ Q = U → (∀ S, IsMinterm U g S → S ⊆ P ∨ S ⊆ Q) →
                    (∀ Y, Y ⊆ U → g Y = (g (Y ∩ P) || g (Y ∩ Q))) →
                    IsMonotoneOn P g ∧ GurvichProp P g ∧ (∀ a ∈ P, IsEssentialVar P g a) := by
                  intro P Q _ hQne hdPQ hPQU hmsplit horPQ
                  have hPsub : P ⊆ U := hPQU ▸ Finset.subset_union_left
                  have hQsub : Q ⊆ U := hPQU ▸ Finset.subset_union_right
                  have hmP : IsMonotoneOn P g := fun Y₁ Y₂ h12 h2 => hmg Y₁ Y₂ h12 (h2.trans hPsub)
                  have hminP : ∀ S, IsMinterm P g S ↔ IsMinterm U g S ∧ S ⊆ P := fun S =>
                    ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1.trans hPsub, h2, h3⟩, h1⟩,
                     fun ⟨⟨_, h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
                  have hmaxP_ext : ∀ T, IsMaxterm P g T → ∃ T', IsMaxterm U g T' ∧ T' ∩ P = T := by
                    intro T hT
                    -- Take any maxterm T_Q of g on Q (since g ∅ = false -> wait, g Q might be true)
                    -- Even simpler: g(P \ T) = false, and (P \ T) ⊆ U, so U \ (T ∪ Q) = P \ T!
                    have hsd : U \ (T ∪ Q) = P \ T := by
                      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                      rw [← hPQU, Finset.mem_union]
                      constructor
                      · rintro ⟨hxP | hxQ, hnot⟩
                        · exact ⟨hxP, fun hxT => hnot (Or.inl hxT)⟩
                        · exact (hnot (Or.inr hxQ)).elim
                      · rintro ⟨hxP, hxT⟩
                        exact ⟨Or.inl hxP, fun h => h.elim hxT (Finset.disjoint_left.mp hdPQ hxP)⟩
                    obtain ⟨T', hT'max, hT'sub⟩ := exists_maxterm_subset
                      (Finset.union_subset (hT.1.trans hPsub) hQsub) (by rw [hsd]; exact hT.2.1)
                    have hsub1 : T' ∩ P ⊆ T := fun x hx => by
                      have hxP := (Finset.mem_inter.mp hx).2
                      exact (Finset.mem_union.mp (hT'sub (Finset.mem_inter.mp hx).1)).resolve_right
                        (Finset.disjoint_left.mp hdPQ hxP)
                    refine ⟨T', hT'max, Finset.Subset.antisymm hsub1 ?_⟩
                    by_contra hns
                    have hss : T' ∩ P ⊂ T :=
                      Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq => hns (heq ▸ Finset.Subset.refl _)⟩
                    have ht1 := hT.2.2 (T' ∩ P) hss
                    have hsub2 : P \ (T' ∩ P) ⊆ U \ T' := fun x hx => by
                      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
                      exact ⟨hPsub hx.1, fun hxT' => hx.2 ⟨hxT', hx.1⟩⟩
                    have h1 := hmg _ _ hsub2 Finset.sdiff_subset ht1
                    rw [hT'max.2.1] at h1; cases h1
                  refine ⟨hmP, fun S T hS hT => ?_, fun a haP => ?_⟩
                  · obtain ⟨hSU, hSP⟩ := (hminP S).mp hS
                    obtain ⟨T', hT'U, hT'P⟩ := hmaxP_ext T hT
                    have heq : S ∩ T = S ∩ T' := by
                      rw [← hT'P]; ext x; simp only [Finset.mem_inter]
                      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hSP h1⟩⟩
                    rw [heq]; exact hgg S T' hSU hT'U
                  · obtain ⟨S, hSU, haS⟩ := hess a (hPsub haP)
                    have hSP : S ⊆ P := (hmsplit S hSU).resolve_right fun hSQ =>
                      Finset.disjoint_left.mp hdPQ haP (hSQ haS)
                    exact ⟨S, (hminP S).mpr ⟨hSU, hSP⟩, haS⟩
                have ⟨hmA, hgA, heA⟩ := h_sub_or A B hAne hBne hdisj hAB hmin_split hg_or
                have ⟨hmB, hgB, heB⟩ := h_sub_or B A hBne hAne hdisj.symm (Finset.union_comm A B ▸ hAB)
                  (fun S hS => (hmin_split S hS).symm) (fun Y hY => by rw [hg_or Y hY, Bool.or_comm])
                obtain ⟨tA, htAL, htAv, htAe⟩ := ih A.card (by have := Finset.card_pos.mpr hBne; omega)
                  A g rfl hAne hmA hgA heA
                obtain ⟨tB, htBL, htBv, htBe⟩ := ih B.card (by have := Finset.card_pos.mpr hAne; omega)
                  B g rfl hBne hmB hgB heB
                refine ⟨.or tA tB, ⟨htAL, htBL, by rw [htAv, htBv]; exact hdisj⟩,
                  by simp [LTerm.vars, htAv, htBv, hAB], fun Y hY => ?_⟩
                rw [LTerm.evalSet_or, ← LTerm.evalSet_inter_vars tA Y, ← LTerm.evalSet_inter_vars tB Y,
                    htAv, htBv, htAe _ Finset.inter_subset_right, htBe _ Finset.inter_subset_right,
                    hg_or Y hY]
              · -- Complete join in FnAndEdge => disconnected in FnOrEdge => every maxterm in A or B => g = g|_A ∧ g|_B!
                have hAsub : A ⊆ U := hAB ▸ Finset.subset_union_left
                have hBsub : B ⊆ U := hAB ▸ Finset.subset_union_right
                have hcardAB : A.card + B.card = U.card := by
                  rw [← Finset.card_union_of_disjoint hdisj, hAB]
                have hmax_split : ∀ T, IsMaxterm U g T → T ⊆ A ∨ T ⊆ B := by
                  intro T hT
                  by_contra hnb
                  push Not at hnb
                  obtain ⟨a, haT, haNB⟩ := Finset.not_subset.mp hnb.2
                  obtain ⟨b, hbT, hbNA⟩ := Finset.not_subset.mp hnb.1
                  have haA : a ∈ A := (Finset.mem_union.mp (hAB.symm ▸ hT.1 haT)).resolve_right haNB
                  have hbB : b ∈ B := (Finset.mem_union.mp (hAB.symm ▸ hT.1 hbT)).resolve_left hbNA
                  have hab : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj haA (heq ▸ hbB)
                  exact fnAndEdge_disjoint_fnOrEdge hgg (hall a haA b hbB) ⟨hab, T, hT, haT, hbT⟩
                have hg_and : ∀ Y, Y ⊆ U → g Y = (g (Y ∪ B) && g (Y ∪ A)) := by
                  intro Y hY
                  cases h : g Y with
                  | true =>
                      simp [hmg Y (Y ∪ B) Finset.subset_union_left (Finset.union_subset hY hBsub) h,
                        hmg Y (Y ∪ A) Finset.subset_union_left (Finset.union_subset hY hAsub) h]
                  | false =>
                      obtain ⟨T, hT, hdisjTY⟩ := exists_maxterm_disjoint hY h
                      have hfa : ∀ {P Q : Finset Nat}, Q ⊆ U → Disjoint P Q → T ⊆ P → g (Y ∪ Q) = false :=
                        fun {_ Q} hQu hdPQ hTP => Bool.eq_false_iff.mpr fun h' => by
                          have hsub : Y ∪ Q ⊆ U \ T := fun x hx =>
                            Finset.mem_sdiff.mpr ⟨Finset.union_subset hY hQu hx, fun hxT =>
                              (Finset.mem_union.mp hx).elim (Finset.disjoint_left.mp hdisjTY hxT)
                                (Finset.disjoint_left.mp hdPQ (hTP hxT))⟩
                          have := hmg _ _ hsub Finset.sdiff_subset h'; rw [hT.2.1] at this; cases this
                      rcases hmax_split T hT with hTA | hTB
                      · simp [hfa hBsub hdisj hTA]
                      · simp [hfa hAsub hdisj.symm hTB]
                -- Helper for gP(Y) := g(Y ∪ Q) on P
                have h_sub_and : ∀ (P Q : Finset Nat), P.Nonempty → Q.Nonempty → Disjoint P Q →
                    P ∪ Q = U → (∀ T, IsMaxterm U g T → T ⊆ P ∨ T ⊆ Q) →
                    IsMonotoneOn P (fun Y => g (Y ∪ Q)) ∧
                    GurvichProp P (fun Y => g (Y ∪ Q)) ∧
                    (∀ a ∈ P, IsEssentialVar P (fun Y => g (Y ∪ Q)) a) := by
                  intro P Q _ _ hdPQ hPQU hTsplit
                  have hPsub : P ⊆ U := hPQU ▸ Finset.subset_union_left
                  have hQsub : Q ⊆ U := hPQU ▸ Finset.subset_union_right
                  let gP : Finset Nat → Bool := fun Y => g (Y ∪ Q)
                  have hmP : IsMonotoneOn P gP := fun Y₁ Y₂ h12 h2 =>
                    hmg (Y₁ ∪ Q) (Y₂ ∪ Q) (Finset.union_subset_union_left h12)
                      (Finset.union_subset (h2.trans hPsub) hQsub)
                  have hsdP : ∀ T, T ⊆ P → (P \ T) ∪ Q = U \ T := by
                    intro T hT; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
                    rw [← hPQU, Finset.mem_union]
                    constructor
                    · rintro (⟨h1, h2⟩ | hQ)
                      · exact ⟨Or.inl h1, h2⟩
                      · exact ⟨Or.inr hQ, fun hxT => Finset.disjoint_left.mp hdPQ (hT hxT) hQ⟩
                    · rintro ⟨hP | hQ, hxT⟩
                      · exact Or.inl ⟨hP, hxT⟩
                      · exact Or.inr hQ
                  have hmaxP : ∀ T, IsMaxterm P gP T ↔ IsMaxterm U g T ∧ T ⊆ P := by
                    intro T
                    constructor
                    · rintro ⟨hT, h0, hmin⟩
                      exact ⟨⟨hT.trans hPsub, by simpa [gP, hsdP T hT] using h0, fun T' hss => by
                        simpa [gP, hsdP T' (hss.subset.trans hT)] using hmin T' hss⟩, hT⟩
                    · rintro ⟨⟨_, h0, hmin⟩, hT⟩
                      exact ⟨hT, by simpa [gP, hsdP T hT] using h0, fun T' hss => by
                        simpa [gP, hsdP T' (hss.subset.trans hT)] using hmin T' hss⟩
                  have hminP_ext : ∀ S, IsMinterm P gP S → ∃ S', IsMinterm U g S' ∧ S' ∩ P = S := by
                    intro S hS
                    obtain ⟨S', hS'min, hS'sub⟩ := exists_minterm_subset
                      (Finset.union_subset (hS.1.trans hPsub) hQsub) hS.2.1
                    have hsub1 : S' ∩ P ⊆ S := fun x hx =>
                      (Finset.mem_union.mp (hS'sub (Finset.mem_inter.mp hx).1)).resolve_right
                        (Finset.disjoint_left.mp hdPQ (Finset.mem_inter.mp hx).2)
                    refine ⟨S', hS'min, Finset.Subset.antisymm hsub1 ?_⟩
                    by_contra hns
                    have hss : S' ∩ P ⊂ S :=
                      Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun heq => hns (heq ▸ Finset.Subset.refl _)⟩
                    have hf1 := hS.2.2 (S' ∩ P) hss
                    have hsub2 : S' ⊆ (S' ∩ P) ∪ Q := fun x hx => by
                      rcases Finset.mem_union.mp (hPQU.symm ▸ hS'min.1 hx) with hxP | hxQ
                      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxP⟩)
                      · exact Finset.mem_union_right _ hxQ
                    have h1 := hmg S' ((S' ∩ P) ∪ Q) hsub2
                      (Finset.union_subset (Finset.inter_subset_right.trans hPsub) hQsub) hS'min.2.1
                    dsimp only [gP] at hf1; rw [hf1] at h1; cases h1
                  refine ⟨hmP, fun S T hS hT => ?_, fun a haP => ?_⟩
                  · obtain ⟨hTU, hTP⟩ := (hmaxP T).mp hT
                    obtain ⟨S', hS'U, hS'P⟩ := hminP_ext S hS
                    have heq : S ∩ T = S' ∩ T := by
                      rw [← hS'P]; ext x; simp only [Finset.mem_inter]
                      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hTP h2⟩, h2⟩⟩
                    rw [heq]; exact hgg S' T hS'U hTU
                  · rw [isEssentialVar_iff_exists_maxterm hmP]
                    obtain ⟨T, hTU, haT⟩ := (isEssentialVar_iff_exists_maxterm hmg a).mp (hess a (hPsub haP))
                    have hTP : T ⊆ P := (hTsplit T hTU).resolve_right fun hTQ =>
                      Finset.disjoint_left.mp hdPQ haP (hTQ haT)
                    exact ⟨T, (hmaxP T).mpr ⟨hTU, hTP⟩, haT⟩
                have ⟨hmA, hgA, heA⟩ := h_sub_and A B hAne hBne hdisj hAB hmax_split
                have ⟨hmB, hgB, heB⟩ := h_sub_and B A hBne hAne hdisj.symm (Finset.union_comm A B ▸ hAB)
                  (fun T hT => (hmax_split T hT).symm)
                obtain ⟨tA, htAL, htAv, htAe⟩ := ih A.card (by have := Finset.card_pos.mpr hBne; omega)
                  A (fun Y => g (Y ∪ B)) rfl hAne hmA hgA heA
                obtain ⟨tB, htBL, htBv, htBe⟩ := ih B.card (by have := Finset.card_pos.mpr hAne; omega)
                  B (fun Y => g (Y ∪ A)) rfl hBne hmB hgB heB
                refine ⟨.and tA tB, ⟨htAL, htBL, by rw [htAv, htBv]; exact hdisj⟩,
                  by simp [LTerm.vars, htAv, htBv, hAB], fun Y hY => ?_⟩
                have hYAB : ∀ {P Q : Finset Nat}, P ∪ Q = U → (Y ∩ P) ∪ Q = Y ∪ Q := by
                  intro P Q hPQ; ext x; simp only [Finset.mem_union, Finset.mem_inter]
                  exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) Or.inr, fun h => h.elim
                    (fun hxY => (Finset.mem_union.mp (hPQ.symm ▸ hY hxY)).imp (fun hxP => ⟨hxY, hxP⟩) id)
                    Or.inr⟩
                rw [LTerm.evalSet_and, ← LTerm.evalSet_inter_vars tA Y, ← LTerm.evalSet_inter_vars tB Y,
                    htAv, htBv, htAe _ Finset.inter_subset_right, htBe _ Finset.inter_subset_right,
                    hYAB hAB, hYAB (Finset.union_comm A B ▸ hAB), hg_and Y hY]

/-! ## Section 5: Examples 3.2 & 4.11 (`[DS16-E2]` Threshold Repair + `MAJ_3` Refutation) -/

/-- Example 3.2 / Example 4.11 witness term `t = ((0 ∨ 1) ∧ 2) ∨ (3 ∧ 4)` (representing
`((v ∨ w) ∧ x) ∨ (y ∧ z)`). -/
def ds16Ex32Term : LTerm :=
  .or (.and (.or (.var 0) (.var 1)) (.var 2)) (.and (.var 3) (.var 4))

/-- Boolean threshold function `TH_k^X(Y) := decide (k ≤ (Y ∩ X).card)` (DS16 Example 4.11). -/
def thresholdFn (X : Finset Nat) (k : Nat) (Y : Finset Nat) : Bool :=
  decide (k ≤ (Y ∩ X).card)

/-- `thresholdFn X k` is monotone on `X`. -/
theorem thresholdFn_isMonotoneOn (X : Finset Nat) (k : Nat) :
    IsMonotoneOn X (thresholdFn X k) := by
  intro Y₁ Y₂ h12 _ h1
  simp only [thresholdFn, decide_eq_true_eq] at h1 ⊢
  exact Nat.le_trans h1 (Finset.card_le_card (Finset.inter_subset_inter_right h12))

/-- Exact minterms of `thresholdFn X k` (for `k ≤ |X|`): subsets `S ⊆ X` of cardinality `k`. -/
theorem thresholdFn_isMinterm_iff {X : Finset Nat} {k : Nat} (_hk : k ≤ X.card) (S : Finset Nat) :
    IsMinterm X (thresholdFn X k) S ↔ S ⊆ X ∧ S.card = k := by
  constructor
  · rintro ⟨hSX, h1, hmin⟩
    simp only [thresholdFn, decide_eq_true_eq, Finset.inter_eq_left.mpr hSX] at h1
    refine ⟨hSX, Nat.le_antisymm ?_ h1⟩
    by_contra hgt
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hf := hmin (S.erase x) (Finset.erase_ssubset hxS)
    simp only [thresholdFn, decide_eq_false_iff_not,
      Finset.inter_eq_left.mpr ((Finset.erase_subset x S).trans hSX),
      Finset.card_erase_of_mem hxS] at hf
    omega
  · rintro ⟨hSX, hcard⟩
    refine ⟨hSX, by simp [thresholdFn, Finset.inter_eq_left.mpr hSX, hcard], fun S' hss => ?_⟩
    simp only [thresholdFn, decide_eq_false_iff_not,
      Finset.inter_eq_left.mpr (hss.subset.trans hSX)]
    have hlt := Finset.card_lt_card hss; omega

/-- Exact maxterms of `thresholdFn X k` (for `1 ≤ k ≤ |X|`): subsets `T ⊆ X` of cardinality
`|X| - k + 1`. -/
theorem thresholdFn_isMaxterm_iff {X : Finset Nat} {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ X.card)
    (T : Finset Nat) :
    IsMaxterm X (thresholdFn X k) T ↔ T ⊆ X ∧ T.card = X.card - k + 1 := by
  have hsd : ∀ A : Finset Nat, A ⊆ X → (X \ A ∩ X).card = X.card - A.card := fun A hA => by
    rw [Finset.inter_eq_left.mpr Finset.sdiff_subset, Finset.card_sdiff, Finset.inter_eq_left.mpr hA]
  constructor
  · rintro ⟨hTX, h0, hmin⟩
    simp only [thresholdFn, decide_eq_false_iff_not, hsd T hTX] at h0
    refine ⟨hTX, Nat.le_antisymm ?_ (by omega)⟩
    by_contra hgt
    obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have ht1 := hmin (T.erase x) (Finset.erase_ssubset hxT)
    simp only [thresholdFn, decide_eq_true_eq,
      hsd (T.erase x) ((Finset.erase_subset x T).trans hTX), Finset.card_erase_of_mem hxT] at ht1
    omega
  · rintro ⟨hTX, hcard⟩
    refine ⟨hTX, ?_, fun T' hss => ?_⟩
    · simp only [thresholdFn, decide_eq_false_iff_not, hsd T hTX]; omega
    · simp only [thresholdFn, decide_eq_true_eq, hsd T' (hss.subset.trans hTX)]
      have hlt := Finset.card_lt_card hss; omega

/-- **DS16 Example 3.2 & Example 4.11 (`ds16Ex32Term`):** `t = ((0 ∨ 1) ∧ 2) ∨ (3 ∧ 4)` is linear,
has `e_∧(t) = 3`, `e_∨(t) = 7`, and satisfies `t ≤ TH_2^{0,1,2,3,4}`. -/
theorem ds16_ex3_2_and_ex4_11_witness :
    ds16Ex32Term.IsLinear ∧
    ds16Ex32Term.eAnd = 3 ∧
    ds16Ex32Term.eOr = 7 ∧
    FnLe ds16Ex32Term.vars ds16Ex32Term.evalSet (thresholdFn ds16Ex32Term.vars 2) := by
  refine ⟨(LTerm.isLinearB_eq_true_iff ds16Ex32Term).mp (by decide), by decide, by decide, ?_⟩
  intro Y hY h1
  have hdec : ∀ Y ∈ ds16Ex32Term.vars.powerset,
      ds16Ex32Term.evalSet Y = true → thresholdFn ds16Ex32Term.vars 2 Y = true := by decide
  exact hdec Y (Finset.mem_powerset.mpr hY) h1

/-- **Repaired DS16 Example 4.11 (`[DS16-E2]`):** For `1 ≤ k ≤ |X|`, the threshold function
`TH_k^X` is read-once if and only if `k = 1` or `k = |X|` (correcting DS16's printed off-by-one
`k = |X| - 1`). -/
theorem ds16_ex4_11_threshold_readOnce_iff {X : Finset Nat} {k : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ X.card) :
    IsReadOnceOn X (thresholdFn X k) ↔ k = 1 ∨ k = X.card := by
  rw [ds16_thm4_10 (thresholdFn_isMonotoneOn X k)]
  constructor
  · intro hg
    by_contra hneither
    push Not at hneither
    have hk_ge2 : 2 ≤ k := by omega
    have hk_lt : k < X.card := by omega
    -- Choose S of size k, and T of size |X| - k + 1 containing ≥ 2 elements of S!
    obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq hk2
    have hXS_card : (X \ S).card = X.card - k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSX, hScard]
    obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
    have hrem_le : X.card - k - 1 ≤ (X \ S).card := by omega
    obtain ⟨Q, hQXS, hQcard⟩ := Finset.exists_subset_card_eq hrem_le
    let T := P ∪ Q
    have hdisj : Disjoint P Q :=
      Finset.disjoint_left.mpr fun x hxP hxQ => (Finset.mem_sdiff.mp (hQXS hxQ)).2 (hPS hxP)
    have hTX : T ⊆ X := Finset.union_subset (hPS.trans hSX) (hQXS.trans Finset.sdiff_subset)
    have hTcard : T.card = X.card - k + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hPcard, hQcard]; omega
    have hSmin : IsMinterm X (thresholdFn X k) S := (thresholdFn_isMinterm_iff hk2 S).mpr ⟨hSX, hScard⟩
    have hTmax : IsMaxterm X (thresholdFn X k) T :=
      (thresholdFn_isMaxterm_iff hk1 hk2 T).mpr ⟨hTX, hTcard⟩
    have h1 := hg S T hSmin hTmax
    have hPsub : P ⊆ S ∩ T := Finset.subset_inter hPS Finset.subset_union_left
    have h2 : 2 ≤ (S ∩ T).card := hPcard ▸ Finset.card_le_card hPsub
    omega
  · rintro (rfl | rfl)
    · intro S T hS hT
      obtain ⟨hSX, hSc⟩ := (thresholdFn_isMinterm_iff hk2 S).mp hS
      obtain ⟨hTX, hTc⟩ := (thresholdFn_isMaxterm_iff (le_refl 1) hk2 T).mp hT
      have hTeq : T = X := Finset.eq_of_subset_of_card_le hTX (by omega)
      rw [hTeq, Finset.inter_eq_left.mpr hSX, hSc]
    · intro S T hS hT
      obtain ⟨hSX, hSc⟩ := (thresholdFn_isMinterm_iff (le_refl X.card) S).mp hS
      obtain ⟨hTX, hTc⟩ := (thresholdFn_isMaxterm_iff hk1 (le_refl X.card) T).mp hT
      have hSeq : S = X := Finset.eq_of_subset_of_card_le hSX (by omega)
      rw [hSeq, Finset.inter_eq_right.mpr hTX]; omega

/-- **Erratum `[DS16-E2]` Explicit Refutation (`MAJ_3`):** At `|X| = 3`, `k = |X| - 1 = 2`,
`TH_2^{0,1,2}` (`MAJ_3`) is NOT read-once (refuting DS16 Example 4.11's printed `k = |X| - 1`),
witnessed by minterm `{0, 1}` and maxterm `{0, 1}` having intersection size `2 ≠ 1`. -/
theorem ds16_E2_maj3_not_readOnce :
    ¬ IsReadOnceOn ({0, 1, 2} : Finset Nat) (thresholdFn {0, 1, 2} 2) := by
  intro h
  have hiff := (ds16_ex4_11_threshold_readOnce_iff (X := ({0, 1, 2} : Finset Nat)) (k := 2)
    (by decide) (by decide)).mp h
  rcases hiff with h1 | h2
  · simp at h1
  · simp at h2

end PNP.DS16LinearRewriting

