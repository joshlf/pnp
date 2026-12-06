/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Binary Session Types, Involution Duality, & Protocol Trace Semantics (Honda–Vasconcelos–Kubo 1998)

This module establishes the first layer of a four-module formalization of binary session types
following Kohei Honda, Vasco T. Vasconcelos, and Makoto Kubo's landmark ESOP '98 paper,
*"Language primitives and type discipline for structured communication-based programming"*
(*Programming Languages and Systems*, LNCS 1381, pp. 122–138, 1998, `doi:10.1007/bfb0053567`).

## Contents

1. **Base Payload Types, Values, & Typed Expressions:** Concrete base payload types (`BaseTy`:
   `unit`, `bool`, `nat`, `prod`), runtime values (`Val`), value-variable environments (`ValCtx`),
   arithmetic/Boolean/pair expressions (`Expr`), computable evaluation (`evalExpr`), capture-free
   value substitution (`substExpr`), and sound closed-expression progress (`evalExpr_closed_typed`).
2. **Binary Session Types (`SType`) & Branch Lookup:** Concrete inductive binary session types
   covering termination (`end`), value output (`!T.S`), value input (`?T.S`), internal label
   selection (`⊕{l_i : S_i}`), and external label branching (`&{l_i : S_i}`), with structural size
   measure, verified decidable equality, first-match branch lookup (`lookupBranch`), and
   shadowing-free branch deduplication (`uniqueBranches`).
3. **Session Duality (`dual`):** Complete theory of binary session duality:
   - Involution (`dual_dual : dual (dual S) = S`), injectivity (`dual_injective`), surjectivity
     (`dual_surjective`), size preservation (`dual_size`), and uniqueness of the `.end` fixed point
     (`dual_eq_self_iff : dual S = S ↔ S = .end`).
   - Inductive structural duality (`IsDual`) and computable Boolean decision procedure (`isDual`),
     proved equivalent (`isDual_iff`, `IsDual_iff_dual_eq`).
4. **Protocol Transitions & Complete Trace Duality:** Deterministic single-step protocol semantics
   (`STypeStep`), exact duality compatibility of every protocol transition (`send ↔ recv`,
   `select ↔ branch`, `end ↔ end`), complete protocol trace language (`AcceptsTrace`), computable
   trace recognizer (`validTrace`), exact finite complete-trace enumeration (`allTraces`), and
   **Protocol Trace Duality** (`dual_acceptsTrace_iff`).

## Prior Art & Scope

Binary session types were originated by Honda (1993) and formulated as a structured
communication-based programming discipline by Honda, Vasconcelos, and Kubo (1998), with subsequent
foundational refinements by Gay and Hole (2005, subtyping) and Vasconcelos (2012, linear
polarized endpoints). Prominent prior mechanizations of session types in proof assistants include
work by Thiemann, Rouvoet, Hinrichsen–Bengtson–Krebbers (`Actris` in Coq/Iris), and community
Lean libraries (`cslib`). This module treats finite (acyclic) first-order binary session types
with base-value payloads and labeled selection/branching; recursive (`μX.S`) and higher-order
delegation session types are outside the scope of this development.
-/

namespace PNP.HVK98SessionTypesDualityCore

/-! ## Section 1: Base Payload Types, Values, & Typed Expressions -/

/-- Base payload types transmitted over binary session channels (`unit`, `bool`, `nat`, pairs). -/
inductive BaseTy : Type where
  -- Unit payload type.
  | unit : BaseTy
  -- Boolean payload type.
  | bool : BaseTy
  -- Natural-number payload type.
  | nat  : BaseTy
  -- Cartesian product of two base payload types.
  | prod : BaseTy → BaseTy → BaseTy
  deriving DecidableEq, Repr, BEq

/-- Concrete closed runtime values transmitted over binary session channels. -/
inductive Val : Type where
  -- Unit value.
  | unit : Val
  -- Boolean value.
  | bool : Bool → Val
  -- Natural-number value.
  | nat  : Nat → Val
  -- Ordered pair of two runtime values.
  | pair : Val → Val → Val
  deriving DecidableEq, Repr, BEq

/-- Intrinsic base payload type of a closed runtime value `v`. -/
def Val.ty : Val → BaseTy
  | .unit => .unit
  | .bool _ => .bool
  | .nat _ => .nat
  | .pair v₁ v₂ => .prod v₁.ty v₂.ty

/-- Value-variable identifiers bound by session `recv` operations. -/
abbrev Var := Nat

/-- Unrestricted typing environment mapping value variables to base payload types. -/
abbrev ValCtx := Var → Option BaseTy

/-- Empty value-variable typing environment. -/
def emptyValCtx : ValCtx := fun _ => none

/-- Functional update of a value-variable typing environment at variable `x`. -/
def updateValCtx (Θ : ValCtx) (x : Var) (T : BaseTy) : ValCtx :=
  fun y => if y = x then some T else Θ y

/-- Reading `updateValCtx Θ x T` at `x` yields `some T`. -/
@[simp] theorem updateValCtx_eq (Θ : ValCtx) (x : Var) (T : BaseTy) :
    updateValCtx Θ x T x = some T := by
  simp [updateValCtx]

/-- Reading `updateValCtx Θ x T` at `y ≠ x` returns `Θ y`. -/
theorem updateValCtx_ne (Θ : ValCtx) {x y : Var} (T : BaseTy) (h : y ≠ x) :
    updateValCtx Θ x T y = Θ y := by
  simp [updateValCtx, h]

/-- Updating `updateValCtx Θ x T₁` again at `x` with `T₂` shadows `T₁`. -/
theorem updateValCtx_shadow (Θ : ValCtx) (x : Var) (T₁ T₂ : BaseTy) :
    updateValCtx (updateValCtx Θ x T₁) x T₂ = updateValCtx Θ x T₂ := by
  funext y
  by_cases h : y = x <;> simp [updateValCtx, h]

/-- Updating `Θ` at two distinct variables `x ≠ y` commutes. -/
theorem updateValCtx_comm (Θ : ValCtx) {x y : Var} (Tx Ty : BaseTy) (h : x ≠ y) :
    updateValCtx (updateValCtx Θ x Tx) y Ty = updateValCtx (updateValCtx Θ y Ty) x Tx := by
  funext z
  by_cases hzx : z = x
  · subst hzx
    simp [updateValCtx, h]
  · by_cases hzy : z = y
    · subst hzy
      simp [updateValCtx, hzx]
    · simp [updateValCtx, hzx, hzy]

/-- Pure first-order expressions evaluated during session sends and conditional guards. -/
inductive Expr : Type where
  -- Value variable reference.
  | var  : Var → Expr
  -- Embedded closed value literal.
  | val  : Val → Expr
  -- Boolean negation.
  | not  : Expr → Expr
  -- Boolean conjunction.
  | and  : Expr → Expr → Expr
  -- Natural-number addition.
  | add  : Expr → Expr → Expr
  -- Truncating natural-number subtraction.
  | sub  : Expr → Expr → Expr
  -- Natural-number multiplication.
  | mul  : Expr → Expr → Expr
  -- Natural-number less-than-or-equal comparison.
  | le   : Expr → Expr → Expr
  -- Decidable value equality test at a shared base type.
  | eq   : Expr → Expr → Expr
  -- Pair construction.
  | pair : Expr → Expr → Expr
  -- First projection of a pair.
  | fst  : Expr → Expr
  -- Second projection of a pair.
  | snd  : Expr → Expr
  deriving DecidableEq, Repr

/-- Typing judgment `Θ ⊢ e : T` for first-order payload and guard expressions. -/
inductive HasExprType (Θ : ValCtx) : Expr → BaseTy → Prop where
  -- Variable lookup in the unrestricted value environment `Θ`.
  | var {x : Var} {T : BaseTy} :
      Θ x = some T → HasExprType Θ (.var x) T
  -- Closed value literal receives its intrinsic base type.
  | val {v : Val} :
      HasExprType Θ (.val v) v.ty
  -- Boolean negation preserves `.bool`.
  | not {e : Expr} :
      HasExprType Θ e .bool → HasExprType Θ (.not e) .bool
  -- Boolean conjunction combines two `.bool` expressions.
  | and {e₁ e₂ : Expr} :
      HasExprType Θ e₁ .bool → HasExprType Θ e₂ .bool → HasExprType Θ (.and e₁ e₂) .bool
  -- Addition combines two `.nat` expressions.
  | add {e₁ e₂ : Expr} :
      HasExprType Θ e₁ .nat → HasExprType Θ e₂ .nat → HasExprType Θ (.add e₁ e₂) .nat
  -- Truncating subtraction combines two `.nat` expressions.
  | sub {e₁ e₂ : Expr} :
      HasExprType Θ e₁ .nat → HasExprType Θ e₂ .nat → HasExprType Θ (.sub e₁ e₂) .nat
  -- Multiplication combines two `.nat` expressions.
  | mul {e₁ e₂ : Expr} :
      HasExprType Θ e₁ .nat → HasExprType Θ e₂ .nat → HasExprType Θ (.mul e₁ e₂) .nat
  -- Ordering comparison compares two `.nat` expressions and yields `.bool`.
  | le {e₁ e₂ : Expr} :
      HasExprType Θ e₁ .nat → HasExprType Θ e₂ .nat → HasExprType Θ (.le e₁ e₂) .bool
  -- Equality compares two expressions of the same base type `T` and yields `.bool`.
  | eq {e₁ e₂ : Expr} {T : BaseTy} :
      HasExprType Θ e₁ T → HasExprType Θ e₂ T → HasExprType Θ (.eq e₁ e₂) .bool
  -- Pair introduction constructs a `.prod T₁ T₂` expression.
  | pair {e₁ e₂ : Expr} {T₁ T₂ : BaseTy} :
      HasExprType Θ e₁ T₁ → HasExprType Θ e₂ T₂ → HasExprType Θ (.pair e₁ e₂) (.prod T₁ T₂)
  -- First projection extracts `T₁` from `.prod T₁ T₂`.
  | fst {e : Expr} {T₁ T₂ : BaseTy} :
      HasExprType Θ e (.prod T₁ T₂) → HasExprType Θ (.fst e) T₁
  -- Second projection extracts `T₂` from `.prod T₁ T₂`.
  | snd {e : Expr} {T₁ T₂ : BaseTy} :
      HasExprType Θ e (.prod T₁ T₂) → HasExprType Θ (.snd e) T₂

/-- Expression typing is deterministic: every typed expression has a unique base type. -/
theorem hasExprType_unique {Θ : ValCtx} {e : Expr} {T₁ T₂ : BaseTy}
    (h₁ : HasExprType Θ e T₁) (h₂ : HasExprType Θ e T₂) : T₁ = T₂ := by
  induction h₁ generalizing T₂ with
  | var hx =>
      cases h₂ with
      | var hx' => rw [hx] at hx'; exact Option.some.inj hx'
  | val =>
      cases h₂; rfl
  | not _ =>
      cases h₂; rfl
  | and _ _ =>
      cases h₂; rfl
  | add _ _ =>
      cases h₂; rfl
  | sub _ _ =>
      cases h₂; rfl
  | mul _ _ =>
      cases h₂; rfl
  | le _ _ =>
      cases h₂; rfl
  | eq _ _ =>
      cases h₂; rfl
  | pair _ _ ih₁ ih₂ =>
      cases h₂ with
      | pair h₁' h₂' => rw [ih₁ h₁', ih₂ h₂']
  | fst _ ih =>
      cases h₂ with
      | fst h' =>
          have hp := ih h'
          injection hp
  | snd _ ih =>
      cases h₂ with
      | snd h' =>
          have hp := ih h'
          injection hp

/-- Computable partial evaluator for closed expressions; returns `none` on free variables or
runtime type mismatches. -/
def evalExpr : Expr → Option Val
  | .var _ => none
  | .val v => some v
  | .not e =>
      match evalExpr e with
      | some (.bool b) => some (.bool (!b))
      | _ => none
  | .and e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some (.bool b₁), some (.bool b₂) => some (.bool (b₁ && b₂))
      | _, _ => none
  | .add e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some (.nat n₁), some (.nat n₂) => some (.nat (n₁ + n₂))
      | _, _ => none
  | .sub e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some (.nat n₁), some (.nat n₂) => some (.nat (n₁ - n₂))
      | _, _ => none
  | .mul e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some (.nat n₁), some (.nat n₂) => some (.nat (n₁ * n₂))
      | _, _ => none
  | .le e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some (.nat n₁), some (.nat n₂) => some (.bool (decide (n₁ ≤ n₂)))
      | _, _ => none
  | .eq e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some v₁, some v₂ => some (.bool (decide (v₁ = v₂)))
      | _, _ => none
  | .pair e₁ e₂ =>
      match evalExpr e₁, evalExpr e₂ with
      | some v₁, some v₂ => some (.pair v₁ v₂)
      | _, _ => none
  | .fst e =>
      match evalExpr e with
      | some (.pair v₁ _) => some v₁
      | _ => none
  | .snd e =>
      match evalExpr e with
      | some (.pair _ v₂) => some v₂
      | _ => none

/-- Soundness of expression evaluation: whenever a typed expression evaluates to `some v`,
the resulting value `v` has the predicted base type `T`. -/
theorem evalExpr_sound {Θ : ValCtx} {e : Expr} {T : BaseTy} {v : Val}
    (ht : HasExprType Θ e T) (hev : evalExpr e = some v) : v.ty = T := by
  induction ht generalizing v with
  | var _ =>
      simp [evalExpr] at hev
  | val =>
      simp [evalExpr] at hev
      subst hev
      rfl
  | not _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | and _ _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | add _ _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | sub _ _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | mul _ _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | le _ _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | eq _ _ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      subst hev; rfl
  | pair _ _ ih₁ ih₂ =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      rename_i v₁ v₂ h₁ h₂
      subst hev
      simp [Val.ty, ih₁ h₁, ih₂ h₂]
  | fst _ ih =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      rename_i v₁ v₂ h₁
      subst hev
      have hp := ih h₁
      simp only [Val.ty] at hp
      injection hp
  | snd _ ih =>
      simp only [evalExpr] at hev
      split at hev <;> simp at hev
      rename_i v₁ v₂ h₁
      subst hev
      have hp := ih h₁
      simp only [Val.ty] at hp
      injection hp

/-- Progress and preservation for closed typed expressions: every expression well-typed in
`emptyValCtx` evaluates to a concrete value `v` with `v.ty = T`. -/
theorem evalExpr_closed_typed {e : Expr} {T : BaseTy}
    (ht : HasExprType emptyValCtx e T) :
    ∃ v : Val, evalExpr e = some v ∧ v.ty = T := by
  induction ht with
  | var hx =>
      simp [emptyValCtx] at hx
  | val =>
      exact ⟨_, rfl, rfl⟩
  | not _ ih =>
      rcases ih with ⟨v, hv, hty⟩
      cases v <;> simp [Val.ty] at hty
      rename_i b
      exact ⟨.bool (!b), by simp [evalExpr, hv], rfl⟩
  | and _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, hty₁⟩
      rcases ih₂ with ⟨v₂, hv₂, hty₂⟩
      cases v₁ <;> simp [Val.ty] at hty₁
      cases v₂ <;> simp [Val.ty] at hty₂
      rename_i b₁ b₂
      exact ⟨.bool (b₁ && b₂), by simp [evalExpr, hv₁, hv₂], rfl⟩
  | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, hty₁⟩
      rcases ih₂ with ⟨v₂, hv₂, hty₂⟩
      cases v₁ <;> simp [Val.ty] at hty₁
      cases v₂ <;> simp [Val.ty] at hty₂
      rename_i n₁ n₂
      exact ⟨.nat (n₁ + n₂), by simp [evalExpr, hv₁, hv₂], rfl⟩
  | sub _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, hty₁⟩
      rcases ih₂ with ⟨v₂, hv₂, hty₂⟩
      cases v₁ <;> simp [Val.ty] at hty₁
      cases v₂ <;> simp [Val.ty] at hty₂
      rename_i n₁ n₂
      exact ⟨.nat (n₁ - n₂), by simp [evalExpr, hv₁, hv₂], rfl⟩
  | mul _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, hty₁⟩
      rcases ih₂ with ⟨v₂, hv₂, hty₂⟩
      cases v₁ <;> simp [Val.ty] at hty₁
      cases v₂ <;> simp [Val.ty] at hty₂
      rename_i n₁ n₂
      exact ⟨.nat (n₁ * n₂), by simp [evalExpr, hv₁, hv₂], rfl⟩
  | le _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, hty₁⟩
      rcases ih₂ with ⟨v₂, hv₂, hty₂⟩
      cases v₁ <;> simp [Val.ty] at hty₁
      cases v₂ <;> simp [Val.ty] at hty₂
      rename_i n₁ n₂
      exact ⟨.bool (decide (n₁ ≤ n₂)), by simp [evalExpr, hv₁, hv₂], rfl⟩
  | eq _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, _⟩
      rcases ih₂ with ⟨v₂, hv₂, _⟩
      exact ⟨.bool (decide (v₁ = v₂)), by simp [evalExpr, hv₁, hv₂], rfl⟩
  | pair _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨v₁, hv₁, hty₁⟩
      rcases ih₂ with ⟨v₂, hv₂, hty₂⟩
      exact ⟨.pair v₁ v₂, by simp [evalExpr, hv₁, hv₂], by simp [Val.ty, hty₁, hty₂]⟩
  | fst _ ih =>
      rcases ih with ⟨v, hv, hty⟩
      cases v <;> simp [Val.ty] at hty
      rename_i v₁ v₂
      exact ⟨v₁, by simp [evalExpr, hv], hty.1⟩
  | snd _ ih =>
      rcases ih with ⟨v, hv, hty⟩
      cases v <;> simp [Val.ty] at hty
      rename_i v₁ v₂
      exact ⟨v₂, by simp [evalExpr, hv], hty.2⟩

/-- Capture-free substitution of a closed value `v` for value variable `x` in expression `e`. -/
def substExpr (x : Var) (v : Val) : Expr → Expr
  | .var y => if y = x then .val v else .var y
  | .val w => .val w
  | .not e => .not (substExpr x v e)
  | .and e₁ e₂ => .and (substExpr x v e₁) (substExpr x v e₂)
  | .add e₁ e₂ => .add (substExpr x v e₁) (substExpr x v e₂)
  | .sub e₁ e₂ => .sub (substExpr x v e₁) (substExpr x v e₂)
  | .mul e₁ e₂ => .mul (substExpr x v e₁) (substExpr x v e₂)
  | .le e₁ e₂ => .le (substExpr x v e₁) (substExpr x v e₂)
  | .eq e₁ e₂ => .eq (substExpr x v e₁) (substExpr x v e₂)
  | .pair e₁ e₂ => .pair (substExpr x v e₁) (substExpr x v e₂)
  | .fst e => .fst (substExpr x v e)
  | .snd e => .snd (substExpr x v e)

/-- Substitution preserves expression typing when `v.ty = T`. -/
theorem hasExprType_subst {Θ : ValCtx} {x : Var} {T T' : BaseTy} {e : Expr} {v : Val}
    (he : HasExprType (updateValCtx Θ x T) e T') (hv : v.ty = T) :
    HasExprType Θ (substExpr x v e) T' := by
  induction he with
  | var hy =>
      rename_i y Ty
      simp only [substExpr]
      by_cases h : y = x
      · subst h
        simp only [ite_true]
        simp only [updateValCtx_eq] at hy
        have hT : T = Ty := Option.some.inj hy
        rw [← hT, ← hv]
        exact .val
      · simp only [h, ite_false]
        rw [updateValCtx_ne Θ T h] at hy
        exact .var hy
  | val => exact .val
  | not _ ih => exact .not ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact .sub ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
  | le _ _ ih₁ ih₂ => exact .le ih₁ ih₂
  | eq _ _ ih₁ ih₂ => exact .eq ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

/-- Monotonicity of expression typing under value-context extension. -/
theorem hasExprType_mono {Θ₁ Θ₂ : ValCtx} {e : Expr} {T : BaseTy}
    (hsub : ∀ x Tx, Θ₁ x = some Tx → Θ₂ x = some Tx)
    (he : HasExprType Θ₁ e T) : HasExprType Θ₂ e T := by
  induction he with
  | var hx => exact .var (hsub _ _ hx)
  | val => exact .val
  | not _ ih => exact .not ih
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact .sub ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
  | le _ _ ih₁ ih₂ => exact .le ih₁ ih₂
  | eq _ _ ih₁ ih₂ => exact .eq ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

/-! ## Section 2: Binary Session Types (`SType`) & Branch Lookup -/

/-- Branch and selection label identifiers for labeled choices (`⊕` and `&`). -/
abbrev Label := Nat

/-- Concrete binary session types (Honda–Vasconcelos–Kubo 1998):
- `end`: completed session (no further communication),
- `send T S` (`!T.S`): transmit a value of base type `T`, then continue as `S`,
- `recv T S` (`?T.S`): receive a value of base type `T`, then continue as `S`,
- `select bs` (`⊕{l_i : S_i}`): internally select one offered label `l_i` and continue as `S_i`,
- `branch bs` (`&{l_i : S_i}`): externally offer labeled continuations `l_i : S_i`. -/
inductive SType : Type where
  -- Terminated session (`end`).
  | end    : SType
  -- Output of base type `T` followed by continuation `S` (`!T.S`).
  | send   : BaseTy → SType → SType
  -- Input of base type `T` followed by continuation `S` (`?T.S`).
  | recv   : BaseTy → SType → SType
  -- Internal choice / selection over labeled continuations (`⊕{l_i : S_i}`).
  | select : List (Label × SType) → SType
  -- External choice / branching over labeled continuations (`&{l_i : S_i}`).
  | branch : List (Label × SType) → SType
  deriving Repr

/-- Structural size of a binary session type, strictly decreasing across every protocol step. -/
def SType.size : SType → Nat
  | .end => 1
  | .send _ S => 1 + S.size
  | .recv _ S => 1 + S.size
  | .select bs => 1 + sizeBranches bs
  | .branch bs => 1 + sizeBranches bs
where
  -- Sum of branch sizes plus one per branch entry.
  sizeBranches : List (Label × SType) → Nat
    | [] => 0
    | (_, S) :: rest => 1 + S.size + sizeBranches rest

/-- First-match lookup of label `l` in a labeled association list. -/
def lookupBranch {α : Type} (l : Label) : List (Label × α) → Option α
  | [] => none
  | (l', x) :: rest => if l' = l then some x else lookupBranch l rest

/-- Mapping a function over branch payloads commutes with `lookupBranch`. -/
theorem lookupBranch_map {α β : Type} (f : α → β) (l : Label) (bs : List (Label × α)) :
    lookupBranch l (bs.map fun p => (p.1, f p.2)) = (lookupBranch l bs).map f := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk l' x =>
          simp only [List.map_cons, lookupBranch]
          by_cases h : l' = l
          · simp [h]
          · simp [h, ih]

/-- If `lookupBranch l bs = some x`, then `(l, x)` is a member of `bs`. -/
theorem mem_of_lookupBranch_eq_some {α : Type} {l : Label} {bs : List (Label × α)} {x : α}
    (h : lookupBranch l bs = some x) : (l, x) ∈ bs := by
  induction bs with
  | nil => simp [lookupBranch] at h
  | cons hd tl ih =>
      cases hd with
      | mk l' y =>
          simp only [lookupBranch] at h
          by_cases hl : l' = l
          · subst hl
            simp only [ite_true] at h
            have hxy : y = x := Option.some.inj h
            subst hxy
            exact List.mem_cons_self
          · simp only [hl, ite_false] at h
            exact List.mem_cons_of_mem _ (ih h)

/-- Every branch continuation looked up in `bs` has size strictly smaller than `1 + sizeBranches bs`. -/
theorem size_lt_sizeBranches_of_mem {l : Label} {S : SType} {bs : List (Label × SType)}
    (h : (l, S) ∈ bs) : S.size < 1 + SType.size.sizeBranches bs := by
  induction bs with
  | nil => cases h
  | cons hd tl ih =>
      cases hd with
      | mk l' S' =>
          simp only [SType.size.sizeBranches]
          rcases List.mem_cons.mp h with heq | hmem
          · injection heq with _ hS
            subst hS
            omega
          · have htl := ih hmem
            omega

/-- Retains only the first (unshadowed) entry for each label in `bs`, preserving order. -/
def uniqueBranches {α : Type} : List (Label × α) → List (Label × α)
  | [] => []
  | (l, x) :: rest => (l, x) :: (uniqueBranches rest).filter (fun p => decide (p.1 ≠ l))

/-- Exact characterization of `uniqueBranches`: `(l, x) ∈ uniqueBranches bs` iff
`lookupBranch l bs = some x`. -/
theorem mem_uniqueBranches_iff {α : Type} (l : Label) (x : α) (bs : List (Label × α)) :
    (l, x) ∈ uniqueBranches bs ↔ lookupBranch l bs = some x := by
  induction bs with
  | nil => simp [uniqueBranches, lookupBranch]
  | cons hd tl ih =>
      cases hd with
      | mk l' y =>
          simp only [uniqueBranches, lookupBranch, List.mem_cons, List.mem_filter,
            decide_eq_true_eq]
          by_cases hl : l' = l
          · subst hl
            simp only [ite_true, ne_eq, not_true_eq_false, and_false, or_false]
            constructor
            · intro h
              injection h with _ hxy
              simp [hxy]
            · intro h
              have hyx : y = x := Option.some.inj h
              simp [hyx]
          · have hne : l ≠ l' := fun h => hl h.symm
            simp only [hl, ite_false]
            constructor
            · rintro (heq | hmem)
              · injection heq with hll _
                exact absurd hll hne
              · exact ih.mp hmem.1
            · intro h
              exact Or.inr ⟨ih.mpr h, hne⟩

/-- Mapping branch payloads commutes with `uniqueBranches`. -/
theorem uniqueBranches_map {α β : Type} (f : α → β) (bs : List (Label × α)) :
    uniqueBranches (bs.map fun p => (p.1, f p.2)) =
      (uniqueBranches bs).map (fun p => (p.1, f p.2)) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk l x =>
          simp only [List.map_cons, uniqueBranches, ih]
          congr 1
          generalize uniqueBranches tl = ys
          induction ys with
          | nil => rfl
          | cons p ps ihp =>
              cases p with
              | mk l' y =>
                  simp only [List.map_cons, List.filter_cons]
                  cases h : decide (l' ≠ l)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ihp
                  · simp only [↓reduceIte, List.map_cons]
                    exact congrArg _ ihp

/-- Computable Boolean structural equality on `SType`. -/
def SType.beq : SType → SType → Bool
  | .end, .end => true
  | .send T₁ S₁, .send T₂ S₂ => decide (T₁ = T₂) && SType.beq S₁ S₂
  | .recv T₁ S₁, .recv T₂ S₂ => decide (T₁ = T₂) && SType.beq S₁ S₂
  | .select bs₁, .select bs₂ => beqBranches bs₁ bs₂
  | .branch bs₁, .branch bs₂ => beqBranches bs₁ bs₂
  | _, _ => false
where
  -- Elementwise Boolean equality on labeled continuation lists.
  beqBranches : List (Label × SType) → List (Label × SType) → Bool
    | [], [] => true
    | (l₁, S₁) :: r₁, (l₂, S₂) :: r₂ =>
        decide (l₁ = l₂) && SType.beq S₁ S₂ && beqBranches r₁ r₂
    | _, _ => false

private theorem stype_beq_iff_aux :
    (∀ S₁ S₂ : SType, SType.beq S₁ S₂ = true ↔ S₁ = S₂) ∧
    (∀ bs₁ bs₂ : List (Label × SType), SType.beq.beqBranches bs₁ bs₂ = true ↔ bs₁ = bs₂) := by
  have hmut :
      ∀ n,
        (∀ S₁ S₂ : SType, S₁.size ≤ n → (SType.beq S₁ S₂ = true ↔ S₁ = S₂)) ∧
        (∀ bs₁ bs₂ : List (Label × SType),
          SType.size.sizeBranches bs₁ ≤ n →
          (SType.beq.beqBranches bs₁ bs₂ = true ↔ bs₁ = bs₂)) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro S₁ S₂ hsz
          cases S₁ <;> simp [SType.size] at hsz
        · intro bs₁ bs₂ hsz
          cases bs₁ with
          | nil =>
              cases bs₂ <;> simp [SType.beq.beqBranches]
          | cons hd tl =>
              cases hd
              simp [SType.size.sizeBranches] at hsz
    | succ n ih =>
        constructor
        · intro S₁ S₂ hsz
          cases S₁ with
          | «end» =>
              cases S₂ <;> simp [SType.beq]
          | send T₁ S₁' =>
              cases S₂ with
              | send T₂ S₂' =>
                  simp only [SType.size] at hsz
                  simp only [SType.beq, Bool.and_eq_true, decide_eq_true_eq,
                    ih.1 S₁' S₂' (by omega), SType.send.injEq]
              | _ => simp [SType.beq]
          | recv T₁ S₁' =>
              cases S₂ with
              | recv T₂ S₂' =>
                  simp only [SType.size] at hsz
                  simp only [SType.beq, Bool.and_eq_true, decide_eq_true_eq,
                    ih.1 S₁' S₂' (by omega), SType.recv.injEq]
              | _ => simp [SType.beq]
          | select bs₁ =>
              cases S₂ with
              | select bs₂ =>
                  simp only [SType.size] at hsz
                  simp only [SType.beq, ih.2 bs₁ bs₂ (by omega), SType.select.injEq]
              | _ => simp [SType.beq]
          | branch bs₁ =>
              cases S₂ with
              | branch bs₂ =>
                  simp only [SType.size] at hsz
                  simp only [SType.beq, ih.2 bs₁ bs₂ (by omega), SType.branch.injEq]
              | _ => simp [SType.beq]
        · intro bs₁ bs₂ hsz
          cases bs₁ with
          | nil =>
              cases bs₂ <;> simp [SType.beq.beqBranches]
          | cons hd₁ tl₁ =>
              cases hd₁ with
              | mk l₁ S₁ =>
                  cases bs₂ with
                  | nil => simp [SType.beq.beqBranches]
                  | cons hd₂ tl₂ =>
                      cases hd₂ with
                      | mk l₂ S₂ =>
                          simp only [SType.size.sizeBranches] at hsz
                          simp only [SType.beq.beqBranches, Bool.and_eq_true, decide_eq_true_eq,
                            ih.1 S₁ S₂ (by omega), ih.2 tl₁ tl₂ (by omega),
                            List.cons.injEq, Prod.mk.injEq, and_assoc]
  exact ⟨fun S₁ S₂ => (hmut S₁.size).1 S₁ S₂ (Nat.le_refl _),
         fun bs₁ bs₂ => (hmut (SType.size.sizeBranches bs₁)).2 bs₁ bs₂ (Nat.le_refl _)⟩

/-- `SType.beq S₁ S₂ = true` iff `S₁ = S₂`. -/
theorem SType.beq_iff_eq (S₁ S₂ : SType) : SType.beq S₁ S₂ = true ↔ S₁ = S₂ :=
  stype_beq_iff_aux.1 S₁ S₂

instance : DecidableEq SType := fun S₁ S₂ =>
  if h : SType.beq S₁ S₂ = true then
    isTrue ((SType.beq_iff_eq S₁ S₂).mp h)
  else
    isFalse (fun heq => h ((SType.beq_iff_eq S₁ S₂).mpr heq))

instance : BEq SType := ⟨SType.beq⟩

/-! ## Section 3: Session Duality (`dual`), Involution, Injectivity, & Decidability -/

/-- Session duality (`dual S`): swaps output `!T.S` with input `?T.dual S`, swaps internal
selection `⊕{l_i : S_i}` with external branching `&{l_i : dual S_i}`, and fixes `end`. -/
def dual : SType → SType
  | .end => .end
  | .send T S => .recv T (dual S)
  | .recv T S => .send T (dual S)
  | .select bs => .branch (dualBranches bs)
  | .branch bs => .select (dualBranches bs)
where
  -- Pointwise duality across a list of labeled branch continuations.
  dualBranches : List (Label × SType) → List (Label × SType)
    | [] => []
    | (l, S) :: rest => (l, dual S) :: dualBranches rest

/-- `dual.dualBranches` coincides with mapping `dual` over the continuation component of each pair. -/
theorem dualBranches_eq_map (bs : List (Label × SType)) :
    dual.dualBranches bs = bs.map (fun p => (p.1, dual p.2)) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk l S =>
          simp only [dual.dualBranches, List.map_cons, ih]

/-- Lookup in `dual.dualBranches bs` equals `Option.map dual` of lookup in `bs`. -/
theorem lookupBranch_dualBranches (l : Label) (bs : List (Label × SType)) :
    lookupBranch l (dual.dualBranches bs) = (lookupBranch l bs).map dual := by
  rw [dualBranches_eq_map, lookupBranch_map]

/-- `uniqueBranches` commutes with `dual.dualBranches`. -/
theorem uniqueBranches_dualBranches (bs : List (Label × SType)) :
    uniqueBranches (dual.dualBranches bs) = dual.dualBranches (uniqueBranches bs) := by
  rw [dualBranches_eq_map, dualBranches_eq_map, uniqueBranches_map]

private theorem dual_dual_and_size_aux :
    ∀ n,
      (∀ S : SType, S.size ≤ n → dual (dual S) = S ∧ (dual S).size = S.size) ∧
      (∀ bs : List (Label × SType), SType.size.sizeBranches bs ≤ n →
        dual.dualBranches (dual.dualBranches bs) = bs ∧
        SType.size.sizeBranches (dual.dualBranches bs) = SType.size.sizeBranches bs) := by
  intro n
  induction n with
  | zero =>
      constructor
      · intro S hsz
        cases S <;> simp [SType.size] at hsz
      · intro bs hsz
        cases bs with
        | nil => simp [dual.dualBranches, SType.size.sizeBranches]
        | cons hd tl =>
            cases hd
            simp [SType.size.sizeBranches] at hsz
  | succ n ih =>
      constructor
      · intro S hsz
        cases S with
        | «end» => simp [dual, SType.size]
        | send T S' =>
            simp only [SType.size] at hsz
            have hS := ih.1 S' (by omega)
            simp [dual, SType.size, hS.1, hS.2]
        | recv T S' =>
            simp only [SType.size] at hsz
            have hS := ih.1 S' (by omega)
            simp [dual, SType.size, hS.1, hS.2]
        | select bs =>
            simp only [SType.size] at hsz
            have hbs := ih.2 bs (by omega)
            simp [dual, SType.size, hbs.1, hbs.2]
        | branch bs =>
            simp only [SType.size] at hsz
            have hbs := ih.2 bs (by omega)
            simp [dual, SType.size, hbs.1, hbs.2]
      · intro bs hsz
        cases bs with
        | nil => simp [dual.dualBranches, SType.size.sizeBranches]
        | cons hd tl =>
            cases hd with
            | mk l S =>
                simp only [SType.size.sizeBranches] at hsz
                have hS := ih.1 S (by omega)
                have htl := ih.2 tl (by omega)
                simp [dual.dualBranches, SType.size.sizeBranches, hS.1, hS.2, htl.1, htl.2]

/-- **Session Duality Involution:** Taking the dual of a binary session type twice recovers
the exact original session type (`dual (dual S) = S`). -/
@[simp] theorem dual_dual (S : SType) : dual (dual S) = S :=
  ((dual_dual_and_size_aux S.size).1 S (Nat.le_refl _)).1

/-- Branch-list duality is an involution (`dualBranches (dualBranches bs) = bs`). -/
@[simp] theorem dualBranches_dualBranches (bs : List (Label × SType)) :
    dual.dualBranches (dual.dualBranches bs) = bs :=
  ((dual_dual_and_size_aux (SType.size.sizeBranches bs)).2 bs (Nat.le_refl _)).1

/-- Session duality preserves the structural size of every session type. -/
@[simp] theorem dual_size (S : SType) : (dual S).size = S.size :=
  ((dual_dual_and_size_aux S.size).1 S (Nat.le_refl _)).2

/-- Session duality is injective: `dual S₁ = dual S₂ → S₁ = S₂`. -/
theorem dual_injective {S₁ S₂ : SType} (h : dual S₁ = dual S₂) : S₁ = S₂ := by
  have := congrArg dual h
  simpa using this

/-- Session duality is surjective: every session type `S` is the dual of `dual S`. -/
theorem dual_surjective (S : SType) : ∃ S', dual S' = S :=
  ⟨dual S, dual_dual S⟩

/-- Symmetry of duality equality: `dual S₁ = S₂ ↔ S₁ = dual S₂`. -/
theorem dual_eq_iff {S₁ S₂ : SType} : dual S₁ = S₂ ↔ S₁ = dual S₂ := by
  constructor
  · intro h; rw [← h, dual_dual]
  · intro h; rw [h, dual_dual]

/-- `dual S = .end` iff `S = .end`. -/
@[simp] theorem dual_eq_end_iff {S : SType} : dual S = .end ↔ S = .end := by
  cases S <;> simp [dual]

/-- `dual S ≠ .end` iff `S ≠ .end`. -/
theorem dual_ne_end_iff {S : SType} : dual S ≠ .end ↔ S ≠ .end :=
  not_congr dual_eq_end_iff

/-- `.end` is the **unique** fixed point of session duality: no active binary session type is
self-dual (`dual S = S ↔ S = .end`). -/
theorem dual_eq_self_iff {S : SType} : dual S = S ↔ S = .end := by
  cases S <;> simp [dual]

mutual
/-- Inductive relational characterization of binary session duality (`IsDual S₁ S₂`). -/
inductive IsDual : SType → SType → Prop where
  -- Termination is dual to termination (`end ⊥ end`).
  | end : IsDual .end .end
  -- Output `!T.S₁` is dual to input `?T.S₂` when `S₁ ⊥ S₂`.
  | sendRecv {T : BaseTy} {S₁ S₂ : SType} :
      IsDual S₁ S₂ → IsDual (.send T S₁) (.recv T S₂)
  -- Input `?T.S₁` is dual to output `!T.S₂` when `S₁ ⊥ S₂`.
  | recvSend {T : BaseTy} {S₁ S₂ : SType} :
      IsDual S₁ S₂ → IsDual (.recv T S₁) (.send T S₂)
  -- Internal selection `⊕{l_i : S_i}` is dual to external branching `&{l_i : S'_i}` when
  -- each branch label matches and continuations are pairwise dual.
  | selectBranch {bs₁ bs₂ : List (Label × SType)} :
      IsDualBranches bs₁ bs₂ → IsDual (.select bs₁) (.branch bs₂)
  -- External branching `&{l_i : S_i}` is dual to internal selection `⊕{l_i : S'_i}` when
  -- each branch label matches and continuations are pairwise dual.
  | branchSelect {bs₁ bs₂ : List (Label × SType)} :
      IsDualBranches bs₁ bs₂ → IsDual (.branch bs₁) (.select bs₂)

/-- Inductive pairwise duality relation on lists of labeled session continuations. -/
inductive IsDualBranches : List (Label × SType) → List (Label × SType) → Prop where
  -- Empty branch lists are pairwise dual.
  | nil : IsDualBranches [] []
  -- Cons branch lists are pairwise dual when their labels match and continuations are dual.
  | cons {l : Label} {S₁ S₂ : SType} {bs₁ bs₂ : List (Label × SType)} :
      IsDual S₁ S₂ → IsDualBranches bs₁ bs₂ →
      IsDualBranches ((l, S₁) :: bs₁) ((l, S₂) :: bs₂)
end

private theorem isDual_of_eq_dual_aux :
    ∀ n,
      (∀ S : SType, S.size ≤ n → IsDual S (dual S)) ∧
      (∀ bs : List (Label × SType), SType.size.sizeBranches bs ≤ n →
        IsDualBranches bs (dual.dualBranches bs)) := by
  intro n
  induction n with
  | zero =>
      constructor
      · intro S hsz; cases S <;> simp [SType.size] at hsz
      · intro bs hsz
        cases bs with
        | nil => exact .nil
        | cons hd tl => cases hd; simp [SType.size.sizeBranches] at hsz
  | succ n ih =>
      constructor
      · intro S hsz
        cases S with
        | «end» => exact .end
        | send T S' =>
            simp only [SType.size] at hsz
            exact .sendRecv (ih.1 S' (by omega))
        | recv T S' =>
            simp only [SType.size] at hsz
            exact .recvSend (ih.1 S' (by omega))
        | select bs =>
            simp only [SType.size] at hsz
            exact .selectBranch (ih.2 bs (by omega))
        | branch bs =>
            simp only [SType.size] at hsz
            exact .branchSelect (ih.2 bs (by omega))
      · intro bs hsz
        cases bs with
        | nil => exact .nil
        | cons hd tl =>
            cases hd with
            | mk l S =>
                simp only [SType.size.sizeBranches] at hsz
                exact .cons (ih.1 S (by omega)) (ih.2 tl (by omega))

/-- Every session type `S` satisfies the inductive duality relation with `dual S`. -/
theorem isDual_dual (S : SType) : IsDual S (dual S) :=
  (isDual_of_eq_dual_aux S.size).1 S (Nat.le_refl _)

private theorem eq_dual_of_isDual_aux :
    ∀ n,
      (∀ S₁ S₂ : SType, S₁.size ≤ n → IsDual S₁ S₂ → S₂ = dual S₁) ∧
      (∀ bs₁ bs₂ : List (Label × SType), SType.size.sizeBranches bs₁ ≤ n →
        IsDualBranches bs₁ bs₂ → bs₂ = dual.dualBranches bs₁) := by
  intro n
  induction n with
  | zero =>
      constructor
      · intro S₁ _ hsz _
        cases S₁ <;> simp [SType.size] at hsz
      · intro bs₁ bs₂ hsz hd
        cases hd with
        | nil => rfl
        | cons _ _ => simp [SType.size.sizeBranches] at hsz
  | succ n ih =>
      constructor
      · intro S₁ S₂ hsz hd
        cases hd with
        | «end» => rfl
        | sendRecv h =>
            simp only [SType.size] at hsz
            simp [dual, ih.1 _ _ (by omega) h]
        | recvSend h =>
            simp only [SType.size] at hsz
            simp [dual, ih.1 _ _ (by omega) h]
        | selectBranch hbr =>
            simp only [SType.size] at hsz
            simp [dual, ih.2 _ _ (by omega) hbr]
        | branchSelect hbr =>
            simp only [SType.size] at hsz
            simp [dual, ih.2 _ _ (by omega) hbr]
      · intro bs₁ bs₂ hsz hd
        cases hd with
        | nil => rfl
        | cons hS hrest =>
            simp only [SType.size.sizeBranches] at hsz
            simp [dual.dualBranches, ih.1 _ _ (by omega) hS, ih.2 _ _ (by omega) hrest]

/-- Exact equivalence between the inductive duality relation `IsDual` and functional `dual`. -/
theorem IsDual_iff_dual_eq {S₁ S₂ : SType} : IsDual S₁ S₂ ↔ S₂ = dual S₁ := by
  constructor
  · exact (eq_dual_of_isDual_aux S₁.size).1 S₁ S₂ (Nat.le_refl _)
  · intro h
    subst h
    exact isDual_dual S₁

/-- `IsDual` is symmetric. -/
theorem IsDual_symm {S₁ S₂ : SType} (h : IsDual S₁ S₂) : IsDual S₂ S₁ := by
  rw [IsDual_iff_dual_eq] at h ⊢
  exact dual_eq_iff.mp h.symm

/-- Computable Boolean decision procedure for binary session duality. -/
def isDual (S₁ S₂ : SType) : Bool :=
  SType.beq (dual S₁) S₂

/-- Decidable duality characterization: `isDual S₁ S₂ = true ↔ S₂ = dual S₁`. -/
theorem isDual_iff (S₁ S₂ : SType) : isDual S₁ S₂ = true ↔ S₂ = dual S₁ := by
  rw [isDual, SType.beq_iff_eq, eq_comm]

/-- `isDual S₁ S₂ = true` iff `IsDual S₁ S₂`. -/
theorem isDual_iff_IsDual (S₁ S₂ : SType) : isDual S₁ S₂ = true ↔ IsDual S₁ S₂ :=
  (isDual_iff S₁ S₂).trans IsDual_iff_dual_eq.symm

/-- `isDual` is symmetric as a Boolean function. -/
theorem isDual_symm (S₁ S₂ : SType) : isDual S₁ S₂ = isDual S₂ S₁ := by
  cases h : isDual S₁ S₂ with
  | true =>
      have h1 : S₂ = dual S₁ := (isDual_iff S₁ S₂).mp h
      exact ((isDual_iff S₂ S₁).mpr (dual_eq_iff.mp h1.symm)).symm
  | false =>
      cases h' : isDual S₂ S₁ with
      | false => rfl
      | true =>
          have h2 : S₁ = dual S₂ := (isDual_iff S₂ S₁).mp h'
          have h1 : isDual S₁ S₂ = true := (isDual_iff S₁ S₂).mpr (dual_eq_iff.mp h2.symm)
          rw [h1] at h
          contradiction

/-- `isDual S (dual S) = true` for every session type `S`. -/
@[simp] theorem isDual_self_dual (S : SType) : isDual S (dual S) = true :=
  (isDual_iff S (dual S)).mpr rfl

/-! ## Section 4: Protocol Transitions, Duality Compatibility, & Trace Enumeration -/

/-- Observable single-endpoint communication actions in a binary session protocol trace. -/
inductive TraceAction : Type where
  -- Sending a value of base type `T`.
  | sendAct : BaseTy → TraceAction
  -- Receiving a value of base type `T`.
  | recvAct : BaseTy → TraceAction
  -- Internally selecting label `l`.
  | selAct  : Label → TraceAction
  -- Externally branching on label `l`.
  | braAct  : Label → TraceAction
  deriving DecidableEq, Repr, BEq

/-- Complementary action observed by the opposite endpoint of a binary session channel. -/
def TraceAction.dual : TraceAction → TraceAction
  | .sendAct T => .recvAct T
  | .recvAct T => .sendAct T
  | .selAct l  => .braAct l
  | .braAct l  => .selAct l

/-- Action duality is an involution. -/
@[simp] theorem TraceAction.dual_dual (a : TraceAction) : a.dual.dual = a := by
  cases a <;> rfl

/-- Action duality is injective. -/
theorem TraceAction.dual_injective {a₁ a₂ : TraceAction} (h : a₁.dual = a₂.dual) : a₁ = a₂ := by
  have := congrArg TraceAction.dual h
  simpa using this

/-- No communication action is self-dual (`a.dual ≠ a`). -/
theorem TraceAction.dual_ne_self (a : TraceAction) : a.dual ≠ a := by
  cases a <;> simp [TraceAction.dual]

/-- Dualizes an entire protocol trace action-by-action. -/
def dualTrace (tr : List TraceAction) : List TraceAction :=
  tr.map TraceAction.dual

/-- Trace duality is an involution. -/
@[simp] theorem dualTrace_dualTrace (tr : List TraceAction) : dualTrace (dualTrace tr) = tr := by
  induction tr with
  | nil => rfl
  | cons a rest ih => simp [dualTrace] at ih ⊢; exact ih

/-- Single-step labeled protocol transition `S --a--> S'` prescribed by a binary session type. -/
inductive STypeStep : SType → TraceAction → SType → Prop where
  -- Output type `!T.S` steps via `sendAct T` to continuation `S`.
  | send (T : BaseTy) (S : SType) :
      STypeStep (.send T S) (.sendAct T) S
  -- Input type `?T.S` steps via `recvAct T` to continuation `S`.
  | recv (T : BaseTy) (S : SType) :
      STypeStep (.recv T S) (.recvAct T) S
  -- Selection type `⊕{l_i : S_i}` steps via `selAct l` to the matched branch `S`.
  | select {bs : List (Label × SType)} {l : Label} {S : SType} :
      lookupBranch l bs = some S →
      STypeStep (.select bs) (.selAct l) S
  -- Branching type `&{l_i : S_i}` steps via `braAct l` to the matched branch `S`.
  | branch {bs : List (Label × SType)} {l : Label} {S : SType} :
      lookupBranch l bs = some S →
      STypeStep (.branch bs) (.braAct l) S

/-- Protocol transitions are deterministic: `(S, a)` uniquely determines the continuation `S'`. -/
theorem stypeStep_deterministic {S S₁ S₂ : SType} {a : TraceAction}
    (h₁ : STypeStep S a S₁) (h₂ : STypeStep S a S₂) : S₁ = S₂ := by
  cases h₁ with
  | send => cases h₂; rfl
  | recv => cases h₂; rfl
  | select hl₁ =>
      cases h₂ with
      | select hl₂ => rw [hl₁] at hl₂; exact Option.some.inj hl₂
  | branch hl₁ =>
      cases h₂ with
      | branch hl₂ => rw [hl₁] at hl₂; exact Option.some.inj hl₂

/-- Every protocol transition strictly decreases the structural size of the session type. -/
theorem stypeStep_size_lt {S S' : SType} {a : TraceAction}
    (h : STypeStep S a S') : S'.size < S.size := by
  cases h with
  | send _ S' => simp [SType.size]
  | recv _ S' => simp [SType.size]
  | select hl =>
      simp only [SType.size]
      exact size_lt_sizeBranches_of_mem (mem_of_lookupBranch_eq_some hl)
  | branch hl =>
      simp only [SType.size]
      exact size_lt_sizeBranches_of_mem (mem_of_lookupBranch_eq_some hl)

/-- The terminated session type `.end` admits no outgoing protocol transitions. -/
theorem stypeStep_end_stuck (a : TraceAction) (S' : SType) : ¬ STypeStep .end a S' := by
  intro h
  cases h

/-- **Protocol-Step Duality Compatibility:** Every valid transition `S --a--> S'` induces the
complementary transition `dual S --a.dual--> dual S'`. -/
theorem stypeStep_dual {S S' : SType} {a : TraceAction}
    (h : STypeStep S a S') : STypeStep (dual S) a.dual (dual S') := by
  cases h with
  | send T S' => exact .recv T (dual S')
  | recv T S' => exact .send T (dual S')
  | select hl =>
      apply STypeStep.branch
      rw [lookupBranch_dualBranches, hl]
      rfl
  | branch hl =>
      apply STypeStep.select
      rw [lookupBranch_dualBranches, hl]
      rfl

/-- Exact bi-implication for protocol-step duality compatibility. -/
theorem stypeStep_dual_iff {S S' : SType} {a : TraceAction} :
    STypeStep (dual S) a.dual (dual S') ↔ STypeStep S a S' := by
  constructor
  · intro h
    have h' := stypeStep_dual h
    simpa using h'
  · exact stypeStep_dual

/-- Explicit send/receive duality compatibility of protocol steps. -/
theorem stypeStep_send_recv_compat (T : BaseTy) (S : SType) :
    STypeStep (.send T S) (.sendAct T) S ∧
    STypeStep (dual (.send T S)) (.recvAct T) (dual S) :=
  ⟨.send T S, .recv T (dual S)⟩

/-- Explicit selection/branching duality compatibility of protocol steps. -/
theorem stypeStep_select_branch_compat {bs : List (Label × SType)} {l : Label} {S : SType}
    (hl : lookupBranch l bs = some S) :
    STypeStep (.select bs) (.selAct l) S ∧
    STypeStep (dual (.select bs)) (.braAct l) (dual S) :=
  ⟨.select hl, stypeStep_dual (.select hl)⟩

/-- Complete protocol trace acceptance: `AcceptsTrace S tr` holds iff executing the actions in
`tr` drives session type `S` step-by-step to termination `.end`. -/
inductive AcceptsTrace : SType → List TraceAction → Prop where
  -- The empty trace is accepted by `.end`.
  | nil : AcceptsTrace .end []
  -- A step `S --a--> S'` followed by an accepted trace from `S'` is accepted by `S`.
  | cons {S S' : SType} {a : TraceAction} {tr : List TraceAction} :
      STypeStep S a S' → AcceptsTrace S' tr → AcceptsTrace S (a :: tr)

/-- Computable single-step transition function corresponding to `STypeStep`. -/
def stepSType : SType → TraceAction → Option SType
  | .send T S, .sendAct T' => if T = T' then some S else none
  | .recv T S, .recvAct T' => if T = T' then some S else none
  | .select bs, .selAct l => lookupBranch l bs
  | .branch bs, .braAct l => lookupBranch l bs
  | _, _ => none

/-- `stepSType S a = some S'` iff `STypeStep S a S'`. -/
theorem stepSType_eq_some_iff {S S' : SType} {a : TraceAction} :
    stepSType S a = some S' ↔ STypeStep S a S' := by
  constructor
  · intro h
    cases S <;> cases a <;> simp [stepSType] at h
    · rcases h with ⟨rfl, rfl⟩; exact .send _ _
    · rcases h with ⟨rfl, rfl⟩; exact .recv _ _
    · exact .select h
    · exact .branch h
  · intro h
    cases h with
    | send T S => simp [stepSType]
    | recv T S => simp [stepSType]
    | select hl => simp [stepSType, hl]
    | branch hl => simp [stepSType, hl]

/-- Computable Boolean recognizer deciding whether `tr` is a complete protocol trace of `S`. -/
def validTrace : SType → List TraceAction → Bool
  | .end, [] => true
  | S, a :: tr =>
      match stepSType S a with
      | some S' => validTrace S' tr
      | none => false
  | _, [] => false

/-- Soundness and completeness of `validTrace`: `validTrace S tr = true ↔ AcceptsTrace S tr`. -/
theorem validTrace_iff_acceptsTrace (S : SType) (tr : List TraceAction) :
    validTrace S tr = true ↔ AcceptsTrace S tr := by
  induction tr generalizing S with
  | nil =>
      cases S with
      | «end» =>
          simp only [validTrace, true_iff]
          exact .nil
      | send _ _ =>
          simp only [validTrace, Bool.false_eq_true, false_iff]
          intro h; cases h
      | recv _ _ =>
          simp only [validTrace, Bool.false_eq_true, false_iff]
          intro h; cases h
      | select _ =>
          simp only [validTrace, Bool.false_eq_true, false_iff]
          intro h; cases h
      | branch _ =>
          simp only [validTrace, Bool.false_eq_true, false_iff]
          intro h; cases h
  | cons a rest ih =>
      constructor
      · intro h
        have hstep : ∃ S', stepSType S a = some S' ∧ validTrace S' rest = true := by
          cases S with
          | «end» => simp [validTrace, stepSType] at h
          | send T S₁ =>
              simp only [validTrace] at h
              cases hst : stepSType (.send T S₁) a with
              | none => simp [hst] at h
              | some S' => simp [hst] at h; exact ⟨S', rfl, h⟩
          | recv T S₁ =>
              simp only [validTrace] at h
              cases hst : stepSType (.recv T S₁) a with
              | none => simp [hst] at h
              | some S' => simp [hst] at h; exact ⟨S', rfl, h⟩
          | select bs =>
              simp only [validTrace] at h
              cases hst : stepSType (.select bs) a with
              | none => simp [hst] at h
              | some S' => simp [hst] at h; exact ⟨S', rfl, h⟩
          | branch bs =>
              simp only [validTrace] at h
              cases hst : stepSType (.branch bs) a with
              | none => simp [hst] at h
              | some S' => simp [hst] at h; exact ⟨S', rfl, h⟩
        rcases hstep with ⟨S', hst, hv⟩
        exact .cons (stepSType_eq_some_iff.mp hst) ((ih S').mp hv)
      · intro h
        cases h with
        | cons hst htr =>
            have hst' := stepSType_eq_some_iff.mpr hst
            have hvt := (ih _).mpr htr
            cases S <;> simp [validTrace, hst', hvt] at *

/-- **Protocol Trace Duality:** A trace `tr` is accepted by `S` iff its dualized trace
`dualTrace tr` is accepted by `dual S`. -/
theorem dual_acceptsTrace_iff (S : SType) (tr : List TraceAction) :
    AcceptsTrace S tr ↔ AcceptsTrace (dual S) (dualTrace tr) := by
  have fwd : ∀ (S : SType) (tr : List TraceAction),
      AcceptsTrace S tr → AcceptsTrace (dual S) (dualTrace tr) := by
    intro S tr h
    induction h with
    | nil => exact .nil
    | cons hstep _ ih =>
        exact .cons (stypeStep_dual hstep) ih
  constructor
  · exact fwd S tr
  · intro h
    have h' := fwd (dual S) (dualTrace tr) h
    simpa using h'

private theorem sizeBranches_filter_le (ys : List (Label × SType)) (p : Label × SType → Bool) :
    SType.size.sizeBranches (ys.filter p) ≤ SType.size.sizeBranches ys := by
  induction ys with
  | nil => simp [SType.size.sizeBranches]
  | cons y ys' ihy =>
      cases y with
      | mk ly Sy =>
          simp only [List.filter_cons, SType.size.sizeBranches]
          split
          · simp only [SType.size.sizeBranches]; omega
          · omega

private theorem sizeBranches_uniqueBranches_le (xs : List (Label × SType)) :
    SType.size.sizeBranches (uniqueBranches xs) ≤ SType.size.sizeBranches xs := by
  induction xs with
  | nil => simp [uniqueBranches, SType.size.sizeBranches]
  | cons hd tl ih =>
      cases hd with
      | mk l S =>
          simp only [uniqueBranches, SType.size.sizeBranches]
          have hf := sizeBranches_filter_le (uniqueBranches tl) (fun p => decide (p.1 ≠ l))
          omega

mutual
/-- Computable finite enumeration of all complete protocol traces accepted by a binary session
type `S`, filtering shadowed duplicate labels via `uniqueBranches`. -/
def allTraces : SType → List (List TraceAction)
  | .end => [[]]
  | .send T S => (allTraces S).map (fun tr => .sendAct T :: tr)
  | .recv T S => (allTraces S).map (fun tr => .recvAct T :: tr)
  | .select bs => allTracesBranches TraceAction.selAct (uniqueBranches bs)
  | .branch bs => allTracesBranches TraceAction.braAct (uniqueBranches bs)
termination_by S => S.size
decreasing_by
  all_goals simp_wf
  · simp [SType.size]
  · simp [SType.size]
  · simp only [SType.size]
    have := sizeBranches_uniqueBranches_le bs
    omega
  · simp only [SType.size]
    have := sizeBranches_uniqueBranches_le bs
    omega

/-- Enumerates complete protocol traces across a deduplicated list of labeled continuations. -/
def allTracesBranches (mk : Label → TraceAction) :
    List (Label × SType) → List (List TraceAction)
  | [] => []
  | (l, S) :: rest =>
      ((allTraces S).map (fun tr => mk l :: tr)) ++ allTracesBranches mk rest
termination_by bs => SType.size.sizeBranches bs
decreasing_by
  all_goals simp_wf
  · simp only [SType.size.sizeBranches]; omega
  · simp only [SType.size.sizeBranches]; omega
end

private theorem mem_allTracesBranches_iff (mk : Label → TraceAction)
    (bs : List (Label × SType)) (tr : List TraceAction) :
    tr ∈ allTracesBranches mk bs ↔
      ∃ l S tr', (l, S) ∈ bs ∧ tr' ∈ allTraces S ∧ tr = mk l :: tr' := by
  induction bs with
  | nil => simp [allTracesBranches]
  | cons hd tl ih =>
      cases hd with
      | mk l S =>
          simp only [allTracesBranches, List.mem_append, List.mem_map, List.mem_cons, ih]
          constructor
          · rintro (⟨tr', htr', rfl⟩ | ⟨l', S', tr', hmem, htr', rfl⟩)
            · exact ⟨l, S, tr', Or.inl rfl, htr', rfl⟩
            · exact ⟨l', S', tr', Or.inr hmem, htr', rfl⟩
          · rintro ⟨l', S', tr', heq | hmem, htr', rfl⟩
            · injection heq with hl hS
              subst hl; subst hS
              exact Or.inl ⟨tr', htr', rfl⟩
            · exact Or.inr ⟨l', S', tr', hmem, htr', rfl⟩

/-- Exact characterization of `allTraces`: a trace `tr` belongs to `allTraces S` iff
`AcceptsTrace S tr` holds. -/
theorem mem_allTraces_iff_acceptsTrace (S : SType) (tr : List TraceAction) :
    tr ∈ allTraces S ↔ AcceptsTrace S tr := by
  have hmain : ∀ n (S : SType), S.size ≤ n → ∀ tr, tr ∈ allTraces S ↔ AcceptsTrace S tr := by
    intro n
    induction n with
    | zero =>
        intro S hsz
        cases S <;> simp [SType.size] at hsz
    | succ n ih =>
        intro S hsz tr
        cases S with
        | «end» =>
            simp only [allTraces, List.mem_singleton]
            constructor
            · intro h; subst h; exact .nil
            · intro h; cases h with
              | nil => rfl
              | cons hst _ => cases hst
        | send T S' =>
            simp only [SType.size] at hsz
            simp only [allTraces, List.mem_map]
            constructor
            · rintro ⟨tr', htr', rfl⟩
              exact .cons (.send T S') ((ih S' (by omega) tr').mp htr')
            · intro h
              cases h with
              | cons hst htr =>
                  cases hst with
                  | send => exact ⟨_, (ih S' (by omega) _).mpr htr, rfl⟩
        | recv T S' =>
            simp only [SType.size] at hsz
            simp only [allTraces, List.mem_map]
            constructor
            · rintro ⟨tr', htr', rfl⟩
              exact .cons (.recv T S') ((ih S' (by omega) tr').mp htr')
            · intro h
              cases h with
              | cons hst htr =>
                  cases hst with
                  | recv => exact ⟨_, (ih S' (by omega) _).mpr htr, rfl⟩
        | select bs =>
            simp only [SType.size] at hsz
            simp only [allTraces, mem_allTracesBranches_iff]
            constructor
            · rintro ⟨l, S', tr', hmem, htr', rfl⟩
              have hlk : lookupBranch l bs = some S' := (mem_uniqueBranches_iff l S' bs).mp hmem
              have hlt := size_lt_sizeBranches_of_mem (mem_of_lookupBranch_eq_some hlk)
              exact .cons (.select hlk) ((ih S' (by omega) tr').mp htr')
            · intro h
              cases h with
              | @cons _ S' _ tr' hst htr =>
                  cases hst with
                  | @select _ l _ hlk =>
                      have hlt := size_lt_sizeBranches_of_mem (mem_of_lookupBranch_eq_some hlk)
                      have hmem := (mem_uniqueBranches_iff l S' bs).mpr hlk
                      exact ⟨l, S', tr', hmem, (ih S' (by omega) tr').mpr htr, rfl⟩
        | branch bs =>
            simp only [SType.size] at hsz
            simp only [allTraces, mem_allTracesBranches_iff]
            constructor
            · rintro ⟨l, S', tr', hmem, htr', rfl⟩
              have hlk : lookupBranch l bs = some S' := (mem_uniqueBranches_iff l S' bs).mp hmem
              have hlt := size_lt_sizeBranches_of_mem (mem_of_lookupBranch_eq_some hlk)
              exact .cons (.branch hlk) ((ih S' (by omega) tr').mp htr')
            · intro h
              cases h with
              | @cons _ S' _ tr' hst htr =>
                  cases hst with
                  | @branch _ l _ hlk =>
                      have hlt := size_lt_sizeBranches_of_mem (mem_of_lookupBranch_eq_some hlk)
                      have hmem := (mem_uniqueBranches_iff l S' bs).mpr hlk
                      exact ⟨l, S', tr', hmem, (ih S' (by omega) tr').mpr htr, rfl⟩
  exact hmain S.size S (Nat.le_refl _) tr

/-- **Module 1 Flagship Summary (`hvk98_duality_and_protocol_step_compat`):**
Bundles involution duality (`dual (dual S) = S`), injectivity, uniqueness of `.end` as the sole
fixed point, decidable duality (`isDual_iff`), equivalence with inductive `IsDual`, duality
compatibility of every protocol step (`send ↔ recv`, `select ↔ branch`, `end ↔ end`), and exact
complete-trace duality (`dual_acceptsTrace_iff`, `mem_allTraces_iff_acceptsTrace`). -/
theorem hvk98_duality_and_protocol_step_compat :
    (∀ S : SType, dual (dual S) = S) ∧
    (∀ S₁ S₂ : SType, dual S₁ = dual S₂ → S₁ = S₂) ∧
    (∀ S : SType, dual S = S ↔ S = .end) ∧
    (∀ S₁ S₂ : SType, isDual S₁ S₂ = true ↔ S₂ = dual S₁) ∧
    (∀ S₁ S₂ : SType, IsDual S₁ S₂ ↔ S₂ = dual S₁) ∧
    (∀ S S' : SType, ∀ a : TraceAction,
      STypeStep (dual S) a.dual (dual S') ↔ STypeStep S a S') ∧
    (∀ S : SType, ∀ tr : List TraceAction,
      (tr ∈ allTraces S ↔ AcceptsTrace S tr) ∧
      (AcceptsTrace S tr ↔ AcceptsTrace (dual S) (dualTrace tr))) :=
  ⟨dual_dual,
   fun _ _ h => dual_injective h,
   fun _ => dual_eq_self_iff,
   isDual_iff,
   fun _ _ => IsDual_iff_dual_eq,
   fun _ _ _ => stypeStep_dual_iff,
   fun S tr => ⟨mem_allTraces_iff_acceptsTrace S tr, dual_acceptsTrace_iff S tr⟩⟩

end PNP.HVK98SessionTypesDualityCore
