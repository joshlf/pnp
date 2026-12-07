/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Second-Order Elementary Linear Logic (`ELL2`): Syntax, Typing, Subject Reduction, and Stratification

This module formalizes second-order Intuitionistic Multiplicative-Exponential Elementary Linear
Logic (`ELL2`), introduced by Jean-Yves Girard (1998, *Light Linear Logic*, Information and
Computation 143(2), 175–204) and Vincent Danos and Jean-Baptiste Joinet (2003, *Linear Logic and
Elementary Time*, Information and Computation 183(1), 123–137).

For comparison with prior mechanizations of standard Linear Logic (without elementary-time box-depth
stratification or Turing-machine simulation), see Olivier Laurent's Coq `Yalla` library.

## Architecture

1. **Second-Order Elementary Linear Types (`Section 1`):**
   - `ELLTy` with de Bruijn type variables `tvar`, linear implication `lolli` (`A ⊸ B`),
     multiplicative tensor `tensor` (`A ⊗ B`), multiplicative unit `one` (`1`), elementary
     exponential `bang` (`!A`), and second-order universal quantification `forallT` (`∀ α. A`).
   - Parallel type renaming (`renTy`) and substitution (`substTy`) with exact composition laws.
2. **Dual-Context `ELL2` Terms, Substitutions, and Structural Measures (`Section 2`):**
   - `ELLTerm` with linear variables `var`, linear abstraction/application (`lam`/`app`),
     multiplicative pairs and unit (`pair`/`letPair`, `unit`/`letUnit`), second-order abstraction
     and instantiation markers (`tlam`/`tapp`), functorial promotion boxes `box xs body`
     (capturing exponential indices `xs` into a closed box whose internal exponential context is
     empty), and exponential elimination `letBang e t`.
   - Linear renaming (`renLin`), linear substitution (`substLin`), exponential renaming (`renBang`),
     and parallel exponential box substitution (`substBangPar`), plus scoping (`LinScoped`,
     `BoxScoped`) and structural measures (`boxDepth`, `size0`, `fullSize`, `lbCount0`, `commPot0`,
     `commPotAll`, `occBang`, `occLin`).
3. **Dual-Context Affine Linear Typing and Absence of Dereliction & Digging (`Section 3`):**
   - Pointwise linear context splitting `CtxSplit`, empty/singleton predicates `CtxEmpty`/`CtxSingle`,
     capture typing `CaptureTyping`, and dual-context typing `HasType Δ Γ t A` (Girard's affine
     `ELL2` with implicit weakening on linear assumptions at `var`, `unit`, and `box` while strictly
     forbidding linear contraction and preserving `occLin k t ≤ 1`).
   - Stratified level-indexed semantics (`evalLevel`) proving constructively that neither
     dereliction (`!A ⊸ A`, `dereliction_unprovable`) nor digging (`!A ⊸ !!A`,
     `digging_unprovable`) is derivable in `ELL2`.
4. **Operational Semantics, Subject Reduction, & Box-Depth Preservation (`Section 4`):**
   - Small-step reduction `ELLStep` combining the five `β`-rules (`ELLBetaStep`) and the five
     `letBang` commuting conversions (`ELLCommStep`).
   - Proves Subject Reduction (`ellStep_preserves_typing`) and Box-Depth Preservation
     (`ellStep_preserves_boxDepth`). Confluence (`ellStep_confluent`), Unique Normal Forms
     (`ellStep_unique_nf`), elementary normalization (`ell_elementary_normalization_bound`), and
     the unstratified `Tower(n)` separation follow in `PNP.ElementaryLinearLogicNorm`.

All definitions and theorems in this module are constructive over `[propext, Quot.sound]` without
`Classical.choice`.
-/

namespace PNP.ElementaryLinearLogic

/-! ## Section 1: Second-Order Elementary Linear Types (`ELLTy`) -/

/-- Second-order Intuitionistic Multiplicative-Exponential Elementary Linear Logic types
(`ELL2`) with de Bruijn type variables for `∀`. -/
inductive ELLTy : Type where
  -- Second-order type variable at de Bruijn index `idx`.
  | tvar (idx : Nat)
  -- Linear implication `dom ⊸ cod`.
  | lolli (dom cod : ELLTy)
  -- Multiplicative conjunction (tensor product) `fst ⊗ snd`.
  | tensor (fst snd : ELLTy)
  -- Multiplicative unit `1`.
  | one
  -- Stratified elementary exponential `!inner`.
  | bang (inner : ELLTy)
  -- Second-order universal quantifier `∀ α. body` (binds type variable `0`).
  | forallT (body : ELLTy)
  deriving DecidableEq, Repr

/-- Iterated elementary exponential `!^k A` (`bangPow 0 A = A`, `bangPow (k + 1) A = !(!^k A)`). -/
def bangPow : Nat → ELLTy → ELLTy
  | 0, A => A
  | k + 1, A => .bang (bangPow k A)

/-- Lift a de Bruijn renaming function under one binder (`0 ↦ 0`, `i + 1 ↦ ξ i + 1`). -/
def liftRen (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ξ i + 1

/-- Lift a renaming by two binders (`0 ↦ 0`, `1 ↦ 1`, `i + 2 ↦ ξ i + 2`). -/
def liftRen2 (ξ : Nat → Nat) : Nat → Nat :=
  liftRen (liftRen ξ)

/-- Apply a de Bruijn type-variable renaming `ξ` across an `ELLTy`. -/
def renTy (ξ : Nat → Nat) : ELLTy → ELLTy
  | .tvar i => .tvar (ξ i)
  | .lolli A B => .lolli (renTy ξ A) (renTy ξ B)
  | .tensor A B => .tensor (renTy ξ A) (renTy ξ B)
  | .one => .one
  | .bang A => .bang (renTy ξ A)
  | .forallT A => .forallT (renTy (liftRen ξ) A)

/-- Lift a type substitution `σ : Nat → ELLTy` under one `∀` binder. -/
def liftTySubst (σ : Nat → ELLTy) : Nat → ELLTy
  | 0 => .tvar 0
  | i + 1 => renTy (· + 1) (σ i)

/-- Apply a parallel type substitution `σ : Nat → ELLTy` across an `ELLTy`. -/
def substTy (σ : Nat → ELLTy) : ELLTy → ELLTy
  | .tvar i => σ i
  | .lolli A B => .lolli (substTy σ A) (substTy σ B)
  | .tensor A B => .tensor (substTy σ A) (substTy σ B)
  | .one => .one
  | .bang A => .bang (substTy σ A)
  | .forallT A => .forallT (substTy (liftTySubst σ) A)

/-- Single-variable type substitution environment replacing type variable `0` by `U` and
decrementing all higher type variables by `1`. -/
def substTy0Env (U : ELLTy) : Nat → ELLTy
  | 0 => U
  | i + 1 => .tvar i

/-- Instantiate type variable `0` in `A` with `U` (`A[U / α₀]`). -/
def substTy0 (U : ELLTy) (A : ELLTy) : ELLTy :=
  substTy (substTy0Env U) A

/-- Lifting the identity renaming yields the identity function. -/
theorem liftRen_id : liftRen id = id := by
  funext i; cases i <;> rfl

/-- Lifting commutes with renaming composition. -/
theorem liftRen_comp (ξ₁ ξ₂ : Nat → Nat) :
    liftRen (fun i => ξ₂ (ξ₁ i)) = fun i => liftRen ξ₂ (liftRen ξ₁ i) := by
  funext i; cases i <;> rfl

/-- `liftRen2` preserves the identity renaming. -/
theorem liftRen2_id : liftRen2 id = id := by
  simp only [liftRen2, liftRen_id]

/-- `liftRen2` commutes with composition. -/
theorem liftRen2_comp (ξ₁ ξ₂ : Nat → Nat) :
    liftRen2 (fun i => ξ₂ (ξ₁ i)) = fun i => liftRen2 ξ₂ (liftRen2 ξ₁ i) := by
  simp only [liftRen2, liftRen_comp]

/-- Renaming a type by `id` is the identity. -/
theorem renTy_id : ∀ A : ELLTy, renTy id A = A
  | .tvar _ => rfl
  | .lolli A B => by simp only [renTy, renTy_id A, renTy_id B]
  | .tensor A B => by simp only [renTy, renTy_id A, renTy_id B]
  | .one => rfl
  | .bang A => by simp only [renTy, renTy_id A]
  | .forallT A => by simp only [renTy, liftRen_id, renTy_id A]

/-- Composing two type renamings agrees with renaming by their composition. -/
theorem renTy_renTy (ξ₁ ξ₂ : Nat → Nat) :
    ∀ A : ELLTy, renTy ξ₂ (renTy ξ₁ A) = renTy (fun i => ξ₂ (ξ₁ i)) A
  | .tvar _ => rfl
  | .lolli A B => by simp only [renTy, renTy_renTy ξ₁ ξ₂ A, renTy_renTy ξ₁ ξ₂ B]
  | .tensor A B => by simp only [renTy, renTy_renTy ξ₁ ξ₂ A, renTy_renTy ξ₁ ξ₂ B]
  | .one => rfl
  | .bang A => by simp only [renTy, renTy_renTy ξ₁ ξ₂ A]
  | .forallT A => by simp only [renTy, renTy_renTy (liftRen ξ₁) (liftRen ξ₂) A, liftRen_comp]

/-- Type substitution by `.tvar` is the identity. -/
theorem substTy_tvar : ∀ A : ELLTy, substTy .tvar A = A
  | .tvar _ => rfl
  | .lolli A B => by simp only [substTy, substTy_tvar A, substTy_tvar B]
  | .tensor A B => by simp only [substTy, substTy_tvar A, substTy_tvar B]
  | .one => rfl
  | .bang A => by simp only [substTy, substTy_tvar A]
  | .forallT A => by
      have hl : liftTySubst .tvar = .tvar := by funext i; cases i <;> rfl
      simp only [substTy, hl, substTy_tvar A]

/-- Substituting after renaming composes the substitution with the renaming. -/
theorem substTy_renTy (ξ : Nat → Nat) (σ : Nat → ELLTy) :
    ∀ A : ELLTy, substTy σ (renTy ξ A) = substTy (fun i => σ (ξ i)) A
  | .tvar _ => rfl
  | .lolli A B => by simp only [renTy, substTy, substTy_renTy ξ σ A, substTy_renTy ξ σ B]
  | .tensor A B => by simp only [renTy, substTy, substTy_renTy ξ σ A, substTy_renTy ξ σ B]
  | .one => rfl
  | .bang A => by simp only [renTy, substTy, substTy_renTy ξ σ A]
  | .forallT A => by
      have hl : (fun i => liftTySubst σ (liftRen ξ i)) = liftTySubst (fun i => σ (ξ i)) := by
        funext i; cases i <;> rfl
      simp only [renTy, substTy, substTy_renTy (liftRen ξ) (liftTySubst σ) A, hl]

/-- Renaming after substituting renames every output of the substitution. -/
theorem renTy_substTy (σ : Nat → ELLTy) (ξ : Nat → Nat) :
    ∀ A : ELLTy, renTy ξ (substTy σ A) = substTy (fun i => renTy ξ (σ i)) A
  | .tvar _ => rfl
  | .lolli A B => by simp only [renTy, substTy, renTy_substTy σ ξ A, renTy_substTy σ ξ B]
  | .tensor A B => by simp only [renTy, substTy, renTy_substTy σ ξ A, renTy_substTy σ ξ B]
  | .one => rfl
  | .bang A => by simp only [renTy, substTy, renTy_substTy σ ξ A]
  | .forallT A => by
      have hl :
          (fun i => renTy (liftRen ξ) (liftTySubst σ i)) =
            liftTySubst (fun i => renTy ξ (σ i)) := by
        funext i; cases i with | zero => rfl | succ k => simp only [liftTySubst, renTy_renTy]; rfl
      simp only [renTy, substTy, renTy_substTy (liftTySubst σ) (liftRen ξ) A, hl]

/-- Composition of two parallel type substitutions. -/
theorem substTy_substTy (σ₁ σ₂ : Nat → ELLTy) :
    ∀ A : ELLTy, substTy σ₂ (substTy σ₁ A) = substTy (fun i => substTy σ₂ (σ₁ i)) A
  | .tvar _ => rfl
  | .lolli A B => by simp only [substTy, substTy_substTy σ₁ σ₂ A, substTy_substTy σ₁ σ₂ B]
  | .tensor A B => by simp only [substTy, substTy_substTy σ₁ σ₂ A, substTy_substTy σ₁ σ₂ B]
  | .one => rfl
  | .bang A => by simp only [substTy, substTy_substTy σ₁ σ₂ A]
  | .forallT A => by
      have hl :
          (fun i => substTy (liftTySubst σ₂) (liftTySubst σ₁ i)) =
            liftTySubst (fun i => substTy σ₂ (σ₁ i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ k => simp only [liftTySubst, substTy_renTy, renTy_substTy]
      simp only [substTy, substTy_substTy (liftTySubst σ₁) (liftTySubst σ₂) A, hl]

/-- Canceling a `+1` type shift with `substTy0 U`. -/
theorem substTy0_shift (U A : ELLTy) : substTy0 U (renTy (· + 1) A) = A := by
  unfold substTy0; rw [substTy_renTy]; exact substTy_tvar A

/-- `bangPow k` commutes with type renaming. -/
theorem renTy_bangPow (ξ : Nat → Nat) (k : Nat) (A : ELLTy) :
    renTy ξ (bangPow k A) = bangPow k (renTy ξ A) := by
  induction k with | zero => rfl | succ k ih => simp only [bangPow, renTy, ih]

/-- `bangPow k` commutes with type substitution. -/
theorem substTy_bangPow (σ : Nat → ELLTy) (k : Nat) (A : ELLTy) :
    substTy σ (bangPow k A) = bangPow k (substTy σ A) := by
  induction k with | zero => rfl | succ k ih => simp only [bangPow, substTy, ih]

/-- Substituting into a shifted type under `∀` commutes with `substTy0`. -/
theorem substTy_substTy0 (σ : Nat → ELLTy) (U A : ELLTy) :
    substTy σ (substTy0 U A) = substTy0 (substTy σ U) (substTy (liftTySubst σ) A) := by
  unfold substTy0
  rw [substTy_substTy, substTy_substTy]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ k =>
      simp only [substTy0Env, liftTySubst, substTy, substTy_renTy]
      exact (substTy_tvar (σ k)).symm

/-! ## Section 2: Dual-Context `ELL2` Terms, Substitutions, and Structural Measures -/

/-- Dual-context `ELL2` proof terms with explicit box capture lists `xs : List Nat` into the
exponential context `Δ` and `letBang` unboxing. -/
inductive ELLTerm : Type where
  -- Linear variable at de Bruijn index `i` in the linear context `Γ`.
  | var (i : Nat)
  -- Linear abstraction `λ x. t` (binds linear variable `0`).
  | lam (t : ELLTerm)
  -- Linear application `t u`.
  | app (t u : ELLTerm)
  -- Multiplicative pair `⟨t, u⟩`.
  | pair (t u : ELLTerm)
  -- Multiplicative pair elimination `let ⟨x, y⟩ = p in t` (binds linear `0, 1` in `t`).
  | letPair (p t : ELLTerm)
  -- Multiplicative unit `()`.
  | unit
  -- Multiplicative unit elimination `let () = u in t`.
  | letUnit (u t : ELLTerm)
  -- Second-order type abstraction `Λ α. t`.
  | tlam (t : ELLTerm)
  -- Second-order type instantiation `t [A]`.
  | tapp (t : ELLTerm)
  -- Functorial promotion box `![xs] body`: captures exponential variables `xs` from `Δ` as linear
  -- variables `0 .. xs.length - 1` inside `body` with empty inner exponential context `[]`.
  | box (xs : List Nat) (body : ELLTerm)
  -- Exponential elimination `let! d = e in t` (binds exponential variable `0` in `t`).
  | letBang (e t : ELLTerm)
  deriving DecidableEq, Repr

/-- Wrap a term in `k` nested empty boxes (`boxPow 0 t = t`, `boxPow (k + 1) t = box [] (boxPow k t)`). -/
def boxPow : Nat → ELLTerm → ELLTerm
  | 0, t => t
  | k + 1, t => .box [] (boxPow k t)

/-- Maximum box-nesting depth of an `ELLTerm`. -/
def boxDepth : ELLTerm → Nat
  | .var _ | .unit => 0
  | .lam t | .tlam t | .tapp t => boxDepth t
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u =>
      max (boxDepth t) (boxDepth u)
  | .box _ body => boxDepth body + 1

/-- Number of AST nodes strictly at box-depth `0` (each `box xs body` counts as `1`). -/
def size0 : ELLTerm → Nat
  | .var _ | .unit | .box _ _ => 1
  | .lam t | .tlam t | .tapp t => size0 t + 1
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u =>
      size0 t + size0 u + 1

/-- Full syntactic size of an `ELLTerm`, including all box capture lists and nested box bodies. -/
def fullSize : ELLTerm → Nat
  | .var _ | .unit => 1
  | .lam t | .tlam t | .tapp t => fullSize t + 1
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u =>
      fullSize t + fullSize u + 1
  | .box xs body => xs.length + fullSize body + 1

/-- Number of `letBang` nodes strictly at box-depth `0`. -/
def lbCount0 : ELLTerm → Nat
  | .var _ | .unit | .box _ _ => 0
  | .lam t | .tlam t | .tapp t => lbCount0 t
  | .app t u | .pair t u | .letPair t u | .letUnit t u => lbCount0 t + lbCount0 u
  | .letBang e t => lbCount0 e + lbCount0 t + 1

/-- Commuting potential strictly at box-depth `0`, counting `letBang` nodes trapped inside
eliminator head positions (`app`, `letPair`, `letUnit`, `tapp`, `letBang`). -/
def commPot0 : ELLTerm → Nat
  | .var _ | .unit | .box _ _ => 0
  | .lam t | .tlam t => commPot0 t
  | .tapp t => commPot0 t + lbCount0 t
  | .pair t u => commPot0 t + commPot0 u
  | .app t u | .letPair t u | .letUnit t u | .letBang t u =>
      commPot0 t + commPot0 u + lbCount0 t

/-- Total commuting potential across all box-depths (strictly decreases under `ELLCommStep`). -/
def commPotAll : ELLTerm → Nat
  | .var _ | .unit => 0
  | .lam t | .tlam t => commPotAll t
  | .tapp t => commPotAll t + lbCount0 t
  | .pair t u => commPotAll t + commPotAll u
  | .app t u | .letPair t u | .letUnit t u | .letBang t u =>
      commPotAll t + commPotAll u + lbCount0 t
  | .box _ body => commPotAll body

/-- Number of occurrences of exponential variable `k` across all depth-0 `box` capture lists. -/
def occBang (k : Nat) : ELLTerm → Nat
  | .var _ | .unit => 0
  | .lam t | .tlam t | .tapp t => occBang k t
  | .app t u | .pair t u | .letPair t u | .letUnit t u => occBang k t + occBang k u
  | .box xs _ => xs.count k
  | .letBang e t => occBang k e + occBang (k + 1) t

/-- Number of occurrences of linear variable `k` strictly at box-depth `0`. -/
def occLin (k : Nat) : ELLTerm → Nat
  | .var i => if i = k then 1 else 0
  | .unit | .box _ _ => 0
  | .lam t => occLin (k + 1) t
  | .tlam t | .tapp t => occLin k t
  | .app t u | .pair t u | .letUnit t u | .letBang t u => occLin k t + occLin k u
  | .letPair p t => occLin k p + occLin (k + 2) t

/-- All free depth-0 linear variables of `t` are strictly less than `n`. -/
def LinScoped : Nat → ELLTerm → Prop
  | n, .var i => i < n
  | _, .unit | _, .box _ _ => True
  | n, .lam t => LinScoped (n + 1) t
  | n, .tlam t | n, .tapp t => LinScoped n t
  | n, .app t u | n, .pair t u | n, .letUnit t u | n, .letBang t u =>
      LinScoped n t ∧ LinScoped n u
  | n, .letPair p t => LinScoped n p ∧ LinScoped (n + 2) t

/-- Every `box xs body` at any depth inside `t` has `body` linearly scoped by `xs.length`
and recursively `BoxScoped`. -/
def BoxScoped : ELLTerm → Prop
  | .var _ | .unit => True
  | .lam t | .tlam t | .tapp t => BoxScoped t
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u =>
      BoxScoped t ∧ BoxScoped u
  | .box xs body => LinScoped xs.length body ∧ BoxScoped body

/-- Monotonicity of `LinScoped` in the scope bound `n`. -/
theorem LinScoped.mono : ∀ {t : ELLTerm} {n m : Nat}, n ≤ m → LinScoped n t → LinScoped m t
  | .var _, _, _, h, hi => Nat.lt_of_lt_of_le hi h
  | .unit, _, _, _, _ | .box _ _, _, _, _, _ => trivial
  | .lam t, n, m, h, ht => LinScoped.mono (t := t) (n := n + 1) (m := m + 1) (Nat.add_le_add_right h 1) ht
  | .tlam t, _, _, h, ht | .tapp t, _, _, h, ht => LinScoped.mono (t := t) h ht
  | .app t u, _, _, h, ⟨ht, hu⟩ | .pair t u, _, _, h, ⟨ht, hu⟩
  | .letUnit t u, _, _, h, ⟨ht, hu⟩ | .letBang t u, _, _, h, ⟨ht, hu⟩ =>
      ⟨LinScoped.mono (t := t) h ht, LinScoped.mono (t := u) h hu⟩
  | .letPair p t, n, m, h, ⟨hp, ht⟩ =>
      ⟨LinScoped.mono (t := p) h hp,
        LinScoped.mono (t := t) (n := n + 2) (m := m + 2) (Nat.add_le_add_right h 2) ht⟩

/-- Every term has positive `size0`. -/
theorem size0_pos (t : ELLTerm) : 1 ≤ size0 t := by
  cases t <;> simp only [size0] <;> omega

/-- Every term has positive `fullSize`. -/
theorem fullSize_pos (t : ELLTerm) : 1 ≤ fullSize t := by
  cases t <;> simp only [fullSize] <;> omega

/-- `size0 t` never exceeds `fullSize t`. -/
theorem size0_le_fullSize : ∀ t : ELLTerm, size0 t ≤ fullSize t
  | .var _ | .unit => Nat.le_refl 1
  | .lam t | .tlam t | .tapp t => Nat.add_le_add_right (size0_le_fullSize t) 1
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u => by
      have h1 := size0_le_fullSize t; have h2 := size0_le_fullSize u
      simp only [size0, fullSize]; omega
  | .box _ body => by have hb := fullSize_pos body; simp only [size0, fullSize]; omega

/-- `lbCount0 t` is strictly less than `size0 t`. -/
theorem lbCount0_lt_size0 : ∀ t : ELLTerm, lbCount0 t < size0 t
  | .var _ | .unit | .box _ _ => by simp only [lbCount0, size0]; omega
  | .lam t | .tlam t | .tapp t => by have ih := lbCount0_lt_size0 t; simp only [lbCount0, size0]; omega
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u => by
      have h1 := lbCount0_lt_size0 t; have h2 := lbCount0_lt_size0 u
      simp only [lbCount0, size0]; omega

private theorem sq_add_add_one (a b : Nat) :
    a * a + b * b + a ≤ (a + b + 1) * (a + b + 1) := by
  have h1 : (a + b + 1) * (a + b + 1) =
      a * a + b * b + a * b + b * a + 2 * a + 2 * b + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  omega

/-- `commPot0 t` is bounded quadratically by `size0 t * size0 t`. -/
theorem commPot0_le_size0_sq : ∀ t : ELLTerm, commPot0 t ≤ size0 t * size0 t
  | .var _ | .unit | .box _ _ => by simp only [commPot0]; exact Nat.zero_le _
  | .lam t | .tlam t => by
      have ih := commPot0_le_size0_sq t
      have hsq : size0 t * size0 t ≤ (size0 t + 1) * (size0 t + 1) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      simp only [commPot0, size0]; omega
  | .tapp t => by
      have ih := commPot0_le_size0_sq t; have hl := lbCount0_lt_size0 t
      have hsq : (size0 t + 1) * (size0 t + 1) = size0 t * size0 t + 2 * size0 t + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      simp only [commPot0, size0]; omega
  | .pair t u => by
      have h1 := commPot0_le_size0_sq t; have h2 := commPot0_le_size0_sq u
      have hsq := sq_add_add_one (size0 t) (size0 u)
      simp only [commPot0, size0]; omega
  | .app t u | .letPair t u | .letUnit t u | .letBang t u => by
      have h1 := commPot0_le_size0_sq t; have h2 := commPot0_le_size0_sq u
      have hl := lbCount0_lt_size0 t
      have hsq := sq_add_add_one (size0 t) (size0 u)
      simp only [commPot0, size0]; omega

/-- `occBang k t` is bounded by `fullSize t`. -/
theorem occBang_le_fullSize : ∀ (k : Nat) (t : ELLTerm), occBang k t ≤ fullSize t
  | _, .var _ | _, .unit => Nat.zero_le _
  | k, .lam t | k, .tlam t | k, .tapp t => Nat.le_trans (occBang_le_fullSize k t) (Nat.le_succ _)
  | k, .app t u | k, .pair t u | k, .letPair t u | k, .letUnit t u => by
      have h1 := occBang_le_fullSize k t; have h2 := occBang_le_fullSize k u
      simp only [occBang, fullSize]; omega
  | k, .letBang e t => by
      have h1 := occBang_le_fullSize k e; have h2 := occBang_le_fullSize (k + 1) t
      simp only [occBang, fullSize]; omega
  | k, .box xs _ => by
      have hc : xs.count k ≤ xs.length := List.count_le_length
      simp only [occBang, fullSize]; omega

/-! ### Renamings and Substitutions on `ELLTerm` -/

/-- Apply a linear-variable renaming `ξ` at box-depth `0` (does not enter `box` bodies). -/
def renLin (ξ : Nat → Nat) : ELLTerm → ELLTerm
  | .var i => .var (ξ i)
  | .lam t => .lam (renLin (liftRen ξ) t)
  | .app t u => .app (renLin ξ t) (renLin ξ u)
  | .pair t u => .pair (renLin ξ t) (renLin ξ u)
  | .letPair p t => .letPair (renLin ξ p) (renLin (liftRen2 ξ) t)
  | .unit => .unit
  | .letUnit u t => .letUnit (renLin ξ u) (renLin ξ t)
  | .tlam t => .tlam (renLin ξ t)
  | .tapp t => .tapp (renLin ξ t)
  | .box xs body => .box xs body
  | .letBang e t => .letBang (renLin ξ e) (renLin ξ t)

/-- Apply an exponential-variable renaming `ξ` at box-depth `0` (updates `box` capture lists
without entering `box` bodies). -/
def renBang (ξ : Nat → Nat) : ELLTerm → ELLTerm
  | .var i => .var i
  | .lam t => .lam (renBang ξ t)
  | .app t u => .app (renBang ξ t) (renBang ξ u)
  | .pair t u => .pair (renBang ξ t) (renBang ξ u)
  | .letPair p t => .letPair (renBang ξ p) (renBang ξ t)
  | .unit => .unit
  | .letUnit u t => .letUnit (renBang ξ u) (renBang ξ t)
  | .tlam t => .tlam (renBang ξ t)
  | .tapp t => .tapp (renBang ξ t)
  | .box xs body => .box (xs.map ξ) body
  | .letBang e t => .letBang (renBang ξ e) (renBang (liftRen ξ) t)

/-- Lift a linear substitution under one linear binder. -/
def liftLinSubst (ρ : Nat → ELLTerm) : Nat → ELLTerm
  | 0 => .var 0
  | i + 1 => renLin (· + 1) (ρ i)

/-- Lift a linear substitution under two linear binders (`letPair`). -/
def liftLinSubst2 (ρ : Nat → ELLTerm) : Nat → ELLTerm :=
  liftLinSubst (liftLinSubst ρ)

/-- Shift exponential variables inside every image of a linear substitution by `+1`. -/
def shiftBangLinSubst (ρ : Nat → ELLTerm) : Nat → ELLTerm :=
  fun i => renBang (· + 1) (ρ i)

/-- Apply a parallel linear substitution `ρ : Nat → ELLTerm` at box-depth `0` (does not enter
`box` bodies). -/
def substLin (ρ : Nat → ELLTerm) : ELLTerm → ELLTerm
  | .var i => ρ i
  | .lam t => .lam (substLin (liftLinSubst ρ) t)
  | .app t u => .app (substLin ρ t) (substLin ρ u)
  | .pair t u => .pair (substLin ρ t) (substLin ρ u)
  | .letPair p t => .letPair (substLin ρ p) (substLin (liftLinSubst2 ρ) t)
  | .unit => .unit
  | .letUnit u t => .letUnit (substLin ρ u) (substLin ρ t)
  | .tlam t => .tlam (substLin ρ t)
  | .tapp t => .tapp (substLin ρ t)
  | .box xs body => .box xs body
  | .letBang e t => .letBang (substLin ρ e) (substLin (shiftBangLinSubst ρ) t)

/-- Single linear substitution environment `0 ↦ u`, `i + 1 ↦ var i`. -/
def substLin0Env (u : ELLTerm) : Nat → ELLTerm
  | 0 => u
  | i + 1 => .var i

/-- Substitute `u` for linear variable `0` in `t`. -/
def substLin0 (u t : ELLTerm) : ELLTerm :=
  substLin (substLin0Env u) t

/-- Double linear substitution environment `0 ↦ u`, `1 ↦ v`, `i + 2 ↦ var i` (for `letPair`). -/
def substLin01Env (u v : ELLTerm) : Nat → ELLTerm
  | 0 => u
  | 1 => v
  | i + 2 => .var i

/-- Substitute `u` for linear variable `0` and `v` for linear variable `1` in `t`. -/
def substLin01 (u v t : ELLTerm) : ELLTerm :=
  substLin (substLin01Env u v) t

/-- Expand a box capture list `ys` under a parallel exponential substitution
`θ : Nat → Sum Nat (List Nat × ELLTerm)`. Returns `(newCaptureList, linearSubstList, nextOffset)`. -/
def expandBangListAux (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    Nat → List Nat → List Nat × List ELLTerm × Nat
  | off, [] => ([], [], off)
  | off, y :: ys =>
      match θ y with
      | .inl y' =>
          let (ys', σ, offFin) := expandBangListAux θ (off + 1) ys
          (y' :: ys', .var off :: σ, offFin)
      | .inr (xs, body) =>
          let (ys', σ, offFin) := expandBangListAux θ (off + xs.length) ys
          (xs ++ ys', renLin (· + off) body :: σ, offFin)

/-- Build the linear substitution function from a list `σ`, defaulting out-of-range indices to
`.var i`. -/
def listToLinSubst (σ : List ELLTerm) : Nat → ELLTerm :=
  fun i => σ[i]?.getD (.var i)

/-- Lift a parallel exponential substitution under one `letBang` binder. -/
def liftBangSubst (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    Nat → Sum Nat (List Nat × ELLTerm)
  | 0 => .inl 0
  | k + 1 =>
      match θ k with
      | .inl y => .inl (y + 1)
      | .inr (xs, body) => .inr (xs.map (· + 1), body)

/-- Apply a parallel exponential substitution `θ` at box-depth `0`, expanding every depth-0
`box ys body` by splicing capture lists and linearly substituting box bodies. -/
def substBangPar (θ : Nat → Sum Nat (List Nat × ELLTerm)) : ELLTerm → ELLTerm
  | .var i => .var i
  | .lam t => .lam (substBangPar θ t)
  | .app t u => .app (substBangPar θ t) (substBangPar θ u)
  | .pair t u => .pair (substBangPar θ t) (substBangPar θ u)
  | .letPair p t => .letPair (substBangPar θ p) (substBangPar θ t)
  | .unit => .unit
  | .letUnit u t => .letUnit (substBangPar θ u) (substBangPar θ t)
  | .tlam t => .tlam (substBangPar θ t)
  | .tapp t => .tapp (substBangPar θ t)
  | .box ys body =>
      let (ys', σ, _) := expandBangListAux θ 0 ys
      .box ys' (substLin (listToLinSubst σ) body)
  | .letBang e t => .letBang (substBangPar θ e) (substBangPar (liftBangSubst θ) t)

/-- Single exponential substitution environment replacing exponential variable `0` with
`(xs, body)` and decrementing all higher exponential variables by `1`. -/
def substBang0Env (xs : List Nat) (body : ELLTerm) : Nat → Sum Nat (List Nat × ELLTerm)
  | 0 => .inr (xs, body)
  | k + 1 => .inl k

/-- Substitute `(xs, body)` for exponential variable `0` in `t`. -/
def substBang0 (xs : List Nat) (body t : ELLTerm) : ELLTerm :=
  substBangPar (substBang0Env xs body) t

/-! ### Renaming, Substitution, Scoping, and Measure Laws -/

/-- `renLin id` is the identity on terms. -/
theorem renLin_id : ∀ t : ELLTerm, renLin id t = t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by simp only [renLin, liftRen_id, renLin_id t]
  | .tlam t | .tapp t => by simp only [renLin, renLin_id t]
  | .app t u | .pair t u | .letUnit t u | .letBang t u => by
      simp only [renLin, renLin_id t, renLin_id u]
  | .letPair p t => by simp only [renLin, liftRen2_id, renLin_id p, renLin_id t]

/-- Composition law for `renLin`. -/
theorem renLin_renLin (ξ₁ ξ₂ : Nat → Nat) :
    ∀ t : ELLTerm, renLin ξ₂ (renLin ξ₁ t) = renLin (fun i => ξ₂ (ξ₁ i)) t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by simp only [renLin, renLin_renLin (liftRen ξ₁) (liftRen ξ₂) t, liftRen_comp]
  | .tlam t | .tapp t => by simp only [renLin, renLin_renLin ξ₁ ξ₂ t]
  | .app t u | .pair t u | .letUnit t u | .letBang t u => by
      simp only [renLin, renLin_renLin ξ₁ ξ₂ t, renLin_renLin ξ₁ ξ₂ u]
  | .letPair p t => by
      simp only [renLin, renLin_renLin ξ₁ ξ₂ p, renLin_renLin (liftRen2 ξ₁) (liftRen2 ξ₂) t,
        liftRen2_comp]

/-- `renBang id` is the identity on terms. -/
theorem renBang_id : ∀ t : ELLTerm, renBang id t = t
  | .var _ | .unit => rfl
  | .lam t | .tlam t | .tapp t => by simp only [renBang, renBang_id t]
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, renBang_id t, renBang_id u]
  | .box _ _ => by simp only [renBang, List.map_id]
  | .letBang e t => by simp only [renBang, liftRen_id, renBang_id e, renBang_id t]

/-- Composition law for `renBang`. -/
theorem renBang_renBang (ξ₁ ξ₂ : Nat → Nat) :
    ∀ t : ELLTerm, renBang ξ₂ (renBang ξ₁ t) = renBang (fun i => ξ₂ (ξ₁ i)) t
  | .var _ | .unit => rfl
  | .lam t | .tlam t | .tapp t => by simp only [renBang, renBang_renBang ξ₁ ξ₂ t]
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, renBang_renBang ξ₁ ξ₂ t, renBang_renBang ξ₁ ξ₂ u]
  | .box _ _ => by simp only [renBang, List.map_map]; rfl
  | .letBang e t => by
      simp only [renBang, renBang_renBang ξ₁ ξ₂ e, renBang_renBang (liftRen ξ₁) (liftRen ξ₂) t,
        liftRen_comp]

/-- Linear renaming commutes with exponential renaming. -/
theorem renLin_renBang (ξL ξB : Nat → Nat) :
    ∀ t : ELLTerm, renLin ξL (renBang ξB t) = renBang ξB (renLin ξL t)
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by simp only [renLin, renBang, renLin_renBang (liftRen ξL) ξB t]
  | .tlam t | .tapp t => by simp only [renLin, renBang, renLin_renBang ξL ξB t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [renLin, renBang, renLin_renBang ξL ξB t, renLin_renBang ξL ξB u]
  | .letPair p t => by
      simp only [renLin, renBang, renLin_renBang ξL ξB p, renLin_renBang (liftRen2 ξL) ξB t]
  | .letBang e t => by
      simp only [renLin, renBang, renLin_renBang ξL ξB e, renLin_renBang ξL (liftRen ξB) t]

/-- `substLin .var` is the identity on terms. -/
theorem substLin_var : ∀ t : ELLTerm, substLin .var t = t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by
      have hl : liftLinSubst .var = .var := by funext i; cases i <;> rfl
      simp only [substLin, hl, substLin_var t]
  | .tlam t | .tapp t => by simp only [substLin, substLin_var t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [substLin, substLin_var t, substLin_var u]
  | .letPair p t => by
      have hl : liftLinSubst2 .var = .var := by
        funext i; cases i with | zero => rfl | succ k => cases k <;> rfl
      simp only [substLin, hl, substLin_var p, substLin_var t]
  | .letBang e t => by
      have hs : shiftBangLinSubst .var = .var := rfl
      simp only [substLin, hs, substLin_var e, substLin_var t]

/-- `substLin` agrees on linearly scoped terms when two substitutions agree on `< n`. -/
theorem substLin_congr_scoped :
    ∀ {t : ELLTerm} {n : Nat} {ρ₁ ρ₂ : Nat → ELLTerm},
      LinScoped n t → (∀ i < n, ρ₁ i = ρ₂ i) → substLin ρ₁ t = substLin ρ₂ t
  | .var i, _, _, _, hi, heq => heq i hi
  | .unit, _, _, _, _, _ | .box _ _, _, _, _, _, _ => rfl
  | .lam t, _, _, _, ht, heq => by
      simp only [substLin]
      refine congrArg ELLTerm.lam (substLin_congr_scoped ht fun i hi => ?_)
      cases i with
      | zero => rfl
      | succ k => exact congrArg (renLin (· + 1)) (heq k (by omega))
  | .tlam t, _, _, _, ht, heq => congrArg ELLTerm.tlam (substLin_congr_scoped ht heq)
  | .tapp t, _, _, _, ht, heq => congrArg ELLTerm.tapp (substLin_congr_scoped ht heq)
  | .app t u, _, _, _, ⟨ht, hu⟩, heq => by
      simp only [substLin, substLin_congr_scoped ht heq, substLin_congr_scoped hu heq]
  | .pair t u, _, _, _, ⟨ht, hu⟩, heq => by
      simp only [substLin, substLin_congr_scoped ht heq, substLin_congr_scoped hu heq]
  | .letUnit u t, _, _, _, ⟨hu, ht⟩, heq => by
      simp only [substLin, substLin_congr_scoped hu heq, substLin_congr_scoped ht heq]
  | .letPair p t, _, _, _, ⟨hp, ht⟩, heq => by
      simp only [substLin, substLin_congr_scoped hp heq]
      refine congrArg (ELLTerm.letPair _) (substLin_congr_scoped ht fun i hi => ?_)
      cases i with
      | zero => rfl
      | succ k =>
          cases k with
          | zero => rfl
          | succ j =>
              simp only [liftLinSubst2, liftLinSubst]
              exact congrArg (fun x => renLin (· + 1) (renLin (· + 1) x)) (heq j (by omega))
  | .letBang e t, _, _, _, ⟨he, ht⟩, heq => by
      simp only [substLin, substLin_congr_scoped he heq]
      exact congrArg (ELLTerm.letBang _)
        (substLin_congr_scoped ht fun i hi => congrArg (renBang (· + 1)) (heq i hi))

/-- `substLin` after `renLin` composes the substitution with the renaming. -/
theorem substLin_renLin (ξ : Nat → Nat) (ρ : Nat → ELLTerm) :
    ∀ t : ELLTerm, substLin ρ (renLin ξ t) = substLin (fun i => ρ (ξ i)) t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by
      have hl : (fun i => liftLinSubst ρ (liftRen ξ i)) = liftLinSubst (fun i => ρ (ξ i)) := by
        funext i; cases i <;> rfl
      simp only [renLin, substLin, substLin_renLin (liftRen ξ) (liftLinSubst ρ) t, hl]
  | .tlam t | .tapp t => by simp only [renLin, substLin, substLin_renLin ξ ρ t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [renLin, substLin, substLin_renLin ξ ρ t, substLin_renLin ξ ρ u]
  | .letPair p t => by
      have hl : (fun i => liftLinSubst2 ρ (liftRen2 ξ i)) =
          liftLinSubst2 (fun i => ρ (ξ i)) := by
        funext i; cases i with | zero => rfl | succ k => cases k <;> rfl
      simp only [renLin, substLin, substLin_renLin ξ ρ p,
        substLin_renLin (liftRen2 ξ) (liftLinSubst2 ρ) t, hl]
  | .letBang e t => by
      have hs : (fun i => shiftBangLinSubst ρ (ξ i)) = shiftBangLinSubst (fun i => ρ (ξ i)) := rfl
      simp only [renLin, substLin, substLin_renLin ξ ρ e,
        substLin_renLin ξ (shiftBangLinSubst ρ) t, hs]

/-- `renLin` after `substLin` renames every output of the substitution. -/
theorem renLin_substLin (ρ : Nat → ELLTerm) (ξ : Nat → Nat) :
    ∀ t : ELLTerm, renLin ξ (substLin ρ t) = substLin (fun i => renLin ξ (ρ i)) t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by
      have hl : (fun i => renLin (liftRen ξ) (liftLinSubst ρ i)) =
          liftLinSubst (fun i => renLin ξ (ρ i)) := by
        funext i; cases i with | zero => rfl | succ k => simp only [liftLinSubst, renLin_renLin]; rfl
      simp only [renLin, substLin, renLin_substLin (liftLinSubst ρ) (liftRen ξ) t, hl]
  | .tlam t | .tapp t => by simp only [renLin, substLin, renLin_substLin ρ ξ t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [renLin, substLin, renLin_substLin ρ ξ t, renLin_substLin ρ ξ u]
  | .letPair p t => by
      have hl : (fun i => renLin (liftRen2 ξ) (liftLinSubst2 ρ i)) =
          liftLinSubst2 (fun i => renLin ξ (ρ i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ j => simp only [liftLinSubst2, liftLinSubst, renLin_renLin]; rfl
      simp only [renLin, substLin, renLin_substLin ρ ξ p,
        renLin_substLin (liftLinSubst2 ρ) (liftRen2 ξ) t, hl]
  | .letBang e t => by
      have hs : (fun i => renLin ξ (shiftBangLinSubst ρ i)) =
          shiftBangLinSubst (fun i => renLin ξ (ρ i)) := by
        funext i; exact renLin_renBang ξ (· + 1) (ρ i)
      simp only [renLin, substLin, renLin_substLin ρ ξ e,
        renLin_substLin (shiftBangLinSubst ρ) ξ t, hs]

/-- `renBang` distributes through `substLin`. -/
theorem renBang_substLin (ρ : Nat → ELLTerm) (ξ : Nat → Nat) :
    ∀ t : ELLTerm, renBang ξ (substLin ρ t) = substLin (fun i => renBang ξ (ρ i)) (renBang ξ t)
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by
      have hl : (fun i => renBang ξ (liftLinSubst ρ i)) =
          liftLinSubst (fun i => renBang ξ (ρ i)) := by
        funext i; cases i with | zero => rfl | succ k => exact (renLin_renBang (· + 1) ξ (ρ k)).symm
      simp only [renBang, substLin, renBang_substLin (liftLinSubst ρ) ξ t, hl]
  | .tlam t | .tapp t => by simp only [renBang, substLin, renBang_substLin ρ ξ t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [renBang, substLin, renBang_substLin ρ ξ t, renBang_substLin ρ ξ u]
  | .letPair p t => by
      have hl : (fun i => renBang ξ (liftLinSubst2 ρ i)) =
          liftLinSubst2 (fun i => renBang ξ (ρ i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ j => simp only [liftLinSubst2, liftLinSubst, ← renLin_renBang]
      simp only [renBang, substLin, renBang_substLin ρ ξ p,
        renBang_substLin (liftLinSubst2 ρ) ξ t, hl]
  | .letBang e t => by
      have hs : (fun i => renBang (liftRen ξ) (shiftBangLinSubst ρ i)) =
          shiftBangLinSubst (fun i => renBang ξ (ρ i)) := by
        funext i; simp only [shiftBangLinSubst, renBang_renBang]; rfl
      simp only [renBang, substLin, renBang_substLin ρ ξ e,
        renBang_substLin (shiftBangLinSubst ρ) (liftRen ξ) t, hs]

/-- Composition law for parallel linear substitutions `substLin`. -/
theorem substLin_substLin (ρ₁ ρ₂ : Nat → ELLTerm) :
    ∀ t : ELLTerm, substLin ρ₂ (substLin ρ₁ t) = substLin (fun i => substLin ρ₂ (ρ₁ i)) t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by
      have hl : (fun i => substLin (liftLinSubst ρ₂) (liftLinSubst ρ₁ i)) =
          liftLinSubst (fun i => substLin ρ₂ (ρ₁ i)) := by
        funext i; cases i with | zero => rfl | succ k => simp only [liftLinSubst, substLin_renLin, renLin_substLin]
      simp only [substLin, substLin_substLin (liftLinSubst ρ₁) (liftLinSubst ρ₂) t, hl]
  | .tlam t | .tapp t => by simp only [substLin, substLin_substLin ρ₁ ρ₂ t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [substLin, substLin_substLin ρ₁ ρ₂ t, substLin_substLin ρ₁ ρ₂ u]
  | .letPair p t => by
      have hl : (fun i => substLin (liftLinSubst2 ρ₂) (liftLinSubst2 ρ₁ i)) =
          liftLinSubst2 (fun i => substLin ρ₂ (ρ₁ i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ k =>
            cases k with
            | zero => rfl
            | succ j => simp only [liftLinSubst2, liftLinSubst, substLin_renLin, renLin_substLin]
      simp only [substLin, substLin_substLin ρ₁ ρ₂ p,
        substLin_substLin (liftLinSubst2 ρ₁) (liftLinSubst2 ρ₂) t, hl]
  | .letBang e t => by
      have hs : (fun i => substLin (shiftBangLinSubst ρ₂) (shiftBangLinSubst ρ₁ i)) =
          shiftBangLinSubst (fun i => substLin ρ₂ (ρ₁ i)) := by
        funext i; simp only [shiftBangLinSubst]; exact (renBang_substLin ρ₂ (· + 1) (ρ₁ i)).symm
      simp only [substLin, substLin_substLin ρ₁ ρ₂ e,
        substLin_substLin (shiftBangLinSubst ρ₁) (shiftBangLinSubst ρ₂) t, hs]

/-- `renLin` preserves `LinScoped` when `ξ` maps `< n` into `< m`. -/
theorem renLin_linScoped :
    ∀ {t : ELLTerm} {n m : Nat} {ξ : Nat → Nat},
      (∀ i < n, ξ i < m) → LinScoped n t → LinScoped m (renLin ξ t)
  | .var i, _, _, _, hξ, hi => hξ i hi
  | .unit, _, _, _, _, _ | .box _ _, _, _, _, _, _ => trivial
  | .lam t, n, m, ξ, hξ, ht =>
      renLin_linScoped (t := t) (n := n + 1) (m := m + 1) (ξ := liftRen ξ)
        (fun i hi => by
          cases i with
          | zero => exact Nat.zero_lt_succ m
          | succ k => exact Nat.succ_lt_succ (hξ k (by omega))) ht
  | .tlam t, _, _, _, hξ, ht | .tapp t, _, _, _, hξ, ht => renLin_linScoped (t := t) hξ ht
  | .app t u, _, _, _, hξ, ⟨ht, hu⟩ | .pair t u, _, _, _, hξ, ⟨ht, hu⟩
  | .letUnit t u, _, _, _, hξ, ⟨ht, hu⟩ | .letBang t u, _, _, _, hξ, ⟨ht, hu⟩ =>
      ⟨renLin_linScoped (t := t) hξ ht, renLin_linScoped (t := u) hξ hu⟩
  | .letPair p t, n, m, ξ, hξ, ⟨hp, ht⟩ =>
      ⟨renLin_linScoped (t := p) hξ hp,
        renLin_linScoped (t := t) (n := n + 2) (m := m + 2) (ξ := liftRen2 ξ)
          (fun i hi => by
            cases i with
            | zero => exact Nat.zero_lt_succ _
            | succ k =>
                cases k with
                | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
                | succ j => exact Nat.succ_lt_succ (Nat.succ_lt_succ (hξ j (by omega)))) ht⟩

/-- `renBang` preserves `LinScoped`. -/
theorem renBang_linScoped :
    ∀ {t : ELLTerm} {n : Nat} {ξ : Nat → Nat}, LinScoped n t → LinScoped n (renBang ξ t)
  | .var _, _, _, hi => hi
  | .unit, _, _, _ | .box _ _, _, _, _ => trivial
  | .lam t, _, _, ht | .tlam t, _, _, ht | .tapp t, _, _, ht => renBang_linScoped (t := t) ht
  | .app t u, _, _, ⟨ht, hu⟩ | .pair t u, _, _, ⟨ht, hu⟩ | .letUnit t u, _, _, ⟨ht, hu⟩
  | .letBang t u, _, _, ⟨ht, hu⟩ | .letPair t u, _, _, ⟨ht, hu⟩ =>
      ⟨renBang_linScoped (t := t) ht, renBang_linScoped (t := u) hu⟩

/-- `substLin` preserves `LinScoped` when every `ρ i` (`i < n`) is `LinScoped m`. -/
theorem substLin_linScoped :
    ∀ {t : ELLTerm} {n m : Nat} {ρ : Nat → ELLTerm},
      (∀ i < n, LinScoped m (ρ i)) → LinScoped n t → LinScoped m (substLin ρ t)
  | .var i, _, _, _, hρ, hi => hρ i hi
  | .unit, _, _, _, _, _ | .box _ _, _, _, _, _, _ => trivial
  | .lam t, n, m, ρ, hρ, ht =>
      substLin_linScoped (t := t) (n := n + 1) (m := m + 1) (ρ := liftLinSubst ρ)
        (fun i hi => by
          cases i with
          | zero => exact Nat.zero_lt_succ m
          | succ k => exact renLin_linScoped (fun _ hj => Nat.succ_lt_succ hj) (hρ k (by omega))) ht
  | .tlam t, _, _, _, hρ, ht | .tapp t, _, _, _, hρ, ht => substLin_linScoped (t := t) hρ ht
  | .app t u, _, _, _, hρ, ⟨ht, hu⟩ | .pair t u, _, _, _, hρ, ⟨ht, hu⟩
  | .letUnit t u, _, _, _, hρ, ⟨ht, hu⟩ =>
      ⟨substLin_linScoped (t := t) hρ ht, substLin_linScoped (t := u) hρ hu⟩
  | .letBang e t, _, _, _, hρ, ⟨he, ht⟩ =>
      ⟨substLin_linScoped (t := e) hρ he,
        substLin_linScoped (t := t) (fun i hi => renBang_linScoped (hρ i hi)) ht⟩
  | .letPair p t, n, m, ρ, hρ, ⟨hp, ht⟩ =>
      ⟨substLin_linScoped (t := p) hρ hp,
        substLin_linScoped (t := t) (n := n + 2) (m := m + 2) (ρ := liftLinSubst2 ρ)
          (fun i hi => by
            cases i with
            | zero => exact Nat.zero_lt_succ _
            | succ k =>
                cases k with
                | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
                | succ j =>
                    simp only [liftLinSubst2, liftLinSubst]
                    exact renLin_linScoped (fun _ h1 => Nat.succ_lt_succ h1)
                      (renLin_linScoped (fun _ h2 => Nat.succ_lt_succ h2) (hρ j (by omega)))) ht⟩

/-- `renLin` preserves `BoxScoped`. -/
theorem renLin_boxScoped : ∀ {t : ELLTerm} {ξ : Nat → Nat}, BoxScoped t → BoxScoped (renLin ξ t)
  | .var _, _, _ | .unit, _, _ => trivial
  | .box _ _, _, h => h
  | .lam t, _, h | .tlam t, _, h | .tapp t, _, h => renLin_boxScoped (t := t) h
  | .app t u, _, ⟨h1, h2⟩ | .pair t u, _, ⟨h1, h2⟩ | .letPair t u, _, ⟨h1, h2⟩
  | .letUnit t u, _, ⟨h1, h2⟩ | .letBang t u, _, ⟨h1, h2⟩ =>
      ⟨renLin_boxScoped (t := t) h1, renLin_boxScoped (t := u) h2⟩

/-- `renBang` preserves `BoxScoped`. -/
theorem renBang_boxScoped : ∀ {t : ELLTerm} {ξ : Nat → Nat}, BoxScoped t → BoxScoped (renBang ξ t)
  | .var _, _, _ | .unit, _, _ => trivial
  | .box _ _, _, ⟨hl, hb⟩ => by simp only [renBang, BoxScoped, List.length_map]; exact ⟨hl, hb⟩
  | .lam t, _, h | .tlam t, _, h | .tapp t, _, h => renBang_boxScoped (t := t) h
  | .app t u, _, ⟨h1, h2⟩ | .pair t u, _, ⟨h1, h2⟩ | .letPair t u, _, ⟨h1, h2⟩
  | .letUnit t u, _, ⟨h1, h2⟩ | .letBang t u, _, ⟨h1, h2⟩ =>
      ⟨renBang_boxScoped (t := t) h1, renBang_boxScoped (t := u) h2⟩

/-- `substLin` preserves `BoxScoped` when every `ρ i` is `BoxScoped`. -/
theorem substLin_boxScoped :
    ∀ {t : ELLTerm} {ρ : Nat → ELLTerm}, (∀ i, BoxScoped (ρ i)) → BoxScoped t → BoxScoped (substLin ρ t)
  | .var i, _, hρ, _ => hρ i
  | .unit, _, _, _ => trivial
  | .box _ _, _, _, h => h
  | .lam t, _, hρ, h =>
      substLin_boxScoped (t := t)
        (fun i => by cases i with | zero => trivial | succ k => exact renLin_boxScoped (hρ k)) h
  | .tlam t, _, hρ, h | .tapp t, _, hρ, h => substLin_boxScoped (t := t) hρ h
  | .app t u, _, hρ, ⟨h1, h2⟩ | .pair t u, _, hρ, ⟨h1, h2⟩ | .letUnit t u, _, hρ, ⟨h1, h2⟩ =>
      ⟨substLin_boxScoped (t := t) hρ h1, substLin_boxScoped (t := u) hρ h2⟩
  | .letBang e t, _, hρ, ⟨h1, h2⟩ =>
      ⟨substLin_boxScoped (t := e) hρ h1,
        substLin_boxScoped (t := t) (fun i => renBang_boxScoped (hρ i)) h2⟩
  | .letPair p t, _, hρ, ⟨h1, h2⟩ =>
      ⟨substLin_boxScoped (t := p) hρ h1,
        substLin_boxScoped (t := t) (fun i => by
          cases i with
          | zero => trivial
          | succ k =>
              cases k with
              | zero => trivial
              | succ j => exact renLin_boxScoped (renLin_boxScoped (hρ j))) h2⟩

/-- `expandBangListAux` shifts cleanly by an additive offset `off`. -/
theorem expandBangListAux_shift (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ (off : Nat) (ys : List Nat),
      let r0 := expandBangListAux θ 0 ys
      let r := expandBangListAux θ off ys
      r.1 = r0.1 ∧ r.2.1 = r0.2.1.map (renLin (· + off)) ∧ r.2.2 = r0.2.2 + off
  | off, [] => by simp only [expandBangListAux, List.map_nil, Nat.zero_add, and_self]
  | off, y :: ys => by
      simp only [expandBangListAux, Nat.zero_add]
      cases h : θ y with
      | inl y' =>
          have ih1 := expandBangListAux_shift θ (off + 1) ys
          have ih0 := expandBangListAux_shift θ 1 ys
          have h1a := ih1.1; have h1b := ih1.2.1; have h1c := ih1.2.2
          have h0a := ih0.1; have h0b := ih0.2.1; have h0c := ih0.2.2
          simp only [h1a, h0a, h1b, h0b, h1c, h0c, List.map_cons, List.map_map, renLin]
          refine ⟨trivial, ?_, by omega⟩
          refine congrArg₂_cons (congrArg ELLTerm.var (by omega)) ?_
          congr 1; funext t; simp only [Function.comp_apply, renLin_renLin]
          congr 1; funext i; omega
      | inr p =>
          rcases p with ⟨xs, body⟩
          have ih1 := expandBangListAux_shift θ (off + xs.length) ys
          have ih0 := expandBangListAux_shift θ xs.length ys
          have h1a := ih1.1; have h1b := ih1.2.1; have h1c := ih1.2.2
          have h0a := ih0.1; have h0b := ih0.2.1; have h0c := ih0.2.2
          simp only [h1a, h0a, h1b, h0b, h1c, h0c, List.map_cons, List.map_map]
          refine ⟨trivial, ?_, by omega⟩
          refine congrArg₂_cons ?_ ?_
          · rw [renLin_renLin]
            exact congrArg (fun f => renLin f body) (funext fun i => by omega)
          · congr 1; funext t; simp only [Function.comp_apply, renLin_renLin]
            congr 1; funext i; omega
where
  congrArg₂_cons {α : Type} {a b : α} {l₁ l₂ : List α} (h1 : a = b) (h2 : l₁ = l₂) :
      a :: l₁ = b :: l₂ := by rw [h1, h2]

/-- Length and offset invariants for `expandBangListAux`. -/
theorem expandBangListAux_lengths (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ (off : Nat) (ys : List Nat),
      let r := expandBangListAux θ off ys
      r.2.1.length = ys.length ∧ r.2.2 = off + r.1.length
  | off, [] => by simp only [expandBangListAux, List.length_nil, Nat.add_zero, and_self]
  | off, y :: ys => by
      simp only [expandBangListAux]
      cases h : θ y with
      | inl _ =>
          dsimp only
          have ih := expandBangListAux_lengths θ (off + 1) ys
          rcases hr : expandBangListAux θ (off + 1) ys with ⟨a, b, c⟩
          rw [hr] at ih
          dsimp only at ih ⊢
          simp only [List.length_cons]
          exact ⟨congrArg (· + 1) ih.1, by have := ih.2; omega⟩
      | inr p =>
          rcases p with ⟨xs, body⟩
          dsimp only
          have ih := expandBangListAux_lengths θ (off + xs.length) ys
          rcases hr : expandBangListAux θ (off + xs.length) ys with ⟨a, b, c⟩
          rw [hr] at ih
          dsimp only at ih ⊢
          simp only [List.length_cons, List.length_append]
          exact ⟨congrArg (· + 1) ih.1, by have := ih.2; omega⟩

private theorem listToLinSubst_cons_succ {a : ELLTerm} {bs : List ELLTerm} {k : Nat}
    (hk : k < bs.length) : listToLinSubst (a :: bs) (k + 1) = listToLinSubst bs k := by
  simp only [listToLinSubst, List.getElem?_cons_succ]
  cases h : bs[k]? with
  | none => exfalso; have := List.getElem?_eq_none_iff.mp h; omega
  | some _ => rfl

/-- `expandBangListAux` distributes over list append `ys₁ ++ ys₂`. -/
theorem expandBangListAux_append (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ (off : Nat) (ys₁ ys₂ : List Nat),
      let r1 := expandBangListAux θ off ys₁
      let r2 := expandBangListAux θ r1.2.2 ys₂
      expandBangListAux θ off (ys₁ ++ ys₂) = (r1.1 ++ r2.1, r1.2.1 ++ r2.2.1, r2.2.2)
  | off, [], ys₂ => by simp only [List.nil_append, expandBangListAux]
  | off, y :: ys₁, ys₂ => by
      simp only [List.cons_append, expandBangListAux]
      cases h : θ y with
      | inl _ => simp only [expandBangListAux_append θ (off + 1) ys₁ ys₂, List.cons_append]
      | inr p =>
          simp only [expandBangListAux_append θ (off + p.1.length) ys₁ ys₂, List.append_assoc,
            List.cons_append]

/-- Every `.inr (xs, body)` entry of `θ` has `body` linearly scoped by `xs.length` and `BoxScoped`. -/
def BangSubstScoped (θ : Nat → Sum Nat (List Nat × ELLTerm)) : Prop :=
  ∀ k xs body, θ k = .inr (xs, body) → LinScoped xs.length body ∧ BoxScoped body

/-- `liftBangSubst` preserves `BangSubstScoped`. -/
theorem BangSubstScoped.lift {θ : Nat → Sum Nat (List Nat × ELLTerm)} (h : BangSubstScoped θ) :
    BangSubstScoped (liftBangSubst θ) := by
  intro k xs body hk
  cases k with
  | zero => cases hk
  | succ j =>
      simp only [liftBangSubst] at hk
      cases hθ : θ j with
      | inl _ => rw [hθ] at hk; cases hk
      | inr p =>
          rcases p with ⟨xs0, b0⟩
          rw [hθ] at hk; injection hk with hp; injection hp with hxs hb
          subst hb; rw [← hxs, List.length_map]
          exact h j xs0 b0 hθ

/-- Every element in the linear substitution list produced by `expandBangListAux` is `LinScoped`
by the final offset and `BoxScoped`. -/
theorem expandBangListAux_scoped {θ : Nat → Sum Nat (List Nat × ELLTerm)} (hθ : BangSubstScoped θ) :
    ∀ (off : Nat) (ys : List Nat),
      let r := expandBangListAux θ off ys
      ∀ i < ys.length,
        LinScoped r.2.2 (listToLinSubst r.2.1 i) ∧ BoxScoped (listToLinSubst r.2.1 i)
  | off, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | off, y :: ys, i, hi => by
      simp only [expandBangListAux]
      cases h : θ y with
      | inl _ =>
          dsimp only
          have ih := expandBangListAux_scoped hθ (off + 1) ys
          have hlen := expandBangListAux_lengths θ (off + 1) ys
          rcases hr : expandBangListAux θ (off + 1) ys with ⟨a, b, c⟩
          rw [hr] at ih hlen
          dsimp only at ih hlen ⊢
          cases i with
          | zero =>
              simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some, LinScoped,
                BoxScoped]
              exact ⟨by have := hlen.2; omega, trivial⟩
          | succ k =>
              have hk : k < ys.length := by simp only [List.length_cons] at hi; omega
              have hkb : k < b.length := by rw [hlen.1]; exact hk
              rw [listToLinSubst_cons_succ hkb]
              exact ih k hk
      | inr p =>
          rcases p with ⟨xs, body⟩
          dsimp only
          have ih := expandBangListAux_scoped hθ (off + xs.length) ys
          have hlen := expandBangListAux_lengths θ (off + xs.length) ys
          rcases hr : expandBangListAux θ (off + xs.length) ys with ⟨a, b, c⟩
          rw [hr] at ih hlen
          dsimp only at ih hlen ⊢
          have hb := hθ y xs body h
          cases i with
          | zero =>
              simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some]
              exact ⟨renLin_linScoped (fun j hj => by have := hlen.2; omega) hb.1, renLin_boxScoped hb.2⟩
          | succ k =>
              have hk : k < ys.length := by simp only [List.length_cons] at hi; omega
              have hkb : k < b.length := by rw [hlen.1]; exact hk
              rw [listToLinSubst_cons_succ hkb]
              exact ih k hk

/-- `substBangPar` preserves `LinScoped`. -/
theorem substBangPar_linScoped :
    ∀ {t : ELLTerm} {n : Nat} {θ : Nat → Sum Nat (List Nat × ELLTerm)},
      LinScoped n t → LinScoped n (substBangPar θ t)
  | .var _, _, _, hi => hi
  | .unit, _, _, _ | .box _ _, _, _, _ => trivial
  | .lam t, _, _, h | .tlam t, _, _, h | .tapp t, _, _, h => substBangPar_linScoped (t := t) h
  | .app t u, _, _, ⟨h1, h2⟩ | .pair t u, _, _, ⟨h1, h2⟩ | .letPair t u, _, _, ⟨h1, h2⟩
  | .letUnit t u, _, _, ⟨h1, h2⟩ | .letBang t u, _, _, ⟨h1, h2⟩ =>
      ⟨substBangPar_linScoped (t := t) h1, substBangPar_linScoped (t := u) h2⟩

/-- `substBangPar` preserves `BoxScoped` when `θ` is `BangSubstScoped`. -/
theorem substBangPar_boxScoped :
    ∀ {t : ELLTerm} {θ : Nat → Sum Nat (List Nat × ELLTerm)},
      BangSubstScoped θ → BoxScoped t → BoxScoped (substBangPar θ t)
  | .var _, _, _, _ | .unit, _, _, _ => trivial
  | .lam t, _, hθ, h | .tlam t, _, hθ, h | .tapp t, _, hθ, h => substBangPar_boxScoped (t := t) hθ h
  | .app t u, _, hθ, ⟨h1, h2⟩ | .pair t u, _, hθ, ⟨h1, h2⟩
  | .letPair t u, _, hθ, ⟨h1, h2⟩ | .letUnit t u, _, hθ, ⟨h1, h2⟩ =>
      ⟨substBangPar_boxScoped (t := t) hθ h1, substBangPar_boxScoped (t := u) hθ h2⟩
  | .letBang e t, _, hθ, ⟨h1, h2⟩ =>
      ⟨substBangPar_boxScoped (t := e) hθ h1, substBangPar_boxScoped (t := t) hθ.lift h2⟩
  | .box ys body, θ, hθ, ⟨hl, hb⟩ => by
      simp only [substBangPar, BoxScoped]
      have hsc := expandBangListAux_scoped hθ 0 ys
      have hlen := expandBangListAux_lengths θ 0 ys
      refine ⟨?_, ?_⟩
      · have hm : (expandBangListAux θ 0 ys).2.2 = (expandBangListAux θ 0 ys).1.length := by omega
        rw [← hm]
        exact substLin_linScoped (fun i hi => (hsc i hi).1) hl
      · refine substLin_boxScoped (fun i => ?_) hb
        by_cases hi : i < ys.length
        · exact (hsc i hi).2
        · have hge : (expandBangListAux θ 0 ys).2.1.length ≤ i := by rw [hlen.1]; omega
          simp only [listToLinSubst, List.getElem?_eq_none hge, Option.getD_none, BoxScoped]

/-- `substBangPar Sum.inl` is the identity on `BoxScoped` terms. -/
theorem substBangPar_inl : ∀ {t : ELLTerm}, BoxScoped t → substBangPar Sum.inl t = t
  | .var _, _ | .unit, _ => rfl
  | .lam t, h => congrArg ELLTerm.lam (substBangPar_inl (t := t) h)
  | .tlam t, h => congrArg ELLTerm.tlam (substBangPar_inl (t := t) h)
  | .tapp t, h => congrArg ELLTerm.tapp (substBangPar_inl (t := t) h)
  | .app t u, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_inl (t := t) h1, substBangPar_inl (t := u) h2]
  | .pair t u, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_inl (t := t) h1, substBangPar_inl (t := u) h2]
  | .letPair p t, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_inl (t := p) h1, substBangPar_inl (t := t) h2]
  | .letUnit u t, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_inl (t := u) h1, substBangPar_inl (t := t) h2]
  | .letBang e t, ⟨h1, h2⟩ => by
      have hl : liftBangSubst Sum.inl = Sum.inl := by funext i; cases i <;> rfl
      simp only [substBangPar, hl, substBangPar_inl (t := e) h1, substBangPar_inl (t := t) h2]
  | .box ys body, ⟨hlin, _⟩ => by
      have aux : ∀ (off : Nat) (zs : List Nat),
          let r := expandBangListAux Sum.inl off zs
          r.1 = zs ∧ ∀ i < zs.length, r.2.1[i]? = some (.var (off + i)) := by
        intro off zs
        induction zs generalizing off with
        | nil => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | cons z zs ih =>
            have h1 := ih (off + 1)
            refine ⟨by simp [expandBangListAux, h1.1], fun i hi => ?_⟩
            cases i with
            | zero => simp [expandBangListAux]
            | succ k =>
                have hk : k < zs.length := by simp only [List.length_cons] at hi; omega
                simpa only [expandBangListAux, List.getElem?_cons_succ, Nat.add_assoc,
                  Nat.add_comm 1 k] using h1.2 k hk
      have h0 := aux 0 ys
      simp only [substBangPar, h0.1]
      congr 1
      rw [substLin_congr_scoped (ρ₂ := .var) hlin, substLin_var]
      intro i hi
      simp only [listToLinSubst, h0.2 i hi, Option.getD_some, Nat.zero_add]

/-- `substBangPar` commutes with `renLin`. -/
theorem substBangPar_renLin (ξ : Nat → Nat) (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ t : ELLTerm, substBangPar θ (renLin ξ t) = renLin ξ (substBangPar θ t)
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by simp only [renLin, substBangPar, substBangPar_renLin (liftRen ξ) θ t]
  | .tlam t | .tapp t => by simp only [renLin, substBangPar, substBangPar_renLin ξ θ t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [renLin, substBangPar, substBangPar_renLin ξ θ t, substBangPar_renLin ξ θ u]
  | .letPair p t => by
      simp only [renLin, substBangPar, substBangPar_renLin ξ θ p,
        substBangPar_renLin (liftRen2 ξ) θ t]
  | .letBang e t => by
      simp only [renLin, substBangPar, substBangPar_renLin ξ θ e,
        substBangPar_renLin ξ (liftBangSubst θ) t]

/-- `substBangPar` after `renBang` composes the exponential substitution with the renaming. -/
theorem substBangPar_renBang (ξ : Nat → Nat) (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ t : ELLTerm, substBangPar θ (renBang ξ t) = substBangPar (fun k => θ (ξ k)) t
  | .var _ | .unit => rfl
  | .lam t | .tlam t | .tapp t => by simp only [renBang, substBangPar, substBangPar_renBang ξ θ t]
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, substBangPar, substBangPar_renBang ξ θ t, substBangPar_renBang ξ θ u]
  | .box ys body => by
      have hexp : ∀ (off : Nat) (zs : List Nat),
          expandBangListAux θ off (zs.map ξ) = expandBangListAux (fun k => θ (ξ k)) off zs := by
        intro off zs
        induction zs generalizing off with
        | nil => rfl
        | cons z zs ih =>
            simp only [List.map_cons, expandBangListAux]
            cases h : θ (ξ z) with
            | inl _ => simp only [ih (off + 1)]
            | inr p => simp only [ih (off + p.1.length)]
      simp only [renBang, substBangPar, hexp]
  | .letBang e t => by
      have hl : (fun k => liftBangSubst θ (liftRen ξ k)) = liftBangSubst (fun k => θ (ξ k)) := by
        funext k; cases k with | zero => rfl | succ _ => rfl
      simp only [renBang, substBangPar, substBangPar_renBang ξ θ e,
        substBangPar_renBang (liftRen ξ) (liftBangSubst θ) t, hl]

/-- Apply a renaming `ξ` to the output indices of an exponential substitution `θ`. -/
def renBangSubstOut (ξ : Nat → Nat) (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    Nat → Sum Nat (List Nat × ELLTerm) :=
  fun k =>
    match θ k with
    | .inl y => .inl (ξ y)
    | .inr (xs, body) => .inr (xs.map ξ, body)

/-- `renBang` after `substBangPar` renames the exponential substitution's outputs. -/
theorem renBang_substBangPar (θ : Nat → Sum Nat (List Nat × ELLTerm)) (ξ : Nat → Nat) :
    ∀ t : ELLTerm, renBang ξ (substBangPar θ t) = substBangPar (renBangSubstOut ξ θ) t
  | .var _ | .unit => rfl
  | .lam t | .tlam t | .tapp t => by simp only [renBang, substBangPar, renBang_substBangPar θ ξ t]
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, substBangPar, renBang_substBangPar θ ξ t, renBang_substBangPar θ ξ u]
  | .box ys body => by
      have hexp : ∀ (off : Nat) (zs : List Nat),
          let r := expandBangListAux θ off zs
          let r' := expandBangListAux (renBangSubstOut ξ θ) off zs
          r'.1 = r.1.map ξ ∧ r'.2.1 = r.2.1 ∧ r'.2.2 = r.2.2 := by
        intro off zs
        induction zs generalizing off with
        | nil => simp only [expandBangListAux, List.map_nil, and_self]
        | cons z zs ih =>
            simp only [expandBangListAux, renBangSubstOut]
            cases h : θ z with
            | inl _ =>
                have h1 := ih (off + 1)
                simp only [h1.1, h1.2.1, h1.2.2, List.map_cons, and_self]
            | inr p =>
                rcases p with ⟨xs, b⟩
                have h1 := ih (off + xs.length)
                simp only [List.length_map, h1.1, h1.2.1, h1.2.2, List.map_append, and_self]
      have h0 := hexp 0 ys
      simp only [renBang, substBangPar, h0.1, h0.2.1]
  | .letBang e t => by
      have hl : renBangSubstOut (liftRen ξ) (liftBangSubst θ) =
          liftBangSubst (renBangSubstOut ξ θ) := by
        funext k
        cases k with
        | zero => rfl
        | succ j =>
            simp only [renBangSubstOut, liftBangSubst]
            cases h : θ j with
            | inl _ => rfl
            | inr p => simp only [List.map_map]; rfl
      simp only [renBang, substBangPar, renBang_substBangPar θ ξ e,
        renBang_substBangPar (liftBangSubst θ) (liftRen ξ) t, hl]

/-- `substBangPar` commutes with `substLin`. -/
theorem substBangPar_substLin (ρ : Nat → ELLTerm) (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ t : ELLTerm,
      substBangPar θ (substLin ρ t) =
        substLin (fun i => substBangPar θ (ρ i)) (substBangPar θ t)
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by
      have hl : (fun i => substBangPar θ (liftLinSubst ρ i)) =
          liftLinSubst (fun i => substBangPar θ (ρ i)) := by
        funext i; cases i with | zero => rfl | succ k => exact substBangPar_renLin (· + 1) θ (ρ k)
      simp only [substLin, substBangPar, substBangPar_substLin (liftLinSubst ρ) θ t, hl]
  | .tlam t | .tapp t => by simp only [substLin, substBangPar, substBangPar_substLin ρ θ t]
  | .app t u | .pair t u | .letUnit t u => by
      simp only [substLin, substBangPar, substBangPar_substLin ρ θ t, substBangPar_substLin ρ θ u]
  | .letPair p t => by
      have hl : (fun i => substBangPar θ (liftLinSubst2 ρ i)) =
          liftLinSubst2 (fun i => substBangPar θ (ρ i)) := by
        funext i
        cases i with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ _ => simp only [liftLinSubst2, liftLinSubst, substBangPar_renLin]
      simp only [substLin, substBangPar, substBangPar_substLin ρ θ p,
        substBangPar_substLin (liftLinSubst2 ρ) θ t, hl]
  | .letBang e t => by
      have hs : (fun i => substBangPar (liftBangSubst θ) (shiftBangLinSubst ρ i)) =
          shiftBangLinSubst (fun i => substBangPar θ (ρ i)) := by
        funext i
        simp only [shiftBangLinSubst, substBangPar_renBang, renBang_substBangPar]
        congr 1
      simp only [substLin, substBangPar, substBangPar_substLin ρ θ e,
        substBangPar_substLin (shiftBangLinSubst ρ) (liftBangSubst θ) t, hs]

/-- Compose two parallel exponential substitutions `θ₁` followed by `θ₂`. -/
def compBangSubst (θ₁ θ₂ : Nat → Sum Nat (List Nat × ELLTerm)) :
    Nat → Sum Nat (List Nat × ELLTerm) :=
  fun k =>
    match θ₁ k with
    | .inl y => θ₂ y
    | .inr (xs, body) =>
        let (xs', σ, _) := expandBangListAux θ₂ 0 xs
        .inr (xs', substLin (listToLinSubst σ) body)

/-- Associativity of `expandBangListAux` under `compBangSubst` when `θ₁` is `BangSubstScoped`. -/
theorem expandBangListAux_comp {θ₁ θ₂ : Nat → Sum Nat (List Nat × ELLTerm)}
    (hθ₁ : BangSubstScoped θ₁) :
    ∀ (off : Nat) (ys : List Nat),
      let r1 := expandBangListAux θ₁ 0 ys
      let r2 := expandBangListAux θ₂ off r1.1
      let rc := expandBangListAux (compBangSubst θ₁ θ₂) off ys
      rc.1 = r2.1 ∧
      rc.2.2 = r2.2.2 ∧
      ∀ i < ys.length,
        listToLinSubst rc.2.1 i = substLin (listToLinSubst r2.2.1) (listToLinSubst r1.2.1 i)
  | _, [] => ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | off, y :: ys => by
      simp only [expandBangListAux, compBangSubst, Nat.zero_add]
      have hs1 := expandBangListAux_shift θ₁
      cases h1 : θ₁ y with
      | inl y' =>
          dsimp only
          let r1 := expandBangListAux θ₁ 0 ys
          have hs := hs1 1 ys
          have hr1_eq : expandBangListAux θ₁ 1 ys = (r1.1, r1.2.1.map (renLin (· + 1)), r1.2.2 + 1) :=
            Prod.ext hs.1 (Prod.ext hs.2.1 hs.2.2)
          rw [hr1_eq]
          simp only [expandBangListAux]
          have hsc1 := expandBangListAux_scoped hθ₁ 0 ys
          have hlen1 := expandBangListAux_lengths θ₁ 0 ys
          cases h2 : θ₂ y' with
          | inl z =>
              dsimp only
              have ih := expandBangListAux_comp (θ₂ := θ₂) hθ₁ (off + 1) ys
              refine ⟨congrArg (z :: ·) ih.1, ih.2.1, fun i hi => ?_⟩
              cases i with
              | zero => simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some, substLin]
              | succ k =>
                  have hk : k < ys.length := by simp only [List.length_cons] at hi; omega
                  have hkc : k < (expandBangListAux (compBangSubst θ₁ θ₂) (off + 1) ys).2.1.length := by
                    rw [(expandBangListAux_lengths _ _ _).1]; exact hk
                  rw [listToLinSubst_cons_succ hkc]
                  have hkr : k < (r1.2.1.map (renLin (· + 1))).length := by
                    rw [List.length_map, hlen1.1]; exact hk
                  rw [listToLinSubst_cons_succ hkr]
                  simp only [listToLinSubst, List.getElem?_map]
                  have hgk : r1.2.1[k]? = some (listToLinSubst r1.2.1 k) := by
                    unfold listToLinSubst
                    cases h : r1.2.1[k]? with
                    | none => exfalso; have := List.getElem?_eq_none_iff.mp h; rw [hlen1.1] at this; omega
                    | some _ => rfl
                  rw [hgk, Option.map_some, Option.getD_some, substLin_renLin]
                  have hsc_k : LinScoped r1.1.length (listToLinSubst r1.2.1 k) := by
                    have h0 := (hsc1 k hk).1; rw [hlen1.2, Nat.zero_add] at h0; exact h0
                  rw [substLin_congr_scoped hsc_k (ρ₂ := listToLinSubst (expandBangListAux θ₂ (off + 1) r1.1).2.1)
                    (fun j hj => listToLinSubst_cons_succ (by rw [(expandBangListAux_lengths _ _ _).1]; exact hj))]
                  exact ih.2.2 k hk
          | inr p2 =>
              rcases p2 with ⟨xs2, b2⟩
              dsimp only
              have ih := expandBangListAux_comp (θ₂ := θ₂) hθ₁ (off + xs2.length) ys
              refine ⟨congrArg (xs2 ++ ·) ih.1, ih.2.1, fun i hi => ?_⟩
              cases i with
              | zero => simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some, substLin]
              | succ k =>
                  have hk : k < ys.length := by simp only [List.length_cons] at hi; omega
                  have hkc : k < (expandBangListAux (compBangSubst θ₁ θ₂) (off + xs2.length) ys).2.1.length := by
                    rw [(expandBangListAux_lengths _ _ _).1]; exact hk
                  rw [listToLinSubst_cons_succ hkc]
                  have hkr : k < (r1.2.1.map (renLin (· + 1))).length := by
                    rw [List.length_map, hlen1.1]; exact hk
                  rw [listToLinSubst_cons_succ hkr]
                  simp only [listToLinSubst, List.getElem?_map]
                  have hgk : r1.2.1[k]? = some (listToLinSubst r1.2.1 k) := by
                    unfold listToLinSubst
                    cases h : r1.2.1[k]? with
                    | none => exfalso; have := List.getElem?_eq_none_iff.mp h; rw [hlen1.1] at this; omega
                    | some _ => rfl
                  rw [hgk, Option.map_some, Option.getD_some, substLin_renLin]
                  have hsc_k : LinScoped r1.1.length (listToLinSubst r1.2.1 k) := by
                    have h0 := (hsc1 k hk).1; rw [hlen1.2, Nat.zero_add] at h0; exact h0
                  rw [substLin_congr_scoped hsc_k
                    (ρ₂ := listToLinSubst (expandBangListAux θ₂ (off + xs2.length) r1.1).2.1)
                    (fun j hj => listToLinSubst_cons_succ (by rw [(expandBangListAux_lengths _ _ _).1]; exact hj))]
                  exact ih.2.2 k hk
      | inr p1 =>
          rcases p1 with ⟨xs1, b1⟩
          dsimp only
          let r1 := expandBangListAux θ₁ 0 ys
          have hs := hs1 xs1.length ys
          have hr1_eq : expandBangListAux θ₁ xs1.length ys =
              (r1.1, r1.2.1.map (renLin (· + xs1.length)), r1.2.2 + xs1.length) :=
            Prod.ext hs.1 (Prod.ext hs.2.1 hs.2.2)
          rw [hr1_eq, expandBangListAux_append θ₂ off xs1 r1.1]
          let ra := expandBangListAux θ₂ off xs1
          let ra0 := expandBangListAux θ₂ 0 xs1
          have hsa := expandBangListAux_shift θ₂ off xs1
          have hla := expandBangListAux_lengths θ₂ off xs1
          have hla0 := expandBangListAux_lengths θ₂ 0 xs1
          have hshift_off : off + ra0.1.length = ra.2.2 := by
            have := hla.2; rw [hsa.1] at this; exact this.symm
          have ih := expandBangListAux_comp (θ₂ := θ₂) hθ₁ ra.2.2 ys
          have hsc1 := expandBangListAux_scoped hθ₁ 0 ys
          have hlen1 := expandBangListAux_lengths θ₁ 0 ys
          have hb1_sc : LinScoped xs1.length b1 := (hθ₁ y xs1 b1 h1).1
          rw [hshift_off]
          refine ⟨by rw [hsa.1, ih.1], ih.2.1, fun i hi => ?_⟩
          cases i with
          | zero =>
              simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
                renLin_substLin, substLin_renLin]
              refine substLin_congr_scoped hb1_sc fun j hj => ?_
              rw [Nat.add_zero]
              have hj' : j < ra.2.1.length := by rw [hla.1]; exact hj
              rw [List.getElem?_append_left hj', hsa.2.1, List.getElem?_map]
              cases hgj : ra0.2.1[j]? with
              | none => exfalso; have := List.getElem?_eq_none_iff.mp hgj; rw [hla0.1] at this; omega
              | some _ => rfl
          | succ k =>
              have hk : k < ys.length := by simp only [List.length_cons] at hi; omega
              have hkc : k < (expandBangListAux (compBangSubst θ₁ θ₂) ra.2.2 ys).2.1.length := by
                rw [(expandBangListAux_lengths _ _ _).1]; exact hk
              rw [listToLinSubst_cons_succ hkc]
              have hkr : k < (r1.2.1.map (renLin (· + xs1.length))).length := by
                rw [List.length_map, hlen1.1]; exact hk
              rw [listToLinSubst_cons_succ hkr]
              simp only [listToLinSubst, List.getElem?_map]
              have hgk : r1.2.1[k]? = some (listToLinSubst r1.2.1 k) := by
                unfold listToLinSubst
                cases h : r1.2.1[k]? with
                | none => exfalso; have := List.getElem?_eq_none_iff.mp h; rw [hlen1.1] at this; omega
                | some _ => rfl
              rw [hgk, Option.map_some, Option.getD_some, substLin_renLin]
              have hsc_k : LinScoped r1.1.length (listToLinSubst r1.2.1 k) := by
                have h0 := (hsc1 k hk).1; rw [hlen1.2, Nat.zero_add] at h0; exact h0
              rw [substLin_congr_scoped hsc_k
                (ρ₂ := listToLinSubst (expandBangListAux θ₂ ra.2.2 r1.1).2.1)
                (fun j hj => by
                  unfold listToLinSubst
                  have hge : ra.2.1.length ≤ j + xs1.length := by rw [hla.1]; omega
                  rw [List.getElem?_append_right hge, hla.1, Nat.add_sub_cancel]
                  cases hgj : (expandBangListAux θ₂ ra.2.2 r1.1).2.1[j]? with
                  | none =>
                      exfalso; have := List.getElem?_eq_none_iff.mp hgj
                      rw [(expandBangListAux_lengths _ _ _).1] at this; omega
                  | some _ => rfl)]
              exact ih.2.2 k hk

/-- Lifting commutes with `compBangSubst`. -/
theorem liftBangSubst_comp (θ₁ θ₂ : Nat → Sum Nat (List Nat × ELLTerm)) :
    compBangSubst (liftBangSubst θ₁) (liftBangSubst θ₂) =
      liftBangSubst (compBangSubst θ₁ θ₂) := by
  funext k
  cases k with
  | zero => rfl
  | succ j =>
      simp only [compBangSubst, liftBangSubst]
      cases h1 : θ₁ j with
      | inl _ => rfl
      | inr p =>
          rcases p with ⟨xs, body⟩
          have hexp : ∀ (off : Nat) (zs : List Nat),
              let r := expandBangListAux θ₂ off zs
              let r' := expandBangListAux (liftBangSubst θ₂) off (zs.map (· + 1))
              r'.1 = r.1.map (· + 1) ∧ r'.2.1 = r.2.1 ∧ r'.2.2 = r.2.2 := by
            intro off zs
            induction zs generalizing off with
            | nil => simp only [List.map_nil, expandBangListAux, and_self]
            | cons z zs ih =>
                simp only [List.map_cons, expandBangListAux, liftBangSubst]
                cases h2 : θ₂ z with
                | inl _ => have h := ih (off + 1); simp only [h.1, h.2.1, h.2.2, List.map_cons, and_self]
                | inr q =>
                    have h := ih (off + q.1.length)
                    simp only [List.length_map, h.1, h.2.1, h.2.2, List.map_append, and_self]
          have h0 := hexp 0 xs
          simp only [h0.1, h0.2.1]

/-- Composition law for parallel exponential substitutions on `BoxScoped` terms. -/
theorem substBangPar_substBangPar :
    ∀ {t : ELLTerm} {θ₁ θ₂ : Nat → Sum Nat (List Nat × ELLTerm)},
      BangSubstScoped θ₁ → BoxScoped t →
      substBangPar θ₂ (substBangPar θ₁ t) = substBangPar (compBangSubst θ₁ θ₂) t
  | .var _, _, _, _, _ | .unit, _, _, _, _ => rfl
  | .lam t, _, _, hθ₁, h => congrArg ELLTerm.lam (substBangPar_substBangPar (t := t) hθ₁ h)
  | .tlam t, _, _, hθ₁, h => congrArg ELLTerm.tlam (substBangPar_substBangPar (t := t) hθ₁ h)
  | .tapp t, _, _, hθ₁, h => congrArg ELLTerm.tapp (substBangPar_substBangPar (t := t) hθ₁ h)
  | .app t u, _, _, hθ₁, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_substBangPar (t := t) hθ₁ h1,
        substBangPar_substBangPar (t := u) hθ₁ h2]
  | .pair t u, _, _, hθ₁, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_substBangPar (t := t) hθ₁ h1,
        substBangPar_substBangPar (t := u) hθ₁ h2]
  | .letPair p t, _, _, hθ₁, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_substBangPar (t := p) hθ₁ h1,
        substBangPar_substBangPar (t := t) hθ₁ h2]
  | .letUnit u t, _, _, hθ₁, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_substBangPar (t := u) hθ₁ h1,
        substBangPar_substBangPar (t := t) hθ₁ h2]
  | .letBang e t, _, _, hθ₁, ⟨h1, h2⟩ => by
      simp only [substBangPar, substBangPar_substBangPar (t := e) hθ₁ h1,
        substBangPar_substBangPar (t := t) hθ₁.lift h2, liftBangSubst_comp]
  | .box ys body, θ₁, θ₂, hθ₁, ⟨hlin, _⟩ => by
      simp only [substBangPar]
      have hc := expandBangListAux_comp (θ₂ := θ₂) hθ₁ 0 ys
      rw [← hc.1]
      congr 1
      rw [substLin_substLin]
      exact (substLin_congr_scoped hlin hc.2.2).symm

/-- `substBang0` cancels `renBang (· + 1)` on `BoxScoped` terms. -/
theorem substBang0_renBang_shift (xs : List Nat) (body : ELLTerm) {t : ELLTerm}
    (ht : BoxScoped t) : substBang0 xs body (renBang (· + 1) t) = t := by
  unfold substBang0; rw [substBangPar_renBang]; exact substBangPar_inl ht

/-! ### Measure Invariance Laws under Renaming and Substitution -/

/-- `boxDepth` is invariant under `renLin`. -/
theorem boxDepth_renLin (ξ : Nat → Nat) : ∀ t : ELLTerm, boxDepth (renLin ξ t) = boxDepth t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => boxDepth_renLin (liftRen ξ) t
  | .tlam t | .tapp t => boxDepth_renLin ξ t
  | .app t u | .pair t u | .letUnit t u | .letBang t u => by
      simp only [renLin, boxDepth, boxDepth_renLin ξ t, boxDepth_renLin ξ u]
  | .letPair p t => by
      simp only [renLin, boxDepth, boxDepth_renLin ξ p, boxDepth_renLin (liftRen2 ξ) t]

/-- `boxDepth` is invariant under `renBang`. -/
theorem boxDepth_renBang (ξ : Nat → Nat) : ∀ t : ELLTerm, boxDepth (renBang ξ t) = boxDepth t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t | .tlam t | .tapp t => boxDepth_renBang ξ t
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, boxDepth, boxDepth_renBang ξ t, boxDepth_renBang ξ u]
  | .letBang e t => by
      simp only [renBang, boxDepth, boxDepth_renBang ξ e, boxDepth_renBang (liftRen ξ) t]

/-- `boxDepth (substLin ρ t)` is bounded by `max (boxDepth t) D` when `∀ i, boxDepth (ρ i) ≤ D`. -/
theorem boxDepth_substLin_le {D : Nat} :
    ∀ {t : ELLTerm} {ρ : Nat → ELLTerm},
      (∀ i, boxDepth (ρ i) ≤ D) → boxDepth (substLin ρ t) ≤ max (boxDepth t) D
  | .var i, _, hρ => Nat.le_trans (hρ i) (Nat.le_max_right _ _)
  | .unit, _, _ => Nat.zero_le _
  | .box _ _, _, _ => Nat.le_max_left _ _
  | .lam t, _, hρ =>
      boxDepth_substLin_le (t := t) (fun i => by
        cases i with
        | zero => exact Nat.zero_le _
        | succ k => rw [liftLinSubst, boxDepth_renLin]; exact hρ k)
  | .tlam t, _, hρ | .tapp t, _, hρ => boxDepth_substLin_le (t := t) hρ
  | .app t u, _, hρ | .pair t u, _, hρ | .letUnit t u, _, hρ => by
      have h1 := boxDepth_substLin_le (t := t) hρ; have h2 := boxDepth_substLin_le (t := u) hρ
      simp only [substLin, boxDepth]; omega
  | .letPair p t, ρ, hρ => by
      have h1 := boxDepth_substLin_le (D := D) (t := p) hρ
      have h2 := boxDepth_substLin_le (D := D) (t := t) (ρ := liftLinSubst2 ρ) (fun i => by
        cases i with
        | zero => exact Nat.zero_le _
        | succ k =>
            cases k with
            | zero => exact Nat.zero_le _
            | succ j => simp only [liftLinSubst2, liftLinSubst, boxDepth_renLin]; exact hρ j)
      simp only [substLin, boxDepth]; omega
  | .letBang e t, ρ, hρ => by
      have h1 := boxDepth_substLin_le (D := D) (t := e) hρ
      have h2 := boxDepth_substLin_le (D := D) (t := t) (ρ := shiftBangLinSubst ρ) (fun i => by
        simp only [shiftBangLinSubst, boxDepth_renBang]; exact hρ i)
      simp only [substLin, boxDepth]; omega

/-- `boxDepth (substBangPar θ t)` is bounded by `max (boxDepth t) (D + 1)` when every `.inr` box
body in `θ` has `boxDepth ≤ D`. -/
theorem boxDepth_substBangPar_le {D : Nat} :
    ∀ {t : ELLTerm} {θ : Nat → Sum Nat (List Nat × ELLTerm)},
      (∀ k xs b, θ k = .inr (xs, b) → boxDepth b ≤ D) →
      boxDepth (substBangPar θ t) ≤ max (boxDepth t) (D + 1)
  | .var _, _, _ | .unit, _, _ => Nat.zero_le _
  | .lam t, _, hθ | .tlam t, _, hθ | .tapp t, _, hθ => boxDepth_substBangPar_le (t := t) hθ
  | .app t u, _, hθ | .pair t u, _, hθ | .letPair t u, _, hθ | .letUnit t u, _, hθ => by
      have h1 := boxDepth_substBangPar_le (t := t) hθ
      have h2 := boxDepth_substBangPar_le (t := u) hθ
      simp only [substBangPar, boxDepth]; omega
  | .letBang e t, θ, hθ => by
      have h1 := boxDepth_substBangPar_le (t := e) hθ
      have h2 := boxDepth_substBangPar_le (t := t) (θ := liftBangSubst θ) (fun k xs b hk => by
        cases k with
        | zero => cases hk
        | succ j =>
            simp only [liftBangSubst] at hk
            cases hj : θ j with
            | inl _ => rw [hj] at hk; cases hk
            | inr p =>
                rw [hj] at hk; injection hk with hp; injection hp with _ hb
                subst hb; exact hθ j p.1 p.2 hj)
      simp only [substBangPar, boxDepth]; omega
  | .box ys body, θ, hθ => by
      have hσ : ∀ (off : Nat) (zs : List Nat) (i : Nat),
          boxDepth (listToLinSubst (expandBangListAux θ off zs).2.1 i) ≤ D := by
        intro off zs
        induction zs generalizing off with
        | nil =>
            intro i; simp only [expandBangListAux, listToLinSubst, List.getElem?_nil,
              Option.getD_none, boxDepth]; exact Nat.zero_le _
        | cons z zs ih =>
            intro i; simp only [expandBangListAux]
            cases hz : θ z with
            | inl _ =>
                dsimp only
                cases i with
                | zero => simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
                    boxDepth]; exact Nat.zero_le _
                | succ k =>
                    by_cases hk : k < (expandBangListAux θ (off + 1) zs).2.1.length
                    · rw [listToLinSubst_cons_succ hk]; exact ih (off + 1) k
                    · simp only [listToLinSubst, List.getElem?_cons_succ,
                        List.getElem?_eq_none (Nat.not_lt.mp hk), Option.getD_none, boxDepth]
                      exact Nat.zero_le _
            | inr p =>
                dsimp only
                cases i with
                | zero =>
                    simp only [listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
                      boxDepth_renLin]
                    exact hθ z p.1 p.2 hz
                | succ k =>
                    by_cases hk : k < (expandBangListAux θ (off + p.1.length) zs).2.1.length
                    · rw [listToLinSubst_cons_succ hk]; exact ih (off + p.1.length) k
                    · simp only [listToLinSubst, List.getElem?_cons_succ,
                        List.getElem?_eq_none (Nat.not_lt.mp hk), Option.getD_none, boxDepth]
                      exact Nat.zero_le _
      have hb := boxDepth_substLin_le (D := D) (hσ 0 ys) (t := body)
      simp only [substBangPar, boxDepth]
      rcases hr : expandBangListAux θ 0 ys with ⟨a, b, c⟩
      rw [hr] at hb
      dsimp only at hb ⊢
      omega

/-- `size0` is invariant under `renLin`. -/
theorem size0_renLin (ξ : Nat → Nat) : ∀ t : ELLTerm, size0 (renLin ξ t) = size0 t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => congrArg (· + 1) (size0_renLin (liftRen ξ) t)
  | .tlam t | .tapp t => congrArg (· + 1) (size0_renLin ξ t)
  | .app t u | .pair t u | .letUnit t u | .letBang t u => by
      simp only [renLin, size0, size0_renLin ξ t, size0_renLin ξ u]
  | .letPair p t => by
      simp only [renLin, size0, size0_renLin ξ p, size0_renLin (liftRen2 ξ) t]

/-- `size0` is invariant under `renBang`. -/
theorem size0_renBang (ξ : Nat → Nat) : ∀ t : ELLTerm, size0 (renBang ξ t) = size0 t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t | .tlam t | .tapp t => congrArg (· + 1) (size0_renBang ξ t)
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, size0, size0_renBang ξ t, size0_renBang ξ u]
  | .letBang e t => by
      simp only [renBang, size0, size0_renBang ξ e, size0_renBang (liftRen ξ) t]

/-- `size0` is invariant under `substBangPar`. -/
theorem size0_substBangPar (θ : Nat → Sum Nat (List Nat × ELLTerm)) :
    ∀ t : ELLTerm, size0 (substBangPar θ t) = size0 t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t | .tlam t | .tapp t => congrArg (· + 1) (size0_substBangPar θ t)
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [substBangPar, size0, size0_substBangPar θ t, size0_substBangPar θ u]
  | .letBang e t => by
      simp only [substBangPar, size0, size0_substBangPar θ e,
        size0_substBangPar (liftBangSubst θ) t]

/-- `fullSize` is invariant under `renLin`. -/
theorem fullSize_renLin (ξ : Nat → Nat) : ∀ t : ELLTerm, fullSize (renLin ξ t) = fullSize t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => congrArg (· + 1) (fullSize_renLin (liftRen ξ) t)
  | .tlam t | .tapp t => congrArg (· + 1) (fullSize_renLin ξ t)
  | .app t u | .pair t u | .letUnit t u | .letBang t u => by
      simp only [renLin, fullSize, fullSize_renLin ξ t, fullSize_renLin ξ u]
  | .letPair p t => by
      simp only [renLin, fullSize, fullSize_renLin ξ p, fullSize_renLin (liftRen2 ξ) t]

/-- `fullSize` is invariant under `renBang`. -/
theorem fullSize_renBang (ξ : Nat → Nat) : ∀ t : ELLTerm, fullSize (renBang ξ t) = fullSize t
  | .var _ | .unit => rfl
  | .box _ _ => by simp only [renBang, fullSize, List.length_map]
  | .lam t | .tlam t | .tapp t => congrArg (· + 1) (fullSize_renBang ξ t)
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, fullSize, fullSize_renBang ξ t, fullSize_renBang ξ u]
  | .letBang e t => by
      simp only [renBang, fullSize, fullSize_renBang ξ e, fullSize_renBang (liftRen ξ) t]

/-- `lbCount0` is invariant under `renLin`. -/
theorem lbCount0_renLin (ξ : Nat → Nat) : ∀ t : ELLTerm, lbCount0 (renLin ξ t) = lbCount0 t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => lbCount0_renLin (liftRen ξ) t
  | .tlam t | .tapp t => lbCount0_renLin ξ t
  | .app t u | .pair t u | .letUnit t u | .letBang t u => by
      simp only [renLin, lbCount0, lbCount0_renLin ξ t, lbCount0_renLin ξ u]
  | .letPair p t => by
      simp only [renLin, lbCount0, lbCount0_renLin ξ p, lbCount0_renLin (liftRen2 ξ) t]

/-- `lbCount0` is invariant under `renBang`. -/
theorem lbCount0_renBang (ξ : Nat → Nat) : ∀ t : ELLTerm, lbCount0 (renBang ξ t) = lbCount0 t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t | .tlam t | .tapp t => lbCount0_renBang ξ t
  | .app t u | .pair t u | .letPair t u | .letUnit t u => by
      simp only [renBang, lbCount0, lbCount0_renBang ξ t, lbCount0_renBang ξ u]
  | .letBang e t => by
      simp only [renBang, lbCount0, lbCount0_renBang ξ e, lbCount0_renBang (liftRen ξ) t]

/-- `commPot0` is invariant under `renBang`. -/
theorem commPot0_renBang (ξ : Nat → Nat) : ∀ t : ELLTerm, commPot0 (renBang ξ t) = commPot0 t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t | .tlam t => commPot0_renBang ξ t
  | .tapp t => by simp only [renBang, commPot0, commPot0_renBang ξ t, lbCount0_renBang ξ t]
  | .pair t u => by simp only [renBang, commPot0, commPot0_renBang ξ t, commPot0_renBang ξ u]
  | .app t u | .letPair t u | .letUnit t u => by
      simp only [renBang, commPot0, commPot0_renBang ξ t, commPot0_renBang ξ u, lbCount0_renBang ξ t]
  | .letBang e t => by
      simp only [renBang, commPot0, commPot0_renBang ξ e, commPot0_renBang (liftRen ξ) t,
        lbCount0_renBang ξ e]

/-- `commPotAll` is invariant under `renBang`. -/
theorem commPotAll_renBang (ξ : Nat → Nat) : ∀ t : ELLTerm, commPotAll (renBang ξ t) = commPotAll t
  | .var _ | .unit | .box _ _ => rfl
  | .lam t | .tlam t => commPotAll_renBang ξ t
  | .tapp t => by simp only [renBang, commPotAll, commPotAll_renBang ξ t, lbCount0_renBang ξ t]
  | .pair t u => by simp only [renBang, commPotAll, commPotAll_renBang ξ t, commPotAll_renBang ξ u]
  | .app t u | .letPair t u | .letUnit t u => by
      simp only [renBang, commPotAll, commPotAll_renBang ξ t, commPotAll_renBang ξ u,
        lbCount0_renBang ξ t]
  | .letBang e t => by
      simp only [renBang, commPotAll, commPotAll_renBang ξ e, commPotAll_renBang (liftRen ξ) t,
        lbCount0_renBang ξ e]

/-! ## Section 3: Dual-Context Linear Typing and Absence of Dereliction & Digging -/

/-- Every slot of linear context `Γ` is `none` (all linear resources consumed). -/
inductive CtxEmpty : List (Option ELLTy) → Prop where
  -- The empty list is empty.
  | nil : CtxEmpty []
  -- Prepending an unavailable slot `none` preserves emptiness.
  | cons {Γ : List (Option ELLTy)} : CtxEmpty Γ → CtxEmpty (none :: Γ)

/-- Linear context `Γ` holds `some A` at index `i` and `none` everywhere else. -/
inductive CtxSingle : List (Option ELLTy) → Nat → ELLTy → Prop where
  -- Index `0` holds `some A` and the tail is empty.
  | here {Γ : List (Option ELLTy)} {A : ELLTy} : CtxEmpty Γ → CtxSingle (some A :: Γ) 0 A
  -- Index `i + 1` holds `some A` in the tail while index `0` is `none`.
  | there {Γ : List (Option ELLTy)} {i : Nat} {A : ELLTy} :
      CtxSingle Γ i A → CtxSingle (none :: Γ) (i + 1) A

/-- Pointwise linear context splitting `Γ = Γ₁ ⋈ Γ₂`. -/
inductive CtxSplit : List (Option ELLTy) → List (Option ELLTy) → List (Option ELLTy) → Prop where
  -- Splitting the empty context.
  | nil : CtxSplit [] [] []
  -- Unavailable `none` stays `none` in both halves.
  | none {Γ Γ₁ Γ₂ : List (Option ELLTy)} :
      CtxSplit Γ Γ₁ Γ₂ → CtxSplit (none :: Γ) (none :: Γ₁) (none :: Γ₂)
  -- Route `some A` exclusively to the left half.
  | left {Γ Γ₁ Γ₂ : List (Option ELLTy)} {A : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → CtxSplit (some A :: Γ) (some A :: Γ₁) (none :: Γ₂)
  -- Route `some A` exclusively to the right half.
  | right {Γ Γ₁ Γ₂ : List (Option ELLTy)} {A : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → CtxSplit (some A :: Γ) (none :: Γ₁) (some A :: Γ₂)

/-- Box capture list typing: `CaptureTyping Δ xs As` holds iff `xs` and `As` have the same length
and `Δ[xs[j]]? = some As[j]` for every position `j`. -/
inductive CaptureTyping (Δ : List ELLTy) : List Nat → List ELLTy → Prop where
  -- Empty capture list.
  | nil : CaptureTyping Δ [] []
  -- Capture one exponential index `x` of type `A` from `Δ`.
  | cons {x : Nat} {A : ELLTy} {xs : List Nat} {As : List ELLTy} :
      Δ[x]? = some A → CaptureTyping Δ xs As → CaptureTyping Δ (x :: xs) (A :: As)

/-- Construct an all-`none` context matching the length of `Γ`. -/
def emptyLike (Γ : List (Option ELLTy)) : List (Option ELLTy) :=
  List.replicate Γ.length none

/-- `List.replicate n none` is always `CtxEmpty`. -/
theorem replicate_none_empty (n : Nat) : CtxEmpty (List.replicate n none) := by
  induction n with | zero => exact CtxEmpty.nil | succ _ ih => exact CtxEmpty.cons ih

/-- `emptyLike Γ` is always `CtxEmpty`. -/
theorem emptyLike_empty (Γ : List (Option ELLTy)) : CtxEmpty (emptyLike Γ) :=
  replicate_none_empty Γ.length

/-- Any `CtxEmpty` context splits cleanly into itself on both sides. -/
theorem CtxEmpty.splitSelf {Γ : List (Option ELLTy)} (h : CtxEmpty Γ) : CtxSplit Γ Γ Γ := by
  induction h with | nil => exact CtxSplit.nil | cons _ ih => exact CtxSplit.none ih

/-- Appending two `CtxEmpty` contexts is `CtxEmpty`. -/
theorem CtxEmpty.append {Γ₁ Γ₂ : List (Option ELLTy)} (h1 : CtxEmpty Γ₁) (h2 : CtxEmpty Γ₂) :
    CtxEmpty (Γ₁ ++ Γ₂) := by
  induction h1 with | nil => exact h2 | cons _ ih => exact CtxEmpty.cons ih

/-- `CtxEmpty Γ` implies no index holds `some (some B)`. -/
theorem CtxEmpty.getElem?_ne_some {Γ : List (Option ELLTy)} (h : CtxEmpty Γ) :
    ∀ k : Nat, (match Γ[k]? with | some (some _) => 1 | _ => 0) = 0 := by
  induction h with
  | nil => intro k; rfl
  | cons _ ih => intro k; cases k with | zero => rfl | succ j => exact ih j

/-- Any context `Γ` splits as `Γ ⋈ emptyLike Γ`. -/
theorem ctxSplit_emptyRight (Γ : List (Option ELLTy)) : CtxSplit Γ Γ (emptyLike Γ) := by
  induction Γ with
  | nil => exact CtxSplit.nil
  | cons o _ ih => cases o with | none => exact CtxSplit.none ih | some _ => exact CtxSplit.left ih

/-- Symmetry of `CtxSplit`. -/
theorem CtxSplit.symm {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) : CtxSplit Γ Γ₂ Γ₁ := by
  induction h with
  | nil => exact CtxSplit.nil
  | none _ ih => exact CtxSplit.none ih
  | left _ ih => exact CtxSplit.right ih
  | right _ ih => exact CtxSplit.left ih

/-- Any context `Γ` splits as `emptyLike Γ ⋈ Γ`. -/
theorem ctxSplit_emptyLeft (Γ : List (Option ELLTy)) : CtxSplit Γ (emptyLike Γ) Γ :=
  (ctxSplit_emptyRight Γ).symm

/-- Associativity of `CtxSplit`. -/
theorem CtxSplit.assoc {Γ Γ₁ Γ₂₃ Γ₂ Γ₃ : List (Option ELLTy)}
    (h1 : CtxSplit Γ Γ₁ Γ₂₃) (h2 : CtxSplit Γ₂₃ Γ₂ Γ₃) :
    ∃ Γ₁₂, CtxSplit Γ Γ₁₂ Γ₃ ∧ CtxSplit Γ₁₂ Γ₁ Γ₂ := by
  induction h1 generalizing Γ₂ Γ₃ with
  | nil => cases h2; exact ⟨[], CtxSplit.nil, CtxSplit.nil⟩
  | none _ ih =>
      cases h2 with
      | none h2' =>
          obtain ⟨Γ₁₂, ha, hb⟩ := ih h2'
          exact ⟨Option.none :: Γ₁₂, CtxSplit.none ha, CtxSplit.none hb⟩
  | left _ ih =>
      cases h2 with
      | none h2' =>
          obtain ⟨Γ₁₂, ha, hb⟩ := ih h2'
          exact ⟨_ :: Γ₁₂, CtxSplit.left ha, CtxSplit.left hb⟩
  | right _ ih =>
      cases h2 with
      | left h2' =>
          obtain ⟨Γ₁₂, ha, hb⟩ := ih h2'
          exact ⟨_ :: Γ₁₂, CtxSplit.left ha, CtxSplit.right hb⟩
      | right h2' =>
          obtain ⟨Γ₁₂, ha, hb⟩ := ih h2'
          exact ⟨Option.none :: Γ₁₂, CtxSplit.right ha, CtxSplit.none hb⟩

/-- Left empty half forces the right half to equal the whole context. -/
theorem CtxSplit.eq_of_empty_left {Γ Γ₁ Γ₂ : List (Option ELLTy)}
    (h : CtxSplit Γ Γ₁ Γ₂) (he : CtxEmpty Γ₁) : Γ₂ = Γ := by
  induction h with
  | nil => rfl
  | none _ ih => cases he with | cons he' => exact congrArg (Option.none :: ·) (ih he')
  | left _ _ => cases he
  | right _ ih => cases he with | cons he' => exact congrArg (_ :: ·) (ih he')

/-- Right empty half forces the left half to equal the whole context. -/
theorem CtxSplit.eq_of_empty_right {Γ Γ₁ Γ₂ : List (Option ELLTy)}
    (h : CtxSplit Γ Γ₁ Γ₂) (he : CtxEmpty Γ₂) : Γ₁ = Γ :=
  h.symm.eq_of_empty_left he

/-- `CtxSplit` preserves context length. -/
theorem CtxSplit.lengths {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | none _ ih | left _ ih | right _ ih => exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2⟩

/-- Pointwise inclusion of active slots from either half of `CtxSplit` into the whole context. -/
theorem CtxSplit.sub {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) :
    (∀ (i : Nat) (B : ELLTy), Γ₁[i]? = some (some B) → Γ[i]? = some (some B)) ∧
    (∀ (i : Nat) (B : ELLTy), Γ₂[i]? = some (some B) → Γ[i]? = some (some B)) := by
  induction h with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | none _ ih =>
      exact ⟨fun i B hi => by cases i with | zero => cases hi | succ j => exact ih.1 j B hi,
             fun i B hi => by cases i with | zero => cases hi | succ j => exact ih.2 j B hi⟩
  | left _ ih =>
      exact ⟨fun i B hi => by cases i with | zero => exact hi | succ j => exact ih.1 j B hi,
             fun i B hi => by cases i with | zero => cases hi | succ j => exact ih.2 j B hi⟩
  | right _ ih =>
      exact ⟨fun i B hi => by cases i with | zero => cases hi | succ j => exact ih.1 j B hi,
             fun i B hi => by cases i with | zero => exact hi | succ j => exact ih.2 j B hi⟩

/-- Inserting `none` at a prefix boundary splits cleanly across `CtxSplit`. -/
theorem CtxSplit.insertNone {pre post Γ₁ Γ₂ : List (Option ELLTy)}
    (h : CtxSplit (pre ++ post) Γ₁ Γ₂) :
    ∃ p1 q1 p2 q2, Γ₁ = p1 ++ q1 ∧ Γ₂ = p2 ++ q2 ∧
      p1.length = pre.length ∧ p2.length = pre.length ∧
      CtxSplit (pre ++ Option.none :: post) (p1 ++ Option.none :: q1) (p2 ++ Option.none :: q2) := by
  induction pre generalizing Γ₁ Γ₂ with
  | nil => exact ⟨[], Γ₁, [], Γ₂, rfl, rfl, rfl, rfl, CtxSplit.none h⟩
  | cons _ _ ih =>
      cases h with
      | none h' =>
          obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := ih h'
          exact ⟨Option.none :: p1, q1, Option.none :: p2, q2, by simp [e1], by simp [e2],
            by simp [l1], by simp [l2], CtxSplit.none hs'⟩
      | left h' =>
          obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := ih h'
          exact ⟨some _ :: p1, q1, Option.none :: p2, q2, by simp [e1], by simp [e2],
            by simp [l1], by simp [l2], CtxSplit.left hs'⟩
      | right h' =>
          obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := ih h'
          exact ⟨Option.none :: p1, q1, some _ :: p2, q2, by simp [e1], by simp [e2],
            by simp [l1], by simp [l2], CtxSplit.right hs'⟩

/-- Appending an empty context `Γ_ext` preserves `CtxSplit`. -/
theorem CtxSplit.appendEmpty {Γ Γ₁ Γ₂ Γ_ext : List (Option ELLTy)}
    (h : CtxSplit Γ Γ₁ Γ₂) (he : CtxEmpty Γ_ext) :
    CtxSplit (Γ ++ Γ_ext) (Γ₁ ++ Γ_ext) (Γ₂ ++ Γ_ext) := by
  induction h with
  | nil => exact he.splitSelf
  | none _ ih => exact CtxSplit.none ih
  | left _ ih => exact CtxSplit.left ih
  | right _ ih => exact CtxSplit.right ih

/-- `CtxSingle Γ i A` forces `i < Γ.length`. -/
theorem CtxSingle.lt {Γ : List (Option ELLTy)} {i : Nat} {A : ELLTy} (h : CtxSingle Γ i A) :
    i < Γ.length := by
  induction h with | here _ => exact Nat.zero_lt_succ _ | there _ ih => exact Nat.succ_lt_succ ih

/-- `CtxSingle Γ i A` implies `Γ[i]? = some (some A)`. -/
theorem CtxSingle.getElem? {Γ : List (Option ELLTy)} {i : Nat} {A : ELLTy} (h : CtxSingle Γ i A) :
    Γ[i]? = some (some A) := by
  induction h with | here _ => rfl | there _ ih => exact ih

/-- Mapping `Option.map f` preserves `CtxEmpty`, `CtxSingle`, and `CtxSplit`. -/
theorem CtxEmpty.map {f : ELLTy → ELLTy} {Γ : List (Option ELLTy)} (h : CtxEmpty Γ) :
    CtxEmpty (Γ.map (Option.map f)) := by
  induction h with | nil => exact CtxEmpty.nil | cons _ ih => exact CtxEmpty.cons ih

/-- Mapping `Option.map f` preserves `CtxSingle`. -/
theorem CtxSingle.map {f : ELLTy → ELLTy} {Γ : List (Option ELLTy)} {i : Nat} {A : ELLTy}
    (h : CtxSingle Γ i A) : CtxSingle (Γ.map (Option.map f)) i (f A) := by
  induction h with | here he => exact CtxSingle.here he.map | there _ ih => exact CtxSingle.there ih

/-- Mapping `Option.map f` preserves `CtxSplit`. -/
theorem CtxSplit.map {f : ELLTy → ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) :
    CtxSplit (Γ.map (Option.map f)) (Γ₁.map (Option.map f)) (Γ₂.map (Option.map f)) := by
  induction h with
  | nil => exact CtxSplit.nil
  | none _ ih => exact CtxSplit.none ih
  | left _ ih => exact CtxSplit.left ih
  | right _ ih => exact CtxSplit.right ih

/-- Length equality for `CaptureTyping`. -/
theorem CaptureTyping.length_eq {Δ : List ELLTy} {xs : List Nat} {As : List ELLTy}
    (h : CaptureTyping Δ xs As) : xs.length = As.length := by
  induction h with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih

/-- Appending two `CaptureTyping` derivations. -/
theorem CaptureTyping.append {Δ : List ELLTy} {xs₁ xs₂ : List Nat} {As₁ As₂ : List ELLTy}
    (h1 : CaptureTyping Δ xs₁ As₁) (h2 : CaptureTyping Δ xs₂ As₂) :
    CaptureTyping Δ (xs₁ ++ xs₂) (As₁ ++ As₂) := by
  induction h1 with | nil => exact h2 | cons hx _ ih => exact CaptureTyping.cons hx ih

/-- Mapping a type transformation `f` preserves `CaptureTyping`. -/
theorem CaptureTyping.mapTy {Δ : List ELLTy} {xs : List Nat} {As : List ELLTy} (f : ELLTy → ELLTy)
    (h : CaptureTyping Δ xs As) : CaptureTyping (Δ.map f) xs (As.map f) := by
  induction h with
  | nil => exact CaptureTyping.nil
  | cons hx _ ih => exact CaptureTyping.cons (by rw [List.getElem?_map, hx]; rfl) ih

/-- Renaming exponential indices preserves `CaptureTyping`. -/
theorem CaptureTyping.ren {Δ Δ' : List ELLTy} {ξ : Nat → Nat} {xs : List Nat} {As : List ELLTy}
    (h : CaptureTyping Δ xs As) (hξ : ∀ i B, Δ[i]? = some B → Δ'[ξ i]? = some B) :
    CaptureTyping Δ' (xs.map ξ) As := by
  induction h with
  | nil => exact CaptureTyping.nil
  | cons hx _ ih => exact CaptureTyping.cons (hξ _ _ hx) ih

/-- Every entry in `As` under `CaptureTyping Δ xs As` appears in `Δ`. -/
theorem CaptureTyping.lookup_mem {Δ : List ELLTy} {xs : List Nat} {As : List ELLTy}
    (h : CaptureTyping Δ xs As) :
    ∀ {j : Nat} {C : ELLTy}, As[j]? = some C → ∃ (x : Nat), Δ[x]? = some C := by
  induction h with
  | nil => intro _ _ h0; cases h0
  | cons hx _ ih =>
      intro j C hj
      cases j with
      | zero => cases hj; exact ⟨_, hx⟩
      | succ m => exact ih hj

/-- Dual-context second-order Elementary Linear Logic (`ELL2`) typing judgment `Δ ; Γ ⊢ t : A`
(affine on `Γ` at `var`, `unit`, and `box`, strictly non-contracting on `Γ`, with contraction and
weakening on `Δ` and no dereliction or digging). -/
inductive HasType : List ELLTy → List (Option ELLTy) → ELLTerm → ELLTy → Prop where
  -- Linear variable rule: projects active assumption `Γ[i]? = some (some A)` (weakening others).
  | var {Δ : List ELLTy} {Γ : List (Option ELLTy)} {i : Nat} {A : ELLTy} :
      Γ[i]? = some (some A) → HasType Δ Γ (.var i) A
  -- Linear implication introduction `⊸`-I.
  | lam {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A B : ELLTy} :
      HasType Δ (some A :: Γ) t B → HasType Δ Γ (.lam t) (.lolli A B)
  -- Linear implication elimination `⊸`-E.
  | app {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {t u : ELLTerm} {A B : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → HasType Δ Γ₁ t (.lolli A B) → HasType Δ Γ₂ u A →
      HasType Δ Γ (.app t u) B
  -- Multiplicative tensor introduction `⊗`-I.
  | pair {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {t u : ELLTerm} {A B : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → HasType Δ Γ₁ t A → HasType Δ Γ₂ u B →
      HasType Δ Γ (.pair t u) (.tensor A B)
  -- Multiplicative tensor elimination `⊗`-E.
  | letPair {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {p t : ELLTerm} {A B C : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → HasType Δ Γ₁ p (.tensor A B) →
      HasType Δ (some A :: some B :: Γ₂) t C → HasType Δ Γ (.letPair p t) C
  -- Multiplicative unit introduction `1`-I.
  | unit {Δ : List ELLTy} {Γ : List (Option ELLTy)} : HasType Δ Γ .unit .one
  -- Multiplicative unit elimination `1`-E.
  | letUnit {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {u t : ELLTerm} {C : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → HasType Δ Γ₁ u .one → HasType Δ Γ₂ t C →
      HasType Δ Γ (.letUnit u t) C
  -- Second-order universal introduction `∀`-I.
  | tlam {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy} :
      HasType (Δ.map (renTy (· + 1))) (Γ.map (Option.map (renTy (· + 1)))) t A →
      HasType Δ Γ (.tlam t) (.forallT A)
  -- Second-order universal elimination `∀`-E.
  | tapp {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A B : ELLTy} :
      HasType Δ Γ t (.forallT A) → HasType Δ Γ (.tapp t) (substTy0 B A)
  -- Stratified functorial promotion (`!`-I / box): weakens unused `Γ`, captures exponential
  -- indices `xs` from `Δ` as linear inputs `As.map some`, and clears the inner `Δ` to `[]`.
  | box {Δ : List ELLTy} {Γ : List (Option ELLTy)} {xs : List Nat} {As : List ELLTy}
      {body : ELLTerm} {B : ELLTy} :
      CaptureTyping Δ xs As → HasType [] (As.map some) body B →
      HasType Δ Γ (.box xs body) (.bang B)
  -- Exponential elimination (`!`-E / `let!`): unboxes `!A` into the exponential context `Δ`.
  | letBang {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {e t : ELLTerm} {A B : ELLTy} :
      CtxSplit Γ Γ₁ Γ₂ → HasType Δ Γ₁ e (.bang A) →
      HasType (A :: Δ) Γ₂ t B → HasType Δ Γ (.letBang e t) B

/-- Every well-typed `ELL2` term is linearly scoped by `Γ.length` and `BoxScoped`. -/
theorem hasType_scoped {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) : LinScoped Γ.length t ∧ BoxScoped t := by
  induction h with
  | @var _ Γ' i _ hi =>
      refine ⟨?_, trivial⟩
      rcases Nat.lt_or_ge i Γ'.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hi; cases hi
  | lam _ ih => exact ⟨ih.1, ih.2⟩
  | app hs _ _ ih1 ih2 | pair hs _ _ ih1 ih2 | letUnit hs _ _ ih1 ih2 | letBang hs _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hs.lengths
      rw [h1] at ih1; rw [h2] at ih2
      exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
  | letPair hs _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hs.lengths
      rw [h1] at ih1; simp only [List.length_cons] at ih2; rw [h2] at ih2
      exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2, ih2.2⟩⟩
  | unit => exact ⟨trivial, trivial⟩
  | tlam _ ih => simp only [List.length_map] at ih; exact ih
  | tapp _ ih => exact ih
  | box hfa _ ih =>
      simp only [List.length_map] at ih; rw [← hfa.length_eq] at ih
      exact ⟨trivial, ⟨ih.1, ih.2⟩⟩

private theorem ctxSplit_occLin_add {Γ Γ₁ Γ₂ : List (Option ELLTy)} (h : CtxSplit Γ Γ₁ Γ₂) :
    ∀ k : Nat,
      (match Γ₁[k]? with | some (some _) => 1 | _ => 0) +
      (match Γ₂[k]? with | some (some _) => 1 | _ => 0) =
      match Γ[k]? with | some (some _) => 1 | _ => 0 := by
  induction h with
  | nil => intro _; rfl
  | none _ ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  | left _ ih => intro k; cases k with | zero => rfl | succ j => exact ih j
  | right _ ih => intro k; cases k with | zero => rfl | succ j => exact ih j

/-- Affine linear occurrence bound for variable `k` in a well-typed `ELL2` term:
`occLin k t ≤ 1` when `Γ[k]? = some (some B)` and `0` otherwise. -/
theorem hasType_occLin {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) :
    ∀ k : Nat, occLin k t ≤ match Γ[k]? with | some (some _) => 1 | _ => 0 := by
  induction h with
  | @var _ Γ' i _ hi =>
      intro k
      by_cases hk : i = k
      · subst hk; simp only [occLin, ↓reduceIte, hi]; exact Nat.le_refl 1
      · simp only [occLin, hk, ↓reduceIte]; exact Nat.zero_le _
  | lam _ ih => intro k; exact ih (k + 1)
  | app hs _ _ ih1 ih2 | pair hs _ _ ih1 ih2 | letUnit hs _ _ ih1 ih2 | letBang hs _ _ ih1 ih2 =>
      intro k
      have h1 := ih1 k; have h2 := ih2 k; have ha := ctxSplit_occLin_add hs k
      simp only [occLin]; omega
  | letPair hs _ _ ih1 ih2 =>
      intro k
      have h1 := ih1 k; have h2 := ih2 (k + 2); have ha := ctxSplit_occLin_add hs k
      simp only [List.getElem?_cons_succ] at h2
      simp only [occLin]; omega
  | unit | box _ _ => intro k; simp only [occLin]; exact Nat.zero_le _
  | @tlam _ Γ' _ _ _ ih =>
      intro k
      have hk := ih k; rw [List.getElem?_map] at hk
      simp only [occLin]
      cases h0 : Γ'[k]? with
      | none => rw [h0] at hk; exact hk
      | some o => cases o with | none => rw [h0] at hk; exact hk | some _ => rw [h0] at hk; exact hk
  | tapp _ ih => exact ih

/-! ### Stratified Level-Indexed Semantics: Absence of Dereliction & Digging -/

/-- Level-indexed realizability semantics for `ELL2` types: `evalLevel ρ k A` interprets `A` at
box-depth `k`, with `!A` shifting box-depth by `+1`. -/
def evalLevel (ρ : Nat → Nat → Prop) (k : Nat) : ELLTy → Prop
  | .tvar i => ρ i k
  | .lolli A B => evalLevel ρ k A → evalLevel ρ k B
  | .tensor A B => evalLevel ρ k A ∧ evalLevel ρ k B
  | .one => True
  | .bang A => evalLevel ρ (k + 1) A
  | .forallT A => ∀ P : Nat → Prop, evalLevel (fun i => match i with | 0 => P | j + 1 => ρ j) k A

/-- Renaming a type commutes with `evalLevel`. -/
theorem evalLevel_renTy (ξ : Nat → Nat) :
    ∀ (A : ELLTy) (ρ : Nat → Nat → Prop) (k : Nat),
      evalLevel ρ k (renTy ξ A) ↔ evalLevel (fun i => ρ (ξ i)) k A
  | .tvar _, _, _ | .one, _, _ => Iff.rfl
  | .lolli A B, ρ, k => by
      simp only [renTy, evalLevel, evalLevel_renTy ξ A ρ k, evalLevel_renTy ξ B ρ k]
  | .tensor A B, ρ, k => by
      simp only [renTy, evalLevel, evalLevel_renTy ξ A ρ k, evalLevel_renTy ξ B ρ k]
  | .bang A, ρ, k => evalLevel_renTy ξ A ρ (k + 1)
  | .forallT A, ρ, k => by
      simp only [renTy, evalLevel]
      have heq (P : Nat → Prop) :
          (fun i => match liftRen ξ i with | 0 => P | j + 1 => ρ j) =
            (fun i => match i with | 0 => P | j + 1 => ρ (ξ j)) := by
        funext i; cases i <;> rfl
      constructor <;> intro h P
      · have h1 := (evalLevel_renTy (liftRen ξ) A _ k).mp (h P); rwa [heq P] at h1
      · have h1 := h P; rw [← heq P] at h1; exact (evalLevel_renTy (liftRen ξ) A _ k).mpr h1

/-- Substituting a type commutes with `evalLevel`. -/
theorem evalLevel_substTy (σ : Nat → ELLTy) :
    ∀ (A : ELLTy) (ρ : Nat → Nat → Prop) (k : Nat),
      evalLevel ρ k (substTy σ A) ↔ evalLevel (fun i m => evalLevel ρ m (σ i)) k A
  | .tvar _, _, _ | .one, _, _ => Iff.rfl
  | .lolli A B, ρ, k => by
      simp only [substTy, evalLevel, evalLevel_substTy σ A ρ k, evalLevel_substTy σ B ρ k]
  | .tensor A B, ρ, k => by
      simp only [substTy, evalLevel, evalLevel_substTy σ A ρ k, evalLevel_substTy σ B ρ k]
  | .bang A, ρ, k => evalLevel_substTy σ A ρ (k + 1)
  | .forallT A, ρ, k => by
      simp only [substTy, evalLevel]
      have heq (P : Nat → Prop) :
          (fun i m => evalLevel (fun idx => match idx with | 0 => P | j + 1 => ρ j) m
            (liftTySubst σ i)) =
            (fun i => match i with | 0 => P | j + 1 => fun m => evalLevel ρ m (σ j)) := by
        funext i m
        cases i with
        | zero => rfl
        | succ j => simp only [liftTySubst]; exact propext (evalLevel_renTy (· + 1) (σ j) _ m)
      constructor <;> intro h P
      · have h1 := (evalLevel_substTy (liftTySubst σ) A _ k).mp (h P); rwa [heq P] at h1
      · have h1 := h P; rw [← heq P] at h1; exact (evalLevel_substTy (liftTySubst σ) A _ k).mpr h1

/-- Soundness of `ELL2` typing with respect to `evalLevel`. -/
theorem hasType_evalLevel_sound {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {t : ELLTerm} {A : ELLTy} (h : HasType Δ Γ t A) :
    ∀ (ρ : Nat → Nat → Prop) (k : Nat),
      (∀ (i : Nat) (B : ELLTy), Δ[i]? = some B → evalLevel ρ (k + 1) B) →
      (∀ (i : Nat) (B : ELLTy), Γ[i]? = some (some B) → evalLevel ρ k B) →
      evalLevel ρ k A := by
  induction h with
  | var hi => intro ρ k _ hΓ; exact hΓ _ _ hi
  | lam _ ih =>
      intro ρ k hΔ hΓ hA
      exact ih ρ k hΔ fun i B hi => by cases i with | zero => cases hi; exact hA | succ j => exact hΓ j B hi
  | app hs _ _ ih1 ih2 =>
      intro ρ k hΔ hΓ
      obtain ⟨h1, h2⟩ := hs.sub
      exact ih1 ρ k hΔ (fun i B hi => hΓ i B (h1 i B hi))
        (ih2 ρ k hΔ (fun i B hi => hΓ i B (h2 i B hi)))
  | pair hs _ _ ih1 ih2 =>
      intro ρ k hΔ hΓ
      obtain ⟨h1, h2⟩ := hs.sub
      exact ⟨ih1 ρ k hΔ (fun i B hi => hΓ i B (h1 i B hi)),
             ih2 ρ k hΔ (fun i B hi => hΓ i B (h2 i B hi))⟩
  | letPair hs _ _ ih1 ih2 =>
      intro ρ k hΔ hΓ
      obtain ⟨h1, h2⟩ := hs.sub
      obtain ⟨hA, hB⟩ := ih1 ρ k hΔ (fun i B hi => hΓ i B (h1 i B hi))
      exact ih2 ρ k hΔ fun i C hi => by
        cases i with
        | zero => cases hi; exact hA
        | succ j => cases j with | zero => cases hi; exact hB | succ m => exact hΓ m C (h2 m C hi)
  | unit => intro _ _ _ _; trivial
  | letUnit hs _ _ _ ih2 =>
      intro ρ k hΔ hΓ; exact ih2 ρ k hΔ (fun i B hi => hΓ i B (hs.sub.2 i B hi))
  | @tlam Δ' Γ' _ _ _ ih =>
      intro ρ k hΔ hΓ P
      refine ih (fun i => match i with | 0 => P | j + 1 => ρ j) k ?_ ?_
      · intro i B hi; rw [List.getElem?_map] at hi
        cases h0 : Δ'[i]? with
        | none => rw [h0] at hi; cases hi
        | some B0 => rw [h0] at hi; cases hi; exact (evalLevel_renTy (· + 1) B0 _ (k + 1)).mpr (hΔ i B0 h0)
      · intro i B hi; rw [List.getElem?_map] at hi
        cases h0 : Γ'[i]? with
        | none => rw [h0] at hi; cases hi
        | some o =>
            cases o with
            | none => rw [h0] at hi; cases hi
            | some B0 => rw [h0] at hi; cases hi; exact (evalLevel_renTy (· + 1) B0 _ k).mpr (hΓ i B0 h0)
  | @tapp _ _ _ _ B _ ih =>
      intro ρ k hΔ hΓ
      have hall := ih ρ k hΔ hΓ (fun m => evalLevel ρ m B)
      refine (evalLevel_substTy (substTy0Env B) _ ρ k).mpr ?_
      have heq : (fun i m => evalLevel ρ m (substTy0Env B i)) =
          (fun i => match i with | 0 => fun m => evalLevel ρ m B | j + 1 => ρ j) := by
        funext i m; cases i <;> rfl
      rwa [heq]
  | @box _ _ _ As' _ _ hfa _ ih =>
      intro ρ k hΔ _
      refine ih ρ (k + 1) (fun _ _ h0 => by cases h0) ?_
      intro i B hi; rw [List.getElem?_map] at hi
      cases h0 : As'[i]? with
      | none => rw [h0] at hi; cases hi
      | some B0 =>
          rw [h0] at hi; cases hi
          obtain ⟨x, hx⟩ := hfa.lookup_mem h0
          exact hΔ x _ hx
  | letBang hs _ _ ih1 ih2 =>
      intro ρ k hΔ hΓ
      obtain ⟨h1, h2⟩ := hs.sub
      have hbang := ih1 ρ k hΔ (fun i B hi => hΓ i B (h1 i B hi))
      exact ih2 ρ k (fun i B hi => by cases i with | zero => cases hi; exact hbang | succ j => exact hΔ j B hi)
        (fun i B hi => hΓ i B (h2 i B hi))

/-- **No Dereliction in `ELL2` (`dereliction_unprovable`):**
The dereliction schema `∀ α. !α ⊸ α` has no closed derivation in `ELL2`. -/
theorem dereliction_unprovable :
    ¬ ∃ t : ELLTerm, HasType [] [] t (.forallT (.lolli (.bang (.tvar 0)) (.tvar 0))) := by
  rintro ⟨t, ht⟩
  have hsound := hasType_evalLevel_sound ht (fun _ _ => True) 0 (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  exact hsound (fun k => k ≠ 0) (by simp only [evalLevel]; exact Nat.one_ne_zero) rfl

/-- **No Digging in `ELL2` (`digging_unprovable`):**
The digging (comultiplication) schema `∀ α. !α ⊸ !!α` has no closed derivation in `ELL2`. -/
theorem digging_unprovable :
    ¬ ∃ t : ELLTerm,
        HasType [] [] t (.forallT (.lolli (.bang (.tvar 0)) (.bang (.bang (.tvar 0))))) := by
  rintro ⟨t, ht⟩
  have hsound := hasType_evalLevel_sound ht (fun _ _ => True) 0 (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  have h2 : evalLevel (fun i => match i with | 0 => fun k => k = 1 | _ + 1 => fun _ => True)
      0 (.bang (.bang (.tvar 0))) :=
    hsound (fun k => k = 1) (by simp only [evalLevel])
  simp only [evalLevel] at h2
  omega

/-! ### Typing Preservation under Renaming and Substitution -/

/-- Typing is preserved under arbitrary type substitution `substTy σ`. -/
theorem hasType_substTy {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) (σ : Nat → ELLTy) :
    HasType (Δ.map (substTy σ)) (Γ.map (Option.map (substTy σ))) t (substTy σ A) := by
  induction h generalizing σ with
  | var hi => exact HasType.var (by rw [List.getElem?_map, hi]; rfl)
  | lam _ ih => exact HasType.lam (ih σ)
  | app hs _ _ ih1 ih2 => exact HasType.app hs.map (ih1 σ) (ih2 σ)
  | pair hs _ _ ih1 ih2 => exact HasType.pair hs.map (ih1 σ) (ih2 σ)
  | letPair hs _ _ ih1 ih2 => exact HasType.letPair hs.map (ih1 σ) (ih2 σ)
  | unit => exact HasType.unit
  | letUnit hs _ _ ih1 ih2 => exact HasType.letUnit hs.map (ih1 σ) (ih2 σ)
  | @tlam Δ' Γ' _ _ _ ih =>
      refine HasType.tlam ?_
      have h1 := ih (liftTySubst σ)
      have hΔ : (List.map (renTy (· + 1)) Δ').map (substTy (liftTySubst σ)) =
          (List.map (substTy σ) Δ').map (renTy (· + 1)) := by
        rw [List.map_map, List.map_map]; congr 1; funext T
        simp only [Function.comp_apply, substTy_renTy, renTy_substTy]; rfl
      have hΓ : (List.map (Option.map (renTy (· + 1))) Γ').map (Option.map (substTy (liftTySubst σ))) =
          (List.map (Option.map (substTy σ)) Γ').map (Option.map (renTy (· + 1))) := by
        rw [List.map_map, List.map_map]; congr 1; funext o
        cases o with
        | none => rfl
        | some T =>
            simp only [Function.comp_apply, Option.map_some, substTy_renTy, renTy_substTy]; rfl
      rwa [hΔ, hΓ] at h1
  | @tapp _ _ _ _ B _ ih => rw [substTy_substTy0]; exact HasType.tapp (B := substTy σ B) (ih σ)
  | box hfa _ ih =>
      refine HasType.box (hfa.mapTy (substTy σ)) ?_
      have h1 := ih σ
      have hf : (Option.map (substTy σ) ∘ some) = (some ∘ substTy σ) := rfl
      simpa only [List.map_nil, List.map_map, hf] using h1
  | letBang hs _ _ ih1 ih2 => exact HasType.letBang hs.map (ih1 σ) (ih2 σ)

/-- Typing is preserved under exponential renaming `renBang ξ`. -/
theorem hasType_renBang {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) {Δ' : List ELLTy} {ξ : Nat → Nat}
    (hξ : ∀ (i : Nat) (B : ELLTy), Δ[i]? = some B → Δ'[ξ i]? = some B) :
    HasType Δ' Γ (renBang ξ t) A := by
  induction h generalizing Δ' ξ with
  | var hi => exact HasType.var hi
  | lam _ ih => exact HasType.lam (ih hξ)
  | app hs _ _ ih1 ih2 => exact HasType.app hs (ih1 hξ) (ih2 hξ)
  | pair hs _ _ ih1 ih2 => exact HasType.pair hs (ih1 hξ) (ih2 hξ)
  | letPair hs _ _ ih1 ih2 => exact HasType.letPair hs (ih1 hξ) (ih2 hξ)
  | unit => exact HasType.unit
  | letUnit hs _ _ ih1 ih2 => exact HasType.letUnit hs (ih1 hξ) (ih2 hξ)
  | @tlam Δ0 _ _ _ _ ih =>
      refine HasType.tlam (ih fun i B hi => ?_)
      rw [List.getElem?_map] at hi ⊢
      cases h0 : Δ0[i]? with
      | none => rw [h0] at hi; cases hi
      | some B0 => rw [h0] at hi; cases hi; rw [hξ i B0 h0]; rfl
  | tapp _ ih => exact HasType.tapp (ih hξ)
  | box hfa hb _ => exact HasType.box (hfa.ren hξ) hb
  | letBang hs _ _ ih1 ih2 =>
      refine HasType.letBang hs (ih1 hξ) (ih2 fun i B hi => ?_)
      cases i with | zero => exact hi | succ j => exact hξ j B hi

private theorem getElem?_insertNone {pre post : List (Option ELLTy)} {i : Nat} {A : ELLTy}
    (h : (pre ++ post)[i]? = some (some A)) :
    (pre ++ none :: post)[if i < pre.length then i else i + 1]? = some (some A) := by
  induction pre generalizing i with
  | nil => simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, List.nil_append]; exact h
  | cons o pre ih =>
      cases i with
      | zero => simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.cons_append] at h ⊢; exact h
      | succ j =>
          simp only [List.length_cons, List.cons_append, List.getElem?_cons_succ] at h ⊢
          by_cases hlt : j < pre.length
          · have hlt' : j + 1 < pre.length + 1 := Nat.succ_lt_succ hlt
            simp only [hlt', ↓reduceIte, List.getElem?_cons_succ]
            simpa only [hlt, ↓reduceIte] using ih h
          · have hlt' : ¬ (j + 1 < pre.length + 1) := by omega
            simp only [hlt', ↓reduceIte, List.getElem?_cons_succ]
            simpa only [hlt, ↓reduceIte] using ih h

/-- Weakening a linear context by prepending an unavailable `none` slot (`renLin (· + 1)`). -/
theorem hasType_weaken_lin0 {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) : HasType Δ (none :: Γ) (renLin (· + 1) t) A := by
  have gen : ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy},
      HasType Δ Γ t A → ∀ (pre post : List (Option ELLTy)), Γ = pre ++ post →
        HasType Δ (pre ++ none :: post)
          (renLin (fun i => if i < pre.length then i else i + 1) t) A := by
    intro Δ Γ t A ht
    induction ht with
    | var hi => intro pre post hEq; subst hEq; exact HasType.var (getElem?_insertNone hi)
    | @lam _ _ _ A0 _ _ ih =>
        intro pre post hEq
        have h1 := ih (some A0 :: pre) post (by simp [hEq])
        have hf : (fun i => if i < (some A0 :: pre).length then i else i + 1) =
            liftRen (fun i => if i < pre.length then i else i + 1) := by
          funext i; cases i with
          | zero => simp [liftRen]
          | succ k => simp only [List.length_cons, liftRen]; split <;> split <;> omega
        rw [hf] at h1; exact HasType.lam h1
    | app hs _ _ ih1 ih2 =>
        intro pre post hEq; subst hEq
        obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := hs.insertNone
        have h1 := ih1 p1 q1 e1; rw [l1] at h1
        have h2 := ih2 p2 q2 e2; rw [l2] at h2
        exact HasType.app hs' h1 h2
    | pair hs _ _ ih1 ih2 =>
        intro pre post hEq; subst hEq
        obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := hs.insertNone
        have h1 := ih1 p1 q1 e1; rw [l1] at h1
        have h2 := ih2 p2 q2 e2; rw [l2] at h2
        exact HasType.pair hs' h1 h2
    | @letPair _ _ _ _ _ _ A0 B0 _ hs _ _ ih1 ih2 =>
        intro pre post hEq; subst hEq
        obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := hs.insertNone
        have h1 := ih1 p1 q1 e1; rw [l1] at h1
        have h2 := ih2 (some A0 :: some B0 :: p2) q2 (by simp [e2])
        have hf : (fun i => if i < (some A0 :: some B0 :: p2).length then i else i + 1) =
            liftRen2 (fun i => if i < pre.length then i else i + 1) := by
          funext i; cases i with
          | zero => simp [liftRen2, liftRen]
          | succ k =>
              cases k with
              | zero => simp [liftRen2, liftRen]
              | succ j => simp only [List.length_cons, l2, liftRen2, liftRen]; split <;> split <;> omega
        rw [hf] at h2; exact HasType.letPair hs' h1 h2
    | unit => intro pre post hEq; subst hEq; exact HasType.unit
    | letUnit hs _ _ ih1 ih2 =>
        intro pre post hEq; subst hEq
        obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := hs.insertNone
        have h1 := ih1 p1 q1 e1; rw [l1] at h1
        have h2 := ih2 p2 q2 e2; rw [l2] at h2
        exact HasType.letUnit hs' h1 h2
    | tlam _ ih =>
        intro pre post hEq; subst hEq
        refine HasType.tlam ?_
        have h1 := ih (pre.map (Option.map (renTy (· + 1))))
          (post.map (Option.map (renTy (· + 1)))) (by rw [List.map_append])
        simpa only [List.length_map, List.map_append, List.map_cons, Option.map_none] using h1
    | tapp _ ih => intro pre post hEq; exact HasType.tapp (ih pre post hEq)
    | box hfa hb _ => intro pre post hEq; subst hEq; exact HasType.box hfa hb
    | letBang hs _ _ ih1 ih2 =>
        intro pre post hEq; subst hEq
        obtain ⟨p1, q1, p2, q2, e1, e2, l1, l2, hs'⟩ := hs.insertNone
        have h1 := ih1 p1 q1 e1; rw [l1] at h1
        have h2 := ih2 p2 q2 e2; rw [l2] at h2
        exact HasType.letBang hs' h1 h2
  have h0 := gen h [] Γ rfl
  have hf : (fun i => if i < ([] : List (Option ELLTy)).length then i else i + 1) = (· + 1) := by
    funext i; simp
  rwa [hf] at h0

private theorem getElem?_append {Γ Γ_ext : List (Option ELLTy)} {i : Nat} {A : ELLTy}
    (hi : Γ[i]? = some (some A)) : (Γ ++ Γ_ext)[i]? = some (some A) := by
  have hlt : i < Γ.length := by
    rcases Nat.lt_or_ge i Γ.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hi; cases hi
  rw [List.getElem?_append_left hlt]; exact hi

/-- Weakening a linear context on the right by appending an all-`none` context. -/
theorem hasType_weaken_lin_append {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm}
    {A : ELLTy} (h : HasType Δ Γ t A) {Γ_ext : List (Option ELLTy)} (he : CtxEmpty Γ_ext) :
    HasType Δ (Γ ++ Γ_ext) t A := by
  induction h generalizing Γ_ext with
  | var hi => exact HasType.var (getElem?_append hi)
  | lam _ ih => exact HasType.lam (ih he)
  | app hs _ _ ih1 ih2 => exact HasType.app (hs.appendEmpty he) (ih1 he) (ih2 he)
  | pair hs _ _ ih1 ih2 => exact HasType.pair (hs.appendEmpty he) (ih1 he) (ih2 he)
  | letPair hs _ _ ih1 ih2 => exact HasType.letPair (hs.appendEmpty he) (ih1 he) (ih2 he)
  | unit => exact HasType.unit
  | letUnit hs _ _ ih1 ih2 => exact HasType.letUnit (hs.appendEmpty he) (ih1 he) (ih2 he)
  | tlam _ ih =>
      refine HasType.tlam ?_
      have h1 := ih (he.map (f := renTy (· + 1)))
      simpa only [List.map_append] using h1
  | tapp _ ih => exact HasType.tapp (ih he)
  | box hfa hb _ => exact HasType.box hfa hb
  | letBang hs _ _ ih1 ih2 => exact HasType.letBang (hs.appendEmpty he) (ih1 he) (ih2 he)

/-- Prepending `n` unavailable `none` slots shifts a term by `renLin (· + n)`. -/
theorem hasType_weaken_lin_prefix {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm}
    {A : ELLTy} (n : Nat) (h : HasType Δ Γ t A) :
    HasType Δ (List.replicate n none ++ Γ) (renLin (· + n) t) A := by
  induction n with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      have h0 : (fun i => i + 0) = id := funext Nat.add_zero
      rwa [h0, renLin_id]
  | succ k ih =>
      have h1 := hasType_weaken_lin0 ih
      rw [renLin_renLin] at h1
      have hf : (fun i => i + k + 1) = (fun i => i + (k + 1)) := funext (fun i => Nat.add_assoc i k 1)
      rw [hf] at h1
      simpa only [List.replicate_succ, List.cons_append] using h1

/-- Affine weakening of a typing judgment along a linear context split `Γ = Γ₁ ⋈ Γ₂` (left half). -/
theorem hasType_weaken_split_left {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)}
    {t : ELLTerm} {A : ELLTy} (ht : HasType Δ Γ₁ t A) (hsp : CtxSplit Γ Γ₁ Γ₂) :
    HasType Δ Γ t A := by
  induction ht generalizing Γ Γ₂ with
  | var hi => exact HasType.var (hsp.sub.1 _ _ hi)
  | lam _ ih => exact HasType.lam (ih (CtxSplit.left hsp))
  | app hs _ hu ih1 _ =>
      obtain ⟨Γm, ha, hb⟩ := hsp.symm.assoc hs
      exact HasType.app ha (ih1 hb.symm) hu
  | pair hs _ hv ih1 _ =>
      obtain ⟨Γm, ha, hb⟩ := hsp.symm.assoc hs
      exact HasType.pair ha (ih1 hb.symm) hv
  | letPair hs _ hb0 ih1 _ =>
      obtain ⟨Γm, ha, hb⟩ := hsp.symm.assoc hs
      exact HasType.letPair ha (ih1 hb.symm) hb0
  | unit => exact HasType.unit
  | letUnit hs _ ht0 ih1 _ =>
      obtain ⟨Γm, ha, hb⟩ := hsp.symm.assoc hs
      exact HasType.letUnit ha (ih1 hb.symm) ht0
  | tlam _ ih => exact HasType.tlam (ih hsp.map)
  | tapp _ ih => exact HasType.tapp (ih hsp)
  | box hfa hb => exact HasType.box hfa hb
  | letBang hs _ ht0 ih1 _ =>
      obtain ⟨Γm, ha, hb⟩ := hsp.symm.assoc hs
      exact HasType.letBang ha (ih1 hb.symm) ht0

/-- Affine weakening of a typing judgment along a linear context split `Γ = Γ₁ ⋈ Γ₂` (right half). -/
theorem hasType_weaken_split_right {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)}
    {t : ELLTerm} {A : ELLTy} (ht : HasType Δ Γ₂ t A) (hsp : CtxSplit Γ Γ₁ Γ₂) :
    HasType Δ Γ t A :=
  hasType_weaken_split_left ht hsp.symm

/-- Typing relation for parallel linear substitutions `ρ` mapping context `Γ` into `Γ'`. -/
inductive SubstCtx (Δ : List ELLTy) :
    (Nat → ELLTerm) → List (Option ELLTy) → List (Option ELLTy) → Prop where
  -- Empty source context may drop any unused target context via affine weakening.
  | nil {ρ : Nat → ELLTerm} {Γ' : List (Option ELLTy)} : SubstCtx Δ ρ [] Γ'
  -- An unavailable slot `none` skips `ρ 0` and shifts the substitution index.
  | consNone {ρ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)} :
      SubstCtx Δ (fun i => ρ (i + 1)) Γ Γ' → SubstCtx Δ ρ (none :: Γ) Γ'
  -- An active slot `some A` splits the target context `Γ' = Γ₁ ⋈ Γ₂`, typing `ρ 0 : A` in `Γ₁`
  -- and the remaining slots in `Γ₂`.
  | consSome {ρ : Nat → ELLTerm} {Γ Γ' Γ₁ Γ₂ : List (Option ELLTy)} {A : ELLTy} :
      CtxSplit Γ' Γ₁ Γ₂ → HasType Δ Γ₁ (ρ 0) A →
      SubstCtx Δ (fun i => ρ (i + 1)) Γ Γ₂ → SubstCtx Δ ρ (some A :: Γ) Γ'

/-- Congruence of `SubstCtx` on all indices in range of `Γ`. -/
theorem SubstCtx.congr {Δ : List ELLTy} {ρ₁ ρ₂ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)}
    (h : SubstCtx Δ ρ₁ Γ Γ') (heq : ∀ i < Γ.length, ρ₁ i = ρ₂ i) : SubstCtx Δ ρ₂ Γ Γ' := by
  induction h generalizing ρ₂ with
  | nil => exact SubstCtx.nil
  | consNone _ ih =>
      exact SubstCtx.consNone (ih (fun i hi => heq (i + 1) (Nat.succ_lt_succ hi)))
  | consSome hsp ht _ ih =>
      rw [heq 0 (Nat.zero_lt_succ _)] at ht
      exact SubstCtx.consSome hsp ht (ih (fun i hi => heq (i + 1) (Nat.succ_lt_succ hi)))

/-- Looking up an active slot `Γ[i]? = some (some A)` in `SubstCtx Δ ρ Γ Γ'` types `ρ i : A` in `Γ'`. -/
theorem SubstCtx.lookup {Δ : List ELLTy} {ρ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)}
    (h : SubstCtx Δ ρ Γ Γ') : ∀ {i : Nat} {A : ELLTy}, Γ[i]? = some (some A) → HasType Δ Γ' (ρ i) A := by
  induction h with
  | nil => intro i _ hi; cases hi
  | consNone _ ih =>
      intro i A hi
      cases i with
      | zero => cases hi
      | succ j => exact ih hi
  | consSome hsp ht _ ih =>
      intro i B hi
      cases i with
      | zero => cases hi; exact hasType_weaken_split_left ht hsp
      | succ j => exact hasType_weaken_split_right (ih hi) hsp

/-- Splitting a source context splits any `SubstCtx` into matching target halves. -/
theorem SubstCtx.split {Δ : List ELLTy} {ρ : Nat → ELLTerm} {Γ Γ₁ Γ₂ Γ' : List (Option ELLTy)}
    (hsp : CtxSplit Γ Γ₁ Γ₂) (hsub : SubstCtx Δ ρ Γ Γ') :
    ∃ Γ₁' Γ₂', CtxSplit Γ' Γ₁' Γ₂' ∧ SubstCtx Δ ρ Γ₁ Γ₁' ∧ SubstCtx Δ ρ Γ₂ Γ₂' := by
  induction hsp generalizing ρ Γ' with
  | nil =>
      cases hsub with
      | nil => exact ⟨Γ', emptyLike Γ', ctxSplit_emptyRight Γ', SubstCtx.nil, SubstCtx.nil⟩
  | none _ ih =>
      cases hsub with
      | consNone h' =>
          obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := ih h'
          exact ⟨Γ₁', Γ₂', hsp', SubstCtx.consNone hs1, SubstCtx.consNone hs2⟩
  | left _ ih =>
      cases hsub with
      | consSome hsp0 ht0 hrest =>
          obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := ih hrest
          obtain ⟨Γm, hma, hmb⟩ := hsp0.assoc hsp'
          exact ⟨Γm, Γ₂', hma, SubstCtx.consSome hmb ht0 hs1, SubstCtx.consNone hs2⟩
  | right _ ih =>
      cases hsub with
      | consSome hsp0 ht0 hrest =>
          obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := ih hrest
          obtain ⟨Γm, hma, hmb⟩ := hsp0.assoc hsp'.symm
          exact ⟨Γ₁', Γm, hma.symm, SubstCtx.consNone hs1, SubstCtx.consSome hmb ht0 hs2⟩

/-- Lifting `SubstCtx` under `none :: Γ'`. -/
theorem SubstCtx.weaken_lin0 {Δ : List ELLTy} {ρ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)}
    (h : SubstCtx Δ ρ Γ Γ') : SubstCtx Δ (fun i => renLin (· + 1) (ρ i)) Γ (none :: Γ') := by
  induction h with
  | nil => exact SubstCtx.nil
  | consNone _ ih => exact SubstCtx.consNone ih
  | consSome hsp ht _ ih => exact SubstCtx.consSome (CtxSplit.none hsp) (hasType_weaken_lin0 ht) ih

/-- Lifting `SubstCtx` under `lam` (`liftLinSubst`). -/
theorem SubstCtx.lift {Δ : List ELLTy} {ρ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)}
    (A : ELLTy) (h : SubstCtx Δ ρ Γ Γ') :
    SubstCtx Δ (liftLinSubst ρ) (some A :: Γ) (some A :: Γ') :=
  SubstCtx.consSome (CtxSplit.left (ctxSplit_emptyLeft Γ'))
    (HasType.var rfl) h.weaken_lin0

/-- Lifting `SubstCtx` under `letBang` (`shiftBangLinSubst`). -/
theorem SubstCtx.shiftBang {Δ : List ELLTy} {ρ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)}
    (A : ELLTy) (h : SubstCtx Δ ρ Γ Γ') : SubstCtx (A :: Δ) (shiftBangLinSubst ρ) Γ Γ' := by
  induction h with
  | nil => exact SubstCtx.nil
  | consNone _ ih => exact SubstCtx.consNone ih
  | consSome hsp ht _ ih => exact SubstCtx.consSome hsp (hasType_renBang ht (fun _ _ hx => hx)) ih

/-- Lifting `SubstCtx` under type renaming `renTy (· + 1)`. -/
theorem SubstCtx.mapTy {Δ : List ELLTy} {ρ : Nat → ELLTerm} {Γ Γ' : List (Option ELLTy)}
    (h : SubstCtx Δ ρ Γ Γ') :
    SubstCtx (Δ.map (renTy (· + 1))) ρ (Γ.map (Option.map (renTy (· + 1))))
      (Γ'.map (Option.map (renTy (· + 1)))) := by
  have heq : ∀ T : ELLTy, substTy (fun i => .tvar (i + 1)) T = renTy (· + 1) T := by
    intro T; rw [← substTy_tvar (renTy (· + 1) T), substTy_renTy]
  induction h with
  | nil => exact SubstCtx.nil
  | consNone _ ih => exact SubstCtx.consNone ih
  | @consSome _ _ _ Γ₁ _ _ hsp ht _ ih =>
      have ht' := hasType_substTy ht (fun i => .tvar (i + 1))
      have hΔ : List.map (substTy (fun i => .tvar (i + 1))) Δ = List.map (renTy (· + 1)) Δ := by
        congr 1; funext T; exact heq T
      have hΓ : List.map (Option.map (substTy (fun i => .tvar (i + 1)))) Γ₁ =
          List.map (Option.map (renTy (· + 1))) Γ₁ := by
        congr 1; funext o; cases o with | none => rfl | some T => exact congrArg some (heq T)
      rw [hΔ, hΓ, heq] at ht'
      exact SubstCtx.consSome hsp.map ht' ih

/-- **Parallel Linear Substitution Typing Lemma (`hasType_substLin`).** -/
theorem hasType_substLin {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (ht : HasType Δ Γ t A) :
    ∀ {ρ : Nat → ELLTerm} {Γ' : List (Option ELLTy)},
      SubstCtx Δ ρ Γ Γ' → HasType Δ Γ' (substLin ρ t) A := by
  induction ht with
  | var hi => intro _ _ hsub; exact hsub.lookup hi
  | lam _ ih => intro _ _ hsub; exact HasType.lam (ih (hsub.lift _))
  | app hsp _ _ ih1 ih2 =>
      intro _ _ hsub; obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := hsub.split hsp
      exact HasType.app hsp' (ih1 hs1) (ih2 hs2)
  | pair hsp _ _ ih1 ih2 =>
      intro _ _ hsub; obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := hsub.split hsp
      exact HasType.pair hsp' (ih1 hs1) (ih2 hs2)
  | letPair hsp _ _ ih1 ih2 =>
      intro _ _ hsub; obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := hsub.split hsp
      exact HasType.letPair hsp' (ih1 hs1) (ih2 ((hs2.lift _).lift _))
  | unit => intro _ _ _; exact HasType.unit
  | letUnit hsp _ _ ih1 ih2 =>
      intro _ _ hsub; obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := hsub.split hsp
      exact HasType.letUnit hsp' (ih1 hs1) (ih2 hs2)
  | tlam _ ih => intro _ _ hsub; exact HasType.tlam (ih hsub.mapTy)
  | tapp _ ih => intro _ _ hsub; exact HasType.tapp (ih hsub)
  | box hfa hb => intro _ _ _; exact HasType.box hfa hb
  | letBang hsp _ _ ih1 ih2 =>
      intro _ _ hsub; obtain ⟨Γ₁', Γ₂', hsp', hs1, hs2⟩ := hsub.split hsp
      exact HasType.letBang hsp' (ih1 hs1) (ih2 (hs2.shiftBang _))

/-- Identity substitution `SubstCtx Δ .var Γ Γ`. -/
theorem substCtx_id (Δ : List ELLTy) (Γ : List (Option ELLTy)) : SubstCtx Δ .var Γ Γ := by
  induction Γ with
  | nil => exact SubstCtx.nil
  | cons o _ ih =>
      cases o with
      | none => exact SubstCtx.consNone ih.weaken_lin0
      | some A =>
          have h : liftLinSubst .var = .var := by funext i; cases i <;> rfl
          rw [← h]
          exact ih.lift A

/-- Single linear substitution preserves typing (`β_⊸` subject reduction). -/
theorem hasType_substLin0 {Δ : List ELLTy} {Γ Γ₁ Γ₂ : List (Option ELLTy)} {t u : ELLTerm}
    {A B : ELLTy} (hsp : CtxSplit Γ Γ₁ Γ₂) (ht : HasType Δ (some A :: Γ₁) t B)
    (hu : HasType Δ Γ₂ u A) : HasType Δ Γ (substLin0 u t) B :=
  hasType_substLin ht (SubstCtx.consSome hsp.symm hu (substCtx_id Δ Γ₁))

/-- Double linear substitution preserves typing (`β_⊗` subject reduction). -/
theorem hasType_substLin01 {Δ : List ELLTy} {Γ Γ₁₂ Γ₁ Γ₂ Γ₃ : List (Option ELLTy)}
    {t u v : ELLTerm} {A B C : ELLTy}
    (hspOuter : CtxSplit Γ Γ₁₂ Γ₃) (hspPair : CtxSplit Γ₁₂ Γ₁ Γ₂)
    (hu : HasType Δ Γ₁ u A) (hv : HasType Δ Γ₂ v B)
    (ht : HasType Δ (some A :: some B :: Γ₃) t C) :
    HasType Δ Γ (substLin01 u v t) C := by
  obtain ⟨Γ₂₃, h23a, h23b⟩ := hspOuter.symm.assoc hspPair.symm
  exact hasType_substLin ht
    (SubstCtx.consSome h23a.symm hu (SubstCtx.consSome h23b.symm hv (substCtx_id Δ Γ₃)))

/-- Typing invariant for a parallel exponential substitution `θ` from `Δ` to `Δ'`. -/
def BangSubstTyping (Δ Δ' : List ELLTy) (θ : Nat → Sum Nat (List Nat × ELLTerm)) : Prop :=
  ∀ k A, Δ[k]? = some A →
    match θ k with
    | .inl y => Δ'[y]? = some A
    | .inr (xs, body) =>
        ∃ As, CaptureTyping Δ' xs As ∧ HasType [] (As.map some) body A

/-- `liftBangSubst` preserves `BangSubstTyping`. -/
theorem BangSubstTyping.lift {Δ Δ' : List ELLTy} {θ : Nat → Sum Nat (List Nat × ELLTerm)}
    (A : ELLTy) (h : BangSubstTyping Δ Δ' θ) :
    BangSubstTyping (A :: Δ) (A :: Δ') (liftBangSubst θ) := by
  intro k B hk
  cases k with
  | zero => exact hk
  | succ j =>
      simp only [liftBangSubst]
      have hj := h j B hk
      cases hθ : θ j with
      | inl _ => rw [hθ] at hj; exact hj
      | inr p =>
          rw [hθ] at hj
          obtain ⟨As, hfa, hb⟩ := hj
          exact ⟨As, hfa.ren (fun _ _ hx => hx), hb⟩

/-- `BangSubstTyping` lifts under type renaming `renTy (· + 1)`. -/
theorem BangSubstTyping.mapTy {Δ Δ' : List ELLTy} {θ : Nat → Sum Nat (List Nat × ELLTerm)}
    (h : BangSubstTyping Δ Δ' θ) :
    BangSubstTyping (Δ.map (renTy (· + 1))) (Δ'.map (renTy (· + 1))) θ := by
  intro k B hk
  rw [List.getElem?_map] at hk
  cases h0 : Δ[k]? with
  | none => rw [h0] at hk; cases hk
  | some B0 =>
      rw [h0] at hk; cases hk
      have h1 := h k B0 h0
      cases hθ : θ k with
      | inl _ => dsimp only; rw [hθ] at h1; rw [List.getElem?_map, h1]; rfl
      | inr p =>
          dsimp only
          rw [hθ] at h1
          obtain ⟨As, hfa, hb⟩ := h1
          refine ⟨As.map (renTy (· + 1)), hfa.mapTy (renTy (· + 1)), ?_⟩
          have heq : ∀ T : ELLTy, substTy (fun i => .tvar (i + 1)) T = renTy (· + 1) T := by
            intro T; rw [← substTy_tvar (renTy (· + 1) T), substTy_renTy]
          have hb' := hasType_substTy hb (fun i => .tvar (i + 1))
          have hmap : List.map (Option.map (substTy (fun i => .tvar (i + 1)))) (As.map some) =
              (As.map (renTy (· + 1))).map some := by
            rw [List.map_map, List.map_map]; congr 1; funext T
            simp only [Function.comp_apply, Option.map_some, heq]
          rw [List.map_nil, hmap, heq] at hb'
          exact hb'

private theorem replicate_add_none (a b : Nat) :
    List.replicate (a + b) (Option.none : Option ELLTy) =
      List.replicate a Option.none ++ List.replicate b Option.none := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem ctxSplit_prefix_slot (off : Nat) (A : ELLTy) (As' : List ELLTy) :
    CtxSplit (List.replicate off none ++ some A :: As'.map some)
      (List.replicate off none ++ some A :: List.replicate As'.length none)
      (List.replicate (off + 1) none ++ As'.map some) := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  induction off with
  | zero =>
      refine CtxSplit.left ?_
      induction As' with | nil => exact CtxSplit.nil | cons _ _ ih => exact CtxSplit.right ih
  | succ _ ih => exact CtxSplit.none ih

private theorem ctxSplit_prefix_block (off : Nat) (Bs As' : List ELLTy) :
    CtxSplit (List.replicate off none ++ (Bs.map some ++ As'.map some))
      (List.replicate off none ++ Bs.map some ++ List.replicate As'.length none)
      (List.replicate (off + Bs.length) none ++ As'.map some) := by
  rw [replicate_add_none, List.append_assoc, List.append_assoc]
  induction off with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      induction Bs with
      | nil =>
          simp only [List.length_nil, List.replicate_zero, List.map_nil, List.nil_append]
          induction As' with | nil => exact CtxSplit.nil | cons _ _ ih => exact CtxSplit.right ih
      | cons _ _ ih => exact CtxSplit.left ih
  | succ _ ih => exact CtxSplit.none ih

private theorem ctxSingle_prefix_slot (off : Nat) (A : ELLTy) (n : Nat) :
    CtxSingle (List.replicate off none ++ some A :: List.replicate n none) off A := by
  induction off with
  | zero => exact CtxSingle.here (replicate_none_empty n)
  | succ _ ih => exact CtxSingle.there ih

private theorem expandBangListAux_typing {Δ Δ' : List ELLTy}
    {θ : Nat → Sum Nat (List Nat × ELLTerm)} (hθ : BangSubstTyping Δ Δ' θ) :
    ∀ (off : Nat) (ys : List Nat) (As : List ELLTy),
      CaptureTyping Δ ys As →
      let r := expandBangListAux θ off ys
      ∃ As', CaptureTyping Δ' r.1 As' ∧
        SubstCtx [] (listToLinSubst r.2.1) (As.map some)
          (List.replicate off none ++ As'.map some) := by
  intro off ys
  induction ys generalizing off with
  | nil =>
      intro As hfa; cases hfa
      exact ⟨[], CaptureTyping.nil, SubstCtx.nil⟩
  | cons y ys ih =>
      intro As hfa
      cases hfa with
      | cons hy hrest =>
          simp only [expandBangListAux]
          have hy' := hθ y _ hy
          cases hθy : θ y with
          | inl y' =>
              dsimp only
              rw [hθy] at hy'
              obtain ⟨As', hfa', hsub'⟩ := ih (off + 1) _ hrest
              refine ⟨_ :: As', CaptureTyping.cons hy' hfa', ?_⟩
              have hlen := (expandBangListAux_lengths θ (off + 1) ys).1
              have hrest_len := hrest.length_eq
              exact SubstCtx.consSome (ctxSplit_prefix_slot off _ As')
                (HasType.var (ctxSingle_prefix_slot off _ As'.length).getElem?)
                (hsub'.congr (fun i hi => by
                  rw [List.length_map, ← hrest_len, ← hlen] at hi
                  exact (listToLinSubst_cons_succ hi).symm))
          | inr p =>
              dsimp only
              rcases p with ⟨xs, body⟩
              rw [hθy] at hy'
              obtain ⟨Bs, hfaB, hbody⟩ := hy'
              obtain ⟨As', hfa', hsub'⟩ := ih (off + xs.length) _ hrest
              refine ⟨Bs ++ As', hfaB.append hfa', ?_⟩
              rw [List.map_append]
              have hsp := ctxSplit_prefix_block off Bs As'
              rw [← hfaB.length_eq] at hsp
              have hlen := (expandBangListAux_lengths θ (off + xs.length) ys).1
              have hrest_len := hrest.length_eq
              exact SubstCtx.consSome hsp
                (hasType_weaken_lin_append (hasType_weaken_lin_prefix off hbody)
                  (replicate_none_empty As'.length))
                (hsub'.congr (fun i hi => by
                  rw [List.length_map, ← hrest_len, ← hlen] at hi
                  exact (listToLinSubst_cons_succ hi).symm))

/-- **Parallel Exponential Substitution Typing Lemma (`hasType_substBangPar`).** -/
theorem hasType_substBangPar {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (ht : HasType Δ Γ t A) :
    ∀ {Δ' : List ELLTy} {θ : Nat → Sum Nat (List Nat × ELLTerm)},
      BangSubstTyping Δ Δ' θ → HasType Δ' Γ (substBangPar θ t) A := by
  induction ht with
  | var hi => intro _ _ _; exact HasType.var hi
  | lam _ ih => intro _ _ hθ; exact HasType.lam (ih hθ)
  | app hsp _ _ ih1 ih2 => intro _ _ hθ; exact HasType.app hsp (ih1 hθ) (ih2 hθ)
  | pair hsp _ _ ih1 ih2 => intro _ _ hθ; exact HasType.pair hsp (ih1 hθ) (ih2 hθ)
  | letPair hsp _ _ ih1 ih2 => intro _ _ hθ; exact HasType.letPair hsp (ih1 hθ) (ih2 hθ)
  | unit => intro _ _ _; exact HasType.unit
  | letUnit hsp _ _ ih1 ih2 => intro _ _ hθ; exact HasType.letUnit hsp (ih1 hθ) (ih2 hθ)
  | tlam _ ih => intro _ _ hθ; exact HasType.tlam (ih hθ.mapTy)
  | tapp _ ih => intro _ _ hθ; exact HasType.tapp (ih hθ)
  | box hfa hb =>
      intro _ _ hθ
      obtain ⟨As', hfa', hsub'⟩ := expandBangListAux_typing hθ 0 _ _ hfa
      simp only [List.replicate_zero, List.nil_append] at hsub'
      exact HasType.box hfa' (hasType_substLin hb hsub')
  | letBang hsp _ _ ih1 ih2 =>
      intro _ _ hθ; exact HasType.letBang hsp (ih1 hθ) (ih2 (hθ.lift _))

/-- Single exponential substitution preserves typing (`β_!` subject reduction). -/
theorem hasType_substBang0 {Δ : List ELLTy} {Γ : List (Option ELLTy)} {xs : List Nat}
    {As : List ELLTy} {body t : ELLTerm} {A B : ELLTy}
    (hfa : CaptureTyping Δ xs As) (hb : HasType [] (As.map some) body A)
    (ht : HasType (A :: Δ) Γ t B) : HasType Δ Γ (substBang0 xs body t) B := by
  refine hasType_substBangPar ht ?_
  intro k C hk
  cases k with
  | zero => cases hk; exact ⟨As, hfa, hb⟩
  | succ _ => exact hk

/-! ## Section 4: Operational Semantics, Subject Reduction, and Box-Depth Preservation -/

/-- Core `β`-reduction relation (`ELLBetaStep`): the five principal contractions (`β_⊸`, `β_⊗`,
`β_1`, `β_∀`, `β_!`) closed under all term contexts (including inside `box` bodies). -/
inductive ELLBetaStep : ELLTerm → ELLTerm → Prop where
  -- Linear `β_⊸`: `(λ x. t) u ⟶ t[u / x]`.
  | betaLam (t u : ELLTerm) : ELLBetaStep (.app (.lam t) u) (substLin0 u t)
  -- Tensor `β_⊗`: `let ⟨x, y⟩ = ⟨u, v⟩ in t ⟶ t[u / x, v / y]`.
  | betaPair (u v t : ELLTerm) : ELLBetaStep (.letPair (.pair u v) t) (substLin01 u v t)
  -- Unit `β_1`: `let () = () in t ⟶ t`.
  | betaUnit (t : ELLTerm) : ELLBetaStep (.letUnit .unit t) t
  -- Second-order `β_∀`: `(Λ α. t) [B] ⟶ t`.
  | betaForall (t : ELLTerm) : ELLBetaStep (.tapp (.tlam t)) t
  -- Stratified exponential `β_!`: `let! d = ![xs] body in t ⟶ t[(xs, body) / d]`.
  | betaBang (xs : List Nat) (body t : ELLTerm) :
      ELLBetaStep (.letBang (.box xs body) t) (substBang0 xs body t)
  -- Congruence under `lam`.
  | lam {t t' : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.lam t) (.lam t')
  -- Congruence on the left of `app`.
  | appL {t t' u : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.app t u) (.app t' u)
  -- Congruence on the right of `app`.
  | appR {t u u' : ELLTerm} : ELLBetaStep u u' → ELLBetaStep (.app t u) (.app t u')
  -- Congruence on the left of `pair`.
  | pairL {t t' u : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.pair t u) (.pair t' u)
  -- Congruence on the right of `pair`.
  | pairR {t u u' : ELLTerm} : ELLBetaStep u u' → ELLBetaStep (.pair t u) (.pair t u')
  -- Congruence on the scrutinee of `letPair`.
  | letPairL {p p' t : ELLTerm} : ELLBetaStep p p' → ELLBetaStep (.letPair p t) (.letPair p' t)
  -- Congruence on the body of `letPair`.
  | letPairR {p t t' : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.letPair p t) (.letPair p t')
  -- Congruence on the scrutinee of `letUnit`.
  | letUnitL {u u' t : ELLTerm} : ELLBetaStep u u' → ELLBetaStep (.letUnit u t) (.letUnit u' t)
  -- Congruence on the body of `letUnit`.
  | letUnitR {u t t' : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.letUnit u t) (.letUnit u t')
  -- Congruence under `tlam`.
  | tlam {t t' : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.tlam t) (.tlam t')
  -- Congruence under `tapp`.
  | tapp {t t' : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.tapp t) (.tapp t')
  -- Congruence inside a `box` body.
  | boxBody {xs : List Nat} {body body' : ELLTerm} :
      ELLBetaStep body body' → ELLBetaStep (.box xs body) (.box xs body')
  -- Congruence on the scrutinee of `letBang`.
  | letBangL {e e' t : ELLTerm} : ELLBetaStep e e' → ELLBetaStep (.letBang e t) (.letBang e' t)
  -- Congruence on the body of `letBang`.
  | letBangR {e t t' : ELLTerm} : ELLBetaStep t t' → ELLBetaStep (.letBang e t) (.letBang e t')

/-- Commuting conversions lifting `letBang` out of eliminator head positions (`ELLCommStep`). -/
inductive ELLCommStep : ELLTerm → ELLTerm → Prop where
  -- Lift `letBang` out of `app` head.
  | commApp (e t u : ELLTerm) :
      ELLCommStep (.app (.letBang e t) u) (.letBang e (.app t (renBang (· + 1) u)))
  -- Lift `letBang` out of `letPair` scrutinee.
  | commLetPair (e t b : ELLTerm) :
      ELLCommStep (.letPair (.letBang e t) b) (.letBang e (.letPair t (renBang (· + 1) b)))
  -- Lift `letBang` out of `letUnit` scrutinee.
  | commLetUnit (e t b : ELLTerm) :
      ELLCommStep (.letUnit (.letBang e t) b) (.letBang e (.letUnit t (renBang (· + 1) b)))
  -- Lift `letBang` out of `tapp` head.
  | commTApp (e t : ELLTerm) :
      ELLCommStep (.tapp (.letBang e t)) (.letBang e (.tapp t))
  -- Lift `letBang` out of `letBang` scrutinee.
  | commLetBang (e t b : ELLTerm) :
      ELLCommStep (.letBang (.letBang e t) b)
        (.letBang e (.letBang t (renBang (liftRen (· + 1)) b)))
  -- Congruence under `lam`.
  | lam {t t' : ELLTerm} : ELLCommStep t t' → ELLCommStep (.lam t) (.lam t')
  -- Congruence on the left of `app`.
  | appL {t t' u : ELLTerm} : ELLCommStep t t' → ELLCommStep (.app t u) (.app t' u)
  -- Congruence on the right of `app`.
  | appR {t u u' : ELLTerm} : ELLCommStep u u' → ELLCommStep (.app t u) (.app t u')
  -- Congruence on the left of `pair`.
  | pairL {t t' u : ELLTerm} : ELLCommStep t t' → ELLCommStep (.pair t u) (.pair t' u)
  -- Congruence on the right of `pair`.
  | pairR {t u u' : ELLTerm} : ELLCommStep u u' → ELLCommStep (.pair t u) (.pair t u')
  -- Congruence on the scrutinee of `letPair`.
  | letPairL {p p' t : ELLTerm} : ELLCommStep p p' → ELLCommStep (.letPair p t) (.letPair p' t)
  -- Congruence on the body of `letPair`.
  | letPairR {p t t' : ELLTerm} : ELLCommStep t t' → ELLCommStep (.letPair p t) (.letPair p t')
  -- Congruence on the scrutinee of `letUnit`.
  | letUnitL {u u' t : ELLTerm} : ELLCommStep u u' → ELLCommStep (.letUnit u t) (.letUnit u' t)
  -- Congruence on the body of `letUnit`.
  | letUnitR {u t t' : ELLTerm} : ELLCommStep t t' → ELLCommStep (.letUnit u t) (.letUnit u t')
  -- Congruence under `tlam`.
  | tlam {t t' : ELLTerm} : ELLCommStep t t' → ELLCommStep (.tlam t) (.tlam t')
  -- Congruence under `tapp`.
  | tapp {t t' : ELLTerm} : ELLCommStep t t' → ELLCommStep (.tapp t) (.tapp t')
  -- Congruence inside a `box` body.
  | boxBody {xs : List Nat} {body body' : ELLTerm} :
      ELLCommStep body body' → ELLCommStep (.box xs body) (.box xs body')
  -- Congruence on the scrutinee of `letBang`.
  | letBangL {e e' t : ELLTerm} : ELLCommStep e e' → ELLCommStep (.letBang e t) (.letBang e' t)
  -- Congruence on the body of `letBang`.
  | letBangR {e t t' : ELLTerm} : ELLCommStep t t' → ELLCommStep (.letBang e t) (.letBang e t')

/-- Full single-step `ELL2` reduction (`ELLStep`): union of `ELLBetaStep` and `ELLCommStep`. -/
inductive ELLStep : ELLTerm → ELLTerm → Prop where
  -- A principal `β`-reduction step.
  | beta {t t' : ELLTerm} : ELLBetaStep t t' → ELLStep t t'
  -- A `letBang` commuting conversion step.
  | comm {t t' : ELLTerm} : ELLCommStep t t' → ELLStep t t'

/-- Reflexive-transitive closure of a binary relation (constructive, choice-free). -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  -- Zero steps.
  | refl (a : α) : Star R a a
  -- One `R`-step followed by zero or more steps.
  | head {a b c : α} : R a b → Star R b c → Star R a c

/-- Transitivity of `Star R`. -/
theorem Star.trans {α : Type} {R : α → α → Prop} {a b c : α}
    (h1 : Star R a b) (h2 : Star R b c) : Star R a c := by
  induction h1 with | refl => exact h2 | head hab _ ih => exact Star.head hab (ih h2)

/-- Single step lifts to `Star R`. -/
theorem Star.single {α : Type} {R : α → α → Prop} {a b : α} (h : R a b) : Star R a b :=
  Star.head h (Star.refl _)

/-- Monotonicity of `Star` under relation inclusion. -/
theorem Star.mono {α : Type} {R S : α → α → Prop} (hRS : ∀ {a b}, R a b → S a b)
    {a b : α} (h : Star R a b) : Star S a b := by
  induction h with | refl => exact Star.refl _ | head hab _ ih => exact Star.head (hRS hab) ih

/-- Multi-step `ELL2` reduction (`ELLSteps := Star ELLStep`). -/
abbrev ELLSteps := Star ELLStep

/-- A term `t` is normal (`IsNormal t`) when no `ELLStep` applies to it. -/
def IsNormal (t : ELLTerm) : Prop :=
  ∀ t', ¬ ELLStep t t'

/-- Subject reduction for `ELLBetaStep`. -/
theorem ellBetaStep_preserves_typing {t t' : ELLTerm} (hs : ELLBetaStep t t') :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy},
      HasType Δ Γ t A → HasType Δ Γ t' A := by
  induction hs with
  | betaLam _ _ =>
      intro _ _ _ ht
      cases ht with | app hsp hlam hu => cases hlam with | lam hb => exact hasType_substLin0 hsp hb hu
  | betaPair _ _ _ =>
      intro _ _ _ ht
      cases ht with
      | letPair hsp hpair hb =>
          cases hpair with
          | pair hsp2 hu hv => exact hasType_substLin01 hsp hsp2 hu hv hb
  | betaUnit _ =>
      intro _ _ _ ht
      cases ht with
      | letUnit hsp _ hb => exact hasType_weaken_split_right hb hsp
  | betaForall _ =>
      intro Δ Γ _ ht
      cases ht with
      | @tapp _ _ _ _ B htlam =>
          cases htlam with
          | tlam hbody =>
              have hsub := hasType_substTy hbody (substTy0Env B)
              have hΔ : (List.map (renTy (· + 1)) Δ).map (substTy (substTy0Env B)) = Δ := by
                rw [List.map_map]
                have hf : (substTy (substTy0Env B) ∘ renTy (· + 1)) = id := funext (substTy0_shift B)
                rw [hf, List.map_id]
              have hΓ : (List.map (Option.map (renTy (· + 1))) Γ).map
                  (Option.map (substTy (substTy0Env B))) = Γ := by
                rw [List.map_map]
                have hf : (Option.map (substTy (substTy0Env B)) ∘ Option.map (renTy (· + 1))) = id := by
                  funext o; cases o with | none => rfl | some T => exact congrArg some (substTy0_shift B T)
                rw [hf, List.map_id]
              rwa [hΔ, hΓ] at hsub
  | betaBang _ _ _ =>
      intro _ _ _ ht
      cases ht with
      | letBang hsp hbox hb =>
          cases hbox with
          | box hfa hbody => exact hasType_substBang0 hfa hbody (hasType_weaken_split_right hb hsp)
  | lam _ ih => intro _ _ _ ht; cases ht with | lam h => exact HasType.lam (ih h)
  | appL _ ih => intro _ _ _ ht; cases ht with | app hs h1 h2 => exact HasType.app hs (ih h1) h2
  | appR _ ih => intro _ _ _ ht; cases ht with | app hs h1 h2 => exact HasType.app hs h1 (ih h2)
  | pairL _ ih => intro _ _ _ ht; cases ht with | pair hs h1 h2 => exact HasType.pair hs (ih h1) h2
  | pairR _ ih => intro _ _ _ ht; cases ht with | pair hs h1 h2 => exact HasType.pair hs h1 (ih h2)
  | letPairL _ ih => intro _ _ _ ht; cases ht with | letPair hs h1 h2 => exact HasType.letPair hs (ih h1) h2
  | letPairR _ ih => intro _ _ _ ht; cases ht with | letPair hs h1 h2 => exact HasType.letPair hs h1 (ih h2)
  | letUnitL _ ih => intro _ _ _ ht; cases ht with | letUnit hs h1 h2 => exact HasType.letUnit hs (ih h1) h2
  | letUnitR _ ih => intro _ _ _ ht; cases ht with | letUnit hs h1 h2 => exact HasType.letUnit hs h1 (ih h2)
  | tlam _ ih => intro _ _ _ ht; cases ht with | tlam h => exact HasType.tlam (ih h)
  | tapp _ ih => intro _ _ _ ht; cases ht with | tapp h => exact HasType.tapp (ih h)
  | boxBody _ ih => intro _ _ _ ht; cases ht with | box hfa hb => exact HasType.box hfa (ih hb)
  | letBangL _ ih => intro _ _ _ ht; cases ht with | letBang hs h1 h2 => exact HasType.letBang hs (ih h1) h2
  | letBangR _ ih => intro _ _ _ ht; cases ht with | letBang hs h1 h2 => exact HasType.letBang hs h1 (ih h2)

/-- Subject reduction for `ELLCommStep`. -/
theorem ellCommStep_preserves_typing {t t' : ELLTerm} (hs : ELLCommStep t t') :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {A : ELLTy},
      HasType Δ Γ t A → HasType Δ Γ t' A := by
  induction hs with
  | commApp _ _ _ =>
      intro _ _ _ ht
      cases ht with
      | app hsp hlb hu =>
          cases hlb with
          | letBang hsp2 he ht' =>
              obtain ⟨Γm, hma, hmb⟩ := hsp.symm.assoc hsp2.symm
              exact HasType.letBang hma.symm he
                (HasType.app hmb.symm ht' (hasType_renBang hu (fun _ _ h => h)))
  | commLetPair _ _ _ =>
      intro _ _ _ ht
      cases ht with
      | letPair hsp hlb hb =>
          cases hlb with
          | letBang hsp2 he ht' =>
              obtain ⟨Γm, hma, hmb⟩ := hsp.symm.assoc hsp2.symm
              exact HasType.letBang hma.symm he
                (HasType.letPair hmb.symm ht' (hasType_renBang hb (fun _ _ h => h)))
  | commLetUnit _ _ _ =>
      intro _ _ _ ht
      cases ht with
      | letUnit hsp hlb hb =>
          cases hlb with
          | letBang hsp2 he ht' =>
              obtain ⟨Γm, hma, hmb⟩ := hsp.symm.assoc hsp2.symm
              exact HasType.letBang hma.symm he
                (HasType.letUnit hmb.symm ht' (hasType_renBang hb (fun _ _ h => h)))
  | commTApp _ _ =>
      intro _ _ _ ht
      cases ht with | tapp hlb => cases hlb with | letBang hsp he ht' => exact HasType.letBang hsp he (HasType.tapp ht')
  | commLetBang _ _ _ =>
      intro _ _ _ ht
      cases ht with
      | letBang hsp hlb hb =>
          cases hlb with
          | letBang hsp2 he ht' =>
              obtain ⟨Γm, hma, hmb⟩ := hsp.symm.assoc hsp2.symm
              refine HasType.letBang hma.symm he (HasType.letBang hmb.symm ht' ?_)
              exact hasType_renBang hb fun i _ hi => by cases i with | zero => exact hi | succ _ => exact hi
  | lam _ ih => intro _ _ _ ht; cases ht with | lam h => exact HasType.lam (ih h)
  | appL _ ih => intro _ _ _ ht; cases ht with | app hs h1 h2 => exact HasType.app hs (ih h1) h2
  | appR _ ih => intro _ _ _ ht; cases ht with | app hs h1 h2 => exact HasType.app hs h1 (ih h2)
  | pairL _ ih => intro _ _ _ ht; cases ht with | pair hs h1 h2 => exact HasType.pair hs (ih h1) h2
  | pairR _ ih => intro _ _ _ ht; cases ht with | pair hs h1 h2 => exact HasType.pair hs h1 (ih h2)
  | letPairL _ ih => intro _ _ _ ht; cases ht with | letPair hs h1 h2 => exact HasType.letPair hs (ih h1) h2
  | letPairR _ ih => intro _ _ _ ht; cases ht with | letPair hs h1 h2 => exact HasType.letPair hs h1 (ih h2)
  | letUnitL _ ih => intro _ _ _ ht; cases ht with | letUnit hs h1 h2 => exact HasType.letUnit hs (ih h1) h2
  | letUnitR _ ih => intro _ _ _ ht; cases ht with | letUnit hs h1 h2 => exact HasType.letUnit hs h1 (ih h2)
  | tlam _ ih => intro _ _ _ ht; cases ht with | tlam h => exact HasType.tlam (ih h)
  | tapp _ ih => intro _ _ _ ht; cases ht with | tapp h => exact HasType.tapp (ih h)
  | boxBody _ ih => intro _ _ _ ht; cases ht with | box hfa hb => exact HasType.box hfa (ih hb)
  | letBangL _ ih => intro _ _ _ ht; cases ht with | letBang hs h1 h2 => exact HasType.letBang hs (ih h1) h2
  | letBangR _ ih => intro _ _ _ ht; cases ht with | letBang hs h1 h2 => exact HasType.letBang hs h1 (ih h2)

/-- **Subject Reduction (`ellStep_preserves_typing`):**
Every `ELL2` single-step reduction preserves dual-context typing. -/
theorem ellStep_preserves_typing {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t t' : ELLTerm}
    {A : ELLTy} (ht : HasType Δ Γ t A) (hs : ELLStep t t') : HasType Δ Γ t' A := by
  cases hs with
  | beta hb => exact ellBetaStep_preserves_typing hb ht
  | comm hc => exact ellCommStep_preserves_typing hc ht

/-- Multi-step subject reduction. -/
theorem ellSteps_preserves_typing {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t t' : ELLTerm}
    {A : ELLTy} (ht : HasType Δ Γ t A) (hs : ELLSteps t t') : HasType Δ Γ t' A := by
  induction hs with
  | refl => exact ht
  | head h1 _ ih => exact ih (ellStep_preserves_typing ht h1)

/-- **Box-Depth Preservation (`ellStep_preserves_boxDepth`):**
No `ELL2` reduction step ever increases `boxDepth`: `boxDepth t' ≤ boxDepth t`. -/
theorem ellStep_preserves_boxDepth {t t' : ELLTerm} (hs : ELLStep t t') :
    boxDepth t' ≤ boxDepth t := by
  cases hs with
  | beta hb =>
      induction hb with
      | betaLam t u =>
          have h := boxDepth_substLin_le (D := boxDepth u) (t := t) (ρ := substLin0Env u)
            (fun i => by cases i with | zero => exact Nat.le_refl _ | succ _ => exact Nat.zero_le _)
          simp only [substLin0, boxDepth]; omega
      | betaPair u v t =>
          have h := boxDepth_substLin_le (D := max (boxDepth u) (boxDepth v)) (t := t)
            (ρ := substLin01Env u v)
            (fun i => by
              cases i with
              | zero => exact Nat.le_max_left _ _
              | succ k => cases k with | zero => exact Nat.le_max_right _ _ | succ _ => exact Nat.zero_le _)
          simp only [substLin01, boxDepth]; omega
      | betaUnit _ => simp only [boxDepth]; omega
      | betaForall _ => exact Nat.le_refl _
      | betaBang xs body t =>
          have h := boxDepth_substBangPar_le (D := boxDepth body) (t := t)
            (θ := substBang0Env xs body)
            (fun k _ b hk => by
              cases k with
              | zero => injection hk with hp; injection hp with _ hb; subst hb; exact Nat.le_refl _
              | succ _ => cases hk)
          simp only [substBang0, boxDepth]; omega
      | lam _ ih | tlam _ ih | tapp _ ih => exact ih
      | appL _ ih | appR _ ih | pairL _ ih | pairR _ ih | letPairL _ ih | letPairR _ ih
      | letUnitL _ ih | letUnitR _ ih | letBangL _ ih | letBangR _ ih | boxBody _ ih =>
          simp only [boxDepth]; omega
  | comm hc =>
      induction hc with
      | commApp _ _ _ | commLetPair _ _ _ | commLetUnit _ _ _ | commLetBang _ _ _ =>
          simp only [boxDepth, boxDepth_renBang]; omega
      | commTApp _ _ => simp only [boxDepth]; exact Nat.le_refl _
      | lam _ ih | tlam _ ih | tapp _ ih => exact ih
      | appL _ ih | appR _ ih | pairL _ ih | pairR _ ih | letPairL _ ih | letPairR _ ih
      | letUnitL _ ih | letUnitR _ ih | letBangL _ ih | letBangR _ ih | boxBody _ ih =>
          simp only [boxDepth]; omega

/-- Multi-step box-depth preservation. -/
theorem ellSteps_preserves_boxDepth {t t' : ELLTerm} (hs : ELLSteps t t') :
    boxDepth t' ≤ boxDepth t := by
  induction hs with
  | refl => exact Nat.le_refl _
  | head h1 _ ih => exact Nat.le_trans ih (ellStep_preserves_boxDepth h1)

end PNP.ElementaryLinearLogic
