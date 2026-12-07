/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

set_option autoImplicit false

/-!
# Sabry–Felleisen (1993) Computational `λ_c`-Calculus and Administrative-Free CPS Translation

This module establishes the source and target syntax, de Bruijn substitution algebras, the
computational `λ_c` equational theory, and the administrative-free Call-by-Value (CBV)
Continuation-Passing Style (CPS) translation from Amr Sabry and Matthias Felleisen,
*"Reasoning about programs in continuation-passing style"*, *LISP and Symbolic Computation*
**6**(3–4):289–360 (November 1993), `doi:10.1007/bf01019462`.

## Historical Context and Prior Art

- **Gordon D. Plotkin (1975):** Introduced the Call-by-Value `λ_v`-calculus (`β_v`, `η_v`) and
  proved the CPS Simulation Theorem, leaving open the exact characterization of the source
  equational theory corresponding to `β_η`-equivalence on CPS-translated terms.
- **Eugenio Moggi (1988, 1991):** Formulated the computational `λ_c`-calculus using monadic
  `let`-equations.
- **Amr Sabry and Matthias Felleisen (1992 LFP / 1993 LASC, `doi:10.1007/bf01019462`):**
  Solved Plotkin's problem by formulating the `λ_c` axioms (`β_v`, `η_v`, `β_lift`, `β_flat`,
  `β_id`) directly on the untyped CBV `λ`-calculus, constructing the direct-style inverse
  translation `unCPS`, and proving the full Equational Correspondence Theorem.
- **Subsequent Developments:** Flanagan, Sabry, Duba, and Felleisen (1993) extracted A-Normal
  Form (ANF) from the CPS round-trip; Sabry and Wadler (1997, *A Reflection on Call-by-Value*)
  sharpened the correspondence into a Galois connection between source reductions and CPS
  reductions. Several mechanized formalizations of CPS translations and equational
  correspondence exist in Coq, Agda, and Lean.

## Contents

1. **Source CBV `λ`-Calculus (`SrcTerm`, `IsVal`, `SrcVal`, `srcLet`):**
   De Bruijn syntax, syntactic value classification, and full renaming/substitution algebra.
2. **Sabry–Felleisen Computational `λ_c`-Calculus (`LambdaCEq`):**
   Equivalence and congruence closure of `β_v`, `η_v`, `β_lift` (head and value-headed argument),
   `β_flat`, and `β_id`, with renaming and value-substitution stability.
3. **Stratified CPS Target Grammar (`CPSVal`, `CPSCont`, `CPSTerm`):**
   Mutually inductive separation of CPS values (`x`, `λx k. P`), continuations (`k`, `λx. P`),
   and jumps (`K V`, `V₁ V₂ K`), with value renaming/substitution and ambient continuation
   substitution (`substKK`, `substKT`).
4. **Administrative-Free CPS Translation (`cpsTerm`, `cpsVal`, `cpsContTerm`):**
   Optimized Fischer–Plotkin–Sabry CPS translation eliminating administrative redexes during
   translation, together with exact renaming, value-substitution, and continuation-substitution
   commutation theorems.
-/

namespace PNP.SF93LambdaCAndCPSCore

/-! ## Section 1: Source CBV `λ`-Calculus Syntax and Substitution Algebra -/

/-- Source terms of the untyped Call-by-Value `λ`-calculus in de Bruijn representation. -/
inductive SrcTerm : Type
  | var : Nat → SrcTerm
  | lam : SrcTerm → SrcTerm
  | app : SrcTerm → SrcTerm → SrcTerm
  deriving DecidableEq, Repr

/-- Syntactic CBV values: variables and `λ`-abstractions. -/
inductive IsVal : SrcTerm → Prop
  | var (n : Nat) : IsVal (.var n)
  | lam (body : SrcTerm) : IsVal (.lam body)

/-- Boolean decision procedure for `IsVal`. -/
def isValB : SrcTerm → Bool
  | .var _ => true
  | .lam _ => true
  | .app _ _ => false

/-- Characterization of `isValB` as exact reflection of `IsVal`. -/
theorem isValB_eq_true_iff (M : SrcTerm) : isValB M = true ↔ IsVal M := by
  cases M with
  | var n => exact ⟨fun _ => .var n, fun _ => rfl⟩
  | lam body => exact ⟨fun _ => .lam body, fun _ => rfl⟩
  | app M N =>
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Decidability instance for `IsVal`. -/
instance instDecidableIsVal (M : SrcTerm) : Decidable (IsVal M) :=
  decidable_of_iff (isValB M = true) (isValB_eq_true_iff M)

/-- Subtype of syntactic source values. -/
abbrev SrcVal : Type := { M : SrcTerm // IsVal M }

/-- Syntactic CBV `let`-binding `let x = rhs in body`, encoded as `(λx. body) rhs`. -/
def srcLet (rhs body : SrcTerm) : SrcTerm :=
  .app (.lam body) rhs

/-- Lift a variable renaming under one binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Simultaneous variable renaming on `SrcTerm`. -/
def ren (ρ : Nat → Nat) : SrcTerm → SrcTerm
  | .var n => .var (ρ n)
  | .lam M => .lam (ren (liftRen ρ) M)
  | .app M N => .app (ren ρ M) (ren ρ N)

/-- Shift all free de Bruijn indices up by `1` (weakening under one binder). -/
def shift1 (M : SrcTerm) : SrcTerm :=
  ren Nat.succ M

/-- Lift a parallel substitution under one binder. -/
def liftSubst (σ : Nat → SrcTerm) : Nat → SrcTerm
  | 0 => .var 0
  | n + 1 => shift1 (σ n)

/-- Simultaneous parallel substitution on `SrcTerm`. -/
def subst (σ : Nat → SrcTerm) : SrcTerm → SrcTerm
  | .var n => σ n
  | .lam M => .lam (subst (liftSubst σ) M)
  | .app M N => .app (subst σ M) (subst σ N)

/-- Extend a substitution by mapping index `0` to `V` and `n + 1` to `σ n`. -/
def consSubst (V : SrcTerm) (σ : Nat → SrcTerm) : Nat → SrcTerm
  | 0 => V
  | n + 1 => σ n

/-- Capture-avoiding single substitution `M[V/0]`. -/
def subst0 (M V : SrcTerm) : SrcTerm :=
  subst (consSubst V SrcTerm.var) M

/-- Pointwise extensionality for `liftRen`. -/
theorem liftRen_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) (n : Nat) :
    liftRen ρ₁ n = liftRen ρ₂ n := by
  cases n with
  | zero => rfl
  | succ k => simp [liftRen, h k]

/-- Pointwise extensionality for `ren`. -/
theorem ren_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) (M : SrcTerm) :
    ren ρ₁ M = ren ρ₂ M := by
  induction M generalizing ρ₁ ρ₂ with
  | var n => simp [ren, h n]
  | lam M ih =>
    simp only [ren]
    exact congrArg SrcTerm.lam (ih (liftRen_ext h))
  | app M N ihM ihN =>
    simp only [ren]
    rw [ihM h, ihN h]

/-- Lifting the identity renaming yields the identity renaming. -/
theorem liftRen_id (n : Nat) : liftRen id n = id n := by
  cases n <;> rfl

/-- Renaming by `id` is the identity on `SrcTerm`. -/
theorem ren_id (M : SrcTerm) : ren id M = M := by
  induction M with
  | var n => rfl
  | lam M ih =>
    simp only [ren]
    rw [ren_ext liftRen_id, ih]
  | app M N ihM ihN =>
    simp only [ren, ihM, ihN]

/-- Composition law for `liftRen`. -/
theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) (n : Nat) :
    liftRen (fun k => ρ₁ (ρ₂ k)) n = liftRen ρ₁ (liftRen ρ₂ n) := by
  cases n <;> rfl

/-- Composition law for `ren`. -/
theorem ren_comp (ρ₁ ρ₂ : Nat → Nat) (M : SrcTerm) :
    ren ρ₁ (ren ρ₂ M) = ren (fun k => ρ₁ (ρ₂ k)) M := by
  induction M generalizing ρ₁ ρ₂ with
  | var n => rfl
  | lam M ih =>
    simp only [ren]
    rw [ih]
    exact congrArg SrcTerm.lam (ren_ext (fun k => (liftRen_comp ρ₁ ρ₂ k).symm) M)
  | app M N ihM ihN =>
    simp only [ren, ihM, ihN]

/-- Commutation of `shift1` with an arbitrary renaming. -/
theorem ren_liftRen_shift1 (ρ : Nat → Nat) (M : SrcTerm) :
    ren (liftRen ρ) (shift1 M) = shift1 (ren ρ M) := by
  simp only [shift1, ren_comp]
  exact ren_ext (fun _ => rfl) M

/-- Shifting twice via `liftRen Nat.succ` equals `shift1 ∘ shift1`. -/
theorem ren_liftRen_succ_shift1 (M : SrcTerm) :
    ren (liftRen Nat.succ) (shift1 M) = shift1 (shift1 M) :=
  ren_liftRen_shift1 Nat.succ M

/-- Renaming preserves syntactic values in both directions. -/
theorem isVal_ren_iff (ρ : Nat → Nat) (M : SrcTerm) : IsVal (ren ρ M) ↔ IsVal M := by
  cases M with
  | var n => exact ⟨fun _ => .var n, fun _ => .var (ρ n)⟩
  | lam body => exact ⟨fun _ => .lam body, fun _ => .lam (ren (liftRen ρ) body)⟩
  | app M N => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Renaming preserves `IsVal`. -/
theorem isVal_ren {ρ : Nat → Nat} {V : SrcTerm} (hV : IsVal V) : IsVal (ren ρ V) :=
  (isVal_ren_iff ρ V).2 hV

/-- Shifting preserves `IsVal`. -/
theorem isVal_shift1 {V : SrcTerm} (hV : IsVal V) : IsVal (shift1 V) :=
  isVal_ren hV

/-- Pointwise extensionality for `liftSubst`. -/
theorem liftSubst_ext {σ₁ σ₂ : Nat → SrcTerm} (h : ∀ n, σ₁ n = σ₂ n) (n : Nat) :
    liftSubst σ₁ n = liftSubst σ₂ n := by
  cases n with
  | zero => rfl
  | succ k => simp [liftSubst, h k]

/-- Pointwise extensionality for `subst`. -/
theorem subst_ext {σ₁ σ₂ : Nat → SrcTerm} (h : ∀ n, σ₁ n = σ₂ n) (M : SrcTerm) :
    subst σ₁ M = subst σ₂ M := by
  induction M generalizing σ₁ σ₂ with
  | var n => exact h n
  | lam M ih =>
    simp only [subst]
    exact congrArg SrcTerm.lam (ih (liftSubst_ext h))
  | app M N ihM ihN =>
    simp only [subst, ihM h, ihN h]

/-- Lifting the variable substitution yields the variable substitution. -/
theorem liftSubst_var (n : Nat) : liftSubst SrcTerm.var n = SrcTerm.var n := by
  cases n <;> rfl

/-- Substituting `SrcTerm.var` is the identity. -/
theorem subst_var (M : SrcTerm) : subst SrcTerm.var M = M := by
  induction M with
  | var n => rfl
  | lam M ih =>
    simp only [subst]
    rw [subst_ext liftSubst_var, ih]
  | app M N ihM ihN =>
    simp only [subst, ihM, ihN]

/-- Interaction between `liftSubst` and `liftRen`. -/
theorem liftSubst_liftRen (σ : Nat → SrcTerm) (ρ : Nat → Nat) (n : Nat) :
    liftSubst (fun k => σ (ρ k)) n = liftSubst σ (liftRen ρ n) := by
  cases n <;> rfl

/-- Substitution after renaming fuses into a single substitution. -/
theorem subst_ren (σ : Nat → SrcTerm) (ρ : Nat → Nat) (M : SrcTerm) :
    subst σ (ren ρ M) = subst (fun k => σ (ρ k)) M := by
  induction M generalizing σ ρ with
  | var n => rfl
  | lam M ih =>
    simp only [ren, subst]
    rw [ih]
    exact congrArg SrcTerm.lam (subst_ext (fun k => (liftSubst_liftRen σ ρ k).symm) M)
  | app M N ihM ihN =>
    simp only [ren, subst, ihM, ihN]

/-- Interaction between `ren` and `liftSubst`. -/
theorem ren_liftSubst (ρ : Nat → Nat) (σ : Nat → SrcTerm) (n : Nat) :
    ren (liftRen ρ) (liftSubst σ n) = liftSubst (fun k => ren ρ (σ k)) n := by
  cases n with
  | zero => rfl
  | succ k => exact ren_liftRen_shift1 ρ (σ k)

/-- Renaming after substitution fuses into a single substitution. -/
theorem ren_subst (ρ : Nat → Nat) (σ : Nat → SrcTerm) (M : SrcTerm) :
    ren ρ (subst σ M) = subst (fun k => ren ρ (σ k)) M := by
  induction M generalizing ρ σ with
  | var n => rfl
  | lam M ih =>
    simp only [ren, subst]
    rw [ih]
    exact congrArg SrcTerm.lam (subst_ext (ren_liftSubst ρ σ) M)
  | app M N ihM ihN =>
    simp only [ren, subst, ihM, ihN]

/-- Composition law for `liftSubst`. -/
theorem liftSubst_comp (σ₁ σ₂ : Nat → SrcTerm) (n : Nat) :
    subst (liftSubst σ₁) (liftSubst σ₂ n) = liftSubst (fun k => subst σ₁ (σ₂ k)) n := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubst, shift1]
    rw [subst_ren, ren_subst]
    exact subst_ext (fun _ => rfl) (σ₂ k)

/-- Composition law for parallel substitution `subst`. -/
theorem subst_comp (σ₁ σ₂ : Nat → SrcTerm) (M : SrcTerm) :
    subst σ₁ (subst σ₂ M) = subst (fun k => subst σ₁ (σ₂ k)) M := by
  induction M generalizing σ₁ σ₂ with
  | var n => rfl
  | lam M ih =>
    simp only [subst]
    rw [ih]
    exact congrArg SrcTerm.lam (subst_ext (liftSubst_comp σ₁ σ₂) M)
  | app M N ihM ihN =>
    simp only [subst, ihM, ihN]

/-- Substituting into a shifted term cancels the shift. -/
theorem subst0_shift1 (M V : SrcTerm) : subst0 (shift1 M) V = M := by
  unfold subst0 shift1
  rw [subst_ren]
  exact subst_var M

/-- Substituting variable `0` into `ren (liftRen Nat.succ) M` recovers `M`. -/
theorem subst0_ren_lift_var0 (M : SrcTerm) :
    subst0 (ren (liftRen Nat.succ) M) (.var 0) = M := by
  unfold subst0
  rw [subst_ren]
  have h : ∀ n, consSubst (.var 0) SrcTerm.var (liftRen Nat.succ n) = SrcTerm.var n := by
    intro n
    cases n <;> rfl
  rw [subst_ext h, subst_var]

/-- Renaming commutes with single substitution `subst0`. -/
theorem ren_subst0 (ρ : Nat → Nat) (M V : SrcTerm) :
    ren ρ (subst0 M V) = subst0 (ren (liftRen ρ) M) (ren ρ V) := by
  unfold subst0
  rw [ren_subst, subst_ren]
  refine subst_ext (fun n => ?_) M
  cases n <;> rfl

/-- Parallel substitution commutes with single substitution `subst0`. -/
theorem subst_subst0 (σ : Nat → SrcTerm) (M V : SrcTerm) :
    subst σ (subst0 M V) = subst0 (subst (liftSubst σ) M) (subst σ V) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  refine subst_ext (fun n => ?_) M
  cases n with
  | zero => rfl
  | succ k =>
    simp only [consSubst, liftSubst]
    exact (subst0_shift1 (σ k) (subst σ V)).symm

/-- A value substitution maps every variable to a syntactic value. -/
def IsValSubst (σ : Nat → SrcTerm) : Prop :=
  ∀ n, IsVal (σ n)

/-- Lifting a value substitution yields a value substitution. -/
theorem isValSubst_liftSubst {σ : Nat → SrcTerm} (hσ : IsValSubst σ) :
    IsValSubst (liftSubst σ) := by
  intro n
  cases n with
  | zero => exact .var 0
  | succ k => exact isVal_shift1 (hσ k)

/-- Extending a value substitution with a value yields a value substitution. -/
theorem isValSubst_consSubst {V : SrcTerm} {σ : Nat → SrcTerm}
    (hV : IsVal V) (hσ : IsValSubst σ) : IsValSubst (consSubst V σ) := by
  intro n
  cases n with
  | zero => exact hV
  | succ k => exact hσ k

/-- Value substitution preserves and reflects syntactic valuehood. -/
theorem isVal_subst_iff {σ : Nat → SrcTerm} (hσ : IsValSubst σ) (M : SrcTerm) :
    IsVal (subst σ M) ↔ IsVal M := by
  cases M with
  | var n => exact ⟨fun _ => .var n, fun _ => hσ n⟩
  | lam body => exact ⟨fun _ => .lam body, fun _ => .lam (subst (liftSubst σ) body)⟩
  | app M N => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Value substitution preserves `IsVal`. -/
theorem isVal_subst {σ : Nat → SrcTerm} (hσ : IsValSubst σ) {V : SrcTerm} (hV : IsVal V) :
    IsVal (subst σ V) :=
  (isVal_subst_iff hσ V).2 hV

/-! ## Section 2: Sabry–Felleisen Computational `λ_c`-Calculus (`LambdaCEq`) -/

/-- The Sabry–Felleisen (1993) computational `λ_c` equational theory on `SrcTerm`.

Includes Plotkin's `β_v` and `η_v` rules together with the computational `let`-lifting
axioms `β_lift` (left and value-headed right), `β_flat` (associativity of nested `let`s),
and `β_id` (`η_let`). -/
inductive LambdaCEq : SrcTerm → SrcTerm → Prop
  | refl (M : SrcTerm) : LambdaCEq M M
  | symm {M N : SrcTerm} : LambdaCEq M N → LambdaCEq N M
  | trans {M N P : SrcTerm} : LambdaCEq M N → LambdaCEq N P → LambdaCEq M P
  | lam_cong {M M' : SrcTerm} : LambdaCEq M M' → LambdaCEq (.lam M) (.lam M')
  | app_cong {M M' N N' : SrcTerm} :
      LambdaCEq M M' → LambdaCEq N N' → LambdaCEq (.app M N) (.app M' N')
  | betaV (M V : SrcTerm) (hV : IsVal V) :
      LambdaCEq (.app (.lam M) V) (subst0 M V)
  | etaV (V : SrcTerm) (hV : IsVal V) :
      LambdaCEq (.lam (.app (shift1 V) (.var 0))) V
  | betaLiftL (M N L : SrcTerm) :
      LambdaCEq (.app (.app (.lam M) N) L) (.app (.lam (.app M (shift1 L))) N)
  | betaLiftR (V M N : SrcTerm) (hV : IsVal V) :
      LambdaCEq (.app V (.app (.lam M) N)) (.app (.lam (.app (shift1 V) M)) N)
  | betaFlat (L M N : SrcTerm) :
      LambdaCEq (.app (.lam L) (.app (.lam M) N))
        (.app (.lam (.app (shift1 (.lam L)) M)) N)
  | betaId (M : SrcTerm) :
      LambdaCEq (.app (.lam (.var 0)) M) M

/-- Congruence of `LambdaCEq` for `srcLet`. -/
theorem lambdaCEq_let_cong {R R' B B' : SrcTerm}
    (hR : LambdaCEq R R') (hB : LambdaCEq B B') :
    LambdaCEq (srcLet R B) (srcLet R' B') :=
  .app_cong (.lam_cong hB) hR

/-- `LambdaCEq` is preserved by arbitrary variable renamings. -/
theorem ren_preserves_LambdaCEq (ρ : Nat → Nat) {M N : SrcTerm} (h : LambdaCEq M N) :
    LambdaCEq (ren ρ M) (ren ρ N) := by
  induction h generalizing ρ with
  | refl M => exact .refl (ren ρ M)
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ ρ) (ih₂ ρ)
  | lam_cong _ ih => exact .lam_cong (ih (liftRen ρ))
  | app_cong _ _ ih₁ ih₂ => exact .app_cong (ih₁ ρ) (ih₂ ρ)
  | betaV M V hV =>
    simp only [ren]
    rw [ren_subst0]
    exact .betaV (ren (liftRen ρ) M) (ren ρ V) (isVal_ren hV)
  | etaV V hV =>
    simp only [ren, liftRen]
    rw [ren_liftRen_shift1]
    exact .etaV (ren ρ V) (isVal_ren hV)
  | betaLiftL M N L =>
    simp only [ren]
    rw [ren_liftRen_shift1]
    exact .betaLiftL (ren (liftRen ρ) M) (ren ρ N) (ren ρ L)
  | betaLiftR V M N hV =>
    simp only [ren]
    rw [ren_liftRen_shift1]
    exact .betaLiftR (ren ρ V) (ren (liftRen ρ) M) (ren ρ N) (isVal_ren hV)
  | betaFlat L M N =>
    simp only [ren]
    rw [ren_liftRen_shift1]
    exact .betaFlat (ren (liftRen ρ) L) (ren (liftRen ρ) M) (ren ρ N)
  | betaId M =>
    simp only [ren, liftRen]
    exact .betaId (ren ρ M)

/-- `LambdaCEq` is preserved by arbitrary value substitutions. -/
theorem subst_val_preserves_LambdaCEq {σ : Nat → SrcTerm} (hσ : IsValSubst σ)
    {M N : SrcTerm} (h : LambdaCEq M N) :
    LambdaCEq (subst σ M) (subst σ N) := by
  induction h generalizing σ with
  | refl M => exact .refl (subst σ M)
  | symm _ ih => exact .symm (ih hσ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hσ) (ih₂ hσ)
  | lam_cong _ ih => exact .lam_cong (ih (isValSubst_liftSubst hσ))
  | app_cong _ _ ih₁ ih₂ => exact .app_cong (ih₁ hσ) (ih₂ hσ)
  | betaV M V hV =>
    simp only [subst]
    rw [subst_subst0]
    exact .betaV (subst (liftSubst σ) M) (subst σ V) (isVal_subst hσ hV)
  | etaV V hV =>
    simp only [subst, liftSubst]
    have hsh : subst (liftSubst σ) (shift1 V) = shift1 (subst σ V) := by
      simp only [shift1]
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) V
    rw [hsh]
    exact .etaV (subst σ V) (isVal_subst hσ hV)
  | betaLiftL M N L =>
    simp only [subst]
    have hsh : subst (liftSubst σ) (shift1 L) = shift1 (subst σ L) := by
      simp only [shift1]
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) L
    rw [hsh]
    exact .betaLiftL (subst (liftSubst σ) M) (subst σ N) (subst σ L)
  | betaLiftR V M N hV =>
    simp only [subst]
    have hsh : subst (liftSubst σ) (shift1 V) = shift1 (subst σ V) := by
      simp only [shift1]
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) V
    rw [hsh]
    exact .betaLiftR (subst σ V) (subst (liftSubst σ) M) (subst σ N) (isVal_subst hσ hV)
  | betaFlat L M N =>
    simp only [subst]
    have hsh : subst (liftSubst σ) (shift1 (.lam L)) = shift1 (.lam (subst (liftSubst σ) L)) := by
      change subst (liftSubst σ) (shift1 (.lam L)) = shift1 (subst σ (.lam L))
      simp only [shift1]
      rw [subst_ren, ren_subst]
      exact subst_ext (fun _ => rfl) (.lam L)
    rw [hsh]
    exact .betaFlat (subst (liftSubst σ) L) (subst (liftSubst σ) M) (subst σ N)
  | betaId M =>
    simp only [subst, liftSubst]
    exact .betaId (subst σ M)

/-! ## Section 3: Stratified Sabry–Felleisen CPS Target Grammar -/

mutual
  /-- Stratified CPS values: variables `x` and CPS functions `λx k. P`.
  Inside `lam P`, index `0` is the value parameter and `.halt` is the freshly bound
  continuation parameter `k`. -/
  inductive CPSVal : Type
    | var : Nat → CPSVal
    | lam : CPSTerm → CPSVal
    deriving DecidableEq, Repr

  /-- Stratified CPS continuations: the ambient continuation variable `.halt` (`k`) or
  an explicit continuation abstraction `.cont P` (`λx. P`) sharing the enclosing `k`. -/
  inductive CPSCont : Type
    | halt : CPSCont
    | cont : CPSTerm → CPSCont
    deriving DecidableEq, Repr

  /-- Stratified CPS terms (computations / jumps): returning a value to a continuation
  (`K V`) or invoking a CPS function with an argument value and continuation (`V₁ V₂ K`). -/
  inductive CPSTerm : Type
    | ret : CPSCont → CPSVal → CPSTerm
    | app : CPSVal → CPSVal → CPSCont → CPSTerm
    deriving DecidableEq, Repr
end

mutual
  /-- Simultaneous value-variable renaming on `CPSVal`. -/
  def renV (ρ : Nat → Nat) : CPSVal → CPSVal
    | .var n => .var (ρ n)
    | .lam P => .lam (renT (liftRen ρ) P)

  /-- Simultaneous value-variable renaming on `CPSCont`. -/
  def renK (ρ : Nat → Nat) : CPSCont → CPSCont
    | .halt => .halt
    | .cont P => .cont (renT (liftRen ρ) P)

  /-- Simultaneous value-variable renaming on `CPSTerm`. -/
  def renT (ρ : Nat → Nat) : CPSTerm → CPSTerm
    | .ret K V => .ret (renK ρ K) (renV ρ V)
    | .app V₁ V₂ K => .app (renV ρ V₁) (renV ρ V₂) (renK ρ K)
end

/-- Shift free value variables in a `CPSVal` by `1`. -/
def shift1V (V : CPSVal) : CPSVal := renV Nat.succ V

/-- Shift free value variables in a `CPSCont` by `1`. -/
def shift1K (K : CPSCont) : CPSCont := renK Nat.succ K

/-- Shift free value variables in a `CPSTerm` by `1`. -/
def shift1T (P : CPSTerm) : CPSTerm := renT Nat.succ P

/-- Lift a parallel CPS value substitution under one value binder. -/
def liftSubstV (σ : Nat → CPSVal) : Nat → CPSVal
  | 0 => .var 0
  | n + 1 => shift1V (σ n)

mutual
  /-- Simultaneous value substitution on `CPSVal`. -/
  def substV (σ : Nat → CPSVal) : CPSVal → CPSVal
    | .var n => σ n
    | .lam P => .lam (substTV (liftSubstV σ) P)

  /-- Simultaneous value substitution on `CPSCont`. -/
  def substKV (σ : Nat → CPSVal) : CPSCont → CPSCont
    | .halt => .halt
    | .cont P => .cont (substTV (liftSubstV σ) P)

  /-- Simultaneous value substitution on `CPSTerm`. -/
  def substTV (σ : Nat → CPSVal) : CPSTerm → CPSTerm
    | .ret K V => .ret (substKV σ K) (substV σ V)
    | .app V₁ V₂ K => .app (substV σ V₁) (substV σ V₂) (substKV σ K)
end

/-- Extend a CPS value substitution by mapping index `0` to `W`. -/
def consSubstV (W : CPSVal) (σ : Nat → CPSVal) : Nat → CPSVal
  | 0 => W
  | n + 1 => σ n

/-- Single value substitution `V[W/0]` on `CPSVal`. -/
def subst0V (V W : CPSVal) : CPSVal := substV (consSubstV W CPSVal.var) V

/-- Single value substitution `K[W/0]` on `CPSCont`. -/
def subst0K (K : CPSCont) (W : CPSVal) : CPSCont := substKV (consSubstV W CPSVal.var) K

/-- Single value substitution `P[W/0]` on `CPSTerm`. -/
def subst0T (P : CPSTerm) (W : CPSVal) : CPSTerm := substTV (consSubstV W CPSVal.var) P

mutual
  /-- Ambient continuation substitution `K'[K/k]` on `CPSCont`.
  Because `.lam` binds its own fresh continuation variable, continuation substitution never
  descends into `CPSVal`. -/
  def substKK (K : CPSCont) : CPSCont → CPSCont
    | .halt => K
    | .cont P => .cont (substKT (shift1K K) P)

  /-- Ambient continuation substitution `P[K/k]` on `CPSTerm`. -/
  def substKT (K : CPSCont) : CPSTerm → CPSTerm
    | .ret K' V => .ret (substKK K K') V
    | .app V₁ V₂ K' => .app V₁ V₂ (substKK K K')
end

/-! ### CPS Renaming and Substitution Algebra -/

mutual
  /-- Extensionality for `renV`. -/
  theorem renV_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ V : CPSVal, renV ρ₁ V = renV ρ₂ V
    | .var n => congrArg CPSVal.var (h n)
    | .lam P => congrArg CPSVal.lam (renT_ext (liftRen_ext h) P)

  /-- Extensionality for `renK`. -/
  theorem renK_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ K : CPSCont, renK ρ₁ K = renK ρ₂ K
    | .halt => rfl
    | .cont P => congrArg CPSCont.cont (renT_ext (liftRen_ext h) P)

  /-- Extensionality for `renT`. -/
  theorem renT_ext {ρ₁ ρ₂ : Nat → Nat} (h : ∀ n, ρ₁ n = ρ₂ n) :
      ∀ P : CPSTerm, renT ρ₁ P = renT ρ₂ P
    | .ret K V => by simp only [renT, renK_ext h K, renV_ext h V]
    | .app V₁ V₂ K => by simp only [renT, renV_ext h V₁, renV_ext h V₂, renK_ext h K]
end

mutual
  /-- Identity law for `renV`. -/
  theorem renV_id : ∀ V : CPSVal, renV id V = V
    | .var _ => rfl
    | .lam P => by simp only [renV, renT_ext liftRen_id P, renT_id P]

  /-- Identity law for `renK`. -/
  theorem renK_id : ∀ K : CPSCont, renK id K = K
    | .halt => rfl
    | .cont P => by simp only [renK, renT_ext liftRen_id P, renT_id P]

  /-- Identity law for `renT`. -/
  theorem renT_id : ∀ P : CPSTerm, renT id P = P
    | .ret K V => by simp only [renT, renK_id K, renV_id V]
    | .app V₁ V₂ K => by simp only [renT, renV_id V₁, renV_id V₂, renK_id K]
end

mutual
  /-- Composition law for `renV`. -/
  theorem renV_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ V : CPSVal, renV ρ₁ (renV ρ₂ V) = renV (fun k => ρ₁ (ρ₂ k)) V
    | .var _ => rfl
    | .lam P => by
      simp only [renV, renT_comp]
      exact congrArg CPSVal.lam (renT_ext (fun k => (liftRen_comp ρ₁ ρ₂ k).symm) P)

  /-- Composition law for `renK`. -/
  theorem renK_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ K : CPSCont, renK ρ₁ (renK ρ₂ K) = renK (fun k => ρ₁ (ρ₂ k)) K
    | .halt => rfl
    | .cont P => by
      simp only [renK, renT_comp]
      exact congrArg CPSCont.cont (renT_ext (fun k => (liftRen_comp ρ₁ ρ₂ k).symm) P)

  /-- Composition law for `renT`. -/
  theorem renT_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ P : CPSTerm, renT ρ₁ (renT ρ₂ P) = renT (fun k => ρ₁ (ρ₂ k)) P
    | .ret K V => by simp only [renT, renK_comp, renV_comp]
    | .app V₁ V₂ K => by simp only [renT, renV_comp, renK_comp]
end

/-- Commutation of `shift1V` with renaming. -/
theorem renV_liftRen_shift1V (ρ : Nat → Nat) (V : CPSVal) :
    renV (liftRen ρ) (shift1V V) = shift1V (renV ρ V) := by
  simp only [shift1V, renV_comp]
  exact renV_ext (fun _ => rfl) V

/-- Commutation of `shift1K` with renaming. -/
theorem renK_liftRen_shift1K (ρ : Nat → Nat) (K : CPSCont) :
    renK (liftRen ρ) (shift1K K) = shift1K (renK ρ K) := by
  simp only [shift1K, renK_comp]
  exact renK_ext (fun _ => rfl) K

/-- Commutation of `shift1T` with renaming. -/
theorem renT_liftRen_shift1T (ρ : Nat → Nat) (P : CPSTerm) :
    renT (liftRen ρ) (shift1T P) = shift1T (renT ρ P) := by
  simp only [shift1T, renT_comp]
  exact renT_ext (fun _ => rfl) P

/-- Extensionality for `liftSubstV`. -/
theorem liftSubstV_ext {σ₁ σ₂ : Nat → CPSVal} (h : ∀ n, σ₁ n = σ₂ n) (n : Nat) :
    liftSubstV σ₁ n = liftSubstV σ₂ n := by
  cases n with
  | zero => rfl
  | succ k => simp [liftSubstV, h k]

mutual
  /-- Extensionality for `substV`. -/
  theorem substV_ext {σ₁ σ₂ : Nat → CPSVal} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ V : CPSVal, substV σ₁ V = substV σ₂ V
    | .var n => h n
    | .lam P => congrArg CPSVal.lam (substTV_ext (liftSubstV_ext h) P)

  /-- Extensionality for `substKV`. -/
  theorem substKV_ext {σ₁ σ₂ : Nat → CPSVal} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ K : CPSCont, substKV σ₁ K = substKV σ₂ K
    | .halt => rfl
    | .cont P => congrArg CPSCont.cont (substTV_ext (liftSubstV_ext h) P)

  /-- Extensionality for `substTV`. -/
  theorem substTV_ext {σ₁ σ₂ : Nat → CPSVal} (h : ∀ n, σ₁ n = σ₂ n) :
      ∀ P : CPSTerm, substTV σ₁ P = substTV σ₂ P
    | .ret K V => by simp only [substTV, substKV_ext h K, substV_ext h V]
    | .app V₁ V₂ K => by simp only [substTV, substV_ext h V₁, substV_ext h V₂, substKV_ext h K]
end

/-- Lifting the identity CPS value substitution yields the identity. -/
theorem liftSubstV_var (n : Nat) : liftSubstV CPSVal.var n = CPSVal.var n := by
  cases n <;> rfl

mutual
  /-- Identity law for `substV`. -/
  theorem substV_var : ∀ V : CPSVal, substV CPSVal.var V = V
    | .var _ => rfl
    | .lam P => by simp only [substV, substTV_ext liftSubstV_var P, substTV_var P]

  /-- Identity law for `substKV`. -/
  theorem substKV_var : ∀ K : CPSCont, substKV CPSVal.var K = K
    | .halt => rfl
    | .cont P => by simp only [substKV, substTV_ext liftSubstV_var P, substTV_var P]

  /-- Identity law for `substTV`. -/
  theorem substTV_var : ∀ P : CPSTerm, substTV CPSVal.var P = P
    | .ret K V => by simp only [substTV, substKV_var K, substV_var V]
    | .app V₁ V₂ K => by simp only [substTV, substV_var V₁, substV_var V₂, substKV_var K]
end

/-- Interaction between `liftSubstV` and `liftRen`. -/
theorem liftSubstV_liftRen (σ : Nat → CPSVal) (ρ : Nat → Nat) (n : Nat) :
    liftSubstV (fun k => σ (ρ k)) n = liftSubstV σ (liftRen ρ n) := by
  cases n <;> rfl

mutual
  /-- Fusion of `substV` after `renV`. -/
  theorem substV_ren (σ : Nat → CPSVal) (ρ : Nat → Nat) :
      ∀ V : CPSVal, substV σ (renV ρ V) = substV (fun k => σ (ρ k)) V
    | .var _ => rfl
    | .lam P => by
      simp only [renV, substV, substTV_ren]
      exact congrArg CPSVal.lam (substTV_ext (fun k => (liftSubstV_liftRen σ ρ k).symm) P)

  /-- Fusion of `substKV` after `renK`. -/
  theorem substKV_ren (σ : Nat → CPSVal) (ρ : Nat → Nat) :
      ∀ K : CPSCont, substKV σ (renK ρ K) = substKV (fun k => σ (ρ k)) K
    | .halt => rfl
    | .cont P => by
      simp only [renK, substKV, substTV_ren]
      exact congrArg CPSCont.cont (substTV_ext (fun k => (liftSubstV_liftRen σ ρ k).symm) P)

  /-- Fusion of `substTV` after `renT`. -/
  theorem substTV_ren (σ : Nat → CPSVal) (ρ : Nat → Nat) :
      ∀ P : CPSTerm, substTV σ (renT ρ P) = substTV (fun k => σ (ρ k)) P
    | .ret K V => by simp only [renT, substTV, substKV_ren, substV_ren]
    | .app V₁ V₂ K => by simp only [renT, substTV, substV_ren, substKV_ren]
end

/-- Interaction between `renV` and `liftSubstV`. -/
theorem renV_liftSubstV (ρ : Nat → Nat) (σ : Nat → CPSVal) (n : Nat) :
    renV (liftRen ρ) (liftSubstV σ n) = liftSubstV (fun k => renV ρ (σ k)) n := by
  cases n with
  | zero => rfl
  | succ k => exact renV_liftRen_shift1V ρ (σ k)

mutual
  /-- Fusion of `renV` after `substV`. -/
  theorem renV_subst (ρ : Nat → Nat) (σ : Nat → CPSVal) :
      ∀ V : CPSVal, renV ρ (substV σ V) = substV (fun k => renV ρ (σ k)) V
    | .var _ => rfl
    | .lam P => by
      simp only [renV, substV, renT_subst]
      exact congrArg CPSVal.lam (substTV_ext (renV_liftSubstV ρ σ) P)

  /-- Fusion of `renK` after `substKV`. -/
  theorem renK_subst (ρ : Nat → Nat) (σ : Nat → CPSVal) :
      ∀ K : CPSCont, renK ρ (substKV σ K) = substKV (fun k => renV ρ (σ k)) K
    | .halt => rfl
    | .cont P => by
      simp only [renK, substKV, renT_subst]
      exact congrArg CPSCont.cont (substTV_ext (renV_liftSubstV ρ σ) P)

  /-- Fusion of `renT` after `substTV`. -/
  theorem renT_subst (ρ : Nat → Nat) (σ : Nat → CPSVal) :
      ∀ P : CPSTerm, renT ρ (substTV σ P) = substTV (fun k => renV ρ (σ k)) P
    | .ret K V => by simp only [renT, substTV, renK_subst, renV_subst]
    | .app V₁ V₂ K => by simp only [renT, substTV, renV_subst, renK_subst]
end

/-- Composition law for `liftSubstV`. -/
theorem liftSubstV_comp (σ₁ σ₂ : Nat → CPSVal) (n : Nat) :
    substV (liftSubstV σ₁) (liftSubstV σ₂ n) = liftSubstV (fun k => substV σ₁ (σ₂ k)) n := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubstV, shift1V]
    rw [substV_ren, renV_subst]
    exact substV_ext (fun _ => rfl) (σ₂ k)

mutual
  /-- Composition law for `substV`. -/
  theorem substV_comp (σ₁ σ₂ : Nat → CPSVal) :
      ∀ V : CPSVal, substV σ₁ (substV σ₂ V) = substV (fun k => substV σ₁ (σ₂ k)) V
    | .var _ => rfl
    | .lam P => by
      simp only [substV, substTV_comp]
      exact congrArg CPSVal.lam (substTV_ext (liftSubstV_comp σ₁ σ₂) P)

  /-- Composition law for `substKV`. -/
  theorem substKV_comp (σ₁ σ₂ : Nat → CPSVal) :
      ∀ K : CPSCont, substKV σ₁ (substKV σ₂ K) = substKV (fun k => substV σ₁ (σ₂ k)) K
    | .halt => rfl
    | .cont P => by
      simp only [substKV, substTV_comp]
      exact congrArg CPSCont.cont (substTV_ext (liftSubstV_comp σ₁ σ₂) P)

  /-- Composition law for `substTV`. -/
  theorem substTV_comp (σ₁ σ₂ : Nat → CPSVal) :
      ∀ P : CPSTerm, substTV σ₁ (substTV σ₂ P) = substTV (fun k => substV σ₁ (σ₂ k)) P
    | .ret K V => by simp only [substTV, substKV_comp, substV_comp]
    | .app V₁ V₂ K => by simp only [substTV, substV_comp, substKV_comp]
end

/-- Single value substitution cancels `shift1V`. -/
theorem subst0V_shift1V (V W : CPSVal) : subst0V (shift1V V) W = V := by
  unfold subst0V shift1V
  rw [substV_ren]
  exact substV_var V

/-- Single value substitution cancels `shift1K`. -/
theorem subst0K_shift1K (K : CPSCont) (W : CPSVal) : subst0K (shift1K K) W = K := by
  unfold subst0K shift1K
  rw [substKV_ren]
  exact substKV_var K

/-- Single value substitution cancels `shift1T`. -/
theorem subst0T_shift1T (P : CPSTerm) (W : CPSVal) : subst0T (shift1T P) W = P := by
  unfold subst0T shift1T
  rw [substTV_ren]
  exact substTV_var P

/-- Substituting variable `0` into `renT (liftRen Nat.succ) P` recovers `P`. -/
theorem subst0T_ren_lift_var0 (P : CPSTerm) :
    subst0T (renT (liftRen Nat.succ) P) (.var 0) = P := by
  unfold subst0T
  rw [substTV_ren]
  have h : ∀ n, consSubstV (.var 0) CPSVal.var (liftRen Nat.succ n) = CPSVal.var n := by
    intro n
    cases n <;> rfl
  rw [substTV_ext h, substTV_var]

/-- Renaming commutes with `subst0T`. -/
theorem renT_subst0T (ρ : Nat → Nat) (P : CPSTerm) (W : CPSVal) :
    renT ρ (subst0T P W) = subst0T (renT (liftRen ρ) P) (renV ρ W) := by
  unfold subst0T
  rw [renT_subst, substTV_ren]
  refine substTV_ext (fun n => ?_) P
  cases n <;> rfl

/-- Value substitution commutes with `shift1K`. -/
theorem substKV_liftSubstV_shift1K (σ : Nat → CPSVal) (K : CPSCont) :
    substKV (liftSubstV σ) (shift1K K) = shift1K (substKV σ K) := by
  simp only [shift1K]
  rw [substKV_ren, renK_subst]
  exact substKV_ext (fun _ => rfl) K

mutual
  /-- Substituting `.halt` into a `CPSCont` is the identity. -/
  theorem substKK_halt : ∀ K : CPSCont, substKK .halt K = K
    | .halt => rfl
    | .cont P => by
      simp only [substKK, shift1K, renK]
      exact congrArg CPSCont.cont (substKT_halt P)

  /-- Substituting `.halt` into a `CPSTerm` is the identity. -/
  theorem substKT_halt : ∀ P : CPSTerm, substKT .halt P = P
    | .ret K V => by simp only [substKT, substKK_halt K]
    | .app V₁ V₂ K => by simp only [substKT, substKK_halt K]
end

mutual
  /-- Renaming commutes with `substKK`. -/
  theorem renK_substKK (ρ : Nat → Nat) (K : CPSCont) :
      ∀ K' : CPSCont, renK ρ (substKK K K') = substKK (renK ρ K) (renK ρ K')
    | .halt => rfl
    | .cont P => by
      simp only [substKK, renK]
      rw [renT_substKT, renK_liftRen_shift1K]

  /-- Renaming commutes with `substKT`. -/
  theorem renT_substKT (ρ : Nat → Nat) (K : CPSCont) :
      ∀ P : CPSTerm, renT ρ (substKT K P) = substKT (renK ρ K) (renT ρ P)
    | .ret K' V => by simp only [substKT, renT, renK_substKK]
    | .app V₁ V₂ K' => by simp only [substKT, renT, renK_substKK]
end

mutual
  /-- Associativity of continuation substitution on `CPSCont`. -/
  theorem substKK_assoc (K₁ K₂ : CPSCont) :
      ∀ K₃ : CPSCont, substKK K₁ (substKK K₂ K₃) = substKK (substKK K₁ K₂) K₃
    | .halt => rfl
    | .cont P => by
      simp only [substKK]
      rw [substKT_assoc]
      have hsh : substKK (shift1K K₁) (shift1K K₂) = shift1K (substKK K₁ K₂) := by
        simp only [shift1K]
        exact (renK_substKK Nat.succ K₁ K₂).symm
      rw [hsh]

  /-- Associativity of continuation substitution on `CPSTerm`. -/
  theorem substKT_assoc (K₁ K₂ : CPSCont) :
      ∀ P : CPSTerm, substKT K₁ (substKT K₂ P) = substKT (substKK K₁ K₂) P
    | .ret K₃ V => by simp only [substKT, substKK_assoc]
    | .app V₁ V₂ K₃ => by simp only [substKT, substKK_assoc]
end

mutual
  /-- Value substitution distributes over `substKK`. -/
  theorem substKV_substKK (σ : Nat → CPSVal) (K : CPSCont) :
      ∀ K' : CPSCont, substKV σ (substKK K K') = substKK (substKV σ K) (substKV σ K')
    | .halt => rfl
    | .cont P => by
      simp only [substKK, substKV]
      rw [substTV_substKT, substKV_liftSubstV_shift1K]

  /-- Value substitution distributes over `substKT`. -/
  theorem substTV_substKT (σ : Nat → CPSVal) (K : CPSCont) :
      ∀ P : CPSTerm, substTV σ (substKT K P) = substKT (substKV σ K) (substTV σ P)
    | .ret K' V => by simp only [substKT, substTV, substKV_substKK]
    | .app V₁ V₂ K' => by simp only [substKT, substTV, substKV_substKK]
end

/-- Commutation of single value substitution with continuation substitution `substKT`. -/
theorem subst0T_substKT_shift1K (K : CPSCont) (P : CPSTerm) (W : CPSVal) :
    subst0T (substKT (shift1K K) P) W = substKT K (subst0T P W) := by
  unfold subst0T
  rw [substTV_substKT]
  have h : substKV (consSubstV W CPSVal.var) (shift1K K) = K := subst0K_shift1K K W
  rw [h]

/-! ## Section 4: Administrative-Free Fischer–Plotkin–Sabry CPS Translation -/

/-- Administrative-free CPS translation at the ambient continuation `.halt` (`C[M] k`).
Syntactic values return immediately, and applications dispatch on syntactic valuehood of
head and argument so that zero administrative redexes are emitted during translation. -/
def cpsTerm : SrcTerm → CPSTerm
  | .var n => .ret .halt (.var n)
  | .lam M => .ret .halt (.lam (cpsTerm M))
  | .app M N =>
    match M, N with
    | .var m, .var n => .app (.var m) (.var n) .halt
    | .var m, .lam N₀ => .app (.var m) (.lam (cpsTerm N₀)) .halt
    | .lam M₀, .var n => .app (.lam (cpsTerm M₀)) (.var n) .halt
    | .lam M₀, .lam N₀ => .app (.lam (cpsTerm M₀)) (.lam (cpsTerm N₀)) .halt
    | .var m, .app N₁ N₂ =>
      substKT (.cont (.app (.var (m + 1)) (.var 0) .halt)) (cpsTerm (.app N₁ N₂))
    | .lam M₀, .app N₁ N₂ =>
      substKT (.cont (.app (shift1V (.lam (cpsTerm M₀))) (.var 0) .halt)) (cpsTerm (.app N₁ N₂))
    | .app M₁ M₂, .var n =>
      substKT (.cont (.app (.var 0) (.var (n + 1)) .halt)) (cpsTerm (.app M₁ M₂))
    | .app M₁ M₂, .lam N₀ =>
      substKT (.cont (.app (.var 0) (shift1V (.lam (cpsTerm N₀))) .halt)) (cpsTerm (.app M₁ M₂))
    | .app M₁ M₂, .app N₁ N₂ =>
      substKT
        (.cont (substKT (.cont (.app (.var 1) (.var 0) .halt)) (shift1T (cpsTerm (.app N₁ N₂)))))
        (cpsTerm (.app M₁ M₂))

/-- Value translation on syntactic values (with a total fallback for non-values). -/
def cpsValRaw : SrcTerm → CPSVal
  | .var n => .var n
  | .lam M => .lam (cpsTerm M)
  | .app _ _ => .var 0

/-- Typed value translation `cpsVal : SrcVal → CPSVal`. -/
def cpsVal (V : SrcVal) : CPSVal :=
  cpsValRaw V.1

/-- Continuation-parameterized administrative-free CPS translation `C[M] K`. -/
def cpsContTerm (M : SrcTerm) (K : CPSCont) : CPSTerm :=
  substKT K (cpsTerm M)

/-- Evaluating `cpsContTerm` at `.halt` recovers `cpsTerm`. -/
theorem cpsContTerm_halt (M : SrcTerm) : cpsContTerm M .halt = cpsTerm M :=
  substKT_halt (cpsTerm M)

/-- Continuation substitution into `cpsContTerm` composes continuations definitionally. -/
theorem substKT_cpsContTerm (K₁ K₂ : CPSCont) (M : SrcTerm) :
    substKT K₁ (cpsContTerm M K₂) = cpsContTerm M (substKK K₁ K₂) :=
  substKT_assoc K₁ K₂ (cpsTerm M)

/-- Continuation substitution into `cpsTerm` equals `cpsContTerm`. -/
theorem substKT_cpsTerm (K : CPSCont) (M : SrcTerm) :
    substKT K (cpsTerm M) = cpsContTerm M K := rfl

/-- On any syntactic value `V`, `cpsTerm V` returns `cpsValRaw V` to `.halt`. -/
theorem cpsTerm_of_isVal {V : SrcTerm} (hV : IsVal V) :
    cpsTerm V = .ret .halt (cpsValRaw V) := by
  cases hV <;> rfl

/-- On any syntactic value `V`, `cpsContTerm V K = .ret K (cpsValRaw V)`. -/
theorem cpsContTerm_of_isVal {V : SrcTerm} (hV : IsVal V) (K : CPSCont) :
    cpsContTerm V K = .ret K (cpsValRaw V) := by
  simp only [cpsContTerm, cpsTerm_of_isVal hV, substKT, substKK]

/-- Exact equation for `cpsContTerm` on an application of two syntactic values. -/
theorem cpsContTerm_app_val_val {V W : SrcTerm} (hV : IsVal V) (hW : IsVal W) (K : CPSCont) :
    cpsContTerm (.app V W) K = .app (cpsValRaw V) (cpsValRaw W) K := by
  cases hV <;> cases hW <;> rfl

/-- Exact equation for `cpsContTerm` on an application of a value to a non-value. -/
theorem cpsContTerm_app_val_nonval {V : SrcTerm} (hV : IsVal V) (N₁ N₂ : SrcTerm) (K : CPSCont) :
    cpsContTerm (.app V (.app N₁ N₂)) K =
      cpsContTerm (.app N₁ N₂) (.cont (.app (shift1V (cpsValRaw V)) (.var 0) (shift1K K))) := by
  cases hV with
  | var m =>
    simp only [cpsContTerm, cpsTerm, cpsValRaw, shift1V, renV, substKT_assoc, substKK, substKT]
  | lam M₀ =>
    simp only [cpsContTerm, cpsTerm, cpsValRaw, substKT_assoc, substKK, substKT]

/-- Exact equation for `cpsContTerm` on an application of a non-value to a value. -/
theorem cpsContTerm_app_nonval_val (M₁ M₂ : SrcTerm) {W : SrcTerm} (hW : IsVal W) (K : CPSCont) :
    cpsContTerm (.app (.app M₁ M₂) W) K =
      cpsContTerm (.app M₁ M₂) (.cont (.app (.var 0) (shift1V (cpsValRaw W)) (shift1K K))) := by
  cases hW with
  | var n =>
    simp only [cpsContTerm, cpsTerm, cpsValRaw, shift1V, renV, substKT_assoc, substKK, substKT]
  | lam N₀ =>
    simp only [cpsContTerm, cpsTerm, cpsValRaw, substKT_assoc, substKK, substKT]

/-- Exact equation for `cpsContTerm` on an application of two non-values. -/
theorem cpsContTerm_app_nonval_nonval (M₁ M₂ N₁ N₂ : SrcTerm) (K : CPSCont) :
    cpsContTerm (.app (.app M₁ M₂) (.app N₁ N₂)) K =
      cpsContTerm (.app M₁ M₂)
        (.cont (substKT (.cont (.app (.var 1) (.var 0) (shift1K (shift1K K))))
          (shift1T (cpsTerm (.app N₁ N₂))))) := by
  simp only [cpsContTerm, cpsTerm, substKT_assoc, substKK, substKT]

/-- Renaming commutes with `cpsTerm`. -/
theorem renT_cpsTerm (ρ : Nat → Nat) (M : SrcTerm) :
    renT ρ (cpsTerm M) = cpsTerm (ren ρ M) := by
  induction M generalizing ρ with
  | var n => rfl
  | lam M ih =>
    simp only [cpsTerm, ren, renT, renK, renV, ih]
  | app M N ihM ihN =>
    cases M with
    | var m =>
      cases N with
      | var n => rfl
      | lam N₀ =>
        have hN := ihN ρ
        simp only [cpsTerm, ren, renT, renK, renV] at hN ⊢
        injection hN with _ hV
        exact congrArg (fun v => CPSTerm.app (.var (ρ m)) v .halt) hV
      | app N₁ N₂ =>
        simp only [cpsTerm, ren, renT_substKT, renK, renT, renV, liftRen, ihN ρ]
    | lam M₀ =>
      cases N with
      | var n =>
        have hM := ihM ρ
        simp only [cpsTerm, ren, renT, renK, renV] at hM ⊢
        injection hM with _ hV
        exact congrArg (fun v => CPSTerm.app v (.var (ρ n)) .halt) hV
      | lam N₀ =>
        have hM := ihM ρ
        have hN := ihN ρ
        simp only [cpsTerm, ren, renT, renK, renV] at hM hN ⊢
        injection hM with _ hVM
        injection hN with _ hVN
        rw [hVM, hVN]
      | app N₁ N₂ =>
        have hM := ihM ρ
        simp only [cpsTerm, ren, renT, renK, renV] at hM
        injection hM with _ hVM
        simp only [cpsTerm, ren, renT_substKT, renK, renT, renV, liftRen, ihN ρ]
        rw [renV_liftRen_shift1V]
        simp only [renV, hVM]
    | app M₁ M₂ =>
      cases N with
      | var n =>
        simp only [cpsTerm, ren, renT_substKT, renK, renT, renV, liftRen, ihM ρ]
      | lam N₀ =>
        have hN := ihN ρ
        simp only [cpsTerm, ren, renT, renK, renV] at hN
        injection hN with _ hVN
        simp only [cpsTerm, ren, renT_substKT, renK, renT, renV, liftRen, ihM ρ]
        rw [renV_liftRen_shift1V]
        simp only [renV, hVN]
      | app N₁ N₂ =>
        simp only [cpsTerm, ren, renT_substKT, renK, renT, renV, liftRen, ihM ρ]
        rw [renT_liftRen_shift1T, ihN ρ]
        rfl

/-- Renaming commutes with `cpsValRaw` on syntactic values. -/
theorem renV_cpsValRaw (ρ : Nat → Nat) {V : SrcTerm} (hV : IsVal V) :
    renV ρ (cpsValRaw V) = cpsValRaw (ren ρ V) := by
  cases hV with
  | var n => rfl
  | lam M =>
    simp only [cpsValRaw, ren, renV, renT_cpsTerm]

/-- Renaming commutes with `cpsContTerm`. -/
theorem renT_cpsContTerm (ρ : Nat → Nat) (M : SrcTerm) (K : CPSCont) :
    renT ρ (cpsContTerm M K) = cpsContTerm (ren ρ M) (renK ρ K) := by
  simp only [cpsContTerm, renT_substKT, renT_cpsTerm]

/-- Shifting commutes with `cpsTerm`. -/
theorem shift1T_cpsTerm (M : SrcTerm) :
    shift1T (cpsTerm M) = cpsTerm (shift1 M) :=
  renT_cpsTerm Nat.succ M

/-- Lifting commutes between `cpsValRaw ∘ σ` and `liftSubst σ` on value substitutions. -/
theorem liftSubstV_cpsValRaw {σ : Nat → SrcTerm} (hσ : IsValSubst σ) (n : Nat) :
    liftSubstV (fun k => cpsValRaw (σ k)) n = cpsValRaw (liftSubst σ n) := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [liftSubstV, liftSubst, shift1V, shift1]
    exact renV_cpsValRaw Nat.succ (hσ k)

/-- Value substitution commutes with `cpsTerm` (exact equality). -/
theorem substTV_cpsTerm {σ : Nat → SrcTerm} (hσ : IsValSubst σ) (M : SrcTerm) :
    substTV (fun k => cpsValRaw (σ k)) (cpsTerm M) = cpsTerm (subst σ M) := by
  induction M generalizing σ with
  | var n =>
    simp only [cpsTerm, subst, substTV, substKV, substV]
    exact (cpsTerm_of_isVal (hσ n)).symm
  | lam M ih =>
    simp only [cpsTerm, subst, substTV, substKV, substV]
    rw [substTV_ext (liftSubstV_cpsValRaw hσ), ih (isValSubst_liftSubst hσ)]
  | app M N ihM ihN =>
    have hM_eq := ihM hσ
    have hN_eq := ihN hσ
    cases M with
    | var m =>
      have hm : IsVal (σ m) := hσ m
      cases N with
      | var n =>
        have hn : IsVal (σ n) := hσ n
        simp only [cpsTerm, subst, substTV, substKV, substV]
        have := cpsContTerm_app_val_val hm hn .halt
        simpa [cpsContTerm_halt] using this.symm
      | lam N₀ =>
        have hNlam : IsVal (.lam (subst (liftSubst σ) N₀)) := .lam _
        simp only [cpsTerm, subst, substTV, substKV, substV]
        rw [substTV_ext (liftSubstV_cpsValRaw hσ)]
        have hN₀ : substTV (fun k => cpsValRaw (liftSubst σ k)) (cpsTerm N₀) =
            cpsTerm (subst (liftSubst σ) N₀) := by
          simp only [cpsTerm, subst, substTV, substKV, substV] at hN_eq
          injection hN_eq with _ hV
          injection hV with hBody
          rw [← substTV_ext (liftSubstV_cpsValRaw hσ)]
          exact hBody
        rw [hN₀]
        have := cpsContTerm_app_val_val hm hNlam .halt
        simpa [cpsContTerm_halt, cpsValRaw] using this.symm
      | app N₁ N₂ =>
        simp only [cpsTerm, subst, substTV_substKT, substKV, substTV, substV, liftSubstV]
        have hN_sub : substTV (fun k => cpsValRaw (σ k)) (cpsTerm (.app N₁ N₂)) =
            cpsTerm (.app (subst σ N₁) (subst σ N₂)) := hN_eq
        rw [hN_sub]
        have := cpsContTerm_app_val_nonval hm (subst σ N₁) (subst σ N₂) .halt
        simpa [cpsContTerm, shift1K, renK, substKT_halt] using this.symm
    | lam M₀ =>
      have hMlam : IsVal (.lam (subst (liftSubst σ) M₀)) := .lam _
      have hM₀ : substTV (liftSubstV (fun k => cpsValRaw (σ k))) (cpsTerm M₀) =
          cpsTerm (subst (liftSubst σ) M₀) := by
        simp only [cpsTerm, subst, substTV, substKV, substV] at hM_eq
        injection hM_eq with _ hV
        injection hV
      cases N with
      | var n =>
        have hn : IsVal (σ n) := hσ n
        simp only [cpsTerm, subst, substTV, substKV, substV, hM₀]
        have := cpsContTerm_app_val_val hMlam hn .halt
        simpa [cpsContTerm_halt, cpsValRaw] using this.symm
      | lam N₀ =>
        have hN₀ : substTV (liftSubstV (fun k => cpsValRaw (σ k))) (cpsTerm N₀) =
            cpsTerm (subst (liftSubst σ) N₀) := by
          simp only [cpsTerm, subst, substTV, substKV, substV] at hN_eq
          injection hN_eq with _ hV
          injection hV
        simp only [cpsTerm, subst, substTV, substKV, substV, hM₀, hN₀]
      | app N₁ N₂ =>
        simp only [cpsTerm, subst, substTV_substKT, substKV, substTV, substV, liftSubstV]
        have hsh : substV (liftSubstV (fun k => cpsValRaw (σ k))) (shift1V (.lam (cpsTerm M₀))) =
            shift1V (.lam (cpsTerm (subst (liftSubst σ) M₀))) := by
          simp only [shift1V]
          rw [substV_ren]
          have h1 : substV (fun k => liftSubstV (fun j => cpsValRaw (σ j)) (k + 1))
              (.lam (cpsTerm M₀)) =
              renV Nat.succ (substV (fun j => cpsValRaw (σ j)) (.lam (cpsTerm M₀))) := by
            rw [renV_subst]
            exact substV_ext (fun _ => rfl) (.lam (cpsTerm M₀))
          rw [h1]
          simp only [substV, hM₀]
        rw [hsh, hN_eq]
        rfl
    | app M₁ M₂ =>
      cases N with
      | var n =>
        have hn : IsVal (σ n) := hσ n
        simp only [cpsTerm, subst, substTV_substKT, substKV, substTV, substV, liftSubstV, hM_eq]
        have := cpsContTerm_app_nonval_val (subst σ M₁) (subst σ M₂) hn .halt
        simpa [cpsContTerm, shift1K, renK, substKT_halt] using this.symm
      | lam N₀ =>
        have hN₀ : substTV (liftSubstV (fun k => cpsValRaw (σ k))) (cpsTerm N₀) =
            cpsTerm (subst (liftSubst σ) N₀) := by
          simp only [cpsTerm, subst, substTV, substKV, substV] at hN_eq
          injection hN_eq with _ hV
          injection hV
        simp only [cpsTerm, subst, substTV_substKT, substKV, substTV, substV, liftSubstV, hM_eq]
        have hsh : substV (liftSubstV (fun k => cpsValRaw (σ k))) (shift1V (.lam (cpsTerm N₀))) =
            shift1V (.lam (cpsTerm (subst (liftSubst σ) N₀))) := by
          simp only [shift1V]
          rw [substV_ren]
          have h1 : substV (fun k => liftSubstV (fun j => cpsValRaw (σ j)) (k + 1))
              (.lam (cpsTerm N₀)) =
              renV Nat.succ (substV (fun j => cpsValRaw (σ j)) (.lam (cpsTerm N₀))) := by
            rw [renV_subst]
            exact substV_ext (fun _ => rfl) (.lam (cpsTerm N₀))
          rw [h1]
          simp only [substV, hN₀]
        rw [hsh]
      | app N₁ N₂ =>
        simp only [cpsTerm, subst, substTV_substKT, substKV, substTV, substV, liftSubstV, hM_eq]
        have hsh : substTV (liftSubstV (fun k => cpsValRaw (σ k)))
            (shift1T (cpsTerm (.app N₁ N₂))) =
            shift1T (cpsTerm (.app (subst σ N₁) (subst σ N₂))) := by
          simp only [shift1T]
          rw [substTV_ren]
          have h1 : substTV (fun k => liftSubstV (fun j => cpsValRaw (σ j)) (k + 1))
              (cpsTerm (.app N₁ N₂)) =
              renT Nat.succ (substTV (fun j => cpsValRaw (σ j)) (cpsTerm (.app N₁ N₂))) := by
            rw [renT_subst]
            exact substTV_ext (fun _ => rfl) (cpsTerm (.app N₁ N₂))
          rw [h1, hN_eq]
          rfl
        rw [hsh]
        rfl

/-- Value substitution commutes with `cpsValRaw` on syntactic values. -/
theorem substV_cpsValRaw {σ : Nat → SrcTerm} (hσ : IsValSubst σ) {V : SrcTerm} (hV : IsVal V) :
    substV (fun k => cpsValRaw (σ k)) (cpsValRaw V) = cpsValRaw (subst σ V) := by
  cases hV with
  | var n => rfl
  | lam M =>
    change substV (fun k => cpsValRaw (σ k)) (.lam (cpsTerm M)) =
      .lam (cpsTerm (subst (liftSubst σ) M))
    simp only [substV]
    rw [substTV_ext (liftSubstV_cpsValRaw hσ), substTV_cpsTerm (isValSubst_liftSubst hσ)]

/-- Single value substitution commutes with `cpsTerm`. -/
theorem subst0T_cpsTerm (M : SrcTerm) {V : SrcTerm} (hV : IsVal V) :
    subst0T (cpsTerm M) (cpsValRaw V) = cpsTerm (subst0 M V) := by
  unfold subst0T subst0
  have hσ : IsValSubst (consSubst V SrcTerm.var) := isValSubst_consSubst hV (fun n => .var n)
  have hext : ∀ n, consSubstV (cpsValRaw V) CPSVal.var n =
      cpsValRaw (consSubst V SrcTerm.var n) := by
    intro n
    cases n <;> rfl
  rw [substTV_ext hext, substTV_cpsTerm hσ]

end PNP.SF93LambdaCAndCPSCore
