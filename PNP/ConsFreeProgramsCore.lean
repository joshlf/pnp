/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeLogSpaceCompiler

/-!
# Read-Only `CONS`-Free Programs & Exact `LOGSPACE` Characterization (`PNP.ConsFreeProgramsCore`)

This module formalizes the core read-only `CONS`-free first-order functional language of
Neil D. Jones (*Journal of Functional Programming* 11(1):55–94, January 2001,
`doi:10.1017/S0956796800003889`), proves the data-read-only suffix substructure invariant,
defines the syntactic tail-recursive fragment `TailCFProg`, and establishes the exact
bidirectional equivalence with deterministic logarithmic-space computation (`InBM_L`).

## Main Results

1. **First-Order `CONS`-Free Programs (`CFExpr`, `CFProg`, `Section 1`):**
   - Two-sorted syntax (`CFBaseTy := .bool | .word`) over read-only Boolean lists (`Word`),
     permitting `nil`, `boolLit`, `var`, `hd`, `tl`, `isNil`, `ite`, and mutually recursive calls
     `call`, with **no `cons` constructor**.
   - Deterministic call-by-value fuel-bounded semantics (`evalCFExpr`, `evalCFProg`), fuel
     monotonicity (`evalCFExpr_mono`), and the **Data-Read-Only Substructure Invariant**
     (`consFree_values_are_suffixes`): every list value computed during evaluation on input `w`
     is a suffix `w.drop j` for some `j ≤ w.length`.
2. **Tail-Recursive `CONS`-Free Fragment (`TailCFProg`, `Section 2`):**
   - Syntactic tail-recursive restriction (`IsCallFreeCFExpr`, `IsTailRecCFExpr`, `TailCFProg`),
     direct tail-call state transition semantics (`stepTailState`, `evalTailState`), exact
     equivalence with call-by-value `CFProg.eval`, and containment `tailCF_implies_consFreeFO`.
3. **Physical Read-Only Input `LOGSPACE` Machines & Compiler (`PNP.ConsFreeLogSpaceMachine`,
   `PNP.ConsFreeLogSpaceCompiler`):**
   - Two-tape `BinaryMachine` log-space deciders (`LogSpaceProg`, `LogSpaceConfig`, `InBM_L`),
     polynomial halting-time derivation (`logSpace_poly_time`), and interleaved frame-register
     compiler (`LSStmtProg`, `lsStmtProg_computes_in_inBM_L`).
4. **Soundness (`TailCF ⊆ LOGSPACE`, `Section 4`):**
   - **Soundness (`tailCF_implies_inBM_L`):** simulates any `TailCFProg` in `O(log n)` work-tape
     cells holding fixed-width binary suffix pointers and Boolean flags.
   - The converse simulation (`inBM_L_implies_tailCF` and `tailCF_iff_inBM_L`) is
     proved in `PNP.ConsFreeLogSpaceSimulation`.
     using suffix pointers as radix-`n` registers and work-tape stacks, yielding `tailCF_iff_inBM_L`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.ClockedAlternationCore hiding Word
open PNP.LeivantMarionTieredPSpace hiding Word

/-! ## Section 1: First-Order `CONS`-Free Syntax, Semantics, & Suffix Invariant -/

/-- Base types of first-order `CONS`-free programs: Booleans and read-only bit lists (`Word`). -/
inductive CFBaseTy : Type where
  | bool
  | word
  deriving DecidableEq, Repr

/-- Semantic domain of a `CFBaseTy` (`Bool` or `List Bool`), defined via `CFBaseTy.rec` so
`.bool` and `.word` reduce definitionally in the kernel. -/
@[reducible] def CFBaseTy.denote (τ : CFBaseTy) : Type :=
  CFBaseTy.rec Bool Word τ

/-- Function signature entry `(argTypes, retType)` for a mutually recursive `CFProg`. -/
abbrev CFFnSig := List CFBaseTy × CFBaseTy

/-- Program signature listing `(argTypes, retType)` for every function in a `CFProg`. -/
abbrev CFSig := List CFFnSig

/-- Heterogeneous runtime environment assigning a value of type `τ.denote` to each parameter in
`Γ`. -/
inductive CFEnv : List CFBaseTy → Type where
  | nil : CFEnv []
  | cons {τ : CFBaseTy} {Γ : List CFBaseTy} (v : τ.denote) (tl : CFEnv Γ) : CFEnv (τ :: Γ)

/-- Look up variable `i : Fin Γ.length` inside `CFEnv Γ`. -/
def CFEnv.get : {Γ : List CFBaseTy} → CFEnv Γ → (i : Fin Γ.length) → Γ[i].denote
  | _ :: _, .cons v _, ⟨0, _⟩ => v
  | _ :: _, .cons _ tl, ⟨i + 1, hi⟩ => tl.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Decidable equality instance on `CFEnv Γ` derived by structural recursion. -/
instance decidableEqCFEnv : ∀ {Γ : List CFBaseTy}, DecidableEq (CFEnv Γ)
  | [], .nil, .nil => isTrue rfl
  | .bool :: Γ, .cons v₁ t₁, .cons v₂ t₂ =>
      match @decidableEqCFEnv Γ t₁ t₂ with
      | isFalse h => isFalse fun heq => by cases heq; exact h rfl
      | isTrue ht =>
          match (inferInstance : Decidable (v₁ = v₂)) with
          | isTrue hv => isTrue (by subst hv; subst ht; rfl)
          | isFalse hv => isFalse fun heq => by cases heq; exact hv rfl
  | .word :: Γ, .cons v₁ t₁, .cons v₂ t₂ =>
      match @decidableEqCFEnv Γ t₁ t₂ with
      | isFalse h => isFalse fun heq => by cases heq; exact h rfl
      | isTrue ht =>
          match (inferInstance : Decidable (v₁ = v₂)) with
          | isTrue hv => isTrue (by subst hv; subst ht; rfl)
          | isFalse hv => isFalse fun heq => by cases heq; exact hv rfl

mutual
/-- Expressions of the first-order `CONS`-free language over read-only Boolean lists: strictly
restricted to `nil`, `boolLit`, `var`, read-only destructors `hd`/`tl`/`isNil`, conditionals
`ite`, and mutually recursive function calls `call`. -/
inductive CFExpr (sig : CFSig) (Γ : List CFBaseTy) : CFBaseTy → Type where
  | nil : CFExpr sig Γ .word
  | boolLit (b : Bool) : CFExpr sig Γ .bool
  | var (i : Fin Γ.length) : CFExpr sig Γ Γ[i]
  | hd (e : CFExpr sig Γ .word) : CFExpr sig Γ .bool
  | tl (e : CFExpr sig Γ .word) : CFExpr sig Γ .word
  | isNil (e : CFExpr sig Γ .word) : CFExpr sig Γ .bool
  | ite {τ : CFBaseTy} (c : CFExpr sig Γ .bool) (t f : CFExpr sig Γ τ) : CFExpr sig Γ τ
  | call (f : Fin sig.length) (args : CFArgs sig Γ sig[f].1) : CFExpr sig Γ sig[f].2

/-- Heterogeneous argument-expression tuple matching parameter list `Δ`. -/
inductive CFArgs (sig : CFSig) (Γ : List CFBaseTy) : List CFBaseTy → Type where
  | nil : CFArgs sig Γ []
  | cons {τ : CFBaseTy} {Δ : List CFBaseTy} (e : CFExpr sig Γ τ) (tl : CFArgs sig Γ Δ) :
      CFArgs sig Γ (τ :: Δ)
end

/-- Complete first-order `CONS`-free program: entry function `0` maps `Word → Bool`, accompanied by
mutually recursive helper functions `extraSig`. -/
structure CFProg where
  -- Signatures of helper functions beyond the main entry function `0 : [.word] → .bool`.
  extraSig : CFSig
  -- Body of entry function `0` taking the single read-only input word.
  entryBody : CFExpr (([.word], .bool) :: extraSig) [.word] .bool
  -- Bodies of helper functions `1 .. extraSig.length`.
  helperBodies : (f : Fin extraSig.length) →
    CFExpr (([.word], .bool) :: extraSig) extraSig[f].1 extraSig[f].2

/-- Full signature list of a `CFProg` with entry function `0 : ([.word], .bool)` at the head. -/
def CFProg.sig (P : CFProg) : CFSig := ([.word], .bool) :: P.extraSig

/-- Unified body lookup across entry function `0` and helpers `1 .. extraSig.length`. -/
def CFProg.body (P : CFProg) : (f : Fin P.sig.length) → CFExpr P.sig P.sig[f].1 P.sig[f].2
  | ⟨0, _⟩ => P.entryBody
  | ⟨k + 1, hk⟩ => P.helperBodies ⟨k, Nat.lt_of_succ_lt_succ hk⟩

mutual
/-- Fuel-bounded call-by-value evaluator for `CFExpr`. Every AST/call step consumes `1` unit of
fuel; returning `none` indicates fuel exhaustion. -/
def evalCFExpr {sig : CFSig} (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    Nat → {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → CFEnv Γ → Option τ.denote
  | 0, _, _, _, _ => none
  | _ + 1, _, _, .nil, _ => some ([] : Word)
  | _ + 1, _, _, .boolLit b, _ => some b
  | _ + 1, _, _, .var i, ρ => some (ρ.get i)
  | fuel + 1, _, _, .hd e, ρ => (evalCFExpr bodies fuel e ρ).map fun (w : Word) => w.headD false
  | fuel + 1, _, _, .tl e, ρ => (evalCFExpr bodies fuel e ρ).map (List.tail : Word → Word)
  | fuel + 1, _, _, .isNil e, ρ => (evalCFExpr bodies fuel e ρ).map (List.isEmpty : Word → Bool)
  | fuel + 1, _, _, .ite c t f, ρ =>
      (evalCFExpr bodies fuel c ρ).bind fun b =>
        if b then evalCFExpr bodies fuel t ρ else evalCFExpr bodies fuel f ρ
  | fuel + 1, _, _, .call f args, ρ =>
      (evalCFArgs bodies fuel args ρ).bind fun argVals =>
        evalCFExpr bodies fuel (bodies f) argVals

/-- Fuel-bounded call-by-value argument-tuple evaluator for `CFArgs`. -/
def evalCFArgs {sig : CFSig} (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    Nat → {Γ Δ : List CFBaseTy} → CFArgs sig Γ Δ → CFEnv Γ → Option (CFEnv Δ)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, .nil, _ => some .nil
  | fuel + 1, _, _, .cons e tl, ρ =>
      (evalCFExpr bodies fuel e ρ).bind fun v =>
        (evalCFArgs bodies fuel tl ρ).map fun vs => .cons v vs
end

/-- Evaluate `P : CFProg` on input `w : Word` within `fuel` call-by-value steps. -/
def CFProg.eval (P : CFProg) (w : Word) (fuel : Nat) : Option Bool :=
  evalCFExpr P.body fuel P.entryBody (.cons w .nil)

mutual
/-- Fuel monotonicity of `evalCFExpr`. -/
theorem evalCFExpr_mono {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    ∀ {f₁ f₂ : Nat} {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ)
      {v : τ.denote}, f₁ ≤ f₂ → evalCFExpr bodies f₁ e ρ = some v → evalCFExpr bodies f₂ e ρ = some v
  | 0, _, _, _, _, _, _, _, h => by simp [evalCFExpr] at h
  | f₁ + 1, f₂ + 1, Γ, τ, e, ρ, v, hle, hev => by
      have hf : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      cases e with
      | nil => simpa [evalCFExpr] using hev
      | boolLit _ => simpa [evalCFExpr] using hev
      | var _ => simpa [evalCFExpr] using hev
      | hd e' =>
          simp only [evalCFExpr, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨w, hw, rfl⟩
          exact ⟨w, evalCFExpr_mono bodies e' ρ hf hw, rfl⟩
      | tl e' =>
          simp only [evalCFExpr, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨w, hw, rfl⟩
          exact ⟨w, evalCFExpr_mono bodies e' ρ hf hw, rfl⟩
      | isNil e' =>
          simp only [evalCFExpr, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨w, hw, rfl⟩
          exact ⟨w, evalCFExpr_mono bodies e' ρ hf hw, rfl⟩
      | ite c t f =>
          simp only [evalCFExpr, Option.bind_eq_some_iff] at hev ⊢
          rcases hev with ⟨b, hc, hbr⟩
          refine ⟨b, evalCFExpr_mono bodies c ρ hf hc, ?_⟩
          cases b with
          | true => exact evalCFExpr_mono bodies t ρ hf hbr
          | false => exact evalCFExpr_mono bodies f ρ hf hbr
      | call fn args =>
          simp only [evalCFExpr, Option.bind_eq_some_iff] at hev ⊢
          rcases hev with ⟨argVals, hargs, hbody⟩
          exact ⟨argVals, evalCFArgs_mono bodies args ρ hf hargs,
            evalCFExpr_mono bodies (bodies fn) argVals hf hbody⟩
  | _ + 1, 0, _, _, _, _, _, hle, _ => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))

/-- Fuel monotonicity of `evalCFArgs`. -/
theorem evalCFArgs_mono {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    ∀ {f₁ f₂ : Nat} {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ)
      {vs : CFEnv Δ}, f₁ ≤ f₂ → evalCFArgs bodies f₁ args ρ = some vs → evalCFArgs bodies f₂ args ρ = some vs
  | 0, _, _, _, _, _, _, _, h => by simp [evalCFArgs] at h
  | f₁ + 1, f₂ + 1, Γ, Δ, args, ρ, vs, hle, hev => by
      have hf : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      cases args with
      | nil => simpa [evalCFArgs] using hev
      | cons e tl =>
          simp only [evalCFArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨v, hv, ⟨vs', hvs', rfl⟩⟩
          exact ⟨v, evalCFExpr_mono bodies e ρ hf hv, vs', evalCFArgs_mono bodies tl ρ hf hvs', rfl⟩
  | _ + 1, 0, _, _, _, _, _, hle, _ => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
end

/-- Fuel monotonicity of `CFProg.eval`. -/
theorem CFProg.eval_mono (P : CFProg) {w : Word} {f₁ f₂ : Nat} {b : Bool}
    (hle : f₁ ≤ f₂) (h : P.eval w f₁ = some b) : P.eval w f₂ = some b :=
  evalCFExpr_mono P.body P.entryBody (.cons w .nil) hle h

/-- Deterministic uniqueness of halting outputs for `CFProg.eval`. -/
theorem CFProg.eval_unique (P : CFProg) {w : Word} {f₁ f₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : P.eval w f₁ = some b₁) (h₂ : P.eval w f₂ = some b₂) : b₁ = b₂ := by
  have hm₁ := P.eval_mono (Nat.le_max_left f₁ f₂) h₁
  have hm₂ := P.eval_mono (Nat.le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- A `Word` value `v` is a suffix of input `w` (`v = w.drop j` for some `j ≤ w.length`). -/
def IsSuffixOf (w v : Word) : Prop :=
  ∃ j : Nat, j ≤ w.length ∧ v = w.drop j

/-- The empty word `[]` is a suffix of every `w` (at offset `j = w.length`). -/
theorem isSuffixOf_nil (w : Word) : IsSuffixOf w [] :=
  ⟨w.length, le_rfl, (List.drop_length).symm⟩

/-- Every word `w` is a suffix of itself (at offset `j = 0`). -/
theorem isSuffixOf_self (w : Word) : IsSuffixOf w w :=
  ⟨0, Nat.zero_le _, rfl⟩

/-- Taking `List.tail` preserves `IsSuffixOf w`. -/
theorem isSuffixOf_tail {w v : Word} (h : IsSuffixOf w v) : IsSuffixOf w v.tail := by
  rcases h with ⟨j, hj, rfl⟩
  by_cases hlt : j < w.length
  · refine ⟨j + 1, hlt, ?_⟩
    rw [List.tail_drop]
  · have heq : j = w.length := Nat.le_antisymm hj (Nat.not_lt.mp hlt)
    subst heq
    simp only [List.drop_length, List.tail_nil]
    exact isSuffixOf_nil w

/-- Every `.word` component in `CFEnv Γ` satisfies `IsSuffixOf w`. -/
def IsSuffixEnv (w : Word) : {Γ : List CFBaseTy} → CFEnv Γ → Prop
  | [], .nil => True
  | .bool :: _, .cons _ tl => IsSuffixEnv w tl
  | .word :: _, .cons v tl => IsSuffixOf w v ∧ IsSuffixEnv w tl

/-- Predicate asserting `IsSuffixOf w v` when `τ = .word`. -/
def IsSuffixVal (w : Word) : (τ : CFBaseTy) → τ.denote → Prop
  | .bool, _ => True
  | .word, v => IsSuffixOf w v

private theorem isSuffixEnv_cons_of {w : Word} :
    ∀ {τ : CFBaseTy} {Γ : List CFBaseTy} {v : τ.denote} {tl : CFEnv Γ},
      IsSuffixVal w τ v → IsSuffixEnv w tl → IsSuffixEnv w (.cons v tl)
  | .bool, _, _, _, _, htl => htl
  | .word, _, _, _, hv, htl => ⟨hv, htl⟩

/-- Lookup into an `IsSuffixEnv w` satisfies `IsSuffixVal w Γ[i] (ρ.get i)`. -/
theorem isSuffixEnv_get {w : Word} :
    ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ) (i : Fin Γ.length),
      IsSuffixEnv w ρ → IsSuffixVal w Γ[i] (ρ.get i)
  | .bool :: _, .cons _ _, ⟨0, _⟩, _ => trivial
  | .word :: _, .cons _ _, ⟨0, _⟩, hρ => hρ.1
  | .bool :: _, .cons _ tl, ⟨i + 1, hi⟩, hρ =>
      isSuffixEnv_get tl ⟨i, Nat.lt_of_succ_lt_succ hi⟩ hρ
  | .word :: _, .cons _ tl, ⟨i + 1, hi⟩, hρ =>
      isSuffixEnv_get tl ⟨i, Nat.lt_of_succ_lt_succ hi⟩ hρ.2

mutual
/-- **Data-Read-Only Substructure Invariant (`consFree_values_are_suffixes`):**
Every list value computed at any step during call-by-value evaluation of a `CFProg` on input `w`
is a suffix `w.drop j` of `w` (`j ≤ w.length`), representable by a single pointer `j ∈ Fin (n + 1)`. -/
theorem consFree_values_are_suffixes {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) (w : Word) :
    ∀ (fuel : Nat) {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ)
      {v : τ.denote}, IsSuffixEnv w ρ → evalCFExpr bodies fuel e ρ = some v → IsSuffixVal w τ v
  | 0, _, _, _, _, _, _, hev => by simp [evalCFExpr] at hev
  | fuel + 1, Γ, τ, e, ρ, v, hρ, hev => by
      cases e with
      | nil =>
          simp only [evalCFExpr, Option.some.injEq] at hev
          subst hev
          exact isSuffixOf_nil w
      | boolLit _ => trivial
      | var i =>
          simp only [evalCFExpr, Option.some.injEq] at hev
          subst hev
          exact isSuffixEnv_get ρ i hρ
      | hd _ => trivial
      | tl e' =>
          simp only [evalCFExpr, Option.map_eq_some_iff] at hev
          rcases hev with ⟨w', hw', rfl⟩
          exact isSuffixOf_tail (consFree_values_are_suffixes bodies w fuel e' ρ hρ hw')
      | isNil _ => trivial
      | ite c t f =>
          simp only [evalCFExpr, Option.bind_eq_some_iff] at hev
          rcases hev with ⟨b, _, hbr⟩
          cases b with
          | true => exact consFree_values_are_suffixes bodies w fuel t ρ hρ hbr
          | false => exact consFree_values_are_suffixes bodies w fuel f ρ hρ hbr
      | call fn args =>
          simp only [evalCFExpr, Option.bind_eq_some_iff] at hev
          rcases hev with ⟨argVals, hargs, hbody⟩
          exact consFree_values_are_suffixes bodies w fuel (bodies fn) argVals
            (consFree_args_are_suffixes bodies w fuel args ρ hρ hargs) hbody

/-- Every argument environment produced by evaluating `CFArgs` on a suffix-valid environment
remains suffix-valid. -/
theorem consFree_args_are_suffixes {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) (w : Word) :
    ∀ (fuel : Nat) {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ)
      {vs : CFEnv Δ}, IsSuffixEnv w ρ → evalCFArgs bodies fuel args ρ = some vs → IsSuffixEnv w vs
  | 0, _, _, _, _, _, _, hev => by simp [evalCFArgs] at hev
  | fuel + 1, Γ, Δ, args, ρ, vs, hρ, hev => by
      cases args with
      | nil =>
          simp only [evalCFArgs, Option.some.injEq] at hev
          subst hev
          trivial
      | cons e tl =>
          simp only [evalCFArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev
          rcases hev with ⟨v', hv', ⟨vs', hvs', rfl⟩⟩
          exact isSuffixEnv_cons_of (consFree_values_are_suffixes bodies w fuel e ρ hρ hv')
            (consFree_args_are_suffixes bodies w fuel tl ρ hρ hvs')
end

/-- Totality predicate for a `CFProg`: halts within finite fuel on every input word. -/
def CFProg.Total (P : CFProg) : Prop :=
  ∀ w : Word, ∃ fuel : Nat, ∃ b : Bool, P.eval w fuel = some b

/-- Soundness/decision predicate for `CFProg` relative to `L : Word → Bool`. -/
def CFProg.Decides (P : CFProg) (L : Word → Bool) : Prop :=
  ∀ w : Word, ∀ fuel : Nat, ∀ b : Bool, P.eval w fuel = some b → b = L w

/-- Combined halting correctness predicate: `P` computes `L` within finite fuel on every word. -/
def CFProg.Computes (P : CFProg) (L : Word → Bool) : Prop :=
  ∀ w : Word, ∃ fuel : Nat, P.eval w fuel = some (L w)

/-- Equivalence between `(Total ∧ Decides)` and `Computes`. -/
theorem CFProg.total_and_decides_iff_computes (P : CFProg) (L : Word → Bool) :
    (P.Total ∧ P.Decides L) ↔ P.Computes L := by
  constructor
  · rintro ⟨htot, hdec⟩ w
    obtain ⟨fuel, b, hb⟩ := htot w
    obtain rfl := hdec w fuel b hb
    exact ⟨fuel, hb⟩
  · intro hcomp
    exact ⟨fun w => let ⟨f, hf⟩ := hcomp w; ⟨f, L w, hf⟩,
      fun w f b hb => let ⟨f₀, hf₀⟩ := hcomp w; P.eval_unique hb hf₀⟩

/-- Language class decided by general first-order `CONS`-free programs (`CONS-Free_1`). -/
def InConsFreeFO (L : Word → Bool) : Prop :=
  ∃ P : CFProg, P.Computes L

/-! ## Section 2: Syntactic Tail-Recursive `CONS`-Free Programs (`TailCFProg`) -/

mutual
/-- Boolean syntactic check that a `CFExpr` contains zero function calls (`call`). -/
def IsCallFreeCFExpr {sig : CFSig} :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → Bool
  | _, _, .nil => true
  | _, _, .boolLit _ => true
  | _, _, .var _ => true
  | _, _, .hd e => IsCallFreeCFExpr e
  | _, _, .tl e => IsCallFreeCFExpr e
  | _, _, .isNil e => IsCallFreeCFExpr e
  | _, _, .ite c t f => IsCallFreeCFExpr c && IsCallFreeCFExpr t && IsCallFreeCFExpr f
  | _, _, .call _ _ => false

/-- Boolean syntactic check that every `CFExpr` in an argument tuple is call-free. -/
def IsCallFreeCFArgs {sig : CFSig} :
    {Γ Δ : List CFBaseTy} → CFArgs sig Γ Δ → Bool
  | _, _, .nil => true
  | _, _, .cons e tl => IsCallFreeCFExpr e && IsCallFreeCFArgs tl
end

/-- Boolean syntactic check that a `CFExpr` is tail-recursive: calls may appear only in tail
position (`call f args` with call-free arguments) and all conditional guards are call-free. -/
def IsTailRecCFExpr {sig : CFSig} :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → Bool
  | _, _, .nil => true
  | _, _, .boolLit _ => true
  | _, _, .var _ => true
  | _, _, .hd e => IsCallFreeCFExpr e
  | _, _, .tl e => IsCallFreeCFExpr e
  | _, _, .isNil e => IsCallFreeCFExpr e
  | _, _, .ite c t f => IsCallFreeCFExpr c && IsTailRecCFExpr t && IsTailRecCFExpr f
  | _, _, .call _ args => IsCallFreeCFArgs args

/-- Boolean syntactic check that every function in `P : CFProg` has a tail-recursive body and
returns `.bool`. -/
def CFProg.isTailRec (P : CFProg) : Bool :=
  IsTailRecCFExpr P.entryBody &&
    (List.finRange P.extraSig.length).all fun f =>
      decide (P.extraSig[f].2 = .bool) && IsTailRecCFExpr (P.helperBodies f)

/-- Syntactically tail-recursive `CONS`-free Boolean program: a `CFProg` whose bodies satisfy
`CFProg.isTailRec`. -/
structure TailCFProg where
  -- Underlying `CFProg`.
  prog : CFProg
  -- Syntactic tail-recursion certificate.
  tailOk : prog.isTailRec = true

/-- Language class decided by tail-recursive `CONS`-free programs (`CONS-Free_tail`). -/
def InConsFreeTailRec (L : Word → Bool) : Prop :=
  ∃ P : TailCFProg, P.prog.Computes L

/-- Every tail-recursive `CONS`-free language lies in `InConsFreeFO`. -/
theorem tailCF_implies_consFreeFO {L : Word → Bool} (h : InConsFreeTailRec L) : InConsFreeFO L :=
  let ⟨P, hP⟩ := h
  ⟨P.prog, hP⟩

mutual
/-- Total fuel-free evaluator for call-free `CFExpr` expressions. -/
def evalCallFreeCFExpr {sig : CFSig} :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → CFEnv Γ → τ.denote
  | _, _, .nil, _ => ([] : Word)
  | _, _, .boolLit b, _ => b
  | _, _, .var i, ρ => ρ.get i
  | _, _, .hd e, ρ => (evalCallFreeCFExpr e ρ).headD false
  | _, _, .tl e, ρ => (evalCallFreeCFExpr e ρ).tail
  | _, _, .isNil e, ρ => (evalCallFreeCFExpr e ρ).isEmpty
  | _, _, .ite c t f, ρ =>
      if evalCallFreeCFExpr c ρ then evalCallFreeCFExpr t ρ else evalCallFreeCFExpr f ρ
  | _, _, .call f _, _ =>
      match h : sig[f].2 with
      | .bool => false
      | .word => ([] : Word)

/-- Total fuel-free evaluator for call-free `CFArgs` tuples. -/
def evalCallFreeCFArgs {sig : CFSig} :
    {Γ Δ : List CFBaseTy} → CFArgs sig Γ Δ → CFEnv Γ → CFEnv Δ
  | _, _, .nil, _ => .nil
  | _, _, .cons e tl, ρ => .cons (evalCallFreeCFExpr e ρ) (evalCallFreeCFArgs tl ρ)
end

mutual
/-- AST depth of a `CFExpr` for bounding single-tail-step fuel. -/
def CFExpr.depth {sig : CFSig} {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) : Nat :=
  match e with
  | .nil => 1
  | .boolLit _ => 1
  | .var _ => 1
  | .hd e => e.depth + 1
  | .tl e => e.depth + 1
  | .isNil e => e.depth + 1
  | .ite c t f => max c.depth (max t.depth f.depth) + 1
  | .call _ args => args.depth + 2
termination_by structural e

/-- AST depth of a `CFArgs` tuple. -/
def CFArgs.depth {sig : CFSig} {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) : Nat :=
  match args with
  | .nil => 1
  | .cons e tl => max e.depth tl.depth + 1
termination_by structural args
end

private theorem CFExpr.depth_pos {sig : CFSig} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ), 1 ≤ e.depth
  | _, _, .nil => le_rfl
  | _, _, .boolLit _ => le_rfl
  | _, _, .var _ => le_rfl
  | _, _, .hd _ => by unfold CFExpr.depth; omega
  | _, _, .tl _ => by unfold CFExpr.depth; omega
  | _, _, .isNil _ => by unfold CFExpr.depth; omega
  | _, _, .ite _ _ _ => by unfold CFExpr.depth; omega
  | _, _, .call _ _ => by unfold CFExpr.depth; omega

private theorem CFArgs.depth_pos {sig : CFSig} :
    ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ), 1 ≤ args.depth
  | _, _, .nil => le_rfl
  | _, _, .cons _ _ => by unfold CFArgs.depth; omega

mutual
/-- Call-free expressions agree with `evalCFExpr` once `fuel ≥ e.depth`. -/
theorem evalCFExpr_callFree {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ) (fuel : Nat),
      IsCallFreeCFExpr e = true → e.depth ≤ fuel →
      evalCFExpr bodies fuel e ρ = some (evalCallFreeCFExpr e ρ)
  | _, _, e, _, 0, _, h => absurd h (Nat.not_le_of_gt (CFExpr.depth_pos e))
  | _, _, .nil, _, _ + 1, _, _ => by simp [evalCFExpr, evalCallFreeCFExpr]
  | _, _, .boolLit _, _, _ + 1, _, _ => by simp [evalCFExpr, evalCallFreeCFExpr]
  | _, _, .var _, _, _ + 1, _, _ => by simp [evalCFExpr, evalCallFreeCFExpr]
  | _, _, .hd e, ρ, fuel + 1, hcf, hd => by
      simp only [CFExpr.depth] at hd
      simp only [IsCallFreeCFExpr] at hcf
      simp only [evalCFExpr, evalCallFreeCFExpr,
        evalCFExpr_callFree bodies e ρ fuel hcf (by omega), Option.map_some]
  | _, _, .tl e, ρ, fuel + 1, hcf, hd => by
      simp only [CFExpr.depth] at hd
      simp only [IsCallFreeCFExpr] at hcf
      simp only [evalCFExpr, evalCallFreeCFExpr,
        evalCFExpr_callFree bodies e ρ fuel hcf (by omega), Option.map_some]
  | _, _, .isNil e, ρ, fuel + 1, hcf, hd => by
      simp only [CFExpr.depth] at hd
      simp only [IsCallFreeCFExpr] at hcf
      simp only [evalCFExpr, evalCallFreeCFExpr,
        evalCFExpr_callFree bodies e ρ fuel hcf (by omega), Option.map_some]
  | _, _, .ite c t f, ρ, fuel + 1, hcf, hd => by
      simp only [CFExpr.depth] at hd
      simp only [IsCallFreeCFExpr, Bool.and_eq_true] at hcf
      have hc := evalCFExpr_callFree bodies c ρ fuel hcf.1.1 (by omega)
      simp only [evalCFExpr, evalCallFreeCFExpr, hc, Option.bind_some]
      cases evalCallFreeCFExpr c ρ with
      | true => exact evalCFExpr_callFree bodies t ρ fuel hcf.1.2 (by omega)
      | false => exact evalCFExpr_callFree bodies f ρ fuel hcf.2 (by omega)
  | _, _, .call _ _, _, _ + 1, hcf, _ => by simp [IsCallFreeCFExpr] at hcf

/-- Call-free argument tuples agree with `evalCFArgs` once `fuel ≥ args.depth`. -/
theorem evalCFArgs_callFree {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ) (fuel : Nat),
      IsCallFreeCFArgs args = true → args.depth ≤ fuel →
      evalCFArgs bodies fuel args ρ = some (evalCallFreeCFArgs args ρ)
  | _, _, args, _, 0, _, h => absurd h (Nat.not_le_of_gt (CFArgs.depth_pos args))
  | _, _, .nil, _, _ + 1, _, _ => rfl
  | _, _, .cons e tl, ρ, fuel + 1, hcf, hd => by
      simp only [CFArgs.depth] at hd
      simp only [IsCallFreeCFArgs, Bool.and_eq_true] at hcf
      have he := evalCFExpr_callFree bodies e ρ fuel hcf.1 (by omega)
      have htl := evalCFArgs_callFree bodies tl ρ fuel hcf.2 (by omega)
      simp only [evalCFArgs, evalCallFreeCFArgs, he, htl, Option.bind_some, Option.map_some]
end

/-- Any call-free expression that succeeds in `evalCFExpr` agrees with `evalCallFreeCFExpr`. -/
theorem evalCFExpr_callFree_eq {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ)
    (hcf : IsCallFreeCFExpr e = true) {fuel : Nat} {v : τ.denote}
    (hev : evalCFExpr bodies fuel e ρ = some v) : v = evalCallFreeCFExpr e ρ := by
  have hm1 := evalCFExpr_mono bodies e ρ (Nat.le_max_left fuel e.depth) hev
  have hm2 := evalCFExpr_callFree bodies e ρ (max fuel e.depth) hcf (Nat.le_max_right _ _)
  rw [hm1] at hm2
  exact Option.some.inj hm2

/-- Any call-free argument tuple that succeeds in `evalCFArgs` agrees with `evalCallFreeCFArgs`. -/
theorem evalCFArgs_callFree_eq {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ)
    (hcf : IsCallFreeCFArgs args = true) {fuel : Nat} {vs : CFEnv Δ}
    (hev : evalCFArgs bodies fuel args ρ = some vs) : vs = evalCallFreeCFArgs args ρ := by
  have hm1 := evalCFArgs_mono bodies args ρ (Nat.le_max_left fuel args.depth) hev
  have hm2 := evalCFArgs_callFree bodies args ρ (max fuel args.depth) hcf (Nat.le_max_right _ _)
  rw [hm1] at hm2
  exact Option.some.inj hm2

/-- Single tail-recursive step on a `CFExpr sig Γ τ`: returns either a direct base value
(`.inl v`) or the next tail-call target `(f, argVals)` (`.inr ...`). -/
def stepTailCFExpr {sig : CFSig} :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → CFEnv Γ →
      Sum τ.denote ((f : Fin sig.length) × CFEnv sig[f].1)
  | _, _, .nil, _ => .inl ([] : Word)
  | _, _, .boolLit b, _ => .inl b
  | _, _, .var i, ρ => .inl (ρ.get i)
  | _, _, .hd e, ρ => .inl ((evalCallFreeCFExpr e ρ).headD false)
  | _, _, .tl e, ρ => .inl ((evalCallFreeCFExpr e ρ).tail)
  | _, _, .isNil e, ρ => .inl ((evalCallFreeCFExpr e ρ).isEmpty)
  | _, _, .ite c t f, ρ =>
      if evalCallFreeCFExpr c ρ then stepTailCFExpr t ρ else stepTailCFExpr f ρ
  | _, _, .call f args, ρ => .inr ⟨f, evalCallFreeCFArgs args ρ⟩

private theorem isTailRec_body_ok (P : TailCFProg) (f : Fin P.prog.sig.length) :
    P.prog.sig[f].2 = .bool ∧ IsTailRecCFExpr (P.prog.body f) = true := by
  rcases f with ⟨idx, hidx⟩
  cases idx with
  | zero =>
      have hok := P.tailOk
      simp only [CFProg.isTailRec, Bool.and_eq_true] at hok
      exact ⟨rfl, hok.1⟩
  | succ k =>
      have hok := P.tailOk
      simp only [CFProg.isTailRec, Bool.and_eq_true, List.all_eq_true] at hok
      have hmem := hok.2 ⟨k, Nat.lt_of_succ_lt_succ hidx⟩ (List.mem_finRange _)
      simp only [decide_eq_true_eq] at hmem
      exact hmem

/-- Project a return value of type `τ.denote` to `Bool` using `τ = .bool` (defaults `false`
otherwise, unreachable on well-typed `TailCFProg`s). -/
def toBoolVal : {τ : CFBaseTy} → τ.denote → Bool
  | .bool, b => b
  | .word, _ => false

/-- Operational single-step tail-call semantics on `(f, ρ)` for a `TailCFProg`. -/
def stepTailState (P : TailCFProg)
    (st : (f : Fin P.prog.sig.length) × CFEnv P.prog.sig[f].1) :
    Sum Bool ((f' : Fin P.prog.sig.length) × CFEnv P.prog.sig[f'].1) :=
  match stepTailCFExpr (P.prog.body st.1) st.2 with
  | .inl v => .inl (toBoolVal v)
  | .inr nxt => .inr nxt

/-- Iterated `fuel`-step tail-call evaluator returning `some b` on termination. -/
def evalTailState (P : TailCFProg) :
    Nat → (st : (f : Fin P.prog.sig.length) × CFEnv P.prog.sig[f].1) → Option Bool
  | 0, _ => none
  | fuel + 1, st =>
      match stepTailState P st with
      | .inl b => some b
      | .inr st' => evalTailState P fuel st'

/-- Evaluate `P : TailCFProg` on `w` using tail-call transitions. -/
def TailCFProg.evalTail (P : TailCFProg) (w : Word) (fuel : Nat) : Option Bool :=
  evalTailState P fuel ⟨⟨0, Nat.zero_lt_succ _⟩, .cons w .nil⟩

private theorem stepTailCFExpr_step {P : TailCFProg} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr P.prog.sig Γ τ) (ρ : CFEnv Γ),
      IsTailRecCFExpr e = true → ∀ (fuel : Nat), e.depth ≤ fuel →
      match stepTailCFExpr e ρ with
      | .inl v => evalCFExpr P.prog.body fuel e ρ = some v
      | .inr ⟨f', ρ'⟩ =>
          ∀ {v : P.prog.sig[f'].2.denote} {w : τ.denote},
            HEq v w →
            evalCFExpr P.prog.body (fuel - e.depth) (P.prog.body f') ρ' = some v →
            evalCFExpr P.prog.body fuel e ρ = some w
  | _, _, e, _, _, 0, hfuel => absurd hfuel (Nat.not_le_of_gt (CFExpr.depth_pos e))
  | _, _, .nil, _, _, _ + 1, _ => by simp [stepTailCFExpr, evalCFExpr]
  | _, _, .boolLit _, _, _, _ + 1, _ => by simp [stepTailCFExpr, evalCFExpr]
  | _, _, .var _, _, _, _ + 1, _ => by simp [stepTailCFExpr, evalCFExpr]
  | _, _, .hd e', ρ, htr, f' + 1, hfuel => by
      simp only [CFExpr.depth] at hfuel
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr, evalCFExpr,
        evalCFExpr_callFree P.prog.body e' ρ f' htr (by omega), Option.map_some]
  | _, _, .tl e', ρ, htr, f' + 1, hfuel => by
      simp only [CFExpr.depth] at hfuel
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr, evalCFExpr,
        evalCFExpr_callFree P.prog.body e' ρ f' htr (by omega), Option.map_some]
  | _, _, .isNil e', ρ, htr, f' + 1, hfuel => by
      simp only [CFExpr.depth] at hfuel
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr, evalCFExpr,
        evalCFExpr_callFree P.prog.body e' ρ f' htr (by omega), Option.map_some]
  | _, _, .ite c t f, ρ, htr, fuel' + 1, hfuel => by
      simp only [CFExpr.depth] at hfuel
      simp only [IsTailRecCFExpr, Bool.and_eq_true] at htr
      have hc := evalCFExpr_callFree P.prog.body c ρ fuel' htr.1.1 (by omega)
      simp only [stepTailCFExpr, evalCFExpr, hc, Option.bind_some]
      cases hcv : evalCallFreeCFExpr c ρ with
      | true =>
          simp only [↓reduceIte]
          have hs := stepTailCFExpr_step t ρ htr.1.2 fuel' (by omega)
          cases hst : stepTailCFExpr t ρ with
          | inl v => simpa [hst] using hs
          | inr nxt =>
              rw [hst] at hs
              intro v w heq hrec
              simp only [CFExpr.depth] at hrec
              exact hs heq (evalCFExpr_mono P.prog.body _ _ (f₂ := fuel' - t.depth) (by omega) hrec)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hs := stepTailCFExpr_step f ρ htr.2 fuel' (by omega)
          cases hsf : stepTailCFExpr f ρ with
          | inl v => simpa [hsf] using hs
          | inr nxt =>
              rw [hsf] at hs
              intro v w heq hrec
              simp only [CFExpr.depth] at hrec
              exact hs heq (evalCFExpr_mono P.prog.body _ _ (f₂ := fuel' - f.depth) (by omega) hrec)
  | _, _, .call fn args, ρ, htr, fuel' + 1, hfuel => by
      simp only [CFExpr.depth] at hfuel
      simp only [IsTailRecCFExpr] at htr
      have hargs := evalCFArgs_callFree P.prog.body args ρ fuel' htr (by omega)
      simp only [stepTailCFExpr, evalCFExpr, hargs, Option.bind_some]
      intro v w heq hrec
      simp only [CFExpr.depth] at hrec
      have hrec' := evalCFExpr_mono P.prog.body _ _ (f₂ := fuel') (by omega) hrec
      obtain rfl := eq_of_heq heq
      exact hrec'

/-- Maximum AST depth across all functions in `P : TailCFProg`. -/
def TailCFProg.maxBodyDepth (P : TailCFProg) : Nat :=
  (List.finRange P.prog.sig.length).foldl
    (fun acc (f : Fin P.prog.sig.length) => max acc (P.prog.body f).depth) 1

private theorem foldl_max_ge_init_cf {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem_cf {α : Type} (xs : List α) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons _ _ ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init_cf _ _ _)
      · exact ih _ hmem

private theorem TailCFProg.body_depth_le (P : TailCFProg) (f : Fin P.prog.sig.length) :
    (P.prog.body f).depth ≤ P.maxBodyDepth :=
  foldl_max_mem_cf _ (fun g : Fin P.prog.sig.length => (P.prog.body g).depth) 1
    (List.mem_finRange f)

private theorem toBoolVal_heq {τ : CFBaseTy} (h : τ = .bool) (v : τ.denote) :
    HEq v (toBoolVal v) := by
  subst h; rfl

private theorem toBoolVal_cast_bool {τ : CFBaseTy} (h : τ = .bool) (b : Bool) :
    toBoolVal (cast (congrArg CFBaseTy.denote h.symm) b) = b := by
  subst h; rfl

private theorem toBoolVal_eq_of_heq {τ₁ τ₂ : CFBaseTy} (h₁ : τ₁ = .bool) (h₂ : τ₂ = .bool)
    {v₁ : τ₁.denote} {v₂ : τ₂.denote} (heq : HEq v₁ v₂) : toBoolVal v₁ = toBoolVal v₂ := by
  subst h₁; subst h₂; exact eq_of_heq heq

/-- Every halting tail-recursive execution in `evalTailState` agrees with `evalCFExpr`. -/
theorem evalTailState_to_evalCFExpr (P : TailCFProg) :
    ∀ (steps : Nat) (st : (f : Fin P.prog.sig.length) × CFEnv P.prog.sig[f].1) {b : Bool},
      evalTailState P steps st = some b →
      ∃ v : P.prog.sig[st.1].2.denote,
        evalCFExpr P.prog.body (steps * P.maxBodyDepth) (P.prog.body st.1) st.2 = some v ∧
        toBoolVal v = b
  | 0, _, _, h => by simp [evalTailState] at h
  | steps + 1, ⟨f, ρ⟩, b, h => by
      obtain ⟨hret, htr⟩ := isTailRec_body_ok P f
      have hd_le : (P.prog.body f).depth ≤ P.maxBodyDepth := P.body_depth_le f
      have hM : P.maxBodyDepth ≤ (steps + 1) * P.maxBodyDepth :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos steps)
      have hs := stepTailCFExpr_step (P := P) (P.prog.body f) ρ htr
        ((steps + 1) * P.maxBodyDepth) (Nat.le_trans hd_le hM)
      dsimp only [evalTailState, stepTailState] at h
      cases hst : stepTailCFExpr (P.prog.body f) ρ with
      | inl v =>
          rw [hst] at h hs
          exact ⟨v, hs, Option.some.inj h⟩
      | inr nxt =>
          rw [hst] at h hs
          obtain ⟨vnxt, hvnxt, hvnb⟩ := evalTailState_to_evalCFExpr P steps nxt h
          have hsub : steps * P.maxBodyDepth ≤
              (steps + 1) * P.maxBodyDepth - (P.prog.body f).depth := by
            rw [Nat.succ_mul]
            omega
          have hvnxt' := evalCFExpr_mono P.prog.body (P.prog.body nxt.1) nxt.2 hsub hvnxt
          have hret_nxt := (isTailRec_body_ok P nxt.1).1
          let w : P.prog.sig[f].2.denote := cast (congrArg CFBaseTy.denote hret.symm) b
          have hw_heq : HEq vnxt w :=
            (toBoolVal_heq hret_nxt vnxt).trans
              (by rw [hvnb]; exact (cast_heq (congrArg CFBaseTy.denote hret.symm) b).symm)
          exact ⟨w, hs hw_heq hvnxt', toBoolVal_cast_bool hret b⟩

/-- If `evalTail` computes `b` in `steps` tail transitions, then `CFProg.eval` computes `b` in
`steps * P.maxBodyDepth` steps. -/
theorem TailCFProg.evalTail_implies_eval (P : TailCFProg) {w : Word} {steps : Nat} {b : Bool}
    (h : P.evalTail w steps = some b) :
    P.prog.eval w (steps * P.maxBodyDepth) = some b := by
  obtain ⟨v, hv, rfl⟩ :=
    evalTailState_to_evalCFExpr P steps ⟨⟨0, Nat.zero_lt_succ _⟩, .cons w .nil⟩ h
  exact hv

private theorem evalCFExpr_to_stepTailCFExpr {P : TailCFProg} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr P.prog.sig Γ τ) (ρ : CFEnv Γ),
      IsTailRecCFExpr e = true → ∀ {fuel : Nat} {v : τ.denote},
      evalCFExpr P.prog.body fuel e ρ = some v →
      match stepTailCFExpr e ρ with
      | .inl v' => v' = v
      | .inr ⟨f', ρ'⟩ =>
          ∃ fuel' < fuel, ∃ w : P.prog.sig[f'].2.denote,
            HEq w v ∧ evalCFExpr P.prog.body fuel' (P.prog.body f') ρ' = some w
  | _, _, e, _, _, 0, _, hev => by cases e <;> simp [evalCFExpr] at hev
  | _, _, .nil, _, _, _ + 1, _, hev => by
      simp only [evalCFExpr, Option.some.injEq] at hev
      simpa [stepTailCFExpr] using hev
  | _, _, .boolLit _, _, _, _ + 1, _, hev => by
      simp only [evalCFExpr, Option.some.injEq] at hev
      simpa [stepTailCFExpr] using hev
  | _, _, .var _, _, _, _ + 1, _, hev => by
      simp only [evalCFExpr, Option.some.injEq] at hev
      simpa [stepTailCFExpr] using hev
  | _, _, .hd e', ρ, htr, _ + 1, _, hev => by
      simp only [IsTailRecCFExpr] at htr
      simp only [evalCFExpr, Option.map_eq_some_iff] at hev
      rcases hev with ⟨w, hw, rfl⟩
      have hw' := evalCFExpr_callFree_eq P.prog.body e' ρ htr hw
      simp [stepTailCFExpr, hw']
  | _, _, .tl e', ρ, htr, _ + 1, _, hev => by
      simp only [IsTailRecCFExpr] at htr
      simp only [evalCFExpr, Option.map_eq_some_iff] at hev
      rcases hev with ⟨w, hw, rfl⟩
      have hw' := evalCFExpr_callFree_eq P.prog.body e' ρ htr hw
      simp [stepTailCFExpr, hw']
  | _, _, .isNil e', ρ, htr, _ + 1, _, hev => by
      simp only [IsTailRecCFExpr] at htr
      simp only [evalCFExpr, Option.map_eq_some_iff] at hev
      rcases hev with ⟨w, hw, rfl⟩
      have hw' := evalCFExpr_callFree_eq P.prog.body e' ρ htr hw
      simp [stepTailCFExpr, hw']
  | _, _, .ite c t f, ρ, htr, _ + 1, _, hev => by
      simp only [IsTailRecCFExpr, Bool.and_eq_true] at htr
      simp only [evalCFExpr, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨bc, hbc, hbr⟩
      have hbc' := evalCFExpr_callFree_eq P.prog.body c ρ htr.1.1 hbc
      subst hbc'
      simp only [stepTailCFExpr]
      cases hcv : evalCallFreeCFExpr c ρ with
      | true =>
          simp only [hcv, ↓reduceIte] at hbr ⊢
          have hs := evalCFExpr_to_stepTailCFExpr t ρ htr.1.2 hbr
          cases hst : stepTailCFExpr t ρ with
          | inl v' => simpa [hst] using hs
          | inr nxt =>
              rw [hst] at hs
              rcases hs with ⟨fl, hfl, w, hw, hev'⟩
              exact ⟨fl, Nat.lt_succ_of_lt hfl, w, hw, hev'⟩
      | false =>
          simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
          have hs := evalCFExpr_to_stepTailCFExpr f ρ htr.2 hbr
          cases hsf : stepTailCFExpr f ρ with
          | inl v' => simpa [hsf] using hs
          | inr nxt =>
              rw [hsf] at hs
              rcases hs with ⟨fl, hfl, w, hw, hev'⟩
              exact ⟨fl, Nat.lt_succ_of_lt hfl, w, hw, hev'⟩
  | _, _, .call fn args, ρ, htr, f' + 1, v, hev => by
      simp only [IsTailRecCFExpr] at htr
      simp only [evalCFExpr, Option.bind_eq_some_iff] at hev
      rcases hev with ⟨argVals, hargs, hbody⟩
      have hargs' := evalCFArgs_callFree_eq P.prog.body args ρ htr hargs
      subst hargs'
      simp only [stepTailCFExpr]
      exact ⟨f', Nat.lt_succ_self f', v, HEq.refl v, hbody⟩

/-- Every halting `CFProg.eval` on a `TailCFProg` terminates in `evalTail` within `fuel` steps. -/
theorem evalCFExpr_to_evalTailState (P : TailCFProg) :
    ∀ (fuel : Nat) (st : (f : Fin P.prog.sig.length) × CFEnv P.prog.sig[f].1)
      {v : P.prog.sig[st.1].2.denote},
      evalCFExpr P.prog.body fuel (P.prog.body st.1) st.2 = some v →
      evalTailState P fuel st = some (toBoolVal v) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      rintro ⟨f, ρ⟩ v hev
      rcases fuel with _ | fuel'
      · simp [evalCFExpr] at hev
      · obtain ⟨hret, htr⟩ := isTailRec_body_ok P f
        have hst := evalCFExpr_to_stepTailCFExpr (P := P) (P.prog.body f) ρ htr hev
        dsimp only [evalTailState, stepTailState]
        cases hres : stepTailCFExpr (P.prog.body f) ρ with
        | inl v' =>
            rw [hres] at hst
            exact congrArg some (congrArg toBoolVal hst)
        | inr nxt =>
            rw [hres] at hst
            rcases hst with ⟨fl, hfl, w, hw, hev'⟩
            have hle : fl ≤ fuel' := Nat.le_of_lt_succ hfl
            have hev'' := evalCFExpr_mono P.prog.body (P.prog.body nxt.1) nxt.2 hle hev'
            have htw := ih fuel' (Nat.lt_succ_self _) nxt hev''
            have heqb := toBoolVal_eq_of_heq (isTailRec_body_ok P nxt.1).1 hret hw
            rwa [heqb] at htw

/-- Exact equivalence between `TailCFProg.evalTail` and `CFProg.eval` for halting executions. -/
theorem TailCFProg.computes_iff_evalTail (P : TailCFProg) (L : Word → Bool) :
    P.prog.Computes L ↔ ∀ w : Word, ∃ steps : Nat, P.evalTail w steps = some (L w) := by
  constructor
  · intro h w
    obtain ⟨fuel, hf⟩ := h w
    exact ⟨fuel, evalCFExpr_to_evalTailState P fuel ⟨⟨0, Nat.zero_lt_succ _⟩, .cons w .nil⟩ hf⟩
  · intro h w
    obtain ⟨steps, hs⟩ := h w
    exact ⟨steps * P.maxBodyDepth, P.evalTail_implies_eval hs⟩

/-! ## Section 4: Compiling `TailCFProg` into `InBM_L` (`tailCF_implies_inBM_L`) -/

private theorem evalLSStmt_mono (P : LSStmtProg) (x : Word) (W : Nat) :
    ∀ (f₁ : Nat) {f₂ : Nat} {s : LSStmt P.numRegs P.numProcs} {regs : Fin P.numRegs → Nat}
      {b : Bool},
      f₁ ≤ f₂ → evalLSStmt P x W f₁ s regs = some b → evalLSStmt P x W f₂ s regs = some b
  | 0, _, _, _, _, _, hev => by simp [evalLSStmt] at hev
  | f₁ + 1, f₂, .halt b₀, regs, b, hle, hev => by
      rcases f₂ with _ | f₂
      · omega
      · exact hev
  | f₁ + 1, f₂, .call fn, regs, b, hle, hev => by
      rcases f₂ with _ | f₂
      · omega
      · dsimp only [evalLSStmt] at hev ⊢
        exact evalLSStmt_mono P x W f₁ (by omega) hev
  | f₁ + 1, f₂, .seqOp op onT onF, regs, b, hle, hev => by
      rcases f₂ with _ | f₂
      · omega
      · dsimp only [evalLSStmt] at hev ⊢
        exact evalLSStmt_mono P x W f₁ (by omega) hev
  | f₁ + 1, f₂, .readBit r onT onF, regs, b, hle, hev => by
      rcases f₂ with _ | f₂
      · omega
      · dsimp only [evalLSStmt] at hev ⊢
        exact evalLSStmt_mono P x W f₁ (by omega) hev

private def maxArityCF (sig : CFSig) : Nat :=
  (List.finRange sig.length).foldl (fun m f => max m sig[f].1.length) 1

private theorem maxArityCF_pos (sig : CFSig) : 1 ≤ maxArityCF sig := by
  have hgen : ∀ (l : List (Fin sig.length)) (a : Nat),
      a ≤ l.foldl (fun m f => max m sig[f].1.length) a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons x tl ih =>
        intro a
        exact le_trans (le_max_left a _) (ih _)
  exact hgen _ 1

private theorem arity_le_maxArityCF (sig : CFSig) (f : Fin sig.length) :
    sig[f].1.length ≤ maxArityCF sig := by
  have hmem : ∀ (l : List (Fin sig.length)) (a : Nat),
      f ∈ l → sig[f].1.length ≤ l.foldl (fun m g => max m sig[g].1.length) a := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons x tl ih =>
        intro a hm
        simp only [List.mem_cons] at hm
        have hstep : ∀ (ys : List (Fin sig.length)) (b : Nat),
            b ≤ ys.foldl (fun m g => max m sig[g].1.length) b := by
          intro ys
          induction ys with
          | nil => intro b; exact le_rfl
          | cons y ys ihy => intro b; exact le_trans (le_max_left b _) (ihy _)
        rcases hm with rfl | htl
        · exact le_trans (le_max_right a _) (hstep tl _)
        · exact ih (max a sig[x].1.length) htl
  exact hmem (List.finRange sig.length) 1 (List.mem_finRange f)

private def cfValEnc (w : Word) : (τ : CFBaseTy) → τ.denote → Nat
  | .bool, b => if b then 1 else 0
  | .word, v => w.length - v.length

private theorem drop_eq_cons_cf_core {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length), xs.drop k = xs[k]'hk :: xs.drop (k + 1)
  | _ :: _, 0, _ => rfl
  | _ :: tl, k + 1, hk => drop_eq_cons_cf_core tl k (Nat.lt_of_succ_lt_succ hk)

private theorem cfValEnc_lt_pow {w : Word} {W : Nat} (hWpos : 0 < W) (hW : w.length < 2 ^ W) :
    ∀ (τ : CFBaseTy) (v : τ.denote), IsSuffixVal w τ v → cfValEnc w τ v < 2 ^ W
  | .bool, b, _ => by
      have h2 : 2 ≤ 2 ^ W := by
        calc (2 : Nat) = 2 ^ 1 := rfl
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hWpos
      cases b with
      | false => simp only [cfValEnc, ↓reduceIte, Bool.false_eq_true]; omega
      | true => simp only [cfValEnc, ↓reduceIte]; omega
  | .word, v, _ => by
      dsimp only [cfValEnc]
      omega

private theorem cfValEnc_isNil {w v : Word} (hsuf : IsSuffixOf w v) :
    decide (cfValEnc w .word v = w.length) = v.isEmpty := by
  rcases hsuf with ⟨j, hj, rfl⟩
  simp only [cfValEnc, List.length_drop]
  have hsub : w.length - (w.length - j) = j := by omega
  rw [hsub]
  by_cases hj_eq : j = w.length
  · subst hj_eq
    simp [List.drop_of_length_le le_rfl]
  · have hj_lt : j < w.length := by omega
    rw [drop_eq_cons_cf_core w j hj_lt]
    simp only [List.isEmpty_cons, hj_eq, decide_false]

private theorem cfValEnc_tail {w v : Word} (hsuf : IsSuffixOf w v) :
    cfValEnc w .word v.tail =
      if cfValEnc w .word v = w.length then w.length else cfValEnc w .word v + 1 := by
  rcases hsuf with ⟨j, hj, rfl⟩
  simp only [cfValEnc, List.length_drop]
  have hsub : w.length - (w.length - j) = j := by omega
  rw [hsub]
  by_cases hj_eq : j = w.length
  · subst hj_eq
    simp [List.drop_of_length_le le_rfl]
  · have hj_lt : j < w.length := by omega
    rw [drop_eq_cons_cf_core w j hj_lt]
    simp only [List.tail_cons, List.length_drop, hj_eq, ↓reduceIte]
    omega

private theorem cfValEnc_tail_lt {w v : Word} (hsuf : IsSuffixOf w v)
    (hne : cfValEnc w .word v ≠ w.length) : cfValEnc w .word v < w.length := by
  rcases hsuf with ⟨j, hj, rfl⟩
  simp only [cfValEnc, List.length_drop] at hne ⊢
  omega

private theorem cfValEnc_head {w v : Word} (hsuf : IsSuffixOf w v) :
    (if cfValEnc w .word v = w.length then false
     else decide (cfValEnc w .word v < w.length) && w[cfValEnc w .word v]?.getD false) =
      v.headD false := by
  rcases hsuf with ⟨j, hj, rfl⟩
  simp only [cfValEnc, List.length_drop]
  have hsub : w.length - (w.length - j) = j := by omega
  rw [hsub]
  by_cases hj_eq : j = w.length
  · subst hj_eq
    simp [List.drop_of_length_le le_rfl]
  · have hj_lt : j < w.length := by omega
    rw [drop_eq_cons_cf_core w j hj_lt]
    simp [hj_eq, hj_lt]

private theorem cfValEnc_head_eq {w v : Word} (hsuf : IsSuffixOf w v)
    (heq : cfValEnc w .word v = w.length) : v.headD false = false := by
  have hh := cfValEnc_head hsuf
  simp only [heq, ↓reduceIte] at hh
  exact hh.symm

private theorem cfValEnc_head_lt {w v : Word} (hsuf : IsSuffixOf w v)
    (hne : cfValEnc w .word v ≠ w.length) :
    ∃ hlt : cfValEnc w .word v < w.length, w[cfValEnc w .word v]'hlt = v.headD false := by
  have hlt : cfValEnc w .word v < w.length := cfValEnc_tail_lt hsuf hne
  refine ⟨hlt, ?_⟩
  have hh := cfValEnc_head hsuf
  simp only [hne, ↓reduceIte, hlt, decide_true, Bool.true_and,
    List.getElem?_eq_getElem hlt, Option.getD_some] at hh
  exact hh

private theorem cfValEnc_tail_eq {w v : Word} (hsuf : IsSuffixOf w v)
    (heq : cfValEnc w .word v = w.length) : cfValEnc w .word v.tail = w.length := by
  have htl := cfValEnc_tail hsuf
  simp only [heq, ↓reduceIte] at htl
  exact htl

private theorem cfValEnc_tail_succ {w v : Word} (hsuf : IsSuffixOf w v)
    (hne : cfValEnc w .word v ≠ w.length) :
    cfValEnc w .word v.tail = cfValEnc w .word v + 1 := by
  have htl := cfValEnc_tail hsuf
  simp only [hne, ↓reduceIte] at htl
  exact htl

private theorem cfValEnc_bool_nz (w : Word) (b : Bool) :
    decide (cfValEnc w .bool b ≠ 0) = b := by
  cases b <;> rfl

mutual
private theorem evalCallFreeCFExpr_suffix {sig : CFSig} {w : Word} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ),
      IsCallFreeCFExpr e = true → IsSuffixEnv w ρ → IsSuffixVal w τ (evalCallFreeCFExpr e ρ)
  | _, _, .nil, _, _, _ => by
      simp only [IsSuffixVal, evalCallFreeCFExpr]
      exact isSuffixOf_nil w
  | _, _, .boolLit _, _, _, _ => trivial
  | _, _, .var i, ρ, _, hρ => by
      simpa only [evalCallFreeCFExpr] using isSuffixEnv_get ρ i hρ
  | _, _, .hd _, _, _, _ => trivial
  | _, _, .tl e', ρ, hcf, hρ => by
      simp only [IsCallFreeCFExpr] at hcf
      simp only [IsSuffixVal, evalCallFreeCFExpr]
      exact isSuffixOf_tail (evalCallFreeCFExpr_suffix e' ρ hcf hρ)
  | _, _, .isNil _, _, _, _ => trivial
  | _, _, .ite c t f, ρ, hcf, hρ => by
      simp only [IsCallFreeCFExpr, Bool.and_eq_true] at hcf
      simp only [evalCallFreeCFExpr]
      cases evalCallFreeCFExpr c ρ with
      | true => exact evalCallFreeCFExpr_suffix t ρ hcf.1.2 hρ
      | false => exact evalCallFreeCFExpr_suffix f ρ hcf.2 hρ
  | _, _, .call _ _, _, hcf, _ => by simp [IsCallFreeCFExpr] at hcf

private theorem evalCallFreeCFArgs_suffix {sig : CFSig} {w : Word} :
    ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ),
      IsCallFreeCFArgs args = true → IsSuffixEnv w ρ → IsSuffixEnv w (evalCallFreeCFArgs args ρ)
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons e tl, ρ, hcf, hρ => by
      simp only [IsCallFreeCFArgs, Bool.and_eq_true] at hcf
      exact isSuffixEnv_cons_of (evalCallFreeCFExpr_suffix e ρ hcf.1 hρ)
        (evalCallFreeCFArgs_suffix tl ρ hcf.2 hρ)
end

private def compileCallFreeCF {sig : CFSig} {R F : Nat} (A : Nat)
    (hRA : 1 + 2 * A ≤ R) {Γ : List CFBaseTy} (hΓ : Γ.length ≤ A)
    {τ : CFBaseTy} (out : Fin R) (next : LSStmt R F) : CFExpr sig Γ τ → LSStmt R F
  | .nil => .seqOp (.copy ⟨0, by omega⟩ out) next next
  | .boolLit b => .seqOp (if b then .setOne out else .setZero out) next next
  | .var i => .seqOp (.copy ⟨1 + i.1, by omega⟩ out) next next
  | .hd e =>
      compileCallFreeCF A hRA hΓ out
        (.seqOp (.cmpEq out ⟨0, by omega⟩)
          (.seqOp (.setZero out) next next)
          (.readBit out (.seqOp (.setOne out) next next) (.seqOp (.setZero out) next next))) e
  | .tl e =>
      compileCallFreeCF A hRA hΓ out
        (.seqOp (.cmpEq out ⟨0, by omega⟩) next (.seqOp (.inc out) next next)) e
  | .isNil e =>
      compileCallFreeCF A hRA hΓ out
        (.seqOp (.cmpEq out ⟨0, by omega⟩)
          (.seqOp (.setOne out) next next) (.seqOp (.setZero out) next next)) e
  | .ite c t f =>
      compileCallFreeCF A hRA hΓ out
        (.seqOp (.cmpNz out)
          (compileCallFreeCF A hRA hΓ out next t)
          (compileCallFreeCF A hRA hΓ out next f)) c
  | .call _ _ => next

private def compileCallFreeArgsCF {sig : CFSig} {R F : Nat} (A : Nat)
    (hRA : 1 + 2 * A ≤ R) {Γ : List CFBaseTy} (hΓ : Γ.length ≤ A)
    (off : Nat) {Δ : List CFBaseTy} (hΔ : off + Δ.length ≤ A)
    (next : LSStmt R F) : CFArgs sig Γ Δ → LSStmt R F
  | .nil => next
  | .cons e tl =>
      compileCallFreeCF A hRA hΓ ⟨1 + A + off, by simp only [List.length_cons] at hΔ; omega⟩
        (compileCallFreeArgsCF A hRA hΓ (off + 1) (by simp only [List.length_cons] at hΔ; omega)
          next tl) e

private def copyStageRegsCF {R F : Nat} (A : Nat) (hRA : 1 + 2 * A ≤ R) :
    (k : Nat) → k ≤ A → LSStmt R F → LSStmt R F
  | 0, _, next => next
  | k + 1, hk, next =>
      copyStageRegsCF A hRA k (by omega)
        (.seqOp (.copy ⟨1 + A + k, by omega⟩ ⟨1 + k, by omega⟩) next next)

private def compileTailCFExpr {sig : CFSig} {R : Nat} (A : Nat) (hApos : 1 ≤ A)
    (hRA : 1 + 2 * A ≤ R) (hA : ∀ f : Fin sig.length, sig[f].1.length ≤ A)
    {Γ : List CFBaseTy} (hΓ : Γ.length ≤ A) {τ : CFBaseTy} :
    CFExpr sig Γ τ → LSStmt R sig.length
  | .nil => .halt false
  | .boolLit b => .halt b
  | .var i => .seqOp (.cmpNz ⟨1 + i.1, by omega⟩) (.halt true) (.halt false)
  | .hd e =>
      compileCallFreeCF A hRA hΓ ⟨1 + A, by omega⟩
        (.seqOp (.cmpEq ⟨1 + A, by omega⟩ ⟨0, by omega⟩)
          (.halt false) (.readBit ⟨1 + A, by omega⟩ (.halt true) (.halt false))) e
  | .tl _ => .halt false
  | .isNil e =>
      compileCallFreeCF A hRA hΓ ⟨1 + A, by omega⟩
        (.seqOp (.cmpEq ⟨1 + A, by omega⟩ ⟨0, by omega⟩) (.halt true) (.halt false)) e
  | .ite c t f =>
      compileCallFreeCF A hRA hΓ ⟨1 + A, by omega⟩
        (.seqOp (.cmpNz ⟨1 + A, by omega⟩)
          (compileTailCFExpr A hApos hRA hA hΓ t)
          (compileTailCFExpr A hApos hRA hA hΓ f)) c
  | .call f' args =>
      compileCallFreeArgsCF A hRA hΓ 0 (by simpa using hA f')
        (copyStageRegsCF A hRA sig[f'].1.length (hA f') (.call f')) args

private def tailCFToLSStmtProg (P : TailCFProg) : LSStmtProg :=
  let A := maxArityCF P.prog.sig
  let R := 1 + 2 * A
  { numRegs := R
    numRegs_pos := by omega
    numProcs := P.prog.sig.length
    numProcs_pos := by simp [CFProg.sig]
    bodies := fun f =>
      compileTailCFExpr A (maxArityCF_pos P.prog.sig) (le_refl R) (arity_le_maxArityCF P.prog.sig)
        (arity_le_maxArityCF P.prog.sig f) (P.prog.body f) }

private def CFRegsAgree {Γ : List CFBaseTy} (w : Word) (R : Nat) (hR : 1 + Γ.length ≤ R)
    (ρ : CFEnv Γ) (regs : Fin R → Nat) : Prop :=
  regs ⟨0, by omega⟩ = w.length ∧
    ∀ i : Fin Γ.length, regs ⟨1 + i.1, by omega⟩ = cfValEnc w Γ[i] (ρ.get i)

private theorem cfRegsAgree_set_above {Γ : List CFBaseTy} {w : Word} {R : Nat} {hR : 1 + Γ.length ≤ R}
    {ρ : CFEnv Γ} {regs : Fin R → Nat} (hag : CFRegsAgree w R hR ρ regs) (out : Fin R)
    (hout : 1 + Γ.length ≤ out.1) (v : Nat) :
    CFRegsAgree w R hR ρ (fun r => if r = out then v else regs r) := by
  refine ⟨?_, fun i => ?_⟩
  · have hne : (⟨0, by omega⟩ : Fin R) ≠ out := Fin.ne_of_val_ne (by dsimp; omega)
    simp [hne, hag.1]
  · have hne : (⟨1 + i.1, by omega⟩ : Fin R) ≠ out := Fin.ne_of_val_ne (by dsimp; omega)
    simp [hne, hag.2 i]

private theorem evalLSStmt_setReg_eq {P : LSStmtProg} {x : Word} {W fuel : Nat}
    {s : LSStmt P.numRegs P.numProcs} {r₁ r₂ : Fin P.numRegs → Nat} {b : Bool}
    (h : r₁ = r₂) (hev : evalLSStmt P x W fuel s r₂ = some b) :
    evalLSStmt P x W fuel s r₁ = some b := by
  subst h; exact hev

private theorem frameOp_denote_setZero {R : Nat} (W : Nat) (r : Fin R) (regs : Fin R → Nat) :
    FrameOp.denote W (.setZero r) regs = (true, fun i => if i = r then 0 else regs i) := rfl

private theorem frameOp_denote_setOne {R : Nat} (W : Nat) (r : Fin R) (regs : Fin R → Nat) :
    FrameOp.denote W (.setOne r) regs =
      (true, fun i => if i = r then (if W = 0 then 0 else 1) else regs i) := rfl

private theorem frameOp_denote_copy {R : Nat} (W : Nat) (src dst : Fin R) (regs : Fin R → Nat) :
    FrameOp.denote W (.copy src dst) regs = (true, fun i => if i = dst then regs src else regs i) :=
  rfl

private theorem frameOp_denote_inc {R : Nat} (W : Nat) (r : Fin R) (regs : Fin R → Nat) :
    FrameOp.denote W (.inc r) regs =
      (true, fun i => if i = r then (regs r + 1) % 2 ^ W else regs i) := rfl

private theorem frameOp_denote_cmpEq {R : Nat} (W : Nat) (r1 r2 : Fin R) (regs : Fin R → Nat) :
    FrameOp.denote W (.cmpEq r1 r2) regs = (decide (regs r1 = regs r2), regs) := rfl

private theorem frameOp_denote_cmpNz {R : Nat} (W : Nat) (r : Fin R) (regs : Fin R → Nat) :
    FrameOp.denote W (.cmpNz r) regs = (decide (regs r ≠ 0), regs) := rfl

private theorem evalLSStmt_seqOp_denote {P : LSStmtProg} {x : Word} {W fuel : Nat}
    {op : FrameOp P.numRegs} {onT onF : LSStmt P.numRegs P.numProcs}
    {regs : Fin P.numRegs → Nat} {flag : Bool} {regs' : Fin P.numRegs → Nat}
    (hden : op.denote W regs = (flag, regs')) :
    evalLSStmt P x W (fuel + 1) (.seqOp op onT onF) regs =
      evalLSStmt P x W fuel (if flag then onT else onF) regs' := by
  simp [evalLSStmt, hden]

private theorem compileCallFreeCF_step (P : LSStmtProg) {sig : CFSig} (w : Word)
    (W : Nat) (hW_pos : 0 < W) (hW_lt : w.length < 2 ^ W)
    (A : Nat) (hRA : 1 + 2 * A ≤ P.numRegs) (hPA : P.numProcs = sig.length) :
    ∀ {Γ : List CFBaseTy} (hΓ : Γ.length ≤ A) {τ : CFBaseTy} (e : CFExpr sig Γ τ)
      (out : Fin P.numRegs) (hout : 1 + A ≤ out.1)
      (next : LSStmt P.numRegs P.numProcs) (ρ : CFEnv Γ) (regs : Fin P.numRegs → Nat)
      {fNext : Nat} {b : Bool},
      IsCallFreeCFExpr e = true → IsSuffixEnv w ρ →
      CFRegsAgree w P.numRegs (by omega) ρ regs → (∀ r, regs r < 2 ^ W) →
      evalLSStmt P w W fNext next
        (fun r => if r = out then cfValEnc w τ (evalCallFreeCFExpr e ρ) else regs r) = some b →
      ∃ f : Nat, evalLSStmt P w W f (compileCallFreeCF A hRA hΓ out next e) regs = some b
  | _, hΓ, _, .nil, out, hout, next, ρ, regs, fNext, b, _, _, hag, _, hnext => by
      refine ⟨fNext + 1, ?_⟩
      dsimp only [compileCallFreeCF]
      rw [evalLSStmt_seqOp_denote (frameOp_denote_copy W ⟨0, by omega⟩ out regs)]
      simp only [↓reduceIte]
      refine evalLSStmt_setReg_eq ?_ hnext
      funext r
      by_cases hr : r = out
      · subst hr; simp [hag.1, cfValEnc, evalCallFreeCFExpr]
      · simp [hr]
  | _, hΓ, _, .boolLit b₀, out, hout, next, ρ, regs, fNext, b, _, _, _, _, hnext => by
      refine ⟨fNext + 1, ?_⟩
      dsimp only [compileCallFreeCF]
      have hne0 : W ≠ 0 := by omega
      cases b₀ with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalLSStmt_seqOp_denote (frameOp_denote_setZero W out regs)]
          simp only [↓reduceIte]
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr; simp [cfValEnc, evalCallFreeCFExpr]
          · simp [hr]
      | true =>
          simp only [↓reduceIte]
          rw [evalLSStmt_seqOp_denote (frameOp_denote_setOne W out regs)]
          simp only [↓reduceIte]
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr; simp [hne0, cfValEnc, evalCallFreeCFExpr]
          · simp [hr]
  | _, hΓ, _, .var i, out, hout, next, ρ, regs, fNext, b, _, _, hag, _, hnext => by
      refine ⟨fNext + 1, ?_⟩
      dsimp only [compileCallFreeCF]
      rw [evalLSStmt_seqOp_denote (frameOp_denote_copy W ⟨1 + i.1, by omega⟩ out regs)]
      simp only [↓reduceIte]
      refine evalLSStmt_setReg_eq ?_ hnext
      funext r
      by_cases hr : r = out
      · subst hr; simp [hag.2 i, evalCallFreeCFExpr]
      · simp [hr]
  | Γ, hΓ, _, .hd e', out, hout, next, ρ, regs, fNext, b, hcf, hρ, hag, hregs, hnext => by
      simp only [IsCallFreeCFExpr] at hcf
      let v := evalCallFreeCFExpr e' ρ
      have hsuf : IsSuffixOf w v := evalCallFreeCFExpr_suffix e' ρ hcf hρ
      let regs1 : Fin P.numRegs → Nat := fun r => if r = out then cfValEnc w .word v else regs r
      have h0_ne : (⟨0, by omega⟩ : Fin P.numRegs) ≠ out := Fin.ne_of_val_ne (by dsimp; omega)
      have hr0 : regs1 ⟨0, by omega⟩ = w.length := by simp [regs1, h0_ne, hag.1]
      have hro : regs1 out = cfValEnc w .word v := by simp [regs1]
      have hstep_branch : ∃ fB, evalLSStmt P w W fB
          (.seqOp (.cmpEq out ⟨0, by omega⟩)
            (.seqOp (.setZero out) next next)
            (.readBit out (.seqOp (.setOne out) next next) (.seqOp (.setZero out) next next)))
          regs1 = some b := by
        refine ⟨fNext + 3, ?_⟩
        by_cases hjw : cfValEnc w .word v = w.length
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by omega⟩) regs1 = (true, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [↓reduceIte]
          apply evalLSStmt_mono P w W (fNext + 1) (by omega)
          rw [evalLSStmt_seqOp_denote (frameOp_denote_setZero W out regs1)]
          simp only [↓reduceIte]
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr
            have hh : (evalCallFreeCFExpr e' ρ).headD false = false := cfValEnc_head_eq hsuf hjw
            simp only [evalCallFreeCFExpr, hh, cfValEnc, Bool.false_eq_true, ↓reduceIte]
          · simp [hr, regs1]
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by omega⟩) regs1 = (false, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [Bool.false_eq_true, ↓reduceIte, evalLSStmt]
          obtain ⟨hj_w, hh⟩ := cfValEnc_head_lt hsuf hjw
          rw [hro]
          simp only [hj_w, decide_true, Bool.true_and, List.getElem?_eq_getElem hj_w,
            Option.getD_some, hh]
          cases hvd : (evalCallFreeCFExpr e' ρ).headD false
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [evalLSStmt_seqOp_denote (frameOp_denote_setZero W out regs1)]
            simp only [↓reduceIte]
            refine evalLSStmt_setReg_eq ?_ hnext
            funext r
            by_cases hr : r = out
            · subst hr; simp only [cfValEnc, evalCallFreeCFExpr, hvd, Bool.false_eq_true, ↓reduceIte]
            · simp [hr, regs1]
          · simp only [↓reduceIte]
            have hW0 : W ≠ 0 := by omega
            rw [evalLSStmt_seqOp_denote (frameOp_denote_setOne W out regs1)]
            simp only [↓reduceIte]
            refine evalLSStmt_setReg_eq ?_ hnext
            funext r
            by_cases hr : r = out
            · subst hr; simp only [hW0, cfValEnc, evalCallFreeCFExpr, hvd, ↓reduceIte]
            · simp [hr, regs1]
      rcases hstep_branch with ⟨fB, hfB⟩
      exact compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ e' out hout _ ρ regs hcf hρ
        hag hregs hfB
  | Γ, hΓ, _, .tl e', out, hout, next, ρ, regs, fNext, b, hcf, hρ, hag, hregs, hnext => by
      simp only [IsCallFreeCFExpr] at hcf
      let v := evalCallFreeCFExpr e' ρ
      have hsuf : IsSuffixOf w v := evalCallFreeCFExpr_suffix e' ρ hcf hρ
      let regs1 : Fin P.numRegs → Nat := fun r => if r = out then cfValEnc w .word v else regs r
      have h0_ne : (⟨0, by omega⟩ : Fin P.numRegs) ≠ out := Fin.ne_of_val_ne (by dsimp; omega)
      have hr0 : regs1 ⟨0, by omega⟩ = w.length := by simp [regs1, h0_ne, hag.1]
      have hro : regs1 out = cfValEnc w .word v := by simp [regs1]
      have hstep_branch : ∃ fB, evalLSStmt P w W fB
          (.seqOp (.cmpEq out ⟨0, by omega⟩) next (.seqOp (.inc out) next next)) regs1 = some b := by
        refine ⟨fNext + 2, ?_⟩
        by_cases hjw : cfValEnc w .word v = w.length
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by omega⟩) regs1 = (true, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [↓reduceIte]
          apply evalLSStmt_mono P w W fNext (Nat.le_succ fNext)
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr
            have htl : cfValEnc w .word (evalCallFreeCFExpr e' ρ).tail = w.length :=
              cfValEnc_tail_eq hsuf hjw
            simp only [evalCallFreeCFExpr, htl, hro, hjw, ↓reduceIte]
          · simp [hr, regs1]
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by omega⟩) regs1 = (false, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalLSStmt_seqOp_denote (frameOp_denote_inc W out regs1)]
          simp only [↓reduceIte]
          have hj_lt : cfValEnc w .word v < w.length := cfValEnc_tail_lt hsuf hjw
          have hj1_lt : cfValEnc w .word v + 1 < 2 ^ W := by omega
          have hmod : (cfValEnc w .word v + 1) % 2 ^ W = cfValEnc w .word v + 1 :=
            Nat.mod_eq_of_lt hj1_lt
          have htl := cfValEnc_tail_succ hsuf hjw
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr; simp [hro, hmod, htl, evalCallFreeCFExpr, v]
          · simp [hr, regs1]
      rcases hstep_branch with ⟨fB, hfB⟩
      exact compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ e' out hout _ ρ regs hcf hρ
        hag hregs hfB
  | Γ, hΓ, _, .isNil e', out, hout, next, ρ, regs, fNext, b, hcf, hρ, hag, hregs, hnext => by
      simp only [IsCallFreeCFExpr] at hcf
      have hsuf := evalCallFreeCFExpr_suffix e' ρ hcf hρ
      let v := evalCallFreeCFExpr e' ρ
      let j := cfValEnc w .word v
      let regs1 : Fin P.numRegs → Nat := fun r => if r = out then j else regs r
      have h0_ne : (⟨0, by omega⟩ : Fin P.numRegs) ≠ out := Fin.ne_of_val_ne (by dsimp; omega)
      have hW0 : W ≠ 0 := by omega
      have hr0 : regs1 ⟨0, by omega⟩ = w.length := by simp [regs1, h0_ne, hag.1]
      have hro : regs1 out = j := by simp [regs1]
      have hstep_branch : ∃ fB, evalLSStmt P w W fB
          (.seqOp (.cmpEq out ⟨0, by omega⟩)
            (.seqOp (.setOne out) next next) (.seqOp (.setZero out) next next)) regs1 = some b := by
        refine ⟨fNext + 2, ?_⟩
        have hisn := cfValEnc_isNil hsuf
        by_cases hjw : cfValEnc w .word v = w.length
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by omega⟩) regs1 = (true, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, j, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [↓reduceIte]
          rw [evalLSStmt_seqOp_denote (frameOp_denote_setOne W out regs1)]
          simp only [↓reduceIte]
          have hve : (evalCallFreeCFExpr e' ρ).isEmpty = true := by
            rw [← hisn]; exact decide_eq_true hjw
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr; simp only [hW0, cfValEnc, evalCallFreeCFExpr, hve, ↓reduceIte]
          · simp [hr, regs1]
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by omega⟩) regs1 = (false, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, j, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalLSStmt_seqOp_denote (frameOp_denote_setZero W out regs1)]
          simp only [↓reduceIte]
          have hve : (evalCallFreeCFExpr e' ρ).isEmpty = false := by
            rw [← hisn]; exact decide_eq_false hjw
          refine evalLSStmt_setReg_eq ?_ hnext
          funext r
          by_cases hr : r = out
          · subst hr; simp only [cfValEnc, evalCallFreeCFExpr, hve, Bool.false_eq_true, ↓reduceIte]
          · simp [hr, regs1]
      rcases hstep_branch with ⟨fB, hfB⟩
      exact compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ e' out hout _ ρ regs hcf hρ
        hag hregs hfB
  | Γ, hΓ, _, .ite c t f, out, hout, next, ρ, regs, fNext, b, hcf, hρ, hag, hregs, hnext => by
      simp only [IsCallFreeCFExpr, Bool.and_eq_true] at hcf
      let bc := evalCallFreeCFExpr c ρ
      let regs1 : Fin P.numRegs → Nat := fun r => if r = out then cfValEnc w .bool bc else regs r
      have hag1 : CFRegsAgree w P.numRegs (by omega) ρ regs1 :=
        cfRegsAgree_set_above hag out (by omega) _
      have hregs1_lt : ∀ r, regs1 r < 2 ^ W := fun r => by
        dsimp only [regs1]
        split_ifs
        · exact cfValEnc_lt_pow hW_pos hW_lt .bool bc trivial
        · exact hregs r
      have hbranch : ∃ fB, evalLSStmt P w W fB
          (.seqOp (.cmpNz out)
            (compileCallFreeCF A hRA hΓ out next t)
            (compileCallFreeCF A hRA hΓ out next f)) regs1 = some b := by
        cases hbc : bc
        · have hnext' : evalLSStmt P w W fNext next
              (fun r => if r = out then cfValEnc w _ (evalCallFreeCFExpr f ρ) else regs1 r) =
              some b := by
            refine evalLSStmt_setReg_eq ?_ hnext
            funext r
            by_cases hr : r = out
            · subst hr; simp [evalCallFreeCFExpr, bc, hbc]
            · simp [hr, regs1]
          obtain ⟨fF, hfF⟩ := compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ f out hout
            next ρ regs1 hcf.2 hρ hag1 hregs1_lt hnext'
          refine ⟨fF + 1, ?_⟩
          have hcmp : FrameOp.denote W (.cmpNz out) regs1 = (false, regs1) := by
            simp [frameOp_denote_cmpNz, regs1, bc, hbc, cfValEnc]
          rw [evalLSStmt_seqOp_denote hcmp]
          simpa using hfF
        · have hnext' : evalLSStmt P w W fNext next
              (fun r => if r = out then cfValEnc w _ (evalCallFreeCFExpr t ρ) else regs1 r) =
              some b := by
            refine evalLSStmt_setReg_eq ?_ hnext
            funext r
            by_cases hr : r = out
            · subst hr; simp [evalCallFreeCFExpr, bc, hbc]
            · simp [hr, regs1]
          obtain ⟨fT, hfT⟩ := compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ t out hout
            next ρ regs1 hcf.1.2 hρ hag1 hregs1_lt hnext'
          refine ⟨fT + 1, ?_⟩
          have hcmp : FrameOp.denote W (.cmpNz out) regs1 = (true, regs1) := by
            simp [frameOp_denote_cmpNz, regs1, bc, hbc, cfValEnc]
          rw [evalLSStmt_seqOp_denote hcmp]
          simpa using hfT
      rcases hbranch with ⟨fB, hfB⟩
      exact compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ c out hout _ ρ regs hcf.1.1 hρ
        hag hregs hfB
  | _, _, _, .call _ _, _, _, _, _, _, _, _, hcf, _, _, _, _ => by simp [IsCallFreeCFExpr] at hcf

private def stageArgsRegs {sig : CFSig} {Γ : List CFBaseTy} (w : Word) (R : Nat)
    (A off : Nat) {Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ)
    (regs : Fin R → Nat) : Fin R → Nat :=
  fun r =>
    if h : 1 + A + off ≤ r.1 ∧ r.1 < 1 + A + off + Δ.length then
      let j : Fin Δ.length := ⟨r.1 - (1 + A + off), by omega⟩
      cfValEnc w (Δ.get j) ((evalCallFreeCFArgs args ρ).get j)
    else regs r

private theorem cfValEnc_cons_zero (w : Word) {τ : CFBaseTy} {Δ : List CFBaseTy}
    (x : τ.denote) (ρ : CFEnv Δ) {k : Nat} (hk : k < (τ :: Δ).length) (h0 : k = 0) :
    cfValEnc w ((τ :: Δ).get ⟨k, hk⟩) ((CFEnv.cons x ρ).get ⟨k, hk⟩) = cfValEnc w τ x := by
  subst h0; rfl

private theorem cfValEnc_cons_succ (w : Word) {τ : CFBaseTy} {Δ : List CFBaseTy}
    (x : τ.denote) (ρ : CFEnv Δ) {k j : Nat}
    (hk : k < (τ :: Δ).length) (hj : j < Δ.length) (hkj : k = j + 1) :
    cfValEnc w ((τ :: Δ).get ⟨k, hk⟩) ((CFEnv.cons x ρ).get ⟨k, hk⟩) =
      cfValEnc w (Δ.get ⟨j, hj⟩) (ρ.get ⟨j, hj⟩) := by
  subst hkj; rfl

private theorem stageArgsRegs_cons {sig : CFSig} {Γ : List CFBaseTy} (w : Word) (R A off : Nat)
    (hR : 1 + A + off < R) {τ : CFBaseTy} {Δ : List CFBaseTy}
    (e : CFExpr sig Γ τ) (tl : CFArgs sig Γ Δ) (ρ : CFEnv Γ) (regs : Fin R → Nat) :
    stageArgsRegs w R A (off + 1) tl ρ
      (fun r => if r = ⟨1 + A + off, hR⟩ then cfValEnc w τ (evalCallFreeCFExpr e ρ) else regs r) =
      stageArgsRegs w R A off (.cons e tl) ρ regs := by
  funext r
  dsimp only [stageArgsRegs]
  by_cases heq : r = ⟨1 + A + off, hR⟩
  · subst heq
    have hnot :
        ¬ (1 + A + (off + 1) ≤ 1 + A + off ∧ 1 + A + off < 1 + A + (off + 1) + Δ.length) := by
      omega
    have hin :
        1 + A + off ≤ 1 + A + off ∧ 1 + A + off < 1 + A + off + (τ :: Δ).length := by
      simp only [List.length_cons]; omega
    simp only [hnot, hin, ↓reduceDIte, ↓reduceIte, evalCallFreeCFArgs]
    exact (cfValEnc_cons_zero w (evalCallFreeCFExpr e ρ) (evalCallFreeCFArgs tl ρ)
      _ (by omega)).symm
  · have hne : r.1 ≠ 1 + A + off := fun h => heq (Fin.ext h)
    simp only [heq, ↓reduceIte]
    split_ifs with h2 h1 h1b
    · simp only [evalCallFreeCFArgs]
      exact (cfValEnc_cons_succ w (evalCallFreeCFExpr e ρ) (evalCallFreeCFArgs tl ρ)
        _ _ (by omega)).symm
    · exfalso; simp only [List.length_cons] at h1; omega
    · exfalso; simp only [List.length_cons] at h1b; omega
    · rfl

private theorem cfValEnc_list_get_eq (w : Word) :
    ∀ (Δ : List CFBaseTy) (i : Fin Δ.length) (v : Δ[i].denote),
      cfValEnc w (Δ.get i) v = cfValEnc w Δ[i] v
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: tl, ⟨k + 1, hk⟩, v => cfValEnc_list_get_eq w tl ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v

private theorem isSuffixVal_list_get (w : Word) :
    ∀ (Δ : List CFBaseTy) (i : Fin Δ.length) (v : Δ[i].denote),
      IsSuffixVal w Δ[i] v → IsSuffixVal w (Δ.get i) v
  | _ :: _, ⟨0, _⟩, _, h => h
  | _ :: tl, ⟨k + 1, hk⟩, v, h => isSuffixVal_list_get w tl ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v h

private theorem stageArgsRegs_lt {sig : CFSig} {Γ : List CFBaseTy} (w : Word) (W : Nat)
    (hW_pos : 0 < W) (hW_lt : w.length < 2 ^ W) (R A off : Nat) {Δ : List CFBaseTy}
    (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ) (regs : Fin R → Nat)
    (hcf : IsCallFreeCFArgs args = true) (hρ : IsSuffixEnv w ρ) (hregs : ∀ r, regs r < 2 ^ W) :
    ∀ r, stageArgsRegs w R A off args ρ regs r < 2 ^ W := by
  intro r
  dsimp only [stageArgsRegs]
  split_ifs with h
  · have hsuf := evalCallFreeCFArgs_suffix args ρ hcf hρ
    exact cfValEnc_lt_pow hW_pos hW_lt _ _
      (isSuffixVal_list_get w Δ ⟨r.1 - (1 + A + off), by omega⟩ _
        (isSuffixEnv_get (evalCallFreeCFArgs args ρ) ⟨r.1 - (1 + A + off), by omega⟩ hsuf))
  · exact hregs r

private theorem compileCallFreeArgsCF_step (P : LSStmtProg) {sig : CFSig} (w : Word)
    (W : Nat) (hW_pos : 0 < W) (hW_lt : w.length < 2 ^ W)
    (A : Nat) (hRA : 1 + 2 * A ≤ P.numRegs) (hPA : P.numProcs = sig.length) :
    ∀ {Γ : List CFBaseTy} (hΓ : Γ.length ≤ A) (off : Nat) {Δ : List CFBaseTy}
      (hΔ : off + Δ.length ≤ A) (args : CFArgs sig Γ Δ)
      (next : LSStmt P.numRegs P.numProcs) (ρ : CFEnv Γ) (regs : Fin P.numRegs → Nat)
      {fNext : Nat} {b : Bool},
      IsCallFreeCFArgs args = true → IsSuffixEnv w ρ →
      CFRegsAgree w P.numRegs (by omega) ρ regs → (∀ r, regs r < 2 ^ W) →
      evalLSStmt P w W fNext next (stageArgsRegs w P.numRegs A off args ρ regs) = some b →
      ∃ f : Nat, evalLSStmt P w W f (compileCallFreeArgsCF A hRA hΓ off hΔ next args) regs = some b
  | _, hΓ, off, _, _, .nil, next, ρ, regs, fNext, b, _, _, _, _, hnext => by
      refine ⟨fNext, ?_⟩
      dsimp only [compileCallFreeArgsCF]
      refine evalLSStmt_setReg_eq ?_ hnext
      funext r
      have hnot : ¬ (1 + A + off ≤ r.1 ∧ r.1 < 1 + A + off + ([] : List CFBaseTy).length) := by
        simp only [List.length_nil]; omega
      simp [stageArgsRegs]
  | Γ, hΓ, off, _, hΔ, .cons e tl, next, ρ, regs, fNext, b, hcf, hρ, hag, hregs, hnext => by
      simp only [IsCallFreeCFArgs, Bool.and_eq_true] at hcf
      have hltR : 1 + A + off < P.numRegs := by simp only [List.length_cons] at hΔ; omega
      let regs1 : Fin P.numRegs → Nat :=
        fun r => if r = ⟨1 + A + off, hltR⟩ then cfValEnc w _ (evalCallFreeCFExpr e ρ) else regs r
      have hag1 : CFRegsAgree w P.numRegs (by omega) ρ regs1 :=
        cfRegsAgree_set_above hag ⟨1 + A + off, hltR⟩ (by dsimp; omega) _
      have hsuf_e := evalCallFreeCFExpr_suffix e ρ hcf.1 hρ
      have hregs1_lt : ∀ r, regs1 r < 2 ^ W := fun r => by
        dsimp only [regs1]
        split_ifs
        · exact cfValEnc_lt_pow hW_pos hW_lt _ _ hsuf_e
        · exact hregs r
      have hnext1 : evalLSStmt P w W fNext next
          (stageArgsRegs w P.numRegs A (off + 1) tl ρ regs1) = some b := by
        refine evalLSStmt_setReg_eq ?_ hnext
        exact stageArgsRegs_cons w P.numRegs A off hltR e tl ρ regs
      obtain ⟨fTl, hfTl⟩ := compileCallFreeArgsCF_step P w W hW_pos hW_lt A hRA hPA hΓ (off + 1)
        (by simp only [List.length_cons] at hΔ; omega) tl next ρ regs1 hcf.2 hρ hag1 hregs1_lt hnext1
      exact compileCallFreeCF_step P w W hW_pos hW_lt A hRA hPA hΓ e ⟨1 + A + off, hltR⟩
        (by dsimp; omega) _ ρ regs hcf.1 hρ hag hregs hfTl

private def copyRegsTarget (R A k : Nat) (hRA : 1 + A + k ≤ R) (regs : Fin R → Nat) :
    Fin R → Nat :=
  fun r =>
    if h : 1 ≤ r.1 ∧ r.1 < 1 + k then regs ⟨r.1 + A, by omega⟩ else regs r

private theorem copyStageRegsCF_step (P : LSStmtProg) (w : Word) (W : Nat) (A : Nat)
    (hRA : 1 + 2 * A ≤ P.numRegs) :
    ∀ (k : Nat) (hk : k ≤ A) (next : LSStmt P.numRegs P.numProcs)
      (regs : Fin P.numRegs → Nat) {fNext : Nat} {b : Bool},
      evalLSStmt P w W fNext next (copyRegsTarget P.numRegs A k (by omega) regs) = some b →
      ∃ f : Nat, evalLSStmt P w W f (copyStageRegsCF A hRA k hk next) regs = some b
  | 0, hk, next, regs, fNext, b, hnext => by
      refine ⟨fNext, ?_⟩
      dsimp only [copyStageRegsCF]
      refine evalLSStmt_setReg_eq ?_ hnext
      funext r
      simp [copyRegsTarget]
      omega
  | k + 1, hk, next, regs, fNext, b, hnext => by
      dsimp only [copyStageRegsCF]
      let regs1 := copyRegsTarget P.numRegs A k (by omega) regs
      have hstep : evalLSStmt P w W (fNext + 1)
          (.seqOp (.copy ⟨1 + A + k, by omega⟩ ⟨1 + k, by omega⟩) next next) regs1 = some b := by
        rw [evalLSStmt_seqOp_denote (frameOp_denote_copy W ⟨1 + A + k, by omega⟩ ⟨1 + k, by omega⟩ regs1)]
        simp only [↓reduceIte]
        refine evalLSStmt_setReg_eq ?_ hnext
        funext r
        have hsrc : regs1 ⟨1 + A + k, by omega⟩ = regs ⟨1 + A + k, by omega⟩ := by
          simp only [regs1, copyRegsTarget]
          split_ifs with h
          · omega
          · rfl
        by_cases heq : r = ⟨1 + k, by omega⟩
        · subst heq
          simp only [↓reduceIte, hsrc, copyRegsTarget]
          split_ifs with h
          · congr 1; apply Fin.ext; dsimp; omega
          · exfalso; omega
        · have hne : r.1 ≠ 1 + k := fun h => heq (Fin.ext h)
          dsimp only [regs1, copyRegsTarget]
          simp only [heq, ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; omega)
      exact copyStageRegsCF_step P w W A hRA k (by omega) _ regs hstep

private theorem stage_and_copy_agree {sig : CFSig} {Γ Δ : List CFBaseTy} (w : Word)
    (R A : Nat) (hA : Δ.length ≤ A) (hRA : 1 + 2 * A ≤ R)
    (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ) (regs : Fin R → Nat)
    (hr0 : regs ⟨0, by omega⟩ = w.length) :
    CFRegsAgree w R (by omega) (evalCallFreeCFArgs args ρ)
      (copyRegsTarget R A Δ.length (by omega) (stageArgsRegs w R A 0 args ρ regs)) := by
  refine ⟨?_, fun i => ?_⟩
  · dsimp only [copyRegsTarget, stageArgsRegs]
    split_ifs <;> try (exfalso; dsimp at *; omega)
    exact hr0
  · have hi := i.isLt
    dsimp only [copyRegsTarget, stageArgsRegs]
    simp only [Nat.add_zero]
    split_ifs <;> try (exfalso; omega)
    have hidx : (⟨1 + i.1 + A - (1 + A), by omega⟩ : Fin Δ.length) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact cfValEnc_list_get_eq w Δ i _

private theorem copyRegsTarget_lt {R A k W : Nat} (hRA : 1 + A + k ≤ R)
    (regs : Fin R → Nat) (hregs : ∀ r, regs r < 2 ^ W) :
    ∀ r, copyRegsTarget R A k hRA regs r < 2 ^ W := by
  intro r
  dsimp only [copyRegsTarget]
  split_ifs <;> exact hregs _

private theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rwa [Nat.log2_eq_log_two]

private theorem cfValEnc_bool_var (w : Word) :
    ∀ {τ : CFBaseTy}, τ = .bool → ∀ (v : τ.denote),
      decide (cfValEnc w τ v ≠ 0) = toBoolVal v
  | .bool, _, b => by cases b <;> rfl
  | .word, h, _ => by cases h

private theorem tailCFToLSStmtProg_arity_bound (P : TailCFProg) (f : Fin P.prog.sig.length) :
    1 + P.prog.sig[f].1.length ≤ (tailCFToLSStmtProg P).numRegs := by
  have har := arity_le_maxArityCF P.prog.sig f
  simp only [tailCFToLSStmtProg]
  omega

private theorem compileTailCFExpr_one_step (P : TailCFProg) (w : Word)
    (W : Nat) (hW_pos : 0 < W) (hW_lt : w.length < 2 ^ W) :
    ∀ {Γ : List CFBaseTy} (hΓ : Γ.length ≤ maxArityCF P.prog.sig)
      {τ : CFBaseTy} (e : CFExpr P.prog.sig Γ τ),
      τ = .bool →
      ∀ (ρ : CFEnv Γ) (regs : Fin (tailCFToLSStmtProg P).numRegs → Nat) {b : Bool},
        IsTailRecCFExpr e = true → IsSuffixEnv w ρ →
        CFRegsAgree w (tailCFToLSStmtProg P).numRegs (by
          simp only [tailCFToLSStmtProg]; omega) ρ regs →
        (∀ r, regs r < 2 ^ W) →
        (match stepTailCFExpr e ρ with
         | .inl v => toBoolVal v = b
         | .inr ⟨f', ρ'⟩ =>
             ∀ regs' : Fin (tailCFToLSStmtProg P).numRegs → Nat,
               CFRegsAgree w (tailCFToLSStmtProg P).numRegs
                 (tailCFToLSStmtProg_arity_bound P f') ρ' regs' →
               (∀ r, regs' r < 2 ^ W) →
               ∃ fuel', evalLSStmt (tailCFToLSStmtProg P) w W fuel'
                 ((tailCFToLSStmtProg P).bodies f') regs' = some b) →
        ∃ fuel, evalLSStmt (tailCFToLSStmtProg P) w W fuel
          (compileTailCFExpr (maxArityCF P.prog.sig) (maxArityCF_pos P.prog.sig)
            (le_refl (tailCFToLSStmtProg P).numRegs) (arity_le_maxArityCF P.prog.sig) hΓ e) regs = some b
  | _, _, _, .nil => fun hτ => by cases hτ
  | _, _, _, .tl _ => fun hτ => by cases hτ
  | _, _, _, .boolLit b₀ => fun _ _ _ b _ _ _ _ hcont => by
      simp only [stepTailCFExpr, toBoolVal] at hcont
      subst hcont
      exact ⟨1, rfl⟩
  | Γ, hΓ, _, .var i => fun hτ ρ regs b _ _ hag _ hcont => by
      simp only [stepTailCFExpr] at hcont
      have hreg := hag.2 i
      have hnz : decide (regs ⟨1 + i.1, by simp only [tailCFToLSStmtProg]; omega⟩ ≠ 0) = b := by
        rw [hreg, ← hcont]
        exact cfValEnc_bool_var w hτ (ρ.get i)
      refine ⟨1 + 1, ?_⟩
      simp only [compileTailCFExpr, evalLSStmt, frameOp_denote_cmpNz, hnz]
      cases b <;> rfl
  | Γ, hΓ, _, .hd e' => fun _ ρ regs b htr hρ hag hregs hcont => by
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr, toBoolVal] at hcont
      let Q := tailCFToLSStmtProg P
      let A := maxArityCF P.prog.sig
      have hApos : 1 ≤ A := maxArityCF_pos P.prog.sig
      let v := evalCallFreeCFExpr e' ρ
      have hsuf : IsSuffixOf w v := evalCallFreeCFExpr_suffix e' ρ htr hρ
      let out : Fin Q.numRegs := ⟨1 + A, by simp only [Q, tailCFToLSStmtProg]; omega⟩
      let regs1 : Fin Q.numRegs → Nat := fun r => if r = out then cfValEnc w .word v else regs r
      have h0_ne : (⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩ : Fin Q.numRegs) ≠ out :=
        Fin.ne_of_val_ne (by dsimp [out]; omega)
      have hr0 : regs1 ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩ = w.length := by
        simp [regs1, h0_ne, hag.1]
      have hro : regs1 out = cfValEnc w .word v := by simp [regs1]
      have hstep : ∃ fB, evalLSStmt Q w W fB
          (.seqOp (.cmpEq out ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩)
            (.halt false) (.readBit out (.halt true) (.halt false))) regs1 = some b := by
        refine ⟨3, ?_⟩
        by_cases hjw : cfValEnc w .word v = w.length
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩) regs1 =
              (true, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          have hh : v.headD false = false := cfValEnc_head_eq hsuf hjw
          simp only [↓reduceIte, evalLSStmt, Option.some.injEq]
          exact hh.symm.trans hcont
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩) regs1 =
              (false, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          simp only [Bool.false_eq_true, ↓reduceIte, evalLSStmt]
          obtain ⟨hj_w, hh⟩ := cfValEnc_head_lt hsuf hjw
          rw [hro]
          simp only [hj_w, decide_true, Bool.true_and, List.getElem?_eq_getElem hj_w,
            Option.getD_some, hh]
          dsimp only [v] at *
          rw [hcont]
          cases b <;> rfl
      rcases hstep with ⟨fB, hfB⟩
      exact compileCallFreeCF_step Q w W hW_pos hW_lt A (le_refl Q.numRegs) rfl hΓ e' out
        (by dsimp [out]; omega) _ ρ regs htr hρ hag hregs hfB
  | Γ, hΓ, _, .isNil e' => fun _ ρ regs b htr hρ hag hregs hcont => by
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr, toBoolVal] at hcont
      let Q := tailCFToLSStmtProg P
      let A := maxArityCF P.prog.sig
      have hApos : 1 ≤ A := maxArityCF_pos P.prog.sig
      let v := evalCallFreeCFExpr e' ρ
      have hsuf : IsSuffixOf w v := evalCallFreeCFExpr_suffix e' ρ htr hρ
      let out : Fin Q.numRegs := ⟨1 + A, by simp only [Q, tailCFToLSStmtProg]; omega⟩
      let regs1 : Fin Q.numRegs → Nat := fun r => if r = out then cfValEnc w .word v else regs r
      have h0_ne : (⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩ : Fin Q.numRegs) ≠ out :=
        Fin.ne_of_val_ne (by dsimp [out]; omega)
      have hr0 : regs1 ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩ = w.length := by
        simp [regs1, h0_ne, hag.1]
      have hro : regs1 out = cfValEnc w .word v := by simp [regs1]
      have hisn := cfValEnc_isNil hsuf
      have hstep : ∃ fB, evalLSStmt Q w W fB
          (.seqOp (.cmpEq out ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩)
            (.halt true) (.halt false)) regs1 = some b := by
        refine ⟨2, ?_⟩
        by_cases hjw : cfValEnc w .word v = w.length
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩) regs1 =
              (true, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          have hve : v.isEmpty = true := by rw [← hisn]; exact decide_eq_true hjw
          simp only [↓reduceIte, evalLSStmt, Option.some.injEq]
          exact hve.symm.trans hcont
        · have hcmp : FrameOp.denote W (.cmpEq out ⟨0, by simp only [Q, tailCFToLSStmtProg]; omega⟩) regs1 =
              (false, regs1) := by
            simp [frameOp_denote_cmpEq, hro, hr0, hjw]
          rw [evalLSStmt_seqOp_denote hcmp]
          have hve : v.isEmpty = false := by rw [← hisn]; exact decide_eq_false hjw
          simp only [Bool.false_eq_true, ↓reduceIte, evalLSStmt, Option.some.injEq]
          exact hve.symm.trans hcont
      rcases hstep with ⟨fB, hfB⟩
      exact compileCallFreeCF_step Q w W hW_pos hW_lt A (le_refl Q.numRegs) rfl hΓ e' out
        (by dsimp [out]; omega) _ ρ regs htr hρ hag hregs hfB
  | Γ, hΓ, _, .ite c t f => fun hτ ρ regs b htr hρ hag hregs hcont => by
      simp only [IsTailRecCFExpr, Bool.and_eq_true] at htr
      let Q := tailCFToLSStmtProg P
      let A := maxArityCF P.prog.sig
      have hApos : 1 ≤ A := maxArityCF_pos P.prog.sig
      let out : Fin Q.numRegs := ⟨1 + A, by simp only [Q, tailCFToLSStmtProg]; omega⟩
      let bc := evalCallFreeCFExpr c ρ
      let regs1 : Fin Q.numRegs → Nat := fun r => if r = out then cfValEnc w .bool bc else regs r
      have hag1 : CFRegsAgree w Q.numRegs (by simp only [Q, tailCFToLSStmtProg]; omega) ρ regs1 :=
        cfRegsAgree_set_above hag out (by dsimp [out]; omega) _
      have hregs1_lt : ∀ r, regs1 r < 2 ^ W := fun r => by
        dsimp only [regs1]
        split_ifs
        · exact cfValEnc_lt_pow hW_pos hW_lt .bool bc trivial
        · exact hregs r
      have hbranch : ∃ fB, evalLSStmt Q w W fB
          (.seqOp (.cmpNz out)
            (compileTailCFExpr A (maxArityCF_pos P.prog.sig) (le_refl Q.numRegs)
              (arity_le_maxArityCF P.prog.sig) hΓ t)
            (compileTailCFExpr A (maxArityCF_pos P.prog.sig) (le_refl Q.numRegs)
              (arity_le_maxArityCF P.prog.sig) hΓ f)) regs1 = some b := by
        cases hbc : bc
        · have hcont_f : (match stepTailCFExpr f ρ with
            | .inl v => toBoolVal v = b
            | .inr ⟨f', ρ'⟩ =>
                ∀ regs' : Fin (tailCFToLSStmtProg P).numRegs → Nat,
                  CFRegsAgree w (tailCFToLSStmtProg P).numRegs
                    (tailCFToLSStmtProg_arity_bound P f') ρ' regs' →
                  (∀ r, regs' r < 2 ^ W) →
                  ∃ fuel', evalLSStmt (tailCFToLSStmtProg P) w W fuel'
                    ((tailCFToLSStmtProg P).bodies f') regs' = some b) := by
            simpa [stepTailCFExpr, bc, hbc] using hcont
          obtain ⟨fF, hfF⟩ := compileTailCFExpr_one_step P w W hW_pos hW_lt hΓ f hτ ρ regs1
            htr.2 hρ hag1 hregs1_lt hcont_f
          refine ⟨fF + 1, ?_⟩
          have hcmp : FrameOp.denote W (.cmpNz out) regs1 = (false, regs1) := by
            simp [frameOp_denote_cmpNz, regs1, bc, hbc, cfValEnc]
          simp only [evalLSStmt, hcmp, Bool.false_eq_true, ↓reduceIte]
          simpa using hfF
        · have hcont_t : (match stepTailCFExpr t ρ with
            | .inl v => toBoolVal v = b
            | .inr ⟨f', ρ'⟩ =>
                ∀ regs' : Fin (tailCFToLSStmtProg P).numRegs → Nat,
                  CFRegsAgree w (tailCFToLSStmtProg P).numRegs
                    (tailCFToLSStmtProg_arity_bound P f') ρ' regs' →
                  (∀ r, regs' r < 2 ^ W) →
                  ∃ fuel', evalLSStmt (tailCFToLSStmtProg P) w W fuel'
                    ((tailCFToLSStmtProg P).bodies f') regs' = some b) := by
            simpa [stepTailCFExpr, bc, hbc] using hcont
          obtain ⟨fT, hfT⟩ := compileTailCFExpr_one_step P w W hW_pos hW_lt hΓ t hτ ρ regs1
            htr.1.2 hρ hag1 hregs1_lt hcont_t
          refine ⟨fT + 1, ?_⟩
          have hcmp : FrameOp.denote W (.cmpNz out) regs1 = (true, regs1) := by
            simp [frameOp_denote_cmpNz, regs1, bc, hbc, cfValEnc]
          simp only [evalLSStmt, hcmp, ↓reduceIte]
          simpa using hfT
      rcases hbranch with ⟨fB, hfB⟩
      exact compileCallFreeCF_step Q w W hW_pos hW_lt A (le_refl Q.numRegs) rfl hΓ c out
        (by dsimp [out]; omega) _ ρ regs htr.1.1 hρ hag hregs hfB
  | Γ, hΓ, _, .call f' args => fun _ ρ regs b htr hρ hag hregs hcont => by
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr] at hcont
      let Q := tailCFToLSStmtProg P
      let A := maxArityCF P.prog.sig
      let regs_staged := stageArgsRegs w Q.numRegs A 0 args ρ regs
      let regs_copied := copyRegsTarget Q.numRegs A P.prog.sig[f'].1.length
        (by simp only [Q, tailCFToLSStmtProg]; have := arity_le_maxArityCF P.prog.sig f'; omega)
        regs_staged
      have hag' : CFRegsAgree w Q.numRegs (tailCFToLSStmtProg_arity_bound P f')
          (evalCallFreeCFArgs args ρ) regs_copied :=
        stage_and_copy_agree w Q.numRegs A (arity_le_maxArityCF P.prog.sig f')
          (by dsimp only [Q, A, tailCFToLSStmtProg]; exact le_rfl) args ρ regs hag.1
      have hregs'_lt : ∀ r, regs_copied r < 2 ^ W :=
        copyRegsTarget_lt _ regs_staged (stageArgsRegs_lt w W hW_pos hW_lt Q.numRegs A 0 args ρ regs
          htr hρ hregs)
      obtain ⟨fuel', hfuel'⟩ := hcont regs_copied hag' hregs'_lt
      have hcall : evalLSStmt Q w W (fuel' + 1) (.call f') regs_copied = some b := hfuel'
      obtain ⟨fCopy, hfCopy⟩ := copyStageRegsCF_step Q w W A
        (by dsimp only [Q, A, tailCFToLSStmtProg]; exact le_rfl)
        P.prog.sig[f'].1.length (arity_le_maxArityCF P.prog.sig f') (.call f') regs_staged hcall
      exact compileCallFreeArgsCF_step Q w W hW_pos hW_lt A
        (by dsimp only [Q, A, tailCFToLSStmtProg]; exact le_rfl) rfl hΓ 0
        (by dsimp only [A]; simpa using arity_le_maxArityCF P.prog.sig f') args _ ρ regs
        htr hρ hag hregs hfCopy

private theorem stepTailCFExpr_suffix {sig : CFSig} {w : Word} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ),
      IsTailRecCFExpr e = true → IsSuffixEnv w ρ →
      match stepTailCFExpr e ρ with
      | .inl _ => True
      | .inr ⟨_, ρ'⟩ => IsSuffixEnv w ρ'
  | _, _, .nil, _, _, _ => by simp only [stepTailCFExpr]
  | _, _, .boolLit _, _, _, _ => by simp only [stepTailCFExpr]
  | _, _, .var _, _, _, _ => by simp only [stepTailCFExpr]
  | _, _, .hd _, _, _, _ => by simp only [stepTailCFExpr]
  | _, _, .tl _, _, _, _ => by simp only [stepTailCFExpr]
  | _, _, .isNil _, _, _, _ => by simp only [stepTailCFExpr]
  | _, _, .ite c t f, ρ, htr, hρ => by
      simp only [IsTailRecCFExpr, Bool.and_eq_true] at htr
      simp only [stepTailCFExpr]
      split_ifs
      · exact stepTailCFExpr_suffix t ρ htr.1.2 hρ
      · exact stepTailCFExpr_suffix f ρ htr.2 hρ
  | _, _, .call _ args, ρ, htr, hρ => by
      simp only [IsTailRecCFExpr] at htr
      simp only [stepTailCFExpr]
      exact evalCallFreeCFArgs_suffix args ρ htr hρ

private theorem evalTailState_to_lsStmt (P : TailCFProg) (w : Word)
    (W : Nat) (hW_pos : 0 < W) (hW_lt : w.length < 2 ^ W) :
    ∀ (steps : Nat) (f : Fin P.prog.sig.length) (ρ : CFEnv P.prog.sig[f].1) {b : Bool},
      evalTailState P steps ⟨f, ρ⟩ = some b →
      IsSuffixEnv w ρ →
      ∀ regs : Fin (tailCFToLSStmtProg P).numRegs → Nat,
        CFRegsAgree w (tailCFToLSStmtProg P).numRegs
          (tailCFToLSStmtProg_arity_bound P f) ρ regs →
        (∀ r, regs r < 2 ^ W) →
        ∃ fuel, evalLSStmt (tailCFToLSStmtProg P) w W fuel
          ((tailCFToLSStmtProg P).bodies f) regs = some b
  | 0, _, _, _, hev, _, _, _, _ => by simp [evalTailState] at hev
  | steps + 1, f, ρ, b, hev, hρ, regs, hag, hregs => by
      obtain ⟨hret, htr⟩ := isTailRec_body_ok P f
      dsimp only [evalTailState, stepTailState] at hev
      refine compileTailCFExpr_one_step P w W hW_pos hW_lt
        (arity_le_maxArityCF P.prog.sig f) (P.prog.body f) hret ρ regs htr hρ hag hregs ?_
      cases hst : stepTailCFExpr (P.prog.body f) ρ with
      | inl v =>
          rw [hst] at hev
          exact Option.some.inj hev
      | inr nxt =>
          rw [hst] at hev
          have hsuf_nxt := stepTailCFExpr_suffix (P.prog.body f) ρ htr hρ
          rw [hst] at hsuf_nxt
          intro regs' hag' hregs'
          exact evalTailState_to_lsStmt P w W hW_pos hW_lt steps nxt.1 nxt.2 hev hsuf_nxt
            regs' hag' hregs'

/-- **Jones (2001), Theorem 5 (Soundness of Tail-Recursive Cons-Free Programs):**
Every language decidable by a tail-recursive cons-free program (`InConsFreeTailRec`) is decidable
in deterministic logarithmic space (`InBM_L`). -/
theorem tailCF_implies_inBM_L {L : Word → Bool} (h : InConsFreeTailRec L) : InBM_L L := by
  rcases h with ⟨P, hP⟩
  let Q := tailCFToLSStmtProg P
  refine lsStmtProg_computes_in_inBM_L Q L (fun w => ?_)
  obtain ⟨steps, hsteps⟩ := (P.computes_iff_evalTail L).mp hP w
  let W := Nat.log2 w.length + 1
  have hW_pos : 0 < W := Nat.zero_lt_succ _
  have hW_lt : w.length < 2 ^ W := lt_two_pow_log2_succ w.length
  let f0 : Fin P.prog.sig.length := ⟨0, by simp [CFProg.sig]⟩
  let ρ0 : CFEnv P.prog.sig[f0].1 := .cons w .nil
  have hρ0 : IsSuffixEnv w ρ0 := ⟨isSuffixOf_self w, trivial⟩
  let regs0 : Fin Q.numRegs → Nat := fun r => if r.1 = 0 then w.length else 0
  have hag0 : CFRegsAgree w Q.numRegs (tailCFToLSStmtProg_arity_bound P f0) ρ0 regs0 := by
    refine ⟨rfl, fun i => ?_⟩
    have hi : i = ⟨0, Nat.zero_lt_succ _⟩ := by
      apply Fin.ext; have := i.isLt; simp [f0, CFProg.sig] at this; omega
    subst hi
    change (if (⟨1 + 0, _⟩ : Fin Q.numRegs).1 = 0 then w.length else 0) =
      cfValEnc w .word w
    simp [cfValEnc]
  have hregs0 : ∀ r, regs0 r < 2 ^ W := fun r => by
    dsimp only [regs0]
    split_ifs
    · exact hW_lt
    · exact Nat.pow_pos (by decide : 0 < 2)
  exact evalTailState_to_lsStmt P w W hW_pos hW_lt steps f0 ρ0 hsteps hρ0
    regs0 hag0 hregs0


end PNP.ConsFreePrograms
