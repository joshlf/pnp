/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeFirstOrderPTimeEquiv
import PNP.HofmannLFPLCharacterization

/-!
# Second-Order `CONS`-Free Syntax, `InBM_EXPTIME`, & Order-1 Table Primitives

This module defines the second-order `CONS`-free functional language (`CF2Prog`, `InConsFreeSO`),
establishes the physical `BinaryMachine` `EXPTIME` interface (`InBM_EXPTIME`) with exponential-padding
compilation, and constructs polynomial-time primitives for fixed-width order-1 partial function
tables over read-only suffix universes, laying the groundwork for the full characterization of
`CONS-Free₂ = EXPTIME` following Neil D. Jones (*Journal of Functional Programming* 11(1):55–94,
January 2001, `doi:10.1017/S0956796800003889`).

## Main Results

1. **Second-Order Syntax & Closure Semantics (`Section 1`):**
   Defines `CF1Ty`, `CF2FunSig`, `CF2Expr`, `CF2Closure`, `evalCF2Expr`, `CF2Prog`, and
   `InConsFreeSO`, proves suffix invariance (`consFreeSO_values_are_suffixes`), and embeds
   first-order `CFProg` into `CF2Prog` (`consFreeFO_implies_consFreeSO`).
2. **Physical `BinaryMachine` `EXPTIME` & Exponential-Padding Bridge (`Section 2`):**
   Defines `InBM_EXPTIME L` (`DTIME(2^{n^{O(1)}})`), embeds `NearMaxCircuitAndLinearBounds.InBM_ExpTime`
   and `ClockedAlternationCore.InBM_P`, and lifts polynomial-time computation over exponentially
   padded inputs (`2 ^ ((|x| + 2) ^ D)`) into `InBM_EXPTIME L`
   (`bmEXPTIME_of_corePolyTimeFn_on_expPolyPad`).
3. **Bit-Level Suffix & Order-1 Table Primitives (`Section 3`):**
   Provides verified `CorePolyTimeFn` bit-slicing (`takeBitsW`, `dropBitsW`), fixed-width suffix
   and option encodings (`encOptVal`, `decOptVal`), canonical suffix-environment traversal
   (`suffixEnvList2`, `foldEnvsRunW`), and dense bitstring evaluation of order-1 tables
   (`evalFn1Bits`, `tabulateFn1`, `evalFn1BitsW`, `core_evalFn1BitsW_of`).
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedSearch
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.BinaryTapeCongruence
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.SecondOrderBoundedArith (core_rev)
open PNP.PolyTimeTransducerBridge
open PNP.HofmannLFPLCharacterization

/-! ## Section 1: Second-Order `CONS`-Free Syntax, Closure Semantics, & `CF₁ ⊆ CF₂` -/

/-- Order-1 function type `(args → ret)` over base types (`CFBaseTy`). -/
structure CF1Ty : Type where
  -- Base parameter types of the order-1 function.
  args : List CFBaseTy
  -- Base return type of the order-1 function.
  ret : CFBaseTy
  deriving DecidableEq, Repr

/-- Order-2 function signature with base parameters `baseParams`, order-1 function parameters
`fnParams`, and base return type `ret`. -/
structure CF2FunSig : Type where
  -- Base-type parameters (`Bool` and read-only `Word`).
  baseParams : List CFBaseTy
  -- Order-1 function parameters (`CF1Ty`).
  fnParams : List CF1Ty
  -- Base return type.
  ret : CFBaseTy
  deriving DecidableEq, Repr

/-- Program signature of a mutually recursive second-order `CONS`-free program (`CF2Prog`). -/
abbrev CF2Sig := List CF2FunSig

/-- Concatenate two base environments `CFEnv Ξ` and `CFEnv Γ`. -/
def cfEnvAppend : {Ξ Γ : List CFBaseTy} → CFEnv Ξ → CFEnv Γ → CFEnv (Ξ ++ Γ)
  | [], _, .nil, ρ => ρ
  | _ :: _, _, .cons v vs, ρ => .cons v (cfEnvAppend vs ρ)

mutual
/-- Expressions of a second-order `CONS`-free program (`CF₂`): pure base-type list inspection,
mutually recursive calls to top-level order-2 functions (`call`), higher-order application of an
order-1 parameter (`applyFn`), and order-1 function arguments passed either as lambdas (`lam`) or
as existing function variables (`passVar`). -/
inductive CF2Expr (sig : CF2Sig) :
    List CFBaseTy → List CF1Ty → CFBaseTy → Type where
  | nil {Γ Δ} : CF2Expr sig Γ Δ .word
  | boolLit {Γ Δ} (b : Bool) : CF2Expr sig Γ Δ .bool
  | var {Γ Δ} (i : Fin Γ.length) : CF2Expr sig Γ Δ Γ[i]
  | hd {Γ Δ} (e : CF2Expr sig Γ Δ .word) : CF2Expr sig Γ Δ .bool
  | tl {Γ Δ} (e : CF2Expr sig Γ Δ .word) : CF2Expr sig Γ Δ .word
  | isNil {Γ Δ} (e : CF2Expr sig Γ Δ .word) : CF2Expr sig Γ Δ .bool
  | ite {Γ Δ} {τ : CFBaseTy}
      (c : CF2Expr sig Γ Δ .bool) (t f : CF2Expr sig Γ Δ τ) : CF2Expr sig Γ Δ τ
  | call {Γ Δ} (f : Fin sig.length)
      (bargs : CF2BaseArgs sig Γ Δ sig[f].baseParams)
      (fargs : CF2FnArgs sig Γ Δ sig[f].fnParams) : CF2Expr sig Γ Δ sig[f].ret
  | applyFn {Γ Δ} (k : Fin Δ.length)
      (bargs : CF2BaseArgs sig Γ Δ Δ[k].args) : CF2Expr sig Γ Δ Δ[k].ret

/-- Base-type argument tuple for a `call` or `applyFn`. -/
inductive CF2BaseArgs (sig : CF2Sig) :
    List CFBaseTy → List CF1Ty → List CFBaseTy → Type where
  | nil {Γ Δ} : CF2BaseArgs sig Γ Δ []
  | cons {Γ Δ} {τ : CFBaseTy} {Ξ : List CFBaseTy}
      (hd : CF2Expr sig Γ Δ τ) (tl : CF2BaseArgs sig Γ Δ Ξ) :
      CF2BaseArgs sig Γ Δ (τ :: Ξ)

/-- Order-1 function argument tuple passed at a `call`. -/
inductive CF2FnArgs (sig : CF2Sig) :
    List CFBaseTy → List CF1Ty → List CF1Ty → Type where
  | nil {Γ Δ} : CF2FnArgs sig Γ Δ []
  | lam {Γ Δ} {fty : CF1Ty} {Φ : List CF1Ty}
      (body : CF2Expr sig (fty.args ++ Γ) Δ fty.ret)
      (tl : CF2FnArgs sig Γ Δ Φ) : CF2FnArgs sig Γ Δ (fty :: Φ)
  | passVar {Γ Δ} {Φ : List CF1Ty} (k : Fin Δ.length)
      (tl : CF2FnArgs sig Γ Δ Φ) : CF2FnArgs sig Γ Δ (Δ[k] :: Φ)
end

mutual
/-- Runtime order-1 closure packaging a `CF2Expr` body together with its captured base and
function environments. -/
inductive CF2Closure (sig : CF2Sig) : CF1Ty → Type where
  | mk {fty : CF1Ty} {Γ_cap : List CFBaseTy} {Δ_cap : List CF1Ty}
      (body : CF2Expr sig (fty.args ++ Γ_cap) Δ_cap fty.ret)
      (ρ_cap : CFEnv Γ_cap)
      (φ_cap : CF2ClosureEnv sig Δ_cap) : CF2Closure sig fty

/-- Runtime environment assigning a `CF2Closure` to each order-1 parameter in `Δ`. -/
inductive CF2ClosureEnv (sig : CF2Sig) : List CF1Ty → Type where
  | nil : CF2ClosureEnv sig []
  | cons {fty : CF1Ty} {Δ : List CF1Ty}
      (hd : CF2Closure sig fty) (tl : CF2ClosureEnv sig Δ) :
      CF2ClosureEnv sig (fty :: Δ)
end

/-- Look up order-1 closure variable `k : Fin Δ.length` inside `CF2ClosureEnv sig Δ`. -/
def CF2ClosureEnv.get {sig : CF2Sig} :
    {Δ : List CF1Ty} → CF2ClosureEnv sig Δ → (k : Fin Δ.length) → CF2Closure sig Δ[k]
  | _ :: _, .cons cl _, ⟨0, _⟩ => cl
  | _ :: _, .cons _ tl, ⟨k + 1, hk⟩ => tl.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Evaluate a `CF2FnArgs` tuple into a `CF2ClosureEnv` in the current lexical environment. -/
def evalCF2FnArgs {sig : CF2Sig} {Γ : List CFBaseTy} {Δ : List CF1Ty} :
    {Φ : List CF1Ty} → CF2FnArgs sig Γ Δ Φ → CFEnv Γ → CF2ClosureEnv sig Δ →
    CF2ClosureEnv sig Φ
  | _, .nil, _, _ => .nil
  | _, .lam body tl, ρ, φ => .cons (.mk body ρ φ) (evalCF2FnArgs tl ρ φ)
  | _, .passVar k tl, ρ, φ => .cons (φ.get k) (evalCF2FnArgs tl ρ φ)

mutual
/-- Fuel-bounded call-by-value evaluator for `CF2Expr`. Every AST/call step consumes `1` unit of
fuel; returning `none` indicates fuel exhaustion. -/
def evalCF2Expr {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret) :
    Nat → {Γ : List CFBaseTy} → {Δ : List CF1Ty} → {τ : CFBaseTy} →
    CF2Expr sig Γ Δ τ → CFEnv Γ → CF2ClosureEnv sig Δ → Option τ.denote
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, .nil, _, _ => some ([] : Word)
  | _ + 1, _, _, _, .boolLit b, _, _ => some b
  | _ + 1, _, _, _, .var i, ρ, _ => some (ρ.get i)
  | fuel + 1, _, _, _, .hd e, ρ, φ =>
      (evalCF2Expr bodies fuel e ρ φ).map fun (w : Word) => w.headD false
  | fuel + 1, _, _, _, .tl e, ρ, φ =>
      (evalCF2Expr bodies fuel e ρ φ).map (List.tail : Word → Word)
  | fuel + 1, _, _, _, .isNil e, ρ, φ =>
      (evalCF2Expr bodies fuel e ρ φ).map (List.isEmpty : Word → Bool)
  | fuel + 1, _, _, _, .ite c t f, ρ, φ =>
      (evalCF2Expr bodies fuel c ρ φ).bind fun b =>
        if b then evalCF2Expr bodies fuel t ρ φ else evalCF2Expr bodies fuel f ρ φ
  | fuel + 1, _, _, _, .call fn bargs fargs, ρ, φ =>
      (evalCF2BaseArgs bodies fuel bargs ρ φ).bind fun bvals =>
        evalCF2Expr bodies fuel (bodies fn) bvals (evalCF2FnArgs fargs ρ φ)
  | fuel + 1, _, _, _, .applyFn k bargs, ρ, φ =>
      (evalCF2BaseArgs bodies fuel bargs ρ φ).bind fun bvals =>
        match φ.get k with
        | .mk body ρ_cap φ_cap =>
            evalCF2Expr bodies fuel body (cfEnvAppend bvals ρ_cap) φ_cap

/-- Fuel-bounded call-by-value base-argument evaluator for `CF2BaseArgs`. -/
def evalCF2BaseArgs {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret) :
    Nat → {Γ Ξ : List CFBaseTy} → {Δ : List CF1Ty} →
    CF2BaseArgs sig Γ Δ Ξ → CFEnv Γ → CF2ClosureEnv sig Δ → Option (CFEnv Ξ)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, .nil, _, _ => some .nil
  | fuel + 1, _, _, _, .cons e tl, ρ, φ =>
      (evalCF2Expr bodies fuel e ρ φ).bind fun v =>
        (evalCF2BaseArgs bodies fuel tl ρ φ).map fun vs => .cons v vs
end

/-- Complete second-order `CONS`-free program: entry function `0` maps `Word → Bool`, accompanied
by mutually recursive order-2 helper functions `extraSig`. -/
structure CF2Prog where
  -- Signatures of helper order-2 functions beyond the main entry function `0 : [.word], [] → .bool`.
  extraSig : CF2Sig
  -- Body of entry function `0` taking the single read-only input word.
  entryBody : CF2Expr (⟨[.word], [], .bool⟩ :: extraSig) [.word] [] .bool
  -- Bodies of helper functions `1 .. extraSig.length`.
  helperBodies : (f : Fin extraSig.length) →
    CF2Expr (⟨[.word], [], .bool⟩ :: extraSig) extraSig[f].baseParams extraSig[f].fnParams
      extraSig[f].ret

/-- Full signature list of a `CF2Prog` with entry function `0 : ([.word], [], .bool)` at head. -/
def CF2Prog.sig (P : CF2Prog) : CF2Sig := ⟨[.word], [], .bool⟩ :: P.extraSig

/-- Unified body lookup across entry function `0` and helpers `1 .. extraSig.length`. -/
def CF2Prog.body (P : CF2Prog) :
    (f : Fin P.sig.length) → CF2Expr P.sig P.sig[f].baseParams P.sig[f].fnParams P.sig[f].ret
  | ⟨0, _⟩ => P.entryBody
  | ⟨k + 1, hk⟩ => P.helperBodies ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Evaluate `P : CF2Prog` on input `w : Word` within `fuel` call-by-value steps. -/
def CF2Prog.eval (P : CF2Prog) (w : Word) (fuel : Nat) : Option Bool :=
  evalCF2Expr P.body fuel P.entryBody (.cons w .nil) .nil

/-- Combined halting correctness predicate for `CF2Prog`: `P` computes `L` within finite fuel on
every word. -/
def CF2Prog.Computes (P : CF2Prog) (L : Word → Bool) : Prop :=
  ∀ w : Word, ∃ fuel : Nat, P.eval w fuel = some (L w)

/-- Language class decided by second-order `CONS`-free programs (`CONS-Free₂`). -/
def InConsFreeSO (L : Word → Bool) : Prop :=
  ∃ P : CF2Prog, P.Computes L

mutual
/-- Fuel monotonicity of `evalCF2Expr`. -/
theorem evalCF2Expr_mono {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret) :
    ∀ {f₁ f₂ : Nat} {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
      (e : CF2Expr sig Γ Δ τ) (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) {v : τ.denote},
      f₁ ≤ f₂ → evalCF2Expr bodies f₁ e ρ φ = some v → evalCF2Expr bodies f₂ e ρ φ = some v
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [evalCF2Expr] at h
  | _ + 1, 0, _, _, _, _, _, _, _, hle, _ => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
  | f₁ + 1, f₂ + 1, Γ, Δ, τ, e, ρ, φ, v, hle, hev => by
      have hf : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      cases e with
      | nil => simpa [evalCF2Expr] using hev
      | boolLit _ => simpa [evalCF2Expr] using hev
      | var _ => simpa [evalCF2Expr] using hev
      | hd e' =>
          simp only [evalCF2Expr, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨w, hw, rfl⟩
          exact ⟨w, evalCF2Expr_mono bodies e' ρ φ hf hw, rfl⟩
      | tl e' =>
          simp only [evalCF2Expr, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨w, hw, rfl⟩
          exact ⟨w, evalCF2Expr_mono bodies e' ρ φ hf hw, rfl⟩
      | isNil e' =>
          simp only [evalCF2Expr, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨w, hw, rfl⟩
          exact ⟨w, evalCF2Expr_mono bodies e' ρ φ hf hw, rfl⟩
      | ite c t f =>
          simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev ⊢
          rcases hev with ⟨b, hc, hbr⟩
          refine ⟨b, evalCF2Expr_mono bodies c ρ φ hf hc, ?_⟩
          cases b with
          | true => exact evalCF2Expr_mono bodies t ρ φ hf hbr
          | false => exact evalCF2Expr_mono bodies f ρ φ hf hbr
      | call fn bargs fargs =>
          simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev ⊢
          rcases hev with ⟨bvals, hb, hbody⟩
          exact ⟨bvals, evalCF2BaseArgs_mono bodies bargs ρ φ hf hb,
            evalCF2Expr_mono bodies (bodies fn) bvals (evalCF2FnArgs fargs ρ φ) hf hbody⟩
      | applyFn k bargs =>
          simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev ⊢
          rcases hev with ⟨bvals, hb, hbody⟩
          refine ⟨bvals, evalCF2BaseArgs_mono bodies bargs ρ φ hf hb, ?_⟩
          cases hcl : φ.get k with
          | mk body ρ_cap φ_cap =>
              rw [hcl] at hbody
              dsimp at hbody
              exact evalCF2Expr_mono bodies body (cfEnvAppend bvals ρ_cap) φ_cap hf hbody

/-- Fuel monotonicity of `evalCF2BaseArgs`. -/
theorem evalCF2BaseArgs_mono {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret) :
    ∀ {f₁ f₂ : Nat} {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
      (bargs : CF2BaseArgs sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) {vs : CFEnv Ξ},
      f₁ ≤ f₂ → evalCF2BaseArgs bodies f₁ bargs ρ φ = some vs →
        evalCF2BaseArgs bodies f₂ bargs ρ φ = some vs
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [evalCF2BaseArgs] at h
  | _ + 1, 0, _, _, _, _, _, _, _, hle, _ => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
  | f₁ + 1, f₂ + 1, Γ, Ξ, Δ, bargs, ρ, φ, vs, hle, hev => by
      have hf : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      cases bargs with
      | nil => simpa [evalCF2BaseArgs] using hev
      | cons e tl =>
          simp only [evalCF2BaseArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev ⊢
          rcases hev with ⟨v, hv, ⟨vs', hvs', rfl⟩⟩
          exact ⟨v, evalCF2Expr_mono bodies e ρ φ hf hv, vs',
            evalCF2BaseArgs_mono bodies tl ρ φ hf hvs', rfl⟩
end

/-- Fuel monotonicity of `CF2Prog.eval`. -/
theorem CF2Prog.eval_mono (P : CF2Prog) {w : Word} {f₁ f₂ : Nat} {b : Bool}
    (hle : f₁ ≤ f₂) (h : P.eval w f₁ = some b) : P.eval w f₂ = some b :=
  evalCF2Expr_mono P.body P.entryBody (.cons w .nil) .nil hle h

/-- Deterministic uniqueness of halting outputs for `CF2Prog.eval`. -/
theorem CF2Prog.eval_unique (P : CF2Prog) {w : Word} {f₁ f₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : P.eval w f₁ = some b₁) (h₂ : P.eval w f₂ = some b₂) : b₁ = b₂ := by
  have hm₁ := P.eval_mono (Nat.le_max_left f₁ f₂) h₁
  have hm₂ := P.eval_mono (Nat.le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

private theorem isSuffixEnv_cfEnvAppend {w : Word} :
    ∀ {Ξ Γ : List CFBaseTy} (vs : CFEnv Ξ) {ρ : CFEnv Γ},
      IsSuffixEnv w vs → IsSuffixEnv w ρ → IsSuffixEnv w (cfEnvAppend vs ρ)
  | [], _, .nil, _, _, hρ => hρ
  | .bool :: _, _, .cons _ vs, _, hvs, hρ => isSuffixEnv_cfEnvAppend vs hvs hρ
  | .word :: _, _, .cons _ vs, _, hvs, hρ => ⟨hvs.1, isSuffixEnv_cfEnvAppend vs hvs.2 hρ⟩

mutual
/-- Predicate asserting that a closure inside `CF2Closure sig fty` captures a suffix-valid
base environment relative to `w` (and recursively for its captured closure environment). -/
def IsSuffixClosure {sig : CF2Sig} (w : Word) : {fty : CF1Ty} → CF2Closure sig fty → Prop
  | _, .mk _ ρ_cap φ_cap => IsSuffixEnv w ρ_cap ∧ IsSuffixClosureEnv w φ_cap

/-- Predicate asserting `IsSuffixClosure w` for every entry in a `CF2ClosureEnv`. -/
def IsSuffixClosureEnv {sig : CF2Sig} (w : Word) : {Δ : List CF1Ty} → CF2ClosureEnv sig Δ → Prop
  | [], .nil => True
  | _ :: _, .cons cl tl => IsSuffixClosure w cl ∧ IsSuffixClosureEnv w tl
end

private theorem isSuffixClosureEnv_get {sig : CF2Sig} (w : Word) :
    ∀ {Δ : List CF1Ty} (φ : CF2ClosureEnv sig Δ) (k : Fin Δ.length),
      IsSuffixClosureEnv w φ → IsSuffixClosure w (φ.get k)
  | _ :: _, .cons _ _, ⟨0, _⟩, hφ => hφ.1
  | _ :: _, .cons _ tl, ⟨k + 1, hk⟩, hφ =>
      isSuffixClosureEnv_get w tl ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hφ.2

private theorem isSuffixClosureEnv_evalFnArgs {sig : CF2Sig} (w : Word)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ)
    (hρ : IsSuffixEnv w ρ) (hφ : IsSuffixClosureEnv w φ) :
    ∀ {Φ : List CF1Ty} (fargs : CF2FnArgs sig Γ Δ Φ),
      IsSuffixClosureEnv w (evalCF2FnArgs fargs ρ φ)
  | _, .nil => trivial
  | _, .lam _ tl => ⟨⟨hρ, hφ⟩, isSuffixClosureEnv_evalFnArgs w ρ φ hρ hφ tl⟩
  | _, .passVar k tl =>
      ⟨isSuffixClosureEnv_get w φ k hφ, isSuffixClosureEnv_evalFnArgs w ρ φ hρ hφ tl⟩

private theorem isSuffixEnv_cons_val {w : Word} :
    ∀ {τ : CFBaseTy} {Γ : List CFBaseTy} {v : τ.denote} {tl : CFEnv Γ},
      IsSuffixVal w τ v → IsSuffixEnv w tl → IsSuffixEnv w (.cons v tl)
  | .bool, _, _, _, _, htl => htl
  | .word, _, _, _, hv, htl => ⟨hv, htl⟩

mutual
/-- Every base value computed during call-by-value evaluation of a `CF2Prog` on `w` is a suffix of
`w` (`w.drop j`). -/
theorem consFreeSO_values_are_suffixes {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret) (w : Word) :
    ∀ (fuel : Nat) {Γ : List CFBaseTy} {Δ : List CF1Ty} {τ : CFBaseTy}
      (e : CF2Expr sig Γ Δ τ) (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) {v : τ.denote},
      IsSuffixEnv w ρ → IsSuffixClosureEnv w φ →
      evalCF2Expr bodies fuel e ρ φ = some v → IsSuffixVal w τ v
  | 0, _, _, _, _, _, _, _, _, _, hev => by simp [evalCF2Expr] at hev
  | fuel + 1, _, _, _, e, ρ, φ, v, hρ, hφ, hev => by
      cases e with
      | nil =>
          simp only [evalCF2Expr, Option.some.injEq] at hev
          subst hev
          exact isSuffixOf_nil w
      | boolLit _ => trivial
      | var i =>
          simp only [evalCF2Expr, Option.some.injEq] at hev
          subst hev
          exact isSuffixEnv_get ρ i hρ
      | hd _ => trivial
      | tl e' =>
          simp only [evalCF2Expr, Option.map_eq_some_iff] at hev
          rcases hev with ⟨w', hw', rfl⟩
          exact isSuffixOf_tail (consFreeSO_values_are_suffixes bodies w fuel e' ρ φ hρ hφ hw')
      | isNil _ => trivial
      | ite c t f =>
          simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev
          rcases hev with ⟨b, _, hbr⟩
          cases b with
          | true => exact consFreeSO_values_are_suffixes bodies w fuel t ρ φ hρ hφ hbr
          | false => exact consFreeSO_values_are_suffixes bodies w fuel f ρ φ hρ hφ hbr
      | call fn bargs fargs =>
          simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev
          rcases hev with ⟨bvals, hb, hbody⟩
          exact consFreeSO_values_are_suffixes bodies w fuel (bodies fn) bvals
            (evalCF2FnArgs fargs ρ φ)
            (consFreeSO_bargs_are_suffixes bodies w fuel bargs ρ φ hρ hφ hb)
            (isSuffixClosureEnv_evalFnArgs w ρ φ hρ hφ fargs) hbody
      | applyFn k bargs =>
          simp only [evalCF2Expr, Option.bind_eq_some_iff] at hev
          rcases hev with ⟨bvals, hb, hbody⟩
          have hbvals := consFreeSO_bargs_are_suffixes bodies w fuel bargs ρ φ hρ hφ hb
          have hcl := isSuffixClosureEnv_get w φ k hφ
          cases hk : φ.get k with
          | mk body ρ_cap φ_cap =>
              rw [hk] at hcl hbody
              dsimp at hbody
              exact consFreeSO_values_are_suffixes bodies w fuel body
                (cfEnvAppend bvals ρ_cap) φ_cap
                (isSuffixEnv_cfEnvAppend bvals hbvals hcl.1) hcl.2 hbody

/-- Every base argument tuple produced by `evalCF2BaseArgs` preserves `IsSuffixEnv w`. -/
theorem consFreeSO_bargs_are_suffixes {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret) (w : Word) :
    ∀ (fuel : Nat) {Γ Ξ : List CFBaseTy} {Δ : List CF1Ty}
      (bargs : CF2BaseArgs sig Γ Δ Ξ) (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) {vs : CFEnv Ξ},
      IsSuffixEnv w ρ → IsSuffixClosureEnv w φ →
      evalCF2BaseArgs bodies fuel bargs ρ φ = some vs → IsSuffixEnv w vs
  | 0, _, _, _, _, _, _, _, _, _, hev => by simp [evalCF2BaseArgs] at hev
  | fuel + 1, _, _, _, bargs, ρ, φ, vs, hρ, hφ, hev => by
      cases bargs with
      | nil =>
          simp only [evalCF2BaseArgs, Option.some.injEq] at hev
          subst hev
          trivial
      | cons e tl =>
          simp only [evalCF2BaseArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hev
          rcases hev with ⟨v', hv', ⟨vs', hvs', rfl⟩⟩
          exact isSuffixEnv_cons_val
            (consFreeSO_values_are_suffixes bodies w fuel e ρ φ hρ hφ hv')
            (consFreeSO_bargs_are_suffixes bodies w fuel tl ρ φ hρ hφ hvs')
end

private abbrev liftCFSig (sig : CFSig) : CF2Sig :=
  sig.map fun s => ⟨s.1, [], s.2⟩

private theorem liftCFSig_get (sig : CFSig) (f : Fin sig.length) :
    let s := liftCFSig sig
    s[f.1]'(by simp [s, liftCFSig]) = ⟨sig[f].1, [], sig[f].2⟩ := by
  simp [liftCFSig]

private def mkLiftCall {sig : CFSig} {Γ : List CFBaseTy} (fn : Fin sig.length)
    (bargs : CF2BaseArgs (liftCFSig sig) Γ [] sig[fn].1) :
    CF2Expr (liftCFSig sig) Γ [] sig[fn].2 := by
  let s := liftCFSig sig
  let fn' : Fin s.length := ⟨fn.1, by simp [s, liftCFSig]⟩
  have hget : s[fn'] = ⟨sig[fn].1, [], sig[fn].2⟩ := liftCFSig_get sig fn
  have hbase : sig[fn].1 = s[fn'].baseParams := by rw [hget]
  have hfn : ([] : List CF1Ty) = s[fn'].fnParams := by rw [hget]
  have hret : s[fn'].ret = sig[fn].2 := by rw [hget]
  exact hret ▸ CF2Expr.call fn' (hbase ▸ bargs) (hfn ▸ .nil)

mutual
private def liftCFExpr {sig : CFSig} :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → CF2Expr (liftCFSig sig) Γ [] τ
  | _, _, .nil => .nil
  | _, _, .boolLit b => .boolLit b
  | _, _, .var i => .var i
  | _, _, .hd e => .hd (liftCFExpr e)
  | _, _, .tl e => .tl (liftCFExpr e)
  | _, _, .isNil e => .isNil (liftCFExpr e)
  | _, _, .ite c t f => .ite (liftCFExpr c) (liftCFExpr t) (liftCFExpr f)
  | _, _, .call fn args => mkLiftCall fn (liftCFArgs args)
termination_by _ _ e => sizeOf e
decreasing_by all_goals (simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private def liftCFArgs {sig : CFSig} :
    {Γ Ξ : List CFBaseTy} → CFArgs sig Γ Ξ → CF2BaseArgs (liftCFSig sig) Γ [] Ξ
  | _, _, .nil => .nil
  | _, _, .cons e tl => .cons (liftCFExpr e) (liftCFArgs tl)
termination_by _ _ args => sizeOf args
decreasing_by all_goals (simp only [CFArgs.cons.sizeOf_spec]; omega)
end

private theorem evalCF2Expr_call_cast {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ : List CFBaseTy} {Δ : List CF1Ty} (fn : Fin sig.length)
    {bp : List CFBaseTy} {fp : List CF1Ty} {ret : CFBaseTy}
    (hbp : bp = sig[fn].baseParams) (hfp : fp = sig[fn].fnParams) (hret : sig[fn].ret = ret)
    (bargs : CF2BaseArgs sig Γ Δ bp) (fargs : CF2FnArgs sig Γ Δ fp)
    (ρ : CFEnv Γ) (φ : CF2ClosureEnv sig Δ) (fuel : Nat) :
    evalCF2Expr bodies (fuel + 1) (hret ▸ CF2Expr.call fn (hbp ▸ bargs) (hfp ▸ fargs)) ρ φ =
      hret ▸ ((evalCF2BaseArgs bodies fuel bargs ρ φ).bind fun bvals =>
        evalCF2Expr bodies fuel (bodies fn) (hbp ▸ bvals) (hfp ▸ evalCF2FnArgs fargs ρ φ)) := by
  subst hbp; subst hfp; subst hret; rfl

private theorem evalCF2Expr_heq {sig : CF2Sig}
    (bodies : (f : Fin sig.length) →
      CF2Expr sig sig[f].baseParams sig[f].fnParams sig[f].ret)
    {Γ₁ Γ₂ : List CFBaseTy} {Δ₁ Δ₂ : List CF1Ty} {τ₁ τ₂ : CFBaseTy}
    (hΓ : Γ₁ = Γ₂) (hΔ : Δ₁ = Δ₂) (hτ : τ₁ = τ₂)
    (e₁ : CF2Expr sig Γ₁ Δ₁ τ₁) (e₂ : CF2Expr sig Γ₂ Δ₂ τ₂) (he : HEq e₁ e₂)
    (ρ₁ : CFEnv Γ₁) (ρ₂ : CFEnv Γ₂) (hρ : HEq ρ₁ ρ₂)
    (φ₁ : CF2ClosureEnv sig Δ₁) (φ₂ : CF2ClosureEnv sig Δ₂) (hφ : HEq φ₁ φ₂) (fuel : Nat) :
    HEq (evalCF2Expr bodies fuel e₁ ρ₁ φ₁) (evalCF2Expr bodies fuel e₂ ρ₂ φ₂) := by
  subst hΓ; subst hΔ; subst hτ; cases he; cases hρ; cases hφ; rfl

private theorem eq_rec_heq {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  cases h; rfl

mutual
private theorem liftCFExpr_eval {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (bodies2 : (f : Fin (liftCFSig sig).length) →
      let s := liftCFSig sig
      CF2Expr s s[f].baseParams s[f].fnParams s[f].ret)
    (hbodies : ∀ f : Fin sig.length,
      HEq (bodies2 ⟨f.1, by simp [liftCFSig]⟩) (liftCFExpr (bodies f))) :
    ∀ (fuel : Nat) {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ),
      evalCF2Expr bodies2 fuel (liftCFExpr e) ρ .nil = evalCFExpr bodies fuel e ρ
  | 0, _, _, _, _ => rfl
  | fuel + 1, _, _, .nil, _ => by rw [liftCFExpr]; rfl
  | fuel + 1, _, _, .boolLit _, _ => by rw [liftCFExpr]; rfl
  | fuel + 1, _, _, .var _, _ => by rw [liftCFExpr]; rfl
  | fuel + 1, _, _, .hd e', ρ => by
      rw [liftCFExpr]
      dsimp only [evalCF2Expr, evalCFExpr]
      rw [liftCFExpr_eval bodies bodies2 hbodies fuel e' ρ]
  | fuel + 1, _, _, .tl e', ρ => by
      rw [liftCFExpr]
      dsimp only [evalCF2Expr, evalCFExpr]
      rw [liftCFExpr_eval bodies bodies2 hbodies fuel e' ρ]
  | fuel + 1, _, _, .isNil e', ρ => by
      rw [liftCFExpr]
      dsimp only [evalCF2Expr, evalCFExpr]
      rw [liftCFExpr_eval bodies bodies2 hbodies fuel e' ρ]
  | fuel + 1, _, _, .ite c t f, ρ => by
      rw [liftCFExpr]
      dsimp only [evalCF2Expr, evalCFExpr]
      rw [liftCFExpr_eval bodies bodies2 hbodies fuel c ρ]
      cases evalCFExpr bodies fuel c ρ with
      | none => rfl
      | some b =>
          cases b with
          | false => exact liftCFExpr_eval bodies bodies2 hbodies fuel f ρ
          | true => exact liftCFExpr_eval bodies bodies2 hbodies fuel t ρ
  | fuel + 1, _, _, .call fn args, ρ => by
      have hargs := liftCFArgs_eval bodies bodies2 hbodies fuel args ρ
      let s := liftCFSig sig
      let fn' : Fin s.length := ⟨fn.1, by simp [s, liftCFSig]⟩
      have hget : s[fn'] = ⟨sig[fn].1, [], sig[fn].2⟩ := by
        simp [fn', s, liftCFSig]
      have hbp : sig[fn].1 = s[fn'].baseParams := by rw [hget]
      have hfp : ([] : List CF1Ty) = s[fn'].fnParams := by rw [hget]
      have hret : s[fn'].ret = sig[fn].2 := by rw [hget]
      have hcall := evalCF2Expr_call_cast bodies2 fn' hbp hfp hret (liftCFArgs args) .nil ρ .nil fuel
      rw [liftCFExpr]
      dsimp only [mkLiftCall]
      rw [hcall, hargs, evalCFExpr]
      cases evalCFArgs bodies fuel args ρ with
      | none =>
          simp only [Option.bind_none]
          have hnone : HEq (@none s[fn'].ret.denote) (@none sig[fn].2.denote) := by
            rw [hret]
          exact eq_of_heq
            ((eq_rec_heq (P := fun x : CFBaseTy => Option x.denote) hret none).trans hnone)
      | some vs =>
          simp only [Option.bind_some]
          have hheq := evalCF2Expr_heq bodies2 hbp.symm hfp.symm hret
            (bodies2 fn') (liftCFExpr (bodies fn)) (hbodies fn)
            (hbp ▸ vs) vs (eq_rec_heq (P := fun x : List CFBaseTy => CFEnv x) hbp vs)
            (hfp ▸ evalCF2FnArgs .nil ρ .nil) .nil
            (eq_rec_heq (P := fun x : List CF1Ty => CF2ClosureEnv s x) hfp _) fuel
          have heq_rec : (hret ▸ evalCF2Expr bodies2 fuel (bodies2 fn')
              (hbp ▸ vs) (hfp ▸ evalCF2FnArgs .nil ρ .nil)) =
              evalCF2Expr bodies2 fuel (liftCFExpr (bodies fn)) vs .nil :=
            eq_of_heq
              ((eq_rec_heq (P := fun x : CFBaseTy => Option x.denote) hret _).trans hheq)
          rw [heq_rec]
          exact liftCFExpr_eval bodies bodies2 hbodies fuel (bodies fn) vs

private theorem liftCFArgs_eval {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (bodies2 : (f : Fin (liftCFSig sig).length) →
      let s := liftCFSig sig
      CF2Expr s s[f].baseParams s[f].fnParams s[f].ret)
    (hbodies : ∀ f : Fin sig.length,
      HEq (bodies2 ⟨f.1, by simp [liftCFSig]⟩) (liftCFExpr (bodies f))) :
    ∀ (fuel : Nat) {Γ Ξ : List CFBaseTy} (args : CFArgs sig Γ Ξ) (ρ : CFEnv Γ),
      evalCF2BaseArgs bodies2 fuel (liftCFArgs args) ρ .nil = evalCFArgs bodies fuel args ρ
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, .nil, _ => by rw [liftCFArgs]; rfl
  | fuel + 1, _, _, .cons e tl, ρ => by
      rw [liftCFArgs]
      dsimp only [evalCF2BaseArgs, evalCFArgs]
      rw [liftCFExpr_eval bodies bodies2 hbodies fuel e ρ,
        liftCFArgs_eval bodies bodies2 hbodies fuel tl ρ]
end

/-- Every first-order `CONS`-free language (`InConsFreeFO`) is second-order `CONS`-free
(`InConsFreeSO`): `CF₁ ⊆ CF₂`. -/
theorem consFreeFO_implies_consFreeSO {L : Word → Bool} (h : InConsFreeFO L) :
    InConsFreeSO L := by
  rcases h with ⟨P, hcomp⟩
  let sExtra := liftCFSig P.extraSig
  let P2 : CF2Prog := {
    extraSig := sExtra
    entryBody := liftCFExpr P.entryBody
    helperBodies := fun f => by
      let f' : Fin P.extraSig.length := ⟨f.1, by
        have hlt := f.isLt; simp [sExtra, liftCFSig] at hlt; exact hlt⟩
      have hget : sExtra[f] = ⟨P.extraSig[f'].1, [], P.extraSig[f'].2⟩ := by
        simp [f', sExtra, liftCFSig]
      have hb : P.extraSig[f'].1 = sExtra[f].baseParams := by rw [hget]
      have hf : ([] : List CF1Ty) = sExtra[f].fnParams := by rw [hget]
      have hr : P.extraSig[f'].2 = sExtra[f].ret := by rw [hget]
      exact hr ▸ hf ▸ hb ▸ liftCFExpr (P.helperBodies f')
  }
  refine ⟨P2, fun w => ?_⟩
  rcases hcomp w with ⟨fuel, hfw⟩
  refine ⟨fuel, ?_⟩
  have hbodies : ∀ f : Fin P.sig.length,
      HEq (P2.body ⟨f.1, by
        have hlt := f.isLt
        simp only [P2, CF2Prog.sig, CFProg.sig, sExtra, liftCFSig, List.length_cons,
          List.length_map] at hlt ⊢
        exact hlt⟩)
        (liftCFExpr (P.body f)) := by
    intro f
    rcases f with ⟨i, hi⟩
    cases i with
    | zero => exact HEq.rfl
    | succ k =>
        dsimp only [P2, CF2Prog.body, CFProg.body]
        have hk : k < P.extraSig.length := Nat.lt_of_succ_lt_succ hi
        let f' : Fin P.extraSig.length := ⟨k, hk⟩
        let kf : Fin sExtra.length := ⟨k, by simp [sExtra, liftCFSig, hk]⟩
        have hget : sExtra[kf] = ⟨P.extraSig[f'].1, [], P.extraSig[f'].2⟩ := by
          simp [f', kf, sExtra, liftCFSig]
        have hb : P.extraSig[f'].1 = sExtra[kf].baseParams := by rw [hget]
        have hf : ([] : List CF1Ty) = sExtra[kf].fnParams := by rw [hget]
        have hr : P.extraSig[f'].2 = sExtra[kf].ret := by rw [hget]
        change HEq (hr ▸ hf ▸ hb ▸ liftCFExpr (P.helperBodies f')) (liftCFExpr (P.helperBodies f'))
        exact (eq_rec_heq (P := fun x => CF2Expr P2.sig sExtra[kf].baseParams
              sExtra[kf].fnParams x) hr _).trans
          ((eq_rec_heq (P := fun x => CF2Expr P2.sig sExtra[kf].baseParams
              x P.extraSig[f'].2) hf _).trans
            (eq_rec_heq (P := fun x => CF2Expr P2.sig x [] P.extraSig[f'].2) hb _))
  exact (liftCFExpr_eval P.body P2.body hbodies fuel P.entryBody (.cons w .nil)).trans hfw

/-! ## Section 2: Physical `BinaryMachine` `EXPTIME` & Exponential-Padding Bridge -/

/-- Deterministic exponential time `EXPTIME = ⋃_{k} DTIME(2^{n^k})` on clocked 3-symbol
`BinaryMachine` deciders. -/
def InBM_EXPTIME (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : Nat),
    ∀ x : Word, BinaryMachine.evaluate p x (c * 2 ^ (c * (x.length + 2) ^ k)) = some (L x)

/-- Single-exponential time `E = DTIME(2^{O(n)})` (`NearMaxCircuitAndLinearBounds.InBM_ExpTime`)
is contained in `EXPTIME` (`InBM_EXPTIME`). -/
theorem inBM_ExpTime_implies_inBM_EXPTIME {L : Word → Bool}
    (h : NearMaxCircuitAndLinearBounds.InBM_ExpTime L) : InBM_EXPTIME L := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨p, max c k, 1, fun x => ?_⟩
  have hle : c * 2 ^ (k * x.length) ≤ max c k * 2 ^ (max c k * (x.length + 2) ^ 1) := by
    have h1 : c ≤ max c k := le_max_left c k
    have h2 : k * x.length ≤ max c k * (x.length + 2) ^ 1 := by
      rw [Nat.pow_one]
      exact Nat.mul_le_mul (le_max_right c k) (by omega)
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) h2)
  have hpx := hp x
  rw [← bmEvaluate_eq_evaluate] at hpx ⊢
  exact bmEvaluate_mono_fuel hle hpx

/-- Polynomial time (`ClockedAlternationCore.InBM_P`) is contained in `EXPTIME` (`InBM_EXPTIME`). -/
theorem inBM_P_implies_inBM_EXPTIME {L : Word → Bool}
    (h : ClockedAlternationCore.InBM_P L) : InBM_EXPTIME L := by
  rcases h with ⟨p, ct, kt, hp⟩
  refine ⟨p, ct + 1, max kt 1, fun x => ?_⟩
  have hpow : (x.length + 2) ^ kt ≤ (x.length + 2) ^ max kt 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left kt 1)
  have hexp : (x.length + 2) ^ max kt 1 ≤ 2 ^ ((x.length + 2) ^ max kt 1) :=
    Nat.lt_pow_self (Nat.one_lt_two) |>.le
  have hmul : ct * (x.length + 2) ^ kt ≤
      (ct + 1) * 2 ^ ((ct + 1) * (x.length + 2) ^ max kt 1) := by
    have hle1 : (x.length + 2) ^ max kt 1 ≤ (ct + 1) * (x.length + 2) ^ max kt 1 :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos ct)
    exact Nat.mul_le_mul (Nat.le_succ ct)
      (le_trans (le_trans hpow hexp) (Nat.pow_le_pow_right (by decide) hle1))
  rw [← bmEvaluate_eq_evaluate]
  exact bmEvaluate_mono_fuel hmul (hp x)

private theorem evaluate_eq_of_evalTransducer_singleton
    (p : BinaryMachine.Program) (x : Word) (fuel : Nat) (b : Bool)
    (h : evalTransducer p x fuel = some [b]) :
    BinaryMachine.evaluate p x fuel = some b := by
  dsimp only [evalTransducer, haltWordOutput, isHaltConfig] at h
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
  set cfg := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup p cfg.1 cfg.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl, Option.bind_some] at h ⊢
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
        dsimp only [tapeWord] at h
        cases hh : cfg.2.2.1 with
        | none => rw [hh] at h; simp [readTapePrefix] at h
        | some b' =>
            rw [hh] at h
            simp only [readTapePrefix, List.cons.injEq] at h
            exact congrArg some h.1
      · simp [ho] at h

private def prepFieldEntryBlock : Block 1 :=
  Block.branch3 (0, 3) (0, 1) (0, 1)

private theorem prepFieldEntryBlock_exec {p : BinaryMachine.Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed prepFieldEntryBlock p base exits) (x : Word) :
    ∃ t, t ≤ 1 ∧ ∃ c',
      Executes (BinaryMachine.step p) (base, (BinaryMachine.initial x).2) t c' ∧
      BinaryMachine.toConfig c' =
        BinaryMachine.toConfig (exits 0, [], none, encodeFields [x] ++ blanks 1) := by
  cases x with
  | nil =>
      have e1 := Block.branch3_exec h (t := ([], none, [])) (t' := ([], none, [])) rfl
      refine ⟨1, le_rfl, (exits 0, [], none, []), e1, ?_⟩
      simpa [encodeFields, blanks] using
        (BinaryTapeCongruence.padding (exits 0) [] [] none 0 2).symm
  | cons b xs =>
      have e1 := Block.branch3_exec h
        (t := ([], some b, xs.map some))
        (t' := BinaryMachine.left ([], some b, xs.map some))
        (by cases b <;> rfl)
      cases b with
      | false =>
          have he1 : BinaryMachine.left ([], some false, xs.map some) =
              ([], none, some false :: xs.map some) := rfl
          simp only [he1] at e1
          refine ⟨1, le_rfl, (exits 0, [], none, some false :: xs.map some), e1, ?_⟩
          simpa [encodeFields, blanks, List.cons_append, List.append_assoc] using
            (BinaryTapeCongruence.padding (exits 0) [] (some false :: xs.map some) none 0 2).symm
      | true =>
          have he1 : BinaryMachine.left ([], some true, xs.map some) =
              ([], none, some true :: xs.map some) := rfl
          simp only [he1] at e1
          refine ⟨1, le_rfl, (exits 0, [], none, some true :: xs.map some), e1, ?_⟩
          simpa [encodeFields, blanks, List.cons_append, List.append_assoc] using
            (BinaryTapeCongruence.padding (exits 0) [] (some true :: xs.map some) none 0 2).symm

private theorem toConfig_right_encodeFields_singleton (q M : Nat) (y : Word) :
    BinaryMachine.toConfig (q, BinaryMachine.right ([], none, encodeFields [y] ++ blanks M)) =
      BinaryMachine.toConfig (shiftConfig q (BinaryMachine.initial y)) := by
  cases y with
  | nil =>
      simp only [encodeFields, blanks, List.map_nil, List.nil_append, List.singleton_append,
        BinaryMachine.right, BinaryMachine.initial, shiftConfig]
      cases M with
      | zero =>
          simpa using BinaryTapeCongruence.padding q [] [] none 1 0
      | succ m =>
          simpa [List.replicate_succ] using BinaryTapeCongruence.padding q [] [] none 1 (m + 1)
  | cons b ys =>
      simp only [encodeFields, blanks, List.map_cons, List.cons_append, List.append_assoc,
        BinaryMachine.right, BinaryMachine.initial, shiftConfig]
      exact BinaryTapeCongruence.padding q [] (ys.map some) (some b) 1 (M + 1)

/-- Linear combinations in `(n + 2)^D` are bounded by a larger exponent of `n + 2`. -/
theorem lin_add2_le_pow (a b D n : Nat) :
    a * (n + 2) ^ D + b ≤ (n + 2) ^ (D + a + b) := by
  have hn : 2 ≤ n + 2 := by omega
  have h1 : 1 ≤ (n + 2) ^ D := Nat.one_le_pow D (n + 2) (by omega)
  have hsum : a * (n + 2) ^ D + b ≤ (a + b) * (n + 2) ^ D := by
    rw [Nat.add_mul]
    nlinarith
  have hlt : a + b ≤ 2 ^ (a + b) := (Nat.lt_pow_self Nat.one_lt_two).le
  have hpow : 2 ^ (a + b) ≤ (n + 2) ^ (a + b) := Nat.pow_le_pow_left hn (a + b)
  calc a * (n + 2) ^ D + b ≤ (a + b) * (n + 2) ^ D := hsum
    _ ≤ (n + 2) ^ (a + b) * (n + 2) ^ D := Nat.mul_le_mul_right _ (le_trans hlt hpow)
    _ = (n + 2) ^ (D + a + b) := by rw [← Nat.pow_add]; ac_rfl

/-- Any `CorePolyTimeFn g` deciding `L` when given `x` paired with at least
`2 ^ ((|x| + 2) ^ D)` padding bits places `L` into `InBM_EXPTIME`. -/
theorem bmEXPTIME_of_corePolyTimeFn_on_expPolyPad {L : Word → Bool} (D : Nat) (g : Word → Word)
    (hg : CorePolyTimeFn g)
    (hspec : ∀ x pad : Word, 2 ^ ((x.length + 2) ^ D) ≤ pad.length →
      g (pairWord x pad) = [L x]) :
    InBM_EXPTIME L := by
  let prePad : Word → Word := fun x => pairWord x (List.replicate ((x.length + 2) ^ D) true)
  have hpreCore : CorePolyTimeFn prePad := by
    have hbd : CorePolyTimeFn (fun x => List.replicate ((x.length + 2) ^ D) true) :=
      (core_comp (core_polyBudget 1 D) (core_consBit true)).of_eq fun x => by
        simp [List.length_cons]
    exact (core_pair core_id hbd).of_eq fun _ => rfl
  have hpreBlock : PolyTimeBlockMap prePad :=
    bmPolyTimeFn_implies_polyTimeBlockMap ((corePolyTimeFn_iff_bmPolyTimeFn prePad).mp hpreCore)
  rcases hpreBlock with ⟨B, cp, kp, hBpos, _, hB⟩
  let g' : Word → Word := fun z => g (pairWord (fstWord (fstWord z)) (sndWord z))
  have hg'Core : CorePolyTimeFn g' :=
    core_comp hg (core_pair (core_fst_of core_fst) core_snd)
  have hg'BM : BMPolyTimeFn g' := (corePolyTimeFn_iff_bmPolyTimeFn g').mp hg'Core
  let f' : Word → Word := fun y => g' (pairWord y (List.replicate (1 * 2 ^ (1 * (y.length + 1))) true))
  have hf'Exp : BMExpTimeFn f' := bmExpTimeFn_of_poly_on_expPad hg'BM 1 1 (fun _ => rfl)
  rcases hf'Exp with ⟨pExp, cExp, kExp, hExpSpec⟩
  let preBlk : Block 1 := (prepFieldEntryBlock.seq B).seq (Block.atom 2)
  let prog : BinaryMachine.Program := preBlk.chainProgram pExp
  let K_tot := max (max D 1) kp
  let C_tot := 4 + cp * 10 ^ kp + cExp + 4 * kExp + 4
  refine ⟨prog, C_tot, K_tot, fun x => ?_⟩
  apply evaluate_eq_of_evalTransducer_singleton
  have hinst : Installed preBlk prog 0 (exits1 (preBlk.len + 2)) :=
    BinaryBlock.chainProgram_installed preBlk pExp
  have iPrep : Installed prepFieldEntryBlock prog 0 (exits1 prepFieldEntryBlock.len) := by
    have hL := hinst.seq_left (Or.inr (by simp [Block.atom]))
    simpa only [Nat.zero_add, entry_of_pos hBpos] using hL.seq_left (Or.inl Nat.zero_lt_one)
  have iB : Installed B prog prepFieldEntryBlock.len (exits1 (prepFieldEntryBlock.len + B.len)) := by
    have hL := hinst.seq_left (Or.inr (by simp [Block.atom]))
    simpa only [Nat.zero_add, Block.seq_len,
      entry_of_pos (show 0 < (Block.atom 2).len by simp [Block.atom])] using hL.seq_right
  have iAtom : Installed (Block.atom 2) prog (prepFieldEntryBlock.len + B.len)
      (exits1 (preBlk.len + 2)) := by
    simpa only [Nat.zero_add, preBlk, Block.seq_len] using hinst.seq_right
  obtain ⟨t1, ht1, c1, e1, hcfg1⟩ := prepFieldEntryBlock_exec iPrep x
  rw [exits1_app] at hcfg1
  obtain ⟨t2, M2, ht2, eB⟩ := hB ([] : List BinaryMachine.Symbol) 1 iB x
  rw [exits1_app] at eB
  obtain ⟨c2, e2, hcfg2⟩ := BinaryTapeCongruence.executes prog eB hcfg1.symm
  let rOut := encodeFields [prePad x] ++ blanks M2
  have eStep : Executes (BinaryMachine.step prog)
      (prepFieldEntryBlock.len + B.len, [], none, rOut) 1
      (preBlk.len + 2, BinaryMachine.right ([], none, rOut)) := by
    simpa [exits1_app, preBlk, Block.seq_len, Block.atom_len] using
      Block.atom_exec iAtom (t := ([], none, rOut)) (t' := BinaryMachine.right ([], none, rOut)) rfl
  obtain ⟨c3, e3, hcfg3⟩ := BinaryTapeCongruence.executes prog eStep hcfg2
  have hcfg3_y : BinaryMachine.toConfig c3 =
      BinaryMachine.toConfig (shiftConfig (preBlk.len + 2) (BinaryMachine.initial (prePad x))) :=
    hcfg3.symm.trans (toConfig_right_encodeFields_singleton (preBlk.len + 2) M2 (prePad x))
  have hall : Executes (BinaryMachine.step prog) (BinaryMachine.initial x) (t1 + t2 + 1) c3 :=
    execComp (execComp e1 e2) e3
  have hf'_eq : f' (prePad x) = [L x] := by
    dsimp only [f', g', prePad]
    rw [sndWord_pairWord, fstWord_pairWord, fstWord_pairWord]
    apply hspec
    rw [List.length_replicate, Nat.one_mul, Nat.one_mul, pairWord_length, List.length_replicate]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have htail := hExpSpec (prePad x)
  rw [hf'_eq] at htail
  have hpreLen_le : (prePad x).length + 1 ≤ 4 * (x.length + 2) ^ K_tot := by
    have hpD : (x.length + 2) ^ D ≤ (x.length + 2) ^ K_tot :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_left D 1) (le_max_left _ kp))
    have hp1 : x.length + 2 ≤ (x.length + 2) ^ K_tot := by
      simpa only [Nat.pow_one] using
        Nat.pow_le_pow_right (by omega) (le_trans (le_max_right D 1) (le_max_left _ kp))
    dsimp only [prePad]
    rw [pairWord_length, List.length_replicate]
    omega
  have hT_pre : t1 + t2 + 1 ≤ (4 + cp * 10 ^ kp) * (x.length + 2) ^ K_tot := by
    have hx10 : x.length + 10 ≤ 10 * (x.length + 2) := by omega
    have hp10 : (x.length + 10) ^ kp ≤ 10 ^ kp * (x.length + 2) ^ kp := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hx10 kp
    have hpkp : (x.length + 2) ^ kp ≤ (x.length + 2) ^ K_tot :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ kp)
    have h1 : 1 ≤ (x.length + 2) ^ K_tot := Nat.one_le_pow _ _ (by omega)
    have hmul : cp * (x.length + 10) ^ kp ≤ cp * 10 ^ kp * (x.length + 2) ^ K_tot := by
      have hm := Nat.mul_le_mul_left cp (le_trans hp10 (Nat.mul_le_mul_left _ hpkp))
      rwa [← Nat.mul_assoc] at hm
    rw [Nat.add_mul]
    omega
  have hpow_pre : (x.length + 2) ^ K_tot ≤ 2 ^ (C_tot * (x.length + 2) ^ K_tot) := by
    have h1 : (x.length + 2) ^ K_tot ≤ C_tot * (x.length + 2) ^ K_tot :=
      Nat.le_mul_of_pos_left _ (by dsimp only [C_tot]; omega)
    exact le_trans (Nat.lt_pow_self Nat.one_lt_two).le (Nat.pow_le_pow_right (by decide) h1)
  have hT_exp : cExp * 2 ^ (kExp * ((prePad x).length + 1)) ≤
      cExp * 2 ^ (C_tot * (x.length + 2) ^ K_tot) := by
    have hle : kExp * ((prePad x).length + 1) ≤ C_tot * (x.length + 2) ^ K_tot := by
      calc kExp * ((prePad x).length + 1)
          ≤ kExp * (4 * (x.length + 2) ^ K_tot) := Nat.mul_le_mul_left kExp hpreLen_le
        _ = (4 * kExp) * (x.length + 2) ^ K_tot := by ac_rfl
        _ ≤ C_tot * (x.length + 2) ^ K_tot :=
            Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
    exact Nat.mul_le_mul_left cExp (Nat.pow_le_pow_right (by decide) hle)
  have htot : (t1 + t2 + 1) + cExp * 2 ^ (kExp * ((prePad x).length + 1)) ≤
      C_tot * 2 ^ (C_tot * (x.length + 2) ^ K_tot) := by
    have hT_pre2 : t1 + t2 + 1 ≤
        (4 + cp * 10 ^ kp) * 2 ^ (C_tot * (x.length + 2) ^ K_tot) :=
      le_trans hT_pre (Nat.mul_le_mul_left _ hpow_pre)
    have hsplit : (4 + cp * 10 ^ kp) * 2 ^ (C_tot * (x.length + 2) ^ K_tot) +
        cExp * 2 ^ (C_tot * (x.length + 2) ^ K_tot) ≤
        C_tot * 2 ^ (C_tot * (x.length + 2) ^ K_tot) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
    omega
  exact chainTransducer_eval htot hall hcfg3_y htail

/-! ## Section 3: Bottom-Up Fixed-Point Memoization (`CF₂ ⊆ EXPTIME`) -/

/-! ### 3.1: Polynomial-Time Bit-Slice, Suffix Encoding, & Order-1 Table Primitives -/

private def takeDropStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let outRev := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: outRev)

private def takeDropBitsW (u w : Word) : Word :=
  u.foldl (fun a b => takeDropStep b a u) (pairWord w [])

/-- Drop `u.length` leading bits from `w` via `takeDropBitsW`. -/
def dropBitsW (u w : Word) : Word := fstWord (takeDropBitsW u w)

/-- Take `u.length` leading bits from `w` via `takeDropBitsW`. -/
def takeBitsW (u w : Word) : Word := (sndWord (takeDropBitsW u w)).reverse

private theorem takeDropStep_eq (u w outRev : Word) :
    u.foldl (fun a b => takeDropStep b a u) (pairWord w outRev) =
      pairWord (w.drop u.length) ((w.take u.length).reverse ++ outRev) := by
  suffices h : ∀ (xs : List Bool) (w outRev : Word),
      xs.foldl (fun a b => takeDropStep b a u) (pairWord w outRev) =
        pairWord (w.drop xs.length) ((w.take xs.length).reverse ++ outRev) from h u w outRev
  intro xs
  induction xs with
  | nil => intro w outRev; simp
  | cons b xs ih =>
      intro w outRev
      cases w with
      | nil =>
          have h1 : takeDropStep b (pairWord [] outRev) u = pairWord [] outRev := by
            simp [takeDropStep, fstWord_pairWord]
          rw [List.foldl_cons, h1, ih [] outRev]
          simp
      | cons hd tl =>
          have h1 : takeDropStep b (pairWord (hd :: tl) outRev) u = pairWord tl (hd :: outRev) := by
            simp [takeDropStep, fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, h1, ih tl (hd :: outRev)]
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

/-- Exact functional specification of `dropBitsW`. -/
theorem dropBitsW_eq (u w : Word) : dropBitsW u w = w.drop u.length := by
  dsimp only [dropBitsW, takeDropBitsW]
  rw [takeDropStep_eq, fstWord_pairWord]

/-- Exact functional specification of `takeBitsW`. -/
theorem takeBitsW_eq (u w : Word) : takeBitsW u w = w.take u.length := by
  dsimp only [takeBitsW, takeDropBitsW]
  rw [takeDropStep_eq, sndWord_pairWord, List.append_nil, List.reverse_reverse]

private theorem core_takeDropBitsW :
    CorePolyTimeFn (fun z => takeDropBitsW (fstWord z) (sndWord z)) := by
  let Inv : Word → Word → Prop := fun z acc =>
    ∃ rem outRev, acc = pairWord rem outRev ∧ rem.length + outRev.length ≤ (sndWord z).length
  let step : Bool → Word → Word → Word := fun b acc z => takeDropStep b acc (fstWord z)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let rem : Word → Word := fun p => fstWord (fstWord (sndWord p))
    let outRev : Word → Word := fun p => sndWord (fstWord (sndWord p))
    have hrem : CorePolyTimeFn rem := core_fst_of (core_fst_of core_snd)
    have hout : CorePolyTimeFn outRev := core_snd_of (core_fst_of core_snd)
    have hcons : CorePolyTimeFn (fun p => (rem p).headD false :: outRev p) :=
      (core_ite (core_comp core_headBit hrem)
        (core_consBit_of hout true) (core_consBit_of hout false)).of_eq fun p => by
        cases h : rem p with
        | nil => simp
        | cons b _ => cases b <;> simp
    have hpush : CorePolyTimeFn (fun p =>
        pairWord (rem p).tail ((rem p).headD false :: outRev p)) :=
      core_pair (core_tailW_of hrem) hcons
    exact (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd) hpush).of_eq fun _ => rfl
  exact (core_loopBits_bounded core_fst (core_pair core_snd (core_const [])) hstep Inv 2 1
    (fun z => ⟨sndWord z, [], rfl, by simp⟩)
    (fun z _ acc ⟨rem, outRev, hacc, hlen⟩ => by
      subst hacc
      have hsz : (sndWord z).length ≤ z.length := sndWord_length_le z
      have hbd : (pairWord rem outRev).length ≤ 2 * (z.length + 1) ^ 1 := by
        rw [pairWord_length, Nat.pow_one]
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, takeDropStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases hre : rem.isEmpty with
      | true => exact ⟨rem, outRev, rfl, hlen⟩
      | false =>
          have hpos : 0 < rem.length :=
            (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hre)
          refine ⟨rem.tail, rem.headD false :: outRev, rfl, ?_⟩
          simp only [List.length_tail, List.length_cons]
          omega)).of_eq fun _ => rfl

/-- Closure of `CorePolyTimeFn` under `dropBitsW`. -/
theorem core_dropBitsW_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => dropBitsW (f x) (g x)) :=
  (core_fst_of (core_comp core_takeDropBitsW (core_pair hf hg))).of_eq fun x => by
    dsimp only [dropBitsW]; rw [fstWord_pairWord, sndWord_pairWord]

/-- Closure of `CorePolyTimeFn` under `takeBitsW`. -/
theorem core_takeBitsW_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => takeBitsW (f x) (g x)) :=
  (core_comp core_rev (core_snd_of (core_comp core_takeDropBitsW (core_pair hf hg)))).of_eq
    fun x => by dsimp only [takeBitsW]; rw [fstWord_pairWord, sndWord_pairWord]

private def countTruesStep (b : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (if b then true :: out else out)

/-- Return a unary word of length equal to the number of `true` bits in `u`. -/
def countTruesW (u : Word) : Word :=
  sndWord (u.foldl (fun a b => countTruesStep b a u) (pairWord u []))

/-- The unary length of `countTruesW u` equals `u.count true`. -/
theorem countTruesW_length (u : Word) :
    (countTruesW u).length = u.count true := by
  dsimp only [countTruesW]
  suffices h : ∀ (xs rem acc : Word), xs.length ≤ rem.length →
      (xs.foldl (fun a b => countTruesStep b a u) (pairWord rem acc)) =
        pairWord (rem.drop xs.length) (List.replicate (xs.count true) true ++ acc) by
    have heq := congrArg (fun z => (sndWord z).length) (h u u [] le_rfl)
    simpa [sndWord_pairWord] using heq
  intro xs
  induction xs with
  | nil => intro rem acc _; simp
  | cons b xs ih =>
      intro rem acc hlen
      cases rem with
      | nil => simp at hlen
      | cons r rs =>
          cases b
          · have h1 : countTruesStep false (pairWord (r :: rs) acc) u = pairWord rs acc := by
              simp [countTruesStep, fstWord_pairWord, sndWord_pairWord]
            rw [List.foldl_cons, h1, ih rs acc (by simpa using hlen)]
            simp
          · have h1 : countTruesStep true (pairWord (r :: rs) acc) u =
                pairWord rs (true :: acc) := by
              simp [countTruesStep, fstWord_pairWord, sndWord_pairWord]
            rw [List.foldl_cons, h1, ih rs (true :: acc) (by simpa using hlen)]
            simp [List.replicate_succ']

private theorem core_countTruesW : CorePolyTimeFn countTruesW := by
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length
  let step : Bool → Word → Word → Word := fun b acc u => countTruesStep b acc u
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let rem : Word → Word := fun p => fstWord (fstWord (sndWord p))
    let out : Word → Word := fun p => sndWord (fstWord (sndWord p))
    have hrem : CorePolyTimeFn rem := core_fst_of (core_fst_of core_snd)
    have hout : CorePolyTimeFn out := core_snd_of (core_fst_of core_snd)
    exact (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_ite (core_comp core_headBit core_fst)
        (core_pair (core_tailW_of hrem) (core_consBit_of hout true))
        (core_pair (core_tailW_of hrem) hout))).of_eq fun p => by
      dsimp only [step, countTruesStep, rem, out]
      cases (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false =>
          cases h : fstWord p with
          | nil => simp
          | cons b _ => cases b <;> simp
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep Inv 2 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u b acc ⟨rem, out, hacc, hlen⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      dsimp only [step, countTruesStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      cases hre : rem.isEmpty with
      | true => exact ⟨rem, out, rfl, hlen⟩
      | false =>
          have hpos : 0 < rem.length :=
            (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hre)
          cases b
          · refine ⟨rem.tail, out, rfl, ?_⟩
            simp only [List.length_tail]; omega
          · refine ⟨rem.tail, true :: out, rfl, ?_⟩
            simp only [List.length_tail, List.length_cons]; omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Closure of `CorePolyTimeFn` under `countTruesW`. -/
theorem core_countTruesW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => countTruesW (f x)) :=
  core_comp core_countTruesW hf

private def encFixedSuffixStep (_ : Bool) (acc _ : Word) : Word :=
  let remU := fstWord acc
  let remW := fstWord (sndWord acc)
  let outRev := sndWord (sndWord acc)
  if remW.isEmpty then acc
  else if remU.isEmpty then pairWord [] (pairWord remW.tail (false :: outRev))
  else pairWord remU.tail (pairWord remW.tail (true :: outRev))

/-- Fixed-width (`w.length`) unary-prefix encoding of a suffix `u` of `w`. -/
def encFixedSuffixW (w u : Word) : Word :=
  (sndWord (sndWord (w.foldl (fun a b => encFixedSuffixStep b a w)
    (pairWord u (pairWord w []))))).reverse

private theorem encFixedSuffixStep_eq (w : Word) :
    ∀ (ys u remW outRev : Word), ys.length ≤ remW.length →
      ys.foldl (fun a b => encFixedSuffixStep b a w) (pairWord u (pairWord remW outRev)) =
        pairWord (u.drop ys.length) (pairWord (remW.drop ys.length)
          ((List.replicate (min u.length ys.length) true ++
            List.replicate (ys.length - u.length) false).reverse ++ outRev))
  | [], u, remW, outRev, _ => by simp
  | _ :: ys, u, [], _, hlen => by simp at hlen
  | b :: ys, [], d :: ws, outRev, hlen => by
      have h1 : encFixedSuffixStep b (pairWord [] (pairWord (d :: ws) outRev)) w =
          pairWord [] (pairWord ws (false :: outRev)) := by
        simp [encFixedSuffixStep, fstWord_pairWord, sndWord_pairWord]
      rw [List.foldl_cons, h1, encFixedSuffixStep_eq w ys [] ws (false :: outRev) (by simpa using hlen)]
      simp [List.replicate_succ]
  | b :: ys, c :: us, d :: ws, outRev, hlen => by
      have h1 : encFixedSuffixStep b (pairWord (c :: us) (pairWord (d :: ws) outRev)) w =
          pairWord us (pairWord ws (true :: outRev)) := by
        simp [encFixedSuffixStep, fstWord_pairWord, sndWord_pairWord]
      rw [List.foldl_cons, h1, encFixedSuffixStep_eq w ys us ws (true :: outRev) (by simpa using hlen)]
      simp [List.replicate_succ, List.reverse_cons, List.append_assoc]

/-- Explicit value of `encFixedSuffixW w u` when `u.length ≤ w.length`. -/
theorem encFixedSuffixW_eq {w u : Word} (hle : u.length ≤ w.length) :
    encFixedSuffixW w u =
      List.replicate u.length true ++ List.replicate (w.length - u.length) false := by
  dsimp only [encFixedSuffixW]
  rw [encFixedSuffixStep_eq w w u w [] le_rfl, sndWord_pairWord, sndWord_pairWord,
    List.append_nil, List.reverse_reverse, Nat.min_eq_left hle]

/-- `encFixedSuffixW w u` always has exact bit length `w.length`. -/
theorem encFixedSuffixW_length (w u : Word) :
    (encFixedSuffixW w u).length = w.length := by
  dsimp only [encFixedSuffixW]
  rw [encFixedSuffixStep_eq w w u w [] le_rfl, sndWord_pairWord, sndWord_pairWord,
    List.length_reverse, List.length_append, List.length_nil, Nat.add_zero, List.length_reverse,
    List.length_append, List.length_replicate, List.length_replicate]
  omega

private theorem core_encFixedSuffixW :
    CorePolyTimeFn (fun z => encFixedSuffixW (fstWord z) (sndWord z)) := by
  let Inv : Word → Word → Prop := fun z acc =>
    ∃ remU remW outRev, acc = pairWord remU (pairWord remW outRev) ∧
      remU.length ≤ (sndWord z).length ∧ remW.length + outRev.length ≤ (fstWord z).length
  let step : Bool → Word → Word → Word := fun b acc z => encFixedSuffixStep b acc (fstWord z)
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let remU : Word → Word := fun p => fstWord (fstWord (sndWord p))
    let remW : Word → Word := fun p => fstWord (sndWord (fstWord (sndWord p)))
    let outRev : Word → Word := fun p => sndWord (sndWord (fstWord (sndWord p)))
    have hU : CorePolyTimeFn remU := core_fst_of (core_fst_of core_snd)
    have hW : CorePolyTimeFn remW := core_fst_of (core_snd_of (core_fst_of core_snd))
    have hO : CorePolyTimeFn outRev := core_snd_of (core_snd_of (core_fst_of core_snd))
    exact (core_iteBool (core_isNil_of hW) (core_fst_of core_snd)
      (core_iteBool (core_isNil_of hU)
        (core_pair (core_const []) (core_pair (core_tailW_of hW) (core_consBit_of hO false)))
        (core_pair (core_tailW_of hU) (core_pair (core_tailW_of hW) (core_consBit_of hO true))))).of_eq
      fun _ => rfl
  have hloop := core_loopBits_bounded core_fst
    (core_pair core_snd (core_pair core_fst (core_const []))) hstep Inv 6 1
    (fun z => ⟨sndWord z, fstWord z, [], rfl, le_rfl, by simp⟩)
    (fun z _ acc ⟨remU, remW, outRev, hacc, hU, hWO⟩ => by
      subst hacc
      have hf := fstWord_length_le z
      have hs := sndWord_length_le z
      have hbd : (pairWord remU (pairWord remW outRev)).length ≤ 6 * (z.length + 1) ^ 1 := by
        rw [pairWord_length, pairWord_length, Nat.pow_one]
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, encFixedSuffixStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases hWe : remW.isEmpty with
      | true => exact ⟨remU, remW, outRev, rfl, hU, hWO⟩
      | false =>
          have hWpos : 0 < remW.length :=
            (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hWe)
          cases hUe : remU.isEmpty with
          | true =>
              refine ⟨[], remW.tail, false :: outRev, rfl, Nat.zero_le _, ?_⟩
              simp only [List.length_tail, List.length_cons]
              omega
          | false =>
              refine ⟨remU.tail, remW.tail, true :: outRev, rfl, ?_, ?_⟩
              · simp only [List.length_tail]; omega
              · simp only [List.length_tail, List.length_cons]; omega)
  exact (core_comp core_rev (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Closure of `CorePolyTimeFn` under `encFixedSuffixW`. -/
theorem core_encFixedSuffixW_of {fw fu : Word → Word}
    (hw : CorePolyTimeFn fw) (hu : CorePolyTimeFn fu) :
    CorePolyTimeFn (fun x => encFixedSuffixW (fw x) (fu x)) :=
  (core_comp core_encFixedSuffixW (core_pair hw hu)).of_eq fun x => by
    rw [fstWord_pairWord, sndWord_pairWord]

/-- Decode a fixed-width suffix representation back into a suffix of `w`. -/
def decFixedSuffixW (w bits : Word) : Word :=
  (takeBitsW (countTruesW bits) w.reverse).reverse

private theorem reverse_take_eq_drop : ∀ (w : Word) (k : Nat),
    (w.reverse.take k).reverse = w.drop (w.length - k) := by
  intro w k
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_take, List.length_drop]
    omega
  intro i hi1 hi2
  simp only [List.length_reverse, List.length_take] at hi1
  have hik : i < min k w.length := hi1
  have hk_min : min k w.length ≤ w.length := Nat.min_le_right k w.length
  have hi_w : w.length - min k w.length + i < w.length := by omega
  have hlen_sub : w.length - k = w.length - min k w.length := by omega
  rw [List.getElem_reverse]
  simp only [List.length_take, List.length_reverse]
  have hj : min k w.length - 1 - i < k := by omega
  have hj2 : min k w.length - 1 - i < w.reverse.length := by
    rw [List.length_reverse]; omega
  rw [List.getElem_take, List.getElem_reverse]
  simp only [List.getElem_drop]
  congr 1
  omega

/-- Explicit formula for `decFixedSuffixW w bits` as a suffix of `w`. -/
theorem decFixedSuffixW_eq (w bits : Word) :
    decFixedSuffixW w bits = w.drop (w.length - bits.count true) := by
  dsimp only [decFixedSuffixW]
  rw [takeBitsW_eq, countTruesW_length, reverse_take_eq_drop]

/-- Every output of `decFixedSuffixW w bits` is a suffix of `w`. -/
theorem isSuffixOf_decFixedSuffixW (w bits : Word) :
    IsSuffixOf w (decFixedSuffixW w bits) := by
  rw [decFixedSuffixW_eq]
  exact ⟨w.length - bits.count true, Nat.sub_le _ _, rfl⟩

/-- `decFixedSuffixW w` left-inverts `encFixedSuffixW w` on every suffix of `w`. -/
theorem decFixedSuffixW_encFixedSuffixW {w u : Word} (h : IsSuffixOf w u) :
    decFixedSuffixW w (encFixedSuffixW w u) = u := by
  rcases h with ⟨j, hj, rfl⟩
  have hlen : (w.drop j).length ≤ w.length := by rw [List.length_drop]; omega
  rw [decFixedSuffixW_eq, encFixedSuffixW_eq hlen]
  have hcnt : (List.replicate (w.drop j).length true ++
      List.replicate (w.length - (w.drop j).length) false).count true = (w.drop j).length := by
    rw [List.count_append, List.count_replicate, List.count_replicate]
    simp
  rw [hcnt, List.length_drop]
  congr 1
  omega

/-- Closure of `CorePolyTimeFn` under `decFixedSuffixW`. -/
theorem core_decFixedSuffixW_of {fw fb : Word → Word}
    (hw : CorePolyTimeFn fw) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => decFixedSuffixW (fw x) (fb x)) :=
  core_comp core_rev (core_takeBitsW_of (core_countTruesW_of hb) (core_comp core_rev hw))

private def repFalseStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (false :: out)

/-- Build a word of `false` bits with length equal to `u.length`. -/
def repFalseW (u : Word) : Word :=
  sndWord (u.foldl (fun a b => repFalseStep b a u) (pairWord u []))

/-- `repFalseW u` equals `List.replicate u.length false`. -/
theorem repFalseW_eq (u : Word) : repFalseW u = List.replicate u.length false := by
  dsimp only [repFalseW]
  suffices h : ∀ (ys rem out : Word), ys.length ≤ rem.length →
      ys.foldl (fun a b => repFalseStep b a u) (pairWord rem out) =
        pairWord (rem.drop ys.length) (List.replicate ys.length false ++ out) by
    rw [h u u [] le_rfl, sndWord_pairWord, List.append_nil]
  intro ys
  induction ys with
  | nil => intro rem out _; simp
  | cons b ys ih =>
      intro rem out hlen
      cases rem with
      | nil => simp at hlen
      | cons r rs =>
          have h1 : repFalseStep b (pairWord (r :: rs) out) u = pairWord rs (false :: out) := by
            simp [repFalseStep, fstWord_pairWord, sndWord_pairWord]
          rw [List.foldl_cons, h1, ih rs (false :: out) (by simpa using hlen)]
          simp [List.replicate_succ', List.append_assoc]

/-- Closure of `CorePolyTimeFn` under `repFalseW`. -/
theorem core_repFalseW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => repFalseW (f x)) := by
  have hbase : CorePolyTimeFn repFalseW := by
    let Inv : Word → Word → Prop := fun u acc =>
      ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length
    let step : Bool → Word → Word → Word := fun b acc u => repFalseStep b acc u
    have hstep : CorePolyTimeFn (fun p =>
        step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      let rem : Word → Word := fun p => fstWord (fstWord (sndWord p))
      let out : Word → Word := fun p => sndWord (fstWord (sndWord p))
      have hrem : CorePolyTimeFn rem := core_fst_of (core_fst_of core_snd)
      have hout : CorePolyTimeFn out := core_snd_of (core_fst_of core_snd)
      exact (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd)
        (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq fun _ => rfl
    have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep Inv 2 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u _ acc ⟨rem, out, hacc, hlen⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        dsimp only [step, repFalseStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        cases hre : rem.isEmpty with
        | true => exact ⟨rem, out, rfl, hlen⟩
        | false =>
            have hpos : 0 < rem.length :=
              (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hre)
            refine ⟨rem.tail, false :: out, rfl, ?_⟩
            simp only [List.length_tail, List.length_cons]
            omega)
    exact (core_snd_of hloop).of_eq fun _ => rfl
  exact core_comp hbase hf

/-! ### 3.2: Suffix Environments, Fixed-Width Order-1 Tables, & `evalCF2ExprW` -/

/-- Word encoding of a base-type value for order-2 memoization. -/
def encCFVal2 : (τ : CFBaseTy) → τ.denote → Word
  | .word, v => v
  | .bool, b => [b]

/-- Word encoding of a base-type environment for order-2 memoization. -/
def encCFEnv2 : {Γ : List CFBaseTy} → CFEnv Γ → Word
  | [], .nil => []
  | τ :: _, .cons v tl => pairWord (encCFVal2 τ v) (encCFEnv2 tl)

/-- Injectivity of `encCFVal2`. -/
theorem encCFVal2_inj : ∀ (τ : CFBaseTy) (a b : τ.denote),
    encCFVal2 τ a = encCFVal2 τ b → a = b
  | .word, _, _, h => h
  | .bool, a, b, h => by simpa [encCFVal2] using h

/-- Injectivity of `encCFEnv2`. -/
theorem encCFEnv2_inj : ∀ {Γ : List CFBaseTy} {ρ₁ ρ₂ : CFEnv Γ},
    encCFEnv2 ρ₁ = encCFEnv2 ρ₂ → ρ₁ = ρ₂
  | [], .nil, .nil, _ => rfl
  | τ :: _, .cons v₁ t₁, .cons v₂ t₂, h => by
      have hp := pairWord_inj.mp (by simpa [encCFEnv2] using h)
      have hv := encCFVal2_inj τ v₁ v₂ hp.1
      have ht := encCFEnv2_inj hp.2
      subst hv; subst ht; rfl

/-- Word encoding of `Option τ.denote` (`[]` for `none`, tagged pair for `some`). -/
def encCFOption2 (τ : CFBaseTy) : Option τ.denote → Word
  | none => []
  | some v => pairWord [true] (encCFVal2 τ v)

/-- `pairWord a b` is never empty. -/
theorem pairWord_isEmpty_false2 (a b : Word) : (pairWord a b).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, pairWord_length]
  omega

/-- Project the `i`-th encoded field from `encCFEnv2 ρ`. -/
def envProjWord2 : (Γ : List CFBaseTy) → Fin Γ.length → Word → Word
  | _ :: _, ⟨0, _⟩, u => fstWord u
  | _ :: Γ, ⟨i + 1, hi⟩, u => envProjWord2 Γ ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (sndWord u)

/-- Correctness of `envProjWord2` on `encCFEnv2 ρ`. -/
theorem envProjWord2_enc :
    ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ) (i : Fin Γ.length),
      envProjWord2 Γ i (encCFEnv2 ρ) = encCFVal2 Γ[i] (ρ.get i)
  | _ :: _, .cons _ _, ⟨0, _⟩ => by simp [envProjWord2, encCFEnv2, fstWord_pairWord]; rfl
  | _ :: Γ, .cons _ tl, ⟨i + 1, hi⟩ => by
      simp only [envProjWord2, encCFEnv2, CFEnv.get, sndWord_pairWord]
      exact envProjWord2_enc tl ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- `envProjWord2 Γ i` is in `CorePolyTimeFn`. -/
theorem core_envProjWord2 :
    ∀ (Γ : List CFBaseTy) (i : Fin Γ.length), CorePolyTimeFn (envProjWord2 Γ i)
  | _ :: _, ⟨0, _⟩ => core_fst
  | _ :: Γ, ⟨i + 1, hi⟩ =>
      (core_comp (core_envProjWord2 Γ ⟨i, Nat.lt_of_succ_lt_succ hi⟩) core_snd).of_eq fun _ => rfl

/-- Reverse `k` nested `pairWord` levels onto `acc`. -/
def revPairsOnto : Nat → Word → Word → Word
  | 0, _, acc => acc
  | k + 1, cur, acc => revPairsOnto k (sndWord cur) (pairWord (fstWord cur) acc)

/-- Closure of `CorePolyTimeFn` under `revPairsOnto k`. -/
theorem core_revPairsOnto_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    ∀ k : Nat, CorePolyTimeFn (fun x => revPairsOnto k (f x) (g x))
  | 0 => hg.of_eq fun _ => rfl
  | k + 1 =>
      (core_revPairsOnto_of (core_snd_of hf) (core_pair (core_fst_of hf) hg) k).of_eq
        fun _ => rfl

/-- Bit width of one fixed-width `Option τ.denote` slot relative to input `w`. -/
def optValWidth (w : Word) : CFBaseTy → Nat
  | .bool => 2
  | .word => w.length + 1

/-- Unary witness word of length `optValWidth w τ`. -/
def optValWidthW (w : Word) : CFBaseTy → Word
  | .bool => [true, true]
  | .word => true :: w

/-- `(optValWidthW w τ).length = optValWidth w τ`. -/
theorem optValWidthW_length (w : Word) (τ : CFBaseTy) :
    (optValWidthW w τ).length = optValWidth w τ := by
  cases τ <;> rfl

/-- Upper bound `optValWidth w τ ≤ w.length + 2`. -/
theorem optValWidth_le (w : Word) (τ : CFBaseTy) : optValWidth w τ ≤ w.length + 2 := by
  cases τ <;> simp only [optValWidth] <;> omega

/-- Closure of `CorePolyTimeFn` under `optValWidthW`. -/
theorem core_optValWidthW_of {fw : Word → Word} (hw : CorePolyTimeFn fw) (τ : CFBaseTy) :
    CorePolyTimeFn (fun x => optValWidthW (fw x) τ) := by
  cases τ
  · exact core_const [true, true]
  · exact core_consBit_of hw true

/-- Suffix invariant for `Option τ.denote` values. -/
def IsSuffixOptVal (w : Word) (τ : CFBaseTy) : Option τ.denote → Prop
  | none => True
  | some v => IsSuffixVal w τ v

/-- Fixed-width bit encoding of `Option τ.denote`. -/
def encOptVal (w : Word) : (τ : CFBaseTy) → Option τ.denote → Word
  | τ, none => List.replicate (optValWidth w τ) false
  | .bool, some b => [true, b]
  | .word, some u => true :: encFixedSuffixW w u

/-- Decode a fixed-width bit slice into `Option τ.denote`. -/
def decOptVal (w : Word) : (τ : CFBaseTy) → Word → Option τ.denote
  | .bool, true :: b :: _ => some b
  | .bool, _ => none
  | .word, true :: rest => some (decFixedSuffixW w rest)
  | .word, _ => none

/-- Length invariant for `encOptVal w τ o`. -/
theorem encOptVal_length (w : Word) :
    ∀ (τ : CFBaseTy) (o : Option τ.denote),
      (encOptVal w τ o).length = optValWidth w τ
  | _, none => List.length_replicate
  | .bool, some _ => rfl
  | .word, some u => by simp [encOptVal, optValWidth, encFixedSuffixW_length]

/-- Every output of `decOptVal` satisfies `IsSuffixOptVal`. -/
theorem decOptVal_isSuffix (w : Word) :
    ∀ (τ : CFBaseTy) (bits : Word), IsSuffixOptVal w τ (decOptVal w τ bits)
  | .bool, [] => trivial
  | .bool, false :: _ => trivial
  | .bool, [true] => trivial
  | .bool, true :: _ :: _ => trivial
  | .word, [] => trivial
  | .word, false :: _ => trivial
  | .word, true :: rest => isSuffixOf_decFixedSuffixW w rest

/-- `decOptVal w τ` left-inverts `encOptVal w τ` on suffix-bounded options. -/
theorem decOptVal_encOptVal {w : Word} :
    ∀ (τ : CFBaseTy) (o : Option τ.denote),
      IsSuffixOptVal w τ o → decOptVal w τ (encOptVal w τ o) = o
  | .bool, none, _ => rfl
  | .word, none, _ => rfl
  | .bool, some _, _ => rfl
  | .word, some u, hu => by
      dsimp only [encOptVal, decOptVal]
      rw [decFixedSuffixW_encFixedSuffixW hu]

/-- Word-level fixed-width encoder for encoded `Option τ.denote` values. -/
def encOptValW (w : Word) (τ : CFBaseTy) (r : Word) : Word :=
  if r.isEmpty then repFalseW (optValWidthW w τ)
  else match τ with
    | .bool => [true, (sndWord r).headD false]
    | .word => true :: encFixedSuffixW w (sndWord r)

/-- Semantic specification of `encOptValW`. -/
theorem encOptValW_eq (w : Word) :
    ∀ (τ : CFBaseTy) (o : Option τ.denote),
      encOptValW w τ (encCFOption2 τ o) = encOptVal w τ o
  | τ, none => by simp [encOptValW, encCFOption2, repFalseW_eq, optValWidthW_length, encOptVal]
  | .bool, some b => by
      simp [encOptValW, encCFOption2, pairWord_isEmpty_false2, sndWord_pairWord, encCFVal2,
        encOptVal]
  | .word, some u => by
      simp [encOptValW, encCFOption2, pairWord_isEmpty_false2, sndWord_pairWord, encCFVal2,
        encOptVal]

/-- Closure of `CorePolyTimeFn` under `encOptValW`. -/
theorem core_encOptValW_of {fw fr : Word → Word}
    (hw : CorePolyTimeFn fw) (hr : CorePolyTimeFn fr) (τ : CFBaseTy) :
    CorePolyTimeFn (fun x => encOptValW (fw x) τ (fr x)) := by
  have hnone := core_repFalseW_of (core_optValWidthW_of hw τ)
  cases τ with
  | bool =>
      have hsome : CorePolyTimeFn (fun x => [true, (sndWord (fr x)).headD false]) :=
        core_consBit_of
          ((core_ite (core_comp core_headBit (core_snd_of hr))
            (core_const [true]) (core_const [false])).of_eq fun x => by
            cases h : sndWord (fr x) with
            | nil => simp
            | cons b _ => cases b <;> simp)
          true
      exact (core_iteBool (core_isNil_of hr) hnone hsome).of_eq fun _ => rfl
  | word =>
      have hsome : CorePolyTimeFn (fun x => true :: encFixedSuffixW (fw x) (sndWord (fr x))) :=
        core_consBit_of (core_encFixedSuffixW_of hw (core_snd_of hr)) true
      exact (core_iteBool (core_isNil_of hr) hnone hsome).of_eq fun _ => rfl

/-- Word-level decoder from fixed-width bit slices to `encCFOption2`. -/
def decOptValW (w : Word) (τ : CFBaseTy) (bits : Word) : Word :=
  match τ, bits with
  | .bool, true :: b :: _ => pairWord [true] [b]
  | .bool, _ => []
  | .word, true :: rest => pairWord [true] (decFixedSuffixW w rest)
  | .word, _ => []

/-- Semantic specification of `decOptValW`. -/
theorem decOptValW_eq (w : Word) :
    ∀ (τ : CFBaseTy) (bits : Word),
      decOptValW w τ bits = encCFOption2 τ (decOptVal w τ bits)
  | .bool, [] => rfl
  | .bool, false :: _ => rfl
  | .bool, [true] => rfl
  | .bool, true :: _ :: _ => rfl
  | .word, [] => rfl
  | .word, false :: _ => rfl
  | .word, true :: _ => rfl

/-- Closure of `CorePolyTimeFn` under `decOptValW`. -/
theorem core_decOptValW_of {fw fb : Word → Word}
    (hw : CorePolyTimeFn fw) (hb : CorePolyTimeFn fb) (τ : CFBaseTy) :
    CorePolyTimeFn (fun x => decOptValW (fw x) τ (fb x)) := by
  cases τ with
  | bool =>
      have htlHead : CorePolyTimeFn (fun x => [((fb x).tail.headD false)]) :=
        (core_ite (core_comp core_headBit (core_tailW_of hb))
          (core_const [true]) (core_const [false])).of_eq fun x => by
          cases h : (fb x).tail with | nil => simp | cons b _ => cases b <;> simp
      have hsome := core_pair (core_const [true]) htlHead
      have hcond : CorePolyTimeFn (fun x =>
          if (fb x).headD false then if !(fb x).tail.isEmpty then [true] else [false]
          else [false]) :=
        (core_ite (core_comp core_headBit hb)
          (core_iteBool (core_isNil_of (core_tailW_of hb)) (core_const [false]) (core_const [true]))
          (core_const [false])).of_eq fun x => by
          cases h : fb x with
          | nil => simp
          | cons b bs =>
              cases b
              · simp
              · cases bs <;> simp
      exact (core_ite hcond hsome (core_const [])).of_eq fun x => by
        cases h : fb x with
        | nil => simp [decOptValW]
        | cons b bs =>
            cases b
            · simp [decOptValW]
            · cases bs <;> simp [decOptValW]
  | word =>
      have hsome := core_pair (core_const [true])
        (core_decFixedSuffixW_of hw (core_tailW_of hb))
      exact (core_ite (core_comp core_headBit hb) hsome (core_const [])).of_eq fun x => by
        cases h : fb x with
        | nil => simp [decOptValW]
        | cons b bs => cases b <;> simp [decOptValW]

/-- Canonical list of all suffixes of `w`, ordered from longest (`w`) to `[]`. -/
def suffixList2 : Word → List Word
  | [] => [[]]
  | b :: ws => (b :: ws) :: suffixList2 ws

/-- `suffixList2 w` has length `w.length + 1`. -/
theorem suffixList2_length (w : Word) : (suffixList2 w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [suffixList2, ih]

/-- Membership in `suffixList2 w` characterizes `IsSuffixOf w`. -/
theorem mem_suffixList2_iff {w u : Word} :
    u ∈ suffixList2 w ↔ IsSuffixOf w u := by
  constructor
  · intro h
    induction w with
    | nil =>
        simp only [suffixList2, List.mem_singleton] at h
        subst h
        exact isSuffixOf_nil []
    | cons b ws ih =>
        simp only [suffixList2, List.mem_cons] at h
        rcases h with rfl | hmem
        · exact isSuffixOf_self _
        · rcases ih hmem with ⟨j, hj, rfl⟩
          exact ⟨j + 1, Nat.succ_le_succ hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    induction w generalizing j with
    | nil =>
        have : j = 0 := Nat.le_zero.mp hj
        subst this
        simp [suffixList2]
    | cons b ws ih =>
        cases j with
        | zero => simp [suffixList2]
        | succ j' =>
            simp only [suffixList2, List.mem_cons, List.drop_succ_cons]
            exact Or.inr (ih j' (Nat.le_of_succ_le_succ hj))

private theorem suffixList2_length_le_of_mem {w u : Word} (h : u ∈ suffixList2 w) :
    u.length ≤ w.length := by
  rcases mem_suffixList2_iff.mp h with ⟨j, _, rfl⟩
  rw [List.length_drop]
  omega

/-- `suffixList2 w` has no duplicate words. -/
theorem suffixList2_nodup (w : Word) : (suffixList2 w).Nodup := by
  induction w with
  | nil => simp [suffixList2]
  | cons b ws ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      have hlen := suffixList2_length_le_of_mem hmem
      simp only [List.length_cons] at hlen
      omega

/-- Canonical enumeration of all suffix environments in `CFEnv Γ` over `w`. -/
def suffixEnvList2 (w : Word) : (Γ : List CFBaseTy) → List (CFEnv Γ)
  | [] => [.nil]
  | .bool :: Γ =>
      (suffixEnvList2 w Γ).map (.cons false) ++ (suffixEnvList2 w Γ).map (.cons true)
  | .word :: Γ =>
      (suffixList2 w).flatMap fun u => (suffixEnvList2 w Γ).map (.cons u)

/-- Polynomial bound `(suffixEnvList2 w Γ).length ≤ (w.length + 2) ^ Γ.length`. -/
theorem suffixEnvList2_length (w : Word) :
    ∀ Γ : List CFBaseTy, (suffixEnvList2 w Γ).length ≤ (w.length + 2) ^ Γ.length
  | [] => by simp [suffixEnvList2]
  | .bool :: Γ => by
      have ih := suffixEnvList2_length w Γ
      simp only [suffixEnvList2, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ]
      nlinarith
  | .word :: Γ => by
      have ih := suffixEnvList2_length w Γ
      have hs : (suffixList2 w).length = w.length + 1 := suffixList2_length w
      have hflat : ((suffixList2 w).flatMap fun u =>
            (suffixEnvList2 w Γ).map (CFEnv.cons (τ := .word) u)).length =
          (suffixList2 w).length * (suffixEnvList2 w Γ).length := by
        induction suffixList2 w with
        | nil => simp
        | cons _ _ ihl =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
            rw [ihl]
            ring
      simp only [suffixEnvList2, List.length_cons, Nat.pow_succ]
      rw [hflat, hs]
      nlinarith

/-- Membership in `suffixEnvList2 w Γ` characterizes `IsSuffixEnv w`. -/
theorem mem_suffixEnvList2_iff {w : Word} :
    ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ), ρ ∈ suffixEnvList2 w Γ ↔ IsSuffixEnv w ρ
  | [], .nil => by simp [suffixEnvList2, IsSuffixEnv]
  | .bool :: Γ, .cons b tl => by
      simp only [suffixEnvList2, List.mem_append, List.mem_map, IsSuffixEnv]
      constructor
      · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩) <;> cases h <;> exact (mem_suffixEnvList2_iff tl).mp ht
      · intro htl
        cases b
        · exact Or.inl ⟨tl, (mem_suffixEnvList2_iff tl).mpr htl, rfl⟩
        · exact Or.inr ⟨tl, (mem_suffixEnvList2_iff tl).mpr htl, rfl⟩
  | .word :: Γ, .cons u tl => by
      simp only [suffixEnvList2, List.mem_flatMap, List.mem_map, IsSuffixEnv]
      constructor
      · rintro ⟨u', hu', ⟨t', ht', h⟩⟩
        cases h
        exact ⟨mem_suffixList2_iff.mp hu', (mem_suffixEnvList2_iff tl).mp ht'⟩
      · rintro ⟨hu, htl⟩
        exact ⟨u, mem_suffixList2_iff.mpr hu, tl, (mem_suffixEnvList2_iff tl).mpr htl, rfl⟩

/-- `suffixEnvList2 w Γ` has no duplicate environments. -/
theorem suffixEnvList2_nodup (w : Word) :
    ∀ Γ : List CFBaseTy, (suffixEnvList2 w Γ).Nodup
  | [] => by simp [suffixEnvList2]
  | .bool :: Γ => by
      have ih := suffixEnvList2_nodup w Γ
      refine List.nodup_append.mpr ⟨ih.map fun _ _ h => by cases h; rfl,
        ih.map fun _ _ h => by cases h; rfl, fun _ hx1 _ hx2 hxy => by
          simp only [List.mem_map] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, rfl⟩
          cases hxy⟩
  | .word :: Γ => by
      have ih := suffixEnvList2_nodup w Γ
      have hs := suffixList2_nodup w
      dsimp only [suffixEnvList2]
      refine List.nodup_flatMap.mpr ⟨fun u _ => ih.map fun _ _ h => by cases h; rfl, ?_⟩
      refine hs.imp ?_
      intro u₁ u₂ hne x hx₁ hx₂
      simp only [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      cases heq
      exact hne rfl

/-- Total bit width of the flat order-1 closure representation for type `fty` on input `w`. -/
def fnBitWidth (w : Word) (fty : CF1Ty) : Nat :=
  (suffixEnvList2 w fty.args).length * optValWidth w fty.ret

/-- Polynomial upper bound `fnBitWidth w fty ≤ (w.length + 2) ^ (fty.args.length + 1)`. -/
theorem fnBitWidth_le (w : Word) (fty : CF1Ty) :
    fnBitWidth w fty ≤ (w.length + 2) ^ (fty.args.length + 1) := by
  dsimp only [fnBitWidth]
  have h1 := suffixEnvList2_length w fty.args
  have h2 := optValWidth_le w fty.ret
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul h1 h2

/-- Unary witness word of length `(suffixEnvList2 w Γ).length`. -/
def suffixCountW (w : Word) : List CFBaseTy → Word
  | [] => [true]
  | .bool :: Γ => suffixCountW w Γ ++ suffixCountW w Γ
  | .word :: Γ => List.replicate ((w.length + 1) * (suffixCountW w Γ).length) true

/-- `(suffixCountW w Γ).length = (suffixEnvList2 w Γ).length`. -/
theorem suffixCountW_length (w : Word) :
    ∀ Γ : List CFBaseTy, (suffixCountW w Γ).length = (suffixEnvList2 w Γ).length
  | [] => rfl
  | .bool :: Γ => by
      simp [suffixCountW, suffixEnvList2, suffixCountW_length w Γ]
  | .word :: Γ => by
      simp only [suffixCountW, List.length_replicate, suffixEnvList2]
      rw [suffixCountW_length w Γ, ← suffixList2_length w]
      induction suffixList2 w with
      | nil => simp
      | cons _ _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [← ih]
          ring

/-- Closure of `CorePolyTimeFn` under `suffixCountW`. -/
theorem core_suffixCountW_of {fw : Word → Word} (hw : CorePolyTimeFn fw) :
    ∀ Γ : List CFBaseTy, CorePolyTimeFn (fun x => suffixCountW (fw x) Γ)
  | [] => core_const [true]
  | .bool :: Γ => core_append (core_suffixCountW_of hw Γ) (core_suffixCountW_of hw Γ)
  | .word :: Γ =>
      (core_unaryLenMul (core_consBit_of hw true) (core_suffixCountW_of hw Γ)).of_eq fun x => by
        simp [suffixCountW, List.length_cons]

/-- Unary witness word of length `fnBitWidth w fty`. -/
def fnBitWidthW (w : Word) (fty : CF1Ty) : Word :=
  List.replicate ((suffixCountW w fty.args).length * (optValWidthW w fty.ret).length) true

/-- `(fnBitWidthW w fty).length = fnBitWidth w fty`. -/
theorem fnBitWidthW_length (w : Word) (fty : CF1Ty) :
    (fnBitWidthW w fty).length = fnBitWidth w fty := by
  simp [fnBitWidthW, fnBitWidth, suffixCountW_length, optValWidthW_length]

/-- Closure of `CorePolyTimeFn` under `fnBitWidthW`. -/
theorem core_fnBitWidthW_of {fw : Word → Word} (hw : CorePolyTimeFn fw) (fty : CF1Ty) :
    CorePolyTimeFn (fun x => fnBitWidthW (fw x) fty) :=
  (core_unaryLenMul (core_suffixCountW_of hw fty.args) (core_optValWidthW_of hw fty.ret)).of_eq
    fun _ => rfl

/-- Generic fold over all suffix environments in `CFEnv Γ`. -/
def foldEnvsAux {α : Type} (w : Word) :
    (Γ : List CFBaseTy) → (CFEnv Γ → α → α) → α → α
  | [], leaf, acc => leaf .nil acc
  | .bool :: Γ, leaf, acc =>
      let acc1 := foldEnvsAux w Γ (fun tl a => leaf (.cons false tl) a) acc
      foldEnvsAux w Γ (fun tl a => leaf (.cons true tl) a) acc1
  | .word :: Γ, leaf, acc =>
      (suffixList2 w).foldl
        (fun a u => foldEnvsAux w Γ (fun tl a' => leaf (.cons u tl) a') a) acc

/-- `foldEnvsAux` equals `List.foldl` over `suffixEnvList2 w Γ`. -/
theorem foldEnvsAux_eq_foldl {α : Type} (w : Word) :
    ∀ (Γ : List CFBaseTy) (leaf : CFEnv Γ → α → α) (acc : α),
      foldEnvsAux w Γ leaf acc = (suffixEnvList2 w Γ).foldl (fun a e => leaf e a) acc
  | [], _, _ => rfl
  | .bool :: Γ, leaf, acc => by
      dsimp only [foldEnvsAux, suffixEnvList2]
      rw [List.foldl_append, List.foldl_map, List.foldl_map,
        foldEnvsAux_eq_foldl w Γ _ acc, foldEnvsAux_eq_foldl w Γ _ _]
  | .word :: Γ, leaf, acc => by
      dsimp only [foldEnvsAux, suffixEnvList2]
      rw [List.foldl_flatMap]
      induction suffixList2 w generalizing acc with
      | nil => simp
      | cons u us ih =>
          simp only [List.foldl_cons]
          rw [List.foldl_map, ← foldEnvsAux_eq_foldl w Γ _ acc]
          exact ih _

/-- Polynomial-time fold over all suffix environments in `CFEnv Γ`. -/
def foldEnvsW (wFn : Word → Word) (leafW : Word → Word → Word → Word) :
    (Γ : List CFBaseTy) → Word → Word → Word → Word
  | [], ctx, preW, acc => leafW ctx preW acc
  | .bool :: Γ, ctx, preW, acc =>
      let acc1 := foldEnvsW wFn leafW Γ ctx (pairWord [false] preW) acc
      foldEnvsW wFn leafW Γ ctx (pairWord [true] preW) acc1
  | .word :: Γ, ctx, preW, acc =>
      let w := wFn ctx
      (sndWord (sndWord ((true :: w).foldl (fun st _ =>
        let cnt := fstWord st
        let rem := fstWord (sndWord st)
        let curAcc := sndWord (sndWord st)
        if cnt.isEmpty then st
        else pairWord cnt.tail (pairWord rem.tail
          (foldEnvsW wFn leafW Γ ctx (pairWord rem preW) curAcc)))
        (pairWord (true :: w) (pairWord w acc)))))

/-- Run `foldEnvsW` over `Γ₀` starting from the empty prefix and reversing pairs at leaves. -/
def foldEnvsRunW (wFn : Word → Word) (Γ₀ : List CFBaseTy)
    (leafW : Word → Word → Word → Word) (ctx acc : Word) : Word :=
  foldEnvsW wFn (fun c pre a => leafW c (revPairsOnto Γ₀.length pre []) a) Γ₀ ctx [] acc

private theorem foldl_suffixList2_eq_w (stepFn : Word → Word → Word)
    (w : Word) (init : Word) :
    (suffixList2 w).foldl (fun a u => stepFn u a) init =
      sndWord (sndWord ((true :: w).foldl (fun st _ =>
        let cnt := fstWord st
        let rem := fstWord (sndWord st)
        let curAcc := sndWord (sndWord st)
        if cnt.isEmpty then st
        else pairWord cnt.tail (pairWord rem.tail (stepFn rem curAcc)))
        (pairWord (true :: w) (pairWord w init)))) := by
  suffices h : ∀ (ys cnt rem curAcc : Word),
      ys.length ≤ cnt.length → ys.length = rem.length + 1 →
      (suffixList2 rem).foldl (fun a u => stepFn u a) curAcc =
        sndWord (sndWord (ys.foldl (fun st _ =>
          let c := fstWord st
          let r := fstWord (sndWord st)
          let a := sndWord (sndWord st)
          if c.isEmpty then st
          else pairWord c.tail (pairWord r.tail (stepFn r a)))
          (pairWord cnt (pairWord rem curAcc)))) from
    h (true :: w) (true :: w) w init le_rfl (by simp)
  intro ys
  induction ys with
  | nil => intro _ _ _ _ heq; simp at heq
  | cons _ ys ih =>
      intro cnt rem curAcc hcnt hrem
      cases cnt with
      | nil => simp at hcnt
      | cons b cs =>
          cases rem with
          | nil =>
              have hys : ys = [] := by
                simp only [List.length_cons, List.length_nil] at hrem
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst hys
              simp [suffixList2, fstWord_pairWord, sndWord_pairWord]
          | cons d rs =>
              have h1 : (let c := fstWord (pairWord (b :: cs) (pairWord (d :: rs) curAcc));
                  let r := fstWord (sndWord (pairWord (b :: cs) (pairWord (d :: rs) curAcc)));
                  let a := sndWord (sndWord (pairWord (b :: cs) (pairWord (d :: rs) curAcc)));
                  if c.isEmpty then pairWord (b :: cs) (pairWord (d :: rs) curAcc)
                  else pairWord c.tail (pairWord r.tail (stepFn r a))) =
                  pairWord cs (pairWord rs (stepFn (d :: rs) curAcc)) := by
                simp [fstWord_pairWord, sndWord_pairWord]
              rw [suffixList2, List.foldl_cons, List.foldl_cons, h1]
              exact ih cs rs (stepFn (d :: rs) curAcc) (by simpa using hcnt) (by simpa using hrem)

private theorem foldEnvsW_eq_aux {α : Type} (wFn : Word → Word) (w : Word)
    (rel : α → Word → Prop) (Γ₀ : List CFBaseTy)
    (leafL : CFEnv Γ₀ → α → α) (leafW : Word → Word → Word → Word) (ctx : Word)
    (hw : wFn ctx = w)
    (hleaf : ∀ (ρ : CFEnv Γ₀) (a : α) (acc : Word),
      IsSuffixEnv w ρ → rel a acc →
      rel (leafL ρ a) (leafW ctx (encCFEnv2 ρ) acc)) :
    ∀ (Γ : List CFBaseTy) (k : Nat), k + Γ.length = Γ₀.length →
      ∀ (κ : CFEnv Γ → CFEnv Γ₀), (∀ ρ : CFEnv Γ, IsSuffixEnv w ρ → IsSuffixEnv w (κ ρ)) →
      ∀ (preW : Word), (∀ ρ : CFEnv Γ, revPairsOnto k preW (encCFEnv2 ρ) = encCFEnv2 (κ ρ)) →
      ∀ (f_leaf : CFEnv Γ → α → α), (∀ ρ a, f_leaf ρ a = leafL (κ ρ) a) →
      ∀ (a : α) (acc : Word), rel a acc →
        rel (foldEnvsAux w Γ f_leaf a)
          (foldEnvsW wFn (fun c pre ac => leafW c (revPairsOnto Γ₀.length pre []) ac) Γ ctx preW acc)
  | [], k, hk, κ, hκ, preW, hrev, f_leaf, hf, a, acc, hrel => by
      have hkEq : Γ₀.length = k := by simp only [List.length_nil, Nat.add_zero] at hk; exact hk.symm
      dsimp only [foldEnvsAux, foldEnvsW]
      rw [hf .nil a, hkEq]
      have h0 := hrev .nil
      simp only [encCFEnv2] at h0
      rw [h0]
      exact hleaf (κ .nil) a acc (hκ .nil trivial) hrel
  | .bool :: Γ, k, hk, κ, hκ, preW, hrev, f_leaf, hf, a, acc, hrel => by
      have hk' : (k + 1) + Γ.length = Γ₀.length := by
        simp only [List.length_cons] at hk; omega
      have hrev0 : ∀ ρ : CFEnv Γ, revPairsOnto (k + 1) (pairWord [false] preW) (encCFEnv2 ρ) =
          encCFEnv2 (κ (.cons false ρ)) := fun ρ => by
        dsimp only [revPairsOnto]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact hrev (.cons false ρ)
      have hrev1 : ∀ ρ : CFEnv Γ, revPairsOnto (k + 1) (pairWord [true] preW) (encCFEnv2 ρ) =
          encCFEnv2 (κ (.cons true ρ)) := fun ρ => by
        dsimp only [revPairsOnto]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact hrev (.cons true ρ)
      dsimp only [foldEnvsAux, foldEnvsW]
      have h1 := foldEnvsW_eq_aux wFn w rel Γ₀ leafL leafW ctx hw hleaf Γ (k + 1) hk'
        (fun tl => κ (.cons false tl)) (fun tl htl => hκ (.cons false tl) htl)
        (pairWord [false] preW) hrev0 (fun tl a' => f_leaf (.cons false tl) a')
        (fun tl a' => hf (.cons false tl) a') a acc hrel
      exact foldEnvsW_eq_aux wFn w rel Γ₀ leafL leafW ctx hw hleaf Γ (k + 1) hk'
        (fun tl => κ (.cons true tl)) (fun tl htl => hκ (.cons true tl) htl)
        (pairWord [true] preW) hrev1 (fun tl a' => f_leaf (.cons true tl) a')
        (fun tl a' => hf (.cons true tl) a') _ _ h1
  | .word :: Γ, k, hk, κ, hκ, preW, hrev, f_leaf, hf, a, acc, hrel => by
      have hk' : (k + 1) + Γ.length = Γ₀.length := by
        simp only [List.length_cons] at hk; omega
      dsimp only [foldEnvsAux, foldEnvsW]
      rw [hw]
      have hsub : ∀ (u : Word) (aCur : α) (accCur : Word),
          IsSuffixOf w u → rel aCur accCur →
          rel (foldEnvsAux w Γ (fun tl a' => f_leaf (.cons u tl) a') aCur)
            (foldEnvsW wFn (fun c pre ac => leafW c (revPairsOnto Γ₀.length pre []) ac)
              Γ ctx (pairWord u preW) accCur) := fun u aCur accCur hu ha =>
        foldEnvsW_eq_aux wFn w rel Γ₀ leafL leafW ctx hw hleaf Γ (k + 1) hk'
          (fun tl => κ (.cons u tl)) (fun tl htl => hκ (.cons u tl) ⟨hu, htl⟩)
          (pairWord u preW) (fun ρ => by
            dsimp only [revPairsOnto]
            rw [fstWord_pairWord, sndWord_pairWord]
            exact hrev (.cons u ρ))
          (fun tl a' => f_leaf (.cons u tl) a') (fun tl a' => hf (.cons u tl) a') aCur accCur ha
      let stepL : Word → α → α := fun u a' =>
        foldEnvsAux w Γ (fun tl a'' => f_leaf (.cons u tl) a'') a'
      let stepW : Word → Word → Word := fun u acc' =>
        foldEnvsW wFn (fun c pre ac => leafW c (revPairsOnto Γ₀.length pre []) ac)
          Γ ctx (pairWord u preW) acc'
      have hfoldl : ∀ (us : List Word) (aCur : α) (accCur : Word),
          (∀ u ∈ us, IsSuffixOf w u) → rel aCur accCur →
          rel (us.foldl (fun a' u => stepL u a') aCur)
            (us.foldl (fun acc' u => stepW u acc') accCur) := by
        intro us
        induction us with
        | nil => intro _ _ _ h; exact h
        | cons u us' ihl =>
            intro aCur accCur hus ha
            simp only [List.foldl_cons]
            exact ihl (stepL u aCur) (stepW u accCur)
              (fun u' hu' => hus u' (List.mem_cons_of_mem u hu'))
              (hsub u aCur accCur (hus u (List.mem_cons_self ..)) ha)
      rw [← foldl_suffixList2_eq_w stepW w acc]
      exact hfoldl (suffixList2 w) a acc (fun u hu => mem_suffixList2_iff.mp hu) hrel

/-- Correctness invariant transferring `foldEnvsAux` / `suffixEnvList2` folds to `foldEnvsRunW`. -/
theorem foldEnvsW_eq {α : Type} (wFn : Word → Word) (w : Word)
    (rel : α → Word → Prop) (Γ₀ : List CFBaseTy)
    (leafL : CFEnv Γ₀ → α → α) (leafW : Word → Word → Word → Word) (ctx : Word)
    (hw : wFn ctx = w)
    (hleaf : ∀ (ρ : CFEnv Γ₀) (a : α) (acc : Word),
      IsSuffixEnv w ρ → rel a acc →
      rel (leafL ρ a) (leafW ctx (encCFEnv2 ρ) acc))
    (a : α) (acc : Word) (ha : rel a acc) :
    rel ((suffixEnvList2 w Γ₀).foldl (fun a' e => leafL e a') a)
      (foldEnvsRunW wFn Γ₀ leafW ctx acc) := by
  rw [← foldEnvsAux_eq_foldl]
  exact foldEnvsW_eq_aux wFn w rel Γ₀ leafL leafW ctx hw hleaf Γ₀ 0 (Nat.zero_add _)
    id (fun _ h => h) [] (fun _ => rfl) leafL (fun _ _ => rfl) a acc ha

/-- Additive polynomial output-length bound for `foldEnvsW`. -/
theorem foldEnvsW_add_bound (wFn : Word → Word) (hwLe : ∀ ctx, (wFn ctx).length ≤ ctx.length)
    (leafW : Word → Word → Word → Word) (Cl Dl : Nat)
    (hleafBd : ∀ ctx pre acc, (leafW ctx pre acc).length ≤ acc.length + Cl * (ctx.length + 1) ^ Dl) :
    ∀ (Γ : List CFBaseTy), ∃ Cg Dg : Nat, ∀ (ctx pre acc : Word),
      (foldEnvsW wFn leafW Γ ctx pre acc).length ≤ acc.length + Cg * (ctx.length + 1) ^ Dg
  | [] => ⟨Cl, Dl, hleafBd⟩
  | .bool :: Γ => by
      rcases foldEnvsW_add_bound wFn hwLe leafW Cl Dl hleafBd Γ with ⟨Cg, Dg, ih⟩
      refine ⟨2 * Cg, Dg, fun ctx pre acc => ?_⟩
      dsimp only [foldEnvsW]
      have h1 := ih ctx (pairWord [false] pre) acc
      have h2 := ih ctx (pairWord [true] pre)
        (foldEnvsW wFn leafW Γ ctx (pairWord [false] pre) acc)
      rw [Nat.two_mul, Nat.add_mul]
      omega
  | .word :: Γ => by
      rcases foldEnvsW_add_bound wFn hwLe leafW Cl Dl hleafBd Γ with ⟨Cg, Dg, ih⟩
      refine ⟨Cg, Dg + 1, fun ctx pre acc => ?_⟩
      dsimp only [foldEnvsW]
      suffices hfold : ∀ (xs cnt rem curAcc : Word),
          (sndWord (sndWord (xs.foldl (fun st _ =>
            let c := fstWord st
            let r := fstWord (sndWord st)
            let a := sndWord (sndWord st)
            if c.isEmpty then st
            else pairWord c.tail (pairWord r.tail (foldEnvsW wFn leafW Γ ctx (pairWord r pre) a)))
            (pairWord cnt (pairWord rem curAcc))))).length ≤
          curAcc.length + xs.length * (Cg * (ctx.length + 1) ^ Dg) by
        have hf := hfold (true :: wFn ctx) (true :: wFn ctx) (wFn ctx) acc
        have hw1 : (true :: wFn ctx).length ≤ ctx.length + 1 := by
          simp only [List.length_cons]; have := hwLe ctx; omega
        have hmul := Nat.mul_le_mul_right (Cg * (ctx.length + 1) ^ Dg) hw1
        have heq : (ctx.length + 1) * (Cg * (ctx.length + 1) ^ Dg) =
            Cg * (ctx.length + 1) ^ (Dg + 1) := by
          rw [Nat.pow_succ]; ring
        exact le_trans hf (heq ▸ Nat.add_le_add_left hmul acc.length)
      intro xs
      induction xs with
      | nil => intro cnt rem curAcc; simp [sndWord_pairWord]
      | cons _ xs ihl =>
          intro cnt rem curAcc
          rw [List.foldl_cons]
          cases cnt with
          | nil =>
              have h1 : (let c := fstWord (pairWord [] (pairWord rem curAcc));
                  let r := fstWord (sndWord (pairWord [] (pairWord rem curAcc)));
                  let a := sndWord (sndWord (pairWord [] (pairWord rem curAcc)));
                  if c.isEmpty then pairWord [] (pairWord rem curAcc)
                  else pairWord c.tail (pairWord r.tail (foldEnvsW wFn leafW Γ ctx (pairWord r pre) a))) =
                  pairWord [] (pairWord rem curAcc) := by
                simp [fstWord_pairWord]
              rw [h1]
              have h2 := ihl [] rem curAcc
              have hadd : (xs.length + 1) * (Cg * (ctx.length + 1) ^ Dg) =
                  xs.length * (Cg * (ctx.length + 1) ^ Dg) + Cg * (ctx.length + 1) ^ Dg := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [List.length_cons, hadd]
              omega
          | cons b cs =>
              have h1 : (let c := fstWord (pairWord (b :: cs) (pairWord rem curAcc));
                  let r := fstWord (sndWord (pairWord (b :: cs) (pairWord rem curAcc)));
                  let a := sndWord (sndWord (pairWord (b :: cs) (pairWord rem curAcc)));
                  if c.isEmpty then pairWord (b :: cs) (pairWord rem curAcc)
                  else pairWord c.tail (pairWord r.tail (foldEnvsW wFn leafW Γ ctx (pairWord r pre) a))) =
                  pairWord cs (pairWord rem.tail (foldEnvsW wFn leafW Γ ctx (pairWord rem pre) curAcc)) := by
                simp [fstWord_pairWord, sndWord_pairWord]
              rw [h1]
              have h1b := ih ctx (pairWord rem pre) curAcc
              have h2 := ihl cs rem.tail (foldEnvsW wFn leafW Γ ctx (pairWord rem pre) curAcc)
              have hadd : (xs.length + 1) * (Cg * (ctx.length + 1) ^ Dg) =
                  xs.length * (Cg * (ctx.length + 1) ^ Dg) + Cg * (ctx.length + 1) ^ Dg := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [List.length_cons, hadd]
              omega

/-- Closure of `CorePolyTimeFn` under `foldEnvsW` when `leafW` has an additive poly bound. -/
theorem core_foldEnvsW_add (wFn : Word → Word) (hw : CorePolyTimeFn wFn)
    (hwLe : ∀ ctx, (wFn ctx).length ≤ ctx.length)
    (leafW : Word → Word → Word → Word)
    (hleaf : CorePolyTimeFn (fun p => leafW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (Cl Dl : Nat)
    (hleafBd : ∀ ctx pre acc, (leafW ctx pre acc).length ≤ acc.length + Cl * (ctx.length + 1) ^ Dl) :
    ∀ (Γ : List CFBaseTy),
      CorePolyTimeFn (fun p =>
        foldEnvsW wFn leafW Γ (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p)))
  | [] => hleaf.of_eq fun _ => rfl
  | .bool :: Γ => by
      have ih := core_foldEnvsW_add wFn hw hwLe leafW hleaf Cl Dl hleafBd Γ
      have h1 : CorePolyTimeFn (fun p =>
          foldEnvsW wFn leafW Γ (fstWord p) (pairWord [false] (fstWord (sndWord p)))
            (sndWord (sndWord p))) :=
        (core_comp ih (core_pair core_fst
          (core_pair (core_pair (core_const [false]) (core_fst_of core_snd))
            (core_snd_of core_snd)))).of_eq fun p => by
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      exact (core_comp ih (core_pair core_fst
        (core_pair (core_pair (core_const [true]) (core_fst_of core_snd)) h1))).of_eq fun p => by
        dsimp only [foldEnvsW]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  | .word :: Γ => by
      have ih := core_foldEnvsW_add wFn hw hwLe leafW hleaf Cl Dl hleafBd Γ
      rcases foldEnvsW_add_bound wFn hwLe leafW Cl Dl hleafBd Γ with ⟨Cg, Dg, hbd⟩
      let step : Bool → Word → Word → Word := fun _ st p =>
        let cnt := fstWord st
        let rem := fstWord (sndWord st)
        let curAcc := sndWord (sndWord st)
        if cnt.isEmpty then st
        else pairWord cnt.tail (pairWord rem.tail
          (foldEnvsW wFn leafW Γ (fstWord p) (pairWord rem (fstWord (sndWord p))) curAcc))
      have hstep : CorePolyTimeFn (fun q =>
          step ((fstWord q).headD false) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
        let stF : Word → Word := fun q => fstWord (sndWord q)
        let pF : Word → Word := fun q => sndWord (sndWord q)
        let cntF : Word → Word := fun q => fstWord (stF q)
        let remF : Word → Word := fun q => fstWord (sndWord (stF q))
        let accF : Word → Word := fun q => sndWord (sndWord (stF q))
        have hst : CorePolyTimeFn stF := core_fst_of core_snd
        have hp : CorePolyTimeFn pF := core_snd_of core_snd
        have hcnt : CorePolyTimeFn cntF := core_fst_of hst
        have hrem : CorePolyTimeFn remF := core_fst_of (core_snd_of hst)
        have hacc : CorePolyTimeFn accF := core_snd_of (core_snd_of hst)
        have hrec := core_comp ih
          (core_pair (core_fst_of hp)
            (core_pair (core_pair hrem (core_fst_of (core_snd_of hp))) hacc))
        exact (core_iteBool (core_isNil_of hcnt) hst
          (core_pair (core_tailW_of hcnt) (core_pair (core_tailW_of hrem) hrec))).of_eq fun q => by
          dsimp only [step, stF, pF, cntF, remF, accF]
          cases (fstWord (fstWord (sndWord q))).isEmpty with
          | true => rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
      let Inv : Word → Word → Prop := fun p st =>
        ∃ cnt rem curAcc, st = pairWord cnt (pairWord rem curAcc) ∧
          cnt.length ≤ (wFn (fstWord p)).length + 1 ∧
          rem.length ≤ (wFn (fstWord p)).length ∧
          curAcc.length ≤ (sndWord (sndWord p)).length +
            ((wFn (fstWord p)).length + 1 - cnt.length) * (Cg * ((fstWord p).length + 1) ^ Dg)
      let Dtot := max (Dg + 1) 1
      let Ctot := 4 + 2 + Cg + 4
      have hloop := core_loopBits_bounded (core_consBit_of (core_comp hw core_fst) true)
        (core_pair (core_consBit_of (core_comp hw core_fst) true)
          (core_pair (core_comp hw core_fst) (core_snd_of core_snd)))
        hstep Inv Ctot Dtot
        (fun p => ⟨true :: wFn (fstWord p), wFn (fstWord p), sndWord (sndWord p), rfl,
          le_rfl, le_rfl, by simp⟩)
        (fun p _ st ⟨cnt, rem, curAcc, hst, hcnt, hrem, hcur⟩ => by
          subst hst
          have hfp := fstWord_length_le p
          have hsp := sndWord_length_le (sndWord p)
          have hss : (sndWord (sndWord p)).length ≤ p.length :=
            le_trans hsp (sndWord_length_le p)
          have hwl := le_trans (hwLe (fstWord p)) hfp
          have hpow1 : 1 ≤ (p.length + 1) ^ Dtot := Nat.one_le_pow _ _ (by omega)
          have hp_len : p.length + 1 ≤ (p.length + 1) ^ Dtot :=
            Nat.le_self_pow (by omega) (p.length + 1)
          have hpow_Dg : (p.length + 1) * ((fstWord p).length + 1) ^ Dg ≤ (p.length + 1) ^ Dtot := by
            have hle1 : ((fstWord p).length + 1) ^ Dg ≤ (p.length + 1) ^ Dg :=
              Nat.pow_le_pow_left (by omega) Dg
            have hmul := Nat.mul_le_mul_left (p.length + 1) hle1
            have hp2 : (p.length + 1) ^ (Dg + 1) ≤ (p.length + 1) ^ Dtot :=
              Nat.pow_le_pow_right (by omega) (le_max_left _ 1)
            rw [← Nat.pow_succ'] at hmul
            exact le_trans hmul hp2
          have hcnt_sub : ((wFn (fstWord p)).length + 1 - cnt.length) *
              (Cg * ((fstWord p).length + 1) ^ Dg) ≤ Cg * (p.length + 1) ^ Dtot := by
            have hle_cnt : (wFn (fstWord p)).length + 1 - cnt.length ≤ p.length + 1 := by omega
            have hmul := Nat.mul_le_mul_right (Cg * ((fstWord p).length + 1) ^ Dg) hle_cnt
            calc ((wFn (fstWord p)).length + 1 - cnt.length) * (Cg * ((fstWord p).length + 1) ^ Dg)
                ≤ (p.length + 1) * (Cg * ((fstWord p).length + 1) ^ Dg) := hmul
              _ = Cg * ((p.length + 1) * ((fstWord p).length + 1) ^ Dg) := by ac_rfl
              _ ≤ Cg * (p.length + 1) ^ Dtot := Nat.mul_le_mul_left Cg hpow_Dg
          have hbd_st : (pairWord cnt (pairWord rem curAcc)).length ≤ Ctot * (p.length + 1) ^ Dtot := by
            rw [pairWord_length, pairWord_length]
            have hc1 : cnt.length ≤ (p.length + 1) ^ Dtot := by omega
            have hr1 : rem.length ≤ (p.length + 1) ^ Dtot := by omega
            dsimp only [Ctot]
            nlinarith
          refine ⟨hbd_st, ?_⟩
          dsimp only [step]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          cases hce : cnt.isEmpty with
          | true => exact ⟨cnt, rem, curAcc, rfl, hcnt, hrem, hcur⟩
          | false =>
              have hcnt_pos : 0 < cnt.length :=
                (List.length_pos_iff_ne_nil).mpr (List.isEmpty_eq_false_iff.mp hce)
              refine ⟨cnt.tail, rem.tail, _, rfl, by simp; omega, by simp; omega, ?_⟩
              have hnxt := hbd (fstWord p) (pairWord rem (fstWord (sndWord p))) curAcc
              have hsub_step : (wFn (fstWord p)).length + 1 - cnt.tail.length =
                  ((wFn (fstWord p)).length + 1 - cnt.length) + 1 := by
                simp only [List.length_tail]; omega
              rw [hsub_step, Nat.add_mul, Nat.one_mul]
              omega)
      exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

private def evalFn1Fold (w : Word) (fty : CF1Ty) (target : CFEnv fty.args)
    (e : CFEnv fty.args) (st : Word × Option fty.ret.denote) :
    Word × Option fty.ret.denote :=
  let k := optValWidth w fty.ret
  let chunk := st.1.take k
  let rem := st.1.drop k
  if e = target then (rem, decOptVal w fty.ret chunk) else (rem, st.2)

/-- Encode `Option τ.denote` into a `Word` table lookup relative to `w`. -/
def evalFn1Bits (w : Word) (fty : CF1Ty) (bs : Word) (target : CFEnv fty.args) :
    Option fty.ret.denote :=
  ((suffixEnvList2 w fty.args).foldl (fun st e => evalFn1Fold w fty target e st)
    (bs, none)).2

/-- Every value read from `evalFn1Bits` satisfies `IsSuffixOptVal w`. -/
theorem evalFn1Bits_isSuffix (w : Word) (fty : CF1Ty) (bs : Word)
    (target : CFEnv fty.args) :
    IsSuffixOptVal w fty.ret (evalFn1Bits w fty bs target) := by
  dsimp only [evalFn1Bits]
  suffices h : ∀ (es : List (CFEnv fty.args)) (st : Word × Option fty.ret.denote),
      IsSuffixOptVal w fty.ret st.2 →
      IsSuffixOptVal w fty.ret (es.foldl (fun s e => evalFn1Fold w fty target e s) st).2 from
    h (suffixEnvList2 w fty.args) (bs, none) trivial
  intro es
  induction es with
  | nil => intro st hst; exact hst
  | cons e es ih =>
      intro st hst
      simp only [List.foldl_cons]
      apply ih
      dsimp only [evalFn1Fold]
      split_ifs
      · exact decOptVal_isSuffix w fty.ret _
      · exact hst

/-- Tabulate an order-1 partial function over `suffixEnvList2 w fty.args` as a flat `Word`. -/
def tabulateFn1 (w : Word) (fty : CF1Ty)
    (g : CFEnv fty.args → Option fty.ret.denote) : Word :=
  (suffixEnvList2 w fty.args).foldl (fun acc e => acc ++ encOptVal w fty.ret (g e)) []

/-- FlatMap representation of `tabulateFn1`. -/
theorem tabulateFn1_eq_flatMap (w : Word) (fty : CF1Ty)
    (g : CFEnv fty.args → Option fty.ret.denote) :
    tabulateFn1 w fty g =
      (suffixEnvList2 w fty.args).flatMap (fun e => encOptVal w fty.ret (g e)) := by
  dsimp only [tabulateFn1]
  suffices h : ∀ (es : List (CFEnv fty.args)) (acc : Word),
      es.foldl (fun a e => a ++ encOptVal w fty.ret (g e)) acc =
        acc ++ es.flatMap (fun e => encOptVal w fty.ret (g e)) by
    simpa using h (suffixEnvList2 w fty.args) []
  intro es
  induction es with
  | nil => intro acc; simp
  | cons e es ih =>
      intro acc
      simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

/-- Exact bit-length `fnBitWidth w fty` of `tabulateFn1 w fty g`. -/
theorem tabulateFn1_length (w : Word) (fty : CF1Ty)
    (g : CFEnv fty.args → Option fty.ret.denote) :
    (tabulateFn1 w fty g).length = fnBitWidth w fty := by
  rw [tabulateFn1_eq_flatMap]
  dsimp only [fnBitWidth]
  suffices h : ∀ es : List (CFEnv fty.args),
      (es.flatMap (fun e => encOptVal w fty.ret (g e))).length =
        es.length * optValWidth w fty.ret from h (suffixEnvList2 w fty.args)
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, encOptVal_length, ih,
        List.length_cons, Nat.succ_mul]
      omega

private theorem foldl_evalFn1Fold (w : Word) (fty : CF1Ty) (target : CFEnv fty.args)
    (g : CFEnv fty.args → Option fty.ret.denote)
    (hg : ∀ e, IsSuffixOptVal w fty.ret (g e)) :
    ∀ (es : List (CFEnv fty.args)) (rest : Word) (cur : Option fty.ret.denote),
      es.Nodup →
      es.foldl (fun st e => evalFn1Fold w fty target e st)
        (es.flatMap (fun e => encOptVal w fty.ret (g e)) ++ rest, cur) =
        (rest, if target ∈ es then g target else cur)
  | [], _, _, _ => by simp
  | e :: es, rest, cur, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have hlen : (encOptVal w fty.ret (g e)).length = optValWidth w fty.ret :=
        encOptVal_length w fty.ret (g e)
      have htake : (encOptVal w fty.ret (g e) ++
          (es.flatMap (fun e => encOptVal w fty.ret (g e)) ++ rest)).take
          (optValWidth w fty.ret) = encOptVal w fty.ret (g e) := by
        rw [← hlen]; exact List.take_left
      have hdrop : (encOptVal w fty.ret (g e) ++
          (es.flatMap (fun e => encOptVal w fty.ret (g e)) ++ rest)).drop
          (optValWidth w fty.ret) = es.flatMap (fun e => encOptVal w fty.ret (g e)) ++ rest := by
        rw [← hlen]; exact List.drop_left
      have hstep : evalFn1Fold w fty target e
          (encOptVal w fty.ret (g e) ++
            (es.flatMap (fun e => encOptVal w fty.ret (g e)) ++ rest), cur) =
          (es.flatMap (fun e => encOptVal w fty.ret (g e)) ++ rest,
            if e = target then g e else cur) := by
        dsimp only [evalFn1Fold]
        rw [htake, hdrop]
        split_ifs with het
        · rw [decOptVal_encOptVal _ _ (hg e)]
        · rfl
      rw [List.flatMap_cons, List.append_assoc, List.foldl_cons, hstep]
      by_cases het : e = target
      · subst het
        simp only [↓reduceIte]
        rw [foldl_evalFn1Fold w fty e g hg es rest (g e) hnd'.2]
        simp [hnd'.1]
      · simp only [het, ↓reduceIte]
        rw [foldl_evalFn1Fold w fty target g hg es rest cur hnd'.2]
        simp [List.mem_cons, Ne.symm het]

/-- Lookup into `tabulateFn1 w fty g` at any suffix-valid `target` recovers `g target`. -/
theorem evalFn1Bits_tabulateFn1 (w : Word) (fty : CF1Ty)
    (g : CFEnv fty.args → Option fty.ret.denote)
    (hg : ∀ e, IsSuffixOptVal w fty.ret (g e))
    {target : CFEnv fty.args} (ht : IsSuffixEnv w target) :
    evalFn1Bits w fty (tabulateFn1 w fty g) target = g target := by
  dsimp only [evalFn1Bits]
  rw [tabulateFn1_eq_flatMap]
  have heq := foldl_evalFn1Fold w fty target g hg (suffixEnvList2 w fty.args) [] none
    (suffixEnvList2_nodup w fty.args)
  rw [List.append_nil] at heq
  rw [heq]
  simp [(mem_suffixEnvList2_iff target).mpr ht]

private def evalFn1LeafW (fty : CF1Ty) (ctx envW acc : Word) : Word :=
  let w := fstWord ctx
  let targetW := sndWord ctx
  let widthW := optValWidthW w fty.ret
  let remBs := fstWord acc
  let ans := sndWord acc
  let chunk := takeBitsW widthW remBs
  let remBs' := dropBitsW widthW remBs
  let ans' := if envW == targetW then decOptValW w fty.ret chunk else ans
  let cand := pairWord remBs' ans'
  if lenLeW cand (acc ++ w ++ [true, true, true, true, true, true, true, true]) then cand else acc

private theorem evalFn1LeafW_add_bound (fty : CF1Ty) (ctx envW acc : Word) :
    (evalFn1LeafW fty ctx envW acc).length ≤ acc.length + 1 * (ctx.length + 1) ^ 1 + 8 := by
  dsimp only [evalFn1LeafW]
  by_cases hlen : lenLeW (pairWord (dropBitsW (optValWidthW (fstWord ctx) fty.ret) (fstWord acc))
      (if envW == sndWord ctx then
        decOptValW (fstWord ctx) fty.ret
          (takeBitsW (optValWidthW (fstWord ctx) fty.ret) (fstWord acc))
      else sndWord acc))
      (acc ++ fstWord ctx ++ [true, true, true, true, true, true, true, true]) = true
  · simp only [hlen, ↓reduceIte]
    dsimp only [lenLeW] at hlen
    have h := of_decide_eq_true hlen
    have hwf := fstWord_length_le ctx
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [Nat.one_mul, Nat.pow_one]
    omega
  · have hlf : lenLeW (pairWord (dropBitsW (optValWidthW (fstWord ctx) fty.ret) (fstWord acc))
        (if envW == sndWord ctx then
          decOptValW (fstWord ctx) fty.ret
            (takeBitsW (optValWidthW (fstWord ctx) fty.ret) (fstWord acc))
        else sndWord acc))
        (acc ++ fstWord ctx ++ [true, true, true, true, true, true, true, true]) = false :=
      Bool.eq_false_iff.mpr hlen
    simp only [hlf, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem encCFOption2_decOptVal_len (w : Word) :
    ∀ (τ : CFBaseTy) (bits : Word),
      (encCFOption2 τ (decOptVal w τ bits)).length ≤ w.length + 5
  | .bool, bits => by
      cases decOptVal w .bool bits with
      | none => simp [encCFOption2]
      | some b => simp [encCFOption2, encCFVal2, pairWord_length]
  | .word, bits => by
      cases hd : decOptVal w .word bits with
      | none => simp [encCFOption2]
      | some u =>
          have hsuf := decOptVal_isSuffix w .word bits
          rw [hd] at hsuf
          rcases hsuf with ⟨j, _, rfl⟩
          have hlu : (w.drop j).length ≤ w.length := by rw [List.length_drop]; omega
          simp only [encCFOption2, encCFVal2, pairWord_length, List.length_singleton]
          omega

/-- Word-level order-1 bitstring table lookup computing `encCFOption2 fty.ret ∘ evalFn1Bits`. -/
def evalFn1BitsW (fty : CF1Ty) (w bs targetW : Word) : Word :=
  sndWord (foldEnvsRunW fstWord fty.args (evalFn1LeafW fty) (pairWord w targetW) (pairWord bs []))

/-- Soundness of `evalFn1BitsW` relative to `evalFn1Bits`. -/
theorem evalFn1BitsW_eq (fty : CF1Ty) (w bs : Word) (target : CFEnv fty.args) :
    evalFn1BitsW fty w bs (encCFEnv2 target) =
      encCFOption2 fty.ret (evalFn1Bits w fty bs target) := by
  dsimp only [evalFn1BitsW, evalFn1Bits]
  let rel : Word × Option fty.ret.denote → Word → Prop := fun st acc =>
    acc = pairWord st.1 (encCFOption2 fty.ret st.2)
  have hrel : rel ((suffixEnvList2 w fty.args).foldl (fun st e => evalFn1Fold w fty target e st)
      (bs, none)) (foldEnvsRunW fstWord fty.args (evalFn1LeafW fty)
      (pairWord w (encCFEnv2 target)) (pairWord bs [])) := by
    apply foldEnvsW_eq fstWord w rel fty.args (evalFn1Fold w fty target)
      (evalFn1LeafW fty) (pairWord w (encCFEnv2 target)) (fstWord_pairWord w _)
    · intro ρ st acc _ hst
      subst hst
      dsimp only [rel, evalFn1Fold, evalFn1LeafW]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        takeBitsW_eq, dropBitsW_eq, optValWidthW_length, decOptValW_eq]
      have hguard : lenLeW (pairWord (st.1.drop (optValWidth w fty.ret))
          (if encCFEnv2 ρ == encCFEnv2 target then
            encCFOption2 fty.ret (decOptVal w fty.ret (st.1.take (optValWidth w fty.ret)))
          else encCFOption2 fty.ret st.2))
          (pairWord st.1 (encCFOption2 fty.ret st.2) ++ w ++
            [true, true, true, true, true, true, true, true]) = true := by
        dsimp only [lenLeW]
        rw [decide_eq_true_iff]
        have hdrop : (st.1.drop (optValWidth w fty.ret)).length ≤ st.1.length := by
          rw [List.length_drop]; omega
        have hans : (if encCFEnv2 ρ == encCFEnv2 target then
            encCFOption2 fty.ret (decOptVal w fty.ret (st.1.take (optValWidth w fty.ret)))
          else encCFOption2 fty.ret st.2).length ≤
            (encCFOption2 fty.ret st.2).length + w.length + 5 := by
          split_ifs
          · have hdec := encCFOption2_decOptVal_len w fty.ret (st.1.take (optValWidth w fty.ret))
            omega
          · omega
        simp only [pairWord_length, List.length_append, List.length_cons, List.length_nil]
        omega
      simp only [hguard, ↓reduceIte]
      by_cases hρ : ρ = target
      · subst hρ; simp
      · have hne : (encCFEnv2 ρ == encCFEnv2 target) = false :=
          Bool.eq_false_iff.mpr fun heq => hρ (encCFEnv2_inj (beq_iff_eq.mp heq))
        simp [hρ, hne]
    · rfl
  rw [hrel, sndWord_pairWord]

private theorem core_evalFn1LeafW (fty : CF1Ty) :
    CorePolyTimeFn (fun p =>
      evalFn1LeafW fty (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let ctxF : Word → Word := fstWord
  let envF : Word → Word := fun p => fstWord (sndWord p)
  let accF : Word → Word := fun p => sndWord (sndWord p)
  have hctx : CorePolyTimeFn ctxF := core_fst
  have henv : CorePolyTimeFn envF := core_fst_of core_snd
  have hacc : CorePolyTimeFn accF := core_snd_of core_snd
  have hwF : CorePolyTimeFn (fun p => fstWord (ctxF p)) := core_fst_of hctx
  have htarF : CorePolyTimeFn (fun p => sndWord (ctxF p)) := core_snd_of hctx
  have hwidth : CorePolyTimeFn (fun p => optValWidthW (fstWord (ctxF p)) fty.ret) :=
    core_optValWidthW_of hwF fty.ret
  have hrem : CorePolyTimeFn (fun p => fstWord (accF p)) := core_fst_of hacc
  have hans : CorePolyTimeFn (fun p => sndWord (accF p)) := core_snd_of hacc
  have hchunk : CorePolyTimeFn (fun p =>
      takeBitsW (optValWidthW (fstWord (ctxF p)) fty.ret) (fstWord (accF p))) :=
    core_takeBitsW_of hwidth hrem
  have hrem' : CorePolyTimeFn (fun p =>
      dropBitsW (optValWidthW (fstWord (ctxF p)) fty.ret) (fstWord (accF p))) :=
    core_dropBitsW_of hwidth hrem
  have hdec : CorePolyTimeFn (fun p =>
      decOptValW (fstWord (ctxF p)) fty.ret
        (takeBitsW (optValWidthW (fstWord (ctxF p)) fty.ret) (fstWord (accF p)))) :=
    core_decOptValW_of hwF hchunk fty.ret
  have hans' : CorePolyTimeFn (fun p =>
      if envF p == sndWord (ctxF p) then
        decOptValW (fstWord (ctxF p)) fty.ret
          (takeBitsW (optValWidthW (fstWord (ctxF p)) fty.ret) (fstWord (accF p)))
      else sndWord (accF p)) :=
    core_iteBool (core_eq henv htarF) hdec hans
  have hcand := core_pair hrem' hans'
  have hcap := core_append (core_append hacc hwF)
    (core_const [true, true, true, true, true, true, true, true])
  have hcond := (core_comp core_lenLeW (core_pair hcand hcap)).of_eq fun p => by
    rw [fstWord_pairWord, sndWord_pairWord]
  exact (core_iteBool hcond hcand hacc).of_eq fun p => by
    dsimp only [evalFn1LeafW, ctxF, envF, accF]

private def evalFn1LeafRevW (fty : CF1Ty) (c pre a : Word) : Word :=
  evalFn1LeafW fty c (revPairsOnto fty.args.length pre []) a

private theorem core_evalFn1LeafRevW (fty : CF1Ty) :
    CorePolyTimeFn (fun p =>
      evalFn1LeafRevW fty (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  (core_comp (core_evalFn1LeafW fty)
    (core_pair core_fst (core_pair
      (core_revPairsOnto_of (core_fst_of core_snd) (core_const []) fty.args.length)
      (core_snd_of core_snd)))).of_eq fun p => by
    dsimp only [evalFn1LeafRevW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]

/-- Closure of `CorePolyTimeFn` under `evalFn1BitsW`. -/
theorem core_evalFn1BitsW_of {fw fbs ft : Word → Word} (fty : CF1Ty)
    (hw : CorePolyTimeFn fw) (hbs : CorePolyTimeFn fbs) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun x => evalFn1BitsW fty (fw x) (fbs x) (ft x)) := by
  have hleafBd : ∀ ctx pre acc,
      (evalFn1LeafRevW fty ctx pre acc).length ≤ acc.length + 9 * (ctx.length + 1) ^ 1 := by
    intro ctx pre acc
    have h1 := evalFn1LeafW_add_bound fty ctx (revPairsOnto fty.args.length pre []) acc
    have hp : 1 ≤ (ctx.length + 1) ^ 1 := Nat.one_le_pow 1 _ (by omega)
    dsimp only [evalFn1LeafRevW]
    omega
  have hfold := core_foldEnvsW_add fstWord core_fst fstWord_length_le
    (evalFn1LeafRevW fty) (core_evalFn1LeafRevW fty) 9 1 hleafBd fty.args
  exact (core_snd_of (core_comp hfold (core_pair (core_pair hw ht)
    (core_pair (core_const []) (core_pair hbs (core_const [])))))).of_eq fun _ => by
    dsimp only [evalFn1BitsW, foldEnvsRunW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    rfl

end PNP.ConsFreePrograms
