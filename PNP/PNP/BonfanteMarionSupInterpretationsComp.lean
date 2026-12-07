/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BonfanteMarionSupInterpretationsDP

/-!
# Bonfante–Marion–Moyen Compiler & Polynomial Sup-Interpretation Certificates
(`PNP.BonfanteMarionSupInterpretationsComp`)

This module implements the precedence-stratified compiler `compileTieredDefs` /
`compileTieredProgram` transforming any `1`-tier Leivant word program (`TieredWordProg [1] 0`)
into a well-scoped first-order constructor program `FOPProgram` alongside its additive
polynomial sup-interpretation (`PolySupInterp`) verification via `SlicePolySup`.

## Prior Art & Contribution

In external proof assistants, Heraud & Nowak (*ITP* 2011) formalized Bellantoni–Cook's
two-sort function algebra against Cobham's `PV` in Coq, Férée, Hainry, Hoyrup, & Péchoux
(*CPP* 2018) formalized first-order polynomial quasi-interpretations in Coq, and Glover &
Hoffmann (*LICS* 2026) formalized Hofmann's `LFPL` in Istari. Building on
`PNP.BonfanteMarionSupInterpretationsDP` and `PNP.LeivantTieredWordRecCore`, this compiler
module packages `compileTieredProgram` and proves static `SliceWF` and `SlicePolySup`
invariants for downstream `PredicativePathOrder` and operational equivalence proofs in
`PNP.BonfanteMarionSupInterpretations`.
-/

set_option autoImplicit false

namespace PNP.BonfanteMarionSupInterpretationsComp

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.BonfanteMarionSupInterpretations

/-! ## Section 1: Compiler from `TieredWordProg` to `FOPDef` & `RawSupPoly` -/

section TieredToSupInterpFOP

/-- Unindexed polynomial/sup expression syntax compiled alongside `FOPDef` before fixing
per-symbol arities into dependent `SupPoly (P.arity f)`. -/
inductive RawSupPoly : Type where
  -- Constant weight.
  | const (c : Nat) : RawSupPoly
  -- Unindexed variable coordinate `i`.
  | var (i : Nat) : RawSupPoly
  -- Addition.
  | add (a b : RawSupPoly) : RawSupPoly
  -- Multiplication.
  | mul (a b : RawSupPoly) : RawSupPoly
  -- Pointwise maximum (`max`).
  | sup (a b : RawSupPoly) : RawSupPoly
  deriving DecidableEq, Repr

/-- Evaluate `RawSupPoly` on a total assignment `σ : Nat → Nat`. -/
def RawSupPoly.eval (σ : Nat → Nat) : RawSupPoly → Nat
  | .const c => c
  | .var i => σ i
  | .add a b => a.eval σ + b.eval σ
  | .mul a b => a.eval σ * b.eval σ
  | .sup a b => max (a.eval σ) (b.eval σ)

/-- Embed `RawSupPoly` into dependent `SupPoly k`, clamping out-of-range indices to `0`. -/
def RawSupPoly.toSupPoly (k : Nat) : RawSupPoly → SupPoly k
  | .const c => .const c
  | .var i => if hi : i < k then .var ⟨i, hi⟩ else .const 0
  | .add a b => .add (a.toSupPoly k) (b.toSupPoly k)
  | .mul a b => .mul (a.toSupPoly k) (b.toSupPoly k)
  | .sup a b => .sup (a.toSupPoly k) (b.toSupPoly k)

/-- Agreement between `SupPoly.eval (p.toSupPoly k)` and `RawSupPoly.eval`. -/
theorem RawSupPoly.eval_toSupPoly (k : Nat) (v : Fin k → Nat) :
    ∀ p : RawSupPoly,
      (p.toSupPoly k).eval v = p.eval (fun i => if hi : i < k then v ⟨i, hi⟩ else 0)
  | .const _ => rfl
  | .var i => by
      dsimp only [RawSupPoly.toSupPoly, RawSupPoly.eval]
      split_ifs with hi <;> rfl
  | .add a b => congrArg₂ (· + ·) (a.eval_toSupPoly k v) (b.eval_toSupPoly k v)
  | .mul a b => congrArg₂ (· * ·) (a.eval_toSupPoly k v) (b.eval_toSupPoly k v)
  | .sup a b => congrArg₂ max (a.eval_toSupPoly k v) (b.eval_toSupPoly k v)

/-- Check whether every variable coordinate referenced in `p : RawSupPoly` satisfies `P`. -/
def RawSupPoly.varsSat (P : Nat → Bool) : RawSupPoly → Bool
  | .const _ => true
  | .var i => P i
  | .add a b => a.varsSat P && b.varsSat P
  | .mul a b => a.varsSat P && b.varsSat P
  | .sup a b => a.varsSat P && b.varsSat P

/-- `RawSupPoly.eval` is invariant under changing coordinates where `P i = false`. -/
theorem RawSupPoly.eval_congr {σ₁ σ₂ : Nat → Nat} {P : Nat → Bool} :
    ∀ p : RawSupPoly, p.varsSat P = true → (∀ i, P i = true → σ₁ i = σ₂ i) →
      p.eval σ₁ = p.eval σ₂
  | .const _, _, _ => rfl
  | .var i, hp, h => h i hp
  | .add a b, hp, h => by
      simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp
      exact congrArg₂ (· + ·) (a.eval_congr hp.1 h) (b.eval_congr hp.2 h)
  | .mul a b, hp, h => by
      simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp
      exact congrArg₂ (· * ·) (a.eval_congr hp.1 h) (b.eval_congr hp.2 h)
  | .sup a b, hp, h => by
      simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp
      exact congrArg₂ max (a.eval_congr hp.1 h) (b.eval_congr hp.2 h)

/-- Monotonicity of `RawSupPoly.eval` in `σ`. -/
theorem RawSupPoly.eval_mono {σ₁ σ₂ : Nat → Nat} (h : ∀ i, σ₁ i ≤ σ₂ i) :
    ∀ p : RawSupPoly, p.eval σ₁ ≤ p.eval σ₂
  | .const _ => Nat.le_refl _
  | .var i => h i
  | .add a b => Nat.add_le_add (a.eval_mono h) (b.eval_mono h)
  | .mul a b => Nat.mul_le_mul (a.eval_mono h) (b.eval_mono h)
  | .sup a b => Nat.max_le.mpr
      ⟨Nat.le_trans (a.eval_mono h) (Nat.le_max_left _ _),
       Nat.le_trans (b.eval_mono h) (Nat.le_max_right _ _)⟩

/-- Substitute each variable `j` in `p : RawSupPoly` by `sub j`. -/
def RawSupPoly.subst (sub : Nat → RawSupPoly) : RawSupPoly → RawSupPoly
  | .const c => .const c
  | .var i => sub i
  | .add a b => .add (a.subst sub) (b.subst sub)
  | .mul a b => .mul (a.subst sub) (b.subst sub)
  | .sup a b => .sup (a.subst sub) (b.subst sub)

/-- Substitution evaluation identity `(p.subst sub).eval σ = p.eval (fun j => (sub j).eval σ)`. -/
theorem RawSupPoly.eval_subst (sub : Nat → RawSupPoly) (σ : Nat → Nat) :
    ∀ p : RawSupPoly, (p.subst sub).eval σ = p.eval (fun j => (sub j).eval σ)
  | .const _ => rfl
  | .var _ => rfl
  | .add a b => congrArg₂ (· + ·) (a.eval_subst sub σ) (b.eval_subst sub σ)
  | .mul a b => congrArg₂ (· * ·) (a.eval_subst sub σ) (b.eval_subst sub σ)
  | .sup a b => congrArg₂ max (a.eval_subst sub σ) (b.eval_subst sub σ)

/-- Substitution preserves `varsSat P` whenever every referenced `sub i` satisfies `varsSat P`. -/
theorem RawSupPoly.varsSat_subst (P Q : Nat → Bool) (sub : Nat → RawSupPoly)
    (hsub : ∀ i, P i = true → (sub i).varsSat Q = true) :
    ∀ p : RawSupPoly, p.varsSat P = true → (p.subst sub).varsSat Q = true
  | .const _, _ => rfl
  | .var i, hp => hsub i hp
  | .add a b, hp => by
      simp only [RawSupPoly.subst, RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
      exact ⟨a.varsSat_subst P Q sub hsub hp.1, b.varsSat_subst P Q sub hsub hp.2⟩
  | .mul a b, hp => by
      simp only [RawSupPoly.subst, RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
      exact ⟨a.varsSat_subst P Q sub hsub hp.1, b.varsSat_subst P Q sub hsub hp.2⟩
  | .sup a b, hp => by
      simp only [RawSupPoly.subst, RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
      exact ⟨a.varsSat_subst P Q sub hsub hp.1, b.varsSat_subst P Q sub hsub hp.2⟩

/-- Pointwise `sup` over the tier-0 (`safe`) positions in context `Γ`. -/
def safeMaxRaw (Γ : List Nat) : RawSupPoly :=
  (List.finRange Γ.length).foldl
    (fun acc i => if Γ[i] == 0 then .sup acc (.var i.1) else acc) (.const 0)

/-- Evaluation of `safeMaxRaw Γ` dominates `σ i` at every tier-0 index `i` (`Γ[i] = 0`). -/
theorem le_safeMaxRaw_eval (Γ : List Nat) (σ : Nat → Nat) :
    ∀ i : Fin Γ.length, Γ[i] = 0 → σ i.1 ≤ (safeMaxRaw Γ).eval σ := by
  have hfold_mono : ∀ (xs : List (Fin Γ.length)) (init : RawSupPoly),
      init.eval σ ≤ (xs.foldl (fun acc j =>
        if Γ[j] == 0 then .sup acc (.var j.1) else acc) init).eval σ := by
    intro xs init
    induction xs generalizing init with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
        dsimp only [List.foldl_cons]
        split_ifs
        · exact Nat.le_trans (Nat.le_max_left _ _) (ih (init.sup (.var x.1)))
        · exact ih init
  have hmem : ∀ (xs : List (Fin Γ.length)) (init : RawSupPoly) (i : Fin Γ.length),
      i ∈ xs → Γ[i] = 0 →
      σ i.1 ≤ (xs.foldl (fun acc j =>
        if Γ[j] == 0 then .sup acc (.var j.1) else acc) init).eval σ := by
    intro xs init i hi hgi
    induction xs generalizing init with
    | nil => cases hi
    | cons x xs ih =>
        dsimp only [List.foldl_cons]
        rcases List.mem_cons.mp hi with rfl | hrest
        · have hbeq : (Γ[i] == 0) = true := beq_iff_eq.mpr hgi
          simp only [hbeq, ↓reduceIte]
          exact Nat.le_trans (Nat.le_max_right _ _) (hfold_mono xs (init.sup (.var i.1)))
        · split_ifs
          · exact ih _ hrest
          · exact ih init hrest
  exact fun i hi => hmem (List.finRange Γ.length) (.const 0) i (List.mem_finRange i) hi

/-- Every `safeMaxRaw` variable index satisfies `i < Γ.length ∧ Γ[i] = 0`. -/
theorem safeMaxRaw_varsSat (Γ : List Nat) :
    (safeMaxRaw Γ).varsSat (fun i => decide (i < Γ.length ∧ Γ.getD i 0 = 0)) = true := by
  have hgen : ∀ (xs : List (Fin Γ.length)) (init : RawSupPoly),
      init.varsSat (fun i => decide (i < Γ.length ∧ Γ.getD i 0 = 0)) = true →
      (xs.foldl (fun acc j =>
        if Γ[j] == 0 then .sup acc (.var j.1) else acc) init).varsSat
          (fun i => decide (i < Γ.length ∧ Γ.getD i 0 = 0)) = true := by
    intro xs init hinit
    induction xs generalizing init with
    | nil => exact hinit
    | cons x xs ih =>
        dsimp only [List.foldl_cons]
        split_ifs with h0
        · apply ih
          simp only [RawSupPoly.varsSat, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hinit, x.isLt, ?_⟩
          have hg0 : Γ[x] = 0 := beq_iff_eq.mp h0
          simpa [List.getD, List.getElem?_eq_getElem x.isLt] using hg0
        · exact ih init hinit
  exact hgen (List.finRange Γ.length) (.const 0) rfl

/-- `safeMaxRaw Γ` is bounded by `S` whenever `σ i ≤ S` for every tier-0 `i`. -/
theorem safeMaxRaw_eval_le (Γ : List Nat) (σ : Nat → Nat) (S : Nat)
    (hS : ∀ i : Fin Γ.length, Γ[i] = 0 → σ i.1 ≤ S) :
    (safeMaxRaw Γ).eval σ ≤ S := by
  have hgen : ∀ (xs : List (Fin Γ.length)) (init : RawSupPoly),
      init.eval σ ≤ S →
      (xs.foldl (fun acc j =>
        if Γ[j] == 0 then .sup acc (.var j.1) else acc) init).eval σ ≤ S := by
    intro xs init hinit
    induction xs generalizing init with
    | nil => exact hinit
    | cons x xs ih =>
        dsimp only [List.foldl_cons]
        split_ifs with h0
        · apply ih
          exact Nat.max_le.mpr ⟨hinit, hS x (beq_iff_eq.mp h0)⟩
        · exact ih init hinit
  exact hgen (List.finRange Γ.length) (.const 0) (Nat.zero_le _)

/-- Self-contained non-dependent function definition emitted by the `TieredWordProg → FOPProgram`
compiler before packaging into `FOPProgram`, `PolySupInterp`, and `PredicativePathOrder`. -/
structure FOPDef where
  -- Symbol arity.
  arity : Nat
  -- Rewrite rules for this symbol.
  rules : List FOPRule
  -- Tier assignment (`true` = safe, `false` = normal).
  isSafe : Nat → Bool
  -- Linearity flag (`true` iff at most one recursive call per rule).
  isLinear : Bool
  -- Permutation of normal argument indices (`< arity` and `isSafe = false`).
  normIdxs : List Nat
  -- Unindexed additive polynomial sup-interpretation bound.
  theta : RawSupPoly

/-- Default empty function definition used for out-of-bounds fallback. -/
def emptyFOPDef : FOPDef :=
  ⟨0, [], fun _ => true, true, [], .const 0⟩

/-- Standard pattern list `[.pvar off, ..., .pvar (off + n - 1)]`. -/
def shiftVarPats (off n : Nat) : List FOPPat :=
  (List.range' off n).map .pvar

/-- Standard pattern list `[.pvar 0, ..., .pvar (n - 1)]` binding variables `0 .. n - 1`. -/
def stdVarPats (n : Nat) : List FOPPat :=
  shiftVarPats 0 n

/-- Shifted variable term list `[.var off, ..., .var (off + n - 1)]`. -/
def shiftVarTerms (off n : Nat) : List FOPTerm :=
  (List.range' off n).map .var

/-- Standard variable term list `[.var 0, ..., .var (n - 1)]`. -/
def stdVarTerms (n : Nat) : List FOPTerm :=
  shiftVarTerms 0 n

/-- Auxiliary recursive normal-only argument term builder replacing tier-0 slots (`t = 0`) with
`.nil` and tier-1 slots (`t ≠ 0`) with `.var off`. -/
def normOnlyVarTermsAux (off : Nat) : List Nat → List FOPTerm
  | [] => []
  | t :: ts => (if t == 0 then .nil else .var off) :: normOnlyVarTermsAux (off + 1) ts

/-- Normal-only argument term list replacing tier-0 slots (`Γ[i] = 0`) with `.nil` and keeping
tier-1 slots (`Γ[i] ≠ 0`) as `.var (off + i)`. -/
def normOnlyVarTerms (Γ : List Nat) (off : Nat) : List FOPTerm :=
  normOnlyVarTermsAux off Γ

/-- Auxiliary recursive normal-index collector starting at argument offset `off`. -/
def normIdxsAux (off : Nat) : List Nat → List Nat
  | [] => []
  | t :: ts => if t == 0 then normIdxsAux (off + 1) ts else off :: normIdxsAux (off + 1) ts

/-- List of indices `i < Γ.length` with `Γ[i] ≠ 0` (`normIdxs` for context `Γ`). -/
def normIdxsOfCtx (Γ : List Nat) : List Nat :=
  normIdxsAux 0 Γ

/-- Context-determined `isSafe` predicate (`true` iff `Γ.getD i 0 = 0`, defaulting `true` outside). -/
def ctxIsSafe (Γ : List Nat) (i : Nat) : Bool :=
  if hi : i < Γ.length then decide (Γ[i]'hi = 0) else true

/-- `tail` helper over a normal argument (`idx = 0`, context `[1]`). -/
def tailNormDef : FOPDef :=
  { arity := 1
    rules :=
      [ ⟨[.pnil], .nil⟩,
        ⟨[.pcons0 (.pvar 0)], .var 0⟩,
        ⟨[.pcons1 (.pvar 0)], .var 0⟩ ]
    isSafe := ctxIsSafe [1]
    isLinear := true
    normIdxs := normIdxsOfCtx [1]
    theta := .var 0 }

/-- `tail` helper over a safe argument (`idx = 1`, context `[0]`). -/
def tailSafeDef : FOPDef :=
  { arity := 1
    rules :=
      [ ⟨[.pnil], .nil⟩,
        ⟨[.pcons0 (.pvar 0)], .var 0⟩,
        ⟨[.pcons1 (.pvar 0)], .var 0⟩ ]
    isSafe := ctxIsSafe [0]
    isLinear := true
    normIdxs := normIdxsOfCtx [0]
    theta := .var 0 }

/-- Initial two-symbol table `[tailNormDef, tailSafeDef]`. -/
def baseFOPDefs : List FOPDef := [tailNormDef, tailSafeDef]

/-- Purely syntactic normal-part `RawSupPoly` extracted statically for `e : TieredWordProg Γ r`
(`e.maxTier ≤ 1`), referencing ONLY tier-1 variables (`Γ[i] ≠ 0`). -/
def tieredNormPoly : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → RawSupPoly
  | _, _, .nil _ _ => .const 0
  | Γ, _, .var i _ _ => if Γ[i] == 0 then .const 0 else .var i.1
  | _, _, .cons0 e => .add (tieredNormPoly e) (.const 1)
  | _, _, .cons1 e => .add (tieredNormPoly e) (.const 1)
  | _, _, .tail e => tieredNormPoly e
  | _, _, .cases _ bN b0 b1 =>
      .sup (tieredNormPoly bN) (.sup (tieredNormPoly b0) (tieredNormPoly b1))
  | _, _, .comp (Δ := Δ) h args =>
      let normSumArgs : RawSupPoly :=
        (List.finRange Δ.length).foldl
          (fun acc i => if Δ[i] == 0 then .add acc (tieredNormPoly (args i)) else acc)
          (.const 0)
      .add normSumArgs ((tieredNormPoly h).subst fun j =>
        if hj : j < Δ.length then
          if Δ[j] == 0 then .const 0 else tieredNormPoly (args ⟨j, hj⟩)
        else .const 0)
  | _, _, .lift _ e =>
      (tieredNormPoly e).subst fun j => .var (j + 1)
  | _, _, .wordRec _ _ _ drv base s0 s1 =>
      let nd := tieredNormPoly drv
      let nb := tieredNormPoly base
      let ns0 := (tieredNormPoly s0).subst fun j =>
        match j with
        | 0 => .const 0
        | 1 => nd
        | k + 2 => .var k
      let ns1 := (tieredNormPoly s1).subst fun j =>
        match j with
        | 0 => .const 0
        | 1 => nd
        | k + 2 => .var k
      .add nb (.mul nd (.sup ns0 ns1))

/-- Static `RawSupPoly` bound assigned to a compiled `TieredWordProg Γ r` symbol (`safeMaxRaw Γ`
added only when return tier `r = 0`). -/
def desiredNormRaw {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) : RawSupPoly :=
  if r == 0 then .add (safeMaxRaw Γ) (tieredNormPoly e) else tieredNormPoly e

/-- Argument-call list emitted by `.comp` wrapper: safe positions (`Δ[i] = 0`) pass all variables
via `stdVarTerms`, while normal positions (`Δ[i] ≠ 0`) pass `normOnlyVarTerms`. -/
def compCallArgs (Γ : List Nat) (eArgs : List Nat) (k : Nat) : List Nat → List FOPTerm
  | [] => []
  | t :: Δ =>
      let argT := if t == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0
      .call (eArgs.getD k 0) argT :: compCallArgs Γ eArgs (k + 1) Δ

/-- Compile the first `k ≤ n` indexed subprograms sequentially starting at `off`, returning
the concatenated `FOPDef` list and the `k`-element list of entry symbol indices. -/
def packArgs (n : Nat) (stepFn : Fin n → Nat → List FOPDef × Nat) (off : Nat) :
    (k : Nat) → k ≤ n → List FOPDef × List Nat
  | 0, _ => ([], [])
  | k + 1, hk =>
      let (dPrefix, ePrefix) := packArgs n stepFn off k (Nat.le_of_succ_le hk)
      let (dk, ek) := stepFn ⟨k, hk⟩ (off + dPrefix.length)
      (dPrefix ++ dk, ePrefix ++ [ek])

/-- Compile `e : TieredWordProg Γ r` (`e.maxTier ≤ 1`) into a suffix list of `FOPDef`s starting
at symbol offset `off`, returning `(newDefs, entryIdx)` where `entryIdx = off + newDefs.length - 1`. -/
def compileTieredDefs : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → Nat → List FOPDef × Nat
  | Γ, r, .nil _ _, off =>
      let θ : RawSupPoly := desiredNormRaw (.nil Γ r)
      ([⟨Γ.length, [⟨stdVarPats Γ.length, .nil⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ, θ⟩], off)
  | Γ, r, .var i _ hr, off =>
      let θ : RawSupPoly := desiredNormRaw (.var i r hr)
      ([⟨Γ.length, [⟨stdVarPats Γ.length, .var i.1⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ, θ⟩], off)
  | Γ, r, .cons0 e, off =>
      let (de, ee) := compileTieredDefs e off
      let rhsArg := if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0
      let θ : RawSupPoly := desiredNormRaw (.cons0 e)
      (de ++ [⟨Γ.length, [⟨stdVarPats Γ.length, .cons0 (.call ee rhsArg)⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ, θ⟩], off + de.length)
  | Γ, r, .cons1 e, off =>
      let (de, ee) := compileTieredDefs e off
      let rhsArg := if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0
      let θ : RawSupPoly := desiredNormRaw (.cons1 e)
      (de ++ [⟨Γ.length, [⟨stdVarPats Γ.length, .cons1 (.call ee rhsArg)⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ, θ⟩], off + de.length)
  | Γ, r, .tail e, off =>
      let (de, ee) := compileTieredDefs e off
      let tailIdx := if r == 0 then 1 else 0
      let rhsArg := if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0
      let θ : RawSupPoly := desiredNormRaw (.tail e)
      (de ++ [⟨Γ.length, [⟨stdVarPats Γ.length, .call tailIdx [.call ee rhsArg]⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ, θ⟩], off + de.length)
  | Γ, r, .cases s bN b0 b1, off =>
      let (ds, es) := compileTieredDefs s off
      let (dN, eN) := compileTieredDefs bN (off + ds.length)
      let (d0, e0) := compileTieredDefs b0 (off + ds.length + dN.length)
      let (d1, e1) := compileTieredDefs b1 (off + ds.length + dN.length + d0.length)
      let offAux := off + ds.length + dN.length + d0.length + d1.length
      let auxCtx : List Nat := (if r == 0 then 0 else 1) :: Γ
      let auxVars := shiftVarTerms 1 Γ.length
      let θAux : RawSupPoly := (desiredNormRaw (.cases s bN b0 b1)).subst fun k => .var (k + 1)
      let auxRules : List FOPRule :=
        [ ⟨.pnil :: shiftVarPats 1 Γ.length, .call eN auxVars⟩,
          ⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length, .call e0 auxVars⟩,
          ⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length, .call e1 auxVars⟩ ]
      let auxDef : FOPDef :=
        ⟨1 + Γ.length, auxRules, ctxIsSafe auxCtx, true, normIdxsOfCtx auxCtx, θAux⟩
      let rhsArg := if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0
      let wrapDef : FOPDef :=
        ⟨Γ.length, [⟨stdVarPats Γ.length, .call offAux (.call es rhsArg :: rhsArg)⟩],
          ctxIsSafe Γ, true, normIdxsOfCtx Γ, desiredNormRaw (.cases s bN b0 b1)⟩
      (ds ++ dN ++ d0 ++ d1 ++ [auxDef, wrapDef], offAux + 1)
  | Γ, _r, .comp (Δ := Δ) h args, off =>
      let (dArgs, eArgs) :=
        packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off Δ.length (Nat.le_refl _)
      let (dh, eh) := compileTieredDefs h (off + dArgs.length)
      let wrapDef : FOPDef :=
        ⟨Γ.length, [⟨stdVarPats Γ.length, .call eh (compCallArgs Γ eArgs 0 Δ)⟩],
          ctxIsSafe Γ, true, normIdxsOfCtx Γ, desiredNormRaw (.comp h args)⟩
      (dArgs ++ dh ++ [wrapDef], off + dArgs.length + dh.length)
  | t :: Γ, r, .lift _ e, off =>
      let (de, ee) := compileTieredDefs e off
      let rhsArg := if r == 0 then shiftVarTerms 1 Γ.length else normOnlyVarTerms Γ 1
      let wrapDef : FOPDef :=
        ⟨1 + Γ.length, [⟨stdVarPats (1 + Γ.length), .call ee rhsArg⟩],
          ctxIsSafe (t :: Γ), true, normIdxsOfCtx (t :: Γ), desiredNormRaw (.lift t e)⟩
      (de ++ [wrapDef], off + de.length)
  | Γ, _, .wordRec j r0 hr drv base s0 s1, off =>
      let (dd, ed) := compileTieredDefs drv off
      let (db, eb) := compileTieredDefs base (off + dd.length)
      let (d0, e0) := compileTieredDefs s0 (off + dd.length + db.length)
      let (d1, e1) := compileTieredDefs s1 (off + dd.length + db.length + d0.length)
      let recIdx := off + dd.length + db.length + d0.length + d1.length
      let recCtx : List Nat := 1 :: Γ
      let shiftVars := shiftVarTerms 1 Γ.length
      let recCall := FOPTerm.call recIdx (.var 0 :: shiftVars)
      let recRules : List FOPRule :=
        [ ⟨.pnil :: shiftVarPats 1 Γ.length, .call eb shiftVars⟩,
          ⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length,
            .call e0 (recCall :: .var 0 :: shiftVars)⟩,
          ⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length,
            .call e1 (recCall :: .var 0 :: shiftVars)⟩ ]
      let shiftSafe : RawSupPoly := (safeMaxRaw Γ).subst fun k => .var (k + 1)
      let nbShift : RawSupPoly := (tieredNormPoly base).subst fun k => .var (k + 1)
      let ns0Aux : RawSupPoly := (tieredNormPoly s0).subst fun m =>
        match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)
      let ns1Aux : RawSupPoly := (tieredNormPoly s1).subst fun m =>
        match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)
      let θRec : RawSupPoly :=
        .add shiftSafe (.add nbShift (.mul (.var 0) (.sup ns0Aux ns1Aux)))
      let recDef : FOPDef :=
        ⟨1 + Γ.length, recRules, ctxIsSafe recCtx, true, normIdxsOfCtx recCtx, θRec⟩
      let wrapDef : FOPDef :=
        ⟨Γ.length,
          [⟨stdVarPats Γ.length, .call recIdx (.call ed (normOnlyVarTerms Γ 0) :: stdVarTerms Γ.length)⟩],
          ctxIsSafe Γ, true, normIdxsOfCtx Γ, desiredNormRaw (.wordRec j r0 hr drv base s0 s1)⟩
      (dd ++ db ++ d0 ++ d1 ++ [recDef, wrapDef], recIdx + 1)

/-! ### Structural Slice, Bounds, and Pattern/Sup-Poly Helper Lemmas -/

/-- Slice membership predicate asserting `sub` appears verbatim in `defs` starting at `off`. -/
structure SliceAt (defs : List FOPDef) (off : Nat) (sub : List FOPDef) : Prop where
  hle : off + sub.length ≤ defs.length
  heq : ∀ (i : Nat) (hi : i < sub.length), defs[off + i]'(by have := hle; omega) = sub[i]'hi

/-- Build `SliceAt defs 0 a` and `SliceAt defs a.length b` when `defs = a ++ b`. -/
private theorem sliceAt_append_left (a b : List FOPDef) : SliceAt (a ++ b) 0 a :=
  ⟨by simp, fun i hi => by simp [List.getElem_append_left hi]⟩

private theorem sliceAt_append_right (a b : List FOPDef) : SliceAt (a ++ b) a.length b :=
  ⟨by simp, fun i hi => by simp [List.getElem_append_right]⟩

private theorem sliceAt_head {defs a b : List FOPDef} {off : Nat}
    (h : SliceAt defs off (a ++ b)) : SliceAt defs off a :=
  ⟨by have := h.hle; simp at this; omega, fun i hi => by
    have heq' := h.heq i (by simp; omega)
    simpa [List.getElem_append_left hi] using heq'⟩

private theorem sliceAt_tail {defs a b : List FOPDef} {off : Nat}
    (h : SliceAt defs off (a ++ b)) : SliceAt defs (off + a.length) b :=
  ⟨by have := h.hle; simp at this; omega, fun i hi => by
    have heq' := h.heq (a.length + i) (by simp; omega)
    have hlen : a.length ≤ a.length + i := Nat.le_add_right _ _
    have h1 : off + (a.length + i) = off + a.length + i := by omega
    simpa [h1, List.getElem_append_right hlen] using heq'⟩

private theorem sliceAt_single {defs : List FOPDef} {off : Nat} {d : FOPDef}
    (h : SliceAt defs off [d]) : ∃ hlt : off < defs.length, defs[off]'hlt = d :=
  ⟨by have := h.hle; simp at this; omega, by simpa using h.heq 0 (by simp)⟩

private theorem sliceAt_pair {defs : List FOPDef} {off : Nat} {a b : FOPDef}
    (h : SliceAt defs off [a, b]) :
    (∃ h0 : off < defs.length, defs[off]'h0 = a) ∧
    (∃ h1 : off + 1 < defs.length, defs[off + 1]'h1 = b) :=
  ⟨⟨by have := h.hle; simp at this; omega, by simpa using h.heq 0 (by simp)⟩,
   ⟨by have := h.hle; simp at this; omega, by simpa using h.heq 1 (by simp)⟩⟩

private theorem sliceAt_cons_last {defs a : List FOPDef} {d : FOPDef} {off : Nat}
    (h : SliceAt defs off (a ++ [d])) :
    SliceAt defs off a ∧ ∃ hlt : off + a.length < defs.length, defs[off + a.length]'hlt = d :=
  ⟨sliceAt_head h, sliceAt_single (sliceAt_tail h)⟩

private theorem mem_range'_one_iff (off x : Nat) :
    ∀ n : Nat, x ∈ List.range' off n ↔ off ≤ x ∧ x < off + n
  | 0 => by simp
  | n + 1 => by
      simp only [List.range'_succ, List.mem_cons, mem_range'_one_iff (off + 1) x n]
      omega

@[simp] private theorem list_getD_lt (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i]'hi := by
  simp [List.getD, hi]

@[simp] private theorem list_getElem?_getD_lt (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs[i]?.getD 0 = xs[i]'hi := by
  simp [hi]

/-- Length of `shiftVarPats off n`. -/
@[simp] theorem shiftVarPats_length (off n : Nat) : (shiftVarPats off n).length = n := by
  simp [shiftVarPats]

/-- Length of `stdVarPats n`. -/
@[simp] theorem stdVarPats_length (n : Nat) : (stdVarPats n).length = n := by
  simp [stdVarPats]

/-- Length of `shiftVarTerms off n`. -/
@[simp] theorem shiftVarTerms_length (off n : Nat) : (shiftVarTerms off n).length = n := by
  simp [shiftVarTerms]

/-- Length of `stdVarTerms n`. -/
@[simp] theorem stdVarTerms_length (n : Nat) : (stdVarTerms n).length = n := by
  simp [stdVarTerms]

/-- Length of `normOnlyVarTermsAux off Γ`. -/
@[simp] theorem normOnlyVarTermsAux_length (off : Nat) :
    ∀ Γ : List Nat, (normOnlyVarTermsAux off Γ).length = Γ.length
  | [] => rfl
  | _ :: ts => congrArg Nat.succ (normOnlyVarTermsAux_length (off + 1) ts)

/-- Length of `normOnlyVarTerms Γ off`. -/
@[simp] theorem normOnlyVarTerms_length (Γ : List Nat) (off : Nat) :
    (normOnlyVarTerms Γ off).length = Γ.length :=
  normOnlyVarTermsAux_length off Γ

/-- Length of `compCallArgs Γ eArgs k Δ`. -/
@[simp] theorem compCallArgs_length (Γ : List Nat) (eArgs : List Nat) (k : Nat) :
    ∀ Δ : List Nat, (compCallArgs Γ eArgs k Δ).length = Δ.length
  | [] => rfl
  | _ :: ds => congrArg Nat.succ (compCallArgs_length Γ eArgs (k + 1) ds)

/-- Exact variable list collected from `shiftVarPats off n`. -/
theorem listVars_shiftVarPats :
    ∀ (off n : Nat), FOPPat.listVars (shiftVarPats off n) = List.range' off n
  | _, 0 => rfl
  | off, n + 1 => by
      simp only [shiftVarPats, List.range'_succ, List.map_cons, FOPPat.listVars, FOPPat.vars,
        List.singleton_append]
      exact congrArg (off :: ·) (listVars_shiftVarPats (off + 1) n)

/-- Linearity of `shiftVarPats off n` (`Nodup`). -/
theorem shiftVarPats_linear (off n : Nat) : FOPPat.LinearList (shiftVarPats off n) := by
  rw [FOPPat.LinearList, listVars_shiftVarPats]
  exact List.nodup_range'

/-- Any `p0 :: shiftVarPats 1 n` whose head has nodup vars all equal to `0` is linear. -/
theorem cons_shiftVarPats_linear (p0 : FOPPat) (hnd : p0.vars.Nodup)
    (hp0 : ∀ x ∈ p0.vars, x = 0) (n : Nat) :
    FOPPat.LinearList (p0 :: shiftVarPats 1 n) := by
  rw [FOPPat.LinearList, FOPPat.listVars, listVars_shiftVarPats, List.nodup_append]
  refine ⟨hnd, List.nodup_range', ?_⟩
  intro x hx1 y hy2 hxy
  subst hxy
  have hx0 := hp0 x hx1
  have hmem := (mem_range'_one_iff 1 x n).mp hy2
  omega

/-- Membership in `normIdxsAux off Γ`. -/
theorem mem_normIdxsAux :
    ∀ (off : Nat) (Γ : List Nat) (i : Nat),
      i ∈ normIdxsAux off Γ ↔ ∃ k : Nat, ∃ hk : k < Γ.length, i = off + k ∧ Γ[k]'hk ≠ 0
  | _, [], _ => by simp [normIdxsAux]
  | off, t :: ts, i => by
      dsimp only [normIdxsAux]
      split_ifs with h0
      · have ht : t = 0 := beq_iff_eq.mp h0
        rw [mem_normIdxsAux (off + 1) ts i]
        constructor
        · rintro ⟨k, hk, rfl, hnz⟩
          exact ⟨k + 1, by simp; omega, by omega, hnz⟩
        · rintro ⟨k, hk, rfl, hnz⟩
          cases k with
          | zero => contradiction
          | succ k => exact ⟨k, by simp at hk; omega, by omega, hnz⟩
      · have ht : t ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
        rw [List.mem_cons, mem_normIdxsAux (off + 1) ts i]
        constructor
        · rintro (rfl | ⟨k, hk, rfl, hnz⟩)
          · exact ⟨0, by simp, by omega, ht⟩
          · exact ⟨k + 1, by simp; omega, by omega, hnz⟩
        · rintro ⟨k, hk, rfl, hnz⟩
          cases k with
          | zero => exact Or.inl rfl
          | succ k => exact Or.inr ⟨k, by simp at hk; omega, by omega, hnz⟩

/-- No duplicate normal indices in `normIdxsAux off Γ`. -/
theorem nodup_normIdxsAux :
    ∀ (off : Nat) (Γ : List Nat), (normIdxsAux off Γ).Nodup
  | _, [] => List.nodup_nil
  | off, t :: ts => by
      dsimp only [normIdxsAux]
      split_ifs
      · exact nodup_normIdxsAux (off + 1) ts
      · refine List.nodup_cons.mpr ⟨?_, nodup_normIdxsAux (off + 1) ts⟩
        intro hmem
        rcases (mem_normIdxsAux (off + 1) ts off).mp hmem with ⟨k, _, hle, _⟩
        omega

/-- Exact correspondence between `normIdxsOfCtx Γ` and `ctxIsSafe Γ`. -/
theorem normIdxsOfCtx_wf (Γ : List Nat) (i : Nat) :
    i ∈ normIdxsOfCtx Γ ↔ ∃ _ : i < Γ.length, ctxIsSafe Γ i = false := by
  rw [normIdxsOfCtx, mem_normIdxsAux]
  constructor
  · rintro ⟨k, hk, rfl, hnz⟩
    refine ⟨by omega, ?_⟩
    simp [ctxIsSafe, hnz]
    exact hk
  · rintro ⟨hi, hfalse⟩
    simp [ctxIsSafe, hi] at hfalse
    exact ⟨i, hi, (Nat.zero_add i).symm, hfalse⟩

/-- `normIdxsOfCtx Γ` has no duplicate indices. -/
theorem normIdxsOfCtx_nodup (Γ : List Nat) : (normIdxsOfCtx Γ).Nodup :=
  nodup_normIdxsAux 0 Γ

/-- `varBoundInLHS` on `shiftVarPats off n`. -/
theorem varBoundInLHS_shiftVarPats (off n x : Nat) :
    varBoundInLHS (shiftVarPats off n) x = true ↔ off ≤ x ∧ x < off + n := by
  rw [varBoundInLHS_iff_mem_listVars, listVars_shiftVarPats, mem_range'_one_iff]

/-- `varBoundInLHS` on `p0 :: shiftVarPats 1 n`. -/
theorem varBoundInLHS_cons_shiftVarPats (p0 : FOPPat) (n x : Nat) :
    varBoundInLHS (p0 :: shiftVarPats 1 n) x = true ↔ p0.hasVar x = true ∨ (1 ≤ x ∧ x < 1 + n) := by
  rw [varBoundInLHS_iff_mem_listVars, FOPPat.listVars, List.mem_append,
    ← hasVar_iff_mem_vars, listVars_shiftVarPats, mem_range'_one_iff]

/-- `varIsSafeAux` on `shiftVarPats off n` evaluates `isSafe (idx + k)` for `x = off + k`. -/
theorem varIsSafeAux_shiftVarPats (isSafe : Nat → Bool) :
    ∀ (idx off n x : Nat), off ≤ x → x < off + n →
      varIsSafeAux isSafe idx x (shiftVarPats off n) = isSafe (idx + (x - off))
  | idx, off, 0, x, hle, hlt => by omega
  | idx, off, n + 1, x, hle, hlt => by
      simp only [shiftVarPats, List.range'_succ, List.map_cons, varIsSafeAux, FOPPat.hasVar]
      by_cases hx : x = off
      · subst hx
        simp
      · have hne : (x == off) = false := beq_false_of_ne hx
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hrec := varIsSafeAux_shiftVarPats isSafe (idx + 1) (off + 1) n x
          (by omega) (by omega)
        have heq : idx + 1 + (x - (off + 1)) = idx + (x - off) := by omega
        simpa [shiftVarPats, heq] using hrec

/-- `varIsSafeInLHS` on `stdVarPats Γ.length` under `ctxIsSafe Γ`. -/
theorem varIsSafeInLHS_stdVarPats (Γ : List Nat) (x : Nat) (hx : x < Γ.length) :
    varIsSafeInLHS (stdVarPats Γ.length) (ctxIsSafe Γ) x = decide (Γ[x]'hx = 0) := by
  rw [varIsSafeInLHS, stdVarPats, varIsSafeAux_shiftVarPats (ctxIsSafe Γ) 0 0 Γ.length x (Nat.zero_le _) (by omega)]
  simp [ctxIsSafe, hx]

/-- `varIsSafeInLHS` on `p0 :: shiftVarPats 1 Γ.length` when `p0` only binds variable `0` (or none). -/
theorem varIsSafeInLHS_cons_shiftVarPats_tail (p0 : FOPPat) (hp0 : ∀ y, p0.hasVar y = true → y = 0)
    (isSafe : Nat → Bool) (Γ : List Nat) (k : Nat) (hk : k < Γ.length) :
    varIsSafeInLHS (p0 :: shiftVarPats 1 Γ.length) isSafe (1 + k) = isSafe (1 + k) := by
  dsimp only [varIsSafeInLHS, varIsSafeAux]
  have hnot : p0.hasVar (1 + k) = false := by
    cases h : p0.hasVar (1 + k) with
    | false => rfl
    | true => have h0 := hp0 (1 + k) h; omega
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  rw [varIsSafeAux_shiftVarPats isSafe 1 1 Γ.length (1 + k) (by omega) (by omega)]
  simp

/-- `tier` bound: `e.maxTier ≤ 1` guarantees `r ≤ 1` and every slot in `Γ` is `≤ 1`. -/
theorem maxTier_le_one_tier :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r), e.maxTier ≤ 1 → r ≤ 1
  | _, _, .nil _ _, h => le_trans (Nat.le_max_left _ _) h
  | _, _, .var _ _ _, h => le_trans (Nat.le_max_left _ _) h
  | _, _, .cons0 e, h => maxTier_le_one_tier e h
  | _, _, .cons1 e, h => maxTier_le_one_tier e h
  | _, _, .tail e, h => maxTier_le_one_tier e h
  | _, _, .cases s _ _ _, h => maxTier_le_one_tier s (le_trans (Nat.le_max_left _ _) h)
  | _, _, .comp h0 _, h => maxTier_le_one_tier h0 (le_trans (Nat.le_max_left _ _) h)
  | _, _, .lift _ e, h => maxTier_le_one_tier e (le_trans (Nat.le_max_right _ _) h)
  | _, _, .wordRec j r0 hr _ _ _ _, h =>
      Nat.le_trans hr (Nat.le_trans (Nat.le_succ j) (le_trans (Nat.le_max_left _ _) h))

/-- `TieredWordProg.maxTier ≤ 1` propagates to all subprograms of `.wordRec`. -/
theorem wordRec_maxTier_le_one {Γ : List Nat} {j r0 : Nat} {hr : r0 ≤ j}
    {drv : TieredWordProg Γ (j + 1)} {base : TieredWordProg Γ r0}
    {s0 s1 : TieredWordProg (r0 :: (j + 1) :: Γ) r0}
    (h : (TieredWordProg.wordRec j r0 hr drv base s0 s1).maxTier ≤ 1) :
    j = 0 ∧ r0 = 0 ∧ drv.maxTier ≤ 1 ∧ base.maxTier ≤ 1 ∧ s0.maxTier ≤ 1 ∧ s1.maxTier ≤ 1 := by
  dsimp only [TieredWordProg.maxTier] at h
  have hj1 : j + 1 ≤ 1 := le_trans (Nat.le_max_left _ _) h
  have hj : j = 0 := by omega
  have hr0 : r0 = 0 := by omega
  have h1 : drv.maxTier ≤ 1 :=
    le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) h)
  have h2 : base.maxTier ≤ 1 :=
    le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) h))
  have h34 := le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) h))
  exact ⟨hj, hr0, h1, h2, le_trans (Nat.le_max_left _ _) h34, le_trans (Nat.le_max_right _ _) h34⟩

/-- `TieredWordProg.maxTier ≤ 1` propagates to `h` and every `args i` in `.comp`. -/
theorem comp_maxTier_le_one {Γ Δ : List Nat} {r : Nat}
    {hProg : TieredWordProg Δ r} {args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i]}
    (h : (TieredWordProg.comp hProg args).maxTier ≤ 1) :
    hProg.maxTier ≤ 1 ∧ ∀ i : Fin Δ.length, (args i).maxTier ≤ 1 := by
  dsimp only [TieredWordProg.maxTier] at h
  have hh : hProg.maxTier ≤ 1 := le_trans (Nat.le_max_left _ _) h
  have hfold : ((List.finRange Δ.length).foldl (fun acc i => max acc (args i).maxTier) 0) ≤ 1 :=
    le_trans (Nat.le_max_right _ _) h
  refine ⟨hh, fun i => ?_⟩
  have hmem : (args i).maxTier ≤
      (List.finRange Δ.length).foldl (fun acc x => max acc (args x).maxTier) 0 := by
    have hgen : ∀ (xs : List (Fin Δ.length)) (init : Nat),
        i ∈ xs → (args i).maxTier ≤ xs.foldl (fun acc x => max acc (args x).maxTier) init := by
      intro xs init hi
      induction xs generalizing init with
      | nil => cases hi
      | cons x xs ih =>
          dsimp only [List.foldl_cons]
          rcases List.mem_cons.mp hi with rfl | hrest
          · have hge : ∀ (ys : List (Fin Δ.length)) (z : Nat),
                z ≤ ys.foldl (fun acc x => max acc (args x).maxTier) z := by
              intro ys z
              induction ys generalizing z with
              | nil => exact Nat.le_refl _
              | cons _ _ ih2 => exact le_trans (Nat.le_max_left _ _) (ih2 _)
            exact le_trans (Nat.le_max_right _ _) (hge xs _)
          · exact ih _ hrest
    exact hgen (List.finRange Δ.length) 0 (List.mem_finRange i)
  exact le_trans hmem hfold

/-- Every coordinate appearing in `tieredNormPoly e` is `< Γ.length` and has tier `Γ[i] ≠ 0`. -/
theorem tieredNormPoly_varsSat :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r),
      (tieredNormPoly e).varsSat (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0)) = true
  | _, _, .nil _ _ => rfl
  | Γ, _, .var i _ _ => by
      dsimp only [tieredNormPoly]
      split_ifs with h0
      · rfl
      · have hnz : Γ[i] ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
        dsimp only [RawSupPoly.varsSat]
        rw [decide_eq_true_eq, list_getD_lt Γ i.1 i.isLt]
        exact ⟨i.isLt, hnz⟩
  | _, _, .cons0 e => by
      dsimp only [tieredNormPoly, RawSupPoly.varsSat]
      rw [Bool.and_eq_true]
      exact ⟨tieredNormPoly_varsSat e, rfl⟩
  | _, _, .cons1 e => by
      dsimp only [tieredNormPoly, RawSupPoly.varsSat]
      rw [Bool.and_eq_true]
      exact ⟨tieredNormPoly_varsSat e, rfl⟩
  | _, _, .tail e => tieredNormPoly_varsSat e
  | _, _, .cases _ bN b0 b1 => by
      dsimp only [tieredNormPoly, RawSupPoly.varsSat]
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨tieredNormPoly_varsSat bN, tieredNormPoly_varsSat b0, tieredNormPoly_varsSat b1⟩
  | Γ, _, .comp (Δ := Δ) h args => by
      dsimp only [tieredNormPoly, RawSupPoly.varsSat]
      rw [Bool.and_eq_true]
      constructor
      · have hgen : ∀ (xs : List (Fin Δ.length)) (init : RawSupPoly),
            init.varsSat (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0)) = true →
            (xs.foldl (fun acc i =>
              if Δ[i] == 0 then .add acc (tieredNormPoly (args i)) else acc) init).varsSat
                (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0)) = true := by
          intro xs init hinit
          induction xs generalizing init with
          | nil => exact hinit
          | cons x xs ih =>
              dsimp only [List.foldl_cons]
              split_ifs
              · refine ih (init.add (tieredNormPoly (args x))) ?_
                dsimp only [RawSupPoly.varsSat]
                rw [Bool.and_eq_true]
                exact ⟨hinit, tieredNormPoly_varsSat (args x)⟩
              · exact ih init hinit
        exact hgen (List.finRange Δ.length) (.const 0) rfl
      · apply RawSupPoly.varsSat_subst (fun j => decide (j < Δ.length ∧ Δ.getD j 0 ≠ 0))
          (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0))
        · intro j hj
          rw [decide_eq_true_eq] at hj
          split_ifs with hlt h0
          · rfl
          · exact tieredNormPoly_varsSat (args ⟨j, hlt⟩)
          · exact False.elim (hlt hj.1)
        · exact tieredNormPoly_varsSat h
  | t :: Γ, _, .lift _ e => by
      dsimp only [tieredNormPoly]
      apply RawSupPoly.varsSat_subst (fun j => decide (j < Γ.length ∧ Γ.getD j 0 ≠ 0))
        (fun i => decide (i < (t :: Γ).length ∧ (t :: Γ).getD i 0 ≠ 0))
      · intro j hj
        rw [decide_eq_true_eq] at hj
        dsimp only [RawSupPoly.varsSat]
        rw [decide_eq_true_eq]
        have hlt : j + 1 < (t :: Γ).length := by simp; exact hj.1
        refine ⟨hlt, ?_⟩
        simp only [List.getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hj.1,
          Option.getD_some] at hj ⊢
        exact hj.2
      · exact tieredNormPoly_varsSat e
  | Γ, _, .wordRec j r0 _ drv base s0 s1 => by
      let ctx := r0 :: (j + 1) :: Γ
      dsimp only [tieredNormPoly, RawSupPoly.varsSat]
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨tieredNormPoly_varsSat base, tieredNormPoly_varsSat drv, ?_, ?_⟩
      · apply RawSupPoly.varsSat_subst (fun m => decide (m < ctx.length ∧ ctx.getD m 0 ≠ 0))
          (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0))
        · intro m hm
          rcases m with _ | _ | k
          · rfl
          · exact tieredNormPoly_varsSat drv
          · rw [decide_eq_true_eq] at hm
            dsimp only [RawSupPoly.varsSat]
            rw [decide_eq_true_eq]
            have hlt : k < Γ.length := by
              have hlen : k + 2 < ctx.length := hm.1
              simp only [ctx, List.length_cons] at hlen
              omega
            refine ⟨hlt, ?_⟩
            have hgetCtx : ctx.getD (k + 2) 0 = Γ.getD k 0 := rfl
            rw [hgetCtx] at hm
            exact hm.2
        · exact tieredNormPoly_varsSat s0
      · apply RawSupPoly.varsSat_subst (fun m => decide (m < ctx.length ∧ ctx.getD m 0 ≠ 0))
          (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0))
        · intro m hm
          rcases m with _ | _ | k
          · rfl
          · exact tieredNormPoly_varsSat drv
          · rw [decide_eq_true_eq] at hm
            dsimp only [RawSupPoly.varsSat]
            rw [decide_eq_true_eq]
            have hlt : k < Γ.length := by
              have hlen : k + 2 < ctx.length := hm.1
              simp only [ctx, List.length_cons] at hlen
              omega
            refine ⟨hlt, ?_⟩
            have hgetCtx : ctx.getD (k + 2) 0 = Γ.getD k 0 := rfl
            rw [hgetCtx] at hm
            exact hm.2
        · exact tieredNormPoly_varsSat s1

/-- Every coordinate appearing in `desiredNormRaw e` is `< Γ.length`. -/
theorem desiredNormRaw_varsSat {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) :
    (desiredNormRaw e).varsSat (fun i => decide (i < Γ.length)) = true := by
  have hnorm : (tieredNormPoly e).varsSat (fun i => decide (i < Γ.length)) = true := by
    have hs := tieredNormPoly_varsSat e
    have hmono : ∀ (p : RawSupPoly),
        p.varsSat (fun i => decide (i < Γ.length ∧ Γ.getD i 0 ≠ 0)) = true →
        p.varsSat (fun i => decide (i < Γ.length)) = true := by
      intro p hp
      induction p with
      | const _ => rfl
      | var i => simp [RawSupPoly.varsSat] at hp ⊢; exact hp.1
      | add a b iha ihb =>
          simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
          exact ⟨iha hp.1, ihb hp.2⟩
      | mul a b iha ihb =>
          simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
          exact ⟨iha hp.1, ihb hp.2⟩
      | sup a b iha ihb =>
          simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
          exact ⟨iha hp.1, ihb hp.2⟩
    exact hmono (tieredNormPoly e) hs
  have hsafe : (safeMaxRaw Γ).varsSat (fun i => decide (i < Γ.length)) = true := by
    have hs := safeMaxRaw_varsSat Γ
    have hmono : ∀ (p : RawSupPoly),
        p.varsSat (fun i => decide (i < Γ.length ∧ Γ.getD i 0 = 0)) = true →
        p.varsSat (fun i => decide (i < Γ.length)) = true := by
      intro p hp
      induction p with
      | const _ => rfl
      | var i => simp [RawSupPoly.varsSat] at hp ⊢; exact hp.1
      | add a b iha ihb =>
          simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
          exact ⟨iha hp.1, ihb hp.2⟩
      | mul a b iha ihb =>
          simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
          exact ⟨iha hp.1, ihb hp.2⟩
      | sup a b iha ihb =>
          simp only [RawSupPoly.varsSat, Bool.and_eq_true] at hp ⊢
          exact ⟨iha hp.1, ihb hp.2⟩
    exact hmono (safeMaxRaw Γ) hs
  dsimp only [desiredNormRaw]
  split_ifs
  · simp [RawSupPoly.varsSat, hsafe, hnorm]
  · exact hnorm

/-- Exact entry index list length returned by `packArgs`. -/
@[simp] theorem packArgs_length (n : Nat) (stepFn : Fin n → Nat → List FOPDef × Nat) (off : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), (packArgs n stepFn off k hk).2.length = k
  | 0, _ => rfl
  | k + 1, hk => by
      simp [packArgs, packArgs_length n stepFn off k (Nat.le_of_succ_le hk)]

/-- Output specification for `packArgs`. -/
theorem packArgs_spec (fullDefs : List FOPDef) (n : Nat)
    (stepFn : Fin n → Nat → List FOPDef × Nat) (off : Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      let res := packArgs n stepFn off k hk
      res.2.length = k ∧
      (SliceAt fullDefs off res.1 →
        ∀ i (hi : i < k),
          ∃ offi : Nat,
            let ri := stepFn ⟨i, by omega⟩ offi
            SliceAt fullDefs offi ri.1 ∧
              res.2[i]'(by dsimp only [res]; rw [packArgs_length]; exact hi) = ri.2)
  | 0, _ => ⟨rfl, fun _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | k + 1, hk => by
      dsimp only [packArgs]
      have ih := packArgs_spec fullDefs n stepFn off k (Nat.le_of_succ_le hk)
      refine ⟨by simp [packArgs_length], fun hslice i hi => ?_⟩
      have hhead := sliceAt_head hslice
      have htail := sliceAt_tail hslice
      have ihSlice := ih.2 hhead
      by_cases hil : i < k
      · rcases ihSlice i hil with ⟨offi, hsl, heq⟩
        refine ⟨offi, hsl, ?_⟩
        have hlen : i < (packArgs n stepFn off k (Nat.le_of_succ_le hk)).2.length := by
          rw [packArgs_length]; exact hil
        simpa [List.getElem_append_left hlen] using heq
      · have hik : i = k := by omega
        subst i
        refine ⟨off + (packArgs n stepFn off k (Nat.le_of_succ_le hk)).1.length, htail, ?_⟩
        have hlenEq : (packArgs n stepFn off k (Nat.le_of_succ_le hk)).2.length = k :=
          packArgs_length n stepFn off k (Nat.le_of_succ_le hk)
        simp [List.getElem_append_right, hlenEq]

/-- Base two symbols `tailNormDef` and `tailSafeDef` are well-scoped at indices `0, 1` when
`2 ≤ fullDefs.length`. -/
private theorem baseFOPDefs_arity (fullDefs : List FOPDef) (hSlice : SliceAt fullDefs 0 baseFOPDefs) :
    ∀ g ∈ [0, 1], ∃ hg : g < fullDefs.length, (fullDefs[g]'hg).arity = 1 := by
  intro g hg
  have hle := hSlice.hle
  simp only [baseFOPDefs, List.length_cons, List.length_nil] at hle
  rcases List.mem_cons.mp hg with rfl | hg1
  · have h0 := hSlice.heq 0 (by simp [baseFOPDefs])
    dsimp only [Nat.zero_add, baseFOPDefs, List.getElem_cons_zero] at h0
    exact ⟨by omega, by rw [h0]; rfl⟩
  · rcases List.mem_cons.mp hg1 with rfl | hg2
    · have h1 := hSlice.heq 1 (by simp [baseFOPDefs])
      dsimp only [Nat.zero_add, baseFOPDefs, List.getElem_cons_succ, List.getElem_cons_zero] at h1
      exact ⟨by omega, by rw [h1]; rfl⟩
    · cases hg2

/-- Metadata and structural invariants satisfied by every compiled `TieredWordProg` entry. -/
theorem compileTieredDefs_entry_spec :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (off : Nat),
      let res := compileTieredDefs e off
      res.2 = off + res.1.length - 1 ∧ 0 < res.1.length ∧
      (∀ fullDefs, SliceAt fullDefs off res.1 →
        ∃ he : res.2 < fullDefs.length,
          let d := fullDefs[res.2]'he
          d.arity = Γ.length ∧
          d.isSafe = ctxIsSafe Γ ∧
          d.isLinear = true ∧
          d.normIdxs = normIdxsOfCtx Γ ∧
          d.theta = desiredNormRaw e)
  | Γ, r, .nil _ _, off =>
      ⟨rfl, Nat.succ_pos 0, fun fullDefs hs => by
        dsimp only [compileTieredDefs] at hs ⊢
        rcases sliceAt_single hs with ⟨hlt, heq⟩
        exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  | Γ, r, .var i _ hr, off =>
      ⟨rfl, Nat.succ_pos 0, fun fullDefs hs => by
        dsimp only [compileTieredDefs] at hs ⊢
        rcases sliceAt_single hs with ⟨hlt, heq⟩
        exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  | Γ, r, .cons0 e, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp, by simp, fun fullDefs hs => ?_⟩
      rcases sliceAt_cons_last hs with ⟨_, hlt, heq⟩
      exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Γ, r, .cons1 e, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp, by simp, fun fullDefs hs => ?_⟩
      rcases sliceAt_cons_last hs with ⟨_, hlt, heq⟩
      exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Γ, r, .tail e, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp, by simp, fun fullDefs hs => ?_⟩
      rcases sliceAt_cons_last hs with ⟨_, hlt, heq⟩
      exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Γ, r, .cases s bN b0 b1, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun fullDefs hs => ?_⟩
      have hsTail := sliceAt_tail hs
      simp only [List.length_append] at hsTail
      rcases (sliceAt_pair hsTail).2 with ⟨hlt, heq⟩
      simp only [← Nat.add_assoc] at hlt heq
      exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Γ, _r, .comp (Δ := Δ) h args, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun fullDefs hs => ?_⟩
      have hsW := sliceAt_tail hs
      simp only [List.length_append] at hsW
      rcases sliceAt_single hsW with ⟨hlt, heq⟩
      simp only [← Nat.add_assoc] at hlt heq
      exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | t :: Γ, r, .lift _ e, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp, by simp, fun fullDefs hs => ?_⟩
      rcases sliceAt_cons_last hs with ⟨_, hlt, heq⟩
      exact ⟨hlt, by rw [heq]; refine ⟨by simp [Nat.add_comm], rfl, rfl, rfl, rfl⟩⟩
  | Γ, _, .wordRec j r0 hr drv base s0 s1, off => by
      dsimp only [compileTieredDefs]
      refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun fullDefs hs => ?_⟩
      have hsTail := sliceAt_tail hs
      simp only [List.length_append] at hsTail
      rcases (sliceAt_pair hsTail).2 with ⟨hlt, heq⟩
      simp only [← Nat.add_assoc] at hlt heq
      exact ⟨hlt, by rw [heq]; refine ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Well-scopedness helper for `stdVarTerms` and `shiftVarTerms`. -/
theorem shiftVarTerms_wellScoped (nf : Nat) (ar : Fin nf → Nat) :
    ∀ (off n : Nat) (t : FOPTerm), t ∈ shiftVarTerms off n → t.WellScoped nf ar
  | _, 0, _, ht => by cases ht
  | off, n + 1, t, ht => by
      simp only [shiftVarTerms, List.range'_succ, List.map_cons, List.mem_cons] at ht
      rcases ht with rfl | htl
      · simp [FOPTerm.WellScoped]
      · exact shiftVarTerms_wellScoped nf ar (off + 1) n t htl

/-- Well-scopedness helper for `normOnlyVarTermsAux`. -/
theorem normOnlyVarTermsAux_wellScoped (nf : Nat) (ar : Fin nf → Nat) :
    ∀ (off : Nat) (Γ : List Nat) (t : FOPTerm), t ∈ normOnlyVarTermsAux off Γ → t.WellScoped nf ar
  | _, [], _, ht => by cases ht
  | off, x :: xs, t, ht => by
      simp only [normOnlyVarTermsAux, List.mem_cons] at ht
      rcases ht with rfl | htl
      · split_ifs <;> simp [FOPTerm.WellScoped]
      · exact normOnlyVarTermsAux_wellScoped nf ar (off + 1) xs t htl

/-- Every definition in `sub` (part of `fullDefs` at offset `_off`) satisfies `rules_wf` and
`normIdxs` invariants whenever `baseFOPDefs` sits at offset `0`. -/
def SliceWF (fullDefs : List FOPDef) (_off : Nat) (sub : List FOPDef) : Prop :=
  ∀ (k : Nat) (hk : k < sub.length),
    let d := sub[k]'hk
    (d.normIdxs).Nodup ∧
    (∀ i, i ∈ d.normIdxs ↔ ∃ _hi : i < d.arity, d.isSafe i = false) ∧
    (∀ r ∈ d.rules,
      r.lhs.length = d.arity ∧ FOPPat.LinearList r.lhs ∧
      r.rhs.WellScoped fullDefs.length (fun g => (fullDefs[g.1]'g.2).arity))

private theorem sliceWF_append {fullDefs a b : List FOPDef} {off : Nat}
    (ha : SliceWF fullDefs off a) (hb : SliceWF fullDefs (off + a.length) b) :
    SliceWF fullDefs off (a ++ b) := by
  intro k hk
  by_cases hka : k < a.length
  · simpa [List.getElem_append_left hka] using ha k hka
  · have hge : a.length ≤ k := Nat.le_of_not_lt hka
    simpa [List.getElem_append_right hge] using hb (k - a.length) (by simp at hk; omega)

private theorem sliceWF_append4 {fullDefs a b c d e : List FOPDef} {off : Nat}
    (ha : SliceWF fullDefs off a)
    (hb : SliceWF fullDefs (off + a.length) b)
    (hc : SliceWF fullDefs (off + a.length + b.length) c)
    (hd : SliceWF fullDefs (off + a.length + b.length + c.length) d)
    (he : SliceWF fullDefs (off + a.length + b.length + c.length + d.length) e) :
    SliceWF fullDefs off (a ++ b ++ c ++ d ++ e) := by
  have hc' : SliceWF fullDefs (off + (a ++ b).length) c := by
    simpa only [List.length_append, ← Nat.add_assoc] using hc
  have hd' : SliceWF fullDefs (off + (a ++ b ++ c).length) d := by
    simpa only [List.length_append, ← Nat.add_assoc] using hd
  have he' : SliceWF fullDefs (off + (a ++ b ++ c ++ d).length) e := by
    simpa only [List.length_append, ← Nat.add_assoc] using he
  exact sliceWF_append (sliceWF_append (sliceWF_append (sliceWF_append ha hb) hc') hd') he'

/-- `baseFOPDefs` satisfies `SliceWF` when `baseFOPDefs` is at offset `0`. -/
theorem baseFOPDefs_sliceWF (fullDefs : List FOPDef) (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    SliceWF fullDefs 0 baseFOPDefs := by
  intro k hk
  rcases hBase with ⟨_, _⟩
  have hk2 : k = 0 ∨ k = 1 := by simp [baseFOPDefs] at hk; omega
  rcases hk2 with rfl | rfl
  · refine ⟨normIdxsOfCtx_nodup [1], normIdxsOfCtx_wf [1], fun r hr => ?_⟩
    simp only [baseFOPDefs, tailNormDef, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, ?_, by simp [FOPTerm.WellScoped]⟩ <;>
      simp [FOPPat.LinearList, FOPPat.listVars, FOPPat.vars]
  · refine ⟨normIdxsOfCtx_nodup [0], normIdxsOfCtx_wf [0], fun r hr => ?_⟩
    simp only [baseFOPDefs, tailSafeDef, List.getElem_cons_succ, List.getElem_cons_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, ?_, by simp [FOPTerm.WellScoped]⟩ <;>
      simp [FOPPat.LinearList, FOPPat.listVars, FOPPat.vars]

/-- Compiled slice of `compileTieredDefs e off` satisfies `SliceWF`. -/
theorem compileTieredDefs_sliceWF (fullDefs : List FOPDef)
    (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (off : Nat),
      SliceAt fullDefs off (compileTieredDefs e off).1 →
      SliceWF fullDefs off (compileTieredDefs e off).1
  | Γ, r, .nil _ _, off, _ => by
      intro k hk
      dsimp only [compileTieredDefs] at hk ⊢
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, by simp [FOPTerm.WellScoped]⟩
  | Γ, r, .var i _ hr, off, _ => by
      intro k hk
      dsimp only [compileTieredDefs] at hk ⊢
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr2 => ?_⟩
      simp only [List.mem_singleton] at hr2
      subst hr2
      exact ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, by simp [FOPTerm.WellScoped]⟩
  | Γ, r, .cons0 e, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, _, _⟩
      refine sliceWF_append (compileTieredDefs_sliceWF fullDefs hBase e off hsE) ?_
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨hee, har, _⟩
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, ?_⟩
      simp only [FOPTerm.WellScoped]
      refine ⟨hee, by split_ifs <;> simp [har], fun a ha => ?_⟩
      split_ifs at ha
      · exact shiftVarTerms_wellScoped _ _ 0 Γ.length a ha
      · exact normOnlyVarTermsAux_wellScoped _ _ 0 Γ a ha
  | Γ, r, .cons1 e, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, _, _⟩
      refine sliceWF_append (compileTieredDefs_sliceWF fullDefs hBase e off hsE) ?_
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨hee, har, _⟩
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, ?_⟩
      simp only [FOPTerm.WellScoped]
      refine ⟨hee, by split_ifs <;> simp [har], fun a ha => ?_⟩
      split_ifs at ha
      · exact shiftVarTerms_wellScoped _ _ 0 Γ.length a ha
      · exact normOnlyVarTermsAux_wellScoped _ _ 0 Γ a ha
  | Γ, r, .tail e, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, _, _⟩
      refine sliceWF_append (compileTieredDefs_sliceWF fullDefs hBase e off hsE) ?_
      have heSpec := compileTieredDefs_entry_spec e off
      rcases heSpec.2.2 fullDefs hsE with ⟨hee, har, _⟩
      have h01 := baseFOPDefs_arity fullDefs hBase
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, ?_⟩
      have hTail : ∃ ht : (if r == 0 then 1 else 0) < fullDefs.length,
          (fullDefs[if r == 0 then 1 else 0]'ht).arity = 1 := by
        split_ifs
        · exact h01 1 (by simp)
        · exact h01 0 (by simp)
      rcases hTail with ⟨ht, htar⟩
      simp only [FOPTerm.WellScoped]
      refine ⟨ht, by simp only [List.length_cons, List.length_nil]; exact htar.symm, fun a ha => ?_⟩
      simp only [List.mem_singleton] at ha
      subst ha
      simp only [FOPTerm.WellScoped]
      refine ⟨hee, by split_ifs <;> simp [har], fun b hb => ?_⟩
      split_ifs at hb
      · exact shiftVarTerms_wellScoped _ _ 0 Γ.length b hb
      · exact normOnlyVarTermsAux_wellScoped _ _ 0 Γ b hb
  | Γ, r, .cases s bN b0 b1, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      have hsS := sliceAt_head (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hsN := sliceAt_tail (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hs0 := sliceAt_tail (sliceAt_head (sliceAt_head hSlice))
      have hs1 := sliceAt_tail (sliceAt_head hSlice)
      have hsTail := sliceAt_tail hSlice
      simp only [List.length_append, ← Nat.add_assoc] at hsS hsN hs0 hs1 hsTail
      have ihs := compileTieredDefs_sliceWF fullDefs hBase s off hsS
      have ihn := compileTieredDefs_sliceWF fullDefs hBase bN _ hsN
      have ih0 := compileTieredDefs_sliceWF fullDefs hBase b0 _ hs0
      have ih1 := compileTieredDefs_sliceWF fullDefs hBase b1 _ hs1
      rcases (compileTieredDefs_entry_spec s off).2.2 fullDefs hsS with ⟨hes, hars, _⟩
      rcases (compileTieredDefs_entry_spec bN _).2.2 fullDefs hsN with ⟨heN, harN, _⟩
      rcases (compileTieredDefs_entry_spec b0 _).2.2 fullDefs hs0 with ⟨he0, har0, _⟩
      rcases (compileTieredDefs_entry_spec b1 _).2.2 fullDefs hs1 with ⟨he1, har1, _⟩
      rcases (sliceAt_pair hsTail).1 with ⟨hauxLt, hauxEq⟩
      have harAux := congrArg FOPDef.arity hauxEq
      dsimp only at harAux
      refine sliceWF_append4 ihs ihn ih0 ih1 ?_
      intro k hk
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk2 with rfl | rfl
      · simp only [List.getElem_cons_zero]
        let auxCtx : List Nat := (if r == 0 then 0 else 1) :: Γ
        refine ⟨normIdxsOfCtx_nodup auxCtx,
          fun i => by simpa only [auxCtx, List.length_cons, Nat.add_comm] using normIdxsOfCtx_wf auxCtx i,
          fun rule hr => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · refine ⟨by simp [shiftVarPats]; omega,
            cons_shiftVarPats_linear .pnil (by simp [FOPPat.vars]) (by simp [FOPPat.vars]) _, ?_⟩
          simp only [FOPTerm.WellScoped]
          exact ⟨heN, by simp [harN], fun a ha => shiftVarTerms_wellScoped _ _ 1 Γ.length a ha⟩
        · refine ⟨by simp [shiftVarPats]; omega,
            cons_shiftVarPats_linear (.pcons0 (.pvar 0)) (by simp [FOPPat.vars])
              (by simp [FOPPat.vars]) _, ?_⟩
          simp only [FOPTerm.WellScoped]
          exact ⟨he0, by simp [har0], fun a ha => shiftVarTerms_wellScoped _ _ 1 Γ.length a ha⟩
        · refine ⟨by simp [shiftVarPats]; omega,
            cons_shiftVarPats_linear (.pcons1 (.pvar 0)) (by simp [FOPPat.vars])
              (by simp [FOPPat.vars]) _, ?_⟩
          simp only [FOPTerm.WellScoped]
          exact ⟨he1, by simp [har1], fun a ha => shiftVarTerms_wellScoped _ _ 1 Γ.length a ha⟩
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr => ?_⟩
        simp only [List.mem_singleton] at hr
        subst hr
        refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, ?_⟩
        simp only [FOPTerm.WellScoped]
        refine ⟨hauxLt, ?_, fun a ha => ?_⟩
        · simp [harAux]; split_ifs <;> simp [Nat.add_comm]
        · simp only [List.mem_cons] at ha
          rcases ha with rfl | htail
          · simp only [FOPTerm.WellScoped]
            refine ⟨hes, by split_ifs <;> simp [hars], fun b hb => ?_⟩
            split_ifs at hb
            · exact shiftVarTerms_wellScoped _ _ 0 Γ.length b hb
            · exact normOnlyVarTermsAux_wellScoped _ _ 0 Γ b hb
          · split_ifs at htail
            · exact shiftVarTerms_wellScoped _ _ 0 Γ.length a htail
            · exact normOnlyVarTermsAux_wellScoped _ _ 0 Γ a htail
  | Γ, r, .comp (Δ := Δ) h args, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      have hsArgs := sliceAt_head (sliceAt_head hSlice)
      have hsh := sliceAt_tail (sliceAt_head hSlice)
      have ihh := compileTieredDefs_sliceWF fullDefs hBase h _ hsh
      rcases (compileTieredDefs_entry_spec h _).2.2 fullDefs hsh with ⟨heh, harh, _⟩
      have hpa := packArgs_spec fullDefs Δ.length
        (fun i o => compileTieredDefs (args i) o) off Δ.length (Nat.le_refl _)
      have hwfArgs : SliceWF fullDefs off
          (packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off Δ.length (Nat.le_refl _)).1 := by
        have hgen : ∀ (m : Nat) (hm : m ≤ Δ.length),
            SliceAt fullDefs off
              (packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off m hm).1 →
            SliceWF fullDefs off
              (packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off m hm).1 := by
          intro m hm hsM
          induction m with
          | zero => intro k hk; cases hk
          | succ m ihm =>
              dsimp only [packArgs] at hsM ⊢
              exact sliceWF_append (ihm _ (sliceAt_head hsM))
                (compileTieredDefs_sliceWF fullDefs hBase (args ⟨m, hm⟩) _ (sliceAt_tail hsM))
        exact hgen Δ.length (Nat.le_refl _) hsArgs
      refine sliceWF_append (sliceWF_append hwfArgs ihh) ?_
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, ?_⟩
      simp only [FOPTerm.WellScoped]
      refine ⟨heh, by simp [harh], fun a ha => ?_⟩
      have hCompArg : ∀ (idx : Nat) (ds : List Nat), idx + ds.length = Δ.length →
          ∀ a ∈ compCallArgs Γ
              (packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off Δ.length (Nat.le_refl _)).2
              idx ds,
            a.WellScoped fullDefs.length (fun g => (fullDefs[g.1]'g.2).arity) := by
        intro idx ds hlen a ha
        induction ds generalizing idx with
        | nil => cases ha
        | cons t ds ihds =>
            simp only [compCallArgs, List.mem_cons] at ha
            rcases ha with rfl | hrest
            · have hidx : idx < Δ.length := by simp only [List.length_cons] at hlen; omega
              rcases hpa.2 hsArgs idx hidx with ⟨offi, hsi, heqi⟩
              rcases (compileTieredDefs_entry_spec (args ⟨idx, hidx⟩) offi).2.2 fullDefs hsi with
                ⟨hei, hari, _⟩
              have hgetD :
                  (packArgs Δ.length (fun i o => compileTieredDefs (args i) o)
                    off Δ.length (Nat.le_refl _)).2.getD idx 0 =
                  (compileTieredDefs (args ⟨idx, hidx⟩) offi).2 := by
                have hltp : idx <
                    (packArgs Δ.length (fun i o => compileTieredDefs (args i) o)
                      off Δ.length (Nat.le_refl _)).2.length := by
                  rw [hpa.1]; exact hidx
                simpa [List.getD, List.getElem?_eq_getElem hltp] using heqi
              rw [hgetD]
              simp only [FOPTerm.WellScoped]
              refine ⟨hei, ?_, fun b hb => ?_⟩
              · split_ifs <;> simp [hari]
              · split_ifs at hb
                · exact shiftVarTerms_wellScoped _ _ 0 Γ.length b hb
                · exact normOnlyVarTermsAux_wellScoped _ _ 0 Γ b hb
            · exact ihds (idx + 1) (by simp at hlen; omega) hrest
      exact hCompArg 0 Δ (Nat.zero_add Δ.length) a ha
  | t :: Γ, r, .lift _ e, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, _, _⟩
      have ihe := compileTieredDefs_sliceWF fullDefs hBase e off hsE
      rcases (compileTieredDefs_entry_spec e off).2.2 fullDefs hsE with ⟨hee, hare, _⟩
      refine sliceWF_append ihe ?_
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero]
      refine ⟨normIdxsOfCtx_nodup (t :: Γ),
        fun i => by simpa only [List.length_cons, Nat.add_comm] using normIdxsOfCtx_wf (t :: Γ) i,
        fun rule hr => ?_⟩
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 (1 + Γ.length), ?_⟩
      simp only [FOPTerm.WellScoped]
      refine ⟨hee, by split_ifs <;> simp [hare], fun a ha => ?_⟩
      split_ifs at ha
      · exact shiftVarTerms_wellScoped _ _ 1 Γ.length a ha
      · exact normOnlyVarTermsAux_wellScoped _ _ 1 Γ a ha
  | Γ, _, .wordRec j r0 hr drv base s0 s1, off, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      have hsD := sliceAt_head (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hsB := sliceAt_tail (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hs0 := sliceAt_tail (sliceAt_head (sliceAt_head hSlice))
      have hs1 := sliceAt_tail (sliceAt_head hSlice)
      have hsTail := sliceAt_tail hSlice
      simp only [List.length_append, ← Nat.add_assoc] at hsD hsB hs0 hs1 hsTail
      have ihd := compileTieredDefs_sliceWF fullDefs hBase drv off hsD
      have ihb := compileTieredDefs_sliceWF fullDefs hBase base _ hsB
      have ih0 := compileTieredDefs_sliceWF fullDefs hBase s0 _ hs0
      have ih1 := compileTieredDefs_sliceWF fullDefs hBase s1 _ hs1
      rcases (compileTieredDefs_entry_spec drv off).2.2 fullDefs hsD with ⟨hed, hard, _⟩
      rcases (compileTieredDefs_entry_spec base _).2.2 fullDefs hsB with ⟨heb, harb, _⟩
      rcases (compileTieredDefs_entry_spec s0 _).2.2 fullDefs hs0 with ⟨he0, har0, _⟩
      rcases (compileTieredDefs_entry_spec s1 _).2.2 fullDefs hs1 with ⟨he1, har1, _⟩
      rcases (sliceAt_pair hsTail).1 with ⟨hrecLt, hrecEq⟩
      have harRec := congrArg FOPDef.arity hrecEq
      dsimp only at harRec
      refine sliceWF_append4 ihd ihb ih0 ih1 ?_
      intro k hk
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk2 with rfl | rfl
      · simp only [List.getElem_cons_zero]
        refine ⟨normIdxsOfCtx_nodup (1 :: Γ),
          fun i => by simpa only [List.length_cons, Nat.add_comm] using normIdxsOfCtx_wf (1 :: Γ) i,
          fun rule hr2 => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
        rcases hr2 with rfl | rfl | rfl
        · refine ⟨by simp [shiftVarPats]; omega,
            cons_shiftVarPats_linear .pnil (by simp [FOPPat.vars]) (by simp [FOPPat.vars]) _, ?_⟩
          simp only [FOPTerm.WellScoped]
          exact ⟨heb, by simp [harb], fun a ha => shiftVarTerms_wellScoped _ _ 1 Γ.length a ha⟩
        · refine ⟨by simp [shiftVarPats]; omega,
            cons_shiftVarPats_linear (.pcons0 (.pvar 0)) (by simp [FOPPat.vars])
              (by simp [FOPPat.vars]) _, ?_⟩
          simp only [FOPTerm.WellScoped]
          refine ⟨he0, by simp [har0], fun a ha => ?_⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | rfl | ha
          · simp only [FOPTerm.WellScoped]
            refine ⟨hrecLt, by simp [harRec, Nat.add_comm], fun b hb => ?_⟩
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb
            · simp [FOPTerm.WellScoped]
            · exact shiftVarTerms_wellScoped _ _ 1 Γ.length b hb
          · simp [FOPTerm.WellScoped]
          · exact shiftVarTerms_wellScoped _ _ 1 Γ.length a ha
        · refine ⟨by simp [shiftVarPats]; omega,
            cons_shiftVarPats_linear (.pcons1 (.pvar 0)) (by simp [FOPPat.vars])
              (by simp [FOPPat.vars]) _, ?_⟩
          simp only [FOPTerm.WellScoped]
          refine ⟨he1, by simp [har1], fun a ha => ?_⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | rfl | ha
          · simp only [FOPTerm.WellScoped]
            refine ⟨hrecLt, by simp [harRec, Nat.add_comm], fun b hb => ?_⟩
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb
            · simp [FOPTerm.WellScoped]
            · exact shiftVarTerms_wellScoped _ _ 1 Γ.length b hb
          · simp [FOPTerm.WellScoped]
          · exact shiftVarTerms_wellScoped _ _ 1 Γ.length a ha
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨normIdxsOfCtx_nodup Γ, normIdxsOfCtx_wf Γ, fun rule hr2 => ?_⟩
        simp only [List.mem_singleton] at hr2
        subst hr2
        refine ⟨by simp [stdVarPats], shiftVarPats_linear 0 Γ.length, ?_⟩
        simp only [FOPTerm.WellScoped]
        refine ⟨hrecLt, by simp [harRec, Nat.add_comm], fun a ha => ?_⟩
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp only [FOPTerm.WellScoped]
          exact ⟨hed, by simp [hard], fun b hb => normOnlyVarTermsAux_wellScoped _ _ 0 Γ b hb⟩
        · exact shiftVarTerms_wellScoped _ _ 0 Γ.length a ha

/-- Package a compiled `TieredWordProg [1] 0` into a valid `FOPProgram`. -/
def compileTieredProgram (p : TieredWordProg [1] 0) : FOPProgram :=
  let dMain := (compileTieredDefs p 2).1
  let entry := (compileTieredDefs p 2).2
  let fullDefs := baseFOPDefs ++ dMain
  have hBase : SliceAt fullDefs 0 baseFOPDefs := sliceAt_append_left baseFOPDefs dMain
  have hMain : SliceAt fullDefs 2 dMain := sliceAt_append_right baseFOPDefs dMain
  have heSpec := compileTieredDefs_entry_spec p 2
  have hEntry := heSpec.2.2 fullDefs hMain
  have hWF : SliceWF fullDefs 0 fullDefs := by
    rw [show fullDefs = baseFOPDefs ++ dMain from rfl]
    exact sliceWF_append (baseFOPDefs_sliceWF fullDefs hBase)
      (compileTieredDefs_sliceWF fullDefs hBase p 2 hMain)
  { numFuncs := fullDefs.length
    arity := fun f => (fullDefs[f.1]'f.2).arity
    rules := fun f => (fullDefs[f.1]'f.2).rules
    main := ⟨entry, hEntry.1⟩
    main_arity := hEntry.2.1
    rules_wf := fun f r hr => (hWF f.1 f.2).2.2 r hr }

/-! ### Certificates (`PolySupInterp` & `PredicativePathOrder`) & Equivalence Proofs -/

/-- Helper evaluation of `evalSupTerm` on `shiftVarTerms off n`. -/
theorem evalSupTermList_shiftVarTerms (P : FOPProgram) (θ : ∀ f, SupPoly (P.arity f))
    (σ : Nat → Nat) : ∀ off n : Nat,
      evalSupTermList P θ σ (shiftVarTerms off n) = (List.range' off n).map σ
  | _, 0 => rfl
  | off, n + 1 => by
      simp only [shiftVarTerms, List.range'_succ, List.map_cons, evalSupTermList, evalSupTerm]
      exact congrArg (σ off :: ·) (evalSupTermList_shiftVarTerms P θ σ (off + 1) n)

/-- `getD` into `evalSupTermList ... (shiftVarTerms off n)`. -/
theorem evalSupTermList_shiftVarTerms_getD (P : FOPProgram) (θ : ∀ f, SupPoly (P.arity f))
    (σ : Nat → Nat) (off n i : Nat) (hi : i < n) :
    (evalSupTermList P θ σ (shiftVarTerms off n)).getD i 0 = σ (off + i) := by
  rw [evalSupTermList_shiftVarTerms]
  simp [List.getD, hi]

/-- `getD` into `evalSupTermList ... (normOnlyVarTermsAux off Γ)`. -/
theorem evalSupTermList_normOnly_getD (P : FOPProgram) (θ : ∀ f, SupPoly (P.arity f))
    (σ : Nat → Nat) : ∀ (off : Nat) (Γ : List Nat) (i : Nat) (hi : i < Γ.length),
      (evalSupTermList P θ σ (normOnlyVarTermsAux off Γ)).getD i 0 =
        if Γ[i]'hi == 0 then 0 else σ (off + i)
  | off, [], i, hi => (Nat.not_lt_zero i hi).elim
  | off, x :: xs, 0, _ => by
      dsimp only [normOnlyVarTermsAux, List.getElem_cons_zero]
      split_ifs <;> simp [evalSupTermList, evalSupTerm, List.getD]
  | off, x :: xs, i + 1, hi => by
      dsimp only [normOnlyVarTermsAux, evalSupTermList]
      have hrec := evalSupTermList_normOnly_getD P θ σ (off + 1) xs i (by simp at hi; omega)
      have heq : off + 1 + i = off + (i + 1) := by omega
      simpa [List.getD, heq] using hrec

/-- `evalSupPat` on `shiftVarPats off n` at index `i < n`. -/
theorem evalSupPat_shiftVarPats_getD (σ : Nat → Nat) :
    ∀ (off n i : Nat), i < n →
      evalSupPat σ ((shiftVarPats off n).getD i .pnil) = σ (off + i)
  | off, 0, i, hi => (Nat.not_lt_zero i hi).elim
  | off, _ + 1, 0, _ => by simp [shiftVarPats, evalSupPat, List.getD]
  | off, n + 1, i + 1, hi => by
      have hrec := evalSupPat_shiftVarPats_getD σ (off + 1) n i (by omega)
      have heq : off + 1 + i = off + (i + 1) := by omega
      simpa [shiftVarPats, List.range'_succ, List.getD, heq] using hrec

/-- `evalSupTerm` on `call ee args` when `fullDefs[ee]` matches `CompileTieredDefs`. -/
private theorem evalSupTerm_call_compiled (fullDefs : List FOPDef)
    (P : FOPProgram) (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (σ : Nat → Nat) {ee : Nat} (hee : ee < fullDefs.length)
    {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    (har : (fullDefs[ee]'hee).arity = Γ.length)
    (htheta : (fullDefs[ee]'hee).theta = desiredNormRaw e)
    (args : List FOPTerm) (_hargs : args.length = Γ.length) :
    evalSupTerm P θ σ (.call ee args) =
      (desiredNormRaw e).eval (fun i =>
        if _hi : i < Γ.length then (evalSupTermList P θ σ args).getD i 0 else 0) := by
  have hfP : ee < P.numFuncs := hNum.symm ▸ hee
  dsimp only [evalSupTerm]
  simp only [hfP, ↓reduceDIte, hθ ⟨ee, hfP⟩]
  have hcast : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂) (p : RawSupPoly) (v : Fin k₁ → Nat),
      (hk ▸ p.toSupPoly k₂).eval v =
        p.eval (fun i => if hi : i < k₂ then v ⟨i, hk ▸ hi⟩ else 0) := by
    intro k₁ k₂ hk p v
    subst hk
    exact p.eval_toSupPoly k₁ v
  rw [hcast _ _ (hAr ⟨ee, hfP⟩) _ _, htheta]
  apply RawSupPoly.eval_congr _ (desiredNormRaw_varsSat e)
  intro i hi
  have hiΓ : i < Γ.length := decide_eq_true_eq.mp hi
  have hia : i < (fullDefs[ee]'hee).arity := har.symm ▸ hiΓ
  simp only [hiΓ, hia, ↓reduceDIte]

/-- Helper: `(evalSupTermList P θ σ args).getD i 0 = evalSupTerm P θ σ (args[i])`. -/
private theorem evalSupTermList_getD_eq (P : FOPProgram) (θ : ∀ f, SupPoly (P.arity f))
    (σ : Nat → Nat) : ∀ (args : List FOPTerm) (i : Nat) (hi : i < args.length),
      (evalSupTermList P θ σ args).getD i 0 = evalSupTerm P θ σ (args[i]'hi)
  | [], i, hi => (Nat.not_lt_zero i hi).elim
  | a :: _, 0, _ => rfl
  | _ :: as, i + 1, hi => by
      simpa [evalSupTermList, List.getD] using evalSupTermList_getD_eq P θ σ as i (by simp at hi; omega)

/-- `desiredNormRaw` matches `(desiredNormRaw (.comp h args))` under composition substitution. -/
private theorem comp_sup_bound_aux (Γ Δ : List Nat) (r : Nat)
    (hProg : TieredWordProg Δ r) (args : (i : Fin Δ.length) → TieredWordProg Γ Δ[i])
    (σ : Nat → Nat) :
    let argVals : Nat → Nat := fun i =>
      if hi : i < Δ.length then
        if Δ[i] == 0 then (safeMaxRaw Γ).eval σ + (tieredNormPoly (args ⟨i, hi⟩)).eval σ
        else (tieredNormPoly (args ⟨i, hi⟩)).eval σ
      else 0
    (if r == 0 then (safeMaxRaw Δ).eval argVals + (tieredNormPoly hProg).eval argVals
     else (tieredNormPoly hProg).eval argVals) ≤
      (desiredNormRaw (.comp hProg args)).eval σ := by
  intro argVals
  let S := (safeMaxRaw Γ).eval σ
  have hsum : (tieredNormPoly hProg).eval argVals =
      ((tieredNormPoly hProg).subst fun j =>
        if hj : j < Δ.length then
          if Δ[j] == 0 then .const 0 else tieredNormPoly (args ⟨j, hj⟩)
        else .const 0).eval σ := by
    rw [RawSupPoly.eval_subst]
    apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat hProg)
    intro j hj
    rw [decide_eq_true_eq] at hj
    simp only [List.getD] at hj
    have hjlt : j < Δ.length := hj.1
    have hnz : Δ[j] ≠ 0 := by simpa [hjlt] using hj.2
    have hbeq : (Δ[j] == 0) = false := beq_false_of_ne hnz
    simp only [argVals, hjlt, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hr0
  · dsimp only [desiredNormRaw, tieredNormPoly]
    simp only [hr0, ↓reduceIte, RawSupPoly.eval]
    have hsumArgs : ∀ (xs : List (Fin Δ.length)) (init : RawSupPoly),
        ∀ i ∈ xs, Δ[i] = 0 →
          (tieredNormPoly (args i)).eval σ ≤
            (xs.foldl (fun acc x =>
              if Δ[x] == 0 then .add acc (tieredNormPoly (args x)) else acc) init).eval σ := by
      intro xs init i hi h0
      induction xs generalizing init with
      | nil => cases hi
      | cons x xs ih =>
          dsimp only [List.foldl_cons]
          rcases List.mem_cons.mp hi with rfl | hrest
          · have hbeq : (Δ[i] == 0) = true := beq_iff_eq.mpr h0
            simp only [hbeq, ↓reduceIte]
            have hge : ∀ (ys : List (Fin Δ.length)) (z : RawSupPoly),
                z.eval σ ≤ (ys.foldl (fun acc y =>
                  if Δ[y] == 0 then .add acc (tieredNormPoly (args y)) else acc) z).eval σ := by
              intro ys z
              induction ys generalizing z with
              | nil => exact Nat.le_refl _
              | cons y ys ihy =>
                  dsimp only [List.foldl_cons]
                  split_ifs
                  · exact le_trans (Nat.le_add_right (z.eval σ) _) (ihy (z.add (tieredNormPoly (args y))))
                  · exact ihy z
            exact le_trans (Nat.le_add_left _ _) (hge xs (init.add (tieredNormPoly (args i))))
          · split_ifs
            · exact ih _ hrest
            · exact ih init hrest
    let normSum := ((List.finRange Δ.length).foldl
      (fun (acc : RawSupPoly) (i : Fin Δ.length) =>
        if Δ[i] == 0 then .add acc (tieredNormPoly (args i)) else acc)
      (.const 0)).eval σ
    have hsafeLe : (safeMaxRaw Δ).eval argVals ≤ S + normSum := by
      apply safeMaxRaw_eval_le Δ argVals (S + normSum)
      intro i hi
      have hbeq : (Δ[i.1]'i.isLt == 0) = true := beq_iff_eq.mpr (by simpa using hi)
      have hle := hsumArgs (List.finRange Δ.length) (.const 0) i (List.mem_finRange i) hi
      simp only [argVals, i.isLt, ↓reduceDIte, hbeq, Fin.eta]
      exact Nat.add_le_add_left hle S
    rw [← hsum]
    omega
  · dsimp only [desiredNormRaw, tieredNormPoly]
    simp only [hr0, Bool.false_eq_true, ↓reduceIte, RawSupPoly.eval]
    rw [← hsum]
    exact Nat.le_add_left _ _

/-- Shared evaluation of `(θ f).eval` against `stdVarPats Γ.length` when `theta = desiredNormRaw e`. -/
private theorem eval_theta_stdVarPats (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (σ : Nat → Nat) {f : Fin P.numFuncs} {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    (har : (fullDefs[f.1]'(hNum ▸ f.2)).arity = Γ.length)
    (htheta : (fullDefs[f.1]'(hNum ▸ f.2)).theta = desiredNormRaw e) :
    (θ f).eval (fun j => evalSupPat σ ((stdVarPats Γ.length).getD j.1 .pnil)) =
      (desiredNormRaw e).eval (fun j => if j < Γ.length then σ j else 0) := by
  rw [hθ f]
  have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly),
      (hk12 ▸ p.toSupPoly k₂).eval (fun j => evalSupPat σ ((stdVarPats Γ.length).getD j.1 .pnil)) =
        p.eval (fun j => if j < k₂ then evalSupPat σ ((stdVarPats Γ.length).getD j .pnil) else 0) := by
    intro k₁ k₂ hk12 p; subst hk12; exact p.eval_toSupPoly k₁ _
  rw [hg _ _ (hAr f) _, har, htheta]
  apply RawSupPoly.eval_congr _ (desiredNormRaw_varsSat e)
  intro j hj
  rw [decide_eq_true_eq] at hj
  have hjlt : j < Γ.length := hj
  simp only [hjlt, ↓reduceIte]
  simpa [stdVarPats] using evalSupPat_shiftVarPats_getD σ 0 Γ.length j hjlt

/-- Shared `evalSupTerm` evaluation of `.call ee (shiftVarTerms off Γ.length)`. -/
private theorem evalSupTerm_call_shiftVars (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (σ : Nat → Nat) {ee : Nat} (hee : ee < fullDefs.length)
    {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    (har : (fullDefs[ee]'hee).arity = Γ.length)
    (htheta : (fullDefs[ee]'hee).theta = desiredNormRaw e) (offVar : Nat) :
    evalSupTerm P θ σ (.call ee (shiftVarTerms offVar Γ.length)) =
      (desiredNormRaw e).eval (fun j => if j < Γ.length then σ (offVar + j) else 0) := by
  rw [evalSupTerm_call_compiled fullDefs P hNum hAr θ hθ σ hee e har htheta _ (by simp)]
  apply RawSupPoly.eval_congr _ (desiredNormRaw_varsSat e)
  intro j hj
  have hjlt : j < Γ.length := decide_eq_true_eq.mp hj
  simp only [hjlt, ↓reduceDIte]
  exact evalSupTermList_shiftVarTerms_getD P θ σ offVar Γ.length j hjlt

/-- Shared `evalSupTerm` evaluation of `.call ee (normOnlyVarTerms Γ offVar)` when `r ≠ 0`. -/
private theorem evalSupTerm_call_normOnly (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (σ : Nat → Nat) {ee : Nat} (hee : ee < fullDefs.length)
    {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (hr : r ≠ 0)
    (har : (fullDefs[ee]'hee).arity = Γ.length)
    (htheta : (fullDefs[ee]'hee).theta = desiredNormRaw e) (offVar : Nat) :
    evalSupTerm P θ σ (.call ee (normOnlyVarTerms Γ offVar)) =
      (tieredNormPoly e).eval (fun j => if j < Γ.length then σ (offVar + j) else 0) := by
  rw [evalSupTerm_call_compiled fullDefs P hNum hAr θ hθ σ hee e har htheta _ (by simp)]
  have hbeq : (r == 0) = false := beq_false_of_ne hr
  dsimp only [desiredNormRaw]
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat e)
  intro j hj
  rw [decide_eq_true_eq] at hj
  have hjlt : j < Γ.length := hj.1
  have hnz : Γ[j]'hjlt ≠ 0 := by
    have h2 := hj.2
    rw [list_getD_lt Γ j hjlt] at h2
    exact h2
  have hb : (Γ[j]'hjlt == 0) = false := beq_false_of_ne hnz
  simp only [hjlt, ↓reduceDIte]
  rw [normOnlyVarTerms, evalSupTermList_normOnly_getD P θ σ offVar Γ j hjlt, hb]
  rfl

/-- Every compiled symbol in `sub` satisfies `PolySupInterp.rule_dom` for `P`. -/
def SlicePolySup (_fullDefs : List FOPDef) (P : FOPProgram)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) (off : Nat) (sub : List FOPDef) : Prop :=
  ∀ (k : Nat) (hk : k < sub.length) (hlt : off + k < P.numFuncs) (r : FOPRule),
    r ∈ (sub[k]'hk).rules →
    ∀ σ : Nat → Nat,
      evalSupTerm P θ σ r.rhs ≤
        (θ ⟨off + k, hlt⟩).eval fun i => evalSupPat σ (r.lhs.getD i.1 .pnil)

/-- Concatenate adjacent `SlicePolySup` segments. -/
theorem slicePolySup_append (fullDefs : List FOPDef) (P : FOPProgram)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) {a b : List FOPDef} {off : Nat}
    (ha : SlicePolySup fullDefs P θ off a) (hb : SlicePolySup fullDefs P θ (off + a.length) b) :
    SlicePolySup fullDefs P θ off (a ++ b) := by
  intro k hk hlt r hr σ
  by_cases hka : k < a.length
  · rw [List.getElem_append_left hka] at hr
    exact ha k hka hlt r hr σ
  · have hge : a.length ≤ k := Nat.le_of_not_lt hka
    rw [List.getElem_append_right hge] at hr
    have hk2 : k - a.length < b.length := by simp at hk; omega
    have hlt2 : off + a.length + (k - a.length) < P.numFuncs := by omega
    have hfin : (⟨off + a.length + (k - a.length), hlt2⟩ : Fin P.numFuncs) = ⟨off + k, hlt⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [← hfin]
    exact hb (k - a.length) hk2 hlt2 r hr σ

/-- Concatenate 5 adjacent `SlicePolySup` segments with left-associated offset additions. -/
private theorem slicePolySup_append4 (fullDefs : List FOPDef) (P : FOPProgram)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f)) {a b c d e : List FOPDef} {off : Nat}
    (ha : SlicePolySup fullDefs P θ off a)
    (hb : SlicePolySup fullDefs P θ (off + a.length) b)
    (hc : SlicePolySup fullDefs P θ (off + a.length + b.length) c)
    (hd : SlicePolySup fullDefs P θ (off + a.length + b.length + c.length) d)
    (he : SlicePolySup fullDefs P θ (off + a.length + b.length + c.length + d.length) e) :
    SlicePolySup fullDefs P θ off (a ++ b ++ c ++ d ++ e) := by
  have hc' : SlicePolySup fullDefs P θ (off + (a ++ b).length) c := by
    simpa only [List.length_append, ← Nat.add_assoc] using hc
  have hd' : SlicePolySup fullDefs P θ (off + (a ++ b ++ c).length) d := by
    simpa only [List.length_append, ← Nat.add_assoc] using hd
  have he' : SlicePolySup fullDefs P θ (off + (a ++ b ++ c ++ d).length) e := by
    simpa only [List.length_append, ← Nat.add_assoc] using he
  exact slicePolySup_append fullDefs P θ
    (slicePolySup_append fullDefs P θ
      (slicePolySup_append fullDefs P θ (slicePolySup_append fullDefs P θ ha hb) hc') hd') he'

/-- Base symbols `0, 1` (`tailNormDef`, `tailSafeDef`) satisfy `SlicePolySup`. -/
theorem baseFOPDefs_slicePolySup (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    SlicePolySup fullDefs P θ 0 baseFOPDefs := by
  intro k hk hlt r hr σ
  have hcast : ∀ (f : Fin P.numFuncs),
      (θ f).eval (fun i => evalSupPat σ (r.lhs.getD i.1 .pnil)) =
        (fullDefs[f.1]'(hNum ▸ f.2)).theta.eval
          (fun j => if j < (fullDefs[f.1]'(hNum ▸ f.2)).arity then
            evalSupPat σ (r.lhs.getD j .pnil) else 0) := by
    intro f
    have hArf := hAr f
    rw [hθ f]
    have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly),
        (hk12 ▸ p.toSupPoly k₂).eval (fun i => evalSupPat σ (r.lhs.getD i.1 .pnil)) =
          p.eval (fun j => if j < k₂ then evalSupPat σ (r.lhs.getD j .pnil) else 0) := by
      intro k₁ k₂ hk12 p; subst hk12; exact p.eval_toSupPoly k₁ _
    exact hg _ _ hArf _
  rw [hcast]
  have hk2 : k = 0 ∨ k = 1 := by simp [baseFOPDefs] at hk; omega
  rcases hk2 with rfl | rfl
  · have hfd : fullDefs[0]'(by have := hBase.hle; simp [baseFOPDefs] at this; omega) =
        tailNormDef := hBase.heq 0 (by simp [baseFOPDefs])
    simp only [Nat.zero_add] at hlt ⊢
    simp only [hfd, tailNormDef, RawSupPoly.eval, List.getD]
    simp only [baseFOPDefs, List.getElem_cons_zero, tailNormDef, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [evalSupPat, evalSupTerm]
  · have hfd : fullDefs[1]'(by have := hBase.hle; simp [baseFOPDefs] at this; omega) =
        tailSafeDef := hBase.heq 1 (by simp [baseFOPDefs])
    simp only [Nat.zero_add] at hlt ⊢
    simp only [hfd, tailSafeDef, RawSupPoly.eval, List.getD]
    simp only [baseFOPDefs, List.getElem_cons_succ, List.getElem_cons_zero, tailSafeDef,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [evalSupPat, evalSupTerm]

/-- Shared helper for `.cons0` and `.cons1` `SlicePolySup` wrapper rules. -/
private theorem slicePolySup_consStep (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    {Γ : List Nat} {r : Nat} (e parent : TieredWordProg Γ r)
    (hNorm : tieredNormPoly parent = .add (tieredNormPoly e) (.const 1))
    (ctor : FOPTerm → FOPTerm)
    (hCtor : ∀ σ t, evalSupTerm P θ σ (ctor t) = evalSupTerm P θ σ t + 1)
    {ee wrapIdx : Nat} (hee : ee < fullDefs.length) (hwrap : wrapIdx < fullDefs.length)
    (hare : (fullDefs[ee]'hee).arity = Γ.length)
    (hthe : (fullDefs[ee]'hee).theta = desiredNormRaw e)
    (harw : (fullDefs[wrapIdx]'hwrap).arity = Γ.length)
    (hthw : (fullDefs[wrapIdx]'hwrap).theta = desiredNormRaw parent)
    (hRules : (fullDefs[wrapIdx]'hwrap).rules =
      [⟨stdVarPats Γ.length, ctor (.call ee (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))⟩]) :
    SlicePolySup fullDefs P θ wrapIdx [fullDefs[wrapIdx]'hwrap] := by
  intro k hk hlt rule hr σ
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  simp only [List.getElem_cons_zero, hRules, List.mem_singleton] at hr
  subst hr
  dsimp only
  rw [eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ parent harw hthw, hCtor]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [show stdVarTerms Γ.length = shiftVarTerms 0 Γ.length from rfl]
    rw [evalSupTerm_call_shiftVars fullDefs P hNum hAr θ hθ σ hee e hare hthe 0]
    simp only [desiredNormRaw, hNorm, beq_self_eq_true, ↓reduceIte, RawSupPoly.eval, Nat.zero_add]
    omega
  · have hb : (r == 0) = false := beq_false_of_ne hr0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [evalSupTerm_call_normOnly fullDefs P hNum hAr θ hθ σ hee e hr0 hare hthe 0]
    simp only [desiredNormRaw, hNorm, hb, Bool.false_eq_true, ↓reduceIte, RawSupPoly.eval, Nat.zero_add]
    exact le_rfl

/-- Shared helper for `.tail` `SlicePolySup` wrapper rule. -/
private theorem slicePolySup_tailStep (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (hBase : SliceAt fullDefs 0 baseFOPDefs)
    {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    {ee wrapIdx : Nat} (hee : ee < fullDefs.length) (hwrap : wrapIdx < fullDefs.length)
    (hare : (fullDefs[ee]'hee).arity = Γ.length)
    (hthe : (fullDefs[ee]'hee).theta = desiredNormRaw e)
    (harw : (fullDefs[wrapIdx]'hwrap).arity = Γ.length)
    (hthw : (fullDefs[wrapIdx]'hwrap).theta = desiredNormRaw (.tail e))
    (hRules : (fullDefs[wrapIdx]'hwrap).rules =
      [⟨stdVarPats Γ.length,
        .call (if r == 0 then 1 else 0)
          [.call ee (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0)]⟩]) :
    SlicePolySup fullDefs P θ wrapIdx [fullDefs[wrapIdx]'hwrap] := by
  intro k hk hlt rule hr σ
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  simp only [List.getElem_cons_zero, hRules, List.mem_singleton] at hr
  subst hr
  dsimp only
  rw [eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ (.tail e) harw hthw]
  have hTailEval : ∀ (t : FOPTerm),
      evalSupTerm P θ σ (.call (if r == 0 then 1 else 0) [t]) = evalSupTerm P θ σ t := by
    intro t
    have htLt : (if r == 0 then 1 else 0) < fullDefs.length := by
      have := hBase.hle; simp [baseFOPDefs] at this; split_ifs <;> omega
    have htp : (if r == 0 then 1 else 0) < P.numFuncs := hNum.symm ▸ htLt
    have htar : (fullDefs[if r == 0 then 1 else 0]'htLt).arity = 1 := by
      split_ifs
      · simpa [baseFOPDefs, tailSafeDef] using congrArg FOPDef.arity (hBase.heq 1 (by simp [baseFOPDefs]))
      · simpa [baseFOPDefs, tailNormDef] using congrArg FOPDef.arity (hBase.heq 0 (by simp [baseFOPDefs]))
    have httheta : (fullDefs[if r == 0 then 1 else 0]'htLt).theta = .var 0 := by
      split_ifs
      · simpa [baseFOPDefs, tailSafeDef] using congrArg FOPDef.theta (hBase.heq 1 (by simp [baseFOPDefs]))
      · simpa [baseFOPDefs, tailNormDef] using congrArg FOPDef.theta (hBase.heq 0 (by simp [baseFOPDefs]))
    dsimp only [evalSupTerm]
    simp only [htp, ↓reduceDIte, hθ ⟨if r == 0 then 1 else 0, htp⟩]
    have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly) (v : Fin k₁ → Nat),
        (hk12 ▸ p.toSupPoly k₂).eval v =
          p.eval (fun i => if hi : i < k₂ then v ⟨i, hk12 ▸ hi⟩ else 0) := by
      intro k₁ k₂ hk12 p v; subst hk12; exact p.eval_toSupPoly k₁ v
    rw [hg _ _ (hAr ⟨if r == 0 then 1 else 0, htp⟩) _, httheta]
    dsimp only [RawSupPoly.eval]
    rw [htar]
    simp [evalSupTermList, List.getD]
  rw [hTailEval]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [show stdVarTerms Γ.length = shiftVarTerms 0 Γ.length from rfl]
    rw [evalSupTerm_call_shiftVars fullDefs P hNum hAr θ hθ σ hee e hare hthe 0]
    simp [desiredNormRaw, tieredNormPoly]
  · have hb : (r == 0) = false := beq_false_of_ne hr0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [evalSupTerm_call_normOnly fullDefs P hNum hAr θ hθ σ hee e hr0 hare hthe 0]
    simp [desiredNormRaw, tieredNormPoly, hb]

/-- Shared helper for `.cases` auxiliary and wrapper `SlicePolySup` rules. -/
private theorem slicePolySup_casesStep (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    {Γ : List Nat} {r : Nat} (s bN b0 b1 : TieredWordProg Γ r)
    {es eN e0 e1 auxIdx : Nat}
    (heN : eN < fullDefs.length) (harN : (fullDefs[eN]'heN).arity = Γ.length)
    (hthN : (fullDefs[eN]'heN).theta = desiredNormRaw bN)
    (he0 : e0 < fullDefs.length) (har0 : (fullDefs[e0]'he0).arity = Γ.length)
    (hth0 : (fullDefs[e0]'he0).theta = desiredNormRaw b0)
    (he1 : e1 < fullDefs.length) (har1 : (fullDefs[e1]'he1).arity = Γ.length)
    (hth1 : (fullDefs[e1]'he1).theta = desiredNormRaw b1)
    (hAuxLt : auxIdx < fullDefs.length) (hWrapLt : auxIdx + 1 < fullDefs.length)
    (hAuxEq : fullDefs[auxIdx]'hAuxLt =
      ⟨1 + Γ.length,
        [ ⟨.pnil :: shiftVarPats 1 Γ.length, .call eN (shiftVarTerms 1 Γ.length)⟩,
          ⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length, .call e0 (shiftVarTerms 1 Γ.length)⟩,
          ⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length, .call e1 (shiftVarTerms 1 Γ.length)⟩ ],
        ctxIsSafe ((if r == 0 then 0 else 1) :: Γ), true,
        normIdxsOfCtx ((if r == 0 then 0 else 1) :: Γ),
        (desiredNormRaw (.cases s bN b0 b1)).subst fun k => .var (k + 1)⟩)
    (hWrapEq : fullDefs[auxIdx + 1]'hWrapLt =
      ⟨Γ.length,
        [⟨stdVarPats Γ.length, .call auxIdx
          (.call es (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0) ::
            (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0))⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ, desiredNormRaw (.cases s bN b0 b1)⟩) :
    SlicePolySup fullDefs P θ auxIdx [fullDefs[auxIdx]'hAuxLt, fullDefs[auxIdx + 1]'hWrapLt] := by
  intro k hk hlt rule hr σ
  have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hk2 with rfl | rfl
  · simp only [Nat.add_zero] at hlt ⊢
    rw [hθ ⟨auxIdx, hlt⟩]
    have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly),
        (hk12 ▸ p.toSupPoly k₂).eval (fun j => evalSupPat σ (rule.lhs.getD j.1 .pnil)) =
          p.eval (fun j => if j < k₂ then evalSupPat σ (rule.lhs.getD j .pnil) else 0) := by
      intro k₁ k₂ hk12 p; subst hk12; exact p.eval_toSupPoly k₁ _
    rw [hg _ _ (hAr ⟨auxIdx, hlt⟩) _, hAuxEq]
    dsimp only []
    have hrhs : ∀ (br : TieredWordProg Γ r) (eb : Nat) (heb : eb < fullDefs.length)
        (harb : (fullDefs[eb]'heb).arity = Γ.length)
        (hthb : (fullDefs[eb]'heb).theta = desiredNormRaw br)
        (hleBranch : (desiredNormRaw br).eval (fun j => σ (j + 1)) ≤
          (desiredNormRaw (.cases s bN b0 b1)).eval (fun j => σ (j + 1))),
        evalSupTerm P θ σ (.call eb (shiftVarTerms 1 Γ.length)) ≤
          ((desiredNormRaw (.cases s bN b0 b1)).subst fun k => .var (k + 1)).eval
            (fun j => if j < 1 + Γ.length then evalSupPat σ (rule.lhs.getD j .pnil) else 0) := by
      intro br eb heb harb hthb hleBr
      rw [evalSupTerm_call_shiftVars fullDefs P hNum hAr θ hθ σ heb br harb hthb 1]
      have hLHS_congr : ((desiredNormRaw (.cases s bN b0 b1)).subst fun k => .var (k + 1)).eval
            (fun j => if j < 1 + Γ.length then evalSupPat σ (rule.lhs.getD j .pnil) else 0) =
          (desiredNormRaw (.cases s bN b0 b1)).eval (fun j => σ (j + 1)) := by
        rw [RawSupPoly.eval_subst]
        apply RawSupPoly.eval_congr _ (desiredNormRaw_varsSat (.cases s bN b0 b1))
        intro j hj
        have hjlt : j < Γ.length := decide_eq_true_eq.mp hj
        simp only [RawSupPoly.eval, show j + 1 < 1 + Γ.length by omega, ↓reduceIte]
        simp only [List.getElem_cons_zero, hAuxEq, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          simpa [List.getD, Nat.add_comm] using evalSupPat_shiftVarPats_getD σ 1 Γ.length j hjlt
      rw [hLHS_congr]
      refine le_trans (RawSupPoly.eval_mono (fun j => by split_ifs <;> simp [Nat.add_comm]) _) hleBr
    simp only [List.getElem_cons_zero, hAuxEq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine hrhs bN eN heN harN hthN ?_
      dsimp only [desiredNormRaw, tieredNormPoly]
      split_ifs <;> simp only [RawSupPoly.eval] <;> omega
    · refine hrhs b0 e0 he0 har0 hth0 ?_
      dsimp only [desiredNormRaw, tieredNormPoly]
      split_ifs <;> simp only [RawSupPoly.eval] <;> omega
    · refine hrhs b1 e1 he1 har1 hth1 ?_
      dsimp only [desiredNormRaw, tieredNormPoly]
      split_ifs <;> simp only [RawSupPoly.eval] <;> omega
  · have harw : (fullDefs[auxIdx + 1]'hWrapLt).arity = Γ.length := congrArg FOPDef.arity hWrapEq
    have hthw : (fullDefs[auxIdx + 1]'hWrapLt).theta = desiredNormRaw (.cases s bN b0 b1) :=
      congrArg FOPDef.theta hWrapEq
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, hWrapEq, List.mem_singleton] at hr
    subst hr
    dsimp only
    rw [eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ (.cases s bN b0 b1) harw hthw]
    have hAuxP : auxIdx < P.numFuncs := hNum.symm ▸ hAuxLt
    dsimp only [evalSupTerm]
    simp only [hAuxP, ↓reduceDIte, hθ ⟨auxIdx, hAuxP⟩]
    have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly) (v : Nat → Nat),
        (hk12 ▸ p.toSupPoly k₂).eval (fun i => v i.1) =
          p.eval (fun i => if i < k₂ then v i else 0) := by
      intro k₁ k₂ hk12 p v; subst hk12; exact p.eval_toSupPoly k₁ _
    have harAux : (fullDefs[auxIdx]'hAuxLt).arity = 1 + Γ.length := congrArg FOPDef.arity hAuxEq
    have hthAux : (fullDefs[auxIdx]'hAuxLt).theta =
        (desiredNormRaw (.cases s bN b0 b1)).subst fun k => .var (k + 1) :=
      congrArg FOPDef.theta hAuxEq
    let argL : List FOPTerm :=
      .call es (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0) ::
        (if r == 0 then stdVarTerms Γ.length else normOnlyVarTerms Γ 0)
    rw [hg _ _ (hAr ⟨auxIdx, hAuxP⟩) _ (fun i => (evalSupTermList P θ σ argL).getD i 0),
      harAux, hthAux]
    rw [RawSupPoly.eval_subst]
    by_cases hr0 : r = 0
    · subst hr0
      apply le_of_eq
      apply RawSupPoly.eval_congr _ (desiredNormRaw_varsSat (.cases s bN b0 b1))
      intro j hj
      have hjlt : j < Γ.length := decide_eq_true_eq.mp hj
      simp only [RawSupPoly.eval, show j + 1 < 1 + Γ.length by omega, ↓reduceIte, hjlt]
      simp only [argL, evalSupTermList, List.getD_cons_succ, beq_self_eq_true, ↓reduceIte]
      simpa [stdVarTerms] using evalSupTermList_shiftVarTerms_getD P θ σ 0 Γ.length j hjlt
    · have hb : (r == 0) = false := beq_false_of_ne hr0
      dsimp only [desiredNormRaw]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      apply le_of_eq
      apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat (.cases s bN b0 b1))
      intro j hj
      rw [decide_eq_true_eq] at hj
      have hjlt : j < Γ.length := hj.1
      have hnz : Γ[j]'hjlt ≠ 0 := by
        have h2 := hj.2
        rw [list_getD_lt Γ j hjlt] at h2
        exact h2
      have hjb : (Γ[j]'hjlt == 0) = false := beq_false_of_ne hnz
      simp only [RawSupPoly.eval, show j + 1 < 1 + Γ.length by omega, ↓reduceIte, hjlt]
      simp only [argL, evalSupTermList, List.getD_cons_succ, hb, Bool.false_eq_true, ↓reduceIte]
      rw [normOnlyVarTerms, evalSupTermList_normOnly_getD P θ σ 0 Γ j hjlt, hjb]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

/-- Shared helper for `.lift` `SlicePolySup` wrapper rule. -/
private theorem slicePolySup_liftStep (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (t : Nat) {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r)
    {ee wrapIdx : Nat} (hee : ee < fullDefs.length) (hwrap : wrapIdx < fullDefs.length)
    (hare : (fullDefs[ee]'hee).arity = Γ.length)
    (hthe : (fullDefs[ee]'hee).theta = desiredNormRaw e)
    (harw : (fullDefs[wrapIdx]'hwrap).arity = (t :: Γ).length)
    (hthw : (fullDefs[wrapIdx]'hwrap).theta = desiredNormRaw (.lift t e))
    (hRules : (fullDefs[wrapIdx]'hwrap).rules =
      [⟨stdVarPats (1 + Γ.length),
        .call ee (if r == 0 then shiftVarTerms 1 Γ.length else normOnlyVarTerms Γ 1)⟩]) :
    SlicePolySup fullDefs P θ wrapIdx [fullDefs[wrapIdx]'hwrap] := by
  intro k hk hlt rule hr σ
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  simp only [List.getElem_cons_zero, hRules, List.mem_singleton] at hr
  subst hr
  dsimp only
  have hlen1 : 1 + Γ.length = (t :: Γ).length := by simp [Nat.add_comm]
  rw [hlen1, eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ (.lift t e) harw hthw]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalSupTerm_call_shiftVars fullDefs P hNum hAr θ hθ σ hee e hare hthe 1]
    dsimp only [desiredNormRaw, tieredNormPoly]
    simp only [beq_self_eq_true, ↓reduceIte, RawSupPoly.eval]
    have hsafeLift : (safeMaxRaw Γ).eval (fun j => if j < Γ.length then σ (1 + j) else 0) ≤
        (safeMaxRaw (t :: Γ)).eval (fun j => if j < (t :: Γ).length then σ j else 0) := by
      apply safeMaxRaw_eval_le
      intro i hi
      have hi1 : i.1 + 1 < (t :: Γ).length := by simp
      let tg := t :: Γ
      let idx : Fin tg.length := ⟨i.1 + 1, hi1⟩
      have hgi1 : tg[idx] = 0 := by simpa [tg, idx, Fin.getElem_fin] using hi
      have hle := le_safeMaxRaw_eval tg (fun j => if j < tg.length then σ j else 0) idx hgi1
      simp only [tg, idx, i.isLt, hi1, ↓reduceIte] at hle ⊢
      simpa [Nat.add_comm] using hle
    have hnormEq : (tieredNormPoly e).eval (fun j => if j < Γ.length then σ (1 + j) else 0) =
        ((tieredNormPoly e).subst fun j => .var (j + 1)).eval
          (fun j => if j < (t :: Γ).length then σ j else 0) := by
      rw [RawSupPoly.eval_subst]
      apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat e)
      intro j hj
      rw [decide_eq_true_eq] at hj
      have hjlt : j < Γ.length := hj.1
      simp [RawSupPoly.eval, hjlt, Nat.add_comm]
    rw [hnormEq]
    exact Nat.add_le_add_right hsafeLift _
  · have hb : (r == 0) = false := beq_false_of_ne hr0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [evalSupTerm_call_normOnly fullDefs P hNum hAr θ hθ σ hee e hr0 hare hthe 1]
    dsimp only [desiredNormRaw, tieredNormPoly]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [RawSupPoly.eval_subst]
    apply le_of_eq
    apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat e)
    intro j hj
    rw [decide_eq_true_eq] at hj
    have hjlt : j < Γ.length := hj.1
    simp [RawSupPoly.eval, hjlt, Nat.add_comm]

/-- Shared helper for `.wordRec` auxiliary and wrapper `SlicePolySup` rules. -/
private theorem slicePolySup_wordRecStep (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    {Γ : List Nat} (j r0 : Nat) (hr : r0 ≤ j) (hj0 : j = 0) (hr00 : r0 = 0)
    (drv : TieredWordProg Γ (j + 1)) (base : TieredWordProg Γ r0)
    (s0 s1 : TieredWordProg (r0 :: (j + 1) :: Γ) r0)
    {ed eb e0 e1 recIdx : Nat}
    (hed : ed < fullDefs.length) (hard : (fullDefs[ed]'hed).arity = Γ.length)
    (hthd : (fullDefs[ed]'hed).theta = desiredNormRaw drv)
    (heb : eb < fullDefs.length) (harb : (fullDefs[eb]'heb).arity = Γ.length)
    (hthb : (fullDefs[eb]'heb).theta = desiredNormRaw base)
    (he0 : e0 < fullDefs.length) (har0 : (fullDefs[e0]'he0).arity = (r0 :: (j + 1) :: Γ).length)
    (hth0 : (fullDefs[e0]'he0).theta = desiredNormRaw s0)
    (he1 : e1 < fullDefs.length) (har1 : (fullDefs[e1]'he1).arity = (r0 :: (j + 1) :: Γ).length)
    (hth1 : (fullDefs[e1]'he1).theta = desiredNormRaw s1)
    (hRecLt : recIdx < fullDefs.length) (hWrapLt : recIdx + 1 < fullDefs.length)
    (hRecEq : fullDefs[recIdx]'hRecLt =
      ⟨1 + Γ.length,
        [ ⟨.pnil :: shiftVarPats 1 Γ.length, .call eb (shiftVarTerms 1 Γ.length)⟩,
          ⟨.pcons0 (.pvar 0) :: shiftVarPats 1 Γ.length,
            .call e0 (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 :: shiftVarTerms 1 Γ.length)⟩,
          ⟨.pcons1 (.pvar 0) :: shiftVarPats 1 Γ.length,
            .call e1 (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) :: .var 0 :: shiftVarTerms 1 Γ.length)⟩ ],
        ctxIsSafe (1 :: Γ), true, normIdxsOfCtx (1 :: Γ),
        .add ((safeMaxRaw Γ).subst fun k => .var (k + 1))
          (.add ((tieredNormPoly base).subst fun k => .var (k + 1))
            (.mul (.var 0)
              (.sup ((tieredNormPoly s0).subst fun m =>
                  match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1))
                ((tieredNormPoly s1).subst fun m =>
                  match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)))))⟩)
    (hWrapEq : fullDefs[recIdx + 1]'hWrapLt =
      ⟨Γ.length,
        [⟨stdVarPats Γ.length,
          .call recIdx (.call ed (normOnlyVarTerms Γ 0) :: stdVarTerms Γ.length)⟩],
        ctxIsSafe Γ, true, normIdxsOfCtx Γ,
        desiredNormRaw (.wordRec j r0 hr drv base s0 s1)⟩) :
    SlicePolySup fullDefs P θ recIdx [fullDefs[recIdx]'hRecLt, fullDefs[recIdx + 1]'hWrapLt] := by
  let shiftSafe : RawSupPoly := (safeMaxRaw Γ).subst fun k => .var (k + 1)
  let nbShift : RawSupPoly := (tieredNormPoly base).subst fun k => .var (k + 1)
  let ns0Aux : RawSupPoly := (tieredNormPoly s0).subst fun m =>
    match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)
  let ns1Aux : RawSupPoly := (tieredNormPoly s1).subst fun m =>
    match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)
  let θRec : RawSupPoly := .add shiftSafe (.add nbShift (.mul (.var 0) (.sup ns0Aux ns1Aux)))
  have hθRecVars : θRec.varsSat (fun i => decide (i < 1 + Γ.length)) = true := by
    have hs1' : shiftSafe.varsSat (fun i => decide (i < 1 + Γ.length)) = true := by
      apply RawSupPoly.varsSat_subst (fun k => decide (k < Γ.length ∧ Γ.getD k 0 = 0))
      · intro c hc; simp [RawSupPoly.varsSat, decide_eq_true_eq] at hc ⊢; omega
      · exact safeMaxRaw_varsSat Γ
    have hs2' : nbShift.varsSat (fun i => decide (i < 1 + Γ.length)) = true := by
      apply RawSupPoly.varsSat_subst (fun k => decide (k < Γ.length ∧ Γ.getD k 0 ≠ 0))
      · intro c hc; simp [RawSupPoly.varsSat, decide_eq_true_eq] at hc ⊢; omega
      · exact tieredNormPoly_varsSat base
    have hns : ∀ (s : TieredWordProg (r0 :: (j + 1) :: Γ) r0),
        ((tieredNormPoly s).subst fun m => match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)).varsSat
          (fun i => decide (i < 1 + Γ.length)) = true := by
      intro s
      apply RawSupPoly.varsSat_subst
        (fun m => decide (m < (r0 :: (j + 1) :: Γ).length ∧ (r0 :: (j + 1) :: Γ).getD m 0 ≠ 0))
      · intro m hm
        rcases m with _ | _ | c
        · rfl
        · simp [RawSupPoly.varsSat]
        · simp [RawSupPoly.varsSat, decide_eq_true_eq] at hm ⊢; omega
      · exact tieredNormPoly_varsSat s
    simp [θRec, RawSupPoly.varsSat, hs1', hs2']
    exact ⟨hns s0, hns s1⟩
  have hEvalθRec : ∀ (v0 : Nat) (env : Nat → Nat),
      θRec.eval (fun i => if i = 0 then v0 else env (i - 1)) =
        (safeMaxRaw Γ).eval env +
          ((tieredNormPoly base).eval env +
            v0 * max (ns0Aux.eval (fun i => if i = 0 then v0 else env (i - 1)))
                     (ns1Aux.eval (fun i => if i = 0 then v0 else env (i - 1)))) := by
    intro v0 env
    simp [θRec, RawSupPoly.eval, shiftSafe, nbShift, RawSupPoly.eval_subst]
  have hnsAux_mono : ∀ (v0 v0' : Nat), v0 ≤ v0' →
      ∀ (s : TieredWordProg (r0 :: (j + 1) :: Γ) r0) (env : Nat → Nat),
      ((tieredNormPoly s).subst fun m => match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)).eval
        (fun i => if i = 0 then v0 else env (i - 1)) ≤
      ((tieredNormPoly s).subst fun m => match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)).eval
        (fun i => if i = 0 then v0' else env (i - 1)) := by
    intro v0 v0' hle s env
    apply RawSupPoly.eval_mono
    intro i
    split_ifs
    · exact hle
    · exact Nat.le_refl _
  have hCallRec : ∀ (σ : Nat → Nat) (t0 : FOPTerm) (offV : Nat),
      evalSupTerm P θ σ (.call recIdx (t0 :: shiftVarTerms offV Γ.length)) =
        θRec.eval (fun i => if i = 0 then evalSupTerm P θ σ t0 else σ (offV + (i - 1))) := by
    intro σ t0 offV
    have hrecP : recIdx < P.numFuncs := hNum.symm ▸ hRecLt
    dsimp only [evalSupTerm]
    simp only [hrecP, ↓reduceDIte, hθ ⟨recIdx, hrecP⟩]
    have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly) (v : Nat → Nat),
        (hk12 ▸ p.toSupPoly k₂).eval (fun i => v i.1) =
          p.eval (fun i => if i < k₂ then v i else 0) := by
      intro k₁ k₂ hk12 p v; subst hk12; exact p.eval_toSupPoly k₁ _
    have harRec : (fullDefs[recIdx]'hRecLt).arity = 1 + Γ.length := congrArg FOPDef.arity hRecEq
    have hthRec : (fullDefs[recIdx]'hRecLt).theta = θRec := congrArg FOPDef.theta hRecEq
    rw [hg _ _ (hAr ⟨recIdx, hrecP⟩) _
      (fun i => (evalSupTermList P θ σ (t0 :: shiftVarTerms offV Γ.length)).getD i 0),
      harRec, hthRec]
    apply RawSupPoly.eval_congr _ hθRecVars
    intro i hi
    have hilt : i < 1 + Γ.length := decide_eq_true_eq.mp hi
    simp only [hilt, ↓reduceIte]
    cases i with
    | zero => rfl
    | succ c =>
        simp only [evalSupTermList, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
          show c + 1 ≠ 0 from Nat.succ_ne_zero c, ↓reduceIte]
        exact evalSupTermList_shiftVarTerms_getD P θ σ offV Γ.length c (by omega)
  intro k hk hlt rule hr2 σ
  have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hk2 with rfl | rfl
  · simp only [Nat.add_zero] at hlt ⊢
    rw [hθ ⟨recIdx, hlt⟩]
    have hg : ∀ (k₁ k₂ : Nat) (hk12 : k₁ = k₂) (p : RawSupPoly),
        (hk12 ▸ p.toSupPoly k₂).eval (fun i => evalSupPat σ (rule.lhs.getD i.1 .pnil)) =
          p.eval (fun i => if i < k₂ then evalSupPat σ (rule.lhs.getD i .pnil) else 0) := by
      intro k₁ k₂ hk12 p; subst hk12; exact p.eval_toSupPoly k₁ _
    rw [hg _ _ (hAr ⟨recIdx, hlt⟩) _, hRecEq]
    dsimp only []
    have hStepCase : ∀ (p0 : FOPPat) (hp0 : evalSupPat σ p0 = σ 0 + 1)
        (s : TieredWordProg (r0 :: (j + 1) :: Γ) r0) (es : Nat) (hes : es < fullDefs.length)
        (hars : (fullDefs[es]'hes).arity = (r0 :: (j + 1) :: Γ).length)
        (hths : (fullDefs[es]'hes).theta = desiredNormRaw s)
        (hauxLe : ((tieredNormPoly s).subst fun m =>
              match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)).eval
            (fun i => if i = 0 then σ 0 else σ i) ≤
          max (ns0Aux.eval (fun i => if i = 0 then σ 0 else σ i))
              (ns1Aux.eval (fun i => if i = 0 then σ 0 else σ i))),
        evalSupTerm P θ σ
            (.call es (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
              .var 0 :: shiftVarTerms 1 Γ.length)) ≤
          θRec.eval (fun i => if i < 1 + Γ.length then
            evalSupPat σ ((p0 :: shiftVarPats 1 Γ.length).getD i .pnil) else 0) := by
      intro p0 hp0 s es hes hars hths hauxLe
      rw [evalSupTerm_call_compiled fullDefs P hNum hAr θ hθ σ hes s hars hths _ (by simp)]
      have hb0 : (r0 == 0) = true := beq_iff_eq.mpr hr00
      dsimp only [desiredNormRaw]
      simp only [hb0, ↓reduceIte, RawSupPoly.eval]
      let envShift : Nat → Nat := fun c => σ (c + 1)
      let recVal := θRec.eval (fun i => if i = 0 then σ 0 else envShift (i - 1))
      have hCallEq : evalSupTerm P θ σ (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length)) = recVal := by
        simpa [recVal, envShift, evalSupTerm, Nat.add_comm] using hCallRec σ (.var 0) 1
      have hSLeRec : (safeMaxRaw Γ).eval envShift ≤ recVal := by
        simp only [recVal, θRec, shiftSafe, RawSupPoly.eval, RawSupPoly.eval_subst]
        exact Nat.le_add_right _ _
      have hsafeBound : (safeMaxRaw (r0 :: (j + 1) :: Γ)).eval (fun i =>
            if hi : i < (r0 :: (j + 1) :: Γ).length then
              (evalSupTermList P θ σ (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
                .var 0 :: shiftVarTerms 1 Γ.length)).getD i 0
            else 0) ≤ recVal := by
        apply safeMaxRaw_eval_le
        intro i hi
        rcases i with ⟨idx, hidx⟩
        cases idx with
        | zero =>
            simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, evalSupTermList,
              List.getD_cons_zero]
            rw [hCallEq]
        | succ idx' =>
            cases idx' with
            | zero =>
                simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at hi
                omega
            | succ c =>
                have hclt : c < Γ.length := by simp at hidx; omega
                have hgc : Γ[c]'hclt = 0 := by simpa using hi
                have hval : (evalSupTermList P θ σ
                    (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
                      .var 0 :: shiftVarTerms 1 Γ.length)).getD (c + 2) 0 =
                    envShift c := by
                  simp only [evalSupTermList, List.getD_cons_succ]
                  simpa [envShift, Nat.add_comm] using
                    evalSupTermList_shiftVarTerms_getD P θ σ 1 Γ.length c hclt
                simp only [hidx, ↓reduceDIte, hval]
                exact le_trans (le_safeMaxRaw_eval Γ envShift ⟨c, hclt⟩ hgc) hSLeRec
      have hstepBound : (tieredNormPoly s).eval (fun i =>
            if hi : i < (r0 :: (j + 1) :: Γ).length then
              (evalSupTermList P θ σ (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
                .var 0 :: shiftVarTerms 1 Γ.length)).getD i 0
            else 0) =
          ((tieredNormPoly s).subst fun m =>
              match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)).eval
            (fun i => if i = 0 then σ 0 else σ i) := by
        rw [RawSupPoly.eval_subst]
        apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat s)
        intro m hm
        rw [decide_eq_true_eq] at hm
        rcases m with _ | _ | c
        · simp only [list_getD_lt _ _ hm.1, List.getElem_cons_zero] at hm
          exact absurd hr00 hm.2
        · simp [RawSupPoly.eval, evalSupTermList, evalSupTerm, List.getD]
        · have hclt : c < Γ.length := by simp at hm; omega
          have hval : (evalSupTermList P θ σ
              (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
                .var 0 :: shiftVarTerms 1 Γ.length)).getD (c + 2) 0 =
              σ (c + 1) := by
            simp only [evalSupTermList, List.getD_cons_succ]
            simpa [Nat.add_comm] using evalSupTermList_shiftVarTerms_getD P θ σ 1 Γ.length c hclt
          have hmlt : c + 2 < (r0 :: (j + 1) :: Γ).length := hm.1
          simp only [RawSupPoly.eval, hmlt, ↓reduceDIte, hval,
            show c + 1 ≠ 0 from Nat.succ_ne_zero c, ↓reduceIte]
      have hLhsEq : θRec.eval (fun i => if i < 1 + Γ.length then
            evalSupPat σ ((p0 :: shiftVarPats 1 Γ.length).getD i .pnil) else 0) =
          θRec.eval (fun i => if i = 0 then σ 0 + 1 else envShift (i - 1)) := by
        apply RawSupPoly.eval_congr _ hθRecVars
        intro i hi
        have hilt : i < 1 + Γ.length := decide_eq_true_eq.mp hi
        simp only [hilt, ↓reduceIte]
        cases i with
        | zero => simpa [List.getD] using hp0
        | succ c =>
            simp only [List.getD_cons_succ, envShift, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
              show c + 1 ≠ 0 from Nat.succ_ne_zero c, ↓reduceIte]
            simpa [Nat.add_comm] using evalSupPat_shiftVarPats_getD σ 1 Γ.length c (by omega)
      rw [hLhsEq]
      have hRecValExpand := hEvalθRec (σ 0) envShift
      have hLhsExpand := hEvalθRec (σ 0 + 1) envShift
      let M := max (ns0Aux.eval fun i => if i = 0 then σ 0 else envShift (i - 1))
                   (ns1Aux.eval fun i => if i = 0 then σ 0 else envShift (i - 1))
      let M' := max (ns0Aux.eval fun i => if i = 0 then σ 0 + 1 else envShift (i - 1))
                    (ns1Aux.eval fun i => if i = 0 then σ 0 + 1 else envShift (i - 1))
      have hMLe : M ≤ M' := max_le_max
        (hnsAux_mono (σ 0) (σ 0 + 1) (Nat.le_succ _) s0 envShift)
        (hnsAux_mono (σ 0) (σ 0 + 1) (Nat.le_succ _) s1 envShift)
      have hEnvShiftEq : (fun i => if i = 0 then σ 0 else envShift (i - 1)) =
          (fun i => if i = 0 then σ 0 else σ i) := by
        funext i; cases i <;> simp [envShift]
      calc
        _ ≤ recVal +
              ((tieredNormPoly s).eval fun i =>
                if hi : i < (r0 :: (j + 1) :: Γ).length then
                  (evalSupTermList P θ σ (.call recIdx (.var 0 :: shiftVarTerms 1 Γ.length) ::
                    .var 0 :: shiftVarTerms 1 Γ.length)).getD i 0
                else 0) := Nat.add_le_add_right hsafeBound _
        _ ≤ recVal + M := by
            rw [hstepBound, ← hEnvShiftEq]
            rw [← hEnvShiftEq] at hauxLe
            exact Nat.add_le_add_left hauxLe recVal
        _ = (safeMaxRaw Γ).eval envShift + ((tieredNormPoly base).eval envShift + (σ 0 * M + M)) := by
            dsimp only [recVal]
            rw [hRecValExpand]; simp only [M, Nat.add_assoc]
        _ ≤ (safeMaxRaw Γ).eval envShift + ((tieredNormPoly base).eval envShift + (σ 0 * M' + M')) := by
            exact Nat.add_le_add_left
              (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ hMLe) hMLe) _) _
        _ = (safeMaxRaw Γ).eval envShift + ((tieredNormPoly base).eval envShift + (σ 0 + 1) * M') := by
            rw [Nat.add_mul, Nat.one_mul]
        _ = θRec.eval (fun i => if i = 0 then σ 0 + 1 else envShift (i - 1)) := hLhsExpand.symm
    simp only [List.getElem_cons_zero, hRecEq, List.mem_cons, List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl | rfl
    · rw [evalSupTerm_call_shiftVars fullDefs P hNum hAr θ hθ σ heb base harb hthb 1]
      have hLhsNil : θRec.eval (fun i => if i < 1 + Γ.length then
            evalSupPat σ ((.pnil :: shiftVarPats 1 Γ.length).getD i .pnil) else 0) =
          θRec.eval (fun i => if i = 0 then 0 else σ i) := by
        apply RawSupPoly.eval_congr _ hθRecVars
        intro i hi
        have hilt : i < 1 + Γ.length := decide_eq_true_eq.mp hi
        simp only [hilt, ↓reduceIte]
        cases i with
        | zero => rfl
        | succ c =>
            simp only [List.getD_cons_succ, show c + 1 ≠ 0 from Nat.succ_ne_zero c, ↓reduceIte]
            simpa [Nat.add_comm] using evalSupPat_shiftVarPats_getD σ 1 Γ.length c (by omega)
      rw [hLhsNil]
      have hEvalNil := hEvalθRec 0 (fun c => σ (c + 1))
      have hEnvNil : (fun i => if i = 0 then 0 else σ (i - 1 + 1)) = (fun i => if i = 0 then 0 else σ i) := by
        funext i; cases i <;> simp
      have hbVars : (desiredNormRaw base).eval (fun c => if c < Γ.length then σ (1 + c) else 0) =
          (safeMaxRaw Γ).eval (fun c => σ (c + 1)) + (tieredNormPoly base).eval (fun c => σ (c + 1)) := by
        have hb0 : (r0 == 0) = true := beq_iff_eq.mpr hr00
        dsimp only [desiredNormRaw]
        simp only [hb0, ↓reduceIte, RawSupPoly.eval]
        have hc1 : (safeMaxRaw Γ).eval (fun c => if c < Γ.length then σ (1 + c) else 0) =
            (safeMaxRaw Γ).eval (fun c => σ (c + 1)) := by
          apply RawSupPoly.eval_congr _ (safeMaxRaw_varsSat Γ)
          intro c hc; simp only [(decide_eq_true_eq.mp hc).1, ↓reduceIte, Nat.add_comm]
        have hc2 : (tieredNormPoly base).eval (fun c => if c < Γ.length then σ (1 + c) else 0) =
            (tieredNormPoly base).eval (fun c => σ (c + 1)) := by
          apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat base)
          intro c hc; simp only [(decide_eq_true_eq.mp hc).1, ↓reduceIte, Nat.add_comm]
        rw [hc1, hc2]
      rw [hbVars]
      simpa [hEnvNil] using Nat.le_of_eq hEvalNil.symm
    · exact hStepCase (.pcons0 (.pvar 0)) rfl s0 e0 he0 har0 hth0 (Nat.le_max_left _ _)
    · exact hStepCase (.pcons1 (.pvar 0)) rfl s1 e1 he1 har1 hth1 (Nat.le_max_right _ _)
  · have harw : (fullDefs[recIdx + 1]'hWrapLt).arity = Γ.length := congrArg FOPDef.arity hWrapEq
    have hthw : (fullDefs[recIdx + 1]'hWrapLt).theta =
        desiredNormRaw (.wordRec j r0 hr drv base s0 s1) := congrArg FOPDef.theta hWrapEq
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, hWrapEq, List.mem_singleton] at hr2
    subst hr2
    dsimp only
    rw [eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ (.wordRec j r0 hr drv base s0 s1) harw hthw]
    rw [show stdVarTerms Γ.length = shiftVarTerms 0 Γ.length from rfl]
    rw [hCallRec σ (.call ed (normOnlyVarTerms Γ 0)) 0]
    have hj1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    rw [evalSupTerm_call_normOnly fullDefs P hNum hAr θ hθ σ hed drv hj1 hard hthd 0]
    simp only [Nat.zero_add]
    let env0 : Nat → Nat := fun c => if c < Γ.length then σ c else 0
    have hEvalW := hEvalθRec ((tieredNormPoly drv).eval env0) env0
    have hnsAuxEq : ∀ (s : TieredWordProg (r0 :: (j + 1) :: Γ) r0),
        ((tieredNormPoly s).subst fun m =>
            match m with | 0 => .const 0 | 1 => tieredNormPoly drv | k + 2 => .var k).eval env0 =
          ((tieredNormPoly s).subst fun m =>
            match m with | 0 => .const 0 | 1 => .var 0 | k + 2 => .var (k + 1)).eval
              (fun i => if i = 0 then (tieredNormPoly drv).eval env0 else env0 (i - 1)) := by
      intro s
      rw [RawSupPoly.eval_subst, RawSupPoly.eval_subst]
      apply RawSupPoly.eval_congr _ (tieredNormPoly_varsSat s)
      intro m _
      rcases m with _ | _ | c <;> simp [RawSupPoly.eval]
    have hWrapLhs : (desiredNormRaw (.wordRec j r0 hr drv base s0 s1)).eval env0 =
        (safeMaxRaw Γ).eval env0 +
          ((tieredNormPoly base).eval env0 +
            (tieredNormPoly drv).eval env0 *
              max (ns0Aux.eval (fun i => if i = 0 then (tieredNormPoly drv).eval env0 else env0 (i - 1)))
                  (ns1Aux.eval (fun i => if i = 0 then (tieredNormPoly drv).eval env0 else env0 (i - 1)))) := by
      have hb0 : (r0 == 0) = true := beq_iff_eq.mpr hr00
      dsimp only [desiredNormRaw, tieredNormPoly]
      simp only [hb0, ↓reduceIte, RawSupPoly.eval]
      rw [hnsAuxEq s0, hnsAuxEq s1]
    have hθRecCongr : θRec.eval (fun i => if i = 0 then (tieredNormPoly drv).eval env0 else σ (i - 1)) =
        θRec.eval (fun i => if i = 0 then (tieredNormPoly drv).eval env0 else env0 (i - 1)) := by
      apply RawSupPoly.eval_congr _ hθRecVars
      intro i hi
      have hilt : i < 1 + Γ.length := decide_eq_true_eq.mp hi
      cases i with
      | zero => rfl
      | succ c =>
          have hclt : c < Γ.length := by omega
          simp [env0, hclt]
    dsimp only [env0] at hWrapLhs hEvalW hθRecCongr ⊢
    rw [hWrapLhs, hθRecCongr, hEvalW]

/-- `desiredNormRaw` matches `compileTieredDefs e off` across all 9 constructors. -/
theorem compileTieredDefs_slicePolySup (fullDefs : List FOPDef) (P : FOPProgram)
    (hNum : P.numFuncs = fullDefs.length)
    (hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f))
    (hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity)
    (hBase : SliceAt fullDefs 0 baseFOPDefs) :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r) (off : Nat),
      e.maxTier ≤ 1 →
      SliceAt fullDefs off (compileTieredDefs e off).1 →
      SlicePolySup fullDefs P θ off (compileTieredDefs e off).1
  | Γ, r, .nil _ _, off, _, _ => by
      intro k hk hlt rule hr σ
      have hk0 : k = 0 := by simp [compileTieredDefs] at hk; omega
      subst hk0
      simp only [compileTieredDefs, List.getElem_cons_zero, List.mem_singleton] at hr
      subst hr
      simp [evalSupTerm]
  | Γ, r, .var i _ hr, off, hmax, hSlice => by
      intro k hk hlt rule hr2 σ
      have hk0 : k = 0 := by simp [compileTieredDefs] at hk; omega
      subst hk0
      simp only [compileTieredDefs, List.getElem_cons_zero, List.mem_singleton] at hr2
      subst hr2
      have hfd := (sliceAt_single hSlice).2
      have har : (fullDefs[off + 0]'(hNum ▸ hlt)).arity = Γ.length := by simpa using congrArg FOPDef.arity hfd
      have hth : (fullDefs[off + 0]'(hNum ▸ hlt)).theta = desiredNormRaw (.var i r hr) := by
        simpa using congrArg FOPDef.theta hfd
      rw [eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ (.var i r hr) har hth]
      dsimp only [evalSupTerm, desiredNormRaw, tieredNormPoly]
      split_ifs with hr0 hgi1 hgi2
      · have hgi0 : Γ[i] = 0 := beq_iff_eq.mp hgi1
        have hle := le_safeMaxRaw_eval Γ (fun j => if j < Γ.length then σ j else 0) i hgi0
        simp only [i.isLt] at hle
        exact le_trans hle (Nat.le_add_right _ _)
      · simp [RawSupPoly.eval, i.isLt]
      · have hr1 : r ≠ 0 := fun h => hr0 (beq_iff_eq.mpr h)
        have hle1 : r ≤ 1 := maxTier_le_one_tier (.var i r hr) hmax
        have hgi0 : Γ[i] = 0 := beq_iff_eq.mp hgi2
        omega
      · simp [RawSupPoly.eval, i.isLt]
  | Γ, r, .cons0 e, off, hmax, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, hwrap, hwrapEq⟩
      refine slicePolySup_append fullDefs P θ
        (compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase e off hmax hsE) ?_
      rcases (compileTieredDefs_entry_spec e off).2.2 fullDefs hsE with ⟨hee, hare, _, _, _, hthe⟩
      have hStep := slicePolySup_consStep fullDefs P hNum hAr θ hθ e (.cons0 e) rfl .cons0
        (fun _ _ => rfl) hee hwrap hare hthe (by rw [hwrapEq]) (by rw [hwrapEq]) (by rw [hwrapEq])
      intro k hk hlt rule hr σ
      exact hStep k hk hlt rule (by rw [← hwrapEq] at hr; exact hr) σ
  | Γ, r, .cons1 e, off, hmax, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, hwrap, hwrapEq⟩
      refine slicePolySup_append fullDefs P θ
        (compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase e off hmax hsE) ?_
      rcases (compileTieredDefs_entry_spec e off).2.2 fullDefs hsE with ⟨hee, hare, _, _, _, hthe⟩
      have hStep := slicePolySup_consStep fullDefs P hNum hAr θ hθ e (.cons1 e) rfl .cons1
        (fun _ _ => rfl) hee hwrap hare hthe (by rw [hwrapEq]) (by rw [hwrapEq]) (by rw [hwrapEq])
      intro k hk hlt rule hr σ
      exact hStep k hk hlt rule (by rw [← hwrapEq] at hr; exact hr) σ
  | Γ, r, .tail e, off, hmax, hSlice => by
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, hwrap, hwrapEq⟩
      refine slicePolySup_append fullDefs P θ
        (compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase e off hmax hsE) ?_
      rcases (compileTieredDefs_entry_spec e off).2.2 fullDefs hsE with ⟨hee, hare, _, _, _, hthe⟩
      have hStep := slicePolySup_tailStep fullDefs P hNum hAr θ hθ hBase e hee hwrap hare hthe
        (by rw [hwrapEq]) (by rw [hwrapEq]) (by rw [hwrapEq])
      intro k hk hlt rule hr σ
      exact hStep k hk hlt rule (by rw [← hwrapEq] at hr; exact hr) σ
  | Γ, r, .cases s bN b0 b1, off, hmax, hSlice => by
      dsimp only [TieredWordProg.maxTier] at hmax
      have hsMax : s.maxTier ≤ 1 := le_trans (Nat.le_max_left _ _) hmax
      have hNMax : bN.maxTier ≤ 1 := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hmax)
      have h0Max : b0.maxTier ≤ 1 :=
        le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hmax))
      have h1Max : b1.maxTier ≤ 1 :=
        le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hmax))
      dsimp only [compileTieredDefs] at hSlice ⊢
      have hsS := sliceAt_head (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hsN := sliceAt_tail (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hs0 := sliceAt_tail (sliceAt_head (sliceAt_head hSlice))
      have hs1 := sliceAt_tail (sliceAt_head hSlice)
      have hsTail := sliceAt_tail hSlice
      simp only [List.length_append, ← Nat.add_assoc] at hsS hsN hs0 hs1 hsTail
      have ihs := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase s off hsMax hsS
      have ihn := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase bN _ hNMax hsN
      have ih0 := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase b0 _ h0Max hs0
      have ih1 := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase b1 _ h1Max hs1
      refine slicePolySup_append4 fullDefs P θ ihs ihn ih0 ih1 ?_
      rcases (compileTieredDefs_entry_spec bN _).2.2 fullDefs hsN with ⟨heN, harN, _, _, _, hthN⟩
      rcases (compileTieredDefs_entry_spec b0 _).2.2 fullDefs hs0 with ⟨he0, har0, _, _, _, hth0⟩
      rcases (compileTieredDefs_entry_spec b1 _).2.2 fullDefs hs1 with ⟨he1, har1, _, _, _, hth1⟩
      rcases sliceAt_pair hsTail with ⟨⟨hAuxLt, hAuxEq⟩, ⟨hWrapLt, hWrapEq⟩⟩
      have hStep := slicePolySup_casesStep fullDefs P hNum hAr θ hθ s bN b0 b1
        heN harN hthN he0 har0 hth0 he1 har1 hth1 hAuxLt (by simpa [Nat.add_assoc] using hWrapLt)
        hAuxEq (by simpa [Nat.add_assoc] using hWrapEq)
      intro k hk hlt rule hr σ
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk2 with rfl | rfl
      · exact hStep 0 (by simp) hlt rule (by simpa [List.getElem_cons_zero, hAuxEq] using hr) σ
      · exact hStep 1 (by simp) hlt rule
          (by simpa [List.getElem_cons_succ, List.getElem_cons_zero, hWrapEq] using hr) σ
  | Γ, r, .comp (Δ := Δ) h args, off, hmax, hSlice => by
      rcases comp_maxTier_le_one hmax with ⟨hhMax, hargsMax⟩
      dsimp only [compileTieredDefs] at hSlice ⊢
      have hsArgs := sliceAt_head (sliceAt_head hSlice)
      have hsh := sliceAt_tail (sliceAt_head hSlice)
      have hsw := sliceAt_tail hSlice
      simp only [List.length_append] at hsArgs hsh hsw
      let pa := packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off Δ.length (Nat.le_refl _)
      have ihh := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase h _ hhMax hsh
      have hsupArgs : SlicePolySup fullDefs P θ off pa.1 := by
        have hgen : ∀ (m : Nat) (hm : m ≤ Δ.length),
            SliceAt fullDefs off
              (packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off m hm).1 →
            SlicePolySup fullDefs P θ off
              (packArgs Δ.length (fun i o => compileTieredDefs (args i) o) off m hm).1 := by
          intro m hm hsM
          induction m with
          | zero => intro k hk; cases hk
          | succ m ihm =>
              dsimp only [packArgs] at hsM ⊢
              exact slicePolySup_append fullDefs P θ (ihm _ (sliceAt_head hsM))
                (compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase (args ⟨m, hm⟩) _
                  (hargsMax ⟨m, hm⟩) (sliceAt_tail hsM))
        exact hgen Δ.length (Nat.le_refl _) hsArgs
      refine slicePolySup_append fullDefs P θ (slicePolySup_append fullDefs P θ hsupArgs ihh) ?_
      rcases (compileTieredDefs_entry_spec h _).2.2 fullDefs hsh with ⟨heh, harh, _, _, _, hthh⟩
      rcases sliceAt_single hsw with ⟨_, hwrapEq⟩
      intro k hk hlt rule hr σ
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero, List.mem_singleton] at hr
      subst hr
      dsimp only
      have hIdxEq : off + (pa.1 ++ (compileTieredDefs h (off + pa.1.length)).1).length + 0 =
          off + (pa.1.length + (compileTieredDefs h (off + pa.1.length)).1.length) := by
        simp only [List.length_append, Nat.add_zero]
      have harw :
          (fullDefs[off + (pa.1 ++ (compileTieredDefs h (off + pa.1.length)).1).length + 0]'(hNum ▸ hlt)).arity =
          Γ.length := by
        have ha := congrArg FOPDef.arity hwrapEq
        simpa [hIdxEq, pa] using ha
      have hthw :
          (fullDefs[off + (pa.1 ++ (compileTieredDefs h (off + pa.1.length)).1).length + 0]'(hNum ▸ hlt)).theta =
          desiredNormRaw (.comp h args) := by
        have ht := congrArg FOPDef.theta hwrapEq
        simpa [hIdxEq, pa] using ht
      rw [eval_theta_stdVarPats fullDefs P hNum hAr θ hθ σ (.comp h args) harw hthw]
      rw [evalSupTerm_call_compiled fullDefs P hNum hAr θ hθ σ heh h harh hthh _ (by simp)]
      have hpa := packArgs_spec fullDefs Δ.length
        (fun i o => compileTieredDefs (args i) o) off Δ.length (Nat.le_refl _)
      have hArgVal : ∀ (idx : Nat) (ds : List Nat) (hdrop : ∀ j (hj : j < ds.length),
          ∃ hlt : idx + j < Δ.length, Δ[idx + j]'hlt = ds[j]'hj),
          ∀ j (hj : j < ds.length),
            (evalSupTermList P θ σ (compCallArgs Γ pa.2 idx ds)).getD j 0 =
              let iFin : Fin Δ.length := ⟨idx + j, (hdrop j hj).1⟩
              if Δ[iFin] == 0 then
                (safeMaxRaw Γ).eval (fun c => if c < Γ.length then σ c else 0) +
                  (tieredNormPoly (args iFin)).eval (fun c => if c < Γ.length then σ c else 0)
              else (tieredNormPoly (args iFin)).eval (fun c => if c < Γ.length then σ c else 0) := by
        intro idx ds hdrop j hj
        induction ds generalizing idx j with
        | nil => cases hj
        | cons t ds ihds =>
            cases j with
            | zero =>
                rcases hdrop 0 (by simp) with ⟨hidx, hteq⟩
                rcases hpa.2 hsArgs idx hidx with ⟨offi, hsi, heqi⟩
                rcases (compileTieredDefs_entry_spec (args ⟨idx, hidx⟩) offi).2.2 fullDefs hsi with
                  ⟨hei, hari, _, _, _, hthi⟩
                have hgetD : pa.2.getD idx 0 = (compileTieredDefs (args ⟨idx, hidx⟩) offi).2 := by
                  have hltp : idx < pa.2.length := by rw [hpa.1]; exact hidx
                  simpa [pa, List.getD, List.getElem?_eq_getElem hltp] using heqi
                simp only [compCallArgs, evalSupTermList, List.getD_cons_zero]
                rw [hgetD]
                have hΔeq : Δ[idx]'hidx = t := by simpa using hteq
                by_cases ht0 : t = 0
                · have hbeq : (t == 0) = true := beq_iff_eq.mpr ht0
                  have heq0 : (⟨idx + 0, (hdrop 0 (by simp)).1⟩ : Fin Δ.length) = ⟨idx, hidx⟩ := Fin.ext rfl
                  have hbeqΔ : (Δ[(⟨idx, hidx⟩ : Fin Δ.length)] == 0) = true := by
                    simpa [hΔeq] using hbeq
                  rw [heq0, hbeqΔ]
                  simp only [hbeq, ↓reduceIte]
                  rw [show stdVarTerms Γ.length = shiftVarTerms 0 Γ.length from rfl]
                  rw [evalSupTerm_call_shiftVars fullDefs P hNum hAr θ hθ σ hei (args ⟨idx, hidx⟩) hari hthi 0]
                  simp [desiredNormRaw, hΔeq, ht0, RawSupPoly.eval]
                · have hbeq : (t == 0) = false := beq_false_of_ne ht0
                  have hneΔ : Δ[idx]'hidx ≠ 0 := by simpa [hΔeq] using ht0
                  have hneFin : (Δ[(⟨idx, hidx⟩ : Fin Δ.length)]) ≠ 0 := fun h => hneΔ (by simpa using h)
                  have heq0 : (⟨idx + 0, (hdrop 0 (by simp)).1⟩ : Fin Δ.length) = ⟨idx, hidx⟩ := Fin.ext rfl
                  have hbeqΔ : (Δ[(⟨idx, hidx⟩ : Fin Δ.length)] == 0) = false := by
                    simpa [hΔeq] using hbeq
                  rw [heq0, hbeqΔ]
                  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                  rw [evalSupTerm_call_normOnly fullDefs P hNum hAr θ hθ σ hei (args ⟨idx, hidx⟩) hneFin hari hthi 0]
                  simp only [Nat.zero_add]
            | succ j =>
                simp only [compCallArgs, evalSupTermList, List.getD_cons_succ]
                have hdrop' : ∀ j' (hj' : j' < ds.length),
                    ∃ hlt : idx + 1 + j' < Δ.length, Δ[idx + 1 + j']'hlt = ds[j']'hj' := by
                  intro j' hj'
                  rcases hdrop (j' + 1) (by simp; omega) with ⟨hlt, heq⟩
                  refine ⟨by omega, ?_⟩
                  have hIdx' : idx + 1 + j' = idx + (j' + 1) := by omega
                  simp only [hIdx']
                  exact heq
                have hrec := ihds (idx + 1) hdrop' j (by simp at hj; omega)
                have hfin : (⟨idx + 1 + j, (hdrop' j (by simp at hj; omega)).1⟩ : Fin Δ.length) =
                    ⟨idx + (j + 1), (hdrop (j + 1) hj).1⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin] at hrec
                exact hrec
      have hcongr : (desiredNormRaw h).eval (fun i =>
            if hi : i < Δ.length then
              (evalSupTermList P θ σ (compCallArgs Γ pa.2 0 Δ)).getD i 0
            else 0) =
          (desiredNormRaw h).eval (fun i =>
            if hi : i < Δ.length then
              if Δ[i] == 0 then
                (safeMaxRaw Γ).eval (fun c => if c < Γ.length then σ c else 0) +
                  (tieredNormPoly (args ⟨i, hi⟩)).eval (fun c => if c < Γ.length then σ c else 0)
              else (tieredNormPoly (args ⟨i, hi⟩)).eval (fun c => if c < Γ.length then σ c else 0)
            else 0) := by
        apply RawSupPoly.eval_congr _ (desiredNormRaw_varsSat h)
        intro i hi
        have hilt : i < Δ.length := decide_eq_true_eq.mp hi
        simp only [hilt, ↓reduceDIte]
        have hdrop0 : ∀ j (hj : j < Δ.length), ∃ hlt : 0 + j < Δ.length, Δ[0 + j]'hlt = Δ[j]'hj :=
          fun j hj => ⟨by omega, by simp⟩
        have hv := hArgVal 0 Δ hdrop0 i hilt
        have heq0 : (⟨0 + i, (hdrop0 i hilt).1⟩ : Fin Δ.length) = ⟨i, hilt⟩ :=
          Fin.ext (Nat.zero_add i)
        rw [heq0] at hv
        simpa only [Fin.getElem_fin] using hv
      rw [hcongr]
      have hcb := comp_sup_bound_aux Γ Δ r h args (fun c => if c < Γ.length then σ c else 0)
      dsimp only [desiredNormRaw] at hcb ⊢
      split_ifs with hr0
      · simp only [hr0, ↓reduceIte, RawSupPoly.eval] at hcb ⊢; exact hcb
      · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hcb ⊢; exact hcb
  | t :: Γ, r, .lift _ e, off, hmax, hSlice => by
      have heMax : e.maxTier ≤ 1 := le_trans (Nat.le_max_right _ _) hmax
      dsimp only [compileTieredDefs] at hSlice ⊢
      rcases sliceAt_cons_last hSlice with ⟨hsE, hwrap, hwrapEq⟩
      refine slicePolySup_append fullDefs P θ
        (compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase e off heMax hsE) ?_
      rcases (compileTieredDefs_entry_spec e off).2.2 fullDefs hsE with ⟨hee, hare, _, _, _, hthe⟩
      have hStep := slicePolySup_liftStep fullDefs P hNum hAr θ hθ t e hee hwrap hare hthe
        (by rw [hwrapEq]; simp [Nat.add_comm]) (by rw [hwrapEq]) (by rw [hwrapEq])
      intro k hk hlt rule hr σ
      exact hStep k hk hlt rule (by rw [← hwrapEq] at hr; exact hr) σ
  | Γ, _, .wordRec j r0 hr drv base s0 s1, off, hmax, hSlice => by
      rcases wordRec_maxTier_le_one hmax with ⟨hj0, hr00, hdrvm, hbasem, hs0m, hs1m⟩
      dsimp only [compileTieredDefs] at hSlice ⊢
      have hsD := sliceAt_head (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hsB := sliceAt_tail (sliceAt_head (sliceAt_head (sliceAt_head hSlice)))
      have hs0 := sliceAt_tail (sliceAt_head (sliceAt_head hSlice))
      have hs1 := sliceAt_tail (sliceAt_head hSlice)
      have hsTail := sliceAt_tail hSlice
      simp only [List.length_append, ← Nat.add_assoc] at hsD hsB hs0 hs1 hsTail
      have ihd := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase drv off hdrvm hsD
      have ihb := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase base _ hbasem hsB
      have ih0 := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase s0 _ hs0m hs0
      have ih1 := compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase s1 _ hs1m hs1
      refine slicePolySup_append4 fullDefs P θ ihd ihb ih0 ih1 ?_
      rcases (compileTieredDefs_entry_spec drv off).2.2 fullDefs hsD with ⟨hed, hard, _, _, _, hthd⟩
      rcases (compileTieredDefs_entry_spec base _).2.2 fullDefs hsB with ⟨heb, harb, _, _, _, hthb⟩
      rcases (compileTieredDefs_entry_spec s0 _).2.2 fullDefs hs0 with ⟨he0, har0, _, _, _, hth0⟩
      rcases (compileTieredDefs_entry_spec s1 _).2.2 fullDefs hs1 with ⟨he1, har1, _, _, _, hth1⟩
      rcases sliceAt_pair hsTail with ⟨⟨hRecLt, hRecEq⟩, ⟨hWrapLt, hWrapEq⟩⟩
      have hStep := slicePolySup_wordRecStep fullDefs P hNum hAr θ hθ j r0 hr hj0 hr00 drv base s0 s1
        hed hard hthd heb harb hthb he0 har0 hth0 he1 har1 hth1
        hRecLt (by simpa [Nat.add_assoc] using hWrapLt) hRecEq (by simpa [Nat.add_assoc] using hWrapEq)
      intro k hk hlt rule hr2 σ
      have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk2 with rfl | rfl
      · exact hStep 0 (by simp) hlt rule (by simpa [List.getElem_cons_zero, hRecEq] using hr2) σ
      · exact hStep 1 (by simp) hlt rule
          (by simpa [List.getElem_cons_succ, List.getElem_cons_zero, hWrapEq] using hr2) σ

/-- Construct the certified additive `PolySupInterp` for `compileTieredProgram p` whenever
`p.maxTier ≤ 1`. -/
def compileTieredPolySupInterp (p : TieredWordProg [1] 0) (hp : p.maxTier ≤ 1) :
    PolySupInterp (compileTieredProgram p) :=
  let dMain := (compileTieredDefs p 2).1
  let fullDefs := baseFOPDefs ++ dMain
  let P := compileTieredProgram p
  have hNum : P.numFuncs = fullDefs.length := rfl
  have hAr : ∀ f : Fin P.numFuncs, P.arity f = (fullDefs[f.1]'(hNum ▸ f.2)).arity := fun _ => rfl
  let θ : ∀ f : Fin P.numFuncs, SupPoly (P.arity f) := fun f =>
    (fullDefs[f.1]'f.2).theta.toSupPoly (fullDefs[f.1]'f.2).arity
  have hθ : ∀ f : Fin P.numFuncs,
      θ f = hAr f ▸ (fullDefs[f.1]'(hNum ▸ f.2)).theta.toSupPoly (fullDefs[f.1]'(hNum ▸ f.2)).arity :=
    fun _ => rfl
  have hBase : SliceAt fullDefs 0 baseFOPDefs := sliceAt_append_left baseFOPDefs dMain
  have hMain : SliceAt fullDefs 2 dMain := sliceAt_append_right baseFOPDefs dMain
  have hSup : SlicePolySup fullDefs P θ 0 fullDefs := by
    rw [show fullDefs = baseFOPDefs ++ dMain from rfl]
    exact slicePolySup_append fullDefs P θ
      (baseFOPDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase)
      (compileTieredDefs_slicePolySup fullDefs P hNum hAr θ hθ hBase p 2 hp hMain)
  { theta := θ
    rule_dom := fun f r hr σ => by
      have hlt : 0 + f.1 < P.numFuncs := by rw [Nat.zero_add]; exact f.2
      have hf : (⟨0 + f.1, hlt⟩ : Fin P.numFuncs) = f := Fin.ext (Nat.zero_add f.1)
      have hd := hSup f.1 f.2 hlt r hr σ
      rw [hf] at hd
      exact hd }

end TieredToSupInterpFOP

end PNP.BonfanteMarionSupInterpretationsComp



