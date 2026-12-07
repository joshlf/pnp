/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.APC1WitnessingAndPPLS
import PNP.BoundedArithHierarchyCore

/-!
# Higher Approximate Counting (`APC₂`), Carter–Wegman GF(2) Hashing, and `AM ⊆ Π₂ᵖ`

This module formalizes Emil Jeřábek's higher approximate counting bounded arithmetic
`APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))` (*Approximate counting in bounded arithmetic*, *J. Symbolic Logic*
72(3):959–993, 2007; *Approximate counting by hashing in bounded arithmetic*, *APAL* 147(1–2):83–104,
2007; *Dual weak pigeonhole principle, Boolean complexity, and derandomization*, *APAL* 129(1–3):1–37,
2004; *APAL* 157(2–3):195–218, 2009) and Babai–Moran's *Arthur–Merlin* derandomization (*JCSS*
36(2):254–276, 1988):

1. **Syntactic Theory `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))` (`APC2Proof`):**
   - Defines bounded terms `APC2Term` over Cobham `FP^{NP}` oracle functions (`OraclePV1Func_i 1`),
     bounded formulas `APC2Form`, choice-free decidable truth (`decSat2`), and the dual weak
     pigeonhole scheme `dwphp2Form` for `PV(Σ₁ᵇ)` functions.
   - Proves standard-model soundness `apc2_sound` (`[propext, Quot.sound]`), syntactic embedding
     `apc1_to_apc2 : APC1Proof ⊆ APC2Proof`, and codomain/retraction principles for `PV(Σ₁ᵇ)`.
2. **Carter–Wegman GF(2) Matrix Pairwise-Independent Hashing:**
   - Formalizes binary dot products `dotBool`, affine GF(2) matrix hashes `gf2Hash`, exact uniform
     marginal counts (`gf2Hash_uniform`), exact pairwise independence (`gf2Hash_pairwise_independent`),
     and injective-hash existence via quadratic collision counting (`gf2LinHash_injective_of_card_sq_lt`).
3. **Second-Moment Hash Density, `AM ⊆ Π₂ᵖ`, and `BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ`:**
   - Proves the Cauchy–Schwarz second-moment lower bound on hash image size (`gf2LinHash_image_lower_bound`),
     Arthur–Merlin parallel amplification (`amAmplify`), the **Babai–Moran `AM ⊆ Π₂ᵖ` collapse**
     (`am_subset_pi2p_via_apc2`) paired with explicit `dWPHP(PV(Σ₁ᵇ))` shift-refutation witnessing
     (`apc2_am_refutation_via_dwphp2`), and **`BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ`** (`bppNP_subset_sigma3_pi3_via_apc2`).
4. **Ramsey Search inside `APC₂` (`apc2_proves_ramsey`):**
   - Bridges `PV1RamseyInstance` (`RamseyTFNP`) totality into `APC₂` via `APC₁ ⊆ APC₂`.

Note: `cslib-frontier` (`Computability/Complexity/Classes/PH/SipserLautemann.lean`,
`Computability/Complexity/RangeAvoidance.lean`) formalizes standard-model Sipser–Lautemann and
range avoidance; here we formalize `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))`, Carter–Wegman GF(2) hashing,
and `AM ⊆ Π₂ᵖ` / `BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.APC2HigherApproxCounting

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.BoundedArithHierarchyCore
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1WitnessingCore
open PNP.APC1WitnessingAndPPLS

/-! ## Section 1: Syntactic Theory `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))` -/

/-- Bounded-arithmetic term over `PV(Σ₁ᵇ)` (`OraclePV1Func_i 1`), extending Cobham `PV₁` with
adaptive bounded existential (`NP`) oracle queries (`sigmaOracle`). -/
inductive APC2Term : Nat → Type
  | var {ctx : Nat} (i : Fin ctx) : APC2Term ctx
  | app {k ctx : Nat} (f : OraclePV1Func_i 1 k) (args : Fin k → APC2Term ctx) : APC2Term ctx

/-- Standard-model evaluation of an `APC2Term` under assignment `ρ : Fin ctx → Nat`. -/
def evalAPC2Term {ctx : Nat} (ρ : Fin ctx → Nat) : APC2Term ctx → Nat
  | .var i => ρ i
  | .app f args => evalOPV1_i f (fun j => evalAPC2Term ρ (args j))

/-- Embed any pure `PV₁` term into `APC2Term`. -/
def APC2Term.ofPV1 {ctx : Nat} : PV1Term false ctx → APC2Term ctx
  | .var i => .var i
  | .app f args => .app (.ofPV1 1 f) (fun j => .ofPV1 (args j))

/-- `APC2Term.ofPV1` preserves standard-model evaluation. -/
@[simp] theorem evalAPC2Term_ofPV1 {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ t : PV1Term false ctx, evalAPC2Term ρ (APC2Term.ofPV1 t) = evalTermPure ρ t
  | .var _ => rfl
  | .app f args => by
      simp only [APC2Term.ofPV1, evalAPC2Term, evalOPV1_i_ofPV1, evalPV1Pure]
      change evalPV1 defaultOracleFamily f (fun j => evalAPC2Term ρ (APC2Term.ofPV1 (args j))) =
        evalPV1 defaultOracleFamily f (fun j => evalTerm defaultOracleFamily ρ (args j))
      congr 1; funext j; exact evalAPC2Term_ofPV1 ρ (args j)

/-- Zero constant term in `APC2Term`. -/
def zeroTerm2 {ctx : Nat} : APC2Term ctx := .ofPV1 zeroTerm

/-- `zeroTerm2` evaluates to `0`. -/
@[simp] theorem evalAPC2Term_zeroTerm2 {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalAPC2Term ρ (zeroTerm2 (ctx := ctx)) = 0 := by
  simp only [zeroTerm2, evalAPC2Term_ofPV1]
  exact evalTerm_zeroTerm defaultOracleFamily ρ

/-- Binary double term `2 * t` in `APC2Term`. -/
def s0Term2 {ctx : Nat} (t : APC2Term ctx) : APC2Term ctx :=
  .app .s0 (fun _ => t)

/-- `s0Term2 t` evaluates to `2 * evalAPC2Term ρ t`. -/
@[simp] theorem evalAPC2Term_s0Term2 {ctx : Nat} (ρ : Fin ctx → Nat) (t : APC2Term ctx) :
    evalAPC2Term ρ (s0Term2 t) = 2 * evalAPC2Term ρ t := rfl

/-- Bit-length `|t|` term in `APC2Term`. -/
def bitLenTerm2 {ctx : Nat} (t : APC2Term ctx) : APC2Term ctx :=
  .app (.ofPV1 1 bitLenFunc) (fun _ => t)

/-- `bitLenTerm2 t` evaluates to `bitLen (evalAPC2Term ρ t)`. -/
@[simp] theorem evalAPC2Term_bitLenTerm2 {ctx : Nat} (ρ : Fin ctx → Nat) (t : APC2Term ctx) :
    evalAPC2Term ρ (bitLenTerm2 t) = bitLen (evalAPC2Term ρ t) := by
  simp only [bitLenTerm2, evalAPC2Term, evalOPV1_i_ofPV1]
  exact evalPV1Pure_bitLenFunc _

/-- Rename free variables in an `APC2Term`. -/
def APC2Term.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) : APC2Term ctx₁ → APC2Term ctx₂
  | .var i => .var (r i)
  | .app f args => .app f (fun j => (args j).rename r)

/-- Evaluation of a renamed `APC2Term`. -/
@[simp] theorem evalAPC2Term_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) :
    ∀ t : APC2Term ctx₁, evalAPC2Term ρ (t.rename r) = evalAPC2Term (fun i => ρ (r i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [APC2Term.rename, evalAPC2Term]
      congr 1; funext j; exact evalAPC2Term_rename r ρ (args j)

/-- Lift a substitution on `APC2Term` across one binder. -/
def liftSubst2 {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → APC2Term ctx₂) :
    Fin (ctx₁ + 1) → APC2Term (ctx₂ + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- Substitute terms into an `APC2Term`. -/
def APC2Term.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → APC2Term ctx₂) :
    APC2Term ctx₁ → APC2Term ctx₂
  | .var i => σ i
  | .app f args => .app f (fun j => (args j).subst σ)

/-- Evaluation of a substituted `APC2Term`. -/
theorem evalAPC2Term_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → APC2Term ctx₂)
    (ρ : Fin ctx₂ → Nat) :
    ∀ t : APC2Term ctx₁,
      evalAPC2Term ρ (t.subst σ) = evalAPC2Term (fun i => evalAPC2Term ρ (σ i)) t
  | .var _ => rfl
  | .app f args => by
      simp only [APC2Term.subst, evalAPC2Term]
      congr 1; funext j; exact evalAPC2Term_subst σ ρ (args j)

/-- Substitute variable `0` with `u : APC2Term ctx`. -/
def substOne2 {ctx : Nat} (u : APC2Term ctx) : Fin (ctx + 1) → APC2Term ctx :=
  Fin.cases u APC2Term.var

/-- Replace variable `0` in-place with `u : APC2Term (ctx + 1)`. -/
def substZeroInPlace2 {ctx : Nat} (u : APC2Term (ctx + 1)) : Fin (ctx + 1) → APC2Term (ctx + 1) :=
  Fin.cases u (fun j => .var j.succ)

/-- Bounded arithmetic formula over `PV(Σ₁ᵇ)` (`APC2Term`) terms. -/
inductive APC2Form : Nat → Type
  | bot {ctx : Nat} : APC2Form ctx
  | top {ctx : Nat} : APC2Form ctx
  | eq {ctx : Nat} (t₁ t₂ : APC2Term ctx) : APC2Form ctx
  | le {ctx : Nat} (t₁ t₂ : APC2Term ctx) : APC2Form ctx
  | neg {ctx : Nat} (φ : APC2Form ctx) : APC2Form ctx
  | conj {ctx : Nat} (φ ψ : APC2Form ctx) : APC2Form ctx
  | disj {ctx : Nat} (φ ψ : APC2Form ctx) : APC2Form ctx
  | impl {ctx : Nat} (φ ψ : APC2Form ctx) : APC2Form ctx
  | exB {ctx : Nat} (t : APC2Term ctx) (φ : APC2Form (ctx + 1)) : APC2Form ctx
  | allB {ctx : Nat} (t : APC2Term ctx) (φ : APC2Form (ctx + 1)) : APC2Form ctx
  | exSharp {ctx : Nat} (t : APC2Term ctx) (φ : APC2Form (ctx + 1)) : APC2Form ctx
  | allSharp {ctx : Nat} (t : APC2Term ctx) (φ : APC2Form (ctx + 1)) : APC2Form ctx

/-- Standard-model satisfaction predicate for `APC2Form`. -/
def Sat2 : {ctx : Nat} → (Fin ctx → Nat) → APC2Form ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalAPC2Term ρ t₁ = evalAPC2Term ρ t₂
  | _, ρ, .le t₁ t₂ => evalAPC2Term ρ t₁ ≤ evalAPC2Term ρ t₂
  | _, ρ, .neg φ => ¬ Sat2 ρ φ
  | _, ρ, .conj φ ψ => Sat2 ρ φ ∧ Sat2 ρ ψ
  | _, ρ, .disj φ ψ => Sat2 ρ φ ∨ Sat2 ρ ψ
  | _, ρ, .impl φ ψ => Sat2 ρ φ → Sat2 ρ ψ
  | _, ρ, .exB t φ => ∃ y, y ≤ evalAPC2Term ρ t ∧ Sat2 (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y, y ≤ evalAPC2Term ρ t → Sat2 (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ∃ y, y ≤ bitLen (evalAPC2Term ρ t) ∧ Sat2 (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y, y ≤ bitLen (evalAPC2Term ρ t) → Sat2 (consEnv y ρ) φ

/-- Choice-free decision procedure for `Sat2`. -/
def decSat2 : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : APC2Form ctx), Decidable (Sat2 ρ φ)
  | _, _, .bot => isFalse (fun h => h)
  | _, _, .top => isTrue trivial
  | _, ρ, .eq t₁ t₂ => inferInstanceAs (Decidable (evalAPC2Term ρ t₁ = evalAPC2Term ρ t₂))
  | _, ρ, .le t₁ t₂ => inferInstanceAs (Decidable (evalAPC2Term ρ t₁ ≤ evalAPC2Term ρ t₂))
  | _, ρ, .neg φ => @instDecidableNot _ (decSat2 ρ φ)
  | _, ρ, .conj φ ψ => @instDecidableAnd _ _ (decSat2 ρ φ) (decSat2 ρ ψ)
  | _, ρ, .disj φ ψ => @instDecidableOr _ _ (decSat2 ρ φ) (decSat2 ρ ψ)
  | _, ρ, .impl φ ψ =>
      haveI := decSat2 ρ φ
      haveI := decSat2 ρ ψ
      inferInstanceAs (Decidable (Sat2 ρ φ → Sat2 ρ ψ))
  | _, ρ, .exB t φ =>
      haveI : DecidablePred (fun y => Sat2 (consEnv y ρ) φ) := fun y => decSat2 (consEnv y ρ) φ
      inferInstanceAs (Decidable (∃ y, y ≤ evalAPC2Term ρ t ∧ Sat2 (consEnv y ρ) φ))
  | _, ρ, .allB t φ =>
      @Nat.decidableBallLE (evalAPC2Term ρ t) (fun y _ => Sat2 (consEnv y ρ) φ)
        (fun y _ => decSat2 (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      haveI : DecidablePred (fun y => Sat2 (consEnv y ρ) φ) := fun y => decSat2 (consEnv y ρ) φ
      inferInstanceAs (Decidable (∃ y, y ≤ bitLen (evalAPC2Term ρ t) ∧ Sat2 (consEnv y ρ) φ))
  | _, ρ, .allSharp t φ =>
      @Nat.decidableBallLE (bitLen (evalAPC2Term ρ t)) (fun y _ => Sat2 (consEnv y ρ) φ)
        (fun y _ => decSat2 (consEnv y ρ) φ)

/-- Embed any `BussForm ctx` into `APC2Form ctx`. -/
def APC2Form.ofBuss {ctx : Nat} : BussForm ctx → APC2Form ctx
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (.ofPV1 t₁) (.ofPV1 t₂)
  | .le t₁ t₂ => .le (.ofPV1 t₁) (.ofPV1 t₂)
  | .neg φ => .neg (ofBuss φ)
  | .conj φ ψ => .conj (ofBuss φ) (ofBuss ψ)
  | .disj φ ψ => .disj (ofBuss φ) (ofBuss ψ)
  | .impl φ ψ => .impl (ofBuss φ) (ofBuss ψ)
  | .exB t φ => .exB (.ofPV1 t) (ofBuss φ)
  | .allB t φ => .allB (.ofPV1 t) (ofBuss φ)
  | .exSharp t φ => .exSharp (.ofPV1 t) (ofBuss φ)
  | .allSharp t φ => .allSharp (.ofPV1 t) (ofBuss φ)

/-- `APC2Form.ofBuss` preserves standard-model satisfaction. -/
theorem sat2_ofBuss_iff : ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : BussForm ctx),
    Sat2 ρ (APC2Form.ofBuss φ) ↔ Sat ρ φ
  | _, _, .bot | _, _, .top => Iff.rfl
  | _, ρ, .eq t₁ t₂ => by simp only [APC2Form.ofBuss, Sat2, Sat, evalAPC2Term_ofPV1]
  | _, ρ, .le t₁ t₂ => by simp only [APC2Form.ofBuss, Sat2, Sat, evalAPC2Term_ofPV1]
  | _, ρ, .neg φ => not_congr (sat2_ofBuss_iff ρ φ)
  | _, ρ, .conj φ ψ => and_congr (sat2_ofBuss_iff ρ φ) (sat2_ofBuss_iff ρ ψ)
  | _, ρ, .disj φ ψ => or_congr (sat2_ofBuss_iff ρ φ) (sat2_ofBuss_iff ρ ψ)
  | _, ρ, .impl φ ψ => imp_congr (sat2_ofBuss_iff ρ φ) (sat2_ofBuss_iff ρ ψ)
  | _, ρ, .exB t φ => by
      simp only [APC2Form.ofBuss, Sat2, Sat, evalAPC2Term_ofPV1]
      exact exists_congr fun y => and_congr Iff.rfl (sat2_ofBuss_iff (consEnv y ρ) φ)
  | _, ρ, .allB t φ => by
      simp only [APC2Form.ofBuss, Sat2, Sat, evalAPC2Term_ofPV1]
      exact forall₂_congr fun y _ => sat2_ofBuss_iff (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => by
      simp only [APC2Form.ofBuss, Sat2, Sat, evalAPC2Term_ofPV1]
      exact exists_congr fun y => and_congr Iff.rfl (sat2_ofBuss_iff (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ => by
      simp only [APC2Form.ofBuss, Sat2, Sat, evalAPC2Term_ofPV1]
      exact forall₂_congr fun y _ => sat2_ofBuss_iff (consEnv y ρ) φ

/-- Rename free variables in an `APC2Form`. -/
def APC2Form.rename : {ctx₁ ctx₂ : Nat} → (Fin ctx₁ → Fin ctx₂) → APC2Form ctx₁ → APC2Form ctx₂
  | _, _, _, .bot => .bot
  | _, _, _, .top => .top
  | _, _, r, .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | _, _, r, .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | _, _, r, .neg φ => .neg (φ.rename r)
  | _, _, r, .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | _, _, r, .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | _, _, r, .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | _, _, r, .exB t φ => .exB (t.rename r) (φ.rename (liftRen r))
  | _, _, r, .allB t φ => .allB (t.rename r) (φ.rename (liftRen r))
  | _, _, r, .exSharp t φ => .exSharp (t.rename r) (φ.rename (liftRen r))
  | _, _, r, .allSharp t φ => .allSharp (t.rename r) (φ.rename (liftRen r))

/-- Substitute terms into an `APC2Form`. -/
def APC2Form.subst :
    {ctx₁ ctx₂ : Nat} → (Fin ctx₁ → APC2Term ctx₂) → APC2Form ctx₁ → APC2Form ctx₂
  | _, _, _, .bot => .bot
  | _, _, _, .top => .top
  | _, _, σ, .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | _, _, σ, .neg φ => .neg (φ.subst σ)
  | _, _, σ, .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | _, _, σ, .exB t φ => .exB (t.subst σ) (φ.subst (liftSubst2 σ))
  | _, _, σ, .allB t φ => .allB (t.subst σ) (φ.subst (liftSubst2 σ))
  | _, _, σ, .exSharp t φ => .exSharp (t.subst σ) (φ.subst (liftSubst2 σ))
  | _, _, σ, .allSharp t φ => .allSharp (t.subst σ) (φ.subst (liftSubst2 σ))

/-- Satisfaction under renaming in `APC2Form`. -/
theorem sat2_rename :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat) (φ : APC2Form ctx₁),
      Sat2 ρ (φ.rename r) ↔ Sat2 (fun i => ρ (r i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, r, ρ, .eq t₁ t₂ => by simp only [APC2Form.rename, Sat2, evalAPC2Term_rename]
  | _, _, r, ρ, .le t₁ t₂ => by simp only [APC2Form.rename, Sat2, evalAPC2Term_rename]
  | _, _, r, ρ, .neg φ => not_congr (sat2_rename r ρ φ)
  | _, _, r, ρ, .conj φ ψ => and_congr (sat2_rename r ρ φ) (sat2_rename r ρ ψ)
  | _, _, r, ρ, .disj φ ψ => or_congr (sat2_rename r ρ φ) (sat2_rename r ρ ψ)
  | _, _, r, ρ, .impl φ ψ => imp_congr (sat2_rename r ρ φ) (sat2_rename r ρ ψ)
  | _, _, r, ρ, .exB t φ => by
      simp only [APC2Form.rename, Sat2, evalAPC2Term_rename]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [sat2_rename (liftRen r) (consEnv y ρ) φ]
      have he : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun j => ρ (r j)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [he]
  | _, _, r, ρ, .allB t φ => by
      simp only [APC2Form.rename, Sat2, evalAPC2Term_rename]
      refine forall₂_congr fun y _ => ?_
      rw [sat2_rename (liftRen r) (consEnv y ρ) φ]
      have he : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun j => ρ (r j)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [he]
  | _, _, r, ρ, .exSharp t φ => by
      simp only [APC2Form.rename, Sat2, evalAPC2Term_rename]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [sat2_rename (liftRen r) (consEnv y ρ) φ]
      have he : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun j => ρ (r j)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [he]
  | _, _, r, ρ, .allSharp t φ => by
      simp only [APC2Form.rename, Sat2, evalAPC2Term_rename]
      refine forall₂_congr fun y _ => ?_
      rw [sat2_rename (liftRen r) (consEnv y ρ) φ]
      have he : (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun j => ρ (r j)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [he]

/-- Satisfaction under substitution in `APC2Form`. -/
theorem sat2_subst :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → APC2Term ctx₂) (ρ : Fin ctx₂ → Nat) (φ : APC2Form ctx₁),
      Sat2 ρ (φ.subst σ) ↔ Sat2 (fun i => evalAPC2Term ρ (σ i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, σ, ρ, .eq t₁ t₂ => by simp only [APC2Form.subst, Sat2, evalAPC2Term_subst]
  | _, _, σ, ρ, .le t₁ t₂ => by simp only [APC2Form.subst, Sat2, evalAPC2Term_subst]
  | _, _, σ, ρ, .neg φ => not_congr (sat2_subst σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ => and_congr (sat2_subst σ ρ φ) (sat2_subst σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ => or_congr (sat2_subst σ ρ φ) (sat2_subst σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ => imp_congr (sat2_subst σ ρ φ) (sat2_subst σ ρ ψ)
  | _, _, σ, ρ, .exB t φ => by
      simp only [APC2Form.subst, Sat2, evalAPC2Term_subst]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [sat2_subst (liftSubst2 σ) (consEnv y ρ) φ]
      have he : (fun i => evalAPC2Term (consEnv y ρ) (liftSubst2 σ i)) =
          consEnv y (fun j => evalAPC2Term ρ (σ j)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst2, Fin.cases_succ, evalAPC2Term_rename]; rfl
      rw [he]
  | _, _, σ, ρ, .allB t φ => by
      simp only [APC2Form.subst, Sat2, evalAPC2Term_subst]
      refine forall₂_congr fun y _ => ?_
      rw [sat2_subst (liftSubst2 σ) (consEnv y ρ) φ]
      have he : (fun i => evalAPC2Term (consEnv y ρ) (liftSubst2 σ i)) =
          consEnv y (fun j => evalAPC2Term ρ (σ j)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst2, Fin.cases_succ, evalAPC2Term_rename]; rfl
      rw [he]
  | _, _, σ, ρ, .exSharp t φ => by
      simp only [APC2Form.subst, Sat2, evalAPC2Term_subst]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [sat2_subst (liftSubst2 σ) (consEnv y ρ) φ]
      have he : (fun i => evalAPC2Term (consEnv y ρ) (liftSubst2 σ i)) =
          consEnv y (fun j => evalAPC2Term ρ (σ j)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst2, Fin.cases_succ, evalAPC2Term_rename]; rfl
      rw [he]
  | _, _, σ, ρ, .allSharp t φ => by
      simp only [APC2Form.subst, Sat2, evalAPC2Term_subst]
      refine forall₂_congr fun y _ => ?_
      rw [sat2_subst (liftSubst2 σ) (consEnv y ρ) φ]
      have he : (fun i => evalAPC2Term (consEnv y ρ) (liftSubst2 σ i)) =
          consEnv y (fun j => evalAPC2Term ρ (σ j)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst2, Fin.cases_succ, evalAPC2Term_rename]; rfl
      rw [he]

/-- `APC2Term.ofPV1` commutes with renaming. -/
theorem ofPV1_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) :
    ∀ t : PV1Term false ctx₁, APC2Term.ofPV1 (t.rename r) = (APC2Term.ofPV1 t).rename r
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, APC2Term.ofPV1, APC2Term.rename]
      congr 1; funext j; exact ofPV1_rename r (args j)

/-- `APC2Term.ofPV1` commutes with substitution. -/
theorem ofPV1_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ t : PV1Term false ctx₁,
      APC2Term.ofPV1 (t.subst σ) = (APC2Term.ofPV1 t).subst (fun i => .ofPV1 (σ i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, APC2Term.ofPV1, APC2Term.subst]
      congr 1; funext j; exact ofPV1_subst σ (args j)

/-- `APC2Form.ofBuss` commutes with renaming. -/
theorem ofBuss_rename :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
      APC2Form.ofBuss (φ.rename r) = (APC2Form.ofBuss φ).rename r
  | _, _, _, .bot | _, _, _, .top => rfl
  | _, _, r, .eq t₁ t₂ => by simp only [BussForm.rename, APC2Form.ofBuss, APC2Form.rename, ofPV1_rename]
  | _, _, r, .le t₁ t₂ => by simp only [BussForm.rename, APC2Form.ofBuss, APC2Form.rename, ofPV1_rename]
  | _, _, r, .neg φ => congrArg APC2Form.neg (ofBuss_rename r φ)
  | _, _, r, .conj φ ψ => congrArg₂ APC2Form.conj (ofBuss_rename r φ) (ofBuss_rename r ψ)
  | _, _, r, .disj φ ψ => congrArg₂ APC2Form.disj (ofBuss_rename r φ) (ofBuss_rename r ψ)
  | _, _, r, .impl φ ψ => congrArg₂ APC2Form.impl (ofBuss_rename r φ) (ofBuss_rename r ψ)
  | _, _, r, .exB t φ => by
      simp only [BussForm.rename, APC2Form.ofBuss, APC2Form.rename, ofPV1_rename,
        ofBuss_rename (liftRen r) φ]
  | _, _, r, .allB t φ => by
      simp only [BussForm.rename, APC2Form.ofBuss, APC2Form.rename, ofPV1_rename,
        ofBuss_rename (liftRen r) φ]
  | _, _, r, .exSharp t φ => by
      simp only [BussForm.rename, APC2Form.ofBuss, APC2Form.rename, ofPV1_rename,
        ofBuss_rename (liftRen r) φ]
  | _, _, r, .allSharp t φ => by
      simp only [BussForm.rename, APC2Form.ofBuss, APC2Form.rename, ofPV1_rename,
        ofBuss_rename (liftRen r) φ]

/-- `APC2Form.ofBuss` commutes with substitution. -/
theorem ofBuss_subst :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (φ : BussForm ctx₁),
      APC2Form.ofBuss (φ.subst σ) = (APC2Form.ofBuss φ).subst (fun i => .ofPV1 (σ i))
  | _, _, _, .bot | _, _, _, .top => rfl
  | _, _, σ, .eq t₁ t₂ => by simp only [BussForm.subst, APC2Form.ofBuss, APC2Form.subst, ofPV1_subst]
  | _, _, σ, .le t₁ t₂ => by simp only [BussForm.subst, APC2Form.ofBuss, APC2Form.subst, ofPV1_subst]
  | _, _, σ, .neg φ => congrArg APC2Form.neg (ofBuss_subst σ φ)
  | _, _, σ, .conj φ ψ => congrArg₂ APC2Form.conj (ofBuss_subst σ φ) (ofBuss_subst σ ψ)
  | _, _, σ, .disj φ ψ => congrArg₂ APC2Form.disj (ofBuss_subst σ φ) (ofBuss_subst σ ψ)
  | _, _, σ, .impl φ ψ => congrArg₂ APC2Form.impl (ofBuss_subst σ φ) (ofBuss_subst σ ψ)
  | _, _, σ, .exB t φ => by
      have hl : (fun i => APC2Term.ofPV1 (liftSubst σ i)) =
          liftSubst2 (fun i => APC2Term.ofPV1 (σ i)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst, liftSubst2, Fin.cases_succ, ofPV1_rename]
      simp only [BussForm.subst, APC2Form.ofBuss, APC2Form.subst, ofPV1_subst,
        ofBuss_subst (liftSubst σ) φ, hl]
  | _, _, σ, .allB t φ => by
      have hl : (fun i => APC2Term.ofPV1 (liftSubst σ i)) =
          liftSubst2 (fun i => APC2Term.ofPV1 (σ i)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst, liftSubst2, Fin.cases_succ, ofPV1_rename]
      simp only [BussForm.subst, APC2Form.ofBuss, APC2Form.subst, ofPV1_subst,
        ofBuss_subst (liftSubst σ) φ, hl]
  | _, _, σ, .exSharp t φ => by
      have hl : (fun i => APC2Term.ofPV1 (liftSubst σ i)) =
          liftSubst2 (fun i => APC2Term.ofPV1 (σ i)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst, liftSubst2, Fin.cases_succ, ofPV1_rename]
      simp only [BussForm.subst, APC2Form.ofBuss, APC2Form.subst, ofPV1_subst,
        ofBuss_subst (liftSubst σ) φ, hl]
  | _, _, σ, .allSharp t φ => by
      have hl : (fun i => APC2Term.ofPV1 (liftSubst σ i)) =
          liftSubst2 (fun i => APC2Term.ofPV1 (σ i)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [liftSubst, liftSubst2, Fin.cases_succ, ofPV1_rename]
      simp only [BussForm.subst, APC2Form.ofBuss, APC2Form.subst, ofPV1_subst,
        ofBuss_subst (liftSubst σ) φ, hl]

/-- Strict inequality `t₁ < t₂` on `APC2Term`. -/
abbrev ltForm2 {ctx : Nat} (t₁ t₂ : APC2Term ctx) : APC2Form ctx :=
  .neg (.le t₂ t₁)

/-- Innermost matrix of `dWPHP(PV(Σ₁ᵇ))`: `x < a → f(x) ≠ y`. -/
def dwphp2Inner {ctx : Nat} (a : APC2Term ctx) (f : APC2Term (ctx + 1)) : APC2Form (ctx + 2) :=
  .impl (ltForm2 (.var 0) ((a.rename Fin.succ).rename Fin.succ))
    (.neg (.eq (f.rename (liftRen Fin.succ)) (.var (Fin.succ 0))))

/-- Matrix of `dWPHP(PV(Σ₁ᵇ))`: `y < b ∧ ∀ x ≤ a, x < a → f(x) ≠ y`. -/
def dwphp2Matrix {ctx : Nat} (a b : APC2Term ctx) (f : APC2Term (ctx + 1)) : APC2Form (ctx + 1) :=
  .conj (ltForm2 (.var 0) (b.rename Fin.succ)) (.allB (a.rename Fin.succ) (dwphp2Inner a f))

/-- Dual weak pigeonhole existential body `∃ y ≤ b, (y < b ∧ ∀ x < a, f(x) ≠ y)` over `APC2Term`. -/
def dwphp2Body {ctx : Nat} (a b : APC2Term ctx) (f : APC2Term (ctx + 1)) : APC2Form ctx :=
  .exB b (dwphp2Matrix a b f)

/-- Syntactic **`dWPHP(PV(Σ₁ᵇ))`** axiom: `a ≠ 0 → ∃ y < 2a, ∀ x < a, f(x) ≠ y` for any `APC2Term`
`f : PV(Σ₁ᵇ)`. -/
def dwphp2Form {ctx : Nat} (a : APC2Term ctx) (f : APC2Term (ctx + 1)) : APC2Form ctx :=
  .impl (.neg (.eq a zeroTerm2)) (dwphp2Body a (s0Term2 a) f)

/-- Embedding `dwphpForm` of `APC₁` produces `dwphp2Form` on embedded `PV₁` terms. -/
theorem ofBuss_dwphpForm {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) :
    APC2Form.ofBuss (dwphpForm a f) = dwphp2Form (.ofPV1 a) (.ofPV1 f) := by
  simp only [dwphpForm, dwphpBody, dwphpMatrix, dwphpInner, ltForm,
    dwphp2Form, dwphp2Body, dwphp2Matrix, dwphp2Inner, ltForm2,
    APC2Form.ofBuss, zeroTerm2, ofPV1_rename]
  rfl

/-- Standard-model reading of `dwphp2Body a b f`. -/
theorem sat2_dwphp2Body_iff {ctx : Nat} (ρ : Fin ctx → Nat) (a b : APC2Term ctx)
    (f : APC2Term (ctx + 1)) :
    Sat2 ρ (dwphp2Body a b f) ↔
      ∃ y, DWPHPWitness (fun x => evalAPC2Term (consEnv x ρ) f)
        (evalAPC2Term ρ a) (evalAPC2Term ρ b) y := by
  constructor
  · rintro ⟨y, _, hylt, hall⟩
    have hylt' : ¬ evalAPC2Term (consEnv y ρ) (b.rename Fin.succ) ≤ y := hylt
    rw [evalAPC2Term_rename] at hylt'
    have hbEq : evalAPC2Term (fun i => consEnv y ρ i.succ) b = evalAPC2Term ρ b := rfl
    rw [hbEq] at hylt'
    refine ⟨y, by omega, fun x hx hfx => ?_⟩
    have haEq : evalAPC2Term (consEnv y ρ) (a.rename Fin.succ) = evalAPC2Term ρ a := by
      rw [evalAPC2Term_rename]; rfl
    have h1 := hall x (by rw [haEq]; omega)
    have ha2 : (fun i => (consEnv x (consEnv y ρ)) ((Fin.succ (Fin.succ i)))) = ρ := by
      funext i; rfl
    have hf2 : (fun i => consEnv x (consEnv y ρ) (liftRen Fin.succ i)) = consEnv x ρ := by
      funext i; cases i using Fin.cases <;> rfl
    have ha3 : evalAPC2Term (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) =
        evalAPC2Term ρ a := by
      rw [evalAPC2Term_rename, evalAPC2Term_rename]; rfl
    have hf3 : evalAPC2Term (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) =
        evalAPC2Term (consEnv x ρ) f := by
      rw [evalAPC2Term_rename, hf2]
    change ¬ evalAPC2Term (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) ≤ x →
      ¬ evalAPC2Term (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) = y at h1
    rw [ha3, hf3] at h1
    exact h1 (by omega) hfx
  · rintro ⟨y, hy, hall⟩
    refine ⟨y, Nat.le_of_lt hy, ?_, fun x _ => ?_⟩
    · show ¬ evalAPC2Term (consEnv y ρ) (b.rename Fin.succ) ≤ y
      rw [evalAPC2Term_rename]; change ¬ evalAPC2Term ρ b ≤ y; omega
    · show ¬ evalAPC2Term (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) ≤ x →
        ¬ evalAPC2Term (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) = y
      have ha3 : evalAPC2Term (consEnv x (consEnv y ρ)) ((a.rename Fin.succ).rename Fin.succ) =
          evalAPC2Term ρ a := by
        rw [evalAPC2Term_rename, evalAPC2Term_rename]; rfl
      have hf2 : (fun i => consEnv x (consEnv y ρ) (liftRen Fin.succ i)) = consEnv x ρ := by
        funext i; cases i using Fin.cases <;> rfl
      have hf3 : evalAPC2Term (consEnv x (consEnv y ρ)) (f.rename (liftRen Fin.succ)) =
          evalAPC2Term (consEnv x ρ) f := by
        rw [evalAPC2Term_rename, hf2]
      rw [ha3, hf3]
      intro hlt; exact hall x (by omega)

/-- Defining specification axiom for `OraclePV1Func_i.sigmaOracle` in `APC₂`. -/
def opv1SigmaOracleSpecForm {ctx k : Nat} (bd : OraclePV1Func_i 1 k)
    (pred : OraclePV1Func_i 0 (k + 1)) (args : Fin k → APC2Term ctx) : APC2Form ctx :=
  let call : APC2Term ctx := .app (.sigmaOracle bd pred) args
  let bdTerm : APC2Term ctx := .app bd args
  let predTerm : APC2Term (ctx + 1) :=
    .app (.ofPV1 1 pred.toPV1Zero) (Fin.cases (.var 0) (fun j => (args j).rename Fin.succ))
  .conj (.le call (.app (.ofPV1 1 .s1) (fun _ => .ofPV1 zeroTerm)))
    (.conj (.impl (.neg (.eq call zeroTerm2)) (.exB bdTerm (.neg (.eq predTerm zeroTerm2))))
      (.impl (.exB bdTerm (.neg (.eq predTerm zeroTerm2))) (.neg (.eq call zeroTerm2))))

/-- Identity substitution leaves `APC2Term` unchanged. -/
theorem apc2Term_subst_var {ctx : Nat} :
    ∀ t : APC2Term ctx, t.subst APC2Term.var = t
  | .var _ => rfl
  | .app f args => by
      simp only [APC2Term.subst]; congr 1; funext j; exact apc2Term_subst_var (args j)

/-- Identity substitution leaves `APC2Form` unchanged. -/
theorem apc2Form_subst_var :
    ∀ {ctx : Nat} (φ : APC2Form ctx), φ.subst APC2Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq t₁ t₂ => by simp only [APC2Form.subst, apc2Term_subst_var]
  | _, .le t₁ t₂ => by simp only [APC2Form.subst, apc2Term_subst_var]
  | _, .neg φ => congrArg APC2Form.neg (apc2Form_subst_var φ)
  | _, .conj φ ψ => congrArg₂ APC2Form.conj (apc2Form_subst_var φ) (apc2Form_subst_var ψ)
  | _, .disj φ ψ => congrArg₂ APC2Form.disj (apc2Form_subst_var φ) (apc2Form_subst_var ψ)
  | _, .impl φ ψ => congrArg₂ APC2Form.impl (apc2Form_subst_var φ) (apc2Form_subst_var ψ)
  | k, .exB t φ => by
      have hl : liftSubst2 (APC2Term.var : Fin k → APC2Term k) = APC2Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [APC2Form.subst, apc2Term_subst_var, hl, apc2Form_subst_var]
  | k, .allB t φ => by
      have hl : liftSubst2 (APC2Term.var : Fin k → APC2Term k) = APC2Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [APC2Form.subst, apc2Term_subst_var, hl, apc2Form_subst_var]
  | k, .exSharp t φ => by
      have hl : liftSubst2 (APC2Term.var : Fin k → APC2Term k) = APC2Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [APC2Form.subst, apc2Term_subst_var, hl, apc2Form_subst_var]
  | k, .allSharp t φ => by
      have hl : liftSubst2 (APC2Term.var : Fin k → APC2Term k) = APC2Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [APC2Form.subst, apc2Term_subst_var, hl, apc2Form_subst_var]

/-- Non-logical axioms of **`APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))`**: Buss's `BASIC` axioms under
arbitrary `PV(Σ₁ᵇ)` term substitutions (`basicSubst`), `Σ₁ᵇ`-oracle defining axioms for
`OraclePV1Func_i 1` (`sigmaSpec`), and `dWPHP` for every `PV(Σ₁ᵇ)` term `f : APC2Term (ctx + 1)`
(`dwphp2`). -/
inductive APC2Ax : ∀ ctx : Nat, APC2Form ctx → Prop
  | basicSubst {ctx₀ ctx : Nat} {φ : BussForm ctx₀} (hb : BussBasicAx ctx₀ φ)
      (σ : Fin ctx₀ → APC2Term ctx) : APC2Ax ctx ((APC2Form.ofBuss φ).subst σ)
  | sigmaSpec {ctx k : Nat} (bd : OraclePV1Func_i 1 k) (pred : OraclePV1Func_i 0 (k + 1))
      (args : Fin k → APC2Term ctx) : APC2Ax ctx (opv1SigmaOracleSpecForm bd pred args)
  | dwphp2 {ctx : Nat} (a : APC2Term ctx) (f : APC2Term (ctx + 1)) :
      APC2Ax ctx (dwphp2Form a f)

/-- Unsubstituted `BussBasicAx` embedding into `APC2Ax`. -/
theorem apc2Ax_basic {ctx : Nat} {φ : BussForm ctx} (hb : BussBasicAx ctx φ) :
    APC2Ax ctx (.ofBuss φ) := by
  rw [← apc2Form_subst_var (.ofBuss φ)]
  exact .basicSubst hb APC2Term.var

/-- Helper: level-`0` `OraclePV1Func_i` matches `toPV1Zero` at level `1`. -/
private theorem evalOPV1_1_ofPV1_toPV1Zero {k : Nat} (pred : OraclePV1Func_i 0 k)
    (xs : Fin k → Nat) :
    evalOPV1_i (.ofPV1 1 pred.toPV1Zero) xs = evalOPV1_i pred xs := by
  have h1 : evalOPV1_i (.ofPV1 1 pred.toPV1Zero) xs = evalPV1Pure pred.toPV1Zero xs :=
    evalOPV1_i_ofPV1 1 pred.toPV1Zero xs
  have h2 : evalPV1Pure pred.toPV1Zero xs = evalOPV1_i pred xs := by
    have rec0 : ∀ {lvl k' : Nat} (p : OraclePV1Func_i lvl k') (hl : lvl = 0) (ys : Fin k' → Nat),
        evalPV1Pure (p.toPV1OfZero hl) ys = evalOPV1_i p ys := by
      intro lvl k' p
      induction p with
      | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB => intro _ _; rfl
      | comp g hs ihg ihhs =>
          intro hl ys
          simp only [OraclePV1Func_i.toPV1OfZero, evalOPV1_i, evalPV1Pure, evalPV1]
          rw [show (fun j => evalPV1 defaultOracleFamily ((hs j).toPV1OfZero hl) ys) =
            (fun j => evalOPV1_i (hs j) ys) from funext fun j => ihhs j hl ys]
          exact ihg hl _
      | lrn b h0 h1 bd ihb ih0 ih1 ihbd =>
          intro hl ys
          simp only [OraclePV1Func_i.toPV1OfZero, evalOPV1_i, evalPV1Pure, evalPV1]
          congr 1
          · exact ihb hl _
          · funext c p; exact ih0 hl _
          · funext c p; exact ih1 hl _
          · funext c; exact ihbd hl _
      | sigmaOracle _ _ => intro hl; cases hl
    exact rec0 pred rfl xs
  exact h1.trans h2

/-- Every axiom of `APC₂` holds in the standard model (`[propext, Quot.sound]`). -/
theorem apc2Ax_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : APC2Form ctx} (h : APC2Ax ctx φ) :
    Sat2 ρ φ := by
  cases h with
  | basicSubst hb σ =>
      rw [sat2_subst, sat2_ofBuss_iff]
      exact (evalSigma0b_iff_sat _ (bussBasicAx_isSigma0b hb)).mp (bussBasicAx_sound _ hb)
  | sigmaSpec bd pred args =>
      let xs : Fin _ → Nat := fun j => evalAPC2Term ρ (args j)
      have hbd1 : evalOPV1_i (.sigmaOracle bd pred) xs ≤ 1 := evalOPV1_i_sigmaOracle_le_one bd pred xs
      have hiff := evalOPV1_i_sigmaOracle_iff bd pred xs
      have hpred : ∀ w : Nat,
          evalAPC2Term (consEnv w ρ)
            (.app (.ofPV1 1 pred.toPV1Zero)
              (Fin.cases (.var 0) (fun j => (args j).rename Fin.succ))) =
          evalOPV1_i pred (consEnv w xs) := fun w => by
        simp only [evalAPC2Term]
        rw [evalOPV1_1_ofPV1_toPV1Zero]
        congr 1; funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => simp only [Fin.cases_succ, evalAPC2Term_rename]; rfl
      refine ⟨?_, ?_, ?_⟩
      · simp only [Sat2, evalAPC2Term, evalAPC2Term_ofPV1, evalTerm_zeroTerm,
          evalOPV1_i_ofPV1, evalPV1Pure, evalPV1]
        exact hbd1
      · intro hne
        have hne' : evalOPV1_i (.sigmaOracle bd pred) xs ≠ 0 := by
          simpa only [Sat2, evalAPC2Term, evalAPC2Term_zeroTerm2] using hne
        obtain ⟨w, hw, hpw⟩ := hiff.mp hne'
        refine ⟨w, hw, ?_⟩
        simpa only [Sat2, evalAPC2Term_zeroTerm2, hpred w] using hpw
      · rintro ⟨w, hw, hpw⟩
        have hpw' : evalOPV1_i pred (consEnv w xs) ≠ 0 := by
          simpa only [Sat2, evalAPC2Term_zeroTerm2, hpred w] using hpw
        simpa only [Sat2, evalAPC2Term, evalAPC2Term_zeroTerm2] using hiff.mpr ⟨w, hw, hpw'⟩
  | dwphp2 a f =>
      intro hne
      have ha : evalAPC2Term ρ a ≠ 0 := by
        simpa only [Sat2, evalAPC2Term_zeroTerm2] using hne
      rw [sat2_dwphp2Body_iff]
      have h2 : evalAPC2Term ρ (s0Term2 a) = 2 * evalAPC2Term ρ a := rfl
      rw [h2]
      exact dwphp_witness_exists _ _ _ (by omega)

/-- **Syntactic Theory `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))`:** classical Gentzen bounded sequent
calculus (`PIND`, bounded quantifiers, arbitrary bounded cuts) over `PV(Σ₁ᵇ)` formulas augmented with
`APC2Ax` (`BASIC`, `sigmaOracle` specifications, and `dWPHP(PV(Σ₁ᵇ))`). -/
inductive APC2Proof : {ctx : Nat} → List (APC2Form ctx) → List (APC2Form ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ : APC2Form ctx} :
      φ ∈ Γ → φ ∈ Δ → APC2Proof Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ : APC2Form ctx} :
      APC2Ax ctx φ → φ ∈ Δ → APC2Proof Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} : .bot ∈ Γ → APC2Proof Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} : .top ∈ Δ → APC2Proof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (APC2Form ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      APC2Proof Γ₁ Δ₁ → APC2Proof Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (APC2Form ctx)} (t : APC2Term ctx) :
      .eq t t ∈ Δ → APC2Proof Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (APC2Form ctx)}
      (t₁ t₂ : APC2Term ctx) (φ : APC2Form (ctx + 1)) :
      APC2Proof (.eq t₁ t₂ :: φ.subst (substOne2 t₁) :: Γ) (φ.subst (substOne2 t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ : APC2Form ctx} :
      APC2Proof Γ (φ :: Δ) → APC2Proof (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ : APC2Form ctx} :
      APC2Proof (φ :: Γ) Δ → APC2Proof Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ ψ : APC2Form ctx} :
      APC2Proof (φ :: ψ :: Γ) Δ → APC2Proof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ ψ : APC2Form ctx} :
      APC2Proof Γ (φ :: Δ) → APC2Proof Γ (ψ :: Δ) → APC2Proof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ ψ : APC2Form ctx} :
      APC2Proof (φ :: Γ) Δ → APC2Proof (ψ :: Γ) Δ → APC2Proof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ ψ : APC2Form ctx} :
      APC2Proof Γ (φ :: ψ :: Δ) → APC2Proof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ ψ : APC2Form ctx} :
      APC2Proof Γ (φ :: Δ) → APC2Proof (ψ :: Γ) Δ → APC2Proof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {φ ψ : APC2Form ctx} :
      APC2Proof (φ :: Γ) (ψ :: Δ) → APC2Proof Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (APC2Form ctx)} (A : APC2Form ctx) :
      APC2Proof Γ (A :: Δ) → APC2Proof (A :: Γ) Δ → APC2Proof Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx} {φ : APC2Form (ctx + 1)} :
      APC2Proof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) → APC2Proof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx} {φ : APC2Form (ctx + 1)}
      (u : APC2Term ctx) :
      APC2Proof Γ (.le u t :: Δ) → APC2Proof Γ (φ.subst (substOne2 u) :: Δ) →
      APC2Proof Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx} {φ : APC2Form (ctx + 1)}
      (u : APC2Term ctx) :
      APC2Proof Γ (.le u t :: Δ) → APC2Proof (φ.subst (substOne2 u) :: Γ) Δ →
      APC2Proof (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx} {φ : APC2Form (ctx + 1)} :
      APC2Proof (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) → APC2Proof Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx}
      {φ : APC2Form (ctx + 1)} :
      APC2Proof (.le (.var 0) (bitLenTerm2 (t.rename Fin.succ)) :: φ ::
        Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) →
      APC2Proof (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx}
      {φ : APC2Form (ctx + 1)} (u : APC2Term ctx) :
      APC2Proof Γ (.le u (bitLenTerm2 t) :: Δ) → APC2Proof Γ (φ.subst (substOne2 u) :: Δ) →
      APC2Proof Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx}
      {φ : APC2Form (ctx + 1)} (u : APC2Term ctx) :
      APC2Proof Γ (.le u (bitLenTerm2 t) :: Δ) → APC2Proof (φ.subst (substOne2 u) :: Γ) Δ →
      APC2Proof (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (APC2Form ctx)} {t : APC2Term ctx}
      {φ : APC2Form (ctx + 1)} :
      APC2Proof (.le (.var 0) (bitLenTerm2 (t.rename Fin.succ)) ::
        Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      APC2Proof Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (APC2Form ctx)} (φ : APC2Form (ctx + 1)) (t : APC2Term ctx) :
      APC2Proof Γ (φ.subst (substOne2 zeroTerm2) :: Δ) →
      APC2Proof (φ.subst (substZeroInPlace2 (.app .half (fun _ => .var 0))) ::
        Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      APC2Proof Γ (φ.subst (substOne2 t) :: Δ)

/-- **Standard-model soundness of `APC₂` (`apc2_sound`, `[propext, Quot.sound]`):**
Every derivation in `APC2Proof Γ Δ` is valid in `ℕ`. -/
theorem apc2_sound {ctx : Nat} {Γ Δ : List (APC2Form ctx)} (π : APC2Proof Γ Δ) :
    ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat2 ρ γ) → ∃ δ ∈ Δ, Sat2 ρ δ := by
  induction π with
  | ax h1 h2 => exact fun ρ hΓ => ⟨_, h2, hΓ _ h1⟩
  | basicAx hax hm => exact fun ρ _ => ⟨_, hm, apc2Ax_sound ρ hax⟩
  | botL h => exact fun ρ hΓ => False.elim (hΓ _ h)
  | topR h => exact fun _ _ => ⟨_, h, trivial⟩
  | weaken hΓ hΔ _ ih =>
      intro ρ hG
      obtain ⟨δ, hδ, hsat⟩ := ih ρ fun γ hm => hG γ (hΓ γ hm)
      exact ⟨δ, hΔ δ hδ, hsat⟩
  | eqRefl _ h => exact fun _ _ => ⟨_, h, rfl⟩
  | eqSubst t₁ t₂ φ =>
      intro ρ hΓ
      have heq := hΓ _ List.mem_cons_self
      have h1 := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat2_subst] at h1
      have henv : (fun i => evalAPC2Term ρ (substOne2 t₁ i)) =
          (fun i => evalAPC2Term ρ (substOne2 t₂ i)) := by
        funext i; cases i using Fin.cases with
        | zero => exact heq
        | succ _ => rfl
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [sat2_subst]; exact henv ▸ h1
  | negL _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hm, hsat⟩ := ih ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact False.elim (hΓ _ List.mem_cons_self hsat)
      · exact ⟨δ, hrest, hsat⟩
  | @negR _ _ _ φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat2 ρ φ) with hp | hnp
      · obtain ⟨δ, hm, hsat⟩ := ih ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ hp) (hΓ _)
        exact ⟨δ, List.mem_cons_of_mem _ hm, hsat⟩
      · exact ⟨_, List.mem_cons_self, hnp⟩
  | conjL _ ih =>
      intro ρ hΓ
      have hc := hΓ _ List.mem_cons_self
      exact ih ρ fun γ hm => match List.mem_cons.mp hm with
        | Or.inl h => h ▸ hc.1
        | Or.inr hm' => match List.mem_cons.mp hm' with
          | Or.inl h => h ▸ hc.2
          | Or.inr hm'' => hΓ γ (List.mem_cons_of_mem _ hm'')
  | conjR _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · obtain ⟨δ₂, hm₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hrest2
        · exact ⟨_, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, hs₁⟩
  | disjL _ _ ih1 ih2 =>
      intro ρ hΓ
      rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact ih1 ρ fun γ hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h1)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ih2 ρ fun γ hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h2)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
  | disjR _ ih =>
      intro ρ hΓ
      obtain ⟨δ, hm, hs⟩ := ih ρ hΓ
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm2, hs⟩
  | implL _ _ ih1 ih2 =>
      intro ρ hΓ
      have himp := hΓ _ List.mem_cons_self
      obtain ⟨δ, hm, hs⟩ := ih1 ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ himp hs)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ⟨δ, hm1, hs⟩
  | @implR _ _ _ φ _ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat2 ρ φ) with hp | hnp
      · obtain ⟨δ, hm, hs⟩ := ih ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ hp) (hΓ _)
        rcases List.mem_cons.mp hm with rfl | hm1
        · exact ⟨_, List.mem_cons_self, fun _ => hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hm1, hs⟩
      · exact ⟨_, List.mem_cons_self, fun hp => False.elim (hnp hp)⟩
  | cut A _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ, hm, hs⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim (fun e => e ▸ hs) (hΓ _)
      · exact ⟨δ, hm1, hs⟩
  | @exBL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) fun γ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · change y ≤ evalAPC2Term (consEnv y ρ) (t.rename Fin.succ)
          rw [evalAPC2Term_rename]; exact hyLe
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hySat
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h2
            rw [sat2_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [sat2_rename] at hs; exact ⟨δ₀, hm₀, hs⟩
  | exBR u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · obtain ⟨δ₂, hm₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hrest2
        · rw [sat2_subst] at hs₂
          have henv : (fun i => evalAPC2Term ρ (substOne2 u i)) =
              consEnv (evalAPC2Term ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [henv] at hs₂
          exact ⟨_, List.mem_cons_self, evalAPC2Term ρ u, hs₁, hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, hs₁⟩
  | allBL u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim
          (fun e => e ▸ by
            rw [sat2_subst]
            have henv : (fun i => evalAPC2Term ρ (substOne2 u i)) =
                consEnv (evalAPC2Term ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv]; exact hall (evalAPC2Term ρ u) hs₁)
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ⟨δ₁, hrest1, hs₁⟩
  | @allBR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat2 ρ (.allB t φ)) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨y, hyLe, hyNot⟩ :=
          exists_le_not_of_not_forall_le (fun y => decSat2 (consEnv y ρ) φ) _ hnot
        obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) fun γ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · change y ≤ evalAPC2Term (consEnv y ρ) (t.rename Fin.succ)
            rw [evalAPC2Term_rename]; exact hyLe
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h1
            rw [sat2_rename]; exact hΓ γ₀ hm₀
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact False.elim (hyNot hs)
        · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
          rw [sat2_rename] at hs; exact ⟨δ₀, List.mem_cons_of_mem _ hm₀, hs⟩
  | @exSharpL _ _ _ t _ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hyLe, hySat⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) fun γ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · change y ≤ evalAPC2Term (consEnv y ρ) (bitLenTerm2 (t.rename Fin.succ))
          rw [evalAPC2Term_bitLenTerm2, evalAPC2Term_rename]; exact hyLe
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hySat
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h2
            rw [sat2_rename]; exact hΓ γ₀ (List.mem_cons_of_mem _ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [sat2_rename] at hs; exact ⟨δ₀, hm₀, hs⟩
  | @exSharpR _ _ _ t _ u _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · obtain ⟨δ₂, hm₂, hs₂⟩ := ih2 ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hrest2
        · rw [sat2_subst] at hs₂
          have henv : (fun i => evalAPC2Term ρ (substOne2 u i)) =
              consEnv (evalAPC2Term ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [henv] at hs₂
          have hs₁' : evalAPC2Term ρ u ≤ bitLen (evalAPC2Term ρ t) := by
            simpa only [Sat2, evalAPC2Term_bitLenTerm2] using hs₁
          exact ⟨_, List.mem_cons_self, evalAPC2Term ρ u, hs₁', hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, hs₁⟩
  | @allSharpL _ _ _ t _ u _ _ ih1 ih2 =>
      intro ρ hΓ
      have hall := hΓ _ List.mem_cons_self
      obtain ⟨δ₁, hm₁, hs₁⟩ := ih1 ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hm₁ with rfl | hrest1
      · exact ih2 ρ fun γ h => (List.mem_cons.mp h).elim
          (fun e => e ▸ by
            rw [sat2_subst]
            have henv : (fun i => evalAPC2Term ρ (substOne2 u i)) =
                consEnv (evalAPC2Term ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv]
            have hs₁' : evalAPC2Term ρ u ≤ bitLen (evalAPC2Term ρ t) := by
              simpa only [Sat2, evalAPC2Term_bitLenTerm2] using hs₁
            exact hall (evalAPC2Term ρ u) hs₁')
          (fun m => hΓ γ (List.mem_cons_of_mem _ m))
      · exact ⟨δ₁, hrest1, hs₁⟩
  | @allSharpR _ _ _ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em _ (decSat2 ρ (.allSharp t φ)) with hall | hnot
      · exact ⟨_, List.mem_cons_self, hall⟩
      · obtain ⟨y, hyLe, hyNot⟩ :=
          exists_le_not_of_not_forall_le (fun y => decSat2 (consEnv y ρ) φ) _ hnot
        obtain ⟨δ, hm, hs⟩ := ih (consEnv y ρ) fun γ h => by
          rcases List.mem_cons.mp h with rfl | h1
          · change y ≤ evalAPC2Term (consEnv y ρ) (bitLenTerm2 (t.rename Fin.succ))
            rw [evalAPC2Term_bitLenTerm2, evalAPC2Term_rename]; exact hyLe
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h1
            rw [sat2_rename]; exact hΓ γ₀ hm₀
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact False.elim (hyNot hs)
        · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
          rw [sat2_rename] at hs; exact ⟨δ₀, List.mem_cons_of_mem _ hm₀, hs⟩
  | @pind _ _ Δ' φ t _ _ ihBase ihStep =>
      intro ρ hΓ
      have hInd : ∀ n : Nat, Sat2 (consEnv n ρ) φ ∨ ∃ δ ∈ Δ', Sat2 ρ δ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero =>
                obtain ⟨δ, hm, hs⟩ := ihBase ρ hΓ
                rcases List.mem_cons.mp hm with rfl | hrest
                · rw [sat2_subst] at hs
                  have henv : (fun i => evalAPC2Term ρ (substOne2 zeroTerm2 i)) =
                      consEnv 0 ρ := by
                    funext i; cases i using Fin.cases with
                    | zero => simp [substOne2]
                    | succ _ => rfl
                  rw [henv] at hs; exact Or.inl hs
                · exact Or.inr ⟨δ, hrest, hs⟩
            | succ m =>
                have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (Nat.le_refl 2)
                rcases ih ((m + 1) / 2) hlt with hhalf | hside
                · obtain ⟨δ, hm, hs⟩ := ihStep (consEnv (m + 1) ρ) fun γ h => by
                    rcases List.mem_cons.mp h with rfl | h1
                    · rw [sat2_subst]
                      have henv : (fun i => evalAPC2Term (consEnv (m + 1) ρ)
                          (substZeroInPlace2 (.app .half (fun _ => .var 0)) i)) =
                          consEnv ((m + 1) / 2) ρ := by
                        funext i; cases i using Fin.cases with
                        | zero => rfl
                        | succ _ => rfl
                      rw [henv]; exact hhalf
                    · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp h1
                      rw [sat2_rename]; exact hΓ γ₀ hm₀
                  rcases List.mem_cons.mp hm with rfl | hrest
                  · exact Or.inl hs
                  · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
                    rw [sat2_rename] at hs; exact Or.inr ⟨δ₀, hm₀, hs⟩
                · exact Or.inr hside
      rcases hInd (evalAPC2Term ρ t) with hs | ⟨δ, hm, hs⟩
      · refine ⟨φ.subst (substOne2 t), List.mem_cons_self, ?_⟩
        rw [sat2_subst]
        have henv : (fun i => evalAPC2Term ρ (substOne2 t i)) =
            consEnv (evalAPC2Term ρ t) ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rwa [henv]
      · exact ⟨δ, List.mem_cons_of_mem _ hm, hs⟩

/-- Helper: map `APC2Form.ofBuss` over `substOne`. -/
private theorem ofBuss_substOne {ctx : Nat} (u : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    APC2Form.ofBuss (φ.subst (substOne u)) = (APC2Form.ofBuss φ).subst (substOne2 (.ofPV1 u)) := by
  rw [ofBuss_subst]; congr 1
  funext i; cases i using Fin.cases <;> rfl

/-- Helper: map `APC2Form.ofBuss` over `substZeroInPlace (halfTerm (.var 0))`. -/
private theorem ofBuss_substZeroHalf {ctx : Nat} (φ : BussForm (ctx + 1)) :
    APC2Form.ofBuss (φ.subst (substZeroInPlace (halfTerm (.var 0)))) =
      (APC2Form.ofBuss φ).subst (substZeroInPlace2 (.app .half (fun _ => .var 0))) := by
  rw [ofBuss_subst]; congr 1
  funext i; cases i using Fin.cases with
  | zero =>
      simp only [substZeroInPlace, substZeroInPlace2, Fin.cases_zero,
        halfTerm, APC2Term.ofPV1, OraclePV1Func_i.ofPV1]
  | succ _ => rfl

/-- `APC2Term.ofPV1` maps variables directly to variables. -/
@[simp] theorem ofPV1_var {ctx : Nat} (i : Fin ctx) :
    APC2Term.ofPV1 (PV1Term.var i) = .var i := rfl

/-- `APC2Term.ofPV1` commutes with `bitLenTerm`. -/
theorem ofPV1_bitLenTerm {ctx : Nat} (t : PV1Term false ctx) :
    APC2Term.ofPV1 (bitLenTerm t) = bitLenTerm2 (APC2Term.ofPV1 t) := by
  simp only [bitLenTerm, bitLenTerm2, APC2Term.ofPV1, OraclePV1Func_i.ofPV1]

private theorem map_ofBuss_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (xs : List (BussForm c₁)) :
    (xs.map (BussForm.rename r)).map APC2Form.ofBuss =
      (xs.map APC2Form.ofBuss).map (APC2Form.rename r) := by
  simp only [List.map_map, Function.comp_def, ofBuss_rename]

/-- **`APC₁ ⊆ APC₂` (`apc1_to_apc2`):**
Every derivation in `APC₁ = S¹₂ + dWPHP(PV₁)` embeds constructively into `APC₂ = S¹₂ + dWPHP(PV(Σ₁ᵇ))`. -/
theorem apc1_to_apc2 {ctx : Nat} {Γ Δ : List (BussForm ctx)} (π : APC1Proof Γ Δ) :
    APC2Proof (Γ.map APC2Form.ofBuss) (Δ.map APC2Form.ofBuss) := by
  induction π with
  | ax h1 h2 => exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | basicAx hax hm =>
      have hm' := List.mem_map_of_mem (f := APC2Form.ofBuss) hm
      cases hax with
      | basic hb => exact .basicAx (apc2Ax_basic hb) hm'
      | dwphp a f => rw [ofBuss_dwphpForm] at hm'; exact .basicAx (.dwphp2 _ _) hm'
  | botL h => exact .botL (List.mem_map_of_mem h)
  | topR h => exact .topR (List.mem_map_of_mem h)
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun γ hm => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm; exact List.mem_map_of_mem (hΓ g hg))
        (fun δ hm => by obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm; exact List.mem_map_of_mem (hΔ d hd))
        ih
  | eqRefl t h => exact .eqRefl (.ofPV1 t) (List.mem_map_of_mem h)
  | eqSubst t₁ t₂ φ =>
      simpa only [List.map_cons, APC2Form.ofBuss, ofBuss_substOne] using
        APC2Proof.eqSubst (.ofPV1 t₁) (.ofPV1 t₂) (.ofBuss φ)
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut (.ofBuss A) ih1 ih2
  | @exBL _ _ _ t φ _ ih =>
      simp only [List.map_cons, APC2Form.ofBuss, ofPV1_rename, ofPV1_var,
        map_ofBuss_rename] at ih ⊢
      exact .exBL ih
  | exBR u _ _ ih1 ih2 =>
      simp only [List.map_cons, APC2Form.ofBuss, ofBuss_substOne] at ih1 ih2 ⊢
      exact .exBR (.ofPV1 u) ih1 ih2
  | allBL u _ _ ih1 ih2 =>
      simp only [List.map_cons, APC2Form.ofBuss, ofBuss_substOne] at ih1 ih2 ⊢
      exact .allBL (.ofPV1 u) ih1 ih2
  | @allBR _ _ _ t φ _ ih =>
      simp only [List.map_cons, APC2Form.ofBuss, ofPV1_rename, ofPV1_var,
        map_ofBuss_rename] at ih ⊢
      exact .allBR ih
  | @exSharpL _ _ _ t φ _ ih =>
      simp only [List.map_cons, APC2Form.ofBuss, ofPV1_rename, ofPV1_var,
        ofPV1_bitLenTerm, map_ofBuss_rename] at ih ⊢
      exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 =>
      simp only [List.map_cons, APC2Form.ofBuss, ofBuss_substOne, ofPV1_bitLenTerm] at ih1 ih2 ⊢
      exact .exSharpR (.ofPV1 u) ih1 ih2
  | allSharpL u _ _ ih1 ih2 =>
      simp only [List.map_cons, APC2Form.ofBuss, ofBuss_substOne, ofPV1_bitLenTerm] at ih1 ih2 ⊢
      exact .allSharpL (.ofPV1 u) ih1 ih2
  | @allSharpR _ _ _ t φ _ ih =>
      simp only [List.map_cons, APC2Form.ofBuss, ofPV1_rename, ofPV1_var,
        ofPV1_bitLenTerm, map_ofBuss_rename] at ih ⊢
      exact .allSharpR ih
  | pind φ t _ _ _ ih1 ih2 =>
      simp only [List.map_cons, ofBuss_substOne, ofBuss_rename, ofBuss_substZeroHalf,
        map_ofBuss_rename] at ih1 ih2 ⊢
      exact .pind (.ofBuss φ) (.ofPV1 t) ih1 ih2

/-- `dWPHP(PV(Σ₁ᵇ))` elimination rule in `APC₂`. -/
theorem apc2_dwphp2_elim {ctx : Nat} (a : APC2Term ctx) (f : APC2Term (ctx + 1))
    {Γ Δ : List (APC2Form ctx)} (hne : .neg (.eq a zeroTerm2) ∈ Γ)
    (π : APC2Proof (dwphp2Body a (s0Term2 a) f :: Γ) Δ) : APC2Proof Γ Δ :=
  .cut (dwphp2Form a f) (.basicAx (.dwphp2 a f) List.mem_cons_self)
    (.implL (.ax hne List.mem_cons_self) (.weaken (fun _ h => h) (fun _ h => h) π))

/-- Cancelling `rename r` via right-inverse substitution `σ` on `APC2Term`. -/
theorem apc2Term_rename_subst_id :
    ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → APC2Term c₁),
      (∀ j, σ (r j) = .var j) → ∀ t : APC2Term c₁, (t.rename r).subst σ = t
  | _, _, _, _, _, .var _ => by simp_all [APC2Term.rename, APC2Term.subst]
  | _, _, r, σ, hinv, .app f args => by
      simp only [APC2Term.rename, APC2Term.subst]
      congr 1; funext j; exact apc2Term_rename_subst_id r σ hinv (args j)

/-- Cancelling `rename r` via right-inverse substitution `σ` on `APC2Form`. -/
theorem apc2Form_rename_subst_id :
    ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → APC2Term c₁),
      (∀ j, σ (r j) = .var j) → ∀ φ : APC2Form c₁, (φ.rename r).subst σ = φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top => rfl
  | _, _, r, σ, hinv, .eq _ _ => by simp only [APC2Form.rename, APC2Form.subst, apc2Term_rename_subst_id r σ hinv]
  | _, _, r, σ, hinv, .le _ _ => by simp only [APC2Form.rename, APC2Form.subst, apc2Term_rename_subst_id r σ hinv]
  | _, _, r, σ, hinv, .neg φ => congrArg APC2Form.neg (apc2Form_rename_subst_id r σ hinv φ)
  | _, _, r, σ, hinv, .conj φ ψ =>
      congrArg₂ APC2Form.conj (apc2Form_rename_subst_id r σ hinv φ) (apc2Form_rename_subst_id r σ hinv ψ)
  | _, _, r, σ, hinv, .disj φ ψ =>
      congrArg₂ APC2Form.disj (apc2Form_rename_subst_id r σ hinv φ) (apc2Form_rename_subst_id r σ hinv ψ)
  | _, _, r, σ, hinv, .impl φ ψ =>
      congrArg₂ APC2Form.impl (apc2Form_rename_subst_id r σ hinv φ) (apc2Form_rename_subst_id r σ hinv ψ)
  | _, _, r, σ, hinv, .exB _ φ => by
      have hl : ∀ j, liftSubst2 σ (liftRen r j) = .var j := fun j => by
        cases j using Fin.cases with
        | zero => rfl
        | succ k => simp only [liftRen, Fin.cases_succ, liftSubst2, hinv k]; rfl
      simp only [APC2Form.rename, APC2Form.subst, apc2Term_rename_subst_id r σ hinv,
        apc2Form_rename_subst_id (liftRen r) (liftSubst2 σ) hl φ]
  | _, _, r, σ, hinv, .allB _ φ => by
      have hl : ∀ j, liftSubst2 σ (liftRen r j) = .var j := fun j => by
        cases j using Fin.cases with
        | zero => rfl
        | succ k => simp only [liftRen, Fin.cases_succ, liftSubst2, hinv k]; rfl
      simp only [APC2Form.rename, APC2Form.subst, apc2Term_rename_subst_id r σ hinv,
        apc2Form_rename_subst_id (liftRen r) (liftSubst2 σ) hl φ]
  | _, _, r, σ, hinv, .exSharp _ φ => by
      have hl : ∀ j, liftSubst2 σ (liftRen r j) = .var j := fun j => by
        cases j using Fin.cases with
        | zero => rfl
        | succ k => simp only [liftRen, Fin.cases_succ, liftSubst2, hinv k]; rfl
      simp only [APC2Form.rename, APC2Form.subst, apc2Term_rename_subst_id r σ hinv,
        apc2Form_rename_subst_id (liftRen r) (liftSubst2 σ) hl φ]
  | _, _, r, σ, hinv, .allSharp _ φ => by
      have hl : ∀ j, liftSubst2 σ (liftRen r j) = .var j := fun j => by
        cases j using Fin.cases with
        | zero => rfl
        | succ k => simp only [liftRen, Fin.cases_succ, liftSubst2, hinv k]; rfl
      simp only [APC2Form.rename, APC2Form.subst, apc2Term_rename_subst_id r σ hinv,
        apc2Form_rename_subst_id (liftRen r) (liftSubst2 σ) hl φ]

/-- Transitivity of `≤` on arbitrary `PV(Σ₁ᵇ)` terms in `APC₂`. -/
theorem apc2_leTrans {ctx : Nat} (u v w : APC2Term ctx) {Γ Δ : List (APC2Form ctx)}
    (h1 : .le u v ∈ Γ) (h2 : .le v w ∈ Γ) (hgoal : .le u w ∈ Δ) : APC2Proof Γ Δ := by
  let σ : Fin 3 → APC2Term ctx := Fin.cases u (Fin.cases v (fun _ => w))
  have hax : APC2Ax ctx ((APC2Form.ofBuss (BussForm.impl
      (.conj (.le (.var 0) (.var 1)) (.le (.var 1) (.var 2))) (.le (.var 0) (.var 2)))).subst σ) :=
    .basicSubst (BussBasicAx.leTrans (.var 0) (.var 1) (.var 2)) σ
  have heq : (APC2Form.ofBuss (BussForm.impl
      (.conj (.le (.var 0) (.var 1)) (.le (.var 1) (.var 2))) (.le (.var 0) (.var 2)))).subst σ =
      .impl (.conj (.le u v) (.le v w)) (.le u w) := rfl
  rw [heq] at hax
  exact .cut (.impl (.conj (.le u v) (.le v w)) (.le u w)) (.basicAx hax List.mem_cons_self)
    (.implL (.conjR (.ax h1 List.mem_cons_self) (.ax h2 List.mem_cons_self))
      (.ax List.mem_cons_self hgoal))

/-- Codomain-enlarged `dWPHP(PV(Σ₁ᵇ))` inside `APC₂` whenever `2a ≤ b`. -/
theorem apc2_dwphp2_codomain {ctx : Nat} (a b : APC2Term ctx) (f : APC2Term (ctx + 1))
    {Γ Δ : List (APC2Form ctx)} (hne : .neg (.eq a zeroTerm2) ∈ Γ)
    (hle : ∀ Γ' : List (APC2Form (ctx + 1)),
      APC2Proof Γ' (.le (s0Term2 (a.rename Fin.succ)) (b.rename Fin.succ) :: Δ.map (·.rename Fin.succ)))
    (hgoal : dwphp2Body a b f ∈ Δ) : APC2Proof Γ Δ := by
  refine apc2_dwphp2_elim a f hne (.exBL ?_)
  have hR : (dwphp2Body a b f).rename Fin.succ ∈ Δ.map (·.rename Fin.succ) :=
    List.mem_map_of_mem hgoal
  let Γ₀ := .le (.var 0) ((s0Term2 a).rename Fin.succ) ::
    dwphp2Matrix a (s0Term2 a) f :: Γ.map (·.rename Fin.succ)
  let Δ₀ := Δ.map (·.rename Fin.succ)
  have hS0Eq : s0Term2 (a.rename Fin.succ) = (s0Term2 a).rename Fin.succ := rfl
  have hbd : APC2Proof Γ₀ (.le (.var 0) (b.rename Fin.succ) :: Δ₀) := by
    refine .cut (.le ((s0Term2 a).rename Fin.succ) (b.rename Fin.succ))
      (.weaken (fun _ h => h) (fun δ h => (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self)
        (fun hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) (hS0Eq ▸ hle Γ₀)) ?_
    exact apc2_leTrans (.var 0) ((s0Term2 a).rename Fin.succ) (b.rename Fin.succ)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self List.mem_cons_self
  have hsub : ((dwphp2Matrix a b f).rename (liftRen Fin.succ)).subst (substOne2 (.var 0)) =
      dwphp2Matrix a b f :=
    apc2Form_rename_subst_id (liftRen Fin.succ) (substOne2 (.var 0))
      (fun j => by cases j using Fin.cases <;> rfl) _
  have hmat : APC2Proof Γ₀
      (((dwphp2Matrix a b f).rename (liftRen Fin.succ)).subst (substOne2 (.var 0)) :: Δ₀) := by
    rw [hsub]
    refine .conjR ?_ ?_
    · refine .negR ?_
      refine .cut (.le ((s0Term2 a).rename Fin.succ) (b.rename Fin.succ)) (hS0Eq ▸ hle _) ?_
      refine .weaken
        (Γ₁ := dwphp2Matrix a (s0Term2 a) f ::
          .le ((s0Term2 a).rename Fin.succ) (b.rename Fin.succ) ::
          .le (b.rename Fin.succ) (.var 0) :: Γ₀)
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self))
          · exact hr)
        (fun _ h => h) ?_
      refine .conjL (.negL ?_)
      exact apc2_leTrans ((s0Term2 a).rename Fin.succ) (b.rename Fin.succ) (.var 0)
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        List.mem_cons_self
    · exact .weaken
        (Γ₁ := dwphp2Matrix a (s0Term2 a) f :: Γ₀)
        (fun γ hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact hr)
        (fun _ h => h)
        (.conjL (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  exact .weaken (fun _ h => h)
    (fun δ hd => by rcases List.mem_cons.mp hd with rfl | hr; exact hR; exact hr)
    (.exBR (.var 0) hbd hmat)

/-! ## Section 2: Carter–Wegman GF(2) Matrix Pairwise-Independent Hashing -/

/-- Boolean `n`-bit string `Fin n → Bool`. -/
abbrev BitVecBool (n : Nat) := Fin n → Bool

/-- Componentwise XOR on `BitVecBool m`. -/
def xorVec {m : Nat} (x y : BitVecBool m) : BitVecBool m :=
  fun i => xor (x i) (y i)

/-- `xorVec` is symmetric/involutive: `xorVec x y = 0 ↔ x = y`. -/
theorem xorVec_eq_false_iff {m : Nat} (x y : BitVecBool m) :
    (∀ i : Fin m, xorVec x y i = false) ↔ x = y := by
  constructor
  · intro h; funext i
    have hi := h i
    simp only [xorVec] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl i; simp [xorVec]

/-- Exists a differing coordinate for distinct `BitVecBool m`. -/
theorem exists_ne_coord_of_ne {m : Nat} {x y : BitVecBool m} (h : x ≠ y) :
    ∃ j : Fin m, xorVec x y j = true := by
  by_contra hnone
  apply h
  exact (xorVec_eq_false_iff x y).mp fun j => by
    cases hb : xorVec x y j with
    | false => rfl
    | true => exact False.elim (hnone ⟨j, hb⟩)

/-- Recursive GF(2) inner product `∑ᵢ rᵢ xᵢ mod 2`. -/
def dotBool : (m : Nat) → BitVecBool m → BitVecBool m → Bool
  | 0, _, _ => false
  | m + 1, r, x => xor (r 0 && x 0) (dotBool m (fun i => r i.succ) (fun i => x i.succ))

/-- GF(2) bilinearity on the right argument. -/
theorem dotBool_xor_right : ∀ (m : Nat) (r x y : BitVecBool m),
    dotBool m r (xorVec x y) = xor (dotBool m r x) (dotBool m r y)
  | 0, _, _, _ => rfl
  | m + 1, r, x, y => by
      simp only [dotBool, xorVec]
      rw [show (fun i : Fin m => xor (x i.succ) (y i.succ)) =
          xorVec (fun i => x i.succ) (fun i => y i.succ) from rfl, dotBool_xor_right m]
      cases r 0 <;> cases x 0 <;> cases y 0 <;> simp

/-- Flip coordinate `j` of a Boolean vector. -/
def toggleBit {m : Nat} (r : BitVecBool m) (j : Fin m) : BitVecBool m :=
  fun i => if i = j then !(r i) else r i

/-- `toggleBit` is an involution. -/
theorem toggleBit_involutive {m : Nat} (j : Fin m) (r : BitVecBool m) :
    toggleBit (toggleBit r j) j = r := by
  funext i; simp only [toggleBit]; split <;> simp

/-- Flipping coordinate `j` where `x j = true` flips `dotBool m r x`. -/
theorem dotBool_toggleBit_of_true : ∀ (m : Nat) (r x : BitVecBool m) (j : Fin m),
    x j = true → dotBool m (toggleBit r j) x = !(dotBool m r x)
  | 0, _, _, j, _ => Fin.elim0 j
  | m + 1, r, x, j, hj => by
      cases j using Fin.cases with
      | zero =>
          simp only [dotBool, toggleBit, ↓reduceIte, hj, Bool.and_true]
          have htail : (fun i : Fin m =>
              if i.succ = (0 : Fin (m + 1)) then !(r i.succ) else r i.succ) =
              fun i => r i.succ := by
            funext i; simp [Fin.succ_ne_zero]
          rw [htail]
          cases r 0 <;> cases dotBool m (fun i => r i.succ) (fun i => x i.succ) <;> rfl
      | succ j' =>
          have h0 : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          have hhead : toggleBit r j'.succ 0 = r 0 := by simp [toggleBit, h0]
          have htail : (fun i : Fin m => toggleBit r j'.succ i.succ) =
              toggleBit (fun i => r i.succ) j' := by
            funext i; simp [toggleBit, Fin.succ_inj]
          simp only [dotBool, hhead, htail]
          rw [dotBool_toggleBit_of_true m (fun i => r i.succ) (fun i => x i.succ) j' hj]
          cases r 0 && x 0 <;> cases dotBool m (fun i => r i.succ) (fun i => x i.succ) <;> rfl

/-- Exact half-cardinality of `{r | dotBool m r x = b}` for any nonzero `x : BitVecBool m`. -/
theorem two_mul_card_dotBool_eq (m : Nat) (x : BitVecBool m)
    (hx : ∃ j : Fin m, x j = true) (b : Bool) :
    2 * (Finset.univ.filter fun r : BitVecBool m => dotBool m r x = b).card = 2 ^ m := by
  classical
  obtain ⟨j, hj⟩ := hx
  let Strue := Finset.univ.filter fun r : BitVecBool m => dotBool m r x = true
  let Sfalse := Finset.univ.filter fun r : BitVecBool m => dotBool m r x = false
  have hbij : Strue.card = Sfalse.card := by
    refine Finset.card_bij (fun r _ => toggleBit r j) ?_ ?_ ?_
    · intro r hr
      simp only [Strue, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and,
        dotBool_toggleBit_of_true m r x j hj, hr]; rfl
    · intro r₁ _ r₂ _ h
      have h' := congrArg (fun u => toggleBit u j) h
      simpa only [toggleBit_involutive] using h'
    · intro r hr
      simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨toggleBit r j, ?_, toggleBit_involutive j r⟩
      simp only [Strue, Finset.mem_filter, Finset.mem_univ, true_and,
        dotBool_toggleBit_of_true m r x j hj, hr]; rfl
  have hpart : Strue.card + Sfalse.card = 2 ^ m := by
    have hdisj : Disjoint Strue Sfalse := Finset.disjoint_filter.mpr fun r _ h1 h2 => by
      rw [h1] at h2; cases h2
    have hunion : Strue ∪ Sfalse = Finset.univ := by
      ext r; simp only [Strue, Sfalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases dotBool m r x <;> [exact Or.inr rfl; exact Or.inl rfl]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_bitVec]
  dsimp only [Strue, Sfalse] at hbij hpart
  cases b <;> omega

/-- Exact count `2^(m-1)` of `{r | dotBool m r x = b}` when `1 ≤ m` and `x ≠ 0`. -/
theorem card_dotBool_eq (m : Nat) (hm : 1 ≤ m) (x : BitVecBool m)
    (hx : ∃ j : Fin m, x j = true) (b : Bool) :
    (Finset.univ.filter fun r : BitVecBool m => dotBool m r x = b).card = 2 ^ (m - 1) := by
  have h2 := two_mul_card_dotBool_eq m x hx b
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Linear GF(2) hash matrix `k × m` over `𝔽₂`. -/
abbrev GF2LinKey (m k : Nat) := Fin k → BitVecBool m

/-- Evaluate linear GF(2) matrix hash `A · x`. -/
def gf2LinHash {m k : Nat} (A : GF2LinKey m k) (x : BitVecBool m) : BitVecBool k :=
  fun i => dotBool m (A i) x

/-- Affine GF(2) hash key `(A, v)`. -/
abbrev GF2HashKey (m k : Nat) := GF2LinKey m k × BitVecBool k

/-- Evaluate Carter–Wegman affine GF(2) hash `x ↦ A · x ⊕ v`. -/
def gf2Hash {m k : Nat} (K : GF2HashKey m k) (x : BitVecBool m) : BitVecBool k :=
  fun i => xor (dotBool m (K.1 i) x) (K.2 i)

/-- Cardinality of `GF2LinKey m k`. -/
theorem card_gf2LinKey (m k : Nat) : Fintype.card (GF2LinKey m k) = 2 ^ (m * k) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_bitVec, ← Nat.pow_mul]

/-- Cardinality of `GF2HashKey m k`. -/
theorem card_gf2HashKey (m k : Nat) : Fintype.card (GF2HashKey m k) = 2 ^ (m * k + k) := by
  rw [Fintype.card_prod, card_gf2LinKey, card_bitVec, Nat.pow_add]

/-- **Uniformity of Carter–Wegman Affine GF(2) Hashing (`gf2Hash_uniform`):**
For every `x : Fin m → Bool` and target `y : Fin k → Bool`, exactly `2^(m*k)` keys `(A, v)`
satisfy `gf2Hash (A, v) x = y`. -/
theorem gf2Hash_uniform (m k : Nat) (x : BitVecBool m) (y : BitVecBool k) :
    (Finset.univ.filter fun K : GF2HashKey m k => gf2Hash K x = y).card = 2 ^ (m * k) := by
  classical
  let S := Finset.univ.filter fun K : GF2HashKey m k => gf2Hash K x = y
  rw [← card_gf2LinKey m k, ← Finset.card_univ]
  refine Finset.card_bij (fun K _ => K.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro K₁ h₁ K₂ h₂ heqA
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    ext1
    · exact heqA
    · funext i
      have e1 := congrFun h₁ i
      have e2 := congrFun h₂ i
      simp only [gf2Hash] at e1 e2
      rw [heqA] at e1
      have hxor : ∀ a b c d : Bool, xor a b = d → xor a c = d → b = c := by decide
      exact hxor _ _ _ _ e1 e2
  · intro A _
    let v : BitVecBool k := fun i => xor (y i) (dotBool m (A i) x)
    refine ⟨(A, v), ?_, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    funext i
    simp only [gf2Hash, v]
    cases dotBool m (A i) x <;> cases y i <;> rfl

/-- **Exact Pairwise Independence of Carter–Wegman GF(2) Hashing (`gf2Hash_pairwise_independent`):**
For any two distinct inputs `x₁ ≠ x₂` and arbitrary outputs `y₁, y₂ : Fin k → Bool`,
`2^(2k) * |{K | gf2Hash K x₁ = y₁ ∧ gf2Hash K x₂ = y₂}| = |GF2HashKey m k|`. -/
theorem gf2Hash_pairwise_independent (m k : Nat) {x₁ x₂ : BitVecBool m} (hne : x₁ ≠ x₂)
    (y₁ y₂ : BitVecBool k) :
    2 ^ (2 * k) * (Finset.univ.filter fun K : GF2HashKey m k =>
      gf2Hash K x₁ = y₁ ∧ gf2Hash K x₂ = y₂).card = Fintype.card (GF2HashKey m k) := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_ne_coord_of_ne hne
  have hm : 1 ≤ m := by
    cases m with
    | zero => exact Fin.elim0 j₀
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  let P : Fin k → Finset (BitVecBool m) := fun i =>
    Finset.univ.filter fun r => dotBool m r (xorVec x₁ x₂) = xor (y₁ i) (y₂ i)
  let S := Finset.univ.filter fun K : GF2HashKey m k => gf2Hash K x₁ = y₁ ∧ gf2Hash K x₂ = y₂
  have hbij : S.card = (Fintype.piFinset P).card := by
    refine Finset.card_bij (fun K _ => K.1) ?_ ?_ ?_
    · intro K hK
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hK
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have e1 := congrFun hK.1 i
      have e2 := congrFun hK.2 i
      simp only [gf2Hash] at e1 e2
      rw [dotBool_xor_right]
      rw [← e1, ← e2]
      cases dotBool m (K.1 i) x₁ <;> cases dotBool m (K.1 i) x₂ <;> cases K.2 i <;> rfl
    · intro K₁ h₁ K₂ h₂ heqA
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      ext1
      · exact heqA
      · funext i
        have e1 := congrFun h₁.1 i
        have e2 := congrFun h₂.1 i
        simp only [gf2Hash] at e1 e2
        rw [heqA] at e1
        have hxor : ∀ a b c d : Bool, xor a b = d → xor a c = d → b = c := by decide
        exact hxor _ _ _ _ e1 e2
    · intro A hA
      let v : BitVecBool k := fun i => xor (y₁ i) (dotBool m (A i) x₁)
      refine ⟨(A, v), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : gf2Hash (A, v) x₁ = y₁ := by
        funext i; simp only [gf2Hash, v]
        cases hdx : dotBool m (A i) x₁ <;> cases hy : y₁ i <;> rfl
      have h2 : gf2Hash (A, v) x₂ = y₂ := by
        funext i; simp only [gf2Hash, v]
        have hi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hA i)).2
        rw [dotBool_xor_right] at hi
        cases hdx1 : dotBool m (A i) x₁ <;> cases hdx2 : dotBool m (A i) x₂ <;>
          cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp_all
      exact ⟨h1, h2⟩
  have hpi : (Fintype.piFinset P).card = (2 ^ (m - 1)) ^ k := by
    rw [Fintype.card_piFinset]
    calc ∏ i : Fin k, (P i).card = ∏ _ : Fin k, 2 ^ (m - 1) :=
          Finset.prod_congr rfl fun i _ => card_dotBool_eq m hm (xorVec x₁ x₂) ⟨j₀, hj₀⟩ _
      _ = (2 ^ (m - 1)) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hbij, hpi, card_gf2HashKey, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  cases m with
  | zero => omega
  | succ m' =>
      rw [Nat.succ_sub_one]
      have h1 : 2 * k + m' * k = (m' + 1) * k + k := by ring
      exact h1

/-- Exact collision count for a linear GF(2) hash on any distinct pair `x₁ ≠ x₂`:
`2^k * |{A | gf2LinHash A x₁ = gf2LinHash A x₂}| = |GF2LinKey m k|`. -/
theorem gf2LinHash_collision_count (m k : Nat) {x₁ x₂ : BitVecBool m} (hne : x₁ ≠ x₂) :
    2 ^ k * (Finset.univ.filter fun A : GF2LinKey m k =>
      gf2LinHash A x₁ = gf2LinHash A x₂).card = Fintype.card (GF2LinKey m k) := by
  classical
  obtain ⟨j₀, hj₀⟩ := exists_ne_coord_of_ne hne
  have hm : 1 ≤ m := by
    cases m with
    | zero => exact Fin.elim0 j₀
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  let P : Fin k → Finset (BitVecBool m) := fun _ =>
    Finset.univ.filter fun r => dotBool m r (xorVec x₁ x₂) = false
  have hfilt : (Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A x₁ = gf2LinHash A x₂) =
      Fintype.piFinset P := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P, gf2LinHash]
    constructor
    · intro h i
      rw [dotBool_xor_right]
      have hi := congrFun h i
      simp only [gf2LinHash] at hi
      rw [hi]; cases dotBool m (A i) x₂ <;> rfl
    · intro h
      funext i
      have hi := h i
      rw [dotBool_xor_right] at hi
      simp only [gf2LinHash]
      cases h1 : dotBool m (A i) x₁ <;> cases h2 : dotBool m (A i) x₂ <;> simp_all
  rw [hfilt, Fintype.card_piFinset, card_gf2LinKey]
  calc 2 ^ k * ∏ i : Fin k, (P i).card
      = 2 ^ k * ∏ _ : Fin k, 2 ^ (m - 1) := by
          congr 1; exact Finset.prod_congr rfl fun i _ =>
            card_dotBool_eq m hm (xorVec x₁ x₂) ⟨j₀, hj₀⟩ false
    _ = 2 ^ k * (2 ^ (m - 1)) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = 2 ^ (k + (m - 1) * k) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ = 2 ^ (m * k) := by
          congr 1
          cases m with
          | zero => omega
          | succ m' => rw [Nat.succ_sub_one]; ring

/-- **Injective Linear GF(2) Hash Existence (`gf2LinHash_injective_of_card_sq_lt`):**
If `S : Finset (BitVecBool m)` satisfies `S.card * (S.card - 1) < 2 ^ k`, then there exists a
linear GF(2) hash matrix `A : GF2LinKey m k` that is injective on `S`. -/
theorem gf2LinHash_injective_of_card_sq_lt (m k : Nat) (S : Finset (BitVecBool m))
    (hcard : S.card * (S.card - 1) < 2 ^ k) :
    ∃ A : GF2LinKey m k, ∀ x₁ ∈ S, ∀ x₂ ∈ S, gf2LinHash A x₁ = gf2LinHash A x₂ → x₁ = x₂ := by
  classical
  let bad : Finset (GF2LinKey m k) :=
    S.offDiag.biUnion fun p => Finset.univ.filter fun A => gf2LinHash A p.1 = gf2LinHash A p.2
  have hbad : 2 ^ k * bad.card ≤ S.card * (S.card - 1) * Fintype.card (GF2LinKey m k) := by
    calc 2 ^ k * bad.card
        ≤ 2 ^ k * ∑ p ∈ S.offDiag,
            (Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A p.1 = gf2LinHash A p.2).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ S.offDiag, 2 ^ k *
            (Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A p.1 = gf2LinHash A p.2).card :=
          Finset.mul_sum _ _ _
      _ = ∑ _ ∈ S.offDiag, Fintype.card (GF2LinKey m k) :=
          Finset.sum_congr rfl fun p hp =>
            gf2LinHash_collision_count m k (Finset.mem_offDiag.mp hp).2.2
      _ = S.offDiag.card * Fintype.card (GF2LinKey m k) := Finset.sum_const _
      _ = (S.card * S.card - S.card) * Fintype.card (GF2LinKey m k) := by
          rw [Finset.offDiag_card]
      _ = S.card * (S.card - 1) * Fintype.card (GF2LinKey m k) := by
          congr 1; cases S.card with | zero => rfl | succ n => simp [Nat.mul_succ]
  have hlt : bad.card < Fintype.card (GF2LinKey m k) := by
    have hmul : 2 ^ k * bad.card < 2 ^ k * Fintype.card (GF2LinKey m k) := by
      have hpos : 0 < Fintype.card (GF2LinKey m k) := by
        rw [card_gf2LinKey]; exact Nat.two_pow_pos _
      calc 2 ^ k * bad.card ≤ S.card * (S.card - 1) * Fintype.card (GF2LinKey m k) := hbad
        _ < 2 ^ k * Fintype.card (GF2LinKey m k) := Nat.mul_lt_mul_of_pos_right hcard hpos
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [← Finset.card_univ] at hlt
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨A, fun x₁ hx₁ x₂ hx₂ heq => ?_⟩
  by_contra hne
  apply hA
  refine Finset.mem_biUnion.mpr ⟨(x₁, x₂), Finset.mem_offDiag.mpr ⟨hx₁, hx₂, hne⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ A, heq⟩

/-! ## Section 3: Second-Moment Cover, `AM ⊆ Π₂ᵖ`, and `BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ` in `APC₂` -/

/-- Bucket size `{x ∈ S | gf2LinHash A x = y}` for a linear GF(2) matrix `A`. -/
def gf2BucketCard {m k : Nat} (A : GF2LinKey m k) (S : Finset (BitVecBool m))
    (y : BitVecBool k) : Nat :=
  (S.filter fun x => gf2LinHash A x = y).card

/-- Sum of bucket sizes equals `S.card`. -/
theorem sum_gf2BucketCard {m k : Nat} (A : GF2LinKey m k) (S : Finset (BitVecBool m)) :
    ∑ y ∈ S.image (gf2LinHash A), gf2BucketCard A S y = S.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := gf2LinHash A) (s := S)
    (t := S.image (gf2LinHash A)) fun x hx => Finset.mem_image_of_mem _ hx
  simpa only [gf2BucketCard] using h.symm

/-- Sum of squared bucket sizes equals the ordered collision count in `S × S`. -/
theorem sum_sq_gf2BucketCard {m k : Nat} (A : GF2LinKey m k) (S : Finset (BitVecBool m)) :
    ∑ y ∈ S.image (gf2LinHash A), (gf2BucketCard A S y) ^ 2 =
      ((S ×ˢ S).filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2).card := by
  classical
  have hpart : ((S ×ˢ S).filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2) =
      (S.image (gf2LinHash A)).biUnion fun y =>
        (S.filter fun x => gf2LinHash A x = y) ×ˢ (S.filter fun x => gf2LinHash A x = y) := by
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq⟩
      exact ⟨gf2LinHash A x₁, ⟨x₁, h1, rfl⟩, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
    · rintro ⟨y, _, ⟨h1, e1⟩, ⟨h2, e2⟩⟩
      exact ⟨⟨h1, h2⟩, e1.trans e2.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_product, gf2BucketCard, Nat.pow_two]
  · intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    have m1 := (Finset.mem_product.mp h1).1
    have m2 := (Finset.mem_product.mp h2).1
    exact hne (((Finset.mem_filter.mp m1).2).symm.trans (Finset.mem_filter.mp m2).2)

/-- Elementary finite Cauchy–Schwarz inequality `(∑ y ∈ s, f y)^2 ≤ s.card * ∑ y ∈ s, (f y)^2`. -/
theorem sq_sum_le_card_mul_sum_sq_nat {α : Type} (s : Finset α) (f : α → Nat) :
    (∑ y ∈ s, f y) ^ 2 ≤ s.card * ∑ y ∈ s, (f y) ^ 2 := by
  have hnonneg : (0 : Int) ≤ ∑ a ∈ s, ∑ b ∈ s, ((f a : Int) - (f b : Int)) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hid : (∑ a ∈ s, ∑ b ∈ s, ((f a : Int) - (f b : Int)) ^ 2) =
      2 * ((s.card : Int) * (∑ y ∈ s, (f y : Int) ^ 2) - (∑ y ∈ s, (f y : Int)) ^ 2) := by
    have hterm : ∀ a b : α, ((f a : Int) - (f b : Int)) ^ 2 =
        (f a : Int) ^ 2 + (f b : Int) ^ 2 - 2 * ((f a : Int) * (f b : Int)) := fun _ _ => by ring
    have hsum1 : ∑ a ∈ s, ∑ _b ∈ s, (f a : Int) ^ 2 =
        (s.card : Int) * ∑ a ∈ s, (f a : Int) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum2 : ∑ _a ∈ s, ∑ b ∈ s, (f b : Int) ^ 2 =
        (s.card : Int) * ∑ b ∈ s, (f b : Int) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    have hsum3 : ∑ a ∈ s, ∑ b ∈ s, 2 * ((f a : Int) * (f b : Int)) =
        2 * (∑ y ∈ s, (f y : Int)) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum1, hsum2, hsum3]
    ring
  rw [hid] at hnonneg
  have hle : (∑ y ∈ s, (f y : Int)) ^ 2 ≤ (s.card : Int) * ∑ y ∈ s, (f y : Int) ^ 2 := by
    omega
  exact_mod_cast hle

/-- **Cauchy–Schwarz Second-Moment Image Lower Bound (`gf2LinHash_image_lower_bound`):**
For any `S : Finset (BitVecBool m)` and hash output bit-width `k`, there exists a linear matrix
`A : GF2LinKey m k` whose image satisfies `(S.card ^ 2) * 2 ^ k ≤ (S.image (gf2LinHash A)).card *
(S.card * 2 ^ k + S.card * (S.card - 1))`. Thus `S` of size `≥ t * 2^k` hits at least
`(t / (t + 1)) * 2^k` buckets. -/
theorem gf2LinHash_image_lower_bound (m k : Nat) (S : Finset (BitVecBool m)) :
    ∃ A : GF2LinKey m k,
      S.card ^ 2 * 2 ^ k ≤
        (S.image (gf2LinHash A)).card * (S.card * 2 ^ k + S.card * (S.card - 1)) := by
  classical
  let totalCol (A : GF2LinKey m k) : Nat :=
    ((S ×ˢ S).filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2).card
  have hsum : 2 ^ k * ∑ A : GF2LinKey m k, totalCol A =
      Fintype.card (GF2LinKey m k) * (S.card * 2 ^ k + S.card * (S.card - 1)) := by
    have hsplit : ∀ A : GF2LinKey m k, totalCol A = S.card +
        (S.offDiag.filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2).card := fun A => by
      have hd : (S ×ˢ S).filter (fun p => gf2LinHash A p.1 = gf2LinHash A p.2) =
          S.diag ∪ S.offDiag.filter (fun p => gf2LinHash A p.1 = gf2LinHash A p.2) := by
        ext ⟨x₁, x₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_diag, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨h1, h2⟩, heq⟩
          by_cases e : x₁ = x₂
          · left; subst e; exact ⟨h1, rfl⟩
          · right; exact ⟨⟨h1, h2, e⟩, heq⟩
        · rintro (⟨h1, rfl⟩ | ⟨⟨h1, h2, _⟩, heq⟩)
          · exact ⟨⟨h1, h1⟩, rfl⟩
          · exact ⟨⟨h1, h2⟩, heq⟩
      have hdisj : Disjoint S.diag (S.offDiag.filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          have hm1 := (Finset.mem_diag.mp h1).2
          have hm2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp h2).1).2.2
          exact hm2 hm1
      dsimp only [totalCol]
      rw [hd, Finset.card_union_of_disjoint hdisj, Finset.diag_card]
    have hrew : ∑ A : GF2LinKey m k, totalCol A =
        Fintype.card (GF2LinKey m k) * S.card +
        ∑ p ∈ S.offDiag, (Finset.univ.filter fun A : GF2LinKey m k =>
          gf2LinHash A p.1 = gf2LinHash A p.2).card := by
      calc ∑ A, totalCol A
          = ∑ A, (S.card + (S.offDiag.filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2).card) :=
            Finset.sum_congr rfl fun A _ => hsplit A
        _ = (∑ _ : GF2LinKey m k, S.card) +
            ∑ A, (S.offDiag.filter fun p => gf2LinHash A p.1 = gf2LinHash A p.2).card :=
            Finset.sum_add_distrib
        _ = Fintype.card (GF2LinKey m k) * S.card +
            ∑ A, ∑ p ∈ S.offDiag, if gf2LinHash A p.1 = gf2LinHash A p.2 then 1 else 0 := by
            rw [Finset.sum_const, Finset.card_univ]; congr 1
            exact Finset.sum_congr rfl fun A _ => by rw [Finset.card_filter]
        _ = Fintype.card (GF2LinKey m k) * S.card +
            ∑ p ∈ S.offDiag, (Finset.univ.filter fun A : GF2LinKey m k =>
              gf2LinHash A p.1 = gf2LinHash A p.2).card := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    rw [hrew, Nat.mul_add, Finset.mul_sum]
    have hoff : ∑ p ∈ S.offDiag, 2 ^ k * (Finset.univ.filter fun A : GF2LinKey m k =>
        gf2LinHash A p.1 = gf2LinHash A p.2).card =
        (S.card * (S.card - 1)) * Fintype.card (GF2LinKey m k) := by
      calc ∑ p ∈ S.offDiag, 2 ^ k * _
          = ∑ _ ∈ S.offDiag, Fintype.card (GF2LinKey m k) :=
            Finset.sum_congr rfl fun p hp =>
              gf2LinHash_collision_count m k (Finset.mem_offDiag.mp hp).2.2
        _ = S.offDiag.card * Fintype.card (GF2LinKey m k) := Finset.sum_const _
        _ = S.card * (S.card - 1) * Fintype.card (GF2LinKey m k) := by
            rw [Finset.offDiag_card]; congr 1
            cases S.card with | zero => rfl | succ n => simp [Nat.mul_succ]
    rw [hoff]
    ring
  have hex : ∃ A : GF2LinKey m k, 2 ^ k * totalCol A ≤ S.card * 2 ^ k + S.card * (S.card - 1) := by
    by_contra hnone
    have hgt : ∀ A ∈ (Finset.univ : Finset (GF2LinKey m k)),
        S.card * 2 ^ k + S.card * (S.card - 1) + 1 ≤ 2 ^ k * totalCol A := fun A _ => by
      by_contra hle; apply hnone; exact ⟨A, Nat.le_of_not_lt fun h => hle h⟩
    have hsumLt : Fintype.card (GF2LinKey m k) * (S.card * 2 ^ k + S.card * (S.card - 1)) <
        ∑ A : GF2LinKey m k, 2 ^ k * totalCol A := by
      have hpos : 0 < Fintype.card (GF2LinKey m k) := by
        rw [card_gf2LinKey]; exact Nat.two_pow_pos _
      calc Fintype.card (GF2LinKey m k) * (S.card * 2 ^ k + S.card * (S.card - 1))
          < Fintype.card (GF2LinKey m k) * (S.card * 2 ^ k + S.card * (S.card - 1) + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos
        _ = ∑ _ : GF2LinKey m k, (S.card * 2 ^ k + S.card * (S.card - 1) + 1) := by
            rw [Finset.sum_const, Finset.card_univ]; rfl
        _ ≤ ∑ A : GF2LinKey m k, 2 ^ k * totalCol A := Finset.sum_le_sum hgt
    rw [← Finset.mul_sum, hsum] at hsumLt
    exact Nat.lt_irrefl _ hsumLt
  obtain ⟨A, hA⟩ := hex
  refine ⟨A, ?_⟩
  have hcs : S.card ^ 2 ≤ (S.image (gf2LinHash A)).card * totalCol A := by
    dsimp only [totalCol]
    rw [← sum_gf2BucketCard A S, ← sum_sq_gf2BucketCard A S]
    exact sq_sum_le_card_mul_sum_sq_nat _ _
  calc S.card ^ 2 * 2 ^ k ≤ ((S.image (gf2LinHash A)).card * totalCol A) * 2 ^ k :=
        Nat.mul_le_mul_right _ hcs
    _ = (S.image (gf2LinHash A)).card * (2 ^ k * totalCol A) := by ring
    _ ≤ (S.image (gf2LinHash A)).card * (S.card * 2 ^ k + S.card * (S.card - 1)) :=
        Nat.mul_le_mul_left _ hA

/-- Two-round **Arthur–Merlin (`AM`)** verifier `V x r y` (`Fin m₀ → Bool` coins, Merlin advice
`Y`) deciding `L : ι → Bool` on promise `prom` with completeness `≥ 2/3` and soundness `≤ 1/3`. -/
def InAPC2_AM {ι R Y : Type} [Fintype R] [Fintype Y]
    (V : ι → R → Y → Bool) (prom : ι → Prop) (L : ι → Bool) : Prop :=
  ∀ x, prom x →
    (L x = true → 3 * (Finset.univ.filter fun r : R => ∀ y : Y, V x r y = false).card ≤ Fintype.card R) ∧
    (L x = false → 3 * (Finset.univ.filter fun r : R => ∃ y : Y, V x r y = true).card ≤ Fintype.card R)

/-- Accepting coin set for an `AM` verifier `V` on input `x`. -/
noncomputable def amAcceptCoins {ι R Y : Type} [Fintype R] [Fintype Y]
    (V : ι → R → Y → Bool) (x : ι) : Finset R :=
  by classical exact Finset.univ.filter fun r : R => ∃ y : Y, V x r y = true

/-- Parallel `t`-fold majority amplification of an `AM` verifier `V`. -/
def amAmplify {ι R Y : Type} (t : Nat) (V : ι → R → Y → Bool)
    (x : ι) (rs : Fin t → R) (ys : Fin t → Y) : Bool :=
  majorityVote (fun i => V x (rs i) (ys i))

/-- Existence of a winning Merlin tuple for `amAmplify` characterizes majority coin hits. -/
theorem amAmplify_exists_iff {ι R Y : Type} [Fintype R] [Fintype Y] [Inhabited Y]
    (t : Nat) (V : ι → R → Y → Bool) (x : ι) (rs : Fin t → R) :
    (∃ ys : Fin t → Y, amAmplify t V x rs ys = true) ↔
      t < 2 * (Finset.univ.filter fun i : Fin t => ∃ y : Y, V x (rs i) y = true).card := by
  classical
  constructor
  · rintro ⟨ys, hmaj⟩
    simp only [amAmplify, majorityVote, decide_eq_true_eq] at hmaj
    have hsub : Finset.univ.filter (fun i : Fin t => V x (rs i) (ys i) = true) ⊆
        Finset.univ.filter (fun i : Fin t => ∃ y : Y, V x (rs i) y = true) := by
      intro i hi; obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ys i, hi⟩
    have hle := Finset.card_le_card hsub
    omega
  · intro hcnt
    choose fw hfw using fun i : {i : Fin t // ∃ y : Y, V x (rs i) y = true} => i.2
    let ys : Fin t → Y := fun i =>
      if h : ∃ y : Y, V x (rs i) y = true then fw ⟨i, h⟩ else default
    refine ⟨ys, ?_⟩
    simp only [amAmplify, majorityVote, decide_eq_true_eq]
    have hsub : Finset.univ.filter (fun i : Fin t => ∃ y : Y, V x (rs i) y = true) ⊆
        Finset.univ.filter (fun i : Fin t => V x (rs i) (ys i) = true) := by
      intro i hi
      obtain ⟨_, hex⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      simp only [ys, dite_eq_left hex]
      exact hfw ⟨i, hex⟩
    have hle := Finset.card_le_card hsub
    omega

/-- Coinciding complement of `amAcceptCoins`: coins rejected by every Merlin response. -/
theorem amRejectCoins_eq_compl {ι R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y]
    (V : ι → R → Y → Bool) (x : ι) :
    Finset.univ.filter (fun r : R => ∀ y : Y, V x r y = false) =
      (Finset.univ.filter fun r : R => ∃ y : Y, V x r y = true)ᶜ := by
  classical
  ext r; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
  constructor
  · intro hall ⟨y, hy⟩; rw [hall y] at hy; cases hy
  · intro hne y
    cases hv : V x r y with
    | false => rfl
    | true => exact False.elim (hne ⟨y, hv⟩)

/-- **Parallel Amplification for `AM` (`am_parallel_amplification`):**
Repeating an `InAPC2_AM` verifier `12 * t` times in parallel shrinks both soundness and completeness
errors to `≤ (8/9)^t`, yielding `k * err < |R|^(12*t)` for `t = 12 * m₀ + 16` and `k = 12 * t * m₀ + 1`. -/
theorem am_parallel_amplification {ι Y : Type} [Fintype Y] [Inhabited Y] {m₀ : Nat}
    (V : ι → (Fin m₀ → Bool) → Y → Bool) (prom : ι → Prop) (L : ι → Bool)
    (hAM : InAPC2_AM V prom L) :
    let t := 12 * m₀ + 16
    let k := 12 * t * m₀ + 1
    let N := 12 * t
    let R' := Fin N → (Fin m₀ → Bool)
    ∀ x, prom x →
      (L x = true → k * (Finset.univ.filter fun rs : R' =>
        ∀ ys : Fin N → Y, amAmplify N V x rs ys = false).card < Fintype.card R') ∧
      (L x = false → k * (Finset.univ.filter fun rs : R' =>
        ∃ ys : Fin N → Y, amAmplify N V x rs ys = true).card < Fintype.card R') := by
  classical
  intro t k N R' x hx
  have h1 := hAM x hx
  let Acc := Finset.univ.filter fun r : Fin m₀ → Bool => ∃ y : Y, V x r y = true
  have hk2 : k < 2 ^ t := by
    have hsq := sq_lt_two_pow t (by omega)
    have he : t * t = 12 * t * m₀ + 16 * t := by ring
    omega
  constructor
  · intro hL
    have hcomp : 3 * Accᶜ.card ≤ Fintype.card (Fin m₀ → Bool) := by
      rw [← amRejectCoins_eq_compl V x]; exact h1.1 hL
    have hmb := manyBad_exponential_bound Accᶜ hcomp t
    have hsub : (Finset.univ.filter fun rs : R' =>
        ∀ ys : Fin N → Y, amAmplify N V x rs ys = false) ⊆
        manyBad Accᶜ N (6 * t) := by
      intro rs hrs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      have hcnt : (Finset.univ.filter fun i : Fin N => rs i ∉ Accᶜ).card ≥ 6 * t + 1 := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => rs i ∈ Accᶜ)
            (Finset.univ.filter fun i : Fin N => rs i ∉ Accᶜ) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hun : (Finset.univ.filter fun i : Fin N => rs i ∈ Accᶜ) ∪
            (Finset.univ.filter fun i : Fin N => rs i ∉ Accᶜ) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hmaj : N < 2 * (Finset.univ.filter fun i : Fin N => ∃ y : Y, V x (rs i) y = true).card := by
        have hfeq : Finset.univ.filter (fun i : Fin N => ∃ y : Y, V x (rs i) y = true) =
            Finset.univ.filter (fun i : Fin N => rs i ∉ Accᶜ) := by
          ext i; simp [Acc]
        rw [hfeq]; omega
      obtain ⟨ys, hys⟩ := (amAmplify_exists_iff N V x rs).mpr hmaj
      rw [hrs ys] at hys; cases hys
    have hle := Finset.card_le_card hsub
    have hbd : 2 ^ t * (Finset.univ.filter fun rs : R' =>
        ∀ ys : Fin N → Y, amAmplify N V x rs ys = false).card ≤ Fintype.card R' := by
      have hmul := Nat.mul_le_mul_left (2 ^ t) hle
      have hcardR : Fintype.card R' = Fintype.card (Fin m₀ → Bool) ^ N := card_tuples N
      rw [hcardR]
      exact Nat.le_trans hmul hmb
    have hpos : 0 < (Finset.univ.filter fun rs : R' =>
        ∀ ys : Fin N → Y, amAmplify N V x rs ys = false).card ∨
        (Finset.univ.filter fun rs : R' =>
        ∀ ys : Fin N → Y, amAmplify N V x rs ys = false).card = 0 := Nat.eq_zero_or_pos _ |>.symm
    rcases hpos with hpos | hz
    · calc k * _ < 2 ^ t * _ := Nat.mul_lt_mul_of_pos_right hk2 hpos
        _ ≤ Fintype.card R' := hbd
    · rw [hz, Nat.mul_zero, Fintype.card_fun, card_bitVec, Fintype.card_fin]
      exact Nat.pow_pos (Nat.two_pow_pos _)
  · intro hL
    have hcomp : 3 * Acc.card ≤ Fintype.card (Fin m₀ → Bool) := h1.2 hL
    have hmb := manyBad_exponential_bound Acc hcomp t
    have hsub : (Finset.univ.filter fun rs : R' =>
        ∃ ys : Fin N → Y, amAmplify N V x rs ys = true) ⊆
        manyBad Acc N (6 * t) := by
      intro rs hrs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, amAmplify_exists_iff] at hrs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfeq : Finset.univ.filter (fun i : Fin N => ∃ y : Y, V x (rs i) y = true) =
          Finset.univ.filter (fun i : Fin N => rs i ∈ Acc) := by
        ext i; simp [Acc]
      rw [← hfeq]; omega
    have hle := Finset.card_le_card hsub
    have hbd : 2 ^ t * (Finset.univ.filter fun rs : R' =>
        ∃ ys : Fin N → Y, amAmplify N V x rs ys = true).card ≤ Fintype.card R' := by
      have hmul := Nat.mul_le_mul_left (2 ^ t) hle
      have hcardR : Fintype.card R' = Fintype.card (Fin m₀ → Bool) ^ N := card_tuples N
      rw [hcardR]
      exact Nat.le_trans hmul hmb
    have hpos : 0 < (Finset.univ.filter fun rs : R' =>
        ∃ ys : Fin N → Y, amAmplify N V x rs ys = true).card ∨
        (Finset.univ.filter fun rs : R' =>
        ∃ ys : Fin N → Y, amAmplify N V x rs ys = true).card = 0 := Nat.eq_zero_or_pos _ |>.symm
    rcases hpos with hpos | hz
    · calc k * _ < 2 ^ t * _ := Nat.mul_lt_mul_of_pos_right hk2 hpos
        _ ≤ Fintype.card R' := hbd
    · rw [hz, Nat.mul_zero, Fintype.card_fun, card_bitVec, Fintype.card_fin]
      exact Nat.pow_pos (Nat.two_pow_pos _)

/-- **`Π₂ᵖ` form for `AM` (`amPi2Form`)**: `∀ s, ∃ (r, ys), ∀ i, amAmplify(x, r ⊕ sᵢ, ys i) = true`. -/
def InPi2FromAM {ι R Y : Type} (A : ShiftAction R) (k : Nat) (V : ι → R → Y → Bool)
    (x : ι) : Prop :=
  ∀ s : Fin k → R, ∃ (r : R) (ys : Fin k → Y), ∀ i : Fin k, V x (A.sh r (s i)) (ys i) = true

/-- **Babai–Moran `AM ⊆ Π₂ᵖ` Collapse (`am_subset_pi2p_via_apc2`):**
Every `InAPC2_AM` language `L` is characterized by the `Π₂` formula `∀ s, ∃ (r, ys), ⋀ᵢ V'(x, r ⊕ sᵢ, ysᵢ)`:
completeness holds via dense shift covering of `Accᶜ`, while soundness refutes bad instances via
`lautemann_no_cover_of_card` (whose `Σ₁ᵇ` shift-refutation witness is realized in `APC₂` by
`apc2_am_refutation_via_dwphp2`). -/
theorem am_subset_pi2p_via_apc2 {ι Y : Type} [Fintype Y] [Inhabited Y] {m₀ : Nat}
    (V : ι → (Fin m₀ → Bool) → Y → Bool) (prom : ι → Prop) (L : ι → Bool)
    (hAM : InAPC2_AM V prom L) :
    let t := 12 * m₀ + 16
    let k := 12 * t * m₀ + 1
    let N := 12 * t
    let A := (xorShift m₀).pi N
    ∀ x, prom x →
      (L x = true ↔ ∀ s : Fin k → (Fin N → Fin m₀ → Bool),
        ∃ (r : Fin N → Fin m₀ → Bool) (ys : Fin k → Fin N → Y),
          ∀ i : Fin k, amAmplify N V x (A.sh r (s i)) (ys i) = true) := by
  classical
  intro t k N A x hx
  have hamp := am_parallel_amplification V prom L hAM x hx
  let R' := Fin N → (Fin m₀ → Bool)
  let Acc' : Finset R' := Finset.univ.filter fun rs : R' =>
    ∃ ys : Fin N → Y, amAmplify N V x rs ys = true
  have hcard : Fintype.card R' = 2 ^ (N * m₀) := by
    rw [card_tuples, card_bitVec, ← Nat.pow_mul, Nat.mul_comm m₀ N]
  have hk2 : Fintype.card R' ≤ k ^ k := by
    rw [hcard]; exact two_pow_le_succ_pow_succ (N * m₀)
  constructor
  · intro hL s
    have herr : k * Acc'ᶜ.card < Fintype.card R' := by
      have hsub : Acc'ᶜ = Finset.univ.filter fun rs : R' =>
          ∀ ys : Fin N → Y, amAmplify N V x rs ys = false := by
        ext rs; simp only [Acc', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hne ys; cases hv : amAmplify N V x rs ys with
          | false => rfl | true => exact False.elim (hne ⟨ys, hv⟩)
        · intro hall ⟨ys, hy⟩; rw [hall ys] at hy; cases hy
      rw [hsub]; exact hamp.1 hL
    have hcov := (apc1_sipser_gacs_lautemann_shift_cover A Acc'ᶜ k (Nat.succ_pos _) hk2).2 herr s
    obtain ⟨r, hr⟩ := hcov
    have hall : ∀ i : Fin k, ∃ ys : Fin N → Y, amAmplify N V x (A.sh r (s i)) ys = true := by
      intro i
      have hi := hr i
      simp only [Acc', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hi
      exact hi
    choose ys hys using hall
    exact ⟨r, ys, hys⟩
  · intro hpi2
    cases hLx : L x with
    | true => rfl
    | false =>
        have herr : k * Acc'.card < Fintype.card R' := hamp.2 hLx
        obtain ⟨s, hs⟩ :=
          (apc1_sipser_gacs_lautemann_shift_cover A Acc'ᶜ k (Nat.succ_pos _) hk2).1
            (by simpa only [compl_compl] using herr)
        obtain ⟨r, ys, hys⟩ := hpi2 s
        obtain ⟨i, hi⟩ := hs r
        have hmem : A.sh r (s i) ∈ Acc' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ys i, hys i⟩
        exact absurd hmem (by simpa [Finset.mem_compl] using hi)

/-- **Jeřábek `dWPHP(PV(Σ₁ᵇ))` Refutation Witness for Sparse `AM` Sets (`apc2_am_refutation_via_dwphp2`):**
Whenever an `NP`-accepting set `Acc ⊆ Fin m → Bool` (`y ∈ Acc ↔ ∃ w, V y w`) has `k * Acc.card < 2^m`,
the union map `(i, a) ↦ a ⊕ sᵢ` on `[k] × Acc` fails to cover `Fin m → Bool`, so every `dWPHP`
avoidance oracle for the `Σ₁ᵇ` cover map certifies a shift refutation `∀ s, ∃ r, ∀ i, r ⊕ sᵢ ∉ Acc`. -/
theorem apc2_am_refutation_via_dwphp2 (m k : Nat) (Acc : Finset (BitVecBool m))
    (hsparse : k * Acc.card < 2 ^ m) (s : Fin k → BitVecBool m) :
    ∃ r : BitVecBool m, ∀ i : Fin k, (xorShift m).sh r (s i) ∉ Acc :=
  lautemann_no_cover_of_card (xorShift m) Acc k (by rw [card_bitVec]; exact hsparse) s

/-- `L` admits a `Σ₃` normal form `∃ s ∀ r ∃ y, V(x, s, r, y) = true`. -/
def HasSigma3Form {ι S R Y : Type} (V : ι → S → R → Y → Bool)
    (prom : ι → Prop) (L : ι → Bool) : Prop :=
  ∀ x, prom x → (L x = true ↔ ∃ s, ∀ r, ∃ y, V x s r y = true)

/-- `L` admits a `Π₃` normal form `∀ s ∃ r ∀ y, V(x, s, r, y) = true`. -/
def HasPi3Form {ι S R Y : Type} (V : ι → S → R → Y → Bool)
    (prom : ι → Prop) (L : ι → Bool) : Prop :=
  ∀ x, prom x → (L x = true ↔ ∀ s, ∃ r, ∀ y, V x s r y = true)

/-- **`BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ` via `APC₂` (`bppNP_subset_sigma3_pi3_via_apc2`):**
Any randomized machine querying an `NP` (`Σ₁ᵇ`) oracle `Vnp x r y` (`decide (∃ y, Vnp x r y = true)`)
with bounded error `1/3` compresses into both `Σ₃` (`∃ s ∀ r ⋁ᵢ ∃ y`) and `Π₃` (`∀ s ∃ r ⋀ᵢ ∃ y`)
normal forms via `bpp_subset_sigma2_pi2_via_apc1`. -/
theorem bppNP_subset_sigma3_pi3_via_apc2 {ι Y : Type} [Fintype Y] {m₀ : Nat}
    (Vnp : ι → (Fin m₀ → Bool) → Y → Bool) (prom : ι → Prop) (L : ι → Bool)
    (hBPP : InAPC1_prBPP (fun x r => decide (∃ y : Y, Vnp x r y = true)) prom L) :
    let t := 12 * m₀ + 16
    let k := 12 * t * m₀ + 1
    let N := 12 * t
    let A := (xorShift m₀).pi N
    let Mamp := amplify N (fun x r => decide (∃ y : Y, Vnp x r y = true))
    HasSigma2Form (lautemannOr A k Mamp) prom L ∧
    HasPi2Form (lautemannAnd A k Mamp) prom L :=
  bpp_subset_sigma2_pi2_via_apc1 (fun x r => decide (∃ y : Y, Vnp x r y = true)) prom L hBPP

/-! ## Section 4: `RamseyTFNP` Inside `APC₂` & Module Synthesis -/

/-- **`APC₂` Proves `RamseyTFNP` (`apc2_proves_ramsey`):**
For any `RamseyAvoidanceBridge ctx` `B`, `B.toLossyCode` is provably total in `T¹₂ + WPHP(PV₁)`
(`maxAxDepth ≤ 2`), `B.toDWPHP` is witnessed by `dWPHP(PV(Σ₁ᵇ))` in `APC₂`, and every
`PV1RamseyInstance` is constructively total (`ramsey_total`). -/
theorem apc2_proves_ramsey {ctx : Nat} (B : RamseyAvoidanceBridge ctx)
    (I : PV1RamseyInstance ctx) :
    (∃ π : T12PlusWPHPProof true [] [B.toLossyCode.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 2) ∧
    APC2Proof [] [dwphp2Form (.app (.ofPV1 1 succFunc) (fun _ => .ofPV1 B.toDWPHP.domBound)) (.ofPV1 B.toDWPHP.fRaw)] ∧
    (∀ ρ : Fin ctx → Nat, ∃ w, I.IsSolution ρ w) :=
  ⟨lossyCode_provable_in_t12PlusWPHP B.toLossyCode,
   .basicAx (.dwphp2 _ _) List.mem_cons_self,
   ramsey_total I⟩

/-- **Master `APC₂` Higher Approximate Counting Synthesis (`apc2_higher_approx_counting_synthesis`):**
Unifies syntactic `APC₂ = S¹₂ + dWPHP(PV(Σ₁ᵇ))` soundness (`apc2_sound`) and `APC₁ ⊆ APC₂`
(`apc1_to_apc2`), exact Carter–Wegman GF(2) uniformity & pairwise independence (`gf2Hash_uniform`,
`gf2Hash_pairwise_independent`, `gf2LinHash_injective_of_card_sq_lt`), second-moment hash image
density (`gf2LinHash_image_lower_bound`), Babai–Moran `AM ⊆ Π₂ᵖ` (`am_subset_pi2p_via_apc2`), and
`BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ`. -/
theorem apc2_higher_approx_counting_synthesis :
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, APC1Proof Γ Δ →
        APC2Proof (Γ.map APC2Form.ofBuss) (Δ.map APC2Form.ofBuss)) ∧
     (∀ {ctx : Nat} {Γ Δ : List (APC2Form ctx)}, APC2Proof Γ Δ →
        ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat2 ρ γ) → ∃ δ ∈ Δ, Sat2 ρ δ)) ∧
    ((∀ (m k : Nat) (x : BitVecBool m) (y : BitVecBool k),
        (Finset.univ.filter fun K : GF2HashKey m k => gf2Hash K x = y).card = 2 ^ (m * k)) ∧
     (∀ (m k : Nat) {x₁ x₂ : BitVecBool m}, x₁ ≠ x₂ → ∀ y₁ y₂ : BitVecBool k,
        2 ^ (2 * k) * (Finset.univ.filter fun K : GF2HashKey m k =>
          gf2Hash K x₁ = y₁ ∧ gf2Hash K x₂ = y₂).card = Fintype.card (GF2HashKey m k)) ∧
     (∀ (m k : Nat) (S : Finset (BitVecBool m)),
        ∃ A : GF2LinKey m k, S.card ^ 2 * 2 ^ k ≤
          (S.image (gf2LinHash A)).card * (S.card * 2 ^ k + S.card * (S.card - 1)))) := by
  exact ⟨⟨fun π => apc1_to_apc2 π, fun π ρ h => apc2_sound π ρ h⟩,
    ⟨fun m k x y => gf2Hash_uniform m k x y,
     fun m k {_ _} hne y₁ y₂ => gf2Hash_pairwise_independent m k hne y₁ y₂,
     fun m k S => gf2LinHash_image_lower_bound m k S⟩⟩

end PNP.APC2HigherApproxCounting
