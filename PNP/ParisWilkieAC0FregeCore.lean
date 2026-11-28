/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ParityLowerBound
import PNP.AC02FregeWRPBarrierCore
import PNP.AC02FregeWRPBarrier

/-!
# Paris–Wilkie (`1985`) Core: `V⁰`/`V⁰[2]`, `Σ^B_0 → AC⁰`, `PARITY` Non-Definability, and `AC⁰`-Frege

This module formalizes the foundational bridge between two-sorted bounded arithmetic (`V⁰` and
`V⁰[2]`, following Paris–Wilkie 1985 and Cook–Nguyen 2010) and constant-depth propositional proof
and circuit complexity (`AC⁰`, `AC⁰[2]`, and bounded-depth `AC⁰`-Frege). All definitions and
theorems are proved constructively without `Classical.choice` (axiom footprint strictly within
`[propext, Quot.sound]`).

## Main Components

1. **Two-Sorted Bounded Arithmetic Syntax & Semantics (`V⁰` and `V⁰[2]`):**
   - Number terms `NumTerm` over `0`, `1`, `+`, `·`, number variables, and string lengths `|X|`.
   - Bounded `Σ^B_0` formulas `SigmaB0Form` (no string quantifiers, bounded number quantifiers
     `∀i < t` and `∃i < t`) with computable Boolean semantics `satSigmaB0` and total capture-free
     term substitution `SigmaB0Form.substNum` via fresh binder renaming `SigmaB0Form.freshen`.
   - Modular-2 extension `SigmaB0Mod2Form` adding the bounded parity quantifier `bParity`, with
     faithful embedding `SigmaB0Form.toMod2` (`V⁰ ⊆ V⁰[2]`) and explicit `parityMod2Form`.

2. **Paris–Wilkie (`1985`) `Σ^B_0` → `AC⁰` Circuit & Formula Translation:**
   - Compiles every `Σ^B_0` formula `φ` and input length `n` into an XOR-free `AC02Formula n`
     (`pwTranslate n ρ φ`) of constant alternation depth `≤ φ.qdepth` and polynomial size
     `≤ (n + 2) ^ φ.sizeExp`, agreeing identically with `satSigmaB0` on all `n`-bit inputs
     (`eval_pwTranslate_eq_satSigmaB0`).
   - Compiles XOR-free `AC02Formula n` formulas into well-formed `AC0ParityLowerBound.AC0Circuit`
     objects via the choice-free compiler `pwNoXorToAC0Circuit`, packaged as
     `paris_wilkie_sigmaB0_to_ac0`.
   - Translates `SigmaB0Mod2Form` into `AC02Formula n` (`pwTranslateMod2`), mapping `parityMod2Form`
     directly to the depth-`1`, size-`(n + 1)` formula `AC02FregeWRPBarrier.parityAC02Formula n`.

3. **Unconditional `V⁰` Non-Definability of `PARITY` and `V⁰ ⊊ V⁰[2]` Definability Separation:**
   - Composes `paris_wilkie_sigmaB0_to_ac0` directly with `AC0ParityLowerBound.parity_not_in_AC0`
     to prove unconditionally that no `Σ^B_0` formula defines `PARITY`
     (`v0_sigmaB0_cannot_define_parity`).
   - Contrasts this with `v0_mod2_defines_parity` to establish strict `Σ^B_0`-definability
     separation `V⁰ ⊊ V⁰[2]` (`v0_strictly_weaker_than_v0_mod2_definability`).

4. **Constant-Depth `AC⁰`-Frege Sequent Calculus (`AC0FregeDerivation`):**
   - Defines line-based DAG propositional sequent derivations (`AC0FregeStep`, `AC0FregeDerivation`,
     `AC0FregeRefutation`, packaged as `ac0PKFregeSystem d : CNFProofSystem`) over XOR-free
     `AC02Formula n` formulas (`hasNoXor = true`), proves soundness (`ac0Frege_sound`), and provides
     the incremental `AC0FregeBuilder` used by the Paris–Wilkie proof compiler in
     `PNP.ParisWilkieAC0FregeIndependence`.

5. **`Σ^B_0`-Definable String Functions & Capture-Free String Substitution:**
   - Defines `SigmaB0StrDef` (explicit length term `len` and bit predicate `bit` in `Σ^B_0`),
     conditional combination `SigmaB0StrDef.ite`, and capture-free string substitution
     `SigmaB0Form.substStr` together with exact semantic agreement lemmas (`satSigmaB0_substStr`),
     forming the substitution algebra used by `V⁰` `Σ^B_1` witnessing in
     `PNP.ParisWilkieAC0FregeIndependence`.

## Modeling Boundaries

- `AC0FregeDerivation` extends `AC02FregeWRPBarrier.AC0BoundedProof` with standard Gentzen
  propositional sequent rules (`andR`, `orL`, `cut`, structural rules) over the same XOR-free
  `AC02Formula n` AST, enabling constant-depth polynomial-size translation of bounded quantifiers
  under arbitrary side cedents while directly `p`-simulating `AC0BoundedProof`.
- The proof-theoretic translation (`V0Proof` → `AC0FregeDerivation`), proof-complexity lower-bound
  transfer, `Σ^B_1` witnessing theorem, and unconditional independence of parity comprehension are
  proved in `PNP.ParisWilkieAC0FregeIndependence`, which imports this module.
-/

namespace PNP.ParisWilkieAC0FregeIndependence

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.AC02FregeWRPBarrier hiding Word

/-- Binary input word represented as a list of Booleans (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Two-Sorted Bounded Arithmetic Syntax & Semantics (`V⁰` and `V⁰[2]`) -/

/-- Update a total function `f : Nat → α` at key `k` to value `v`. -/
def updateEnv {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x = k then v else f x

/-- Evaluating `updateEnv f k v` at `k` returns `v`. -/
@[simp] theorem updateEnv_same {α : Type} (f : Nat → α) (k : Nat) (v : α) :
    updateEnv f k v k = v := by
  simp [updateEnv]

/-- Evaluating `updateEnv f k v` at `x ≠ k` returns `f x`. -/
@[simp] theorem updateEnv_ne {α : Type} (f : Nat → α) {k x : Nat} (v : α) (hne : x ≠ k) :
    updateEnv f k v x = f x := by
  simp [updateEnv, hne]

/-- First-sort number terms of two-sorted bounded arithmetic (`0`, `1`, `+`, `·`, variables, `|X|`). -/
inductive NumTerm where
  | var (x : Nat)
  | zero
  | one
  | len (X : Nat)
  | add (t₁ t₂ : NumTerm)
  | mul (t₁ t₂ : NumTerm)
  deriving DecidableEq, Repr

/-- Evaluate a `NumTerm` given number-variable environment `ρ` and string-length environment `L`. -/
def NumTerm.evalLen (ρ : Nat → Nat) (L : Nat → Nat) : NumTerm → Nat
  | .var x => ρ x
  | .zero => 0
  | .one => 1
  | .len X => L X
  | .add t₁ t₂ => t₁.evalLen ρ L + t₂.evalLen ρ L
  | .mul t₁ t₂ => t₁.evalLen ρ L * t₂.evalLen ρ L

/-- Evaluate a `NumTerm` in a two-sorted assignment `(ρ, σ)` where `σ X : Word`. -/
def NumTerm.eval (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm) : Nat :=
  t.evalLen ρ (fun X => (σ X).length)

/-- Maximum number-variable index occurring in a `NumTerm` (`0` if closed). -/
def NumTerm.maxVar : NumTerm → Nat
  | .var x => x
  | .zero | .one | .len _ => 0
  | .add t₁ t₂ | .mul t₁ t₂ => max t₁.maxVar t₂.maxVar

/-- Polynomial degree exponent bounding `t.evalLen ρ L ≤ B ^ t.polyExp` whenever `B ≥ 2` and all
referenced variables and string lengths are `≤ B`. -/
def NumTerm.polyExp : NumTerm → Nat
  | .var _ | .zero | .one | .len _ => 1
  | .add t₁ t₂ => max t₁.polyExp t₂.polyExp + 1
  | .mul t₁ t₂ => t₁.polyExp + t₂.polyExp

/-- Every `NumTerm` has strictly positive polynomial exponent `1 ≤ t.polyExp`. -/
theorem NumTerm.polyExp_pos : ∀ t : NumTerm, 1 ≤ t.polyExp
  | .var _ | .zero | .one | .len _ => Nat.le_refl 1
  | .add _ _ => Nat.succ_le_succ (Nat.zero_le _)
  | .mul t₁ t₂ =>
      have h1 := t₁.polyExp_pos
      have h2 := t₂.polyExp_pos
      by dsimp only [NumTerm.polyExp]; omega

/-- Polynomial upper bound for `NumTerm.evalLen`: if `2 ≤ B` and all variables and string lengths
are bounded by `B`, then `t.evalLen ρ L ≤ B ^ t.polyExp`. -/
theorem NumTerm.evalLen_le_pow (B : Nat) (hB : 2 ≤ B) (ρ L : Nat → Nat)
    (hρ : ∀ x, ρ x ≤ B) (hL : ∀ X, L X ≤ B) :
    ∀ t : NumTerm, t.evalLen ρ L ≤ B ^ t.polyExp
  | .var x => by simpa [NumTerm.evalLen, NumTerm.polyExp] using hρ x
  | .zero => Nat.zero_le _
  | .one => by
      simp only [NumTerm.evalLen, NumTerm.polyExp, Nat.pow_one]
      omega
  | .len X => by simpa [NumTerm.evalLen, NumTerm.polyExp] using hL X
  | .add t₁ t₂ => by
      have h1 := NumTerm.evalLen_le_pow B hB ρ L hρ hL t₁
      have h2 := NumTerm.evalLen_le_pow B hB ρ L hρ hL t₂
      have hpos : 0 < B := by omega
      let m := max t₁.polyExp t₂.polyExp
      have hm1 : B ^ t₁.polyExp ≤ B ^ m := Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)
      have hm2 : B ^ t₂.polyExp ≤ B ^ m := Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)
      have hsum : t₁.evalLen ρ L + t₂.evalLen ρ L ≤ 2 * B ^ m := by
        have := Nat.add_le_add (Nat.le_trans h1 hm1) (Nat.le_trans h2 hm2)
        omega
      have hmul : 2 * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right (B ^ m) hB
      have hpow : B * B ^ m = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans hsum (hpow ▸ hmul)
  | .mul t₁ t₂ => by
      have h1 := NumTerm.evalLen_le_pow B hB ρ L hρ hL t₁
      have h2 := NumTerm.evalLen_le_pow B hB ρ L hρ hL t₂
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul h1 h2

/-- Rename all number variables in a `NumTerm` via `ren : Nat → Nat`. -/
def NumTerm.mapVar (ren : Nat → Nat) : NumTerm → NumTerm
  | .var x => .var (ren x)
  | .zero => .zero
  | .one => .one
  | .len X => .len X
  | .add t₁ t₂ => .add (t₁.mapVar ren) (t₂.mapVar ren)
  | .mul t₁ t₂ => .mul (t₁.mapVar ren) (t₂.mapVar ren)

/-- `NumTerm.mapVar` preserves `evalLen` whenever `ρ' (ren x) = ρ x` for all `x ≤ t.maxVar`. -/
theorem NumTerm.evalLen_mapVar (ren ρ ρ' L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x ≤ t.maxVar, ρ' (ren x) = ρ x) →
      (t.mapVar ren).evalLen ρ' L = t.evalLen ρ L
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.mapVar, NumTerm.evalLen]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.mapVar, NumTerm.evalLen]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]

/-- `NumTerm.mapVar` preserves `polyExp`. -/
theorem NumTerm.polyExp_mapVar (ren : Nat → Nat) : ∀ t : NumTerm, (t.mapVar ren).polyExp = t.polyExp
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => by
      dsimp only [NumTerm.mapVar, NumTerm.polyExp]
      rw [NumTerm.polyExp_mapVar ren t₁, NumTerm.polyExp_mapVar ren t₂]
  | .mul t₁ t₂ => by
      dsimp only [NumTerm.mapVar, NumTerm.polyExp]
      rw [NumTerm.polyExp_mapVar ren t₁, NumTerm.polyExp_mapVar ren t₂]

/-- Substitute number term `s` for variable `x` inside a `NumTerm`. -/
def NumTerm.substNum : NumTerm → Nat → NumTerm → NumTerm
  | .var y, x, s => if y = x then s else .var y
  | .zero, _, _ => .zero
  | .one, _, _ => .one
  | .len X, _, _ => .len X
  | .add t₁ t₂, x, s => .add (t₁.substNum x s) (t₂.substNum x s)
  | .mul t₁ t₂, x, s => .mul (t₁.substNum x s) (t₂.substNum x s)

/-- Semantic substitution lemma for `NumTerm.substNum`. -/
theorem NumTerm.evalLen_substNum (x : Nat) (s : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (t.substNum x s).evalLen ρ L = t.evalLen (updateEnv ρ x (s.evalLen ρ L)) L
  | .var y => by
      dsimp only [NumTerm.substNum, NumTerm.evalLen, updateEnv]
      by_cases hy : y = x <;> simp [hy, NumTerm.evalLen]
  | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => by
      dsimp only [NumTerm.substNum, NumTerm.evalLen]
      rw [NumTerm.evalLen_substNum x s ρ L t₁, NumTerm.evalLen_substNum x s ρ L t₂]
  | .mul t₁ t₂ => by
      dsimp only [NumTerm.substNum, NumTerm.evalLen]
      rw [NumTerm.evalLen_substNum x s ρ L t₁, NumTerm.evalLen_substNum x s ρ L t₂]

/-- Two-sorted `Σ^B_0` formulas of `V⁰`: atomic arithmetic relations, string bit access `t ∈ X`,
Boolean connectives, and bounded number quantifiers `∀x < bound` and `∃x < bound` (no string
quantifiers). -/
inductive SigmaB0Form where
  | eq (t₁ t₂ : NumTerm)
  | le (t₁ t₂ : NumTerm)
  | lt (t₁ t₂ : NumTerm)
  | mem (t : NumTerm) (X : Nat)
  | const (b : Bool)
  | neg (φ : SigmaB0Form)
  | and (φ ψ : SigmaB0Form)
  | or (φ ψ : SigmaB0Form)
  | bAll (x : Nat) (bound : NumTerm) (φ : SigmaB0Form)
  | bEx (x : Nat) (bound : NumTerm) (φ : SigmaB0Form)
  deriving DecidableEq, Repr

/-- Material implication `φ → ψ` encoded as `¬φ ∨ ψ` in `SigmaB0Form`. -/
def SigmaB0Form.imp (φ ψ : SigmaB0Form) : SigmaB0Form :=
  .or (.neg φ) ψ

/-- Biconditional `φ ↔ ψ` encoded as `(φ → ψ) ∧ (ψ → φ)` in `SigmaB0Form`. -/
def SigmaB0Form.iff (φ ψ : SigmaB0Form) : SigmaB0Form :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Binary exclusive-OR `φ ⊕ ψ` encoded as `(φ ∧ ¬ψ) ∨ (¬φ ∧ ψ)` in `SigmaB0Form`. -/
def SigmaB0Form.xorForm (φ ψ : SigmaB0Form) : SigmaB0Form :=
  .or (.and φ (.neg ψ)) (.and (.neg φ) ψ)

/-- Computable truth evaluation of a `SigmaB0Form` under two-sorted assignment `(ρ, σ)`. -/
def satSigmaB0 (ρ : Nat → Nat) (σ : Nat → Word) : SigmaB0Form → Bool
  | .eq t₁ t₂ => decide (t₁.eval ρ σ = t₂.eval ρ σ)
  | .le t₁ t₂ => decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)
  | .lt t₁ t₂ => decide (t₁.eval ρ σ < t₂.eval ρ σ)
  | .mem t X => OracleCircuit.lookup (σ X) (t.eval ρ σ)
  | .const b => b
  | .neg φ => !satSigmaB0 ρ σ φ
  | .and φ ψ => satSigmaB0 ρ σ φ && satSigmaB0 ρ σ ψ
  | .or φ ψ => satSigmaB0 ρ σ φ || satSigmaB0 ρ σ ψ
  | .bAll x bound φ =>
      (List.range (bound.eval ρ σ)).all fun i => satSigmaB0 (updateEnv ρ x i) σ φ
  | .bEx x bound φ =>
      (List.range (bound.eval ρ σ)).any fun i => satSigmaB0 (updateEnv ρ x i) σ φ

/-- Semantic evaluation of `SigmaB0Form.imp`. -/
@[simp] theorem satSigmaB0_imp (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (φ.imp ψ) = (!(satSigmaB0 ρ σ φ) || satSigmaB0 ρ σ ψ) := rfl

/-- Semantic evaluation of `SigmaB0Form.iff`. -/
@[simp] theorem satSigmaB0_iff (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (φ.iff ψ) = (satSigmaB0 ρ σ φ == satSigmaB0 ρ σ ψ) := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0]
  cases satSigmaB0 ρ σ φ <;> cases satSigmaB0 ρ σ ψ <;> rfl

/-- Semantic evaluation of `SigmaB0Form.xorForm`. -/
@[simp] theorem satSigmaB0_xorForm (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (φ.xorForm ψ) = xor (satSigmaB0 ρ σ φ) (satSigmaB0 ρ σ ψ) := by
  dsimp only [SigmaB0Form.xorForm, satSigmaB0]
  cases satSigmaB0 ρ σ φ <;> cases satSigmaB0 ρ σ ψ <;> rfl

/-- Constant quantifier/connective depth of a `SigmaB0Form` (independent of input length). -/
def SigmaB0Form.qdepth : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => φ.qdepth
  | .and φ ψ | .or φ ψ => 1 + max φ.qdepth ψ.qdepth
  | .bAll _ _ φ | .bEx _ _ φ => 1 + φ.qdepth

/-- Polynomial size exponent bounding `(pwTranslate n ρ φ).size ≤ B ^ φ.sizeExp`. -/
def SigmaB0Form.sizeExp : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 1
  | .neg φ => φ.sizeExp + 1
  | .and φ ψ | .or φ ψ => max φ.sizeExp ψ.sizeExp + 2
  | .bAll _ bound φ | .bEx _ bound φ => bound.polyExp * (φ.sizeExp + 1) + 1

/-- Every `SigmaB0Form` has `1 ≤ φ.sizeExp`. -/
theorem SigmaB0Form.sizeExp_pos : ∀ φ : SigmaB0Form, 1 ≤ φ.sizeExp
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => Nat.le_refl 1
  | .neg _ | .and _ _ | .or _ _ | .bAll _ _ _ | .bEx _ _ _ => Nat.succ_le_succ (Nat.zero_le _)

/-- Maximum number-variable index (free or bound) appearing in a `SigmaB0Form`. -/
def SigmaB0Form.maxVar : SigmaB0Form → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .mem t _ => t.maxVar
  | .const _ => 0
  | .neg φ => φ.maxVar
  | .and φ ψ | .or φ ψ => max φ.maxVar ψ.maxVar
  | .bAll x b φ | .bEx x b φ => max x (max b.maxVar φ.maxVar)

/-- Alpha-rename all bound number variables of a `SigmaB0Form` to fresh indices `≥ next`,
simultaneously applying `ren` to free number variables. -/
def SigmaB0Form.freshen (ren : Nat → Nat) (next : Nat) : SigmaB0Form → SigmaB0Form × Nat
  | .eq t₁ t₂ => (.eq (t₁.mapVar ren) (t₂.mapVar ren), next)
  | .le t₁ t₂ => (.le (t₁.mapVar ren) (t₂.mapVar ren), next)
  | .lt t₁ t₂ => (.lt (t₁.mapVar ren) (t₂.mapVar ren), next)
  | .mem t X => (.mem (t.mapVar ren) X, next)
  | .const b => (.const b, next)
  | .neg φ =>
      let r := φ.freshen ren next
      (.neg r.1, r.2)
  | .and φ ψ =>
      let r1 := φ.freshen ren next
      let r2 := ψ.freshen ren r1.2
      (.and r1.1 r2.1, r2.2)
  | .or φ ψ =>
      let r1 := φ.freshen ren next
      let r2 := ψ.freshen ren r1.2
      (.or r1.1 r2.1, r2.2)
  | .bAll x b φ =>
      let r := φ.freshen (updateEnv ren x next) (next + 1)
      (.bAll next (b.mapVar ren) r.1, r.2)
  | .bEx x b φ =>
      let r := φ.freshen (updateEnv ren x next) (next + 1)
      (.bEx next (b.mapVar ren) r.1, r.2)

/-- `freshen` monotonically advances the fresh-variable counter. -/
theorem SigmaB0Form.freshen_le_snd (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), next ≤ (φ.freshen ren next).2
  | .eq _ _, next | .le _ _, next | .lt _ _, next | .mem _ _, next | .const _, next =>
      Nat.le_refl next
  | .neg φ, next => φ.freshen_le_snd ren next
  | .and φ ψ, next =>
      Nat.le_trans (φ.freshen_le_snd ren next) (ψ.freshen_le_snd ren (φ.freshen ren next).2)
  | .or φ ψ, next =>
      Nat.le_trans (φ.freshen_le_snd ren next) (ψ.freshen_le_snd ren (φ.freshen ren next).2)
  | .bAll x _ φ, next | .bEx x _ φ, next =>
      Nat.le_trans (Nat.le_succ next) (φ.freshen_le_snd (updateEnv ren x next) (next + 1))

/-- Predicate asserting that every bound number variable in `φ` is `≥ lo`. -/
def SigmaB0Form.boundVarsGe (lo : Nat) : SigmaB0Form → Prop
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => True
  | .neg φ => φ.boundVarsGe lo
  | .and φ ψ | .or φ ψ => φ.boundVarsGe lo ∧ ψ.boundVarsGe lo
  | .bAll x _ φ | .bEx x _ φ => lo ≤ x ∧ φ.boundVarsGe lo

/-- Monotonicity of `SigmaB0Form.boundVarsGe` in the lower bound. -/
theorem boundVarsGe_mono {lo₁ lo₂ : Nat} (hle : lo₁ ≤ lo₂) :
    ∀ (φ : SigmaB0Form), φ.boundVarsGe lo₂ → φ.boundVarsGe lo₁
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => boundVarsGe_mono hle φ h
  | .and φ ψ, h => ⟨boundVarsGe_mono hle φ h.1, boundVarsGe_mono hle ψ h.2⟩
  | .or φ ψ, h => ⟨boundVarsGe_mono hle φ h.1, boundVarsGe_mono hle ψ h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h => ⟨Nat.le_trans hle h.1, boundVarsGe_mono hle φ h.2⟩

/-- Every bound variable produced by `φ.freshen ren next` is `≥ next`. -/
theorem SigmaB0Form.freshen_boundVarsGe (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), (φ.freshen ren next).1.boundVarsGe next
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, next => φ.freshen_boundVarsGe ren next
  | .and φ ψ, next =>
      ⟨φ.freshen_boundVarsGe ren next,
        boundVarsGe_mono (φ.freshen_le_snd ren next) _
          (ψ.freshen_boundVarsGe ren (φ.freshen ren next).2)⟩
  | .or φ ψ, next =>
      ⟨φ.freshen_boundVarsGe ren next,
        boundVarsGe_mono (φ.freshen_le_snd ren next) _
          (ψ.freshen_boundVarsGe ren (φ.freshen ren next).2)⟩
  | .bAll x _ φ, next | .bEx x _ φ, next =>
      ⟨Nat.le_refl next,
        boundVarsGe_mono (Nat.le_succ next) _
          (φ.freshen_boundVarsGe (updateEnv ren x next) (next + 1))⟩

/-- `freshen` preserves `qdepth`. -/
theorem SigmaB0Form.qdepth_freshen (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), (φ.freshen ren next).1.qdepth = φ.qdepth
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, next => φ.qdepth_freshen ren next
  | .and φ ψ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.qdepth]
      rw [φ.qdepth_freshen ren next, ψ.qdepth_freshen ren _]
  | .or φ ψ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.qdepth]
      rw [φ.qdepth_freshen ren next, ψ.qdepth_freshen ren _]
  | .bAll x _ φ, next | .bEx x _ φ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.qdepth]
      rw [φ.qdepth_freshen (updateEnv ren x next) (next + 1)]

/-- `freshen` preserves `sizeExp`. -/
theorem SigmaB0Form.sizeExp_freshen (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), (φ.freshen ren next).1.sizeExp = φ.sizeExp
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.sizeExp]
      rw [φ.sizeExp_freshen ren next]
  | .and φ ψ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.sizeExp]
      rw [φ.sizeExp_freshen ren next, ψ.sizeExp_freshen ren _]
  | .or φ ψ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.sizeExp]
      rw [φ.sizeExp_freshen ren next, ψ.sizeExp_freshen ren _]
  | .bAll x b φ, next | .bEx x b φ, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.sizeExp]
      rw [NumTerm.polyExp_mapVar, φ.sizeExp_freshen (updateEnv ren x next) (next + 1)]

/-- Semantic invariance of `SigmaB0Form.freshen`: renaming bound variables above `next` preserves
`satSigmaB0` whenever `ren` stays below `next` and agrees with `ρ` under `ρ'`. -/
theorem satSigmaB0_freshen (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ren ρ ρ' : Nat → Nat) (next : Nat),
      (∀ x ≤ φ.maxVar, ren x < next) →
      (∀ x ≤ φ.maxVar, ρ' (ren x) = ρ x) →
      satSigmaB0 ρ' σ (φ.freshen ren next).1 = satSigmaB0 ρ σ φ
  | .eq t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0, NumTerm.eval]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .le t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0, NumTerm.eval]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .lt t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0, NumTerm.eval]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0, NumTerm.eval]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' _ t hρ]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [satSigmaB0_freshen σ φ ren ρ ρ' next hlt hρ]
  | .and φ ψ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      have h1 := satSigmaB0_freshen σ φ ren ρ ρ' next
        (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
      have hle := φ.freshen_le_snd ren next
      have h2 := satSigmaB0_freshen σ ψ ren ρ ρ' (φ.freshen ren next).2
        (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _))) hle)
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
      rw [h1, h2]
  | .or φ ψ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      have h1 := satSigmaB0_freshen σ φ ren ρ ρ' next
        (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
      have hle := φ.freshen_le_snd ren next
      have h2 := satSigmaB0_freshen σ ψ ren ρ ρ' (φ.freshen ren next).2
        (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _))) hle)
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
      rw [h1, h2]
  | .bAll x b φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0, NumTerm.eval]
      have hb : (b.mapVar ren).evalLen ρ' (fun X => (σ X).length) =
          b.evalLen ρ (fun X => (σ X).length) :=
        NumTerm.evalLen_mapVar ren ρ ρ' _ b fun y hy =>
          hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]
      congr 1; funext i
      refine satSigmaB0_freshen σ φ (updateEnv ren x next) (updateEnv ρ x i)
        (updateEnv ρ' next i) (next + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · have hy_max : y ≤ (SigmaB0Form.bAll x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y hy_max)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
        · have hy_max : y ≤ (SigmaB0Form.bAll x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hne : ren y ≠ next := Nat.ne_of_lt (hlt y hy_max)
          rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
          exact hρ y hy_max
  | .bEx x b φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0, NumTerm.eval]
      have hb : (b.mapVar ren).evalLen ρ' (fun X => (σ X).length) =
          b.evalLen ρ (fun X => (σ X).length) :=
        NumTerm.evalLen_mapVar ren ρ ρ' _ b fun y hy =>
          hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]
      congr 1; funext i
      refine satSigmaB0_freshen σ φ (updateEnv ren x next) (updateEnv ρ x i)
        (updateEnv ρ' next i) (next + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · have hy_max : y ≤ (SigmaB0Form.bEx x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y hy_max)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
        · have hy_max : y ≤ (SigmaB0Form.bEx x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hne : ren y ≠ next := Nat.ne_of_lt (hlt y hy_max)
          rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
          exact hρ y hy_max

/-- Raw substitution of `s` for `x` in `φ` (capture-free whenever all bound variables of `φ`
exceed `s.maxVar`). -/
def SigmaB0Form.substNumRaw (x : Nat) (s : NumTerm) : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (t₁.substNum x s) (t₂.substNum x s)
  | .le t₁ t₂ => .le (t₁.substNum x s) (t₂.substNum x s)
  | .lt t₁ t₂ => .lt (t₁.substNum x s) (t₂.substNum x s)
  | .mem t X => .mem (t.substNum x s) X
  | .const b => .const b
  | .neg φ => .neg (φ.substNumRaw x s)
  | .and φ ψ => .and (φ.substNumRaw x s) (ψ.substNumRaw x s)
  | .or φ ψ => .or (φ.substNumRaw x s) (ψ.substNumRaw x s)
  | .bAll y b φ => .bAll y (b.substNum x s) (if y = x then φ else φ.substNumRaw x s)
  | .bEx y b φ => .bEx y (b.substNum x s) (if y = x then φ else φ.substNumRaw x s)

/-- Updating a variable strictly above `s.maxVar` does not change `s.evalLen`. -/
theorem evalLen_update_above (s : NumTerm) (ρ L : Nat → Nat) (y i : Nat)
    (hy : s.maxVar < y) :
    s.evalLen (updateEnv ρ y i) L = s.evalLen ρ L := by
  have h : ∀ t : NumTerm, t.maxVar < y → t.evalLen (updateEnv ρ y i) L = t.evalLen ρ L := by
    intro t
    induction t with
    | var z =>
        intro hz
        have hne : z ≠ y := Nat.ne_of_lt hz
        simp [NumTerm.evalLen, updateEnv_ne _ _ hne]
    | zero | one | len _ => intro _; rfl
    | add t₁ t₂ ih1 ih2 =>
        intro hm
        dsimp only [NumTerm.maxVar] at hm
        dsimp only [NumTerm.evalLen]
        rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm),
          ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm)]
    | mul t₁ t₂ ih1 ih2 =>
        intro hm
        dsimp only [NumTerm.maxVar] at hm
        dsimp only [NumTerm.evalLen]
        rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm),
          ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm)]
  exact h s hy

private theorem satSigmaB0_substNumRaw (x : Nat) (s : NumTerm) (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.boundVarsGe (s.maxVar + 1) →
      satSigmaB0 ρ σ (φ.substNumRaw x s) = satSigmaB0 (updateEnv ρ x (s.eval ρ σ)) σ φ
  | .eq t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0, NumTerm.eval]
      simp only [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .le t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0, NumTerm.eval]
      simp only [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .lt t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0, NumTerm.eval]
      simp only [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0, NumTerm.eval]
      rw [NumTerm.evalLen_substNum]
  | .const _, _, _ => rfl
  | .neg φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0]
      rw [satSigmaB0_substNumRaw x s σ φ ρ hbv]
  | .and φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0]
      rw [satSigmaB0_substNumRaw x s σ φ ρ hbv.1, satSigmaB0_substNumRaw x s σ ψ ρ hbv.2]
  | .or φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0]
      rw [satSigmaB0_substNumRaw x s σ φ ρ hbv.1, satSigmaB0_substNumRaw x s σ ψ ρ hbv.2]
  | .bAll y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0, NumTerm.eval]
      rw [NumTerm.evalLen_substNum]
      congr 1; funext i
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ fun X => (σ X).length)) y i =
            updateEnv ρ y i := by
          funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
        rw [hupd]
      · simp only [hyx, ↓reduceIte]
        rw [satSigmaB0_substNumRaw x s σ φ (updateEnv ρ y i) hbv.2]
        have hs : s.eval (updateEnv ρ y i) σ = s.eval ρ σ :=
          evalLen_update_above s ρ _ y i (by have := hbv.1; omega)
        have hcomm : updateEnv (updateEnv ρ y i) x (s.eval (updateEnv ρ y i) σ) =
            updateEnv (updateEnv ρ x (s.eval ρ σ)) y i := by
          rw [hs]; funext z
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv, hyx]
          · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx]
        rw [hcomm]; rfl
  | .bEx y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, satSigmaB0, NumTerm.eval]
      rw [NumTerm.evalLen_substNum]
      congr 1; funext i
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ fun X => (σ X).length)) y i =
            updateEnv ρ y i := by
          funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
        rw [hupd]
      · simp only [hyx, ↓reduceIte]
        rw [satSigmaB0_substNumRaw x s σ φ (updateEnv ρ y i) hbv.2]
        have hs : s.eval (updateEnv ρ y i) σ = s.eval ρ σ :=
          evalLen_update_above s ρ _ y i (by have := hbv.1; omega)
        have hcomm : updateEnv (updateEnv ρ y i) x (s.eval (updateEnv ρ y i) σ) =
            updateEnv (updateEnv ρ x (s.eval ρ σ)) y i := by
          rw [hs]; funext z
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv, hyx]
          · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx]
        rw [hcomm]; rfl

/-- Total, capture-free substitution `φ[s/x]` of number term `s` for free occurrences of `x` in
`φ : SigmaB0Form`. -/
def SigmaB0Form.substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) : SigmaB0Form :=
  let next := max φ.maxVar s.maxVar + 1
  (φ.freshen id next).1.substNumRaw x s

/-- Exact semantic substitution theorem for capture-free `SigmaB0Form.substNum`. -/
theorem satSigmaB0_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) :
    satSigmaB0 ρ σ (φ.substNum x s) = satSigmaB0 (updateEnv ρ x (s.eval ρ σ)) σ φ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [satSigmaB0_substNumRaw x s σ _ ρ hbv]
  exact satSigmaB0_freshen σ φ id (updateEnv ρ x (s.eval ρ σ)) (updateEnv ρ x (s.eval ρ σ)) next
    (fun y hy => by dsimp only [id, next]; omega) (fun _ _ => rfl)

/-- `SigmaB0Form.substNum` preserves quantifier/connective depth `qdepth`. -/
theorem SigmaB0Form.qdepth_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    (φ.substNum x s).qdepth = φ.qdepth := by
  have hraw : ∀ ψ : SigmaB0Form, (ψ.substNumRaw x s).qdepth = ψ.qdepth := by
    intro ψ
    induction ψ with
    | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => rfl
    | neg ψ ih => exact ih
    | and ψ₁ ψ₂ ih1 ih2 => dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.qdepth]; rw [ih1, ih2]
    | or ψ₁ ψ₂ ih1 ih2 => dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.qdepth]; rw [ih1, ih2]
    | bAll y _ ψ ih | bEx y _ ψ ih =>
        dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.qdepth]
        by_cases hy : y = x <;> simp [hy, ih]
  dsimp only [SigmaB0Form.substNum]
  rw [hraw, SigmaB0Form.qdepth_freshen]

/-- Two-sorted `Σ^B_0[2]` formulas of `V⁰[2]`, extending `Σ^B_0` with the bounded modular-2
parity quantifier `bParity x bound φ` (`⊕_{x < bound} φ(x)`). -/
inductive SigmaB0Mod2Form where
  | eq (t₁ t₂ : NumTerm)
  | le (t₁ t₂ : NumTerm)
  | lt (t₁ t₂ : NumTerm)
  | mem (t : NumTerm) (X : Nat)
  | const (b : Bool)
  | neg (φ : SigmaB0Mod2Form)
  | and (φ ψ : SigmaB0Mod2Form)
  | or (φ ψ : SigmaB0Mod2Form)
  | bAll (x : Nat) (bound : NumTerm) (φ : SigmaB0Mod2Form)
  | bEx (x : Nat) (bound : NumTerm) (φ : SigmaB0Mod2Form)
  | bParity (x : Nat) (bound : NumTerm) (φ : SigmaB0Mod2Form)
  deriving DecidableEq, Repr

/-- Faithful embedding of `V⁰`'s `Σ^B_0` formulas into `V⁰[2]`'s `Σ^B_0[2]` formulas. -/
def SigmaB0Form.toMod2 : SigmaB0Form → SigmaB0Mod2Form
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .mem t X => .mem t X
  | .const b => .const b
  | .neg φ => .neg φ.toMod2
  | .and φ ψ => .and φ.toMod2 ψ.toMod2
  | .or φ ψ => .or φ.toMod2 ψ.toMod2
  | .bAll x b φ => .bAll x b φ.toMod2
  | .bEx x b φ => .bEx x b φ.toMod2

/-- Computable Boolean semantics of `SigmaB0Mod2Form` under two-sorted assignment `(ρ, σ)`. -/
def satSigmaB0Mod2 (ρ : Nat → Nat) (σ : Nat → Word) : SigmaB0Mod2Form → Bool
  | .eq t₁ t₂ => decide (t₁.eval ρ σ = t₂.eval ρ σ)
  | .le t₁ t₂ => decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)
  | .lt t₁ t₂ => decide (t₁.eval ρ σ < t₂.eval ρ σ)
  | .mem t X => OracleCircuit.lookup (σ X) (t.eval ρ σ)
  | .const b => b
  | .neg φ => !satSigmaB0Mod2 ρ σ φ
  | .and φ ψ => satSigmaB0Mod2 ρ σ φ && satSigmaB0Mod2 ρ σ ψ
  | .or φ ψ => satSigmaB0Mod2 ρ σ φ || satSigmaB0Mod2 ρ σ ψ
  | .bAll x bound φ =>
      (List.range (bound.eval ρ σ)).all fun i => satSigmaB0Mod2 (updateEnv ρ x i) σ φ
  | .bEx x bound φ =>
      (List.range (bound.eval ρ σ)).any fun i => satSigmaB0Mod2 (updateEnv ρ x i) σ φ
  | .bParity x bound φ =>
      AC0ParityLowerBound.parityWord
        ((List.range (bound.eval ρ σ)).map fun i => satSigmaB0Mod2 (updateEnv ρ x i) σ φ)

/-- The embedding `SigmaB0Form.toMod2` preserves exact two-sorted semantics. -/
theorem satSigmaB0Mod2_toMod2 (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ φ : SigmaB0Form, satSigmaB0Mod2 ρ σ φ.toMod2 = satSigmaB0 ρ σ φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => by dsimp only [SigmaB0Form.toMod2, satSigmaB0Mod2, satSigmaB0]; rw [satSigmaB0Mod2_toMod2]
  | .and φ ψ => by
      dsimp only [SigmaB0Form.toMod2, satSigmaB0Mod2, satSigmaB0]
      rw [satSigmaB0Mod2_toMod2, satSigmaB0Mod2_toMod2]
  | .or φ ψ => by
      dsimp only [SigmaB0Form.toMod2, satSigmaB0Mod2, satSigmaB0]
      rw [satSigmaB0Mod2_toMod2, satSigmaB0Mod2_toMod2]
  | .bAll x b φ => by
      dsimp only [SigmaB0Form.toMod2, satSigmaB0Mod2, satSigmaB0]
      congr 1; funext i; exact satSigmaB0Mod2_toMod2 (updateEnv ρ x i) σ φ
  | .bEx x b φ => by
      dsimp only [SigmaB0Form.toMod2, satSigmaB0Mod2, satSigmaB0]
      congr 1; funext i; exact satSigmaB0Mod2_toMod2 (updateEnv ρ x i) σ φ

/-- Explicit `V⁰[2]` formula `⊕_{i < |X₀|} (i ∈ X₀)` defining `PARITY` on the input string `X₀`. -/
def parityMod2Form : SigmaB0Mod2Form :=
  .bParity 0 (.len 0) (.mem (.var 0) 0)

/-! ## Section 2: Paris–Wilkie (`1985`) `Σ^B_0` → `AC⁰` & `Σ^B_0[2]` → `AC⁰[2]` Translation -/

/-- String-length environment assigning length `n` to primary string variable `0` and `0` to all
other string variables. -/
def singleLen (n : Nat) : Nat → Nat :=
  fun X => if X = 0 then n else 0

/-- String environment assigning word `w` to primary string variable `0` and `[]` to all other
string variables. -/
def singleStr (w : Word) : Nat → Word :=
  fun X => if X = 0 then w else []

/-- Length profile of `singleStr w` agrees with `singleLen w.length`. -/
theorem singleStr_len (w : Word) : (fun X => (singleStr w X).length) = singleLen w.length := by
  funext X
  dsimp only [singleStr, singleLen]
  by_cases hX : X = 0 <;> simp [hX]

/-- Paris–Wilkie (`1985`) propositional translation `⟦φ⟧_{n, ρ}` compiling a `Σ^B_0` formula into
an XOR-free constant-depth `AC02Formula n` over input string `X₀` of length `n`. -/
def pwTranslate (n : Nat) (ρ : Nat → Nat) : SigmaB0Form → AC02Formula n
  | .eq t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)))
  | .le t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) ≤ t₂.evalLen ρ (singleLen n)))
  | .lt t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) < t₂.evalLen ρ (singleLen n)))
  | .mem t X =>
      if X = 0 then
        let k := t.evalLen ρ (singleLen n)
        if hk : k < n then .var ⟨k, hk⟩ else .const false
      else .const false
  | .const b => .const b
  | .neg φ => .neg (pwTranslate n ρ φ)
  | .and φ ψ => .andList [pwTranslate n ρ φ, pwTranslate n ρ ψ]
  | .or φ ψ => .orList [pwTranslate n ρ φ, pwTranslate n ρ ψ]
  | .bAll x bound φ =>
      .andList ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslate n (updateEnv ρ x i) φ)
  | .bEx x bound φ =>
      .orList ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslate n (updateEnv ρ x i) φ)

private theorem evalAnd_eq_all_pw {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalAnd a fs = fs.all (AC02Formula.eval a)
  | [] => rfl
  | _ :: fs => by simp only [AC02Formula.eval.evalAnd, List.all_cons, evalAnd_eq_all_pw a fs]

private theorem evalOr_eq_any_pw {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n), AC02Formula.eval.evalOr a fs = fs.any (AC02Formula.eval a)
  | [] => rfl
  | _ :: fs => by simp only [AC02Formula.eval.evalOr, List.any_cons, evalOr_eq_any_pw a fs]

private theorem allNoXor_eq_all_pw {n : Nat} :
    ∀ fs : List (AC02Formula n),
      AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | _ :: fs => by
      simp only [AC02Formula.hasNoXor.allNoXor, List.all_cons, allNoXor_eq_all_pw fs]

private theorem maxDepth_le_iff_pw {n : Nat} {d : Nat} :
    ∀ fs : List (AC02Formula n),
      (∀ f ∈ fs, f.depth ≤ d) → AC02Formula.depth.maxDepth fs ≤ d
  | [], _ => Nat.zero_le d
  | f :: fs, h =>
      Nat.max_le.mpr ⟨h f List.mem_cons_self,
        maxDepth_le_iff_pw fs fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem sumSize_le_pw {n : Nat} {M : Nat} :
    ∀ fs : List (AC02Formula n),
      (∀ f ∈ fs, f.size ≤ M) → AC02Formula.size.sumSize fs ≤ fs.length * M
  | [], _ => Nat.zero_le _
  | f :: fs, h => by
      have h1 := h f List.mem_cons_self
      have h2 := sumSize_le_pw fs fun g hg => h g (List.mem_cons_of_mem f hg)
      dsimp only [AC02Formula.size.sumSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact semantic agreement between `pwTranslate n ρ φ` and `satSigmaB0` on any `n`-bit word `w`. -/
theorem eval_pwTranslate_word {n : Nat} {w : Word} (hw : w.length = n) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      (pwTranslate n ρ φ).eval (ConstructiveKarpLipton.wordAssignment w) =
        satSigmaB0 ρ (singleStr w) φ
  | .eq t₁ t₂, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, satSigmaB0, NumTerm.eval]
      simp only [singleStr_len, hw]
  | .le t₁ t₂, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, satSigmaB0, NumTerm.eval]
      simp only [singleStr_len, hw]
  | .lt t₁ t₂, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, satSigmaB0, NumTerm.eval]
      simp only [singleStr_len, hw]
  | .mem t X, ρ => by
      dsimp only [pwTranslate, satSigmaB0, NumTerm.eval]
      rw [singleStr_len, hw]
      by_cases hX : X = 0
      · subst hX
        simp only [↓reduceIte, singleStr]
        by_cases hk : t.evalLen ρ (singleLen n) < n
        · simp only [hk, ↓reduceDIte, AC02Formula.eval, ConstructiveKarpLipton.wordAssignment]
        · simp only [hk, ↓reduceDIte, AC02Formula.eval, OracleCircuit.lookup]
          have hge : w.length ≤ t.evalLen ρ (singleLen n) := by omega
          rw [List.getElem?_eq_none hge]; rfl
      · simp only [hX, ↓reduceIte, singleStr, AC02Formula.eval, OracleCircuit.lookup,
          List.getElem?_nil, Option.getD_none]
  | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, satSigmaB0]
      rw [eval_pwTranslate_word hw φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, AC02Formula.eval.evalAnd, satSigmaB0]
      rw [Bool.and_true, eval_pwTranslate_word hw φ ρ, eval_pwTranslate_word hw ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, AC02Formula.eval.evalOr, satSigmaB0]
      rw [Bool.or_false, eval_pwTranslate_word hw φ ρ, eval_pwTranslate_word hw ψ ρ]
  | .bAll x b φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, satSigmaB0, NumTerm.eval]
      rw [singleStr_len, hw, evalAnd_eq_all_pw, List.all_map]
      congr 1; funext i
      exact eval_pwTranslate_word hw φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.eval, satSigmaB0, NumTerm.eval]
      rw [singleStr_len, hw, evalOr_eq_any_pw, List.any_map]
      congr 1; funext i
      exact eval_pwTranslate_word hw φ (updateEnv ρ x i)

/-- Exact semantic agreement between `pwTranslate n ρ φ` and `satSigmaB0` on any Boolean
assignment `a : Fin n → Bool`. -/
theorem eval_pwTranslate_eq_satSigmaB0 {n : Nat} (a : Assignment n) (ρ : Nat → Nat)
    (φ : SigmaB0Form) :
    (pwTranslate n ρ φ).eval a = satSigmaB0 ρ (singleStr (List.ofFn a)) φ := by
  have hwa : ConstructiveKarpLipton.wordAssignment (m := n) (List.ofFn a) = a := by
    funext i
    dsimp only [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn, Option.getD_some]
  have h := eval_pwTranslate_word (n := n) (w := List.ofFn a) (List.length_ofFn) φ ρ
  rwa [hwa] at h

/-- Every translated `Σ^B_0` formula `pwTranslate n ρ φ` is XOR-free (`hasNoXor = true`). -/
theorem pwTranslate_hasNoXor (n : Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), (pwTranslate n ρ φ).hasNoXor = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => rfl
  | .mem t X, ρ => by
      dsimp only [pwTranslate]
      split_ifs <;> rfl
  | .neg φ, ρ => pwTranslate_hasNoXor n φ ρ
  | .and φ ψ, ρ => by
      dsimp only [pwTranslate, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
      rw [pwTranslate_hasNoXor n φ ρ, pwTranslate_hasNoXor n ψ ρ]; rfl
  | .or φ ψ, ρ => by
      dsimp only [pwTranslate, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
      rw [pwTranslate_hasNoXor n φ ρ, pwTranslate_hasNoXor n ψ ρ]; rfl
  | .bAll x b φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.hasNoXor]
      rw [allNoXor_eq_all_pw, List.all_map, List.all_eq_true]
      intro i _; exact pwTranslate_hasNoXor n φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.hasNoXor]
      rw [allNoXor_eq_all_pw, List.all_map, List.all_eq_true]
      intro i _; exact pwTranslate_hasNoXor n φ (updateEnv ρ x i)

/-- Constant depth bound for Paris–Wilkie translation: `(pwTranslate n ρ φ).depth ≤ φ.qdepth`
uniformly for all `n` and `ρ`. -/
theorem pwTranslate_depth_le (n : Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), (pwTranslate n ρ φ).depth ≤ φ.qdepth
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => Nat.le_refl 0
  | .mem t X, ρ => by
      dsimp only [pwTranslate, SigmaB0Form.qdepth]
      split_ifs <;> exact Nat.le_refl 0
  | .neg φ, ρ => pwTranslate_depth_le n φ ρ
  | .and φ ψ, ρ => by
      dsimp only [pwTranslate, AC02Formula.depth, AC02Formula.depth.maxDepth, SigmaB0Form.qdepth]
      have h1 := pwTranslate_depth_le n φ ρ
      have h2 := pwTranslate_depth_le n ψ ρ
      omega
  | .or φ ψ, ρ => by
      dsimp only [pwTranslate, AC02Formula.depth, AC02Formula.depth.maxDepth, SigmaB0Form.qdepth]
      have h1 := pwTranslate_depth_le n φ ρ
      have h2 := pwTranslate_depth_le n ψ ρ
      omega
  | .bAll x b φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.depth, SigmaB0Form.qdepth]
      refine Nat.add_le_add_left (maxDepth_le_iff_pw _ fun f hf => ?_) 1
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact pwTranslate_depth_le n φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [pwTranslate, AC02Formula.depth, SigmaB0Form.qdepth]
      refine Nat.add_le_add_left (maxDepth_le_iff_pw _ fun f hf => ?_) 1
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact pwTranslate_depth_le n φ (updateEnv ρ x i)

/-- Polynomial size bound for Paris–Wilkie translation: whenever `n + 2 ≤ B` and `∀ x, ρ x ≤ B`,
`(pwTranslate n ρ φ).size ≤ B ^ φ.sizeExp`. -/
theorem pwTranslate_size_le_pow (n : Nat) :
    ∀ (φ : SigmaB0Form) (B : Nat) (_hB : n + 2 ≤ B) (ρ : Nat → Nat) (_hρ : ∀ x, ρ x ≤ B),
      (pwTranslate n ρ φ).size ≤ B ^ φ.sizeExp
  | .eq _ _, B, hB, _, _ | .le _ _, B, hB, _, _ | .lt _ _, B, hB, _, _ | .const _, B, hB, _, _ => by
      simp only [pwTranslate, AC02Formula.size, SigmaB0Form.sizeExp, Nat.pow_one]
      omega
  | .mem t X, B, hB, ρ, _ => by
      dsimp only [pwTranslate, SigmaB0Form.sizeExp]
      rw [Nat.pow_one]
      split_ifs <;> dsimp only [AC02Formula.size] <;> omega
  | .neg φ, B, hB, ρ, hρ => by
      have ih := pwTranslate_size_le_pow n φ B hB ρ hρ
      have hB2 : 2 ≤ B := by omega
      have hpos : 1 ≤ B ^ φ.sizeExp := Nat.pow_pos (by omega)
      dsimp only [pwTranslate, AC02Formula.size, SigmaB0Form.sizeExp]
      calc 1 + (pwTranslate n ρ φ).size ≤ B ^ φ.sizeExp + B ^ φ.sizeExp := Nat.add_le_add hpos ih
        _ = 2 * B ^ φ.sizeExp := by omega
        _ ≤ B * B ^ φ.sizeExp := Nat.mul_le_mul_right _ hB2
        _ = B ^ (φ.sizeExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .and φ ψ, B, hB, ρ, hρ => by
      have h1 := pwTranslate_size_le_pow n φ B hB ρ hρ
      have h2 := pwTranslate_size_le_pow n ψ B hB ρ hρ
      have hB2 : 2 ≤ B := by omega
      let m := max φ.sizeExp ψ.sizeExp
      have hm1 : B ^ φ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : B ^ ψ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
      have h4 : 4 ≤ B ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
      dsimp only [pwTranslate, AC02Formula.size, AC02Formula.size.sumSize, SigmaB0Form.sizeExp]
      calc 1 + ((pwTranslate n ρ φ).size + ((pwTranslate n ρ ψ).size + 0))
            ≤ 4 * B ^ m := by omega
        _ ≤ B ^ 2 * B ^ m := Nat.mul_le_mul_right _ h4
        _ = B ^ (m + 2) := by rw [Nat.pow_add, Nat.mul_comm]
  | .or φ ψ, B, hB, ρ, hρ => by
      have h1 := pwTranslate_size_le_pow n φ B hB ρ hρ
      have h2 := pwTranslate_size_le_pow n ψ B hB ρ hρ
      have hB2 : 2 ≤ B := by omega
      let m := max φ.sizeExp ψ.sizeExp
      have hm1 : B ^ φ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : B ^ ψ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
      have h4 : 4 ≤ B ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
      dsimp only [pwTranslate, AC02Formula.size, AC02Formula.size.sumSize, SigmaB0Form.sizeExp]
      calc 1 + ((pwTranslate n ρ φ).size + ((pwTranslate n ρ ψ).size + 0))
            ≤ 4 * B ^ m := by omega
        _ ≤ B ^ 2 * B ^ m := Nat.mul_le_mul_right _ h4
        _ = B ^ (m + 2) := by rw [Nat.pow_add, Nat.mul_comm]
  | .bAll x b φ, B, hB, ρ, hρ => by
      have hB2 : 2 ≤ B := by omega
      have hL : ∀ X, singleLen n X ≤ B := fun X => by
        dsimp only [singleLen]; split_ifs <;> omega
      have hbv : b.evalLen ρ (singleLen n) ≤ B ^ b.polyExp :=
        NumTerm.evalLen_le_pow B hB2 ρ (singleLen n) hρ hL b
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := by
        have hp := b.polyExp_pos
        simpa using Nat.pow_le_pow_right (by omega : 0 < B) hp
      have hsum := sumSize_le_pw (M := B' ^ φ.sizeExp)
        ((List.range (b.evalLen ρ (singleLen n))).map fun i => pwTranslate n (updateEnv ρ x i) φ)
        (fun f hf => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
          have hi_lt := List.mem_range.mp hi
          refine pwTranslate_size_le_pow n φ B' (Nat.le_trans hB hBB') (updateEnv ρ x i) fun y => ?_
          by_cases hy : y = x
          · subst hy; simp only [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hi_lt) hbv
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB')
      rw [List.length_map, List.length_range] at hsum
      have hprod : b.evalLen ρ (singleLen n) * B' ^ φ.sizeExp ≤ B ^ (b.polyExp * (φ.sizeExp + 1)) := by
        calc b.evalLen ρ (singleLen n) * B' ^ φ.sizeExp
              ≤ B' * B' ^ φ.sizeExp := Nat.mul_le_mul_right _ hbv
          _ = B' ^ (φ.sizeExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = B ^ (b.polyExp * (φ.sizeExp + 1)) := by dsimp only [B']; rw [← Nat.pow_mul]
      have hpos : 1 ≤ B ^ (b.polyExp * (φ.sizeExp + 1)) := Nat.pow_pos (by omega)
      dsimp only [pwTranslate, AC02Formula.size, SigmaB0Form.sizeExp]
      calc 1 + AC02Formula.size.sumSize _
            ≤ 1 + B ^ (b.polyExp * (φ.sizeExp + 1)) := Nat.add_le_add_left (Nat.le_trans hsum hprod) 1
        _ ≤ 2 * B ^ (b.polyExp * (φ.sizeExp + 1)) := by omega
        _ ≤ B * B ^ (b.polyExp * (φ.sizeExp + 1)) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (b.polyExp * (φ.sizeExp + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .bEx x b φ, B, hB, ρ, hρ => by
      have hB2 : 2 ≤ B := by omega
      have hL : ∀ X, singleLen n X ≤ B := fun X => by
        dsimp only [singleLen]; split_ifs <;> omega
      have hbv : b.evalLen ρ (singleLen n) ≤ B ^ b.polyExp :=
        NumTerm.evalLen_le_pow B hB2 ρ (singleLen n) hρ hL b
      let B' := B ^ b.polyExp
      have hBB' : B ≤ B' := by
        have hp := b.polyExp_pos
        simpa using Nat.pow_le_pow_right (by omega : 0 < B) hp
      have hsum := sumSize_le_pw (M := B' ^ φ.sizeExp)
        ((List.range (b.evalLen ρ (singleLen n))).map fun i => pwTranslate n (updateEnv ρ x i) φ)
        (fun f hf => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
          have hi_lt := List.mem_range.mp hi
          refine pwTranslate_size_le_pow n φ B' (Nat.le_trans hB hBB') (updateEnv ρ x i) fun y => ?_
          by_cases hy : y = x
          · subst hy; simp only [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hi_lt) hbv
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB')
      rw [List.length_map, List.length_range] at hsum
      have hprod : b.evalLen ρ (singleLen n) * B' ^ φ.sizeExp ≤ B ^ (b.polyExp * (φ.sizeExp + 1)) := by
        calc b.evalLen ρ (singleLen n) * B' ^ φ.sizeExp
              ≤ B' * B' ^ φ.sizeExp := Nat.mul_le_mul_right _ hbv
          _ = B' ^ (φ.sizeExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = B ^ (b.polyExp * (φ.sizeExp + 1)) := by dsimp only [B']; rw [← Nat.pow_mul]
      have hpos : 1 ≤ B ^ (b.polyExp * (φ.sizeExp + 1)) := Nat.pow_pos (by omega)
      dsimp only [pwTranslate, AC02Formula.size, SigmaB0Form.sizeExp]
      calc 1 + AC02Formula.size.sumSize _
            ≤ 1 + B ^ (b.polyExp * (φ.sizeExp + 1)) := Nat.add_le_add_left (Nat.le_trans hsum hprod) 1
        _ ≤ 2 * B ^ (b.polyExp * (φ.sizeExp + 1)) := by omega
        _ ≤ B * B ^ (b.polyExp * (φ.sizeExp + 1)) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (b.polyExp * (φ.sizeExp + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- `pwTranslate` is invariant under fresh binder renaming (`SigmaB0Form.freshen`). -/
theorem pwTranslate_freshen (n : Nat) :
    ∀ (φ : SigmaB0Form) (ren ρ ρ' : Nat → Nat) (next : Nat),
      (∀ x ≤ φ.maxVar, ren x < next) →
      (∀ x ≤ φ.maxVar, ρ' (ren x) = ρ x) →
      pwTranslate n ρ' (φ.freshen ren next).1 = pwTranslate n ρ φ
  | .eq t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .le t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .lt t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .mem t X, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' _ t hρ]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      rw [pwTranslate_freshen n φ ren ρ ρ' next hlt hρ]
  | .and φ ψ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      have h1 := pwTranslate_freshen n φ ren ρ ρ' next
        (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
      have hle := φ.freshen_le_snd ren next
      have h2 := pwTranslate_freshen n ψ ren ρ ρ' (φ.freshen ren next).2
        (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _))) hle)
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
      rw [h1, h2]
  | .or φ ψ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      have h1 := pwTranslate_freshen n φ ren ρ ρ' next
        (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_left _ _)))
      have hle := φ.freshen_le_snd ren next
      have h2 := pwTranslate_freshen n ψ ren ρ ρ' (φ.freshen ren next).2
        (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _))) hle)
        (fun x hx => hρ x (Nat.le_trans hx (Nat.le_max_right _ _)))
      rw [h1, h2]
  | .bAll x b φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      have hb : (b.mapVar ren).evalLen ρ' (singleLen n) = b.evalLen ρ (singleLen n) :=
        NumTerm.evalLen_mapVar ren ρ ρ' _ b fun y hy =>
          hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]
      congr 1; apply List.map_congr_left; intro i _
      refine pwTranslate_freshen n φ (updateEnv ren x next) (updateEnv ρ x i)
        (updateEnv ρ' next i) (next + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · have hy_max : y ≤ (SigmaB0Form.bAll x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y hy_max)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
        · have hy_max : y ≤ (SigmaB0Form.bAll x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hne : ren y ≠ next := Nat.ne_of_lt (hlt y hy_max)
          rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
          exact hρ y hy_max
  | .bEx x b φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, pwTranslate]
      have hb : (b.mapVar ren).evalLen ρ' (singleLen n) = b.evalLen ρ (singleLen n) :=
        NumTerm.evalLen_mapVar ren ρ ρ' _ b fun y hy =>
          hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]
      congr 1; apply List.map_congr_left; intro i _
      refine pwTranslate_freshen n φ (updateEnv ren x next) (updateEnv ρ x i)
        (updateEnv ρ' next i) (next + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · have hy_max : y ≤ (SigmaB0Form.bEx x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y hy_max)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
        · have hy_max : y ≤ (SigmaB0Form.bEx x b φ).maxVar :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hne : ren y ≠ next := Nat.ne_of_lt (hlt y hy_max)
          rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
          exact hρ y hy_max

private theorem pwTranslate_substNumRaw (n x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.boundVarsGe (s.maxVar + 1) →
      pwTranslate n ρ (φ.substNumRaw x s) =
        pwTranslate n (updateEnv ρ x (s.evalLen ρ (singleLen n))) φ
  | .eq t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      simp only [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .le t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      simp only [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .lt t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      simp only [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .mem t X, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      rw [NumTerm.evalLen_substNum]
  | .const _, _, _ => rfl
  | .neg φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      rw [pwTranslate_substNumRaw n x s φ ρ hbv]
  | .and φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      rw [pwTranslate_substNumRaw n x s φ ρ hbv.1, pwTranslate_substNumRaw n x s ψ ρ hbv.2]
  | .or φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      rw [pwTranslate_substNumRaw n x s φ ρ hbv.1, pwTranslate_substNumRaw n x s ψ ρ hbv.2]
  | .bAll y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro i _
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ (singleLen n))) y i =
            updateEnv ρ y i := by
          funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
        rw [hupd]
      · simp only [hyx, ↓reduceIte]
        rw [pwTranslate_substNumRaw n x s φ (updateEnv ρ y i) hbv.2]
        have hs : s.evalLen (updateEnv ρ y i) (singleLen n) = s.evalLen ρ (singleLen n) :=
          evalLen_update_above s ρ (singleLen n) y i (by have := hbv.1; omega)
        have hcomm : updateEnv (updateEnv ρ y i) x (s.evalLen (updateEnv ρ y i) (singleLen n)) =
            updateEnv (updateEnv ρ x (s.evalLen ρ (singleLen n))) y i := by
          rw [hs]; funext z
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv, hyx]
          · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx]
        rw [hcomm]
  | .bEx y b φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substNumRaw, pwTranslate]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro i _
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ (singleLen n))) y i =
            updateEnv ρ y i := by
          funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
        rw [hupd]
      · simp only [hyx, ↓reduceIte]
        rw [pwTranslate_substNumRaw n x s φ (updateEnv ρ y i) hbv.2]
        have hs : s.evalLen (updateEnv ρ y i) (singleLen n) = s.evalLen ρ (singleLen n) :=
          evalLen_update_above s ρ (singleLen n) y i (by have := hbv.1; omega)
        have hcomm : updateEnv (updateEnv ρ y i) x (s.evalLen (updateEnv ρ y i) (singleLen n)) =
            updateEnv (updateEnv ρ x (s.evalLen ρ (singleLen n))) y i := by
          rw [hs]; funext z
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv, hyx]
          · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx]
        rw [hcomm]

/-- Syntactic commutation of `pwTranslate` with capture-free `SigmaB0Form.substNum`:
`⟦φ[s/x]⟧_{n, ρ} = ⟦φ⟧_{n, ρ[x ↦ s(ρ, n)]}` identically as `AC02Formula n`. -/
theorem pwTranslate_substNum (n x : Nat) (s : NumTerm) (φ : SigmaB0Form) (ρ : Nat → Nat) :
    pwTranslate n ρ (φ.substNum x s) =
      pwTranslate n (updateEnv ρ x (s.evalLen ρ (singleLen n))) φ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [pwTranslate_substNumRaw n x s _ ρ hbv]
  exact pwTranslate_freshen n φ id (updateEnv ρ x (s.evalLen ρ (singleLen n)))
    (updateEnv ρ x (s.evalLen ρ (singleLen n))) next
    (fun y hy => by dsimp only [id, next]; omega) (fun _ _ => rfl)

/-- `pwTranslate` depends only on variables `≤ φ.maxVar`. -/
theorem pwTranslate_congr_env (n : Nat) :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat),
      (∀ x ≤ φ.maxVar, ρ₁ x = ρ₂ x) →
      pwTranslate n ρ₁ φ = pwTranslate n ρ₂ φ := by
  intro φ ρ₁ ρ₂ h
  have h1 := pwTranslate_freshen n φ id ρ₁ ρ₂ (φ.maxVar + 1) (fun x hx => Nat.lt_succ_of_le hx)
    (fun x hx => (h x hx).symm)
  have h2 := pwTranslate_freshen n φ id ρ₂ ρ₂ (φ.maxVar + 1) (fun x hx => Nat.lt_succ_of_le hx)
    (fun _ _ => rfl)
  exact h1.symm.trans h2

private theorem ac0Eval_len_pw (x : Word) (gs : List AC0ParityLowerBound.AC0GateOp)
    (prev : List Bool) :
    (AC0ParityLowerBound.ac0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold AC0ParityLowerBound.ac0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Eval_append_pw (x : Word)
    (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp) (prev : List Bool) :
    AC0ParityLowerBound.ac0EvalGates x (gs₁ ++ gs₂) prev =
      AC0ParityLowerBound.ac0EvalGates x gs₂ (AC0ParityLowerBound.ac0EvalGates x gs₁ prev) := by
  unfold AC0ParityLowerBound.ac0EvalGates
  exact List.foldl_append

private theorem ac0Eval_prefix_pw (x : Word)
    (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp) (prev : List Bool)
    (i : Nat) (hi : i < prev.length + gs₁.length) :
    OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates x (gs₁ ++ gs₂) prev) i =
      OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates x gs₁ prev) i := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, ac0Eval_append_pw, AC0ParityLowerBound.ac0EvalGates,
        List.foldl_cons, List.foldl_nil, OracleCircuit.lookup,
        List.getElem?_append_left (by rw [ac0Eval_len_pw, List.length_append]; omega)]
      exact ih

private theorem ac0Eval_push_last_pw (x : Word)
    (gs : List AC0ParityLowerBound.AC0GateOp) (g : AC0ParityLowerBound.AC0GateOp) :
    OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (AC0ParityLowerBound.ac0EvalGates x gs []) := by
  rw [ac0Eval_append_pw, AC0ParityLowerBound.ac0EvalGates, List.foldl_cons, List.foldl_nil,
    OracleCircuit.lookup,
    List.getElem?_append_right (by rw [ac0Eval_len_pw, List.length_nil, Nat.zero_add]),
    ac0Eval_len_pw, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero]
  rfl

private theorem ac0Depths_len_pw (gs : List AC0ParityLowerBound.AC0GateOp) :
    (AC0ParityLowerBound.ac0Depths gs).length = gs.length := by
  unfold AC0ParityLowerBound.ac0Depths
  suffices h : ∀ (l : List AC0ParityLowerBound.AC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [AC0ParityLowerBound.ac0GateDepth acc g]) ds).length =
        ds.length + l.length by
    have h1 := h gs []; rwa [List.length_nil, Nat.zero_add] at h1
  intro l
  induction l with
  | nil => intro ds; rfl
  | cons g gs ih =>
      intro ds
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem ac0Depths_prefix_pw (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp)
    (i : Nat) (hi : i < gs₁.length) :
    (AC0ParityLowerBound.ac0Depths (gs₁ ++ gs₂)).getD i 0 =
      (AC0ParityLowerBound.ac0Depths gs₁).getD i 0 := by
  induction gs₂ using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton gs' g ih =>
      rw [← List.append_assoc, AC0ParityLowerBound.ac0Depths, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change (AC0ParityLowerBound.ac0Depths (gs₁ ++ gs') ++
        [AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths (gs₁ ++ gs')) g]).getD
        i 0 = _
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [ac0Depths_len_pw, List.length_append]; omega)]
      exact ih

private theorem ac0Depths_push_last_pw (gs : List AC0ParityLowerBound.AC0GateOp)
    (g : AC0ParityLowerBound.AC0GateOp) :
    (AC0ParityLowerBound.ac0Depths (gs ++ [g])).getD gs.length 0 =
      AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) g := by
  rw [AC0ParityLowerBound.ac0Depths, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (AC0ParityLowerBound.ac0Depths gs ++
    [AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths gs) g]).getD gs.length 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ac0Depths_len_pw]),
    ac0Depths_len_pw, Nat.sub_self, List.getElem?_cons_zero]
  rfl

private structure PWAC0CompileState (n maxD : Nat) where
  gates : List AC0ParityLowerBound.AC0GateOp
  wf : ∀ i < gates.length, (gates.getD i (.const false)).valid n i = true
  depthOk : ∀ i < gates.length, (AC0ParityLowerBound.ac0Depths gates).getD i 0 ≤ maxD

private theorem foldl_max_depth_getD_le_pw (ds : List Nat) (maxD : Nat)
    (h : ∀ i < ds.length, ds.getD i 0 ≤ maxD) :
    ds.foldl max 0 ≤ maxD := by
  suffices gen : ∀ (xs : List Nat) (acc : Nat),
      acc ≤ maxD → (∀ i < xs.length, xs.getD i 0 ≤ maxD) → xs.foldl max acc ≤ maxD from
    gen ds 0 (Nat.zero_le maxD) h
  intro xs
  induction xs with
  | nil => intro acc ha _; exact ha
  | cons x xs ih =>
      intro acc ha hx
      rw [List.foldl_cons]
      refine ih (max acc x) (Nat.max_le.mpr ⟨ha, hx 0 (Nat.zero_lt_succ _)⟩) fun i hi => ?_
      exact hx (i + 1) (Nat.succ_lt_succ hi)

private theorem foldl_max_gateDepth_le_pw (ds : List Nat) (srcs : List Nat) (k : Nat)
    (h : ∀ s ∈ srcs, ds.getD s 0 ≤ k) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ k := by
  suffices gen : ∀ (ss : List Nat) (acc : Nat),
      acc ≤ k → (∀ s ∈ ss, ds.getD s 0 ≤ k) →
      ss.foldl (fun a s => max a (ds.getD s 0)) acc ≤ k from
    gen srcs 0 (Nat.zero_le k) h
  intro ss
  induction ss with
  | nil => intro acc ha _; exact ha
  | cons s ss ih =>
      intro acc ha hs
      exact ih (max acc (ds.getD s 0)) (Nat.max_le.mpr ⟨ha, hs s List.mem_cons_self⟩)
        fun u hu => hs u (List.mem_cons_of_mem s hu)

private def pwCompilePushGate {n maxD : Nat} (st : PWAC0CompileState n maxD)
    (g : AC0ParityLowerBound.AC0GateOp)
    (hg_wf : g.valid n st.gates.length = true)
    (hg_d : AC0ParityLowerBound.ac0GateDepth (AC0ParityLowerBound.ac0Depths st.gates) g ≤ maxD) :
    { p : PWAC0CompileState n maxD × Nat //
      p.1.gates = st.gates ++ [g] ∧ p.2 = st.gates.length } := by
  let st' : PWAC0CompileState n maxD :=
    { gates := st.gates ++ [g]
      wf := fun i hi => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < st.gates.length
        · have hget : (st.gates ++ [g]).getD i (.const false) =
              st.gates.getD i (.const false) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; rfl
          rw [hget]; exact st.wf i hlt
        · have heq : i = st.gates.length := by omega
          subst heq
          have hget : (st.gates ++ [g]).getD st.gates.length (.const false) = g := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero]; rfl
          rw [hget]; exact hg_wf
      depthOk := fun i hi => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < st.gates.length
        · rw [ac0Depths_prefix_pw _ _ _ hlt]; exact st.depthOk i hlt
        · have heq : i = st.gates.length := by omega
          subst heq
          rw [ac0Depths_push_last_pw]; exact hg_d }
  exact ⟨(st', st.gates.length), rfl, rfl⟩

private theorem depth_mem_le_maxDepth_pw {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (f : AC02Formula n),
      f ∈ fs → f.depth ≤ AC02Formula.depth.maxDepth fs
  | [], _, h => False.elim (by cases h)
  | g :: gs, f, hf => by
      dsimp only [AC02Formula.depth.maxDepth]
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (depth_mem_le_maxDepth_pw gs f hrest) (Nat.le_max_right _ _)

mutual
  private def pwCompileAC02Aux {n maxD : Nat} (st : PWAC0CompileState n maxD) :
      (φ : AC02Formula n) → φ.hasNoXor = true → φ.depth ≤ maxD →
      { p : PWAC0CompileState n maxD × Nat //
        (∃ ext, p.1.gates = st.gates ++ ext) ∧
        p.1.gates.length = st.gates.length + φ.size ∧
        p.2 < p.1.gates.length ∧
        (AC0ParityLowerBound.ac0Depths p.1.gates).getD p.2 0 ≤ φ.depth ∧
        ∀ w : Word, w.length = n →
          OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates []) p.2 =
            φ.eval (ConstructiveKarpLipton.wordAssignment w) }
    | .var v, _, _ => by
        let r := pwCompilePushGate st (.input v.val) (decide_eq_true v.isLt) (Nat.zero_le maxD)
        refine ⟨r.1, ⟨[.input v.val], r.2.1⟩, ?_, ?_, ?_, fun w _ => ?_⟩
        · rw [r.2.1, List.length_append, List.length_singleton]; rfl
        · rw [r.2.1, r.2.2, List.length_append, List.length_singleton]; omega
        · rw [r.2.1, r.2.2, ac0Depths_push_last_pw]; exact Nat.le_refl 0
        · rw [r.2.1, r.2.2, ac0Eval_push_last_pw]; rfl
    | .const b, _, _ => by
        let r := pwCompilePushGate st (.const b) rfl (Nat.zero_le maxD)
        refine ⟨r.1, ⟨[.const b], r.2.1⟩, ?_, ?_, ?_, fun w _ => ?_⟩
        · rw [r.2.1, List.length_append, List.length_singleton]; rfl
        · rw [r.2.1, r.2.2, List.length_append, List.length_singleton]; omega
        · rw [r.2.1, r.2.2, ac0Depths_push_last_pw]; exact Nat.le_refl 0
        · rw [r.2.1, r.2.2, ac0Eval_push_last_pw]; rfl
    | .neg φ, hnox, hd => by
        let r1 := pwCompileAC02Aux st φ hnox hd
        let r2 := pwCompilePushGate r1.1.1 (.neg r1.1.2) (decide_eq_true r1.2.2.2.1)
          (Nat.le_trans r1.2.2.2.2.1 hd)
        refine ⟨r2.1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          exact ⟨ext1 ++ [.neg r1.1.2], by rw [r2.2.1, hext1, List.append_assoc]⟩
        · rw [r2.2.1, List.length_append, List.length_singleton, r1.2.2.1]
          dsimp only [AC02Formula.size]; omega
        · rw [r2.2.1, r2.2.2, List.length_append, List.length_singleton]; omega
        · rw [r2.2.1, r2.2.2, ac0Depths_push_last_pw]; exact r1.2.2.2.2.1
        · rw [r2.2.1, r2.2.2, ac0Eval_push_last_pw]
          dsimp only [AC0ParityLowerBound.AC0GateOp.eval, AC02Formula.eval]
          rw [r1.2.2.2.2.2 w hw]
    | .andList fs, hnox, hd => by
        have hhd : ∀ f ∈ fs, f.depth ≤ maxD := fun f hf =>
          Nat.le_trans (depth_mem_le_maxDepth_pw fs f hf) (by
            dsimp only [AC02Formula.depth] at hd; omega)
        let r1 := pwCompileAC02List st fs hnox hhd
        have hwfG : (AC0ParityLowerBound.AC0GateOp.andGate r1.1.2).valid n r1.1.1.gates.length =
            true := by
          dsimp only [AC0ParityLowerBound.AC0GateOp.valid]
          rw [List.all_eq_true]; intro s hs
          exact decide_eq_true (r1.2.2.2.1 s hs)
        have hdg_le : AC0ParityLowerBound.ac0GateDepth
            (AC0ParityLowerBound.ac0Depths r1.1.1.gates) (.andGate r1.1.2) ≤
            (AC02Formula.andList fs).depth := by
          dsimp only [AC0ParityLowerBound.ac0GateDepth, AC02Formula.depth]
          exact Nat.add_le_add_left (foldl_max_gateDepth_le_pw _ _ _ fun s hs => by
            obtain ⟨f, hf_mem, _, hf_d, _⟩ := r1.2.2.2.2.1 s hs
            exact Nat.le_trans hf_d (depth_mem_le_maxDepth_pw fs f hf_mem)) 1
        let r2 := pwCompilePushGate r1.1.1 (.andGate r1.1.2) hwfG (Nat.le_trans hdg_le hd)
        refine ⟨r2.1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          exact ⟨ext1 ++ [.andGate r1.1.2], by rw [r2.2.1, hext1, List.append_assoc]⟩
        · rw [r2.2.1, List.length_append, List.length_singleton, r1.2.2.1]
          dsimp only [AC02Formula.size]; omega
        · rw [r2.2.1, r2.2.2, List.length_append, List.length_singleton]; omega
        · rw [r2.2.1, r2.2.2, ac0Depths_push_last_pw]; exact hdg_le
        · rw [r2.2.1, r2.2.2, ac0Eval_push_last_pw]
          dsimp only [AC0ParityLowerBound.AC0GateOp.eval, AC02Formula.eval]
          rw [evalAnd_eq_all_pw]; exact (r1.2.2.2.2.2 w hw).1
    | .orList fs, hnox, hd => by
        have hhd : ∀ f ∈ fs, f.depth ≤ maxD := fun f hf =>
          Nat.le_trans (depth_mem_le_maxDepth_pw fs f hf) (by
            dsimp only [AC02Formula.depth] at hd; omega)
        let r1 := pwCompileAC02List st fs hnox hhd
        have hwfG : (AC0ParityLowerBound.AC0GateOp.orGate r1.1.2).valid n r1.1.1.gates.length =
            true := by
          dsimp only [AC0ParityLowerBound.AC0GateOp.valid]
          rw [List.all_eq_true]; intro s hs
          exact decide_eq_true (r1.2.2.2.1 s hs)
        have hdg_le : AC0ParityLowerBound.ac0GateDepth
            (AC0ParityLowerBound.ac0Depths r1.1.1.gates) (.orGate r1.1.2) ≤
            (AC02Formula.orList fs).depth := by
          dsimp only [AC0ParityLowerBound.ac0GateDepth, AC02Formula.depth]
          exact Nat.add_le_add_left (foldl_max_gateDepth_le_pw _ _ _ fun s hs => by
            obtain ⟨f, hf_mem, _, hf_d, _⟩ := r1.2.2.2.2.1 s hs
            exact Nat.le_trans hf_d (depth_mem_le_maxDepth_pw fs f hf_mem)) 1
        let r2 := pwCompilePushGate r1.1.1 (.orGate r1.1.2) hwfG (Nat.le_trans hdg_le hd)
        refine ⟨r2.1, ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          exact ⟨ext1 ++ [.orGate r1.1.2], by rw [r2.2.1, hext1, List.append_assoc]⟩
        · rw [r2.2.1, List.length_append, List.length_singleton, r1.2.2.1]
          dsimp only [AC02Formula.size]; omega
        · rw [r2.2.1, r2.2.2, List.length_append, List.length_singleton]; omega
        · rw [r2.2.1, r2.2.2, ac0Depths_push_last_pw]; exact hdg_le
        · rw [r2.2.1, r2.2.2, ac0Eval_push_last_pw]
          dsimp only [AC0ParityLowerBound.AC0GateOp.eval, AC02Formula.eval]
          rw [evalOr_eq_any_pw]; exact (r1.2.2.2.2.2 w hw).2
    | .xorList _, hnox, _ => by cases hnox

  private def pwCompileAC02List {n maxD : Nat} (st : PWAC0CompileState n maxD) :
      (fs : List (AC02Formula n)) → AC02Formula.hasNoXor.allNoXor fs = true →
      (∀ f ∈ fs, f.depth ≤ maxD) →
      { p : PWAC0CompileState n maxD × List Nat //
        (∃ ext, p.1.gates = st.gates ++ ext) ∧
        p.1.gates.length = st.gates.length + AC02Formula.size.sumSize fs ∧
        (∀ s ∈ p.2, s < p.1.gates.length) ∧
        (∀ s ∈ p.2, ∃ f ∈ fs, s < p.1.gates.length ∧
          (AC0ParityLowerBound.ac0Depths p.1.gates).getD s 0 ≤ f.depth ∧
          ∀ w : Word, w.length = n →
            OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates []) s =
              f.eval (ConstructiveKarpLipton.wordAssignment w)) ∧
        ∀ w : Word, w.length = n →
          p.2.all (OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates [])) =
            fs.all (AC02Formula.eval (ConstructiveKarpLipton.wordAssignment w)) ∧
          p.2.any (OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w p.1.gates [])) =
            fs.any (AC02Formula.eval (ConstructiveKarpLipton.wordAssignment w)) }
    | [], _, _ =>
        ⟨(st, []), ⟨[], (List.append_nil _).symm⟩, rfl,
          (fun _ h => by cases h), (fun _ h => by cases h), fun _ _ => ⟨rfl, rfl⟩⟩
    | f :: fs, hall, hhd => by
        simp only [AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hall
        let r1 := pwCompileAC02Aux st f hall.1 (hhd f List.mem_cons_self)
        let r2 := pwCompileAC02List r1.1.1 fs hall.2
          (fun g hg => hhd g (List.mem_cons_of_mem f hg))
        refine ⟨(r2.1.1, r1.1.2 :: r2.1.2), ?_, ?_, ?_, ?_, fun w hw => ?_⟩
        · obtain ⟨ext1, hext1⟩ := r1.2.1
          obtain ⟨ext2, hext2⟩ := r2.2.1
          exact ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩
        · rw [r2.2.2.1, r1.2.2.1, AC02Formula.size.sumSize, Nat.add_assoc]
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hrest
          · obtain ⟨ext2, hext2⟩ := r2.2.1
            rw [hext2, List.length_append]; omega
          · exact r2.2.2.2.1 s hrest
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hrest
          · obtain ⟨ext2, hext2⟩ := r2.2.1
            have hlt : r1.1.2 < r2.1.1.gates.length := by rw [hext2, List.length_append]; omega
            refine ⟨f, List.mem_cons_self, hlt, ?_, fun w hw => ?_⟩
            · rw [hext2, ac0Depths_prefix_pw _ _ _ r1.2.2.2.1]; exact r1.2.2.2.2.1
            · rw [hext2, ac0Eval_prefix_pw _ _ _ _ _
                (by rw [List.length_nil, Nat.zero_add]; exact r1.2.2.2.1)]
              exact r1.2.2.2.2.2 w hw
          · obtain ⟨g, hg_mem, hg_lt, hg_d, hg_ev⟩ := r2.2.2.2.2.1 s hrest
            exact ⟨g, List.mem_cons_of_mem f hg_mem, hg_lt, hg_d, hg_ev⟩
        · obtain ⟨ext2, hext2⟩ := r2.2.1
          have hfx : OracleCircuit.lookup (AC0ParityLowerBound.ac0EvalGates w r2.1.1.gates [])
              r1.1.2 = f.eval (ConstructiveKarpLipton.wordAssignment w) := by
            rw [hext2, ac0Eval_prefix_pw _ _ _ _ _
              (by rw [List.length_nil, Nat.zero_add]; exact r1.2.2.2.1)]
            exact r1.2.2.2.2.2 w hw
          have htail := r2.2.2.2.2.2 w hw
          simp only [List.all_cons, List.any_cons, hfx, htail.1, htail.2, and_self]
end

/-- Choice-free compilation of any XOR-free `AC02Formula n` into a well-formed
`AC0ParityLowerBound.AC0Circuit` preserving depth, gate count, and evaluation on all `n`-bit words. -/
def pwNoXorToAC0Circuit {n : Nat} (φ : AC02Formula n) (hnox : φ.hasNoXor = true) :
    { C : AC0ParityLowerBound.AC0Circuit //
      C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ φ.depth ∧ C.gates.length = φ.size ∧
      ∀ w : Word, w.length = n →
        C.eval w = φ.eval (ConstructiveKarpLipton.wordAssignment w) } := by
  let st0 : PWAC0CompileState n φ.depth :=
    { gates := []
      wf := fun _ h => False.elim (Nat.not_lt_zero _ h)
      depthOk := fun _ h => False.elim (Nat.not_lt_zero _ h) }
  let r := pwCompileAC02Aux st0 φ hnox (Nat.le_refl _)
  let C : AC0ParityLowerBound.AC0Circuit :=
    { varCount := n
      gates := r.1.1.gates
      output := r.1.2 }
  refine ⟨C, ⟨r.2.2.2.1, fun i => ?_⟩, rfl, ?_, ?_, fun w hw => r.2.2.2.2.2 w hw⟩
  · have hwf := r.1.1.wf i.val i.isLt
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt] at hwf
  · dsimp only [AC0ParityLowerBound.AC0Circuit.depth, C]
    exact foldl_max_depth_getD_le_pw _ _ fun i hi => by
      rw [ac0Depths_len_pw] at hi
      exact r.1.1.depthOk i hi
  · rw [r.2.2.1]; exact Nat.zero_add _

/-- **Paris–Wilkie (`1985`) `Σ^B_0` → Constant-Depth `AC⁰` Translation Theorem:**
For every `Σ^B_0` formula `φ` (closed in number variables, with free string variable `X₀`), there
exist constants `d = φ.qdepth` and `k = φ.sizeExp` such that for every input length `n`,
`pwTranslate n (fun _ => 0) φ` is an XOR-free `AC02Formula n` (and compiles via
`pwNoXorToAC0Circuit` to a well-formed `AC0Circuit`) of depth `≤ d`, size `≤ 1 * (n + 2) ^ k`,
computing `satSigmaB0 (fun _ => 0) (singleStr w) φ` on every `n`-bit word `w`. -/
theorem paris_wilkie_sigmaB0_to_ac0 (φ : SigmaB0Form) :
    ∃ d k : Nat, ∀ n : Nat,
      let ψ := pwTranslate n (fun _ => 0) φ
      ψ.hasNoXor = true ∧
      ψ.depth ≤ d ∧
      ψ.size ≤ 1 * (n + 2) ^ k ∧
      (∀ w : Word, w.length = n →
        ψ.eval (ConstructiveKarpLipton.wordAssignment w) =
          satSigmaB0 (fun _ => 0) (singleStr w) φ) ∧
      ∃ C : AC0ParityLowerBound.AC0Circuit,
        C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧ C.gates.length ≤ 1 * (n + 2) ^ k ∧
        ∀ w : Word, w.length = n →
          C.eval w = satSigmaB0 (fun _ => 0) (singleStr w) φ := by
  refine ⟨φ.qdepth, φ.sizeExp, fun n => ?_⟩
  have hnox : (pwTranslate n (fun _ => 0) φ).hasNoXor = true := pwTranslate_hasNoXor n φ _
  have hd : (pwTranslate n (fun _ => 0) φ).depth ≤ φ.qdepth := pwTranslate_depth_le n φ _
  have hsz : (pwTranslate n (fun _ => 0) φ).size ≤ 1 * (n + 2) ^ φ.sizeExp := by
    rw [Nat.one_mul]
    exact pwTranslate_size_le_pow n φ (n + 2) (Nat.le_refl _) (fun _ => 0) (fun _ => Nat.zero_le _)
  let Csub := pwNoXorToAC0Circuit (pwTranslate n (fun _ => 0) φ) hnox
  refine ⟨hnox, hd, hsz, fun w hw => eval_pwTranslate_word hw φ _, Csub.1,
    Csub.2.1, Csub.2.2.1, Nat.le_trans Csub.2.2.2.1 hd,
    Csub.2.2.2.2.1.symm ▸ hsz, fun w hw => ?_⟩
  rw [Csub.2.2.2.2.2 w hw, eval_pwTranslate_word hw φ _]

/-- Paris–Wilkie translation extended to `V⁰[2]`'s `Σ^B_0[2]` formulas, compiling `bParity` to
`AC02Formula.xorList`. -/
def pwTranslateMod2 (n : Nat) (ρ : Nat → Nat) : SigmaB0Mod2Form → AC02Formula n
  | .eq t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)))
  | .le t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) ≤ t₂.evalLen ρ (singleLen n)))
  | .lt t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) < t₂.evalLen ρ (singleLen n)))
  | .mem t X =>
      if X = 0 then
        let k := t.evalLen ρ (singleLen n)
        if hk : k < n then .var ⟨k, hk⟩ else .const false
      else .const false
  | .const b => .const b
  | .neg φ => .neg (pwTranslateMod2 n ρ φ)
  | .and φ ψ => .andList [pwTranslateMod2 n ρ φ, pwTranslateMod2 n ρ ψ]
  | .or φ ψ => .orList [pwTranslateMod2 n ρ φ, pwTranslateMod2 n ρ ψ]
  | .bAll x bound φ =>
      .andList ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateMod2 n (updateEnv ρ x i) φ)
  | .bEx x bound φ =>
      .orList ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateMod2 n (updateEnv ρ x i) φ)
  | .bParity x bound φ =>
      .xorList ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateMod2 n (updateEnv ρ x i) φ)

private theorem evalXor_eq_parityWord_pw {n : Nat} (a : Assignment n) :
    ∀ fs : List (AC02Formula n),
      AC02Formula.eval.evalXor a fs = AC0ParityLowerBound.parityWord (fs.map (AC02Formula.eval a))
  | [] => rfl
  | f :: fs => by
      rw [AC02Formula.eval.evalXor, List.map_cons, AC0ParityLowerBound.parityWord_cons,
        evalXor_eq_parityWord_pw a fs]

/-- Exact semantic agreement between `pwTranslateMod2` and `satSigmaB0Mod2` on all `n`-bit words. -/
theorem eval_pwTranslateMod2_word {n : Nat} {w : Word} (hw : w.length = n) :
    ∀ (φ : SigmaB0Mod2Form) (ρ : Nat → Nat),
      (pwTranslateMod2 n ρ φ).eval (ConstructiveKarpLipton.wordAssignment w) =
        satSigmaB0Mod2 ρ (singleStr w) φ
  | .eq t₁ t₂, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2, NumTerm.eval]
      simp only [singleStr_len, hw]
  | .le t₁ t₂, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2, NumTerm.eval]
      simp only [singleStr_len, hw]
  | .lt t₁ t₂, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2, NumTerm.eval]
      simp only [singleStr_len, hw]
  | .mem t X, ρ => by
      dsimp only [pwTranslateMod2, satSigmaB0Mod2, NumTerm.eval]
      rw [singleStr_len, hw]
      by_cases hX : X = 0
      · subst hX
        simp only [↓reduceIte, singleStr]
        by_cases hk : t.evalLen ρ (singleLen n) < n
        · simp only [hk, ↓reduceDIte, AC02Formula.eval, ConstructiveKarpLipton.wordAssignment]
        · simp only [hk, ↓reduceDIte, AC02Formula.eval, OracleCircuit.lookup]
          have hge : w.length ≤ t.evalLen ρ (singleLen n) := by omega
          rw [List.getElem?_eq_none hge]; rfl
      · simp only [hX, ↓reduceIte, singleStr, AC02Formula.eval, OracleCircuit.lookup,
          List.getElem?_nil, Option.getD_none]
  | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2]
      rw [eval_pwTranslateMod2_word hw φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, AC02Formula.eval.evalAnd, satSigmaB0Mod2]
      rw [Bool.and_true, eval_pwTranslateMod2_word hw φ ρ, eval_pwTranslateMod2_word hw ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, AC02Formula.eval.evalOr, satSigmaB0Mod2]
      rw [Bool.or_false, eval_pwTranslateMod2_word hw φ ρ, eval_pwTranslateMod2_word hw ψ ρ]
  | .bAll x b φ, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2, NumTerm.eval]
      rw [singleStr_len, hw, evalAnd_eq_all_pw, List.all_map]
      congr 1; funext i
      exact eval_pwTranslateMod2_word hw φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2, NumTerm.eval]
      rw [singleStr_len, hw, evalOr_eq_any_pw, List.any_map]
      congr 1; funext i
      exact eval_pwTranslateMod2_word hw φ (updateEnv ρ x i)
  | .bParity x b φ, ρ => by
      dsimp only [pwTranslateMod2, AC02Formula.eval, satSigmaB0Mod2, NumTerm.eval]
      rw [singleStr_len, hw, evalXor_eq_parityWord_pw, List.map_map]
      congr 1; apply List.map_congr_left; intro i _
      exact eval_pwTranslateMod2_word hw φ (updateEnv ρ x i)

/-- `pwTranslateMod2` compiles `parityMod2Form` directly to `AC02FregeWRPBarrier.parityAC02Formula n`
(depth `1`, size `n + 1`). -/
theorem pwTranslateMod2_parityMod2Form (n : Nat) :
    pwTranslateMod2 n (fun _ => 0) parityMod2Form = parityAC02Formula n := by
  dsimp only [parityMod2Form, pwTranslateMod2, parityAC02Formula, NumTerm.evalLen, singleLen]
  simp only [↓reduceIte]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, updateEnv_same, hi1,
    ↓reduceDIte, Fin.cast]

/-! ## Section 3: Unconditional `V⁰` Non-Definability of `PARITY` & `V⁰ ⊊ V⁰[2]` Definability -/

/-- A `Σ^B_0` formula `φ` defines `PARITY` if it agrees with `parityWord w` on every input word `w`
of every length. -/
def DefinesParitySigmaB0 (φ : SigmaB0Form) : Prop :=
  ∀ w : Word, satSigmaB0 (fun _ => 0) (singleStr w) φ = AC0ParityLowerBound.parityWord w

/-- A `Σ^B_0[2]` formula `φ` defines `PARITY` if it agrees with `parityWord w` on every input word. -/
def DefinesParitySigmaB0Mod2 (φ : SigmaB0Mod2Form) : Prop :=
  ∀ w : Word, satSigmaB0Mod2 (fun _ => 0) (singleStr w) φ = AC0ParityLowerBound.parityWord w

/-- **Unconditional `V⁰` Non-Definability of `PARITY` (via Razborov–Smolensky `PARITY ∉ AC⁰[3]`):**
No `Σ^B_0` formula of `V⁰` defines `PARITY` on arbitrary-length strings. -/
theorem v0_sigmaB0_cannot_define_parity (φ : SigmaB0Form) : ¬ DefinesParitySigmaB0 φ := by
  intro hdef
  let C : Nat → AC0ParityLowerBound.AC0Circuit := fun n =>
    (pwNoXorToAC0Circuit (pwTranslate n (fun _ => 0) φ) (pwTranslate_hasNoXor n φ _)).1
  have hnot := AC0ParityLowerBound.parity_not_in_AC0 φ.qdepth 1 φ.sizeExp C
    (fun n => (pwNoXorToAC0Circuit _ (pwTranslate_hasNoXor n φ _)).2.1)
    (fun n => (pwNoXorToAC0Circuit _ (pwTranslate_hasNoXor n φ _)).2.2.1)
    (fun n => Nat.le_trans (pwNoXorToAC0Circuit _ (pwTranslate_hasNoXor n φ _)).2.2.2.1
      (pwTranslate_depth_le n φ _))
    (fun n => by
      rw [(pwNoXorToAC0Circuit _ (pwTranslate_hasNoXor n φ _)).2.2.2.2.1, Nat.one_mul]
      exact pwTranslate_size_le_pow n φ (n + 2) (Nat.le_refl _) (fun _ => 0) (fun _ => Nat.zero_le _))
  apply hnot
  intro n w hw
  have hwl : w.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
  rw [(pwNoXorToAC0Circuit _ (pwTranslate_hasNoXor n φ _)).2.2.2.2.2 w hwl,
    eval_pwTranslate_word hwl φ _, hdef w]

/-- `V⁰[2]` defines `PARITY` via `parityMod2Form`, compiling at every length `n` to the depth-`1`,
size-`(n + 1)` formula `parityAC02Formula n`. -/
theorem v0_mod2_defines_parity :
    DefinesParitySigmaB0Mod2 parityMod2Form ∧
    ∀ n : Nat,
      pwTranslateMod2 n (fun _ => 0) parityMod2Form = parityAC02Formula n ∧
      (pwTranslateMod2 n (fun _ => 0) parityMod2Form).depth = 1 ∧
      (pwTranslateMod2 n (fun _ => 0) parityMod2Form).size = n + 1 := by
  refine ⟨fun w => ?_, fun n => ?_⟩
  · have h1 := eval_pwTranslateMod2_word (n := w.length) rfl parityMod2Form (fun _ => 0)
    rw [pwTranslateMod2_parityMod2Form, parityAC02Formula_eval_word rfl] at h1
    exact h1.symm
  · rw [pwTranslateMod2_parityMod2Form]
    exact ⟨rfl, parityAC02Formula_depth n, parityAC02Formula_size n⟩

/-- **Strict `Σ^B_0`-Definability Separation `V⁰ ⊊ V⁰[2]`:**
Every `Σ^B_0` formula embeds semantically into `Σ^B_0[2]` (`SigmaB0Form.toMod2`), `parityMod2Form`
in `V⁰[2]` defines `PARITY` with depth-`1` `AC⁰[2]` translation, and no `Σ^B_0` formula of `V⁰`
defines `PARITY`. -/
theorem v0_strictly_weaker_than_v0_mod2_definability :
    (∀ φ : SigmaB0Form, ∀ ρ σ, satSigmaB0Mod2 ρ σ φ.toMod2 = satSigmaB0 ρ σ φ) ∧
    DefinesParitySigmaB0Mod2 parityMod2Form ∧
    (∀ φ : SigmaB0Form, ¬ DefinesParitySigmaB0 φ) :=
  ⟨fun φ ρ σ => satSigmaB0Mod2_toMod2 ρ σ φ, v0_mod2_defines_parity.1,
    v0_sigmaB0_cannot_define_parity⟩

/-! ## Section 4: Constant-Depth `AC⁰`-Frege Sequent Calculus (`AC0FregeDerivation`) & `AC0BoundedProof` Link -/

mutual
  private def decEqAC02Formula {n : Nat} : (a b : AC02Formula n) → Decidable (a = b)
    | .var u, .var v =>
        match decEq u v with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun he => h (AC02Formula.var.inj he))
    | .const a, .const b =>
        match decEq a b with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun he => h (AC02Formula.const.inj he))
    | .neg f, .neg g =>
        match decEqAC02Formula f g with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun he => h (AC02Formula.neg.inj he))
    | .andList fs, .andList gs =>
        match decEqAC02List fs gs with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun he => h (AC02Formula.andList.inj he))
    | .orList fs, .orList gs =>
        match decEqAC02List fs gs with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun he => h (AC02Formula.orList.inj he))
    | .xorList fs, .xorList gs =>
        match decEqAC02List fs gs with
        | isTrue h => isTrue (h ▸ rfl)
        | isFalse h => isFalse (fun he => h (AC02Formula.xorList.inj he))
    | .var _, .const _ | .var _, .neg _ | .var _, .andList _ | .var _, .orList _
    | .var _, .xorList _ | .const _, .var _ | .const _, .neg _ | .const _, .andList _
    | .const _, .orList _ | .const _, .xorList _ | .neg _, .var _ | .neg _, .const _
    | .neg _, .andList _ | .neg _, .orList _ | .neg _, .xorList _ | .andList _, .var _
    | .andList _, .const _ | .andList _, .neg _ | .andList _, .orList _
    | .andList _, .xorList _ | .orList _, .var _ | .orList _, .const _ | .orList _, .neg _
    | .orList _, .andList _ | .orList _, .xorList _ | .xorList _, .var _
    | .xorList _, .const _ | .xorList _, .neg _ | .xorList _, .andList _
    | .xorList _, .orList _ => isFalse (fun h => nomatch h)

  private def decEqAC02List {n : Nat} : (xs ys : List (AC02Formula n)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (fun h => nomatch h)
    | _ :: _, [] => isFalse (fun h => nomatch h)
    | x :: xs, y :: ys =>
        match decEqAC02Formula x y, decEqAC02List xs ys with
        | isTrue hx, isTrue hxs => isTrue (hx ▸ hxs ▸ rfl)
        | isFalse hx, _ => isFalse (fun h => hx (List.cons.inj h).1)
        | _, isFalse hxs => isFalse (fun h => hxs (List.cons.inj h).2)
end

local instance (priority := high) instDecEqAC02FormulaCF {n : Nat} :
    DecidableEq (AC02Formula n) := decEqAC02Formula

/-- Two-sided propositional sequent `lhs ⇒ rhs` over `AC02Formula n`. -/
structure AC0Sequent (n : Nat) where
  lhs : List (AC02Formula n)
  rhs : List (AC02Formula n)
  deriving DecidableEq, Repr

/-- Semantic truth of sequent `S` under Boolean assignment `a`: `(⋀ S.lhs) → (⋁ S.rhs)`. -/
def AC0Sequent.eval {n : Nat} (a : Assignment n) (S : AC0Sequent n) : Bool :=
  !(S.lhs.all (AC02Formula.eval a)) || S.rhs.any (AC02Formula.eval a)

/-- Characterization of `AC0Sequent.eval a S = true` as universal-to-existential implication. -/
theorem AC0Sequent.eval_eq_true_iff {n : Nat} (a : Assignment n) (S : AC0Sequent n) :
    S.eval a = true ↔
      ((∀ φ ∈ S.lhs, φ.eval a = true) → ∃ ψ ∈ S.rhs, ψ.eval a = true) := by
  dsimp only [AC0Sequent.eval]
  cases hl : S.lhs.all (AC02Formula.eval a) <;> cases hr : S.rhs.any (AC02Formula.eval a)
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro hall
    have ht : S.lhs.all (AC02Formula.eval a) = true := List.all_eq_true.mpr hall
    rw [ht] at hl; cases hl
  · simp only [Bool.not_false, Bool.true_or, true_iff]
    intro _; exact List.any_eq_true.mp hr
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨ψ, hψ, hev⟩ := h (List.all_eq_true.mp hl)
    have ht : S.rhs.any (AC02Formula.eval a) = true := List.any_eq_true.mpr ⟨ψ, hψ, hev⟩
    rw [ht] at hr; cases hr
  · simp only [Bool.not_true, Bool.false_or, true_iff]
    intro _; exact List.any_eq_true.mp hr

/-- Maximum alternation depth of all formulas appearing in `S`. -/
def AC0Sequent.depth {n : Nat} (S : AC0Sequent n) : Nat :=
  max (AC02Formula.depth.maxDepth S.lhs) (AC02Formula.depth.maxDepth S.rhs)

/-- Total symbol size of all formulas appearing in `S`, plus `1`. -/
def AC0Sequent.size {n : Nat} (S : AC0Sequent n) : Nat :=
  AC02Formula.size.sumSize S.lhs + AC02Formula.size.sumSize S.rhs + 1

/-- Pure `AC⁰` check: returns `true` iff every formula in `S.lhs` and `S.rhs` is XOR-free. -/
def AC0Sequent.hasNoXor {n : Nat} (S : AC0Sequent n) : Bool :=
  S.lhs.all AC02Formula.hasNoXor && S.rhs.all AC02Formula.hasNoXor

/-- Decidable list inclusion `xs ⊆ ys` via `List.contains`. -/
def listSubsetBool {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all fun x => ys.contains x

/-- Specification of `listSubsetBool`: `true` iff every element of `xs` occurs in `ys`. -/
theorem listSubsetBool_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    listSubsetBool xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  dsimp only [listSubsetBool]
  rw [List.all_eq_true]
  constructor
  · intro h x hx; exact List.elem_iff.mp (h x hx)
  · intro h x hx; exact List.elem_iff.mpr (h x hx)

/-- Choice-free specialization of `listSubsetBool_eq_true_iff` to `AC02Formula n` lists using the
local structural `DecidableEq` instance. -/
theorem listSubsetBool_ac0_eq_true_iff {n : Nat} (xs ys : List (AC02Formula n)) :
    @listSubsetBool (AC02Formula n) instDecEqAC02FormulaCF xs ys = true ↔ ∀ x ∈ xs, x ∈ ys :=
  @listSubsetBool_eq_true_iff (AC02Formula n) instDecEqAC02FormulaCF xs ys

/-- Single DAG derivation step in pure `AC⁰`-Frege sequent calculus (`PK`) over XOR-free
`AC02Formula n` formulas. -/
inductive AC0FregeStep (n : Nat) where
  | ax (φ : AC02Formula n)
  | hyp (c : PigeonholeTreeResolution.Clause n)
  | constFalseL
  | constTrueR
  | struct (i : Nat) (Γ' Δ' : List (AC02Formula n))
  | cut (i j : Nat) (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
  | negL (i : Nat) (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
  | negR (i : Nat) (φ : AC02Formula n) (Γ Δ : List (AC02Formula n))
  | andL (i k : Nat) (fs Γ Δ : List (AC02Formula n))
  | andR (idxs : List Nat) (fs Γ Δ : List (AC02Formula n))
  | orL (idxs : List Nat) (fs Γ Δ : List (AC02Formula n))
  | orR (i k : Nat) (fs Γ Δ : List (AC02Formula n))
  deriving DecidableEq, Repr

/-- Sequent produced by an `AC0FregeStep n`. -/
def AC0FregeStep.sequent {n : Nat} : AC0FregeStep n → AC0Sequent n
  | .ax φ => ⟨[φ], [φ]⟩
  | .hyp c => ⟨[], [clauseToAC02 c]⟩
  | .constFalseL => ⟨[.const false], []⟩
  | .constTrueR => ⟨[], [.const true]⟩
  | .struct _ Γ' Δ' => ⟨Γ', Δ'⟩
  | .cut _ _ _ Γ Δ => ⟨Γ, Δ⟩
  | .negL _ φ Γ Δ => ⟨.neg φ :: Γ, Δ⟩
  | .negR _ φ Γ Δ => ⟨Γ, .neg φ :: Δ⟩
  | .andL _ _ fs Γ Δ => ⟨.andList fs :: Γ, Δ⟩
  | .andR _ fs Γ Δ => ⟨Γ, .andList fs :: Δ⟩
  | .orL _ fs Γ Δ => ⟨.orList fs :: Γ, Δ⟩
  | .orR _ _ fs Γ Δ => ⟨Γ, .orList fs :: Δ⟩

/-- Decidable local validity of `AC0FregeStep n` relative to `cnf` and prior sequents `prev`. -/
def AC0FregeStep.isValid {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (AC0Sequent n)) : AC0FregeStep n → Bool
  | .ax φ => φ.hasNoXor
  | .hyp c => decide (c ∈ cnf)
  | .constFalseL | .constTrueR => true
  | .struct i Γ' Δ' =>
      match prev[i]? with
      | some S =>
          listSubsetBool S.lhs Γ' && listSubsetBool S.rhs Δ' &&
          Γ'.all AC02Formula.hasNoXor && Δ'.all AC02Formula.hasNoXor
      | none => false
  | .cut i j φ Γ Δ =>
      decide (prev[i]? = some ⟨Γ, φ :: Δ⟩) && decide (prev[j]? = some ⟨φ :: Γ, Δ⟩)
  | .negL i φ Γ Δ => decide (prev[i]? = some ⟨Γ, φ :: Δ⟩)
  | .negR i φ Γ Δ => decide (prev[i]? = some ⟨φ :: Γ, Δ⟩)
  | .andL i k fs Γ Δ =>
      decide (k < fs.length) && fs.all AC02Formula.hasNoXor &&
      decide (prev[i]? = some ⟨fs.getD k (.const false) :: Γ, Δ⟩)
  | .andR idxs fs Γ Δ =>
      decide (idxs.length = fs.length) &&
      Γ.all AC02Formula.hasNoXor && Δ.all AC02Formula.hasNoXor &&
      (idxs.zip fs).all fun p => decide (prev[p.1]? = some ⟨Γ, p.2 :: Δ⟩)
  | .orL idxs fs Γ Δ =>
      decide (idxs.length = fs.length) &&
      Γ.all AC02Formula.hasNoXor && Δ.all AC02Formula.hasNoXor &&
      (idxs.zip fs).all fun p => decide (prev[p.1]? = some ⟨p.2 :: Γ, Δ⟩)
  | .orR i k fs Γ Δ =>
      decide (k < fs.length) && fs.all AC02Formula.hasNoXor &&
      decide (prev[i]? = some ⟨Γ, fs.getD k (.const false) :: Δ⟩)

/-- Execute a list of `AC0FregeStep n`s starting from `prev`, accumulating all derived sequents. -/
def ac0FregeRun {n : Nat} (prev : List (AC0Sequent n)) :
    List (AC0FregeStep n) → List (AC0Sequent n)
  | [] => prev
  | s :: ss => ac0FregeRun (prev ++ [s.sequent]) ss

/-- Check that every step in `ss` is valid relative to `cnf` and the running sequent trace. -/
def ac0FregeStepsValid {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (AC0Sequent n)) : List (AC0FregeStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && ac0FregeStepsValid cnf (prev ++ [s.sequent]) ss

/-- Length of the sequent trace produced by `ac0FregeRun prev ss`. -/
theorem ac0FregeRun_length {n : Nat} (prev : List (AC0Sequent n)) (ss : List (AC0FregeStep n)) :
    (ac0FregeRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [ac0FregeRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Append law for `ac0FregeRun`. -/
theorem ac0FregeRun_append {n : Nat} (prev : List (AC0Sequent n)) (s₁ s₂ : List (AC0FregeStep n)) :
    ac0FregeRun prev (s₁ ++ s₂) = ac0FregeRun (ac0FregeRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ac0FregeRun, ih]

/-- Append law for `ac0FregeStepsValid`. -/
theorem ac0FregeStepsValid_append {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (prev : List (AC0Sequent n)) (s₁ s₂ : List (AC0FregeStep n)) :
    ac0FregeStepsValid cnf prev (s₁ ++ s₂) =
      (ac0FregeStepsValid cnf prev s₁ && ac0FregeStepsValid cnf (ac0FregeRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp only [List.nil_append, ac0FregeStepsValid, ac0FregeRun, Bool.true_and]
  | cons s ss ih =>
      simp only [List.cons_append, ac0FregeStepsValid, ac0FregeRun, ih, Bool.and_assoc]

private theorem clauseToAC02_hasNoXor {n : Nat} (c : PigeonholeTreeResolution.Clause n) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.hasNoXor]
  rw [allNoXor_eq_all_pw, List.all_map, List.all_eq_true]
  intro l _
  simp only [Function.comp_apply, litToAC02]
  cases l.sign <;> rfl

/-- Every valid `AC0FregeStep n` preserves XOR-freeness (`AC0Sequent.hasNoXor = true`). -/
theorem AC0FregeStep.hasNoXor_of_valid {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {prev : List (AC0Sequent n)} {s : AC0FregeStep n}
    (hv : s.isValid cnf prev = true)
    (hprev : ∀ S ∈ prev, S.hasNoXor = true) :
    s.sequent.hasNoXor = true := by
  cases s with
  | ax φ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent, AC0Sequent.hasNoXor] at hv ⊢
      simp [hv]
  | hyp c =>
      dsimp only [AC0FregeStep.sequent, AC0Sequent.hasNoXor]
      simp [clauseToAC02_hasNoXor c]
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent, AC0Sequent.hasNoXor] at hv ⊢
      cases hi : prev[i]? with
      | none => simp [hi] at hv
      | some S =>
          simp only [hi, Bool.and_eq_true] at hv
          exact (Bool.and_eq_true _ _).mpr ⟨hv.1.2, hv.2⟩
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      rw [Bool.and_eq_true] at hv
      have h1 := hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.1))
      dsimp only [AC0Sequent.hasNoXor] at h1 ⊢
      simp only [Bool.and_eq_true, List.all_cons] at h1 ⊢
      exact ⟨h1.1, h1.2.2⟩
  | negL i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      have h1 := hprev _ (List.mem_of_getElem? (of_decide_eq_true hv))
      dsimp only [AC0Sequent.hasNoXor] at h1 ⊢
      simp only [Bool.and_eq_true, List.all_cons, AC02Formula.hasNoXor] at h1 ⊢
      exact ⟨⟨h1.2.1, h1.1⟩, h1.2.2⟩
  | negR i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      have h1 := hprev _ (List.mem_of_getElem? (of_decide_eq_true hv))
      dsimp only [AC0Sequent.hasNoXor] at h1 ⊢
      simp only [Bool.and_eq_true, List.all_cons, AC02Formula.hasNoXor] at h1 ⊢
      exact ⟨h1.1.2, ⟨h1.1.1, h1.2⟩⟩
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      simp only [Bool.and_eq_true] at hv
      have h1 := hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2))
      dsimp only [AC0Sequent.hasNoXor] at h1 ⊢
      simp only [Bool.and_eq_true, List.all_cons, AC02Formula.hasNoXor, allNoXor_eq_all_pw] at h1 ⊢
      exact ⟨⟨hv.1.2, h1.1.2⟩, h1.2⟩
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hall := List.all_eq_true.mp hv.2
      dsimp only [AC0Sequent.hasNoXor]
      simp only [Bool.and_eq_true, List.all_cons, AC02Formula.hasNoXor, allNoXor_eq_all_pw]
      refine ⟨hv.1.1.2, ⟨List.all_eq_true.mpr fun f hf => ?_, hv.1.2⟩⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hzip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
      have hmem := hprev _ (List.mem_of_getElem? (of_decide_eq_true (hall _ hzip)))
      dsimp only [AC0Sequent.hasNoXor] at hmem
      simp only [Bool.and_eq_true, List.all_cons] at hmem
      exact hmem.2.1
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hall := List.all_eq_true.mp hv.2
      dsimp only [AC0Sequent.hasNoXor]
      simp only [Bool.and_eq_true, List.all_cons, AC02Formula.hasNoXor, allNoXor_eq_all_pw]
      refine ⟨⟨List.all_eq_true.mpr fun f hf => ?_, hv.1.1.2⟩, hv.1.2⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
      have hzip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
      have hmem := hprev _ (List.mem_of_getElem? (of_decide_eq_true (hall _ hzip)))
      dsimp only [AC0Sequent.hasNoXor] at hmem
      simp only [Bool.and_eq_true, List.all_cons] at hmem
      exact hmem.1.1
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid, AC0FregeStep.sequent] at hv ⊢
      simp only [Bool.and_eq_true] at hv
      have h1 := hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2))
      dsimp only [AC0Sequent.hasNoXor] at h1 ⊢
      simp only [Bool.and_eq_true, List.all_cons, AC02Formula.hasNoXor, allNoXor_eq_all_pw] at h1 ⊢
      exact ⟨h1.1, ⟨hv.1.2, h1.2.2⟩⟩

/-- Local semantic soundness of a valid `AC0FregeStep n`. -/
theorem AC0FregeStep.sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
    {prev : List (AC0Sequent n)} {s : AC0FregeStep n}
    (hv : s.isValid cnf prev = true) {a : Assignment n}
    (ha : cnf.eval a = true)
    (hprev : ∀ S ∈ prev, S.eval a = true) :
    s.sequent.eval a = true := by
  rw [AC0Sequent.eval_eq_true_iff]
  cases s with
  | ax φ =>
      intro h; exact ⟨φ, List.mem_cons_self, h φ List.mem_cons_self⟩
  | hyp c =>
      intro _
      have hc : c ∈ cnf := of_decide_eq_true hv
      refine ⟨clauseToAC02 c, List.mem_cons_self, ?_⟩
      rw [clauseToAC02_eval]
      exact (PigeonholeTreeResolution.CNF.eval_eq_true_iff cnf a).mp ha c hc
  | constFalseL =>
      intro h; have h1 := h (.const false) List.mem_cons_self; cases h1
  | constTrueR =>
      intro _; exact ⟨.const true, List.mem_cons_self, rfl⟩
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hi : prev[i]? with
      | none => simp [hi] at hv
      | some S =>
          simp only [hi, Bool.and_eq_true] at hv
          have hL := (listSubsetBool_eq_true_iff S.lhs Γ').mp hv.1.1.1
          have hR := (listSubsetBool_eq_true_iff S.rhs Δ').mp hv.1.1.2
          have hS := (AC0Sequent.eval_eq_true_iff a S).mp (hprev S (List.mem_of_getElem? hi))
          intro hall
          obtain ⟨ψ, hψS, hψev⟩ := hS fun φ hφ => hall φ (hL φ hφ)
          exact ⟨ψ, hR ψ hψS, hψev⟩
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have h1 := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.1)))
      have h2 := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2)))
      intro hall
      obtain ⟨ψ, hψ, hψev⟩ := h1 hall
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact h2 fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · exact hψev
          · exact hall γ hγ'
      · exact ⟨ψ, hrest, hψev⟩
  | negL i φ Γ Δ =>
      have h1 := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv)))
      intro hall
      have hneg := hall (.neg φ) List.mem_cons_self
      obtain ⟨ψ, hψ, hψev⟩ := h1 fun γ hγ => hall γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hψ with rfl | hrest
      · dsimp only [AC02Formula.eval] at hneg; rw [hψev] at hneg; cases hneg
      · exact ⟨ψ, hrest, hψev⟩
  | negR i φ Γ Δ =>
      have h1 := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv)))
      intro hall
      cases hφ : φ.eval a with
      | false =>
          exact ⟨.neg φ, List.mem_cons_self, by simp [AC02Formula.eval, hφ]⟩
      | true =>
          obtain ⟨ψ, hψ, hψev⟩ := h1 fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · exact hφ
            · exact hall γ hγ'
          exact ⟨ψ, List.mem_cons_of_mem _ hψ, hψev⟩
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      have h1 := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2)))
      intro hall
      have hand := hall (.andList fs) List.mem_cons_self
      rw [AC02Formula.eval, evalAnd_eq_all_pw, List.all_eq_true] at hand
      apply h1
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact hand _ (List.getElem_mem hk)
      · exact hall γ (List.mem_cons_of_mem _ hγ')
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hall_zip := List.all_eq_true.mp hv.2
      intro hall
      cases hfs : fs.all (AC02Formula.eval a) with
      | true =>
          refine ⟨.andList fs, List.mem_cons_self, ?_⟩
          rw [AC02Formula.eval, evalAnd_eq_all_pw, hfs]
      | false =>
          have hex : ∃ f ∈ fs, f.eval a = false := by
            clear * - hfs
            induction fs with
            | nil => cases hfs
            | cons f rest ih =>
                simp only [List.all_cons, Bool.and_eq_false_iff] at hfs
                rcases hfs with hf | hrest
                · exact ⟨f, List.mem_cons_self, hf⟩
                · obtain ⟨g, hg, hgev⟩ := ih hrest
                  exact ⟨g, List.mem_cons_of_mem _ hg, hgev⟩
          obtain ⟨f, hf_mem, hf_ev⟩ := hex
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf_mem
          have hzip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
            rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
          have hp := (AC0Sequent.eval_eq_true_iff a _).mp
            (hprev _ (List.mem_of_getElem? (of_decide_eq_true (hall_zip _ hzip))))
          obtain ⟨ψ, hψ, hψev⟩ := hp hall
          rcases List.mem_cons.mp hψ with rfl | hrest
          · rw [hf_ev] at hψev; cases hψev
          · exact ⟨ψ, List.mem_cons_of_mem _ hrest, hψev⟩
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hlen : idxs.length = fs.length := of_decide_eq_true hv.1.1.1
      have hall_zip := List.all_eq_true.mp hv.2
      intro hall
      have hor := hall (.orList fs) List.mem_cons_self
      rw [AC02Formula.eval, evalOr_eq_any_pw, List.any_eq_true] at hor
      obtain ⟨f, hf_mem, hf_ev⟩ := hor
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf_mem
      have hzip : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hk], by simp⟩
      have hp := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true (hall_zip _ hzip))))
      exact hp fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact hf_ev
        · exact hall γ (List.mem_cons_of_mem _ hγ')
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1.1
      have h1 := (AC0Sequent.eval_eq_true_iff a _).mp
        (hprev _ (List.mem_of_getElem? (of_decide_eq_true hv.2)))
      intro hall
      obtain ⟨ψ, hψ, hψev⟩ := h1 hall
      rcases List.mem_cons.mp hψ with rfl | hrest
      · refine ⟨.orList fs, List.mem_cons_self, ?_⟩
        rw [AC02Formula.eval, evalOr_eq_any_pw, List.any_eq_true]
        refine ⟨fs[k]'hk, List.getElem_mem hk, ?_⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hψev
      · exact ⟨ψ, List.mem_cons_of_mem _ hrest, hψev⟩

private theorem ac0FregeStepsValid_sound_inv {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (steps : List (AC0FregeStep n)) :
    ∀ (prev : List (AC0Sequent n)) (a : Assignment n),
      cnf.eval a = true →
      ac0FregeStepsValid cnf prev steps = true →
      (∀ S ∈ prev, S.eval a = true) →
      ∀ S ∈ ac0FregeRun prev steps, S.eval a = true := by
  induction steps with
  | nil => intro prev _ _ _ hprev S hS; exact hprev S hS
  | cons s ss ih =>
      intro prev a ha hv hprev S hS
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.sequent]) a ha hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact AC0FregeStep.sound hv.1 ha hprev
      · exact hS

private theorem ac0FregeStepsValid_hasNoXor_inv {n : Nat} (cnf : PigeonholeTreeResolution.CNF n)
    (steps : List (AC0FregeStep n)) :
    ∀ (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      (∀ S ∈ prev, S.hasNoXor = true) →
      ∀ S ∈ ac0FregeRun prev steps, S.hasNoXor = true := by
  induction steps with
  | nil => intro prev _ hprev S hS; exact hprev S hS
  | cons s ss ih =>
      intro prev hv hprev S hS
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      apply ih (prev ++ [s.sequent]) hv.2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · obtain rfl := List.mem_singleton.mp h2
          exact AC0FregeStep.hasNoXor_of_valid hv.1 hprev
      · exact hS

/-- Concrete constant-depth pure `AC⁰`-Frege sequent derivation of `target : AC0Sequent n` from
`cnf` at alternation depth bound `d` (forbidding all `⊕` gates). -/
structure AC0FregeDerivation {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d : Nat)
    (target : AC0Sequent n) where
  steps : List (AC0FregeStep n)
  valid : ac0FregeStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (ac0FregeRun [] steps).getD (steps.length - 1) ⟨[], []⟩ = target
  depth_le : (ac0FregeRun [] steps).foldl (fun acc S => max acc S.depth) 0 ≤ d
  no_xor : (ac0FregeRun [] steps).all AC0Sequent.hasNoXor = true

/-- Total symbol size of an `AC0FregeDerivation`. -/
def AC0FregeDerivation.symbolSize {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d : Nat}
    {target : AC0Sequent n} (π : AC0FregeDerivation cnf d target) : Nat :=
  (ac0FregeRun [] π.steps).foldl (fun acc S => acc + S.size) 0 + 1

/-- Step count of an `AC0FregeDerivation`. -/
def AC0FregeDerivation.stepCount {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d : Nat}
    {target : AC0Sequent n} (π : AC0FregeDerivation cnf d target) : Nat :=
  π.steps.length

/-- Concrete constant-depth pure `AC⁰`-Frege refutation of `cnf` deriving the empty sequent
`⟨[], []⟩`. -/
abbrev AC0FregeRefutation {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d : Nat) :=
  AC0FregeDerivation cnf d ⟨[], []⟩

/-- **Soundness of Constant-Depth `AC⁰`-Frege Sequent Derivations (`[propext, Quot.sound]`):**
Every `AC0FregeDerivation cnf d target` certifies `cnf.eval a = true → target.eval a = true`. -/
theorem ac0Frege_sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d : Nat}
    {target : AC0Sequent n} (π : AC0FregeDerivation cnf d target) :
    ∀ a : Assignment n, cnf.eval a = true → target.eval a = true := by
  intro a ha
  have hall := ac0FregeStepsValid_sound_inv cnf π.steps [] a ha π.valid (fun _ h => by cases h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmem : (ac0FregeRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈
      ac0FregeRun [] π.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hev := hall _ hmem
  rwa [π.last_eq] at hev

/-- Every `AC0FregeRefutation cnf d` certifies `cnf.Unsatisfiable`. -/
theorem ac0Frege_refutation_sound {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d : Nat}
    (π : AC0FregeRefutation cnf d) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have h := ac0Frege_sound π a ha
      cases h

/-- Depth-`d` pure `AC⁰`-Frege sequent calculus (`PK_d`) packaged as a `CNFProofSystem`. -/
def ac0PKFregeSystem (d : Nat) : CNFProofSystem where
  Proof := fun cnf => AC0FregeRefutation cnf d
  size := fun π => π.symbolSize
  sound := fun π => ac0Frege_refutation_sound π

/-! ### Incremental `AC0FregeBuilder` and Derived Sequent Combinators -/

/-- Incremental builder accumulating valid, XOR-free `AC0FregeStep n` steps within depth `d` and
per-sequent size bound `maxSz`. -/
structure AC0FregeBuilder {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d maxSz : Nat) where
  steps : List (AC0FregeStep n)
  valid : ac0FregeStepsValid cnf [] steps = true
  depth_le : ∀ S ∈ ac0FregeRun [] steps, S.depth ≤ d
  size_le : ∀ S ∈ ac0FregeRun [] steps, S.size ≤ maxSz

/-- Empty `AC0FregeBuilder` at any depth and sequent-size bound. -/
def AC0FregeBuilder.empty {n : Nat} (cnf : PigeonholeTreeResolution.CNF n) (d maxSz : Nat) :
    AC0FregeBuilder cnf d maxSz where
  steps := []
  valid := rfl
  depth_le := fun _ h => by cases h
  size_le := fun _ h => by cases h

/-- Safe list lookup helper for sequent traces. -/
def ac0FregeGet {n : Nat} (l : List (AC0Sequent n)) (i : Nat) : Option (AC0Sequent n) :=
  l[i]?

private theorem ac0FregeRun_prefix {n : Nat} :
    ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)) (i : Nat),
      i < prev.length → ac0FregeGet (ac0FregeRun prev ss) i = prev[i]?
  | [], _, _, _ => rfl
  | s :: ss, prev, i, hi => by
      have h := ac0FregeRun_prefix ss (prev ++ [s.sequent]) i
        (by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hi)
      dsimp only [ac0FregeGet] at h ⊢
      rw [ac0FregeRun, h, List.getElem?_append_left hi]

private theorem ac0FregeRun_push_get {n : Nat} (steps : List (AC0FregeStep n))
    (s : AC0FregeStep n) :
    ac0FregeGet (ac0FregeRun [] (steps ++ [s])) steps.length = some s.sequent := by
  dsimp only [ac0FregeGet]
  rw [ac0FregeRun_append, ac0FregeRun, ac0FregeRun,
    List.getElem?_append_right (by rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]),
    ac0FregeRun_length, List.length_nil, Nat.zero_add, Nat.sub_self, List.getElem?_cons_zero]

/-- Appending further steps preserves every previously derived sequent at its original index. -/
theorem ac0FregeRun_mono_get {n : Nat} (s1 s2 : List (AC0FregeStep n)) (i : Nat)
    (S : AC0Sequent n) (h : ac0FregeGet (ac0FregeRun [] s1) i = some S) :
    ac0FregeGet (ac0FregeRun [] (s1 ++ s2)) i = some S := by
  dsimp only [ac0FregeGet] at h ⊢
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have hp := ac0FregeRun_prefix s2 (ac0FregeRun [] s1) i hi
  dsimp only [ac0FregeGet] at hp
  rw [ac0FregeRun_append, hp, h]

/-- Append one valid step to an `AC0FregeBuilder`, returning the updated builder and new line
index. -/
def AC0FregeBuilder.push {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (s : AC0FregeStep n)
    (hv : s.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : s.sequent.depth ≤ d) (hs : s.sequent.size ≤ maxSz) :
    { p : AC0FregeBuilder cnf d maxSz × Nat //
      p.1.steps = b.steps ++ [s] ∧
      p.2 = b.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some s.sequent } := by
  let b' : AC0FregeBuilder cnf d maxSz :=
    { steps := b.steps ++ [s]
      valid := by
        rw [ac0FregeStepsValid_append, b.valid, Bool.true_and]
        dsimp only [ac0FregeStepsValid]
        rw [hv]; rfl
      depth_le := fun S hS => by
        rw [ac0FregeRun_append, ac0FregeRun, ac0FregeRun] at hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact b.depth_le S h1
        · obtain rfl := List.mem_singleton.mp h2; exact hd
      size_le := fun S hS => by
        rw [ac0FregeRun_append, ac0FregeRun, ac0FregeRun] at hS
        rcases List.mem_append.mp hS with h1 | h2
        · exact b.size_le S h1
        · obtain rfl := List.mem_singleton.mp h2; exact hs }
  exact ⟨(b', b.steps.length), rfl, rfl, ac0FregeRun_push_get b.steps s⟩

private theorem foldl_max_seqDepth_le {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc d : Nat),
      acc ≤ d → (∀ S ∈ l, S.depth ≤ d) → l.foldl (fun a S => max a S.depth) acc ≤ d
  | [], _, _, hacc, _ => hacc
  | S :: ss, acc, d, hacc, hall =>
      foldl_max_seqDepth_le ss (max acc S.depth) d
        (Nat.max_le.mpr ⟨hacc, hall S List.mem_cons_self⟩)
        (fun T hT => hall T (List.mem_cons_of_mem S hT))

private theorem foldl_sum_seqSize_le {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc maxSz : Nat),
      (∀ S ∈ l, S.size ≤ maxSz) →
      l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * maxSz
  | [], _, _, _ => by simp
  | S :: ss, acc, maxSz, hall => by
      have ih := foldl_sum_seqSize_le ss (acc + S.size) maxSz
        (fun T hT => hall T (List.mem_cons_of_mem S hT))
      have hS := hall S List.mem_cons_self
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

/-- Extract a finished `AC0FregeDerivation cnf d target` from an `AC0FregeBuilder` whose last line
is `target`. -/
def AC0FregeBuilder.toDerivation {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat}
    {target : AC0Sequent n} (b : AC0FregeBuilder cnf d maxSz) (hne : b.steps ≠ [])
    (hlast : ac0FregeGet (ac0FregeRun [] b.steps) (b.steps.length - 1) = some target) :
    AC0FregeDerivation cnf d target where
  steps := b.steps
  valid := b.valid
  nonempty := hne
  last_eq := by
    dsimp only [ac0FregeGet] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]; rfl
  depth_le := foldl_max_seqDepth_le (ac0FregeRun [] b.steps) 0 d (Nat.zero_le d) b.depth_le
  no_xor := List.all_eq_true.mpr (ac0FregeStepsValid_hasNoXor_inv cnf b.steps [] b.valid
    (fun _ h => by cases h))

/-- Total symbol size of `b.toDerivation` is bounded by `b.steps.length * maxSz + 1`. -/
theorem AC0FregeBuilder.toDerivation_symbolSize_le {n : Nat}
    {cnf : PigeonholeTreeResolution.CNF n} {d maxSz : Nat} {target : AC0Sequent n}
    (b : AC0FregeBuilder cnf d maxSz) (hne : b.steps ≠ [])
    (hlast : ac0FregeGet (ac0FregeRun [] b.steps) (b.steps.length - 1) = some target) :
    (b.toDerivation hne hlast).symbolSize ≤ b.steps.length * maxSz + 1 := by
  dsimp only [AC0FregeBuilder.toDerivation, AC0FregeDerivation.symbolSize]
  have h := foldl_sum_seqSize_le (ac0FregeRun [] b.steps) 0 maxSz b.size_le
  rw [ac0FregeRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at h
  omega

/-- Widen the depth and size bounds of an `AC0FregeBuilder`. -/
def AC0FregeBuilder.widen {n : Nat} {cnf : PigeonholeTreeResolution.CNF n} {d₁ d₂ s₁ s₂ : Nat}
    (b : AC0FregeBuilder cnf d₁ s₁) (hd : d₁ ≤ d₂) (hs : s₁ ≤ s₂) :
    AC0FregeBuilder cnf d₂ s₂ where
  steps := b.steps
  valid := b.valid
  depth_le := fun S hS => Nat.le_trans (b.depth_le S hS) hd
  size_le := fun S hS => Nat.le_trans (b.size_le S hS) hs

/-! ### `Σ^B_0`-Definable String Functions & Capture-Free String Substitution -/

/-- Congruence of `satSigmaB0` under number assignments agreeing on all variables `≤ φ.maxVar`. -/
theorem satSigmaB0_congr_env (σ : Nat → Word) (φ : SigmaB0Form) (ρ₁ ρ₂ : Nat → Nat)
    (h : ∀ x ≤ φ.maxVar, ρ₁ x = ρ₂ x) :
    satSigmaB0 ρ₁ σ φ = satSigmaB0 ρ₂ σ φ := by
  have h1 := satSigmaB0_freshen σ φ id ρ₁ ρ₂ (φ.maxVar + 1) (fun x hx => Nat.lt_succ_of_le hx)
    (fun x hx => (h x hx).symm)
  have h2 := satSigmaB0_freshen σ φ id ρ₂ ρ₂ (φ.maxVar + 1) (fun x hx => Nat.lt_succ_of_le hx)
    (fun _ _ => rfl)
  exact h1.symm.trans h2

/-- Decidable check for whether string variable `Y` occurs in a `NumTerm`. -/
def NumTerm.hasStrVar (Y : Nat) : NumTerm → Bool
  | .var _ | .zero | .one => false
  | .len Z => decide (Z = Y)
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.hasStrVar Y || t₂.hasStrVar Y

/-- Decidable check for whether string variable `Y` occurs in a `SigmaB0Form`. -/
def SigmaB0Form.hasStrVar (Y : Nat) : SigmaB0Form → Bool
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => t₁.hasStrVar Y || t₂.hasStrVar Y
  | .mem t Z => t.hasStrVar Y || decide (Z = Y)
  | .const _ => false
  | .neg φ => φ.hasStrVar Y
  | .and φ ψ | .or φ ψ => φ.hasStrVar Y || ψ.hasStrVar Y
  | .bAll _ b φ | .bEx _ b φ => b.hasStrVar Y || φ.hasStrVar Y

/-- Substitute length term `lenT` for `.len Y` inside a `NumTerm`. -/
def NumTerm.substStrLen : NumTerm → Nat → NumTerm → NumTerm
  | .var x, _, _ => .var x
  | .zero, _, _ => .zero
  | .one, _, _ => .one
  | .len Z, Y, lenT => if Z = Y then lenT else .len Z
  | .add t₁ t₂, Y, lenT => .add (t₁.substStrLen Y lenT) (t₂.substStrLen Y lenT)
  | .mul t₁ t₂, Y, lenT => .mul (t₁.substStrLen Y lenT) (t₂.substStrLen Y lenT)

/-- Semantic evaluation of `NumTerm.substStrLen`. -/
theorem NumTerm.evalLen_substStrLen (Y : Nat) (lenT : NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm,
      (t.substStrLen Y lenT).evalLen ρ L = t.evalLen ρ (updateEnv L Y (lenT.evalLen ρ L))
  | .var _ | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen, updateEnv]
      by_cases hZ : Z = Y <;> simp [hZ, NumTerm.evalLen]
  | .add t₁ t₂ => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen]
      rw [NumTerm.evalLen_substStrLen Y lenT ρ L t₁, NumTerm.evalLen_substStrLen Y lenT ρ L t₂]
  | .mul t₁ t₂ => by
      dsimp only [NumTerm.substStrLen, NumTerm.evalLen]
      rw [NumTerm.evalLen_substStrLen Y lenT ρ L t₁, NumTerm.evalLen_substStrLen Y lenT ρ L t₂]

/-- If `Y` does not occur in `t`, then `t.substStrLen Y lenT = t`. -/
theorem NumTerm.substStrLen_unused (Y : Nat) (lenT : NumTerm) :
    ∀ t : NumTerm, t.hasStrVar Y = false → t.substStrLen Y lenT = t
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      have hne : Z ≠ Y := of_decide_eq_false h
      simp [NumTerm.substStrLen, hne]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substStrLen]
      rw [NumTerm.substStrLen_unused Y lenT t₁ h.1, NumTerm.substStrLen_unused Y lenT t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substStrLen]
      rw [NumTerm.substStrLen_unused Y lenT t₁ h.1, NumTerm.substStrLen_unused Y lenT t₂ h.2]

/-- Updating an unused string length entry `Y` leaves `NumTerm.evalLen` unchanged. -/
theorem evalLen_updateStr_unused (Y : Nat) (v : Nat) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, t.hasStrVar Y = false → t.evalLen ρ (updateEnv L Y v) = t.evalLen ρ L
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Z, h => by
      have hne : Z ≠ Y := of_decide_eq_false h
      simp [NumTerm.evalLen, updateEnv_ne _ _ hne]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [evalLen_updateStr_unused Y v ρ L t₁ h.1, evalLen_updateStr_unused Y v ρ L t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [evalLen_updateStr_unused Y v ρ L t₁ h.1, evalLen_updateStr_unused Y v ρ L t₂ h.2]

/-- Updating an unused string variable `Y` leaves `satSigmaB0` unchanged. -/
theorem satSigmaB0_updateStr_unused (Y : Nat) (w : Word) (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.hasStrVar Y = false →
      satSigmaB0 ρ (updateEnv σ Y w) φ = satSigmaB0 ρ σ φ
  | .eq t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [satSigmaB0, NumTerm.eval]
      simp only [hL, evalLen_updateStr_unused Y w.length ρ _ t₁ h.1,
        evalLen_updateStr_unused Y w.length ρ _ t₂ h.2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .le t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [satSigmaB0, NumTerm.eval]
      simp only [hL, evalLen_updateStr_unused Y w.length ρ _ t₁ h.1,
        evalLen_updateStr_unused Y w.length ρ _ t₂ h.2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [satSigmaB0, NumTerm.eval]
      simp only [hL, evalLen_updateStr_unused Y w.length ρ _ t₁ h.1,
        evalLen_updateStr_unused Y w.length ρ _ t₂ h.2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t Z, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hne : Z ≠ Y := of_decide_eq_false h.2
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0, NumTerm.eval]
      rw [updateEnv_ne _ _ hne, hL, evalLen_updateStr_unused Y w.length ρ _ t h.1]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => by
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateStr_unused Y w σ φ ρ h]
  | .and φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateStr_unused Y w σ φ ρ h.1, satSigmaB0_updateStr_unused Y w σ ψ ρ h.2]
  | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateStr_unused Y w σ φ ρ h.1, satSigmaB0_updateStr_unused Y w σ ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0, NumTerm.eval]
      rw [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1]
      congr 1; funext i
      exact satSigmaB0_updateStr_unused Y w σ φ (updateEnv ρ x i) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0, NumTerm.eval]
      rw [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1]
      congr 1; funext i
      exact satSigmaB0_updateStr_unused Y w σ φ (updateEnv ρ x i) h.2

/-- A `Σ^B_0`-definable string function (`AC⁰`-computable bit-vector function) producing a word of
length `lenTerm` whose `i`-th bit is determined by `bitForm` with `bitVar := i`. -/
structure SigmaB0StrDef where
  lenTerm : NumTerm
  bitVar : Nat
  bitForm : SigmaB0Form
  deriving DecidableEq, Repr

/-- Evaluate a `SigmaB0StrDef` to a concrete `Word` under two-sorted assignment `(ρ, σ)`. -/
def SigmaB0StrDef.eval (ρ : Nat → Nat) (σ : Nat → Word) (F : SigmaB0StrDef) : Word :=
  (List.range (F.lenTerm.eval ρ σ)).map fun i => satSigmaB0 (updateEnv ρ F.bitVar i) σ F.bitForm

/-- Length of `F.eval ρ σ` equals `F.lenTerm.eval ρ σ`. -/
@[simp] theorem SigmaB0StrDef.eval_length (ρ : Nat → Nat) (σ : Nat → Word) (F : SigmaB0StrDef) :
    (F.eval ρ σ).length = F.lenTerm.eval ρ σ := by
  simp [SigmaB0StrDef.eval]

/-- Bit lookup of `F.eval ρ σ` at index `k`. -/
theorem SigmaB0StrDef.eval_lookup (ρ : Nat → Nat) (σ : Nat → Word) (F : SigmaB0StrDef) (k : Nat) :
    OracleCircuit.lookup (F.eval ρ σ) k =
      (decide (k < F.lenTerm.eval ρ σ) && satSigmaB0 (updateEnv ρ F.bitVar k) σ F.bitForm) := by
  dsimp only [SigmaB0StrDef.eval, OracleCircuit.lookup]
  by_cases hk : k < F.lenTerm.eval ρ σ
  · rw [decide_eq_true hk, Bool.true_and, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  · rw [decide_eq_false hk, Bool.false_and, List.getElem?_eq_none (by simp; omega)]; rfl

/-- Maximum number variable occurring in `F.lenTerm` or `F.bitForm`. -/
def SigmaB0StrDef.maxVar (F : SigmaB0StrDef) : Nat :=
  max F.lenTerm.maxVar (max F.bitVar F.bitForm.maxVar)

/-- Raw substitution of string function `F` for string variable `Y` inside a `SigmaB0Form`. -/
def SigmaB0Form.substStrRaw (Y : Nat) (F : SigmaB0StrDef) : SigmaB0Form → SigmaB0Form
  | .eq t₁ t₂ => .eq (t₁.substStrLen Y F.lenTerm) (t₂.substStrLen Y F.lenTerm)
  | .le t₁ t₂ => .le (t₁.substStrLen Y F.lenTerm) (t₂.substStrLen Y F.lenTerm)
  | .lt t₁ t₂ => .lt (t₁.substStrLen Y F.lenTerm) (t₂.substStrLen Y F.lenTerm)
  | .mem t Z =>
      let t' := t.substStrLen Y F.lenTerm
      if Z = Y then .and (.lt t' F.lenTerm) (F.bitForm.substNum F.bitVar t')
      else .mem t' Z
  | .const b => .const b
  | .neg φ => .neg (φ.substStrRaw Y F)
  | .and φ ψ => .and (φ.substStrRaw Y F) (ψ.substStrRaw Y F)
  | .or φ ψ => .or (φ.substStrRaw Y F) (ψ.substStrRaw Y F)
  | .bAll x b φ => .bAll x (b.substStrLen Y F.lenTerm) (φ.substStrRaw Y F)
  | .bEx x b φ => .bEx x (b.substStrLen Y F.lenTerm) (φ.substStrRaw Y F)

private theorem strDef_eval_update_above (F : SigmaB0StrDef) (ρ : Nat → Nat) (σ : Nat → Word)
    (x i : Nat) (hx : F.maxVar < x) :
    F.eval (updateEnv ρ x i) σ = F.eval ρ σ := by
  have hl : F.lenTerm.eval (updateEnv ρ x i) σ = F.lenTerm.eval ρ σ :=
    evalLen_update_above F.lenTerm ρ _ x i (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
  dsimp only [SigmaB0StrDef.eval]
  rw [hl]
  apply List.map_congr_left; intro j _
  have hne : x ≠ F.bitVar :=
    Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hx)
  refine satSigmaB0_congr_env σ F.bitForm _ _ fun z hz => ?_
  by_cases hzb : z = F.bitVar
  · subst hzb; simp
  · have hzx : z ≠ x :=
      Nat.ne_of_lt (Nat.lt_of_le_of_lt hz
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hx))
    simp [updateEnv, hzb, hzx]

private theorem satSigmaB0_substStrRaw (Y : Nat) (F : SigmaB0StrDef) (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.boundVarsGe (F.maxVar + 1) →
      satSigmaB0 ρ σ (φ.substStrRaw Y F) = satSigmaB0 ρ (updateEnv σ Y (F.eval ρ σ)) φ
  | .eq t₁ t₂, ρ, _ => by
      have hL : (fun Z => (updateEnv σ Y (F.eval ρ σ) Z).length) =
          updateEnv (fun Z => (σ Z).length) Y (F.lenTerm.eval ρ σ) := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0, NumTerm.eval]
      simp only [hL, NumTerm.evalLen_substStrLen]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .le t₁ t₂, ρ, _ => by
      have hL : (fun Z => (updateEnv σ Y (F.eval ρ σ) Z).length) =
          updateEnv (fun Z => (σ Z).length) Y (F.lenTerm.eval ρ σ) := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0, NumTerm.eval]
      simp only [hL, NumTerm.evalLen_substStrLen]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .lt t₁ t₂, ρ, _ => by
      have hL : (fun Z => (updateEnv σ Y (F.eval ρ σ) Z).length) =
          updateEnv (fun Z => (σ Z).length) Y (F.lenTerm.eval ρ σ) := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0, NumTerm.eval]
      simp only [hL, NumTerm.evalLen_substStrLen]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t Z, ρ, _ => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have ht : (t.substStrLen Y F.lenTerm).eval ρ σ = t.eval ρ (updateEnv σ Y (F.eval ρ σ)) := by
        dsimp only [NumTerm.eval]; rw [hL, NumTerm.evalLen_substStrLen]; rfl
      dsimp only [SigmaB0Form.substStrRaw]
      by_cases hZY : Z = Y
      · subst hZY
        simp only [↓reduceIte, satSigmaB0, satSigmaB0_substNum, updateEnv_same,
          SigmaB0StrDef.eval_lookup, ht]
      · simp only [hZY, ↓reduceIte, satSigmaB0, updateEnv_ne _ _ hZY, ht]
  | .const _, _, _ => rfl
  | .neg φ, ρ, hbv => by
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0]
      rw [satSigmaB0_substStrRaw Y F σ φ ρ hbv]
  | .and φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0]
      rw [satSigmaB0_substStrRaw Y F σ φ ρ hbv.1, satSigmaB0_substStrRaw Y F σ ψ ρ hbv.2]
  | .or φ ψ, ρ, hbv => by
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0]
      rw [satSigmaB0_substStrRaw Y F σ φ ρ hbv.1, satSigmaB0_substStrRaw Y F σ ψ ρ hbv.2]
  | .bAll x b φ, ρ, hbv => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0, NumTerm.eval]
      rw [hL, NumTerm.evalLen_substStrLen]
      congr 1; funext i
      rw [satSigmaB0_substStrRaw Y F σ φ (updateEnv ρ x i) hbv.2,
        strDef_eval_update_above F ρ σ x i (by have := hbv.1; omega)]
  | .bEx x b φ, ρ, hbv => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [SigmaB0Form.substStrRaw, satSigmaB0, NumTerm.eval]
      rw [hL, NumTerm.evalLen_substStrLen]
      congr 1; funext i
      rw [satSigmaB0_substStrRaw Y F σ φ (updateEnv ρ x i) hbv.2,
        strDef_eval_update_above F ρ σ x i (by have := hbv.1; omega)]

/-- Total, capture-free substitution `φ[F/Y]` of `Σ^B_0`-definable string function `F` for string
variable `Y` inside `φ : SigmaB0Form`. -/
def SigmaB0Form.substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) : SigmaB0Form :=
  let next := max φ.maxVar F.maxVar + 1
  (φ.freshen id next).1.substStrRaw Y F

/-- Exact semantic substitution theorem for capture-free `SigmaB0Form.substStr`. -/
theorem satSigmaB0_substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (φ.substStr Y F) = satSigmaB0 ρ (updateEnv σ Y (F.eval ρ σ)) φ := by
  dsimp only [SigmaB0Form.substStr]
  let next := max φ.maxVar F.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (F.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [satSigmaB0_substStrRaw Y F σ _ ρ hbv]
  exact satSigmaB0_freshen _ φ id ρ ρ next (fun y hy => by dsimp only [id, next]; omega)
    (fun _ _ => rfl)

/-- Conditional combination `if cond then F₁ else F₂` of two `Σ^B_0`-definable string functions
sharing the same length term `F₁.lenTerm = F₂.lenTerm`. -/
def SigmaB0StrDef.ite (cond : SigmaB0Form) (F₁ F₂ : SigmaB0StrDef) : SigmaB0StrDef :=
  let v := max cond.maxVar (max F₁.maxVar F₂.maxVar) + 1
  let b₁ := F₁.bitForm.substNum F₁.bitVar (.var v)
  let b₂ := F₂.bitForm.substNum F₂.bitVar (.var v)
  { lenTerm := F₁.lenTerm
    bitVar := v
    bitForm := .or (.and cond b₁) (.and (.neg cond) b₂) }

/-- Semantic correctness of `SigmaB0StrDef.ite`. -/
theorem SigmaB0StrDef.eval_ite (cond : SigmaB0Form) (F₁ F₂ : SigmaB0StrDef)
    (hlen : F₁.lenTerm = F₂.lenTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    (SigmaB0StrDef.ite cond F₁ F₂).eval ρ σ =
      if satSigmaB0 ρ σ cond then F₁.eval ρ σ else F₂.eval ρ σ := by
  let v := max cond.maxVar (max F₁.maxVar F₂.maxVar) + 1
  have hv_cond : cond.maxVar < v := by dsimp only [v]; omega
  have hv1 : F₁.bitForm.maxVar < v := by
    dsimp only [v, SigmaB0StrDef.maxVar]; omega
  have hv2 : F₂.bitForm.maxVar < v := by
    dsimp only [v, SigmaB0StrDef.maxVar]; omega
  cases hc : satSigmaB0 ρ σ cond with
  | true =>
      simp only [↓reduceIte, SigmaB0StrDef.eval, SigmaB0StrDef.ite]
      apply List.map_congr_left; intro i _
      have hc' : satSigmaB0 (updateEnv ρ v i) σ cond = true := by
        rw [satSigmaB0_congr_env σ cond (updateEnv ρ v i) ρ fun y hy =>
          updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv_cond))]; exact hc
      dsimp only [v] at hc'
      simp only [satSigmaB0, hc', Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
        satSigmaB0_substNum, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      refine satSigmaB0_congr_env σ F₁.bitForm _ _ fun y hy => ?_
      by_cases hyb : y = F₁.bitVar
      · subst hyb; simp
      · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv1)
        dsimp only [v] at hyv; simp [updateEnv, hyb, hyv]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0StrDef.eval, SigmaB0StrDef.ite, hlen]
      apply List.map_congr_left; intro i _
      have hc' : satSigmaB0 (updateEnv ρ v i) σ cond = false := by
        rw [satSigmaB0_congr_env σ cond (updateEnv ρ v i) ρ fun y hy =>
          updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv_cond))]; exact hc
      dsimp only [v] at hc'
      simp only [satSigmaB0, hc', Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
        satSigmaB0_substNum, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      refine satSigmaB0_congr_env σ F₂.bitForm _ _ fun y hy => ?_
      by_cases hyb : y = F₂.bitVar
      · subst hyb; simp
      · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv2)
        dsimp only [v] at hyv; simp [updateEnv, hyb, hyv]

/-- Composition `F[G/Y]` substituting `G : SigmaB0StrDef` for string variable `Y` inside `F`. -/
def SigmaB0StrDef.substStr (F : SigmaB0StrDef) (Y : Nat) (G : SigmaB0StrDef) : SigmaB0StrDef :=
  let v := max G.maxVar F.maxVar + 1
  { lenTerm := F.lenTerm.substStrLen Y G.lenTerm
    bitVar := v
    bitForm := (F.bitForm.substNum F.bitVar (.var v)).substStr Y G }

/-- Semantic composition law for `SigmaB0StrDef.substStr`. -/
theorem SigmaB0StrDef.eval_substStr (Y : Nat) (G F : SigmaB0StrDef)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (F.substStr Y G).eval ρ σ = F.eval ρ (updateEnv σ Y (G.eval ρ σ)) := by
  let v := max G.maxVar F.maxVar + 1
  have hvG : G.maxVar < v := by dsimp only [v]; omega
  have hvF : F.bitForm.maxVar < v := by dsimp only [v, SigmaB0StrDef.maxVar]; omega
  have hL : (fun U => (updateEnv σ Y (G.eval ρ σ) U).length) =
      updateEnv (fun U => (σ U).length) Y (G.lenTerm.eval ρ σ) := by
    funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
  have hlen : (F.lenTerm.substStrLen Y G.lenTerm).eval ρ σ =
      F.lenTerm.eval ρ (updateEnv σ Y (G.eval ρ σ)) := by
    dsimp only [NumTerm.eval]; rw [hL, NumTerm.evalLen_substStrLen]; rfl
  show List.map (fun i => satSigmaB0 (updateEnv ρ v i) σ
      ((F.bitForm.substNum F.bitVar (.var v)).substStr Y G))
      (List.range ((F.lenTerm.substStrLen Y G.lenTerm).eval ρ σ)) =
    List.map (fun i => satSigmaB0 (updateEnv ρ F.bitVar i) (updateEnv σ Y (G.eval ρ σ)) F.bitForm)
      (List.range (F.lenTerm.eval ρ (updateEnv σ Y (G.eval ρ σ))))
  rw [hlen]
  apply List.map_congr_left; intro i _
  rw [satSigmaB0_substStr, strDef_eval_update_above G ρ σ v i hvG, satSigmaB0_substNum]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  refine satSigmaB0_congr_env _ F.bitForm _ _ fun y hy => ?_
  by_cases hyb : y = F.bitVar
  · subst hyb; simp
  · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hvF)
    simp [updateEnv, hyb, hyv]

end PNP.ParisWilkieAC0FregeIndependence
