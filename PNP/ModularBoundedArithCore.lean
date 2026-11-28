/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeIndependence
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Modular Bounded Arithmetic `V⁰[p]`, `AC⁰[p]` Witnessing, and Razborov–Smolensky Approximation

This module formalizes two-sorted modular bounded arithmetic `V⁰[p]` (Cook–Nguyen 2010, Chapter VII),
its witnessing connection to constant-depth unbounded-fan-in modular circuits `AC⁰[p]`, and the
Razborov–Smolensky (1987) probabilistic low-degree polynomial approximation over `ZMod p` using pure
finite counting.

## Main Components

1. **Two-Sorted Modular Bounded Arithmetic `V⁰[p]` (`Section 1`):**
   - Extends `SigmaB0Form` from `PNP.ParisWilkieAC0FregeIndependence` to `SigmaB0ModPForm p` with the
     modular counting quantifier `modP_zero x bound φ` ("the number of `x < bound` satisfying `φ` is
     congruent to `0` modulo `p`"), equipped with computable evaluation `satSigmaB0ModP`, capture-free
     number and string substitution (`substNum`, `substStr`), and `Σ^B_0[p]`-definable string
     functions `SigmaB0ModPStrDef p`.
   - Defines the Gentzen sequent calculus `V0ModPProof p` (extending `V0Proof` with `Σ^B_0[p]`-`IND`
     and sound `MOD_p` counting axioms) and `V0ModPSigmaB1Proof p` (adding `Σ^B_0[p]`-Comprehension,
     existential string introduction, and `Σ^B_1`-cut).
   - Proves soundness (`v0ModP_sound`), syntactic embeddings (`v0_to_v0ModP`,
     `v0SigmaB1_to_v0ModPSigmaB1`), and constructive `Σ^B_1` witnessing (`extractV0ModPWitness`).

2. **Constant-Depth Modular Circuits `AC⁰[p]` & Witnessing (`Section 2`):**
   - Defines unbounded-fan-in circuits `AC0ModPCircuit p n` over `var`, `const`, `neg`, `bigOr`,
     `bigAnd`, and `modPGate (r : Fin p)` with `eval`, `depth`, and `size`.
   - Proves the Paris–Wilkie–Cook–Nguyen translation `v0ModP_sigmaB0_to_ac0ModP` and the `V⁰[p]`
     `Σ^B_1` witnessing theorem `v0ModP_sigmaB1_witnessing_in_ac0ModP` in uniform constant-depth,
     polynomial-size `AC⁰[p]`.

3. **Multilinear Polynomials & Razborov–Smolensky Approximation Over `ZMod p` (`Section 3`):**
   - Formalizes multilinear polynomials `MultilinearPoly R n` over any commutative ring `R` with
     degree predicates `degLe`, idempotent Boolean multiplication `mul01`, ring-homomorphism
     pushforward `mapRingHom`, and the exact degree-`D` monomial cardinality bound
     `dim_multilinear_deg_le`.
   - Proves Smolensky's probabilistic `OR`-gate approximation lemma `smolensky_or_approx_modP` by
     pure finite double counting over `Fin r → Fin M → ZMod p`, exact degree-`(p - 1)` `modPGate`
     representation via Fermat's Little Theorem (`modPGate_exact_poly`), and the full circuit
     approximation theorem `ac0ModP_approximated_by_low_deg_poly`.

## Modeling Boundaries

- `AC0ModPCircuit p n` represents constant-depth unbounded-fan-in formulas/trees with `neg` of depth
  `0` and `bigOr`/`bigAnd`/`modPGate` of depth `+1`; polynomial-size tree translation suffices for
  `V⁰[p]` because `Σ^B_0[p]` formulas have constant quantifier depth and polynomial term bounds.
- Lower bounds (`MOD_q ∉ AC⁰[p]`, `MAJ ∉ AC⁰[p]`), pairwise incomparability `V⁰[p] ⊬ MOD_q`,
  `V⁰[p] ⊬ MAJ`, and the strict chain `V⁰ ⊊ V⁰[2] ⊊ VTC⁰` are proved in
  `PNP.ModularBoundedArithSeparations`, which imports this module.
-/

namespace PNP.ModularBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open scoped BigOperators

/-! ## Section 1: Two-Sorted Modular Bounded Arithmetic `V⁰[p]` -/

/-- Constant numeral `k` encoded as a `NumTerm` (`0`, `0 + 1`, ...). -/
def numConst : Nat → NumTerm
  | 0 => .zero
  | k + 1 => .add (numConst k) .one

/-- Semantic evaluation of `numConst k` is always `k`. -/
@[simp] theorem numConst_evalLen (ρ L : Nat → Nat) : ∀ k : Nat, (numConst k).evalLen ρ L = k
  | 0 => rfl
  | k + 1 => by
      dsimp only [numConst, NumTerm.evalLen]
      rw [numConst_evalLen ρ L k]

/-- `numConst k` contains no number variables (`maxVar = 0`). -/
@[simp] theorem numConst_maxVar : ∀ k : Nat, (numConst k).maxVar = 0
  | 0 => rfl
  | k + 1 => by
      dsimp only [numConst, NumTerm.maxVar]
      rw [numConst_maxVar k]
      rfl

/-- `numConst k` contains no string variables. -/
@[simp] theorem numConst_hasStrVar (Y : Nat) : ∀ k : Nat, (numConst k).hasStrVar Y = false
  | 0 => rfl
  | k + 1 => by
      dsimp only [numConst, NumTerm.hasStrVar]
      rw [numConst_hasStrVar Y k]
      rfl

/-- Two-sorted `Σ^B_0[p]` formulas of `V⁰[p]`, extending `SigmaB0Form` with the modular counting
connective `modP_zero x bound φ` asserting `#{x < bound | φ(x)} ≡ 0 (mod p)`. -/
inductive SigmaB0ModPForm (p : Nat) where
  | eq (t₁ t₂ : NumTerm)
  | le (t₁ t₂ : NumTerm)
  | lt (t₁ t₂ : NumTerm)
  | mem (t : NumTerm) (X : Nat)
  | const (b : Bool)
  | neg (φ : SigmaB0ModPForm p)
  | and (φ ψ : SigmaB0ModPForm p)
  | or (φ ψ : SigmaB0ModPForm p)
  | bAll (x : Nat) (bound : NumTerm) (φ : SigmaB0ModPForm p)
  | bEx (x : Nat) (bound : NumTerm) (φ : SigmaB0ModPForm p)
  | modP_zero (x : Nat) (bound : NumTerm) (φ : SigmaB0ModPForm p)
  deriving DecidableEq, Repr

/-- Material implication `φ → ψ` encoded as `¬φ ∨ ψ` in `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.imp {p : Nat} (φ ψ : SigmaB0ModPForm p) : SigmaB0ModPForm p :=
  .or (.neg φ) ψ

/-- Biconditional `φ ↔ ψ` encoded as `(φ → ψ) ∧ (ψ → φ)` in `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.iff {p : Nat} (φ ψ : SigmaB0ModPForm p) : SigmaB0ModPForm p :=
  .and (φ.imp ψ) (ψ.imp φ)

/-- Binary exclusive-OR `φ ⊕ ψ` in `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.xorForm {p : Nat} (φ ψ : SigmaB0ModPForm p) : SigmaB0ModPForm p :=
  .or (.and φ (.neg ψ)) (.and (.neg φ) ψ)

/-- Faithful syntactic embedding of `SigmaB0Form` (`V⁰`) into `SigmaB0ModPForm p` (`V⁰[p]`). -/
def toModP (p : Nat) : SigmaB0Form → SigmaB0ModPForm p
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .mem t X => .mem t X
  | .const b => .const b
  | .neg φ => .neg (toModP p φ)
  | .and φ ψ => .and (toModP p φ) (toModP p ψ)
  | .or φ ψ => .or (toModP p φ) (toModP p ψ)
  | .bAll x b φ => .bAll x b (toModP p φ)
  | .bEx x b φ => .bEx x b (toModP p φ)

/-- Computable truth evaluation of a `SigmaB0ModPForm p` under two-sorted assignment `(ρ, σ)`. -/
def satSigmaB0ModP {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word) : SigmaB0ModPForm p → Bool
  | .eq t₁ t₂ => decide (t₁.eval ρ σ = t₂.eval ρ σ)
  | .le t₁ t₂ => decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)
  | .lt t₁ t₂ => decide (t₁.eval ρ σ < t₂.eval ρ σ)
  | .mem t X => OracleCircuit.lookup (σ X) (t.eval ρ σ)
  | .const b => b
  | .neg φ => !satSigmaB0ModP ρ σ φ
  | .and φ ψ => satSigmaB0ModP ρ σ φ && satSigmaB0ModP ρ σ ψ
  | .or φ ψ => satSigmaB0ModP ρ σ φ || satSigmaB0ModP ρ σ ψ
  | .bAll x bound φ =>
      (List.range (bound.eval ρ σ)).all fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ
  | .bEx x bound φ =>
      (List.range (bound.eval ρ σ)).any fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ
  | .modP_zero x bound φ =>
      decide (((List.range (bound.eval ρ σ)).countP fun i =>
        satSigmaB0ModP (updateEnv ρ x i) σ φ) % p = 0)

/-- Semantic evaluation of `SigmaB0ModPForm.imp`. -/
@[simp] theorem satSigmaB0ModP_imp {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (φ ψ : SigmaB0ModPForm p) :
    satSigmaB0ModP ρ σ (φ.imp ψ) = (!(satSigmaB0ModP ρ σ φ) || satSigmaB0ModP ρ σ ψ) := rfl

/-- Semantic evaluation of `SigmaB0ModPForm.iff`. -/
@[simp] theorem satSigmaB0ModP_iff {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (φ ψ : SigmaB0ModPForm p) :
    satSigmaB0ModP ρ σ (φ.iff ψ) = (satSigmaB0ModP ρ σ φ == satSigmaB0ModP ρ σ ψ) := by
  dsimp only [SigmaB0ModPForm.iff, SigmaB0ModPForm.imp, satSigmaB0ModP]
  cases satSigmaB0ModP ρ σ φ <;> cases satSigmaB0ModP ρ σ ψ <;> rfl

/-- Semantic evaluation of `SigmaB0ModPForm.xorForm`. -/
@[simp] theorem satSigmaB0ModP_xorForm {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (φ ψ : SigmaB0ModPForm p) :
    satSigmaB0ModP ρ σ (φ.xorForm ψ) = xor (satSigmaB0ModP ρ σ φ) (satSigmaB0ModP ρ σ ψ) := by
  dsimp only [SigmaB0ModPForm.xorForm, satSigmaB0ModP]
  cases satSigmaB0ModP ρ σ φ <;> cases satSigmaB0ModP ρ σ ψ <;> rfl

/-- The embedding `toModP p` preserves exact two-sorted semantics. -/
theorem satSigmaB0ModP_toModP (p : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ φ : SigmaB0Form, satSigmaB0ModP ρ σ (toModP p φ) = satSigmaB0 ρ σ φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => by dsimp only [toModP, satSigmaB0ModP, satSigmaB0]; rw [satSigmaB0ModP_toModP]
  | .and φ ψ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      rw [satSigmaB0ModP_toModP, satSigmaB0ModP_toModP]
  | .or φ ψ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      rw [satSigmaB0ModP_toModP, satSigmaB0ModP_toModP]
  | .bAll x b φ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      congr 1; funext i; exact satSigmaB0ModP_toModP p (updateEnv ρ x i) σ φ
  | .bEx x b φ => by
      dsimp only [toModP, satSigmaB0ModP, satSigmaB0]
      congr 1; funext i; exact satSigmaB0ModP_toModP p (updateEnv ρ x i) σ φ

/-- Constant quantifier/connective depth of a `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.qdepth {p : Nat} : SigmaB0ModPForm p → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 0
  | .neg φ => φ.qdepth
  | .and φ ψ | .or φ ψ => 1 + max φ.qdepth ψ.qdepth
  | .bAll _ _ φ | .bEx _ _ φ | .modP_zero _ _ φ => 1 + φ.qdepth

/-- Polynomial size exponent bounding `(pwTranslateModP hp n ρ φ).size ≤ B ^ φ.sizeExp`. -/
def SigmaB0ModPForm.sizeExp {p : Nat} : SigmaB0ModPForm p → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 1
  | .neg φ => φ.sizeExp + 1
  | .and φ ψ | .or φ ψ => max φ.sizeExp ψ.sizeExp + 2
  | .bAll _ bound φ | .bEx _ bound φ | .modP_zero _ bound φ =>
      bound.polyExp * (φ.sizeExp + 1) + 1

/-- Every `SigmaB0ModPForm p` has `1 ≤ φ.sizeExp`. -/
theorem SigmaB0ModPForm.sizeExp_pos {p : Nat} : ∀ φ : SigmaB0ModPForm p, 1 ≤ φ.sizeExp
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => Nat.le_refl 1
  | .neg _ | .and _ _ | .or _ _ | .bAll _ _ _ | .bEx _ _ _ | .modP_zero _ _ _ =>
      Nat.succ_le_succ (Nat.zero_le _)

/-- Maximum number-variable index (free or bound) appearing in a `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.maxVar {p : Nat} : SigmaB0ModPForm p → Nat
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .mem t _ => t.maxVar
  | .const _ => 0
  | .neg φ => φ.maxVar
  | .and φ ψ | .or φ ψ => max φ.maxVar ψ.maxVar
  | .bAll x b φ | .bEx x b φ | .modP_zero x b φ => max x (max b.maxVar φ.maxVar)

/-- `toModP p` preserves `maxVar`. -/
theorem toModP_maxVar (p : Nat) : ∀ φ : SigmaB0Form, (toModP p φ).maxVar = φ.maxVar
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => toModP_maxVar p φ
  | .and φ ψ => by dsimp only [toModP, SigmaB0ModPForm.maxVar, SigmaB0Form.maxVar]; rw [toModP_maxVar, toModP_maxVar]
  | .or φ ψ => by dsimp only [toModP, SigmaB0ModPForm.maxVar, SigmaB0Form.maxVar]; rw [toModP_maxVar, toModP_maxVar]
  | .bAll _ _ φ => by dsimp only [toModP, SigmaB0ModPForm.maxVar, SigmaB0Form.maxVar]; rw [toModP_maxVar]
  | .bEx _ _ φ => by dsimp only [toModP, SigmaB0ModPForm.maxVar, SigmaB0Form.maxVar]; rw [toModP_maxVar]

/-- Decidable check for whether string variable `Y` occurs in a `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.hasStrVar {p : Nat} (Y : Nat) : SigmaB0ModPForm p → Bool
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => t₁.hasStrVar Y || t₂.hasStrVar Y
  | .mem t Z => t.hasStrVar Y || decide (Z = Y)
  | .const _ => false
  | .neg φ => φ.hasStrVar Y
  | .and φ ψ | .or φ ψ => φ.hasStrVar Y || ψ.hasStrVar Y
  | .bAll _ b φ | .bEx _ b φ | .modP_zero _ b φ => b.hasStrVar Y || φ.hasStrVar Y

/-- `toModP p` preserves `hasStrVar`. -/
theorem toModP_hasStrVar (p Y : Nat) :
    ∀ φ : SigmaB0Form, (toModP p φ).hasStrVar Y = φ.hasStrVar Y
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => toModP_hasStrVar p Y φ
  | .and φ ψ => by
      dsimp only [toModP, SigmaB0ModPForm.hasStrVar, SigmaB0Form.hasStrVar]
      rw [toModP_hasStrVar, toModP_hasStrVar]
  | .or φ ψ => by
      dsimp only [toModP, SigmaB0ModPForm.hasStrVar, SigmaB0Form.hasStrVar]
      rw [toModP_hasStrVar, toModP_hasStrVar]
  | .bAll _ _ φ => by
      dsimp only [toModP, SigmaB0ModPForm.hasStrVar, SigmaB0Form.hasStrVar]
      rw [toModP_hasStrVar]
  | .bEx _ _ φ => by
      dsimp only [toModP, SigmaB0ModPForm.hasStrVar, SigmaB0Form.hasStrVar]
      rw [toModP_hasStrVar]

/-- Decidable check for whether a `SigmaB0ModPForm p` is a pure arithmetic atom. -/
def SigmaB0ModPForm.isArithAtom {p : Nat} : SigmaB0ModPForm p → Bool
  | .eq _ _ | .le _ _ | .lt _ _ => true
  | _ => false

/-- Evaluate a pure arithmetic atom of `SigmaB0ModPForm p` using `(ρ, L)`. -/
def satModPArithAtom {p : Nat} (ρ L : Nat → Nat) : SigmaB0ModPForm p → Bool
  | .eq t₁ t₂ => decide (t₁.evalLen ρ L = t₂.evalLen ρ L)
  | .le t₁ t₂ => decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L)
  | .lt t₁ t₂ => decide (t₁.evalLen ρ L < t₂.evalLen ρ L)
  | _ => false

/-- Alpha-rename all bound number variables of a `SigmaB0ModPForm p` to fresh indices `≥ next`. -/
def SigmaB0ModPForm.freshen {p : Nat} (ren : Nat → Nat) (next : Nat) :
    SigmaB0ModPForm p → SigmaB0ModPForm p × Nat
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
  | .modP_zero x b φ =>
      let r := φ.freshen (updateEnv ren x next) (next + 1)
      (.modP_zero next (b.mapVar ren) r.1, r.2)

/-- `freshen` commutes with `toModP p`. -/
theorem toModP_freshen (p : Nat) (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat),
      (toModP p φ).freshen ren next = (toModP p (φ.freshen ren next).1, (φ.freshen ren next).2)
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, next => by
      dsimp only [toModP, SigmaB0ModPForm.freshen, SigmaB0Form.freshen]
      rw [toModP_freshen p ren φ next]
  | .and φ ψ, next => by
      dsimp only [toModP, SigmaB0ModPForm.freshen, SigmaB0Form.freshen]
      rw [toModP_freshen p ren φ next, toModP_freshen p ren ψ _]
  | .or φ ψ, next => by
      dsimp only [toModP, SigmaB0ModPForm.freshen, SigmaB0Form.freshen]
      rw [toModP_freshen p ren φ next, toModP_freshen p ren ψ _]
  | .bAll x _ φ, next => by
      dsimp only [toModP, SigmaB0ModPForm.freshen, SigmaB0Form.freshen]
      rw [toModP_freshen p (updateEnv ren x next) φ (next + 1)]
  | .bEx x _ φ, next => by
      dsimp only [toModP, SigmaB0ModPForm.freshen, SigmaB0Form.freshen]
      rw [toModP_freshen p (updateEnv ren x next) φ (next + 1)]

/-- `freshen` monotonically advances the fresh-variable counter. -/
theorem SigmaB0ModPForm.freshen_le_snd {p : Nat} (ren : Nat → Nat) :
    ∀ (φ : SigmaB0ModPForm p) (next : Nat), next ≤ (φ.freshen ren next).2
  | .eq _ _, next | .le _ _, next | .lt _ _, next | .mem _ _, next | .const _, next =>
      Nat.le_refl next
  | .neg φ, next => φ.freshen_le_snd ren next
  | .and φ ψ, next =>
      Nat.le_trans (φ.freshen_le_snd ren next) (ψ.freshen_le_snd ren (φ.freshen ren next).2)
  | .or φ ψ, next =>
      Nat.le_trans (φ.freshen_le_snd ren next) (ψ.freshen_le_snd ren (φ.freshen ren next).2)
  | .bAll x _ φ, next | .bEx x _ φ, next | .modP_zero x _ φ, next =>
      Nat.le_trans (Nat.le_succ next) (φ.freshen_le_snd (updateEnv ren x next) (next + 1))

/-- Predicate asserting that every bound number variable in `φ` is `≥ lo`. -/
def SigmaB0ModPForm.boundVarsGe {p : Nat} (lo : Nat) : SigmaB0ModPForm p → Prop
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => True
  | .neg φ => φ.boundVarsGe lo
  | .and φ ψ | .or φ ψ => φ.boundVarsGe lo ∧ ψ.boundVarsGe lo
  | .bAll x _ φ | .bEx x _ φ | .modP_zero x _ φ => lo ≤ x ∧ φ.boundVarsGe lo

/-- Monotonicity of `SigmaB0ModPForm.boundVarsGe`. -/
theorem modP_boundVarsGe_mono {p lo₁ lo₂ : Nat} (hle : lo₁ ≤ lo₂) :
    ∀ (φ : SigmaB0ModPForm p), φ.boundVarsGe lo₂ → φ.boundVarsGe lo₁
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => modP_boundVarsGe_mono hle φ h
  | .and φ ψ, h => ⟨modP_boundVarsGe_mono hle φ h.1, modP_boundVarsGe_mono hle ψ h.2⟩
  | .or φ ψ, h => ⟨modP_boundVarsGe_mono hle φ h.1, modP_boundVarsGe_mono hle ψ h.2⟩
  | .bAll _ _ φ, h | .bEx _ _ φ, h | .modP_zero _ _ φ, h =>
      ⟨Nat.le_trans hle h.1, modP_boundVarsGe_mono hle φ h.2⟩

/-- Every bound variable produced by `φ.freshen ren next` is `≥ next`. -/
theorem SigmaB0ModPForm.freshen_boundVarsGe {p : Nat} (ren : Nat → Nat) :
    ∀ (φ : SigmaB0ModPForm p) (next : Nat), (φ.freshen ren next).1.boundVarsGe next
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, next => φ.freshen_boundVarsGe ren next
  | .and φ ψ, next =>
      ⟨φ.freshen_boundVarsGe ren next,
        modP_boundVarsGe_mono (φ.freshen_le_snd ren next) _
          (ψ.freshen_boundVarsGe ren (φ.freshen ren next).2)⟩
  | .or φ ψ, next =>
      ⟨φ.freshen_boundVarsGe ren next,
        modP_boundVarsGe_mono (φ.freshen_le_snd ren next) _
          (ψ.freshen_boundVarsGe ren (φ.freshen ren next).2)⟩
  | .bAll x _ φ, next | .bEx x _ φ, next | .modP_zero x _ φ, next =>
      ⟨Nat.le_refl next,
        modP_boundVarsGe_mono (Nat.le_succ next) _
          (φ.freshen_boundVarsGe (updateEnv ren x next) (next + 1))⟩

private theorem mapVar_id : ∀ t : NumTerm, t.mapVar id = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => by dsimp only [NumTerm.mapVar]; rw [mapVar_id t₁, mapVar_id t₂]
  | .mul t₁ t₂ => by dsimp only [NumTerm.mapVar]; rw [mapVar_id t₁, mapVar_id t₂]

/-- `satSigmaB0ModP` depends only on number variables `≤ φ.maxVar`. -/
theorem satSigmaB0ModP_congr_env {p : Nat} (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm p) (ρ₁ ρ₂ : Nat → Nat),
      (∀ y ≤ φ.maxVar, ρ₁ y = ρ₂ y) → satSigmaB0ModP ρ₁ σ φ = satSigmaB0ModP ρ₂ σ φ
  | .eq t₁ t₂, ρ₁, ρ₂, h | .le t₁ t₂, ρ₁, ρ₂, h | .lt t₁ t₂, ρ₁, ρ₂, h => by
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      have h1 := NumTerm.evalLen_mapVar id ρ₂ ρ₁ (fun X => (σ X).length) t₁
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      have h2 := NumTerm.evalLen_mapVar id ρ₂ ρ₁ (fun X => (σ X).length) t₂
        (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
      rw [mapVar_id] at h1 h2; simp only [h1, h2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ρ₁, ρ₂, h => by
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      have h1 := NumTerm.evalLen_mapVar id ρ₂ ρ₁ (fun U => (σ U).length) t h
      rw [mapVar_id] at h1; rw [h1]
  | .const _, _, _, _ => rfl
  | .neg φ, ρ₁, ρ₂, h => by
      dsimp only [satSigmaB0ModP]; rw [satSigmaB0ModP_congr_env σ φ ρ₁ ρ₂ h]
  | .and φ ψ, ρ₁, ρ₂, h | .or φ ψ, ρ₁, ρ₂, h => by
      dsimp only [satSigmaB0ModP]
      rw [satSigmaB0ModP_congr_env σ φ ρ₁ ρ₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        satSigmaB0ModP_congr_env σ ψ ρ₁ ρ₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .bAll x b φ, ρ₁, ρ₂, h | .bEx x b φ, ρ₁, ρ₂, h => by
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      have hb := NumTerm.evalLen_mapVar id ρ₂ ρ₁ (fun U => (σ U).length) b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      rw [mapVar_id] at hb; rw [hb]
      congr 1; funext i
      refine satSigmaB0ModP_congr_env σ φ (updateEnv ρ₁ x i) (updateEnv ρ₂ x i) fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [updateEnv_ne _ _ hyx]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .modP_zero x b φ, ρ₁, ρ₂, h => by
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      have hb := NumTerm.evalLen_mapVar id ρ₂ ρ₁ (fun U => (σ U).length) b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      rw [mapVar_id] at hb
      have hf : (fun i => satSigmaB0ModP (updateEnv ρ₁ x i) σ φ) =
          (fun i => satSigmaB0ModP (updateEnv ρ₂ x i) σ φ) := by
        funext i
        refine satSigmaB0ModP_congr_env σ φ (updateEnv ρ₁ x i) (updateEnv ρ₂ x i) fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv_ne _ _ hyx]
          exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      simp only [hb, hf]; exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- Semantic invariance of `SigmaB0ModPForm.freshen`. -/
theorem satSigmaB0ModP_freshen {p : Nat} (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm p) (ren ρ ρ' : Nat → Nat) (next : Nat),
      (∀ y ≤ φ.maxVar, ren y < next) →
      (∀ y ≤ φ.maxVar, ρ' (ren y) = ρ y) →
      satSigmaB0ModP ρ' σ (φ.freshen ren next).1 = satSigmaB0ModP ρ σ φ
  | .eq t₁ t₂, ren, ρ, ρ', _, _, hρ | .le t₁ t₂, ren, ρ, ρ', _, _, hρ
  | .lt t₁ t₂, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0ModPForm.freshen, satSigmaB0ModP, NumTerm.eval]
      simp only [NumTerm.evalLen_mapVar ren ρ ρ' _ t₁ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
        NumTerm.evalLen_mapVar ren ρ ρ' _ t₂ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ren, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0ModPForm.freshen, satSigmaB0ModP, NumTerm.eval]
      rw [NumTerm.evalLen_mapVar ren ρ ρ' _ t hρ]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0ModPForm.freshen, satSigmaB0ModP]
      rw [satSigmaB0ModP_freshen σ φ ren ρ ρ' next hlt hρ]
  | .and φ ψ, ren, ρ, ρ', next, hlt, hρ | .or φ ψ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0ModPForm.freshen, satSigmaB0ModP]
      rw [satSigmaB0ModP_freshen σ φ ren ρ ρ' next
            (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
        satSigmaB0ModP_freshen σ ψ ren ρ ρ' (φ.freshen ren next).2
            (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _)))
              (φ.freshen_le_snd ren next))
            (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .bAll x b φ, ren, ρ, ρ', next, hlt, hρ | .bEx x b φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0ModPForm.freshen, satSigmaB0ModP, NumTerm.eval]
      have hb : (b.mapVar ren).evalLen ρ' (fun X => (σ X).length) =
          b.evalLen ρ (fun X => (σ X).length) :=
        NumTerm.evalLen_mapVar ren ρ ρ' _ b fun y hy =>
          hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      rw [hb]; congr 1; funext i
      refine satSigmaB0ModP_freshen σ φ (updateEnv ren x next) (updateEnv ρ x i)
        (updateEnv ρ' next i) (next + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · have hy_max : y ≤ max x (max b.maxVar φ.maxVar) :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          rw [updateEnv_ne _ _ hyx]; exact Nat.lt_succ_of_lt (hlt y hy_max)
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
        · have hy_max : y ≤ max x (max b.maxVar φ.maxVar) :=
            Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hne : ren y ≠ next := Nat.ne_of_lt (hlt y hy_max)
          rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
          exact hρ y hy_max
  | .modP_zero x b φ, ren, ρ, ρ', next, hlt, hρ => by
      dsimp only [SigmaB0ModPForm.freshen, satSigmaB0ModP, NumTerm.eval]
      have hb : (b.mapVar ren).evalLen ρ' (fun X => (σ X).length) =
          b.evalLen ρ (fun X => (σ X).length) :=
        NumTerm.evalLen_mapVar ren ρ ρ' _ b fun y hy =>
          hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      have hf : (fun i => satSigmaB0ModP (updateEnv ρ' next i) σ
            (φ.freshen (updateEnv ren x next) (next + 1)).1) =
          (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) := by
        funext i
        refine satSigmaB0ModP_freshen σ φ (updateEnv ren x next) (updateEnv ρ x i)
          (updateEnv ρ' next i) (next + 1) ?_ ?_
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
          · have hy_max : y ≤ (SigmaB0ModPForm.modP_zero x b φ).maxVar :=
              Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            rw [updateEnv_ne _ _ hyx]; exact Nat.lt_succ_of_lt (hlt y hy_max)
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [updateEnv_same, updateEnv_same, updateEnv_same]
          · have hy_max : y ≤ (SigmaB0ModPForm.modP_zero x b φ).maxVar :=
              Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            have hne : ren y ≠ next := Nat.ne_of_lt (hlt y hy_max)
            rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx, updateEnv_ne _ _ hne]
            exact hρ y hy_max
      simp only [hb, hf]; exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- Raw substitution of number term `s` for variable `x` inside `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.substNumRaw {p : Nat} (x : Nat) (s : NumTerm) :
    SigmaB0ModPForm p → SigmaB0ModPForm p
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
  | .modP_zero y b φ => .modP_zero y (b.substNum x s) (if y = x then φ else φ.substNumRaw x s)

/-- `substNumRaw` commutes with `toModP p`. -/
theorem toModP_substNumRaw (p x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, (toModP p φ).substNumRaw x s = toModP p (φ.substNumRaw x s)
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => by dsimp only [toModP, SigmaB0ModPForm.substNumRaw, SigmaB0Form.substNumRaw]; rw [toModP_substNumRaw]
  | .and φ ψ => by
      dsimp only [toModP, SigmaB0ModPForm.substNumRaw, SigmaB0Form.substNumRaw]
      rw [toModP_substNumRaw, toModP_substNumRaw]
  | .or φ ψ => by
      dsimp only [toModP, SigmaB0ModPForm.substNumRaw, SigmaB0Form.substNumRaw]
      rw [toModP_substNumRaw, toModP_substNumRaw]
  | .bAll y _ φ => by
      dsimp only [toModP, SigmaB0ModPForm.substNumRaw, SigmaB0Form.substNumRaw]
      by_cases hy : y = x <;> simp [hy, toModP_substNumRaw]
  | .bEx y _ φ => by
      dsimp only [toModP, SigmaB0ModPForm.substNumRaw, SigmaB0Form.substNumRaw]
      by_cases hy : y = x <;> simp [hy, toModP_substNumRaw]

private theorem satSigmaB0ModP_substNumRaw {p : Nat} (x : Nat) (s : NumTerm) (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat), φ.boundVarsGe (s.maxVar + 1) →
      satSigmaB0ModP ρ σ (φ.substNumRaw x s) = satSigmaB0ModP (updateEnv ρ x (s.eval ρ σ)) σ φ
  | .eq t₁ t₂, ρ, _ | .le t₁ t₂, ρ, _ | .lt t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP, NumTerm.eval]
      simp only [NumTerm.evalLen_substNum]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t X, ρ, _ => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP, NumTerm.eval]
      rw [NumTerm.evalLen_substNum]
  | .const _, _, _ => rfl
  | .neg φ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP]
      rw [satSigmaB0ModP_substNumRaw x s σ φ ρ hbv]
  | .and φ ψ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP]
      rw [satSigmaB0ModP_substNumRaw x s σ φ ρ hbv.1, satSigmaB0ModP_substNumRaw x s σ ψ ρ hbv.2]
  | .or φ ψ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP]
      rw [satSigmaB0ModP_substNumRaw x s σ φ ρ hbv.1, satSigmaB0ModP_substNumRaw x s σ ψ ρ hbv.2]
  | .bAll y b φ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP, NumTerm.eval]
      rw [NumTerm.evalLen_substNum]
      congr 1; funext i
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ fun X => (σ X).length)) y i =
            updateEnv ρ y i := by
          funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
        rw [hupd]
      · simp only [hyx, ↓reduceIte]
        rw [satSigmaB0ModP_substNumRaw x s σ φ (updateEnv ρ y i) hbv.2]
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
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP, NumTerm.eval]
      rw [NumTerm.evalLen_substNum]
      congr 1; funext i
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ fun X => (σ X).length)) y i =
            updateEnv ρ y i := by
          funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
        rw [hupd]
      · simp only [hyx, ↓reduceIte]
        rw [satSigmaB0ModP_substNumRaw x s σ φ (updateEnv ρ y i) hbv.2]
        have hs : s.eval (updateEnv ρ y i) σ = s.eval ρ σ :=
          evalLen_update_above s ρ _ y i (by have := hbv.1; omega)
        have hcomm : updateEnv (updateEnv ρ y i) x (s.eval (updateEnv ρ y i) σ) =
            updateEnv (updateEnv ρ x (s.eval ρ σ)) y i := by
          rw [hs]; funext z
          by_cases hzy : z = y
          · subst hzy; simp [updateEnv, hyx]
          · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx]
        rw [hcomm]; rfl
  | .modP_zero y b φ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substNumRaw, satSigmaB0ModP, NumTerm.eval]
      have hf : (fun i => satSigmaB0ModP (updateEnv ρ y i) σ
            (if y = x then φ else φ.substNumRaw x s)) =
          (fun i => satSigmaB0ModP (updateEnv (updateEnv ρ x (s.evalLen ρ fun X => (σ X).length)) y i) σ φ) := by
        funext i
        by_cases hyx : y = x
        · subst hyx; simp only [↓reduceIte]
          have hupd : updateEnv (updateEnv ρ y (s.evalLen ρ fun X => (σ X).length)) y i =
              updateEnv ρ y i := by
            funext z; by_cases hz : z = y <;> simp [updateEnv, hz]
          rw [hupd]
        · simp only [hyx, ↓reduceIte]
          rw [satSigmaB0ModP_substNumRaw x s σ φ (updateEnv ρ y i) hbv.2]
          have hs : s.eval (updateEnv ρ y i) σ = s.eval ρ σ :=
            evalLen_update_above s ρ _ y i (by have := hbv.1; omega)
          have hcomm : updateEnv (updateEnv ρ y i) x (s.eval (updateEnv ρ y i) σ) =
              updateEnv (updateEnv ρ x (s.eval ρ σ)) y i := by
            rw [hs]; funext z
            by_cases hzy : z = y
            · subst hzy; simp [updateEnv, hyx]
            · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx]
          rw [hcomm]; rfl
      simp only [NumTerm.evalLen_substNum, hf]
      exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- Total, capture-free substitution `φ[s/x]` inside a `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.substNum {p : Nat} (x : Nat) (s : NumTerm) (φ : SigmaB0ModPForm p) :
    SigmaB0ModPForm p :=
  let next := max φ.maxVar s.maxVar + 1
  (φ.freshen id next).1.substNumRaw x s

/-- `substNum` commutes with `toModP p`. -/
theorem toModP_substNum (p x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    (toModP p φ).substNum x s = toModP p (φ.substNum x s) := by
  dsimp only [SigmaB0ModPForm.substNum, SigmaB0Form.substNum]
  rw [toModP_maxVar, toModP_freshen, toModP_substNumRaw]

/-- Exact semantic substitution theorem for `SigmaB0ModPForm.substNum`. -/
theorem satSigmaB0ModP_substNum {p : Nat} (x : Nat) (s : NumTerm) (φ : SigmaB0ModPForm p)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0ModP ρ σ (φ.substNum x s) = satSigmaB0ModP (updateEnv ρ x (s.eval ρ σ)) σ φ := by
  dsimp only [SigmaB0ModPForm.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    modP_boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [satSigmaB0ModP_substNumRaw x s σ _ ρ hbv]
  exact satSigmaB0ModP_freshen σ φ id (updateEnv ρ x (s.eval ρ σ))
    (updateEnv ρ x (s.eval ρ σ)) next
    (fun y hy => by dsimp only [id, next]; omega) (fun _ _ => rfl)

/-- Updating an unused string variable `Y` leaves `satSigmaB0ModP` unchanged. -/
theorem satSigmaB0ModP_updateStr_unused {p : Nat} (Y : Nat) (w : Word) (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat), φ.hasStrVar Y = false →
      satSigmaB0ModP ρ (updateEnv σ Y w) φ = satSigmaB0ModP ρ σ φ
  | .eq t₁ t₂, ρ, h | .le t₁ t₂, ρ, h | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun Z => (updateEnv σ Y w Z).length) = updateEnv (fun Z => (σ Z).length) Y w.length := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      simp only [hL, evalLen_updateStr_unused Y w.length ρ _ t₁ h.1,
        evalLen_updateStr_unused Y w.length ρ _ t₂ h.2]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t Z, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      have hne : Z ≠ Y := of_decide_eq_false h.2
      have hL : (fun U => (updateEnv σ Y w U).length) = updateEnv (fun U => (σ U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      rw [updateEnv_ne _ _ hne, hL, evalLen_updateStr_unused Y w.length ρ _ t h.1]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => by
      dsimp only [satSigmaB0ModP]; rw [satSigmaB0ModP_updateStr_unused Y w σ φ ρ h]
  | .and φ ψ, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0ModP]
      rw [satSigmaB0ModP_updateStr_unused Y w σ φ ρ h.1, satSigmaB0ModP_updateStr_unused Y w σ ψ ρ h.2]
  | .or φ ψ, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0ModP]
      rw [satSigmaB0ModP_updateStr_unused Y w σ φ ρ h.1, satSigmaB0ModP_updateStr_unused Y w σ ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv σ Y w U).length) = updateEnv (fun U => (σ U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      rw [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1]
      congr 1; funext i; exact satSigmaB0ModP_updateStr_unused Y w σ φ (updateEnv ρ x i) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv σ Y w U).length) = updateEnv (fun U => (σ U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      rw [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1]
      congr 1; funext i; exact satSigmaB0ModP_updateStr_unused Y w σ φ (updateEnv ρ x i) h.2
  | .modP_zero x b φ, ρ, h => by
      simp only [SigmaB0ModPForm.hasStrVar, Bool.or_eq_false_iff] at h
      have hL : (fun U => (updateEnv σ Y w U).length) = updateEnv (fun U => (σ U).length) Y w.length := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [satSigmaB0ModP, NumTerm.eval]
      have hf : (fun i => satSigmaB0ModP (updateEnv ρ x i) (updateEnv σ Y w) φ) =
          (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) := by
        funext i; exact satSigmaB0ModP_updateStr_unused Y w σ φ (updateEnv ρ x i) h.2
      simp only [hL, evalLen_updateStr_unused Y w.length ρ _ b h.1, hf]
      exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- A `Σ^B_0[p]`-definable string function (`AC⁰[p]`-computable bit-vector function) producing a word
of length `lenTerm` whose `i`-th bit is determined by `bitForm` with `bitVar := i`. -/
structure SigmaB0ModPStrDef (p : Nat) where
  lenTerm : NumTerm
  bitVar : Nat
  bitForm : SigmaB0ModPForm p
  deriving DecidableEq, Repr

/-- Lift a `SigmaB0StrDef` (`V⁰`) into `SigmaB0ModPStrDef p` (`V⁰[p]`). -/
def strDefToModP (p : Nat) (F : SigmaB0StrDef) : SigmaB0ModPStrDef p :=
  { lenTerm := F.lenTerm, bitVar := F.bitVar, bitForm := toModP p F.bitForm }

/-- Evaluate a `SigmaB0ModPStrDef p` to a concrete `Word` under `(ρ, σ)`. -/
def SigmaB0ModPStrDef.eval {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (F : SigmaB0ModPStrDef p) : Word :=
  (List.range (F.lenTerm.eval ρ σ)).map fun i => satSigmaB0ModP (updateEnv ρ F.bitVar i) σ F.bitForm

/-- Length of `F.eval ρ σ` equals `F.lenTerm.eval ρ σ`. -/
@[simp] theorem SigmaB0ModPStrDef.eval_length {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (F : SigmaB0ModPStrDef p) :
    (F.eval ρ σ).length = F.lenTerm.eval ρ σ := by
  simp [SigmaB0ModPStrDef.eval]

/-- Bit lookup of `F.eval ρ σ` at index `k`. -/
theorem SigmaB0ModPStrDef.eval_lookup {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (F : SigmaB0ModPStrDef p) (k : Nat) :
    OracleCircuit.lookup (F.eval ρ σ) k =
      (decide (k < F.lenTerm.eval ρ σ) && satSigmaB0ModP (updateEnv ρ F.bitVar k) σ F.bitForm) := by
  dsimp only [SigmaB0ModPStrDef.eval, OracleCircuit.lookup]
  by_cases hk : k < F.lenTerm.eval ρ σ
  · rw [decide_eq_true hk, Bool.true_and, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  · rw [decide_eq_false hk, Bool.false_and, List.getElem?_eq_none (by simp; omega)]; rfl

/-- Maximum number variable occurring in `F.lenTerm` or `F.bitForm`. -/
def SigmaB0ModPStrDef.maxVar {p : Nat} (F : SigmaB0ModPStrDef p) : Nat :=
  max F.lenTerm.maxVar (max F.bitVar F.bitForm.maxVar)

/-- Raw substitution of string function `F` for string variable `Y` inside `SigmaB0ModPForm p`. -/
def SigmaB0ModPForm.substStrRaw {p : Nat} (Y : Nat) (F : SigmaB0ModPStrDef p) :
    SigmaB0ModPForm p → SigmaB0ModPForm p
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
  | .modP_zero x b φ => .modP_zero x (b.substStrLen Y F.lenTerm) (φ.substStrRaw Y F)

private theorem modPStrDef_eval_update_above {p : Nat} (F : SigmaB0ModPStrDef p) (ρ : Nat → Nat)
    (σ : Nat → Word) (x i : Nat) (hx : F.maxVar < x) :
    F.eval (updateEnv ρ x i) σ = F.eval ρ σ := by
  have hl : F.lenTerm.eval (updateEnv ρ x i) σ = F.lenTerm.eval ρ σ :=
    evalLen_update_above F.lenTerm ρ _ x i (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hx)
  dsimp only [SigmaB0ModPStrDef.eval]
  rw [hl]
  apply List.map_congr_left; intro j _
  refine satSigmaB0ModP_congr_env σ F.bitForm _ _ fun z hz => ?_
  by_cases hzb : z = F.bitVar
  · subst hzb; simp
  · have hzx : z ≠ x :=
      Nat.ne_of_lt (Nat.lt_of_le_of_lt hz
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hx))
    simp [updateEnv, hzb, hzx]

private theorem satSigmaB0ModP_substStrRaw {p : Nat} (Y : Nat) (F : SigmaB0ModPStrDef p)
    (σ : Nat → Word) :
    ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat), φ.boundVarsGe (F.maxVar + 1) →
      satSigmaB0ModP ρ σ (φ.substStrRaw Y F) = satSigmaB0ModP ρ (updateEnv σ Y (F.eval ρ σ)) φ
  | .eq t₁ t₂, ρ, _ | .le t₁ t₂, ρ, _ | .lt t₁ t₂, ρ, _ => by
      have hL : (fun Z => (updateEnv σ Y (F.eval ρ σ) Z).length) =
          updateEnv (fun Z => (σ Z).length) Y (F.lenTerm.eval ρ σ) := by
        funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ]
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP, NumTerm.eval]
      simp only [hL, NumTerm.evalLen_substStrLen]
      exact congrArg (@decide _) (Subsingleton.elim _ _)
  | .mem t Z, ρ, _ => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      have ht : (t.substStrLen Y F.lenTerm).eval ρ σ = t.eval ρ (updateEnv σ Y (F.eval ρ σ)) := by
        dsimp only [NumTerm.eval]; rw [hL, NumTerm.evalLen_substStrLen]; rfl
      dsimp only [SigmaB0ModPForm.substStrRaw]
      by_cases hZY : Z = Y
      · subst hZY
        simp only [↓reduceIte, satSigmaB0ModP, satSigmaB0ModP_substNum, updateEnv_same,
          SigmaB0ModPStrDef.eval_lookup, ht]
      · simp only [hZY, ↓reduceIte, satSigmaB0ModP, updateEnv_ne _ _ hZY, ht]
  | .const _, _, _ => rfl
  | .neg φ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP]
      rw [satSigmaB0ModP_substStrRaw Y F σ φ ρ hbv]
  | .and φ ψ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP]
      rw [satSigmaB0ModP_substStrRaw Y F σ φ ρ hbv.1, satSigmaB0ModP_substStrRaw Y F σ ψ ρ hbv.2]
  | .or φ ψ, ρ, hbv => by
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP]
      rw [satSigmaB0ModP_substStrRaw Y F σ φ ρ hbv.1, satSigmaB0ModP_substStrRaw Y F σ ψ ρ hbv.2]
  | .bAll x b φ, ρ, hbv => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP, NumTerm.eval]
      rw [hL, NumTerm.evalLen_substStrLen]
      congr 1; funext i
      rw [satSigmaB0ModP_substStrRaw Y F σ φ (updateEnv ρ x i) hbv.2,
        modPStrDef_eval_update_above F ρ σ x i (by have := hbv.1; omega)]
  | .bEx x b φ, ρ, hbv => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP, NumTerm.eval]
      rw [hL, NumTerm.evalLen_substStrLen]
      congr 1; funext i
      rw [satSigmaB0ModP_substStrRaw Y F σ φ (updateEnv ρ x i) hbv.2,
        modPStrDef_eval_update_above F ρ σ x i (by have := hbv.1; omega)]
  | .modP_zero x b φ, ρ, hbv => by
      have hL : (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
          updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
        funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
      dsimp only [SigmaB0ModPForm.substStrRaw, satSigmaB0ModP, NumTerm.eval]
      have hf : (fun i => satSigmaB0ModP (updateEnv ρ x i) σ (φ.substStrRaw Y F)) =
          (fun i => satSigmaB0ModP (updateEnv ρ x i) (updateEnv σ Y (F.eval ρ σ)) φ) := by
        funext i
        rw [satSigmaB0ModP_substStrRaw Y F σ φ (updateEnv ρ x i) hbv.2,
          modPStrDef_eval_update_above F ρ σ x i (by have := hbv.1; omega)]
      simp only [hL, NumTerm.evalLen_substStrLen, hf]
      exact congrArg (@decide _) (Subsingleton.elim _ _)

/-- Total, capture-free substitution `φ[F/Y]` of `F : SigmaB0ModPStrDef p` for string variable `Y`. -/
def SigmaB0ModPForm.substStr {p : Nat} (Y : Nat) (F : SigmaB0ModPStrDef p)
    (φ : SigmaB0ModPForm p) : SigmaB0ModPForm p :=
  let next := max φ.maxVar F.maxVar + 1
  (φ.freshen id next).1.substStrRaw Y F

/-- `substStr` commutes with `toModP p`. -/
theorem toModP_substStr (p Y : Nat) (F : SigmaB0StrDef) (φ : SigmaB0Form) :
    (toModP p φ).substStr Y (strDefToModP p F) = toModP p (φ.substStr Y F) := by
  have hmax : (strDefToModP p F).maxVar = F.maxVar := by
    dsimp only [SigmaB0ModPStrDef.maxVar, strDefToModP, SigmaB0StrDef.maxVar]
    rw [toModP_maxVar]
  have hraw : ∀ ψ : SigmaB0Form,
      (toModP p ψ).substStrRaw Y (strDefToModP p F) = toModP p (ψ.substStrRaw Y F) := by
    intro ψ
    induction ψ with
    | eq _ _ | le _ _ | lt _ _ | const _ => rfl
    | mem t Z =>
        dsimp only [toModP, SigmaB0ModPForm.substStrRaw, SigmaB0Form.substStrRaw, strDefToModP]
        by_cases hZY : Z = Y
        · subst hZY; simp only [↓reduceIte, toModP, toModP_substNum]
        · simp only [hZY, ↓reduceIte, toModP]
    | neg ψ ih => dsimp only [toModP, SigmaB0ModPForm.substStrRaw, SigmaB0Form.substStrRaw]; rw [ih]
    | and ψ₁ ψ₂ ih1 ih2 =>
        dsimp only [toModP, SigmaB0ModPForm.substStrRaw, SigmaB0Form.substStrRaw]; rw [ih1, ih2]
    | or ψ₁ ψ₂ ih1 ih2 =>
        dsimp only [toModP, SigmaB0ModPForm.substStrRaw, SigmaB0Form.substStrRaw]; rw [ih1, ih2]
    | bAll _ _ ψ ih =>
        dsimp only [toModP, SigmaB0ModPForm.substStrRaw, SigmaB0Form.substStrRaw]; rw [ih]; rfl
    | bEx _ _ ψ ih =>
        dsimp only [toModP, SigmaB0ModPForm.substStrRaw, SigmaB0Form.substStrRaw]; rw [ih]; rfl
  dsimp only [SigmaB0ModPForm.substStr, SigmaB0Form.substStr]
  rw [toModP_maxVar, hmax, toModP_freshen, hraw]

/-- Exact semantic substitution theorem for capture-free `SigmaB0ModPForm.substStr`. -/
theorem satSigmaB0ModP_substStr {p : Nat} (Y : Nat) (F : SigmaB0ModPStrDef p)
    (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0ModP ρ σ (φ.substStr Y F) = satSigmaB0ModP ρ (updateEnv σ Y (F.eval ρ σ)) φ := by
  dsimp only [SigmaB0ModPForm.substStr]
  let next := max φ.maxVar F.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (F.maxVar + 1) :=
    modP_boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [satSigmaB0ModP_substStrRaw Y F σ _ ρ hbv]
  exact satSigmaB0ModP_freshen (updateEnv σ Y (F.eval ρ σ)) φ id ρ ρ next
    (fun y hy => by dsimp only [id, next]; omega) (fun _ _ => rfl)

/-- Conditional combination `if cond then F₁ else F₂` of two `Σ^B_0[p]` string functions. -/
def SigmaB0ModPStrDef.ite {p : Nat} (cond : SigmaB0ModPForm p)
    (F₁ F₂ : SigmaB0ModPStrDef p) : SigmaB0ModPStrDef p :=
  let v := max cond.maxVar (max F₁.maxVar F₂.maxVar) + 1
  let b₁ := F₁.bitForm.substNum F₁.bitVar (.var v)
  let b₂ := F₂.bitForm.substNum F₂.bitVar (.var v)
  { lenTerm := F₁.lenTerm
    bitVar := v
    bitForm := .or (.and cond b₁) (.and (.neg cond) b₂) }

/-- Semantic correctness of `SigmaB0ModPStrDef.ite`. -/
theorem SigmaB0ModPStrDef.eval_ite {p : Nat} (cond : SigmaB0ModPForm p)
    (F₁ F₂ : SigmaB0ModPStrDef p) (hlen : F₁.lenTerm = F₂.lenTerm)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (SigmaB0ModPStrDef.ite cond F₁ F₂).eval ρ σ =
      if satSigmaB0ModP ρ σ cond then F₁.eval ρ σ else F₂.eval ρ σ := by
  let v := max cond.maxVar (max F₁.maxVar F₂.maxVar) + 1
  have hv_cond : cond.maxVar < v := by dsimp only [v]; omega
  have hv1 : F₁.bitForm.maxVar < v := by dsimp only [v, SigmaB0ModPStrDef.maxVar]; omega
  have hv2 : F₂.bitForm.maxVar < v := by dsimp only [v, SigmaB0ModPStrDef.maxVar]; omega
  cases hc : satSigmaB0ModP ρ σ cond with
  | true =>
      simp only [↓reduceIte, SigmaB0ModPStrDef.eval, SigmaB0ModPStrDef.ite]
      apply List.map_congr_left; intro i _
      have hc' : satSigmaB0ModP (updateEnv ρ v i) σ cond = true := by
        rw [satSigmaB0ModP_congr_env σ cond (updateEnv ρ v i) ρ fun y hy =>
          updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv_cond))]; exact hc
      dsimp only [v] at hc'
      simp only [satSigmaB0ModP, hc', Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
        satSigmaB0ModP_substNum, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      refine satSigmaB0ModP_congr_env σ F₁.bitForm _ _ fun y hy => ?_
      by_cases hyb : y = F₁.bitVar
      · subst hyb; simp
      · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv1)
        dsimp only [v] at hyv; simp [updateEnv, hyb, hyv]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, SigmaB0ModPStrDef.eval, SigmaB0ModPStrDef.ite, hlen]
      apply List.map_congr_left; intro i _
      have hc' : satSigmaB0ModP (updateEnv ρ v i) σ cond = false := by
        rw [satSigmaB0ModP_congr_env σ cond (updateEnv ρ v i) ρ fun y hy =>
          updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv_cond))]; exact hc
      dsimp only [v] at hc'
      simp only [satSigmaB0ModP, hc', Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
        satSigmaB0ModP_substNum, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      refine satSigmaB0ModP_congr_env σ F₂.bitForm _ _ fun y hy => ?_
      by_cases hyb : y = F₂.bitVar
      · subst hyb; simp
      · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hv2)
        dsimp only [v] at hyv; simp [updateEnv, hyb, hyv]

/-- Composition `F[G/Y]` substituting `G : SigmaB0ModPStrDef p` for string variable `Y` in `F`. -/
def SigmaB0ModPStrDef.substStr {p : Nat} (F : SigmaB0ModPStrDef p) (Y : Nat)
    (G : SigmaB0ModPStrDef p) : SigmaB0ModPStrDef p :=
  let v := max G.maxVar F.maxVar + 1
  { lenTerm := F.lenTerm.substStrLen Y G.lenTerm
    bitVar := v
    bitForm := (F.bitForm.substNum F.bitVar (.var v)).substStr Y G }

/-- Semantic composition law for `SigmaB0ModPStrDef.substStr`. -/
theorem SigmaB0ModPStrDef.eval_substStr {p : Nat} (Y : Nat) (G F : SigmaB0ModPStrDef p)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (F.substStr Y G).eval ρ σ = F.eval ρ (updateEnv σ Y (G.eval ρ σ)) := by
  let v := max G.maxVar F.maxVar + 1
  have hvG : G.maxVar < v := by dsimp only [v]; omega
  have hvF : F.bitForm.maxVar < v := by dsimp only [v, SigmaB0ModPStrDef.maxVar]; omega
  have hL : (fun U => (updateEnv σ Y (G.eval ρ σ) U).length) =
      updateEnv (fun U => (σ U).length) Y (G.lenTerm.eval ρ σ) := by
    funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
  have hlen : (F.lenTerm.substStrLen Y G.lenTerm).eval ρ σ =
      F.lenTerm.eval ρ (updateEnv σ Y (G.eval ρ σ)) := by
    dsimp only [NumTerm.eval]; rw [hL, NumTerm.evalLen_substStrLen]; rfl
  show List.map (fun i => satSigmaB0ModP (updateEnv ρ v i) σ
      ((F.bitForm.substNum F.bitVar (.var v)).substStr Y G))
      (List.range ((F.lenTerm.substStrLen Y G.lenTerm).eval ρ σ)) =
    List.map (fun i => satSigmaB0ModP (updateEnv ρ F.bitVar i) (updateEnv σ Y (G.eval ρ σ)) F.bitForm)
      (List.range (F.lenTerm.eval ρ (updateEnv σ Y (G.eval ρ σ))))
  rw [hlen]
  apply List.map_congr_left; intro i _
  rw [satSigmaB0ModP_substStr, modPStrDef_eval_update_above G ρ σ v i hvG, satSigmaB0ModP_substNum]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  refine satSigmaB0ModP_congr_env _ F.bitForm _ _ fun y hy => ?_
  by_cases hyb : y = F.bitVar
  · subst hyb; simp
  · have hyv : y ≠ v := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hvF)
    simp [updateEnv, hyb, hyv]

/-! ### Sequent Calculi `V0ModPProof p` and `V0ModPSigmaB1Proof p` -/

/-- Two-sorted modular bounded arithmetic sequent calculus `V0ModPProof p Γ Δ` extending `V0Proof`
(`2-BASIC`, bounded quantifiers, `Σ^B_0[p]`-`IND`) with modular `MOD_p` counting axioms. -/
inductive V0ModPProof (p : Nat) : List (SigmaB0ModPForm p) → List (SigmaB0ModPForm p) → Type where
  | ax (φ : SigmaB0ModPForm p) : V0ModPProof p [φ] [φ]
  | weakL {Γ Δ} (φ : SigmaB0ModPForm p) : V0ModPProof p Γ Δ → V0ModPProof p (φ :: Γ) Δ
  | weakR {Γ Δ} (φ : SigmaB0ModPForm p) : V0ModPProof p Γ Δ → V0ModPProof p Γ (φ :: Δ)
  | contrL {Γ Δ} (φ : SigmaB0ModPForm p) : V0ModPProof p (φ :: φ :: Γ) Δ → V0ModPProof p (φ :: Γ) Δ
  | contrR {Γ Δ} (φ : SigmaB0ModPForm p) : V0ModPProof p Γ (φ :: φ :: Δ) → V0ModPProof p Γ (φ :: Δ)
  | exchL {Γ₁ Γ₂ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p (Γ₁ ++ φ :: ψ :: Γ₂) Δ → V0ModPProof p (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {Γ Δ₁ Δ₂} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p Γ (Δ₁ ++ φ :: ψ :: Δ₂) → V0ModPProof p Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | cut {Γ Δ} (φ : SigmaB0ModPForm p) :
      V0ModPProof p Γ (φ :: Δ) → V0ModPProof p (φ :: Γ) Δ → V0ModPProof p Γ Δ
  | constFalseL : V0ModPProof p [.const false] []
  | constTrueR : V0ModPProof p [] [.const true]
  | negL {Γ Δ} (φ : SigmaB0ModPForm p) : V0ModPProof p Γ (φ :: Δ) → V0ModPProof p (.neg φ :: Γ) Δ
  | negR {Γ Δ} (φ : SigmaB0ModPForm p) : V0ModPProof p (φ :: Γ) Δ → V0ModPProof p Γ (.neg φ :: Δ)
  | andL₁ {Γ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p (φ :: Γ) Δ → V0ModPProof p (.and φ ψ :: Γ) Δ
  | andL₂ {Γ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p (ψ :: Γ) Δ → V0ModPProof p (.and φ ψ :: Γ) Δ
  | andR {Γ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p Γ (φ :: Δ) → V0ModPProof p Γ (ψ :: Δ) → V0ModPProof p Γ (.and φ ψ :: Δ)
  | orL {Γ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p (φ :: Γ) Δ → V0ModPProof p (ψ :: Γ) Δ → V0ModPProof p (.or φ ψ :: Γ) Δ
  | orR₁ {Γ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p Γ (φ :: Δ) → V0ModPProof p Γ (.or φ ψ :: Δ)
  | orR₂ {Γ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p Γ (ψ :: Δ) → V0ModPProof p Γ (.or φ ψ :: Δ)
  | bAllL {Γ Δ} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm p) :
      V0ModPProof p (φ.substNum x s :: Γ) Δ → V0ModPProof p (.lt s b :: .bAll x b φ :: Γ) Δ
  | bAllR {Γ Δ} (x : Nat) (b : NumTerm) (φ : SigmaB0ModPForm p)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0ModPProof p (.lt (.var x) b :: Γ) (φ :: Δ) → V0ModPProof p Γ (.bAll x b φ :: Δ)
  | bExL {Γ Δ} (x : Nat) (b : NumTerm) (φ : SigmaB0ModPForm p)
      (hfresh : b.maxVar < x ∧ (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0ModPProof p (.lt (.var x) b :: φ :: Γ) Δ → V0ModPProof p (.bEx x b φ :: Γ) Δ
  | bExR {Γ Δ} (x : Nat) (b s : NumTerm) (φ : SigmaB0ModPForm p) :
      V0ModPProof p Γ (φ.substNum x s :: Δ) → V0ModPProof p (.lt s b :: Γ) (.bEx x b φ :: Δ)
  | basicAddZero (t : NumTerm) : V0ModPProof p [] [.eq (.add t .zero) t]
  | basicAddSucc (t₁ t₂ : NumTerm) :
      V0ModPProof p [] [.eq (.add t₁ (.add t₂ .one)) (.add (.add t₁ t₂) .one)]
  | basicMulZero (t : NumTerm) : V0ModPProof p [] [.eq (.mul t .zero) .zero]
  | basicMulSucc (t₁ t₂ : NumTerm) :
      V0ModPProof p [] [.eq (.mul t₁ (.add t₂ .one)) (.add (.mul t₁ t₂) t₁)]
  | basicLtZero (t : NumTerm) : V0ModPProof p [.lt t .zero] []
  | basicLtSucc (t₁ t₂ : NumTerm) :
      V0ModPProof p [] [.iff (.lt t₁ (.add t₂ .one)) (.le t₁ t₂)]
  | basicLeIff (t₁ t₂ : NumTerm) :
      V0ModPProof p [] [.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))]
  | basicEqRefl (t : NumTerm) : V0ModPProof p [] [.eq t t]
  | basicEqSymm (t₁ t₂ : NumTerm) : V0ModPProof p [.eq t₁ t₂] [.eq t₂ t₁]
  | basicEqTrans (t₁ t₂ t₃ : NumTerm) : V0ModPProof p [.eq t₁ t₂, .eq t₂ t₃] [.eq t₁ t₃]
  | basicMemLtLen (t : NumTerm) (X : Nat) : V0ModPProof p [.mem t X] [.lt t (.len X)]
  | basicMemCong (t₁ t₂ : NumTerm) (X : Nat) :
      V0ModPProof p [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]
  | basicArith {Γ Δ}
      (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
      (hvalid : ∀ ρ L : Nat → Nat,
        (∀ γ ∈ Γ, satModPArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satModPArithAtom ρ L δ = true) :
      V0ModPProof p Γ Δ
  | ind {Γ Δ} (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p)
      (hfresh : (∀ γ ∈ Γ, γ.maxVar < x) ∧ (∀ δ ∈ Δ, δ.maxVar < x)) :
      V0ModPProof p Γ (φ.substNum x .zero :: Δ) →
      V0ModPProof p (φ :: Γ) (φ.substNum x (.add (.var x) .one) :: Δ) →
      V0ModPProof p Γ (φ.substNum x t :: Δ)
  | modPZeroEmpty (x : Nat) (φ : SigmaB0ModPForm p) :
      V0ModPProof p [] [.modP_zero x .zero φ]
  | modPZeroStepFalse (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p) :
      V0ModPProof p [.neg (φ.substNum x t)]
        [.iff (.modP_zero x (.add t .one) φ) (.modP_zero x t φ)]
  | modPZeroCong (x : Nat) (t₁ t₂ : NumTerm) (φ : SigmaB0ModPForm p) :
      V0ModPProof p [.eq t₁ t₂, .modP_zero x t₁ φ] [.modP_zero x t₂ φ]
  | modPZeroExt (x : Nat) (t : NumTerm) (φ ψ : SigmaB0ModPForm p) :
      V0ModPProof p [.bAll x t (.iff φ ψ), .modP_zero x t φ] [.modP_zero x t ψ]
  | modPZeroPeriod (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p) (hxt : t.maxVar < x) :
      V0ModPProof p [.bAll x (.add t (numConst p)) (.imp (.le t (.var x)) φ)]
        [.iff (.modP_zero x (.add t (numConst p)) φ) (.modP_zero x t φ)]

/-- Semantic truth of a `Σ^B_0[p]` sequent `Γ ⇒ Δ` under `(ρ, σ)`. -/
def satV0ModPSequent {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (Γ Δ : List (SigmaB0ModPForm p)) : Prop :=
  (∀ γ ∈ Γ, satSigmaB0ModP ρ σ γ = true) → ∃ δ ∈ Δ, satSigmaB0ModP ρ σ δ = true

private theorem satSigmaB0ModP_eq_satArithAtom {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (φ : SigmaB0ModPForm p) (ha : φ.isArithAtom = true) :
    satSigmaB0ModP ρ σ φ = satModPArithAtom ρ (fun X => (σ X).length) φ := by
  cases φ <;> simp [SigmaB0ModPForm.isArithAtom] at ha <;> rfl

private theorem mem_exch_modP {α : Type} (A₁ A₂ : List α) (φ ψ x : α)
    (hx : x ∈ A₁ ++ φ :: ψ :: A₂) : x ∈ A₁ ++ ψ :: φ :: A₂ := by
  rcases List.mem_append.mp hx with h1 | h2
  · exact List.mem_append_left _ h1
  · apply List.mem_append_right
    rcases List.mem_cons.mp h2 with rfl | h3
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)

private theorem satSigmaB0ModP_update_above {p : Nat} (σ : Nat → Word) (φ : SigmaB0ModPForm p)
    (ρ : Nat → Nat) (x i : Nat) (h : φ.maxVar < x) :
    satSigmaB0ModP (updateEnv ρ x i) σ φ = satSigmaB0ModP ρ σ φ :=
  satSigmaB0ModP_congr_env σ φ (updateEnv ρ x i) ρ fun _ hy =>
    updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy h))

private theorem list_countP_range_add (m k : Nat) (f : Nat → Bool) :
    (List.range (m + k)).countP f =
      (List.range m).countP f + (List.range k).countP (fun j => f (m + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.countP_append, List.countP_append,
        ih, Nat.add_assoc]
      simp

/-- **Soundness of `V0ModPProof p`:** every derivable `V⁰[p]` sequent is semantically valid under
every two-sorted assignment `(ρ, σ)`. -/
theorem v0ModP_sound {p : Nat} {Γ Δ : List (SigmaB0ModPForm p)} (π : V0ModPProof p Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satV0ModPSequent ρ σ Γ Δ := by
  induction π with
  | ax φ => intro ρ σ h; exact ⟨φ, List.mem_cons_self, h φ List.mem_cons_self⟩
  | weakL _ _ ih =>
      intro ρ σ h; exact ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
  | weakR _ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      exact ⟨δ, List.mem_cons_of_mem _ hδ, hδt⟩
  | contrL _ _ ih =>
      intro ρ σ h
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h _ List.mem_cons_self) (h γ)
  | contrR _ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      exact ⟨δ, (List.mem_cons.mp hδ).elim (fun e => e ▸ List.mem_cons_self) id, hδt⟩
  | exchL φ ψ _ ih =>
      intro ρ σ h; exact ih ρ σ fun γ hγ => h γ (mem_exch_modP _ _ φ ψ γ hγ)
  | exchR φ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      exact ⟨δ, mem_exch_modP _ _ φ ψ δ hδ, hδt⟩
  | cut _ _ _ ih1 ih2 =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hδt) (h γ)
      · exact ⟨δ, hrest, hδt⟩
  | constFalseL => intro ρ σ h; cases h (.const false) List.mem_cons_self
  | constTrueR => intro ρ σ _; exact ⟨.const true, List.mem_cons_self, rfl⟩
  | negL φ _ ih =>
      intro ρ σ h
      have hneg := h (.neg φ) List.mem_cons_self
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hrest
      · dsimp only [satSigmaB0ModP] at hneg; rw [hδt] at hneg; cases hneg
      · exact ⟨δ, hrest, hδt⟩
  | negR φ _ ih =>
      intro ρ σ h
      cases hφ : satSigmaB0ModP ρ σ φ with
      | false => exact ⟨.neg φ, List.mem_cons_self, by simp [satSigmaB0ModP, hφ]⟩
      | true =>
          obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hφ) (h γ)
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hδt⟩
  | andL₁ φ ψ _ ih =>
      intro ρ σ h
      have hand := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hand.1) fun hγ' =>
        h γ (List.mem_cons_of_mem _ hγ')
  | andL₂ φ ψ _ ih =>
      intro ρ σ h
      have hand := (Bool.and_eq_true _ _).mp (h (.and φ ψ) List.mem_cons_self)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hand.2) fun hγ' =>
        h γ (List.mem_cons_of_mem _ hγ')
  | andR φ ψ _ _ ih1 ih2 =>
      intro ρ σ h
      obtain ⟨δ₁, hδ₁, h1⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ₁ with rfl | hrest1
      · obtain ⟨δ₂, hδ₂, h2⟩ := ih2 ρ σ h
        rcases List.mem_cons.mp hδ₂ with rfl | hrest2
        · exact ⟨.and δ₁ δ₂, List.mem_cons_self, by simp [satSigmaB0ModP, h1, h2]⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, h2⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, h1⟩
  | orL φ ψ _ _ ih1 ih2 =>
      intro ρ σ h
      rcases (Bool.or_eq_true _ _).mp (h (.or φ ψ) List.mem_cons_self) with h1 | h2
      · exact ih1 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h1) fun hγ' =>
          h γ (List.mem_cons_of_mem _ hγ')
      · exact ih2 ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ h2) fun hγ' =>
          h γ (List.mem_cons_of_mem _ hγ')
  | orR₁ φ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.or δ ψ, List.mem_cons_self, by simp [satSigmaB0ModP, hδt]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | orR₂ φ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.or φ δ, List.mem_cons_self, by simp [satSigmaB0ModP, hδt]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | bAllL x b s φ _ ih =>
      intro ρ σ h
      have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      have hall := List.all_eq_true.mp (h (.bAll x b φ) (List.mem_cons_of_mem _ List.mem_cons_self))
      have hinst : satSigmaB0ModP ρ σ (φ.substNum x s) = true := by
        rw [satSigmaB0ModP_substNum]; exact hall (s.eval ρ σ) (List.mem_range.mpr hlt)
      exact ih ρ σ fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hinst) fun hγ' =>
        h γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ'))
  | bAllR x b φ hfresh _ ih =>
      intro ρ σ h
      cases hall : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) with
      | true => exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
      | false =>
          obtain ⟨i, hi, hif⟩ : ∃ i ∈ List.range (b.eval ρ σ),
              satSigmaB0ModP (updateEnv ρ x i) σ φ = false := by
            by_contra hex
            have ht : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) = true :=
              List.all_eq_true.mpr fun i hi => by
                cases hv : satSigmaB0ModP (updateEnv ρ x i) σ φ with
                | true => rfl
                | false => exact False.elim (hex ⟨i, hi, hv⟩)
            rw [ht] at hall; cases hall
          have hi_lt : i < b.eval ρ σ := List.mem_range.mp hi
          have hb_eq : b.eval (updateEnv ρ x i) σ = b.eval ρ σ :=
            evalLen_update_above b ρ _ x i hfresh.1
          obtain ⟨δ, hδ, hδt⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · simp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
              exact decide_eq_true (by dsimp only [NumTerm.eval] at hb_eq hi_lt; rw [hb_eq]; exact hi_lt)
            · rw [satSigmaB0ModP_update_above σ γ ρ x i (hfresh.2.1 γ hγ')]; exact h γ hγ'
          rcases List.mem_cons.mp hδ with rfl | hrest
          · rw [hif] at hδt; cases hδt
          · rw [satSigmaB0ModP_update_above σ δ ρ x i (hfresh.2.2 δ hrest)] at hδt
            exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | bExL x b φ hfresh _ ih =>
      intro ρ σ h
      have hex := List.any_eq_true.mp (h (.bEx x b φ) List.mem_cons_self)
      obtain ⟨i, hi, hit⟩ := hex
      have hi_lt : i < b.eval ρ σ := List.mem_range.mp hi
      have hb_eq : b.eval (updateEnv ρ x i) σ = b.eval ρ σ :=
        evalLen_update_above b ρ _ x i hfresh.1
      obtain ⟨δ, hδ, hδt⟩ := ih (updateEnv ρ x i) σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · simp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact decide_eq_true (by dsimp only [NumTerm.eval] at hb_eq hi_lt; rw [hb_eq]; exact hi_lt)
        · rcases List.mem_cons.mp h1 with rfl | hγ'
          · exact hit
          · rw [satSigmaB0ModP_update_above σ γ ρ x i (hfresh.2.1 γ hγ')]
            exact h γ (List.mem_cons_of_mem _ hγ')
      rw [satSigmaB0ModP_update_above σ δ ρ x i (hfresh.2.2 δ hδ)] at hδt
      exact ⟨δ, hδ, hδt⟩
  | bExR x b s φ _ ih =>
      intro ρ σ h
      have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hrest
      · rw [satSigmaB0ModP_substNum] at hδt
        exact ⟨.bEx x b φ, List.mem_cons_self,
          List.any_eq_true.mpr ⟨s.eval ρ σ, List.mem_range.mpr hlt, hδt⟩⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | basicAddZero t =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (Nat.add_zero _)⟩
  | basicAddSucc t₁ t₂ =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (Nat.add_assoc _ _ _).symm⟩
  | basicMulZero t =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (Nat.mul_zero _)⟩
  | basicMulSucc t₁ t₂ =>
      intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true (by
        dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [Nat.mul_add, Nat.mul_one])⟩
  | basicLtZero t =>
      intro ρ σ h
      have hlt := of_decide_eq_true (h (.lt t .zero) List.mem_cons_self)
      exact absurd hlt (Nat.not_lt_zero _)
  | basicLtSucc t₁ t₂ =>
      intro ρ σ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0ModP_iff]; dsimp only [satSigmaB0ModP]
      change (decide (t₁.eval ρ σ < t₂.eval ρ σ + 1) == decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)) = true
      by_cases h : t₁.eval ρ σ ≤ t₂.eval ρ σ
      · rw [decide_eq_true h, decide_eq_true (Nat.lt_succ_of_le h)]; rfl
      · rw [decide_eq_false h, decide_eq_false (fun h1 => h (Nat.le_of_lt_succ h1))]; rfl
  | basicLeIff t₁ t₂ =>
      intro ρ σ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0ModP_iff]; dsimp only [satSigmaB0ModP]
      by_cases h1 : t₁.eval ρ σ < t₂.eval ρ σ
      · rw [decide_eq_true h1, decide_eq_true (Nat.le_of_lt h1)]; rfl
      · by_cases h2 : t₁.eval ρ σ = t₂.eval ρ σ
        · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true (Nat.le_of_eq h2)]; rfl
        · have hle : ¬(t₁.eval ρ σ ≤ t₂.eval ρ σ) := fun h => (Nat.lt_or_eq_of_le h).elim h1 h2
          rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hle]; rfl
  | basicEqRefl t => intro ρ σ _; exact ⟨_, List.mem_cons_self, decide_eq_true rfl⟩
  | basicEqSymm _ _ =>
      intro ρ σ h
      exact ⟨_, List.mem_cons_self, decide_eq_true (of_decide_eq_true (h _ List.mem_cons_self)).symm⟩
  | basicEqTrans _ _ _ =>
      intro ρ σ h
      exact ⟨_, List.mem_cons_self, decide_eq_true
        ((of_decide_eq_true (h _ List.mem_cons_self)).trans
          (of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  | basicMemLtLen t X =>
      intro ρ σ h
      have hm := h (.mem t X) List.mem_cons_self
      dsimp only [satSigmaB0ModP, OracleCircuit.lookup] at hm
      refine ⟨_, List.mem_cons_self, decide_eq_true ?_⟩
      by_cases hlt : t.eval ρ σ < (σ X).length
      · exact hlt
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hm; cases hm
  | basicMemCong t₁ t₂ X =>
      intro ρ σ h
      have heq : t₁.eval ρ σ = t₂.eval ρ σ := of_decide_eq_true (h _ List.mem_cons_self)
      have hm := h (.mem t₁ X) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨_, List.mem_cons_self, by dsimp only [satSigmaB0ModP] at hm ⊢; rw [← heq]; exact hm⟩
  | basicArith hatoms hvalid =>
      intro ρ σ h
      obtain ⟨δ, hδ, hδt⟩ := hvalid ρ (fun X => (σ X).length) fun γ hγ => by
        rw [← satSigmaB0ModP_eq_satArithAtom ρ σ γ (hatoms γ (List.mem_append_left _ hγ))]
        exact h γ hγ
      exact ⟨δ, hδ, by rwa [satSigmaB0ModP_eq_satArithAtom ρ σ δ (hatoms δ (List.mem_append_right _ hδ))]⟩
  | @ind Γ₀ Δ₀ x t φ hfresh _ _ ih0 ihs =>
      intro ρ σ h
      have hgo : ∀ m : Nat, ∃ δ ∈ φ :: Δ₀,
          (δ = φ ∧ satSigmaB0ModP (updateEnv ρ x m) σ φ = true) ∨
          (δ ∈ Δ₀ ∧ satSigmaB0ModP ρ σ δ = true) := by
        intro m
        induction m with
        | zero =>
            obtain ⟨δ, hδ, hδt⟩ := ih0 ρ σ h
            rcases List.mem_cons.mp hδ with rfl | hrest
            · rw [satSigmaB0ModP_substNum] at hδt
              exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, hδt⟩⟩
            · exact ⟨δ, List.mem_cons_of_mem _ hrest, Or.inr ⟨hrest, hδt⟩⟩
        | succ m ihm =>
            obtain ⟨δ, _, hcase⟩ := ihm
            rcases hcase with ⟨_, hm⟩ | ⟨hrest, hδt⟩
            · obtain ⟨δ', hδ', hδ't⟩ := ihs (updateEnv ρ x m) σ fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | hγ'
                · exact hm
                · rw [satSigmaB0ModP_update_above σ γ ρ x m (hfresh.1 γ hγ')]; exact h γ hγ'
              rcases List.mem_cons.mp hδ' with rfl | hrest'
              · rw [satSigmaB0ModP_substNum] at hδ't
                have hupd : updateEnv (updateEnv ρ x m) x
                    ((NumTerm.add (.var x) .one).eval (updateEnv ρ x m) σ) =
                    updateEnv ρ x (m + 1) := by
                  funext y; by_cases hy : y = x
                  · subst hy; rw [updateEnv_same, updateEnv_same]
                    dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
                  · rw [updateEnv_ne _ _ hy, updateEnv_ne _ _ hy, updateEnv_ne _ _ hy]
                rw [hupd] at hδ't
                exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, hδ't⟩⟩
              · rw [satSigmaB0ModP_update_above σ δ' ρ x m (hfresh.2 δ' hrest')] at hδ't
                exact ⟨δ', List.mem_cons_of_mem _ hrest', Or.inr ⟨hrest', hδ't⟩⟩
            · exact ⟨δ, List.mem_cons_of_mem _ hrest, Or.inr ⟨hrest, hδt⟩⟩
      obtain ⟨δ, _, hcase⟩ := hgo (t.eval ρ σ)
      rcases hcase with ⟨_, hmt⟩ | ⟨hrest, hδt⟩
      · exact ⟨φ.substNum x t, List.mem_cons_self, by rw [satSigmaB0ModP_substNum]; exact hmt⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | modPZeroEmpty x φ =>
      intro ρ σ _
      exact ⟨_, List.mem_cons_self, by simp [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]⟩
  | modPZeroStepFalse x t φ =>
      intro ρ σ h
      have hneg := h (.neg (φ.substNum x t)) List.mem_cons_self
      dsimp only [satSigmaB0ModP] at hneg
      rw [satSigmaB0ModP_substNum] at hneg
      have hf : satSigmaB0ModP (updateEnv ρ x (t.eval ρ σ)) σ φ = false := by
        cases hv : satSigmaB0ModP (updateEnv ρ x (t.eval ρ σ)) σ φ with
        | false => rfl
        | true => rw [hv] at hneg; cases hneg
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0ModP_iff]
      dsimp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]
      have h1 : ([t.evalLen ρ fun X => (σ X).length].countP fun i =>
          satSigmaB0ModP (updateEnv ρ x i) σ φ) = 0 := by
        simp [NumTerm.eval] at hf; simp [hf]
      simp only [List.range_succ, List.countP_append, h1, Nat.add_zero]
      exact beq_self_eq_true _
  | modPZeroCong x t₁ t₂ φ =>
      intro ρ σ h
      have heq : t₁.eval ρ σ = t₂.eval ρ σ := of_decide_eq_true (h _ List.mem_cons_self)
      have hm := h (.modP_zero x t₁ φ) (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [satSigmaB0ModP] at hm ⊢
      simpa only [heq] using hm
  | modPZeroExt x t φ ψ =>
      intro ρ σ h
      have hall := List.all_eq_true.mp (h (.bAll x t (.iff φ ψ)) List.mem_cons_self)
      have hm := h (.modP_zero x t φ) (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [satSigmaB0ModP] at hm ⊢
      have hcnt : ((List.range (t.eval ρ σ)).countP fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) =
          ((List.range (t.eval ρ σ)).countP fun i => satSigmaB0ModP (updateEnv ρ x i) σ ψ) := by
        have hcongr : ∀ l : List Nat,
            (∀ i ∈ l, satSigmaB0ModP (updateEnv ρ x i) σ φ = satSigmaB0ModP (updateEnv ρ x i) σ ψ) →
            l.countP (fun i => satSigmaB0ModP (updateEnv ρ x i) σ φ) =
            l.countP (fun i => satSigmaB0ModP (updateEnv ρ x i) σ ψ) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a as ih =>
              intro ha
              simp only [List.countP_cons, ha a List.mem_cons_self,
                ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))]
        apply hcongr
        intro i hi
        have hiff := hall i hi
        rw [satSigmaB0ModP_iff] at hiff
        exact beq_iff_eq.mp hiff
      simpa only [hcnt] using hm
  | modPZeroPeriod x t φ hxt =>
      intro ρ σ h
      have hall := List.all_eq_true.mp (h _ List.mem_cons_self)
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0ModP_iff]
      dsimp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]
      have htrue : ∀ j ∈ List.range p,
          satSigmaB0ModP (updateEnv ρ x (t.evalLen ρ (fun X => (σ X).length) + j)) σ φ = true := by
        intro j hj
        have hjlt : j < p := List.mem_range.mp hj
        have hmem : t.evalLen ρ (fun X => (σ X).length) + j ∈
            List.range ((NumTerm.add t (numConst p)).eval ρ σ) := by
          rw [List.mem_range]; dsimp only [NumTerm.eval, NumTerm.evalLen]
          rw [numConst_evalLen]; omega
        have hi := hall _ hmem
        rw [satSigmaB0ModP_imp] at hi
        dsimp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen] at hi
        simp only [updateEnv_same, evalLen_update_above t ρ _ x _ hxt] at hi
        have hle : t.evalLen ρ (fun X => (σ X).length) ≤
            t.evalLen ρ (fun X => (σ X).length) + j := Nat.le_add_right _ _
        rw [decide_eq_true hle] at hi
        simpa using hi
      have hones : ((List.range p).countP fun j =>
          satSigmaB0ModP (updateEnv ρ x (t.evalLen ρ (fun X => (σ X).length) + j)) σ φ) = p := by
        rw [List.countP_eq_length.mpr htrue, List.length_range]
      simp only [numConst_evalLen, list_countP_range_add, hones, Nat.add_mod_right]
      exact beq_self_eq_true _

/-- **Syntactic Embedding `V⁰ ⊆ V⁰[p]`:** every `V0Proof Γ Δ` embeds directly into
`V0ModPProof p (Γ.map (toModP p)) (Δ.map (toModP p))`. -/
def v0_to_v0ModP (p : Nat) :
    {Γ Δ : List SigmaB0Form} → V0Proof Γ Δ →
      V0ModPProof p (Γ.map (toModP p)) (Δ.map (toModP p))
  | _, _, .ax φ => .ax (toModP p φ)
  | _, _, .weakL φ pr => .weakL (toModP p φ) (v0_to_v0ModP p pr)
  | _, _, .weakR φ pr => .weakR (toModP p φ) (v0_to_v0ModP p pr)
  | _, _, .contrL φ pr => .contrL (toModP p φ) (v0_to_v0ModP p pr)
  | _, _, .contrR φ pr => .contrR (toModP p φ) (v0_to_v0ModP p pr)
  | _, _, .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ pr => by
      simpa only [List.map_append, List.map_cons] using
        V0ModPProof.exchL (Γ₁ := Γ₁.map (toModP p)) (Γ₂ := Γ₂.map (toModP p))
          (toModP p φ) (toModP p ψ) (by simpa only [List.map_append, List.map_cons] using v0_to_v0ModP p pr)
  | _, _, .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) φ ψ pr => by
      simpa only [List.map_append, List.map_cons] using
        V0ModPProof.exchR (Δ₁ := Δ₁.map (toModP p)) (Δ₂ := Δ₂.map (toModP p))
          (toModP p φ) (toModP p ψ) (by simpa only [List.map_append, List.map_cons] using v0_to_v0ModP p pr)
  | _, _, .cut φ pr1 pr2 => .cut (toModP p φ) (v0_to_v0ModP p pr1) (v0_to_v0ModP p pr2)
  | _, _, .constFalseL => .constFalseL
  | _, _, .constTrueR => .constTrueR
  | _, _, .negL φ pr => .negL (toModP p φ) (v0_to_v0ModP p pr)
  | _, _, .negR φ pr => .negR (toModP p φ) (v0_to_v0ModP p pr)
  | _, _, .andL₁ φ ψ pr => .andL₁ (toModP p φ) (toModP p ψ) (v0_to_v0ModP p pr)
  | _, _, .andL₂ φ ψ pr => .andL₂ (toModP p φ) (toModP p ψ) (v0_to_v0ModP p pr)
  | _, _, .andR φ ψ pr1 pr2 => .andR (toModP p φ) (toModP p ψ) (v0_to_v0ModP p pr1) (v0_to_v0ModP p pr2)
  | _, _, .orL φ ψ pr1 pr2 => .orL (toModP p φ) (toModP p ψ) (v0_to_v0ModP p pr1) (v0_to_v0ModP p pr2)
  | _, _, .orR₁ φ ψ pr => .orR₁ (toModP p φ) (toModP p ψ) (v0_to_v0ModP p pr)
  | _, _, .orR₂ φ ψ pr => .orR₂ (toModP p φ) (toModP p ψ) (v0_to_v0ModP p pr)
  | _, _, .bAllL x b s φ pr =>
      .bAllL x b s (toModP p φ) (by
        have h := v0_to_v0ModP p pr
        rw [List.map_cons, ← toModP_substNum p x s φ] at h
        exact h)
  | _, _, .bAllR x b φ hfresh pr =>
      .bAllR x b (toModP p φ)
        ⟨hfresh.1,
          fun γ hγ => by
            obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
            rw [toModP_maxVar]; exact hfresh.2.1 γ₀ hγ₀,
          fun δ hδ => by
            obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
            rw [toModP_maxVar]; exact hfresh.2.2 δ₀ hδ₀⟩
        (v0_to_v0ModP p pr)
  | _, _, .bExL x b φ hfresh pr =>
      .bExL x b (toModP p φ)
        ⟨hfresh.1,
          fun γ hγ => by
            obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
            rw [toModP_maxVar]; exact hfresh.2.1 γ₀ hγ₀,
          fun δ hδ => by
            obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
            rw [toModP_maxVar]; exact hfresh.2.2 δ₀ hδ₀⟩
        (v0_to_v0ModP p pr)
  | _, _, .bExR x b s φ pr =>
      .bExR x b s (toModP p φ) (by
        have h := v0_to_v0ModP p pr
        rw [List.map_cons, ← toModP_substNum p x s φ] at h
        exact h)
  | _, _, .basicAddZero t => .basicAddZero t
  | _, _, .basicAddSucc t₁ t₂ => .basicAddSucc t₁ t₂
  | _, _, .basicMulZero t => .basicMulZero t
  | _, _, .basicMulSucc t₁ t₂ => .basicMulSucc t₁ t₂
  | _, _, .basicLtZero t => .basicLtZero t
  | _, _, .basicLtSucc t₁ t₂ => .basicLtSucc t₁ t₂
  | _, _, .basicLeIff t₁ t₂ => .basicLeIff t₁ t₂
  | _, _, .basicEqRefl t => .basicEqRefl t
  | _, _, .basicEqSymm t₁ t₂ => .basicEqSymm t₁ t₂
  | _, _, .basicEqTrans t₁ t₂ t₃ => .basicEqTrans t₁ t₂ t₃
  | _, _, .basicMemLtLen t X => .basicMemLtLen t X
  | _, _, .basicMemCong t₁ t₂ X => .basicMemCong t₁ t₂ X
  | _, _, .basicArith hatoms hvalid =>
      .basicArith
        (fun φ hφ => by
          rw [← List.map_append] at hφ
          obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
          have ha := hatoms φ₀ hφ₀
          cases φ₀ <;> simp [SigmaB0Form.isArithAtom] at ha <;> rfl)
        (fun ρ L hΓ => by
          obtain ⟨δ₀, hδ₀, hδ₀t⟩ := hvalid ρ L fun γ₀ hγ₀ => by
            have hg := hΓ (toModP p γ₀) (List.mem_map_of_mem hγ₀)
            have ha := hatoms γ₀ (List.mem_append_left _ hγ₀)
            cases γ₀ <;> simp [SigmaB0Form.isArithAtom] at ha <;> exact hg
          refine ⟨toModP p δ₀, List.mem_map_of_mem hδ₀, ?_⟩
          have ha := hatoms δ₀ (List.mem_append_right _ hδ₀)
          cases δ₀ <;> simp [SigmaB0Form.isArithAtom] at ha <;> exact hδ₀t)
  | _, _, .ind x t φ hfresh pr0 prs => by
      have h0 := v0_to_v0ModP p pr0
      rw [List.map_cons, ← toModP_substNum p x .zero φ] at h0
      have hs := v0_to_v0ModP p prs
      rw [List.map_cons, List.map_cons, ← toModP_substNum p x (.add (.var x) .one) φ] at hs
      have hres := V0ModPProof.ind x t (toModP p φ)
        ⟨fun γ hγ => by
            obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
            rw [toModP_maxVar]; exact hfresh.1 γ₀ hγ₀,
          fun δ hδ => by
            obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
            rw [toModP_maxVar]; exact hfresh.2 δ₀ hδ₀⟩
        h0 hs
      rw [toModP_substNum p x t φ] at hres
      exact hres

/-- `Σ^B_1[p]` formulas of `V⁰[p]`: either a `Σ^B_0[p]` formula (`s0`) or an existential string
formula `∃Y` of length `lenTerm` over a `Σ^B_0[p]` matrix (`bExStr`). -/
inductive SigmaB1ModPForm (p : Nat) where
  | s0 (φ : SigmaB0ModPForm p)
  | bExStr (Y : Nat) (lenTerm : NumTerm) (φ : SigmaB0ModPForm p)
  deriving DecidableEq, Repr

/-- Embed a `SigmaB1Form` (`V⁰`) into `SigmaB1ModPForm p` (`V⁰[p]`). -/
def sigmaB1ToModP (p : Nat) : SigmaB1Form → SigmaB1ModPForm p
  | .s0 φ => .s0 (toModP p φ)
  | .bExStr Y t φ => .bExStr Y t (toModP p φ)

/-- Decidable check for whether string variable `Z` occurs anywhere in a `SigmaB1ModPForm p`. -/
def SigmaB1ModPForm.hasStrVar {p : Nat} (Z : Nat) : SigmaB1ModPForm p → Bool
  | .s0 φ => φ.hasStrVar Z
  | .bExStr Y t φ => decide (Y = Z) || t.hasStrVar Z || φ.hasStrVar Z

/-- `sigmaB1ToModP` preserves `hasStrVar`. -/
theorem sigmaB1ToModP_hasStrVar (p Z : Nat) :
    ∀ δ : SigmaB1Form, (sigmaB1ToModP p δ).hasStrVar Z = δ.hasStrVar Z
  | .s0 φ => toModP_hasStrVar p Z φ
  | .bExStr _ _ φ => by
      dsimp only [sigmaB1ToModP, SigmaB1ModPForm.hasStrVar, SigmaB1Form.hasStrVar]
      rw [toModP_hasStrVar]

/-- Two-sorted `V⁰[p]` `Σ^B_1` sequent calculus (`V0ModPSigmaB1Proof p L Γ Δ`), extending
`V0ModPProof p` with `Σ^B_0[p]`-Comprehension (`comp`), existential string introduction (`exStrR`),
and `Σ^B_1`-cut (`cutSigmaB1`). -/
inductive V0ModPSigmaB1Proof (p : Nat) :
    List (Nat × NumTerm) → List (SigmaB0ModPForm p) → List (SigmaB1ModPForm p) → Type where
  | ofV0ModP {L Γ Δ} :
      V0ModPProof p Γ Δ → V0ModPSigmaB1Proof p L Γ (Δ.map .s0)
  | weakL {L Γ Δ} (φ : SigmaB0ModPForm p) :
      V0ModPSigmaB1Proof p L Γ Δ → V0ModPSigmaB1Proof p L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1ModPForm p) :
      V0ModPSigmaB1Proof p L Γ Δ → V0ModPSigmaB1Proof p L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0ModPForm p) :
      V0ModPSigmaB1Proof p L (φ :: φ :: Γ) Δ → V0ModPSigmaB1Proof p L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1ModPForm p) :
      V0ModPSigmaB1Proof p L Γ (δ :: δ :: Δ) → V0ModPSigmaB1Proof p L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0ModPForm p) :
      V0ModPSigmaB1Proof p L (Γ₁ ++ φ :: ψ :: Γ₂) Δ →
      V0ModPSigmaB1Proof p L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1ModPForm p) :
      V0ModPSigmaB1Proof p L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) →
      V0ModPSigmaB1Proof p L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | comp (L : List (Nat × NumTerm)) (Y i : Nat) (t : NumTerm) (θ : SigmaB0ModPForm p)
      (htY : t.hasStrVar Y = false) (hθY : θ.hasStrVar Y = false) (hi : t.maxVar < i) :
      V0ModPSigmaB1Proof p L [] [.bExStr Y t (.bAll i t (.iff (.mem (.var i) Y) θ))]
  | exStrR {L Γ Δ} (Y : Nat) (F : SigmaB0ModPStrDef p) (φ : SigmaB0ModPForm p) :
      V0ModPSigmaB1Proof p L Γ (.s0 (φ.substStr Y F) :: Δ) →
      V0ModPSigmaB1Proof p L Γ (.bExStr Y F.lenTerm φ :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0ModPForm p) :
      V0ModPSigmaB1Proof p L Γ (.s0 φ :: Δ) →
      V0ModPSigmaB1Proof p L (φ :: Γ) Δ →
      V0ModPSigmaB1Proof p L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0ModPForm p)
      (htY : t.hasStrVar Y = false)
      (hLY : ∀ q ∈ L, q.1 ≠ Y ∧ q.2.hasStrVar Y = false)
      (hΓY : ∀ γ ∈ Γ, γ.hasStrVar Y = false)
      (hΔY : ∀ δ ∈ Δ, δ.hasStrVar Y = false) :
      V0ModPSigmaB1Proof p L Γ (.bExStr Y t ψ :: Δ) →
      V0ModPSigmaB1Proof p ((Y, t) :: L) (ψ :: Γ) Δ →
      V0ModPSigmaB1Proof p L Γ Δ

/-- **Syntactic Embedding of `Σ^B_1` Proofs (`V⁰ ⊆ V⁰[p]`):** every `V0SigmaB1Proof L Γ Δ`
embeds into `V0ModPSigmaB1Proof p L (Γ.map (toModP p)) (Δ.map (sigmaB1ToModP p))`. -/
def v0SigmaB1_to_v0ModPSigmaB1 (p : Nat) :
    {L : List (Nat × NumTerm)} → {Γ : List SigmaB0Form} → {Δ : List SigmaB1Form} →
    V0SigmaB1Proof L Γ Δ →
    V0ModPSigmaB1Proof p L (Γ.map (toModP p)) (Δ.map (sigmaB1ToModP p))
  | L, _, _, .ofV0 pr => by
      have h := V0ModPSigmaB1Proof.ofV0ModP (L := L) (v0_to_v0ModP p pr)
      rw [List.map_map] at h ⊢
      exact h
  | _, _, _, .weakL φ pr => .weakL (toModP p φ) (v0SigmaB1_to_v0ModPSigmaB1 p pr)
  | _, _, _, .weakR δ pr => .weakR (sigmaB1ToModP p δ) (v0SigmaB1_to_v0ModPSigmaB1 p pr)
  | _, _, _, .contrL φ pr => .contrL (toModP p φ) (v0SigmaB1_to_v0ModPSigmaB1 p pr)
  | _, _, _, .contrR δ pr => .contrR (sigmaB1ToModP p δ) (v0SigmaB1_to_v0ModPSigmaB1 p pr)
  | _, _, _, .exchL (Γ₁ := Γ₁) (Γ₂ := Γ₂) φ ψ pr => by
      simpa only [List.map_append, List.map_cons] using
        V0ModPSigmaB1Proof.exchL (Γ₁ := Γ₁.map (toModP p)) (Γ₂ := Γ₂.map (toModP p))
          (toModP p φ) (toModP p ψ)
          (by simpa only [List.map_append, List.map_cons] using v0SigmaB1_to_v0ModPSigmaB1 p pr)
  | _, _, _, .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) δ₁ δ₂ pr => by
      simpa only [List.map_append, List.map_cons] using
        V0ModPSigmaB1Proof.exchR (Δ₁ := Δ₁.map (sigmaB1ToModP p))
          (Δ₂ := Δ₂.map (sigmaB1ToModP p)) (sigmaB1ToModP p δ₁) (sigmaB1ToModP p δ₂)
          (by simpa only [List.map_append, List.map_cons] using v0SigmaB1_to_v0ModPSigmaB1 p pr)
  | _, _, _, .comp L Y i t θ htY hθY hi =>
      .comp L Y i t (toModP p θ) htY (by rw [toModP_hasStrVar]; exact hθY) hi
  | _, _, _, .exStrR Y F φ pr =>
      .exStrR Y (strDefToModP p F) (toModP p φ) (by
        have h := v0SigmaB1_to_v0ModPSigmaB1 p pr
        rw [List.map_cons] at h
        dsimp only [sigmaB1ToModP] at h
        rw [← toModP_substStr p Y F φ] at h
        exact h)
  | _, _, _, .cutSigmaB0 φ pr1 pr2 =>
      .cutSigmaB0 (toModP p φ) (v0SigmaB1_to_v0ModPSigmaB1 p pr1) (v0SigmaB1_to_v0ModPSigmaB1 p pr2)
  | _, _, _, .cutSigmaB1 Y t ψ htY hLY hΓY hΔY pr1 pr2 =>
      .cutSigmaB1 Y t (toModP p ψ) htY hLY
        (fun γ hγ => by
          obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
          rw [toModP_hasStrVar]; exact hΓY γ₀ hγ₀)
        (fun δ hδ => by
          obtain ⟨δ₀, hδ₀, rfl⟩ := List.mem_map.mp hδ
          rw [sigmaB1ToModP_hasStrVar]; exact hΔY δ₀ hδ₀)
        (v0SigmaB1_to_v0ModPSigmaB1 p pr1) (v0SigmaB1_to_v0ModPSigmaB1 p pr2)

/-- Tuple of `Σ^B_0[p]`-definable string witnesses matching each existential formula in `Δ`. -/
def ModPWitnessList {p : Nat} : List (SigmaB1ModPForm p) → Type
  | [] => PUnit
  | .s0 _ :: Δ => ModPWitnessList Δ
  | .bExStr _ t _ :: Δ => { F : SigmaB0ModPStrDef p // F.lenTerm = t } × ModPWitnessList Δ

/-- Semantic satisfaction of a witnessed `Σ^B_1[p]` succedent `Δ` under `(ρ, σ)` and `W`. -/
def satModPWitnessed {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word) :
    (Δ : List (SigmaB1ModPForm p)) → ModPWitnessList Δ → Prop
  | [], _ => False
  | .s0 φ :: Δ, W => satSigmaB0ModP ρ σ φ = true ∨ satModPWitnessed ρ σ Δ W
  | .bExStr Y _ φ :: Δ, (F, W) =>
      satSigmaB0ModP ρ (updateEnv σ Y (F.1.eval ρ σ)) φ = true ∨ satModPWitnessed ρ σ Δ W

private def defaultModPWitness (p : Nat) (t : NumTerm) :
    { F : SigmaB0ModPStrDef p // F.lenTerm = t } :=
  ⟨{ lenTerm := t, bitVar := 0, bitForm := .const false }, rfl⟩

private def ModPWitnessList.ite {p : Nat} (cond : SigmaB0ModPForm p) :
    (Δ : List (SigmaB1ModPForm p)) →
    ModPWitnessList Δ → ModPWitnessList Δ → ModPWitnessList Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, W₁, W₂ => ModPWitnessList.ite cond Δ W₁ W₂
  | .bExStr _ _ _ :: Δ, (F₁, W₁), (F₂, W₂) =>
      (⟨SigmaB0ModPStrDef.ite cond F₁.1 F₂.1, F₁.2⟩, ModPWitnessList.ite cond Δ W₁ W₂)

private theorem satModPWitnessed_ite {p : Nat} (cond : SigmaB0ModPForm p)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List (SigmaB1ModPForm p)) (W₁ W₂ : ModPWitnessList Δ),
      (satSigmaB0ModP ρ σ cond = true → satModPWitnessed ρ σ Δ W₁) →
      (satSigmaB0ModP ρ σ cond = false → satModPWitnessed ρ σ Δ W₂) →
      satModPWitnessed ρ σ Δ (ModPWitnessList.ite cond Δ W₁ W₂)
  | [], _, _, h1, h2 => by
      cases hc : satSigmaB0ModP ρ σ cond with | true => exact h1 hc | false => exact h2 hc
  | .s0 _ :: Δ, W₁, W₂, h1, h2 => by
      cases hc : satSigmaB0ModP ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satModPWitnessed_ite cond ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · exact Or.inl hφ
          · exact Or.inr (satModPWitnessed_ite cond ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))
  | .bExStr _ _ _ :: Δ, (F₁, W₁), (F₂, W₂), h1, h2 => by
      cases hc : satSigmaB0ModP ρ σ cond with
      | true =>
          rcases h1 hc with hφ | hr
          · left
            dsimp only [ModPWitnessList.ite]
            rw [SigmaB0ModPStrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
            simp only [↓reduceIte]; exact hφ
          · exact Or.inr (satModPWitnessed_ite cond ρ σ Δ W₁ W₂ (fun _ => hr)
              (fun hf => by rw [hc] at hf; cases hf))
      | false =>
          rcases h2 hc with hφ | hr
          · left
            dsimp only [ModPWitnessList.ite]
            rw [SigmaB0ModPStrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact hφ
          · exact Or.inr (satModPWitnessed_ite cond ρ σ Δ W₁ W₂
              (fun ht => by rw [hc] at ht; cases ht) (fun _ => hr))

private def ModPWitnessList.substStr {p : Nat} (Y : Nat) (G : SigmaB0ModPStrDef p) :
    (Δ : List (SigmaB1ModPForm p)) → (∀ δ ∈ Δ, δ.hasStrVar Y = false) →
    ModPWitnessList Δ → ModPWitnessList Δ
  | [], _, _ => PUnit.unit
  | .s0 _ :: Δ, hΔ, W =>
      ModPWitnessList.substStr Y G Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W
  | .bExStr Z t φ :: Δ, hΔ, (F, W) =>
      let h0 := hΔ (.bExStr Z t φ) List.mem_cons_self
      let htY : t.hasStrVar Y = false := by
        simp only [SigmaB1ModPForm.hasStrVar, Bool.or_eq_false_iff] at h0; exact h0.1.2
      (⟨F.1.substStr Y G, by
        dsimp only [SigmaB0ModPStrDef.substStr]
        rw [F.2, NumTerm.substStrLen_unused Y G.lenTerm t htY]⟩,
        ModPWitnessList.substStr Y G Δ (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W)

private theorem satModPWitnessed_substStr {p : Nat} (Y : Nat) (G : SigmaB0ModPStrDef p)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List (SigmaB1ModPForm p)) (hΔ : ∀ δ ∈ Δ, δ.hasStrVar Y = false) (W : ModPWitnessList Δ),
      satModPWitnessed ρ (updateEnv σ Y (G.eval ρ σ)) Δ W →
      satModPWitnessed ρ σ Δ (ModPWitnessList.substStr Y G Δ hΔ W)
  | [], _, _, h => h
  | .s0 φ :: Δ, hΔ, W, h => by
      rcases h with hφ | hr
      · left
        have h0 : φ.hasStrVar Y = false := hΔ (.s0 φ) List.mem_cons_self
        rwa [satSigmaB0ModP_updateStr_unused Y (G.eval ρ σ) σ φ ρ h0] at hφ
      · exact Or.inr (satModPWitnessed_substStr Y G ρ σ Δ
          (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W hr)
  | .bExStr Z t φ :: Δ, hΔ, (F, W), h => by
      rcases h with hφ | hr
      · left
        have h0 := hΔ (.bExStr Z t φ) List.mem_cons_self
        simp only [SigmaB1ModPForm.hasStrVar, Bool.or_eq_false_iff] at h0
        have hZY : Z ≠ Y := of_decide_eq_false h0.1.1
        have hφY : φ.hasStrVar Y = false := h0.2
        dsimp only [ModPWitnessList.substStr]
        rw [SigmaB0ModPStrDef.eval_substStr]
        have hcomm : updateEnv (updateEnv σ Y (G.eval ρ σ)) Z (F.1.eval ρ (updateEnv σ Y (G.eval ρ σ))) =
            updateEnv (updateEnv σ Z (F.1.eval ρ (updateEnv σ Y (G.eval ρ σ)))) Y (G.eval ρ σ) := by
          funext U
          by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same, updateEnv_ne _ _ hZY, updateEnv_same]
          · by_cases hUY : U = Y
            · subst hUY; rw [updateEnv_ne _ _ hUZ, updateEnv_same, updateEnv_same]
            · rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY,
                updateEnv_ne _ _ hUZ]
        rw [hcomm, satSigmaB0ModP_updateStr_unused Y (G.eval ρ σ) _ φ ρ hφY] at hφ
        exact hφ
      · exact Or.inr (satModPWitnessed_substStr Y G ρ σ Δ
          (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)) W hr)

private def ModPWitnessList.append {p : Nat} {Δ₂ : List (SigmaB1ModPForm p)} :
    (Δ₁ : List (SigmaB1ModPForm p)) →
    ModPWitnessList Δ₁ → ModPWitnessList Δ₂ → ModPWitnessList (Δ₁ ++ Δ₂)
  | [], _, W₂ => W₂
  | .s0 _ :: Δ₁, W₁, W₂ => ModPWitnessList.append Δ₁ W₁ W₂
  | .bExStr _ _ _ :: Δ₁, (F, W₁), W₂ => (F, ModPWitnessList.append Δ₁ W₁ W₂)

private def ModPWitnessList.split {p : Nat} {Δ₂ : List (SigmaB1ModPForm p)} :
    (Δ₁ : List (SigmaB1ModPForm p)) →
    ModPWitnessList (Δ₁ ++ Δ₂) → ModPWitnessList Δ₁ × ModPWitnessList Δ₂
  | [], W => (PUnit.unit, W)
  | .s0 _ :: Δ₁, W => ModPWitnessList.split Δ₁ W
  | .bExStr _ _ _ :: Δ₁, (F, W) =>
      let q := ModPWitnessList.split Δ₁ W
      ((F, q.1), q.2)

private theorem satModPWitnessed_split {p : Nat} (Δ₁ Δ₂ : List (SigmaB1ModPForm p))
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (W : ModPWitnessList (Δ₁ ++ Δ₂)),
      satModPWitnessed ρ σ (Δ₁ ++ Δ₂) W →
      satModPWitnessed ρ σ Δ₁ (ModPWitnessList.split Δ₁ W).1 ∨
        satModPWitnessed ρ σ Δ₂ (ModPWitnessList.split Δ₁ W).2 := by
  induction Δ₁ with
  | nil => intro _ h; exact Or.inr h
  | cons δ Δ₁ ih =>
      cases δ with
      | s0 _ =>
          intro W h
          rcases h with hφ | hr
          · exact Or.inl (Or.inl hφ)
          · rcases ih W hr with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
      | bExStr _ _ _ =>
          intro ⟨_, W⟩ h
          rcases h with hφ | hr
          · exact Or.inl (Or.inl hφ)
          · rcases ih W hr with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2

private theorem satModPWitnessed_append {p : Nat} (Δ₁ Δ₂ : List (SigmaB1ModPForm p))
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (W₁ : ModPWitnessList Δ₁) (W₂ : ModPWitnessList Δ₂),
      (satModPWitnessed ρ σ Δ₁ W₁ ∨ satModPWitnessed ρ σ Δ₂ W₂) →
      satModPWitnessed ρ σ (Δ₁ ++ Δ₂) (ModPWitnessList.append Δ₁ W₁ W₂) := by
  induction Δ₁ with
  | nil => intro _ _ h; rcases h with h1 | h2; exact False.elim h1; exact h2
  | cons δ Δ₁ ih =>
      cases δ with
      | s0 _ =>
          intro W₁ W₂ h
          rcases h with (hφ | h1) | h2
          · exact Or.inl hφ
          · exact Or.inr (ih W₁ W₂ (Or.inl h1))
          · exact Or.inr (ih W₁ W₂ (Or.inr h2))
      | bExStr _ _ _ =>
          intro ⟨_, W₁⟩ W₂ h
          rcases h with (hφ | h1) | h2
          · exact Or.inl hφ
          · exact Or.inr (ih W₁ W₂ (Or.inl h1))
          · exact Or.inr (ih W₁ W₂ (Or.inr h2))

private def ModPWitnessList.ofS0 {p : Nat} :
    (Δ : List (SigmaB0ModPForm p)) → ModPWitnessList (Δ.map .s0)
  | [] => PUnit.unit
  | _ :: Δ => ModPWitnessList.ofS0 Δ

private theorem satModPWitnessed_ofS0 {p : Nat} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List (SigmaB0ModPForm p)),
      (∃ δ ∈ Δ, satSigmaB0ModP ρ σ δ = true) →
      satModPWitnessed ρ σ (Δ.map .s0) (ModPWitnessList.ofS0 Δ)
  | [], ⟨_, h, _⟩ => by cases h
  | _ :: Δ, ⟨ψ, hψ, hψt⟩ => by
      rcases List.mem_cons.mp hψ with rfl | hr
      · exact Or.inl hψt
      · exact Or.inr (satModPWitnessed_ofS0 ρ σ Δ ⟨ψ, hr, hψt⟩)

private def V0ModPSigmaB1Proof.proofSize {p : Nat} :
    {L : List (Nat × NumTerm)} → {Γ : List (SigmaB0ModPForm p)} →
    {Δ : List (SigmaB1ModPForm p)} → V0ModPSigmaB1Proof p L Γ Δ → Nat
  | _, _, _, .ofV0ModP _ => 1
  | _, _, _, .comp _ _ _ _ _ _ _ _ => 1
  | _, _, _, .weakL _ q => q.proofSize + 1
  | _, _, _, .weakR _ q => q.proofSize + 1
  | _, _, _, .contrL _ q => q.proofSize + 1
  | _, _, _, .contrR _ q => q.proofSize + 1
  | _, _, _, .exchL _ _ q => q.proofSize + 1
  | _, _, _, .exchR _ _ q => q.proofSize + 1
  | _, _, _, .exStrR _ _ _ q => q.proofSize + 1
  | _, _, _, .cutSigmaB0 _ q₁ q₂ => q₁.proofSize + q₂.proofSize + 1
  | _, _, _, .cutSigmaB1 _ _ _ _ _ _ _ q₁ q₂ => q₁.proofSize + q₂.proofSize + 1

private theorem V0ModPSigmaB1Proof.proofSize_pos {p : Nat} {L Γ Δ}
    (π : V0ModPSigmaB1Proof p L Γ Δ) : 0 < π.proofSize := by
  cases π <;> exact Nat.succ_pos _

private theorem updateEnv_modP_len_eval {p : Nat} (Y : Nat) (F : SigmaB0ModPStrDef p)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (fun U => (updateEnv σ Y (F.eval ρ σ) U).length) =
      updateEnv (fun U => (σ U).length) Y (F.lenTerm.eval ρ σ) := by
  funext U; by_cases hU : U = Y
  · subst hU; rw [updateEnv_same, updateEnv_same, SigmaB0ModPStrDef.eval_length]
  · rw [updateEnv_ne _ _ hU, updateEnv_ne _ _ hU]

private def extractV0ModPWitnessAux {p : Nat} : (fuel : Nat) →
    {L : List (Nat × NumTerm)} → {Γ : List (SigmaB0ModPForm p)} →
    {Δ : List (SigmaB1ModPForm p)} → (π : V0ModPSigmaB1Proof p L Γ Δ) →
    π.proofSize ≤ fuel →
    { W : ModPWitnessList Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ q ∈ L, (σ q.1).length = q.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0ModP ρ σ γ = true) →
        satModPWitnessed ρ σ Δ W }
  | 0, _, _, _, π, h => False.elim (Nat.not_lt_of_ge h π.proofSize_pos)
  | _ + 1, _, _, _, .ofV0ModP π₀, _ =>
      ⟨ModPWitnessList.ofS0 _, fun ρ σ _ hΓ => satModPWitnessed_ofS0 ρ σ _ (v0ModP_sound π₀ ρ σ hΓ)⟩
  | fuel + 1, _, _, _, .weakL _ q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => r.2 ρ σ hL fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)⟩
  | fuel + 1, _, _, _, .weakR (.s0 _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => Or.inr (r.2 ρ σ hL hΓ)⟩
  | fuel + 1, _, _, _, .weakR (.bExStr _ t _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨(defaultModPWitness p t, r.1), fun ρ σ hL hΓ => Or.inr (r.2 ρ σ hL hΓ)⟩
  | fuel + 1, _, _, _, .contrL _ q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => r.2 ρ σ hL fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · exact hΓ γ List.mem_cons_self
        · exact hΓ γ h1⟩
  | fuel + 1, _, _, _, .contrR (.s0 _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => by
        rcases r.2 ρ σ hL hΓ with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inl h2
        · exact Or.inr h3⟩
  | fuel + 1, _, _, _, .contrR (.bExStr Y t φ) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let F₁ := r.1.1
      let F₂ := r.1.2.1
      let W := r.1.2.2
      let cond := φ.substStr Y F₁.1
      ⟨(⟨SigmaB0ModPStrDef.ite cond F₁.1 F₂.1, F₁.2⟩, W), fun ρ σ hL hΓ => by
        rcases r.2 ρ σ hL hΓ with h1 | h2 | h3
        · left
          have hc : satSigmaB0ModP ρ σ cond = true := by
            dsimp only [cond]; rw [satSigmaB0ModP_substStr]; exact h1
          rw [SigmaB0ModPStrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
          simp only [↓reduceIte]; exact h1
        · left
          cases hc : satSigmaB0ModP ρ σ cond with
          | true =>
              rw [SigmaB0ModPStrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
              dsimp only [cond] at hc; rw [satSigmaB0ModP_substStr] at hc
              simp only [↓reduceIte]; exact hc
          | false =>
              rw [SigmaB0ModPStrDef.eval_ite cond F₁.1 F₂.1 (F₁.2.trans F₂.2.symm), hc]
              simp only [Bool.false_eq_true, ↓reduceIte]; exact h2
        · exact Or.inr h3⟩
  | fuel + 1, _, _, _, .exchL _ _ q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨r.1, fun ρ σ hL hΓ => r.2 ρ σ hL fun γ hγ => hΓ γ (mem_exch_modP _ _ _ _ γ hγ)⟩
  | fuel + 1, _, _, _, @V0ModPSigmaB1Proof.exchR p _ _ Δ₁ Δ₂ (.s0 _) (.s0 _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let sp := ModPWitnessList.split Δ₁ r.1
      ⟨ModPWitnessList.append Δ₁ sp.1 sp.2, fun ρ σ hL hΓ => by
        apply satModPWitnessed_append Δ₁ _ ρ σ
        rcases satModPWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @V0ModPSigmaB1Proof.exchR p _ _ Δ₁ Δ₂ (.s0 _) (.bExStr _ _ _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let sp := ModPWitnessList.split Δ₁ r.1
      ⟨ModPWitnessList.append Δ₁ sp.1 sp.2, fun ρ σ hL hΓ => by
        apply satModPWitnessed_append Δ₁ _ ρ σ
        rcases satModPWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @V0ModPSigmaB1Proof.exchR p _ _ Δ₁ Δ₂ (.bExStr _ _ _) (.s0 _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let sp := ModPWitnessList.split Δ₁ r.1
      ⟨ModPWitnessList.append Δ₁ sp.1 sp.2, fun ρ σ hL hΓ => by
        apply satModPWitnessed_append Δ₁ _ ρ σ
        rcases satModPWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | fuel + 1, _, _, _, @V0ModPSigmaB1Proof.exchR p _ _ Δ₁ Δ₂ (.bExStr _ _ _) (.bExStr _ _ _) q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let sp := ModPWitnessList.split Δ₁ r.1
      ⟨ModPWitnessList.append Δ₁ sp.1 (sp.2.2.1, sp.2.1, sp.2.2.2), fun ρ σ hL hΓ => by
        apply satModPWitnessed_append Δ₁ _ ρ σ
        rcases satModPWitnessed_split Δ₁ _ ρ σ r.1 (r.2 ρ σ hL hΓ) with h1 | (hA | hB | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl hA))
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inr h2))⟩
  | _ + 1, _, _, _, .comp _ Y i t θ htY hθY _, _ =>
      let F : SigmaB0ModPStrDef p := { lenTerm := t, bitVar := i, bitForm := θ }
      ⟨(⟨F, rfl⟩, PUnit.unit), fun ρ σ _ _ => by
        left
        dsimp only [satSigmaB0ModP]
        have hL := updateEnv_modP_len_eval Y F ρ σ
        have ht_eq : t.eval ρ (updateEnv σ Y (F.eval ρ σ)) = t.eval ρ σ := by
          dsimp only [NumTerm.eval]; rw [hL, evalLen_updateStr_unused Y _ ρ _ t htY]
        rw [ht_eq, List.all_eq_true]
        intro k hk
        have hk_lt : k < t.eval ρ σ := List.mem_range.mp hk
        rw [satSigmaB0ModP_iff]
        have hmem : satSigmaB0ModP (p := p) (updateEnv ρ i k) (updateEnv σ Y (F.eval ρ σ)) (.mem (.var i) Y) =
            satSigmaB0ModP (updateEnv ρ i k) σ θ := by
          dsimp only [satSigmaB0ModP, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_same, SigmaB0ModPStrDef.eval_lookup]
          dsimp only [F]; rw [decide_eq_true hk_lt, Bool.true_and]
        have hθ_eq : satSigmaB0ModP (updateEnv ρ i k) (updateEnv σ Y (F.eval ρ σ)) θ =
            satSigmaB0ModP (updateEnv ρ i k) σ θ :=
          satSigmaB0ModP_updateStr_unused Y (F.eval ρ σ) σ θ (updateEnv ρ i k) hθY
        rw [hmem, hθ_eq]; cases satSigmaB0ModP (updateEnv ρ i k) σ θ <;> rfl⟩
  | fuel + 1, _, _, _, .exStrR Y F φ q₁, h =>
      let r := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨(⟨F, rfl⟩, r.1), fun ρ σ hL hΓ => by
        rcases r.2 ρ σ hL hΓ with h1 | h2
        · left; rwa [satSigmaB0ModP_substStr] at h1
        · exact Or.inr h2⟩
  | fuel + 1, _, _, Δ, .cutSigmaB0 φ q₁ q₂, h =>
      let r1 := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let r2 := extractV0ModPWitnessAux fuel q₂ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      ⟨ModPWitnessList.ite φ Δ r2.1 r1.1, fun ρ σ hL hΓ => by
        refine satModPWitnessed_ite φ ρ σ Δ r2.1 r1.1 (fun hφ => ?_) (fun hφ => ?_)
        · exact r2.2 ρ σ hL fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hr; exact hφ; exact hΓ γ hr
        · rcases r1.2 ρ σ hL hΓ with h1 | h2
          · rw [hφ] at h1; cases h1
          · exact h2⟩
  | fuel + 1, L, Γ, Δ, .cutSigmaB1 Y t ψ htY hLY hΓY hΔY q₁ q₂, h =>
      let r1 := extractV0ModPWitnessAux fuel q₁ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let r2 := extractV0ModPWitnessAux fuel q₂ (by dsimp only [V0ModPSigmaB1Proof.proofSize] at h; omega)
      let G := r1.1.1
      let W₁ := r1.1.2
      let W₂' := ModPWitnessList.substStr Y G.1 Δ hΔY r2.1
      let cond := ψ.substStr Y G.1
      ⟨ModPWitnessList.ite cond Δ W₂' W₁, fun ρ σ hL hΓ => by
        refine satModPWitnessed_ite cond ρ σ Δ W₂' W₁ (fun hc => ?_) (fun hc => ?_)
        · have hψ : satSigmaB0ModP ρ (updateEnv σ Y (G.1.eval ρ σ)) ψ = true := by
            dsimp only [cond] at hc; rwa [satSigmaB0ModP_substStr] at hc
          have hL' : ∀ q ∈ (Y, t) :: L,
              (updateEnv σ Y (G.1.eval ρ σ) q.1).length = q.2.eval ρ (updateEnv σ Y (G.1.eval ρ σ)) := by
            intro q hq
            have hLen := updateEnv_modP_len_eval Y G.1 ρ σ
            rcases List.mem_cons.mp hq with rfl | hrest
            · simp only [updateEnv_same, SigmaB0ModPStrDef.eval_length, G.2]
              dsimp only [NumTerm.eval]
              rw [hLen, evalLen_updateStr_unused Y _ ρ _ t htY]
            · obtain ⟨hne, hno⟩ := hLY q hrest
              rw [updateEnv_ne _ _ hne]
              dsimp only [NumTerm.eval]
              rw [hLen, evalLen_updateStr_unused Y _ ρ _ q.2 hno]
              exact hL q hrest
          have hΓ' : ∀ γ ∈ ψ :: Γ, satSigmaB0ModP ρ (updateEnv σ Y (G.1.eval ρ σ)) γ = true := by
            intro γ hγ
            rcases List.mem_cons.mp hγ with rfl | hrest
            · exact hψ
            · rw [satSigmaB0ModP_updateStr_unused Y (G.1.eval ρ σ) σ γ ρ (hΓY γ hrest)]
              exact hΓ γ hrest
          exact satModPWitnessed_substStr Y G.1 ρ σ Δ hΔY r2.1
            (r2.2 ρ (updateEnv σ Y (G.1.eval ρ σ)) hL' hΓ')
        · rcases r1.2 ρ σ hL hΓ with h1 | h2
          · dsimp only [cond] at hc; rw [satSigmaB0ModP_substStr] at hc
            dsimp only [G] at hc; rw [h1] at hc; cases hc
          · exact h2⟩

/-- **Cook–Nguyen `V⁰[p]` `Σ^B_1` Witness Extraction:** every `V0ModPSigmaB1Proof p L Γ Δ`
constructively yields a tuple of `Σ^B_0[p]`-definable string functions witnessing `Δ`. -/
def extractV0ModPWitness {p : Nat} {L : List (Nat × NumTerm)}
    {Γ : List (SigmaB0ModPForm p)} {Δ : List (SigmaB1ModPForm p)}
    (π : V0ModPSigmaB1Proof p L Γ Δ) :
    { W : ModPWitnessList Δ //
      ∀ (ρ : Nat → Nat) (σ : Nat → Word),
        (∀ q ∈ L, (σ q.1).length = q.2.eval ρ σ) →
        (∀ γ ∈ Γ, satSigmaB0ModP ρ σ γ = true) →
        satModPWitnessed ρ σ Δ W } :=
  extractV0ModPWitnessAux π.proofSize π (Nat.le_refl _)

/-! ## Section 2: Unbounded-Fan-In Constant-Depth `AC⁰[p]` Circuits & Translation (`Theorem 1`) -/

/-- Unbounded-fan-in constant-depth `AC⁰[p]` circuits over `n` Boolean inputs, with `var`,
`const`, `neg`, `bigOr`, `bigAnd`, and modular counting gates `modPGate (r : Fin p)`. -/
inductive AC0ModPCircuit (p n : Nat) where
  | var (i : Fin n)
  | const (b : Bool)
  | neg (c : AC0ModPCircuit p n)
  | bigOr (cs : List (AC0ModPCircuit p n))
  | bigAnd (cs : List (AC0ModPCircuit p n))
  | modPGate (r : Fin p) (cs : List (AC0ModPCircuit p n))
  deriving Repr

/-- Boolean evaluation of an `AC0ModPCircuit p n` on input `x : Fin n → Bool`. -/
def AC0ModPCircuit.eval {p n : Nat} (x : Fin n → Bool) : AC0ModPCircuit p n → Bool
  | .var i => x i
  | .const b => b
  | .neg c => !c.eval x
  | .bigOr cs => evalListAny x cs
  | .bigAnd cs => evalListAll x cs
  | .modPGate r cs => decide (evalListCount x cs % p = r.val)
where
  -- Helper computing the disjunction of a list of circuits.
  evalListAny (x : Fin n → Bool) : List (AC0ModPCircuit p n) → Bool
    | [] => false
    | c :: cs => c.eval x || evalListAny x cs
  -- Helper computing the conjunction of a list of circuits.
  evalListAll (x : Fin n → Bool) : List (AC0ModPCircuit p n) → Bool
    | [] => true
    | c :: cs => c.eval x && evalListAll x cs
  -- Helper counting how many circuits in a list evaluate to `true`.
  evalListCount (x : Fin n → Bool) : List (AC0ModPCircuit p n) → Nat
    | [] => 0
    | c :: cs => (if c.eval x then 1 else 0) + evalListCount x cs

/-- `evalListAny` equals `List.any`. -/
theorem AC0ModPCircuit.evalListAny_eq {p n : Nat} (x : Fin n → Bool) :
    ∀ cs : List (AC0ModPCircuit p n),
      AC0ModPCircuit.eval.evalListAny x cs = cs.any (fun c => c.eval x)
  | [] => rfl
  | c :: cs => by simp [AC0ModPCircuit.eval.evalListAny, evalListAny_eq x cs]

/-- `evalListAll` equals `List.all`. -/
theorem AC0ModPCircuit.evalListAll_eq {p n : Nat} (x : Fin n → Bool) :
    ∀ cs : List (AC0ModPCircuit p n),
      AC0ModPCircuit.eval.evalListAll x cs = cs.all (fun c => c.eval x)
  | [] => rfl
  | c :: cs => by simp [AC0ModPCircuit.eval.evalListAll, evalListAll_eq x cs]

/-- `evalListCount` equals `List.countP`. -/
theorem AC0ModPCircuit.evalListCount_eq {p n : Nat} (x : Fin n → Bool) :
    ∀ cs : List (AC0ModPCircuit p n),
      AC0ModPCircuit.eval.evalListCount x cs = cs.countP (fun c => c.eval x)
  | [] => rfl
  | c :: cs => by
      simp only [AC0ModPCircuit.eval.evalListCount, evalListCount_eq x cs, List.countP_cons]
      cases c.eval x <;> omega

/-- Gate depth of an `AC0ModPCircuit p n` (leaves and negations add `0`; unbounded-fan-in gates
`bigOr`, `bigAnd`, `modPGate` add `1`). -/
def AC0ModPCircuit.depth {p n : Nat} : AC0ModPCircuit p n → Nat
  | .var _ | .const _ => 0
  | .neg c => c.depth
  | .bigOr cs | .bigAnd cs | .modPGate _ cs => 1 + listMaxDepth cs
where
  -- Maximum depth over a list of child circuits.
  listMaxDepth : List (AC0ModPCircuit p n) → Nat
    | [] => 0
    | c :: cs => max c.depth (listMaxDepth cs)

/-- Every element of `cs` has depth `≤ listMaxDepth cs`. -/
theorem AC0ModPCircuit.depth_le_listMaxDepth {p n : Nat} :
    ∀ {cs : List (AC0ModPCircuit p n)} {c : AC0ModPCircuit p n},
      c ∈ cs → c.depth ≤ AC0ModPCircuit.depth.listMaxDepth cs
  | [], _, h => by cases h
  | a :: as, c, h => by
      dsimp only [AC0ModPCircuit.depth.listMaxDepth]
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (depth_le_listMaxDepth hr) (Nat.le_max_right _ _)

/-- If every element of `cs` has depth `≤ d`, then `listMaxDepth cs ≤ d`. -/
theorem AC0ModPCircuit.listMaxDepth_le {p n : Nat} (d : Nat) :
    ∀ cs : List (AC0ModPCircuit p n),
      (∀ c ∈ cs, c.depth ≤ d) → AC0ModPCircuit.depth.listMaxDepth cs ≤ d
  | [], _ => Nat.zero_le d
  | a :: as, h => by
      dsimp only [AC0ModPCircuit.depth.listMaxDepth]
      exact Nat.max_le.mpr ⟨h a List.mem_cons_self,
        listMaxDepth_le d as fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

/-- Total gate/node size of an `AC0ModPCircuit p n`. -/
def AC0ModPCircuit.size {p n : Nat} : AC0ModPCircuit p n → Nat
  | .var _ | .const _ => 1
  | .neg c => 1 + c.size
  | .bigOr cs | .bigAnd cs | .modPGate _ cs => 1 + listSumSize cs
where
  -- Sum of sizes over a list of child circuits.
  listSumSize : List (AC0ModPCircuit p n) → Nat
    | [] => 0
    | c :: cs => c.size + listSumSize cs

/-- Every `AC0ModPCircuit p n` has size at least `1`. -/
theorem AC0ModPCircuit.size_pos {p n : Nat} : ∀ c : AC0ModPCircuit p n, 1 ≤ c.size
  | .var _ | .const _ => Nat.le_refl 1
  | .neg _ | .bigOr _ | .bigAnd _ | .modPGate _ _ => by dsimp only [AC0ModPCircuit.size]; omega

/-- Upper bound on `listSumSize` when every child circuit has size `≤ M`. -/
theorem AC0ModPCircuit.listSumSize_le {p n : Nat} (M : Nat) :
    ∀ cs : List (AC0ModPCircuit p n),
      (∀ c ∈ cs, c.size ≤ M) → AC0ModPCircuit.size.listSumSize cs ≤ cs.length * M
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      dsimp only [AC0ModPCircuit.size.listSumSize, List.length_cons]
      have ha := h a List.mem_cons_self
      have has := listSumSize_le M as fun c hc => h c (List.mem_cons_of_mem _ hc)
      rw [Nat.succ_mul]
      omega

/-- Convert a Boolean `Word` of length `n` into a function `Fin n → Bool`. -/
def wordToFin {n : Nat} (w : Word) (hw : w.length = n) : Fin n → Bool :=
  fun i => w[i.val]'(hw.symm ▸ i.isLt)

/-- Lookup in `w` at index `k` agrees with `wordToFin w hw` when `k < n`. -/
theorem lookup_eq_wordToFin {n : Nat} (w : Word) (hw : w.length = n) (k : Nat) :
    OracleCircuit.lookup w k =
      if h : k < n then wordToFin w hw ⟨k, h⟩ else false := by
  dsimp only [OracleCircuit.lookup, wordToFin]
  by_cases hk : k < n
  · have hkw : k < w.length := hw.symm ▸ hk
    simp only [hk, ↓reduceDIte, List.getElem?_eq_getElem hkw, Option.getD_some]
  · have hge : w.length ≤ k := by omega
    simp only [hk, ↓reduceDIte, List.getElem?_eq_none hge, Option.getD_none]

/-- Paris–Wilkie–Cook–Nguyen translation compiling any `φ : SigmaB0ModPForm p` (for `0 < p`) and
input length `n` into an `AC0ModPCircuit p n`. -/
def pwTranslateModP {p : Nat} (hp : 0 < p) (n : Nat) (ρ : Nat → Nat) :
    SigmaB0ModPForm p → AC0ModPCircuit p n
  | .eq t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) = t₂.evalLen ρ (singleLen n)))
  | .le t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) ≤ t₂.evalLen ρ (singleLen n)))
  | .lt t₁ t₂ => .const (decide (t₁.evalLen ρ (singleLen n) < t₂.evalLen ρ (singleLen n)))
  | .mem t X =>
      if X = 0 then
        let idx := t.evalLen ρ (singleLen n)
        if h : idx < n then .var ⟨idx, h⟩ else .const false
      else .const false
  | .const b => .const b
  | .neg φ => .neg (pwTranslateModP hp n ρ φ)
  | .and φ ψ => .bigAnd [pwTranslateModP hp n ρ φ, pwTranslateModP hp n ρ ψ]
  | .or φ ψ => .bigOr [pwTranslateModP hp n ρ φ, pwTranslateModP hp n ρ ψ]
  | .bAll x bound φ =>
      .bigAnd ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateModP hp n (updateEnv ρ x i) φ)
  | .bEx x bound φ =>
      .bigOr ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateModP hp n (updateEnv ρ x i) φ)
  | .modP_zero x bound φ =>
      .modPGate ⟨0, hp⟩ ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateModP hp n (updateEnv ρ x i) φ)

/-- Exact semantic agreement between `pwTranslateModP` and `satSigmaB0ModP` on all `n`-bit words. -/
theorem eval_pwTranslateModP {p : Nat} (hp : 0 < p) (n : Nat) (w : Word) (hw : w.length = n) :
    ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat),
      (pwTranslateModP hp n ρ φ).eval (wordToFin w hw) = satSigmaB0ModP ρ (singleStr w) φ
  | .eq t₁ t₂, ρ | .le t₁ t₂, ρ | .lt t₁ t₂, ρ => by
      have hL : (fun X => (singleStr w X).length) = singleLen n := by
        funext X; by_cases hX : X = 0 <;> simp [singleStr, singleLen, hX, hw]
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP, NumTerm.eval]
      simp only [hL]
  | .mem t X, ρ => by
      have hL : (fun U => (singleStr w U).length) = singleLen n := by
        funext U; by_cases hU : U = 0 <;> simp [singleStr, singleLen, hU, hw]
      dsimp only [pwTranslateModP, satSigmaB0ModP, NumTerm.eval]
      rw [hL]
      by_cases hX : X = 0
      · subst hX
        simp only [↓reduceIte, singleStr]
        rw [lookup_eq_wordToFin w hw]
        split_ifs <;> rfl
      · simp only [hX, ↓reduceIte, singleStr, AC0ModPCircuit.eval, OracleCircuit.lookup]
        rfl
  | .const _, _ => rfl
  | .neg φ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP]
      rw [eval_pwTranslateModP hp n w hw φ ρ]
  | .and φ ψ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP]
      rw [AC0ModPCircuit.evalListAll_eq]
      simp [eval_pwTranslateModP hp n w hw φ ρ, eval_pwTranslateModP hp n w hw ψ ρ]
  | .or φ ψ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP]
      rw [AC0ModPCircuit.evalListAny_eq]
      simp [eval_pwTranslateModP hp n w hw φ ρ, eval_pwTranslateModP hp n w hw ψ ρ]
  | .bAll x bound φ, ρ => by
      have hL : (fun U => (singleStr w U).length) = singleLen n := by
        funext U; by_cases hU : U = 0 <;> simp [singleStr, singleLen, hU, hw]
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP, NumTerm.eval]
      rw [AC0ModPCircuit.evalListAll_eq, List.all_map, hL]
      congr 1; funext i; exact eval_pwTranslateModP hp n w hw φ (updateEnv ρ x i)
  | .bEx x bound φ, ρ => by
      have hL : (fun U => (singleStr w U).length) = singleLen n := by
        funext U; by_cases hU : U = 0 <;> simp [singleStr, singleLen, hU, hw]
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP, NumTerm.eval]
      rw [AC0ModPCircuit.evalListAny_eq, List.any_map, hL]
      congr 1; funext i; exact eval_pwTranslateModP hp n w hw φ (updateEnv ρ x i)
  | .modP_zero x bound φ, ρ => by
      have hL : (fun U => (singleStr w U).length) = singleLen n := by
        funext U; by_cases hU : U = 0 <;> simp [singleStr, singleLen, hU, hw]
      dsimp only [pwTranslateModP, AC0ModPCircuit.eval, satSigmaB0ModP, NumTerm.eval]
      have hf : (fun i => (pwTranslateModP hp n (updateEnv ρ x i) φ).eval (wordToFin w hw)) =
          (fun i => satSigmaB0ModP (updateEnv ρ x i) (singleStr w) φ) := by
        funext i; exact eval_pwTranslateModP hp n w hw φ (updateEnv ρ x i)
      simp only [AC0ModPCircuit.evalListCount_eq, List.countP_map, hL, Function.comp_def, hf]

/-- Constant depth bound for `pwTranslateModP`: depth is always `≤ φ.qdepth`. -/
theorem pwTranslateModP_depth_le {p : Nat} (hp : 0 < p) (n : Nat) :
    ∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat), (pwTranslateModP hp n ρ φ).depth ≤ φ.qdepth
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => Nat.le_refl 0
  | .mem t X, ρ => by
      dsimp only [pwTranslateModP, SigmaB0ModPForm.qdepth]
      split_ifs <;> exact Nat.le_refl 0
  | .neg φ, ρ => pwTranslateModP_depth_le hp n φ ρ
  | .and φ ψ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth,
        SigmaB0ModPForm.qdepth]
      have h1 := pwTranslateModP_depth_le hp n φ ρ
      have h2 := pwTranslateModP_depth_le hp n ψ ρ
      omega
  | .or φ ψ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth,
        SigmaB0ModPForm.qdepth]
      have h1 := pwTranslateModP_depth_le hp n φ ρ
      have h2 := pwTranslateModP_depth_le hp n ψ ρ
      omega
  | .bAll x b φ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.depth, SigmaB0ModPForm.qdepth]
      refine Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth _ fun c hc => ?_) 1
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact pwTranslateModP_depth_le hp n φ (updateEnv ρ x i)
  | .bEx x b φ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.depth, SigmaB0ModPForm.qdepth]
      refine Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth _ fun c hc => ?_) 1
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact pwTranslateModP_depth_le hp n φ (updateEnv ρ x i)
  | .modP_zero x b φ, ρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.depth, SigmaB0ModPForm.qdepth]
      refine Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth _ fun c hc => ?_) 1
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      exact pwTranslateModP_depth_le hp n φ (updateEnv ρ x i)

private theorem pwTranslateModP_quant_size_le {p : Nat} (hp : 0 < p) (n x : Nat) (bound : NumTerm)
    (φ : SigmaB0ModPForm p) (B : Nat) (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hrec : ∀ (B' : Nat), n + 2 ≤ B' → ∀ (ρ' : Nat → Nat), (∀ y, ρ' y ≤ B') →
      (pwTranslateModP hp n ρ' φ).size ≤ B' ^ φ.sizeExp) :
    1 + AC0ModPCircuit.size.listSumSize
      ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateModP hp n (updateEnv ρ x i) φ) ≤
      B ^ (bound.polyExp * (φ.sizeExp + 1) + 1) := by
  have hB2 : 2 ≤ B := by omega
  have hL : ∀ X, singleLen n X ≤ B := fun X => by dsimp only [singleLen]; split_ifs <;> omega
  have hbd : bound.evalLen ρ (singleLen n) ≤ B ^ bound.polyExp :=
    NumTerm.evalLen_le_pow B hB2 ρ (singleLen n) hρ hL bound
  let B' := B ^ bound.polyExp
  have hB' : n + 2 ≤ B' :=
    Nat.le_trans hB (Nat.le_self_pow (Nat.ne_of_gt bound.polyExp_pos) B)
  have hchild : ∀ c ∈ ((List.range (bound.evalLen ρ (singleLen n))).map fun i =>
        pwTranslateModP hp n (updateEnv ρ x i) φ),
      c.size ≤ B' ^ φ.sizeExp := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hilt : i < bound.evalLen ρ (singleLen n) := List.mem_range.mp hi
    refine hrec B' hB' (updateEnv ρ x i) fun y => ?_
    by_cases hy : y = x
    · subst hy; simp only [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hilt) hbd
    · rw [updateEnv_ne _ _ hy]
      exact Nat.le_trans (hρ y) (Nat.le_self_pow (Nat.ne_of_gt bound.polyExp_pos) B)
  have hsum := AC0ModPCircuit.listSumSize_le (B' ^ φ.sizeExp) _ hchild
  rw [List.length_map, List.length_range] at hsum
  have hprod : bound.evalLen ρ (singleLen n) * B' ^ φ.sizeExp ≤ B ^ (bound.polyExp * (φ.sizeExp + 1)) := by
    calc bound.evalLen ρ (singleLen n) * B' ^ φ.sizeExp
          ≤ B' * B' ^ φ.sizeExp := Nat.mul_le_mul_right _ hbd
      _ = B' ^ (φ.sizeExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = B ^ (bound.polyExp * (φ.sizeExp + 1)) := by dsimp only [B']; rw [← Nat.pow_mul]
  have hpos : 1 ≤ B ^ (bound.polyExp * (φ.sizeExp + 1)) := Nat.pow_pos (by omega)
  calc 1 + AC0ModPCircuit.size.listSumSize _
        ≤ 2 * B ^ (bound.polyExp * (φ.sizeExp + 1)) := by omega
    _ ≤ B * B ^ (bound.polyExp * (φ.sizeExp + 1)) := Nat.mul_le_mul_right _ hB2
    _ = B ^ (bound.polyExp * (φ.sizeExp + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Polynomial size bound for `pwTranslateModP`: if `n + 2 ≤ B` and `∀ y, ρ y ≤ B`, then
`(pwTranslateModP hp n ρ φ).size ≤ B ^ φ.sizeExp`. -/
theorem pwTranslateModP_size_le_pow {p : Nat} (hp : 0 < p) (n : Nat) :
    ∀ (φ : SigmaB0ModPForm p) (B : Nat) (_hB : n + 2 ≤ B) (ρ : Nat → Nat) (_hρ : ∀ y, ρ y ≤ B),
      (pwTranslateModP hp n ρ φ).size ≤ B ^ φ.sizeExp
  | .eq _ _, B, hB, _, _ | .le _ _, B, hB, _, _ | .lt _ _, B, hB, _, _ | .const _, B, hB, _, _ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.size, SigmaB0ModPForm.sizeExp]
      rw [Nat.pow_one]; omega
  | .mem _ _, B, hB, _, _ => by
      dsimp only [pwTranslateModP, SigmaB0ModPForm.sizeExp]
      rw [Nat.pow_one]; split_ifs <;> dsimp only [AC0ModPCircuit.size] <;> omega
  | .neg φ, B, hB, ρ, hρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.size, SigmaB0ModPForm.sizeExp]
      have h1 := pwTranslateModP_size_le_pow hp n φ B hB ρ hρ
      have hpos : 1 ≤ B ^ φ.sizeExp := Nat.pow_pos (by omega)
      have hB2 : 2 ≤ B := by omega
      calc 1 + (pwTranslateModP hp n ρ φ).size
            ≤ 2 * B ^ φ.sizeExp := by omega
        _ ≤ B * B ^ φ.sizeExp := Nat.mul_le_mul_right _ hB2
        _ = B ^ (φ.sizeExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .and φ ψ, B, hB, ρ, hρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize,
        SigmaB0ModPForm.sizeExp]
      have h1 := pwTranslateModP_size_le_pow hp n φ B hB ρ hρ
      have h2 := pwTranslateModP_size_le_pow hp n ψ B hB ρ hρ
      let m := max φ.sizeExp ψ.sizeExp
      have hBpos : 0 < B := by omega
      have hm1 : B ^ φ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right hBpos (Nat.le_max_left _ _)
      have hm2 : B ^ ψ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right hBpos (Nat.le_max_right _ _)
      have hpos : 1 ≤ B ^ m := Nat.pow_pos hBpos
      calc 1 + ((pwTranslateModP hp n ρ φ).size + ((pwTranslateModP hp n ρ ψ).size + 0))
            ≤ 4 * B ^ m := by omega
        _ ≤ B * (B * B ^ m) := by
            have : 4 ≤ B * B := by nlinarith
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (B ^ m) this
        _ = B ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  | .or φ ψ, B, hB, ρ, hρ => by
      dsimp only [pwTranslateModP, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize,
        SigmaB0ModPForm.sizeExp]
      have h1 := pwTranslateModP_size_le_pow hp n φ B hB ρ hρ
      have h2 := pwTranslateModP_size_le_pow hp n ψ B hB ρ hρ
      let m := max φ.sizeExp ψ.sizeExp
      have hBpos : 0 < B := by omega
      have hm1 : B ^ φ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right hBpos (Nat.le_max_left _ _)
      have hm2 : B ^ ψ.sizeExp ≤ B ^ m := Nat.pow_le_pow_right hBpos (Nat.le_max_right _ _)
      have hpos : 1 ≤ B ^ m := Nat.pow_pos hBpos
      calc 1 + ((pwTranslateModP hp n ρ φ).size + ((pwTranslateModP hp n ρ ψ).size + 0))
            ≤ 4 * B ^ m := by omega
        _ ≤ B * (B * B ^ m) := by
            have : 4 ≤ B * B := by nlinarith
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (B ^ m) this
        _ = B ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; ring
  | .bAll x bound φ, B, hB, ρ, hρ =>
      pwTranslateModP_quant_size_le hp n x bound φ B hB ρ hρ (pwTranslateModP_size_le_pow hp n φ)
  | .bEx x bound φ, B, hB, ρ, hρ =>
      pwTranslateModP_quant_size_le hp n x bound φ B hB ρ hρ (pwTranslateModP_size_le_pow hp n φ)
  | .modP_zero x bound φ, B, hB, ρ, hρ =>
      pwTranslateModP_quant_size_le hp n x bound φ B hB ρ hρ (pwTranslateModP_size_le_pow hp n φ)

/-- **Theorem 1a (`Σ^B_0[p] → AC⁰[p]` Translation):** every `φ : SigmaB0ModPForm p` (`0 < p`)
compiles to a uniform constant-depth (`≤ φ.qdepth`), polynomial-size (`≤ (n + 2) ^ φ.sizeExp`)
family of `AC0ModPCircuit p n` circuits agreeing with `satSigmaB0ModP` on all `n`-bit inputs. -/
theorem v0ModP_sigmaB0_to_ac0ModP {p : Nat} (hp : 0 < p) (φ : SigmaB0ModPForm p) :
    ∃ d k : Nat, ∀ n : Nat,
      let C := pwTranslateModP hp n (fun _ => 0) φ
      C.depth ≤ d ∧ C.size ≤ (n + 2) ^ k ∧
      ∀ (w : Word) (hw : w.length = n),
        C.eval (wordToFin w hw) = satSigmaB0ModP (fun _ => 0) (singleStr w) φ :=
  ⟨φ.qdepth, φ.sizeExp, fun n =>
    ⟨pwTranslateModP_depth_le hp n φ _,
     pwTranslateModP_size_le_pow hp n φ (n + 2) (Nat.le_refl _) _ (fun _ => Nat.zero_le _),
     fun w hw => eval_pwTranslateModP hp n w hw φ _⟩⟩

/-- **Theorem 1b (Cook–Nguyen `V⁰[p]` `Σ^B_1` Witnessing in `AC⁰[p]`):** every `V⁰[p]`-provable
`∀X₀, ∃Y` (of length `t`), `φ(X₀, Y)` with `φ ∈ Σ^B_0[p]` is witnessed by a `Σ^B_0[p]`-definable
string function `F` whose `i`-th bit (for any `i < t(|X₀|)`) is computed by a uniform constant-depth,
polynomial-size `AC0ModPCircuit p n`. -/
theorem v0ModP_sigmaB1_witnessing_in_ac0ModP {p : Nat} (hp : 0 < p) (t : NumTerm)
    (φ : SigmaB0ModPForm p) (π : V0ModPSigmaB1Proof p [] [] [.bExStr 1 t φ]) :
    ∃ F : SigmaB0ModPStrDef p,
      F.lenTerm = t ∧
      (∀ w : Word,
        satSigmaB0ModP (fun _ => 0) (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w))) φ = true) ∧
      ∃ d k : Nat, ∀ (n i : Nat), i < t.evalLen (fun _ => 0) (singleLen n) →
        let C := pwTranslateModP hp n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm
        C.depth ≤ d ∧
        C.size ≤ (n + 2) ^ k ∧
        ∀ (w : Word) (hw : w.length = n),
          C.eval (wordToFin w hw) = OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) i := by
  let r := extractV0ModPWitness π
  let F := r.1.1.1
  have hFlen : F.lenTerm = t := r.1.1.2
  refine ⟨F, hFlen, fun w => ?_, F.bitForm.qdepth, t.polyExp * F.bitForm.sizeExp, fun n i hi => ?_⟩
  · rcases r.2 (fun _ => 0) (singleStr w) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
    · exact h1
    · exact False.elim h2
  · have hB2 : 2 ≤ n + 2 := by omega
    have hL : ∀ X, singleLen n X ≤ n + 2 := fun X => by dsimp only [singleLen]; split_ifs <;> omega
    have ht_bd : t.evalLen (fun _ => 0) (singleLen n) ≤ (n + 2) ^ t.polyExp :=
      NumTerm.evalLen_le_pow (n + 2) hB2 (fun _ => 0) (singleLen n) (fun _ => Nat.zero_le _) hL t
    let B := (n + 2) ^ t.polyExp
    have hB : n + 2 ≤ B := Nat.le_self_pow (Nat.ne_of_gt t.polyExp_pos) (n + 2)
    refine ⟨pwTranslateModP_depth_le hp n F.bitForm _, ?_, fun w hw => ?_⟩
    · have hsz := pwTranslateModP_size_le_pow hp n F.bitForm B hB
        (updateEnv (fun _ => 0) F.bitVar i) (fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; simp only [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hi) ht_bd
          · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _)
      dsimp only [B] at hsz
      rwa [← Nat.pow_mul] at hsz
    · rw [eval_pwTranslateModP hp n w hw, SigmaB0ModPStrDef.eval_lookup]
      have hlen : F.lenTerm.eval (fun _ => 0) (singleStr w) = t.evalLen (fun _ => 0) (singleLen n) := by
        rw [hFlen]; dsimp only [NumTerm.eval]
        congr 1; funext X; by_cases hX : X = 0 <;> simp [singleStr, singleLen, hX, hw]
      rw [hlen, decide_eq_true hi, Bool.true_and]

/-! ## Section 3: Multilinear Polynomials & Razborov–Smolensky Approximation Over `ZMod p` -/

/-- Multilinear polynomial in `n` variables over a commutative ring `R`, represented by its
coefficient map `Finset (Fin n) → R` assigning each square-free monomial `∏ i ∈ S, x_i` its
coefficient. -/
abbrev MultilinearPoly (R : Type*) (n : Nat) := Finset (Fin n) → R

namespace MultilinearPoly

/-- Embed a Boolean `b : Bool` as `0` or `1` in any ring `R`. -/
def boolToRing {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Embed a Boolean vector `x : Fin n → Bool` into `Fin n → R`. -/
def boolVecToRing {R : Type*} [Zero R] [One R] {n : Nat} (x : Fin n → Bool) : Fin n → R :=
  fun i => boolToRing (x i)

/-- Evaluate a multilinear polynomial `P : MultilinearPoly R n` at `x : Fin n → R`. -/
def eval {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n) (x : Fin n → R) : R :=
  ∑ S : Finset (Fin n), P S * ∏ i ∈ S, x i

/-- Predicate asserting that `P` has total degree at most `D` (all monomials of cardinality `> D`
have coefficient `0`). -/
def degLe {R : Type*} [Zero R] {n : Nat} (P : MultilinearPoly R n) (D : Nat) : Prop :=
  ∀ S : Finset (Fin n), D < S.card → P S = 0

/-- Monotonicity of `degLe` in the degree bound. -/
theorem degLe_mono {R : Type*} [Zero R] {n D₁ D₂ : Nat} {P : MultilinearPoly R n}
    (h : P.degLe D₁) (hle : D₁ ≤ D₂) : P.degLe D₂ :=
  fun S hS => h S (Nat.lt_of_le_of_lt hle hS)

/-- Constant multilinear polynomial `c`. -/
def const {R : Type*} [Zero R] {n : Nat} (c : R) : MultilinearPoly R n :=
  fun S => if S = ∅ then c else 0

/-- Single-variable multilinear polynomial `x_i`. -/
def var {R : Type*} [Zero R] [One R] {n : Nat} (i : Fin n) : MultilinearPoly R n :=
  fun S => if S = {i} then 1 else 0

/-- Pointwise addition of multilinear polynomials. -/
def add {R : Type*} [Add R] {n : Nat} (P Q : MultilinearPoly R n) : MultilinearPoly R n :=
  fun S => P S + Q S

/-- Pointwise scalar multiplication of a multilinear polynomial by `a : R`. -/
def smul {R : Type*} [Mul R] {n : Nat} (a : R) (P : MultilinearPoly R n) : MultilinearPoly R n :=
  fun S => a * P S

/-- Pointwise subtraction `P - Q`. -/
def sub {R : Type*} [Sub R] {n : Nat} (P Q : MultilinearPoly R n) : MultilinearPoly R n :=
  fun S => P S - Q S

/-- Boolean-domain negation `1 - P`. -/
def compl {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n) : MultilinearPoly R n :=
  sub (const 1) P

/-- Multilinear multiplication modulo the Boolean relations `x_i^2 = x_i`, computing the product of
two multilinear polynomials on all idempotent vectors `x` (`∀ i, x i * x i = x i`). -/
def mul01 {R : Type*} [CommRing R] {n : Nat} (P Q : MultilinearPoly R n) : MultilinearPoly R n :=
  fun S => ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = S then P A * Q B else 0

/-- Iterated Boolean-domain power `P^k` via `mul01`. -/
def pow01 {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n) : Nat → MultilinearPoly R n
  | 0 => const 1
  | k + 1 => mul01 P (pow01 P k)

/-- Sum of a finite indexed family of multilinear polynomials. -/
def sumFin {R : Type*} [CommRing R] {n : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → MultilinearPoly R n) : MultilinearPoly R n :=
  fun S => ∑ i ∈ s, f i S

/-- Product of a list of multilinear polynomials via `mul01`. -/
def prod01List {R : Type*} [CommRing R] {n : Nat} :
    List (MultilinearPoly R n) → MultilinearPoly R n
  | [] => const 1
  | P :: Ps => mul01 P (prod01List Ps)

/-- Pushforward of a multilinear polynomial along a ring homomorphism `f : R →+* S`. -/
def mapRingHom {R S : Type*} [CommRing R] [CommRing S] {n : Nat}
    (f : R →+* S) (P : MultilinearPoly R n) : MultilinearPoly S n :=
  fun T => f (P T)

/-- Evaluation of `const c`. -/
@[simp] theorem eval_const {R : Type*} [CommRing R] {n : Nat} (c : R) (x : Fin n → R) :
    eval (const c) x = c := by
  simp [eval, const]

/-- `const c` has degree `≤ 0`. -/
theorem degLe_const {R : Type*} [Zero R] {n : Nat} (c : R) : (const (n := n) c).degLe 0 := by
  intro S hS
  have hne : S ≠ ∅ := by intro h; subst h; simp at hS
  simp [const, hne]

/-- Evaluation of `var i`. -/
@[simp] theorem eval_var {R : Type*} [CommRing R] {n : Nat} (i : Fin n) (x : Fin n → R) :
    eval (var i) x = x i := by
  simp [eval, var]

/-- `var i` has degree `≤ 1`. -/
theorem degLe_var {R : Type*} [Zero R] [One R] {n : Nat} (i : Fin n) :
    (var (R := R) i).degLe 1 := by
  intro S hS
  have hne : S ≠ {i} := by intro h; subst h; simp at hS
  simp [var, hne]

/-- Evaluation of `add P Q`. -/
@[simp] theorem eval_add {R : Type*} [CommRing R] {n : Nat} (P Q : MultilinearPoly R n)
    (x : Fin n → R) :
    eval (add P Q) x = eval P x + eval Q x := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]

/-- Degree bound for `add P Q`. -/
theorem degLe_add {R : Type*} [AddCommMonoid R] {n D₁ D₂ : Nat} {P Q : MultilinearPoly R n}
    (hP : P.degLe D₁) (hQ : Q.degLe D₂) : (add P Q).degLe (max D₁ D₂) := by
  intro S hS
  dsimp only [add]
  rw [hP S (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hS),
    hQ S (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hS), add_zero]

/-- Evaluation of `smul a P`. -/
@[simp] theorem eval_smul {R : Type*} [CommRing R] {n : Nat} (a : R) (P : MultilinearPoly R n)
    (x : Fin n → R) :
    eval (smul a P) x = a * eval P x := by
  simp only [eval, smul, mul_assoc, Finset.mul_sum]

/-- Degree bound for `smul a P`. -/
theorem degLe_smul {R : Type*} [CommRing R] {n D : Nat} (a : R) {P : MultilinearPoly R n}
    (hP : P.degLe D) : (smul a P).degLe D := by
  intro S hS; dsimp only [smul]; rw [hP S hS, mul_zero]

/-- Evaluation of `sub P Q`. -/
@[simp] theorem eval_sub {R : Type*} [CommRing R] {n : Nat} (P Q : MultilinearPoly R n)
    (x : Fin n → R) :
    eval (sub P Q) x = eval P x - eval Q x := by
  simp only [eval, sub, sub_mul, Finset.sum_sub_distrib]

/-- Degree bound for `sub P Q`. -/
theorem degLe_sub {R : Type*} [CommRing R] {n D₁ D₂ : Nat} {P Q : MultilinearPoly R n}
    (hP : P.degLe D₁) (hQ : Q.degLe D₂) : (sub P Q).degLe (max D₁ D₂) := by
  intro S hS
  dsimp only [sub]
  rw [hP S (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hS),
    hQ S (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hS), sub_zero]

/-- Evaluation of `compl P = 1 - P`. -/
@[simp] theorem eval_compl {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n)
    (x : Fin n → R) :
    eval (compl P) x = 1 - eval P x := by
  simp [compl]

/-- Degree bound for `compl P`. -/
theorem degLe_compl {R : Type*} [CommRing R] {n D : Nat} {P : MultilinearPoly R n}
    (hP : P.degLe D) : (compl P).degLe D := by
  dsimp only [compl]
  simpa using degLe_sub (degLe_const (n := n) (1 : R)) hP

/-- Evaluation of `sumFin s f`. -/
@[simp] theorem eval_sumFin {R : Type*} [CommRing R] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MultilinearPoly R n) (x : Fin n → R) :
    eval (sumFin s f) x = ∑ i ∈ s, eval (f i) x := by
  simp only [eval, sumFin, Finset.sum_mul]
  exact Finset.sum_comm

/-- Degree bound for `sumFin s f`. -/
theorem degLe_sumFin {R : Type*} [CommRing R] {n D : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MultilinearPoly R n) (hf : ∀ i ∈ s, (f i).degLe D) :
    (sumFin s f).degLe D := by
  intro S hS
  dsimp only [sumFin]
  exact Finset.sum_eq_zero fun i hi => hf i hi S hS

private theorem prod_union_of_idempotent {R : Type*} [CommRing R] {n : Nat}
    (x : Fin n → R) (hid : ∀ i, x i * x i = x i) (A B : Finset (Fin n)) :
    (∏ i ∈ A, x i) * (∏ i ∈ B, x i) = ∏ i ∈ A ∪ B, x i := by
  classical
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ (B \ A) = A ∪ B := Finset.union_sdiff_self_eq_union
  have hB : B = (B ∩ A) ∪ (B \ A) := by
    rw [Finset.union_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hBdisj : Disjoint (B ∩ A) (B \ A) :=
    Finset.disjoint_left.mpr fun a ha1 ha2 => (Finset.mem_sdiff.mp ha2).2 (Finset.mem_inter.mp ha1).2
  have hprodB : ∏ i ∈ B, x i = (∏ i ∈ B ∩ A, x i) * ∏ i ∈ B \ A, x i := by
    conv_lhs => rw [hB]
    exact Finset.prod_union hBdisj
  have hA : A = (B ∩ A) ∪ (A \ (B ∩ A)) :=
    (Finset.union_sdiff_of_subset Finset.inter_subset_right).symm
  have hAdisj : Disjoint (B ∩ A) (A \ (B ∩ A)) := Finset.disjoint_sdiff
  have hprodA : ∏ i ∈ A, x i = (∏ i ∈ B ∩ A, x i) * ∏ i ∈ A \ (B ∩ A), x i := by
    conv_lhs => rw [hA]
    exact Finset.prod_union hAdisj
  have hsq : (∏ i ∈ B ∩ A, x i) * (∏ i ∈ B ∩ A, x i) = ∏ i ∈ B ∩ A, x i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hid i
  rw [← hunion, Finset.prod_union hdisj, hprodB, hprodA]
  calc ((∏ i ∈ B ∩ A, x i) * ∏ i ∈ A \ (B ∩ A), x i) * ((∏ i ∈ B ∩ A, x i) * ∏ i ∈ B \ A, x i)
        = ((∏ i ∈ B ∩ A, x i) * (∏ i ∈ B ∩ A, x i)) * (∏ i ∈ A \ (B ∩ A), x i) * ∏ i ∈ B \ A, x i := by
          ring
    _ = (∏ i ∈ B ∩ A, x i) * (∏ i ∈ A \ (B ∩ A), x i) * ∏ i ∈ B \ A, x i := by rw [hsq]

/-- On any idempotent vector `x` (`∀ i, x i * x i = x i`), `mul01 P Q` evaluates to
`eval P x * eval Q x`. -/
theorem eval_mul01 {R : Type*} [CommRing R] {n : Nat} (P Q : MultilinearPoly R n)
    (x : Fin n → R) (hid : ∀ i, x i * x i = x i) :
    eval (mul01 P Q) x = eval P x * eval Q x := by
  dsimp only [eval, mul01]
  calc ∑ S : Finset (Fin n),
          (∑ A : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = S then P A * Q B else 0) *
            ∏ i ∈ S, x i
        = ∑ S : Finset (Fin n), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            (if A ∪ B = S then P A * Q B else 0) * ∏ i ∈ S, x i := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_mul _ _ _
    _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ S : Finset (Fin n),
            (if A ∪ B = S then P A * Q B else 0) * ∏ i ∈ S, x i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
    _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            (P A * ∏ i ∈ A, x i) * (Q B * ∏ i ∈ B, x i) := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_eq_single (A ∪ B)]
          · simp only [↓reduceIte, ← prod_union_of_idempotent x hid A B]; ring
          · intro S _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = (∑ A : Finset (Fin n), P A * ∏ i ∈ A, x i) * (∑ B : Finset (Fin n), Q B * ∏ i ∈ B, x i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm

/-- Degree bound for `mul01 P Q`: `degLe (D₁ + D₂)`. -/
theorem degLe_mul01 {R : Type*} [CommRing R] {n D₁ D₂ : Nat} {P Q : MultilinearPoly R n}
    (hP : P.degLe D₁) (hQ : Q.degLe D₂) : (mul01 P Q).degLe (D₁ + D₂) := by
  intro S hS
  dsimp only [mul01]
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with hAB
  · have hcard : S.card ≤ A.card + B.card := by
      rw [← hAB]; exact Finset.card_union_le A B
    by_cases hA : D₁ < A.card
    · rw [hP A hA, zero_mul]
    · have hB : D₂ < B.card := by omega
      rw [hQ B hB, mul_zero]
  · rfl

/-- Evaluation of `pow01 P k` on idempotent inputs equals `(eval P x) ^ k`. -/
theorem eval_pow01 {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n)
    (x : Fin n → R) (hid : ∀ i, x i * x i = x i) :
    ∀ k : Nat, eval (pow01 P k) x = (eval P x) ^ k
  | 0 => by simp [pow01]
  | k + 1 => by
      dsimp only [pow01]
      rw [eval_mul01 P _ x hid, eval_pow01 P x hid k, pow_succ']

/-- Degree bound for `pow01 P k`: `degLe (k * D)`. -/
theorem degLe_pow01 {R : Type*} [CommRing R] {n D : Nat} {P : MultilinearPoly R n}
    (hP : P.degLe D) : ∀ k : Nat, (pow01 P k).degLe (k * D)
  | 0 => by simpa [pow01] using degLe_const (n := n) (1 : R)
  | k + 1 => by
      dsimp only [pow01]
      have h := degLe_mul01 hP (degLe_pow01 hP k)
      have heq : D + k * D = (k + 1) * D := by ring
      rwa [heq] at h

/-- Evaluation of `prod01List Ps` on idempotent inputs equals `(Ps.map (eval · x)).prod`. -/
theorem eval_prod01List {R : Type*} [CommRing R] {n : Nat} (x : Fin n → R)
    (hid : ∀ i, x i * x i = x i) :
    ∀ Ps : List (MultilinearPoly R n), eval (prod01List Ps) x = (Ps.map (fun P => eval P x)).prod
  | [] => by simp [prod01List]
  | P :: Ps => by
      simp only [prod01List, List.map_cons, List.prod_cons]
      rw [eval_mul01 P _ x hid, eval_prod01List x hid Ps]

/-- Degree bound for `prod01List Ps` when each factor has degree `≤ D`. -/
theorem degLe_prod01List {R : Type*} [CommRing R] {n D : Nat} :
    ∀ Ps : List (MultilinearPoly R n),
      (∀ P ∈ Ps, P.degLe D) → (prod01List Ps).degLe (Ps.length * D)
  | [], _ => by simpa [prod01List] using degLe_const (n := n) (1 : R)
  | P :: Ps, h => by
      dsimp only [prod01List, List.length_cons]
      have h1 := degLe_mul01 (h P List.mem_cons_self)
        (degLe_prod01List Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
      have heq : D + Ps.length * D = (Ps.length + 1) * D := by ring
      rwa [heq] at h1

/-- Boolean vectors embedded via `boolVecToRing` are always idempotent. -/
theorem boolVecToRing_idempotent {R : Type*} [CommRing R] {n : Nat} (x : Fin n → Bool) :
    ∀ i : Fin n, boolVecToRing (R := R) x i * boolVecToRing (R := R) x i = boolVecToRing x i := by
  intro i
  dsimp only [boolVecToRing, boolToRing]
  cases x i <;> simp

/-- Evaluation of `mapRingHom f P` commutes with `f`. -/
theorem eval_mapRingHom {R S : Type*} [CommRing R] [CommRing S] {n : Nat}
    (f : R →+* S) (P : MultilinearPoly R n) (x : Fin n → R) :
    eval (mapRingHom f P) (fun i => f (x i)) = f (eval P x) := by
  simp only [eval, mapRingHom, map_sum, map_mul, map_prod]

/-- `mapRingHom f` preserves degree bounds. -/
theorem degLe_mapRingHom {R S : Type*} [CommRing R] [CommRing S] {n D : Nat}
    (f : R →+* S) {P : MultilinearPoly R n} (hP : P.degLe D) :
    (mapRingHom f P).degLe D := by
  intro T hT; dsimp only [mapRingHom]; rw [hP T hT, map_zero]

/-- **Degree-`D` Monomial Dimension Bound (`dim_multilinear_deg_le`):** the number of multilinear
monomials on `n` variables of total degree at most `D` equals `∑ k ∈ Finset.range (D + 1), n.choose k`. -/
theorem dim_multilinear_deg_le (n D : Nat) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D).card =
      ∑ k ∈ Finset.range (D + 1), Nat.choose n k := by
  have hpart : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ D) =
      (Finset.range (D + 1)).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro h; exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)

/-- Predicate asserting that `P` evaluates to `0` or `1` on every Boolean input `x : Fin n → Bool`. -/
def isBoolValued {R : Type*} [CommRing R] {n : Nat} (P : MultilinearPoly R n) : Prop :=
  ∀ x : Fin n → Bool, eval P (boolVecToRing x) = 0 ∨ eval P (boolVecToRing x) = 1

end MultilinearPoly

/-! ### Razborov–Smolensky (`1987`) Probabilistic Approximation Over `ZMod p` -/

section SmolenskyApprox

variable {p : Nat} [Fact p.Prime]

private theorem zmod_fermat_zero_or_one (a : ZMod p) :
    a ^ (p - 1) = if a = 0 then 0 else 1 := by
  by_cases ha : a = 0
  · subst ha
    have hp : 1 ≤ p - 1 := Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le
    simp only [↓reduceIte, zero_pow (by omega : p - 1 ≠ 0)]
  · simp only [ha, ↓reduceIte]
    exact ZMod.pow_card_sub_one_eq_one ha

/-- Exact degree-`(p - 1)` multilinear polynomial for a `modPGate r₀` over `ZMod p` via Fermat's
Little Theorem: `1 - (∑ P_j - r₀)^(p - 1)`. -/
def modPGatePoly {n : Nat} (r₀ : Fin p) (Ps : List (MultilinearPoly (ZMod p) n)) :
    MultilinearPoly (ZMod p) n :=
  let sumP := MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length))
    (fun j => Ps[j.val]'j.isLt)
  let shifted := MultilinearPoly.sub sumP (MultilinearPoly.const (r₀.val : ZMod p))
  MultilinearPoly.compl (MultilinearPoly.pow01 shifted (p - 1))

/-- **Exact `MOD_p` Gate Polynomial Theorem (`modPGate_exact_poly`):** over `ZMod p` (`p` prime),
`modPGatePoly r₀ Ps` has degree `≤ (p - 1) * D`, is `{0, 1}`-valued on all Boolean inputs, and
computes `[count ≡ r₀ (mod p)]` with **zero error** whenever all `P ∈ Ps` are `{0, 1}`-valued. -/
theorem modPGate_exact_poly {n D : Nat} (r₀ : Fin p)
    (Ps : List (MultilinearPoly (ZMod p) n))
    (hdeg : ∀ P ∈ Ps, P.degLe D) :
    (modPGatePoly (p := p) r₀ Ps).degLe ((p - 1) * D) ∧
    (modPGatePoly (p := p) r₀ Ps).isBoolValued ∧
    ∀ (x : Fin n → Bool) (bs : List Bool) (hlen : bs.length = Ps.length),
      (∀ (j : Fin Ps.length),
        MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) =
          MultilinearPoly.boolToRing (bs[j.val]'(hlen.symm ▸ j.isLt))) →
      MultilinearPoly.eval (modPGatePoly (p := p) r₀ Ps) (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (decide (bs.countP id % p = r₀.val)) := by
  have hsum_deg : (MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length))
      (fun j => Ps[j.val]'j.isLt)).degLe D :=
    MultilinearPoly.degLe_sumFin _ _ fun j _ => hdeg _ (List.getElem_mem j.isLt)
  have hsh_deg : (MultilinearPoly.sub
      (MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length)) (fun j => Ps[j.val]'j.isLt))
      (MultilinearPoly.const (r₀.val : ZMod p))).degLe D := by
    have h := MultilinearPoly.degLe_sub hsum_deg (MultilinearPoly.degLe_const (n := n) (r₀.val : ZMod p))
    simpa using h
  refine ⟨MultilinearPoly.degLe_compl (MultilinearPoly.degLe_pow01 hsh_deg (p - 1)), ?_, ?_⟩
  · intro x
    dsimp only [modPGatePoly]
    rw [MultilinearPoly.eval_compl, MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent x),
      zmod_fermat_zero_or_one]
    split_ifs
    · right; ring
    · left; ring
  · intro x bs hlen hmatch
    dsimp only [modPGatePoly]
    rw [MultilinearPoly.eval_compl, MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent x),
      MultilinearPoly.eval_sub, MultilinearPoly.eval_sumFin, MultilinearPoly.eval_const,
      zmod_fermat_zero_or_one]
    have hsum_eq : (∑ j : Fin Ps.length,
        MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) =
        ((bs.countP id : Nat) : ZMod p) := by
      have h1 : (∑ j : Fin Ps.length,
          MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) =
          ∑ j : Fin bs.length, MultilinearPoly.boolToRing (R := ZMod p) (bs[j.val]'j.isLt) := by
        refine Finset.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv (by simp) fun j _ => ?_
        exact hmatch j
      rw [h1]
      clear h1 hmatch hlen Ps hdeg hsum_deg hsh_deg
      induction bs with
      | nil => simp
      | cons b bs ih =>
          let xs := b :: bs
          have hstep : (∑ j : Fin xs.length,
              MultilinearPoly.boolToRing (R := ZMod p) (xs[j.val]'j.isLt)) =
              MultilinearPoly.boolToRing (R := ZMod p) b +
              ∑ j : Fin bs.length, MultilinearPoly.boolToRing (R := ZMod p) (bs[j.val]'j.isLt) := by
            have h1 := Fin.sum_univ_succ
              (fun j : Fin (bs.length + 1) => MultilinearPoly.boolToRing (R := ZMod p) (xs[j.val]'j.isLt))
            simpa [xs] using h1
          change (∑ j : Fin xs.length, MultilinearPoly.boolToRing (R := ZMod p) (xs[j.val]'j.isLt)) = _
          rw [hstep, List.countP_cons, ih]
          cases b
          · simp [MultilinearPoly.boolToRing]
          · simp [MultilinearPoly.boolToRing]; ring
    rw [hsum_eq]
    have hiff : (((bs.countP id : Nat) : ZMod p) - (r₀.val : ZMod p) = 0) ↔
        bs.countP id % p = r₀.val := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt r₀.isLt]
    by_cases hmod : bs.countP id % p = r₀.val
    · have hz : ((bs.countP id : Nat) : ZMod p) - (r₀.val : ZMod p) = 0 := hiff.mpr hmod
      simp [hz, hmod, MultilinearPoly.boolToRing]
    · have hnz : ((bs.countP id : Nat) : ZMod p) - (r₀.val : ZMod p) ≠ 0 := fun h => hmod (hiff.mp h)
      simp [hnz, hmod, MultilinearPoly.boolToRing]

private theorem card_orthog_hyperplane {M : Nat} (v : Fin M → ZMod p) (j₀ : Fin M) (hj₀ : v j₀ = 1) :
    p * (Finset.univ.filter fun u : Fin M → ZMod p => ∑ j : Fin M, u j * v j = 0).card =
      Fintype.card (Fin M → ZMod p) := by
  classical
  have hsub_sum : ∀ g : Fin M → ZMod p,
      (∑ k : { j : Fin M // j ≠ j₀ }, g k.1) = ∑ j ∈ Finset.univ.erase j₀, g j := by
    intro g
    refine Finset.sum_bij (fun k _ => k.1) (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  let e : { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = 0 } ≃
      ({ j : Fin M // j ≠ j₀ } → ZMod p) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun f =>
        ⟨fun j => if h : j = j₀ then -∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1 else f ⟨j, h⟩, by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [↓reduceDIte, hj₀, mul_one]
          have herase : (∑ j ∈ Finset.univ.erase j₀,
              (if h : j = j₀ then -∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1 else f ⟨j, h⟩) * v j) =
              ∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1 := by
            rw [← hsub_sum (fun j => (if h : j = j₀ then
              -∑ k : { j : Fin M // j ≠ j₀ }, f k * v k.1 else f ⟨j, h⟩) * v j)]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [k.2]
          rw [herase, neg_add_cancel]⟩
      left_inv := fun u => by
        ext j
        by_cases hj : j = j₀
        · subst j
          simp only [↓reduceDIte]
          have hu := u.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, mul_one,
            ← hsub_sum (fun k => u.1 k * v k)] at hu
          exact (eq_neg_of_add_eq_zero_left hu).symm
        · simp [hj]
      right_inv := fun f => by
        ext k
        simp [k.2] }
  have hcard_filt : (Finset.univ.filter fun u : Fin M → ZMod p => ∑ j : Fin M, u j * v j = 0).card =
      Fintype.card { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = 0 } :=
    (Fintype.card_subtype _).symm
  rw [hcard_filt, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, ZMod.card p,
    Fintype.card_fin]
  have hcard_ne : Fintype.card { j : Fin M // j ≠ j₀ } = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard_ne]
  have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hM]

private theorem card_orthog_matrix {r M : Nat} (v : Fin M → ZMod p) (j₀ : Fin M) (hj₀ : v j₀ = 1) :
    p ^ r * (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
        ∀ t : Fin r, ∑ j : Fin M, A t j * v j = 0).card =
      Fintype.card (Fin r → Fin M → ZMod p) := by
  classical
  let H := { u : Fin M → ZMod p // ∑ j : Fin M, u j * v j = 0 }
  let e : { A : Fin r → Fin M → ZMod p // ∀ t : Fin r, ∑ j : Fin M, A t j * v j = 0 } ≃
      (Fin r → H) :=
    { toFun := fun A t => ⟨A.1 t, A.2 t⟩
      invFun := fun f => ⟨fun t => (f t).1, fun t => (f t).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_filt : (Finset.univ.filter fun A : Fin r → Fin M → ZMod p =>
      ∀ t : Fin r, ∑ j : Fin M, A t j * v j = 0).card =
      Fintype.card { A : Fin r → Fin M → ZMod p // ∀ t : Fin r, ∑ j : Fin M, A t j * v j = 0 } :=
    (Fintype.card_subtype _).symm
  have hH : p * Fintype.card H = Fintype.card (Fin M → ZMod p) := by
    dsimp only [H]
    rw [Fintype.card_subtype]
    exact card_orthog_hyperplane v j₀ hj₀
  rw [hcard_filt, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ← mul_pow, hH]
  simp only [Fintype.card_fun, Fintype.card_fin]

/-- Single random Smolensky `OR`-approximator polynomial over `ZMod p` built from coefficient
matrix `A : Fin r → Fin Ps.length → ZMod p`:
`1 - ∏_{t < r} (1 - (∑_j A t j · P_j)^(p - 1))`. -/
def smolenskyOrPoly {n r : Nat} (Ps : List (MultilinearPoly (ZMod p) n))
    (A : Fin r → Fin Ps.length → ZMod p) : MultilinearPoly (ZMod p) n :=
  let factors : List (MultilinearPoly (ZMod p) n) :=
    (List.finRange r).map fun t =>
      let lin := MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length))
        (fun j => MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt))
      MultilinearPoly.compl (MultilinearPoly.pow01 lin (p - 1))
  MultilinearPoly.compl (MultilinearPoly.prod01List factors)

private theorem smolenskyOrPoly_degLe {n r D : Nat} (Ps : List (MultilinearPoly (ZMod p) n))
    (hdeg : ∀ P ∈ Ps, P.degLe D) (A : Fin r → Fin Ps.length → ZMod p) :
    (smolenskyOrPoly (p := p) Ps A).degLe (r * ((p - 1) * D)) := by
  dsimp only [smolenskyOrPoly]
  refine MultilinearPoly.degLe_compl ?_
  have hprod := MultilinearPoly.degLe_prod01List (D := (p - 1) * D)
    ((List.finRange r).map fun t =>
      let lin := MultilinearPoly.sumFin (Finset.univ : Finset (Fin Ps.length))
        (fun j => MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt))
      MultilinearPoly.compl (MultilinearPoly.pow01 lin (p - 1))) (by
        intro Q hQ
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hQ
        refine MultilinearPoly.degLe_compl (MultilinearPoly.degLe_pow01 ?_ (p - 1))
        exact MultilinearPoly.degLe_sumFin _ _ fun j _ =>
          MultilinearPoly.degLe_smul _ (hdeg _ (List.getElem_mem j.isLt)))
  simpa [List.length_map, List.length_finRange] using hprod

private theorem smolenskyOrPoly_eval {n r : Nat} (Ps : List (MultilinearPoly (ZMod p) n))
    (A : Fin r → Fin Ps.length → ZMod p) (x : Fin n → Bool) :
    MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) =
      if ∀ t : Fin r, (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
      then 0 else 1 := by
  dsimp only [smolenskyOrPoly]
  rw [MultilinearPoly.eval_compl,
    MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x), List.map_map]
  have hprod_eq : (List.map ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
      fun t : Fin r =>
        MultilinearPoly.compl (MultilinearPoly.pow01
          (MultilinearPoly.sumFin Finset.univ fun j =>
            MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt)) (p - 1))) (List.finRange r)).prod =
      if ∀ t : Fin r, (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
      then 1 else 0 := by
    have hterm : ∀ t : Fin r,
        MultilinearPoly.eval (MultilinearPoly.compl (MultilinearPoly.pow01
          (MultilinearPoly.sumFin Finset.univ fun j =>
            MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt)) (p - 1)))
          (MultilinearPoly.boolVecToRing x) =
        if (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
        then 1 else 0 := by
      intro t
      rw [MultilinearPoly.eval_compl,
        MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent x),
        MultilinearPoly.eval_sumFin]
      simp only [MultilinearPoly.eval_smul]
      rw [zmod_fermat_zero_or_one]
      split_ifs <;> ring
    have hmap : List.map ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
        fun t : Fin r =>
          MultilinearPoly.compl (MultilinearPoly.pow01
            (MultilinearPoly.sumFin Finset.univ fun j =>
              MultilinearPoly.smul (A t j) (Ps[j.val]'j.isLt)) (p - 1))) (List.finRange r) =
        (List.finRange r).map fun t =>
          if (∑ j : Fin Ps.length,
            A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
          then (1 : ZMod p) else 0 :=
      List.map_congr_left fun t _ => hterm t
    rw [hmap]
    by_cases hall : ∀ t : Fin r, (∑ j : Fin Ps.length,
        A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
    · have hite : (if ∀ t : Fin r, (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
        then (1 : ZMod p) else 0) = 1 := ite_eq_left_iff.mpr fun h => absurd hall h
      rw [hite]
      have hall1 : ∀ a ∈ (List.finRange r).map (fun t =>
          if (∑ j : Fin Ps.length,
            A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
          then (1 : ZMod p) else 0), a = 1 := by
        intro a ha; obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha; simp [hall t]
      exact List.prod_eq_one hall1
    · have hite : (if ∀ t : Fin r, (∑ j : Fin Ps.length,
          A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
        then (1 : ZMod p) else 0) = 0 := ite_eq_right_iff.mpr fun h => absurd h hall
      rw [hite]
      push Not at hall
      obtain ⟨t₀, ht₀⟩ := hall
      have h0mem : (0 : ZMod p) ∈ (List.finRange r).map (fun t =>
          if (∑ j : Fin Ps.length,
            A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)) = 0
          then (1 : ZMod p) else 0) :=
        List.mem_map.mpr ⟨t₀, List.mem_finRange t₀, by simp [ht₀]⟩
      exact List.prod_eq_zero h0mem
  rw [hprod_eq]
  split_ifs <;> ring

/-- **Smolensky's `OR`-Gate Probabilistic Approximation Lemma (`smolensky_or_approx_modP`):**
Given `Ps` of `{0, 1}`-valued multilinear polynomials over `ZMod p` each of degree `≤ D`, and
parameter `r : Nat`, there exists a `{0, 1}`-valued multilinear polynomial `Q` over `ZMod p` of
total degree `≤ r * (p - 1) * D` agreeing with `OR(Ps)` on all inputs in `{0, 1}^n` except at most
a `p^{-r}` fraction (`p ^ r * |err| ≤ 2 ^ n`, hence `2 ^ r * |err| ≤ 2 ^ n`). -/
theorem smolensky_or_approx_modP {n r D : Nat} (Ps : List (MultilinearPoly (ZMod p) n))
    (hdeg : ∀ P ∈ Ps, P.degLe D)
    (hbool : ∀ P ∈ Ps, P.isBoolValued) :
    ∃ Q : MultilinearPoly (ZMod p) n,
      Q.degLe (r * (p - 1) * D) ∧
      Q.isBoolValued ∧
      p ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        MultilinearPoly.eval Q (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (Ps.any fun P =>
            decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1))).card ≤
        2 ^ n := by
  classical
  let target : (Fin n → Bool) → ZMod p := fun x =>
    MultilinearPoly.boolToRing (Ps.any fun P =>
      decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1))
  let errCard : (Fin r → Fin Ps.length → ZMod p) → Nat := fun A =>
    (Finset.univ.filter fun x : Fin n → Bool =>
      MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) ≠
        target x).card
  have hper_x : ∀ x : Fin n → Bool,
      p ^ r * (Finset.univ.filter fun A : Fin r → Fin Ps.length → ZMod p =>
        MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) ≠
          target x).card ≤
        Fintype.card (Fin r → Fin Ps.length → ZMod p) := by
    intro x
    by_cases hany : Ps.any (fun P => decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1)) = true
    · obtain ⟨P, hPmem, hP1⟩ := List.any_eq_true.mp hany
      have hPval : MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1 :=
        of_decide_eq_true hP1
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hPmem
      let j₀ : Fin Ps.length := ⟨idx, hidx⟩
      let v : Fin Ps.length → ZMod p :=
        fun j => MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x)
      have hv : v j₀ = 1 := hPval
      have hfilt : (Finset.univ.filter fun A : Fin r → Fin Ps.length → ZMod p =>
          MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) ≠
            target x) =
          Finset.univ.filter fun A : Fin r → Fin Ps.length → ZMod p =>
            ∀ t : Fin r, ∑ j : Fin Ps.length, A t j * v j = 0 := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, smolenskyOrPoly_eval, target, hany,
          MultilinearPoly.boolToRing, ↓reduceIte]
        by_cases hall : ∀ t : Fin r, ∑ j : Fin Ps.length, A t j * v j = 0
        · simp [hall, v]
        · simp [hall, v]
      rw [hfilt]
      exact Nat.le_of_eq (card_orthog_matrix (p := p) v j₀ hv)
    · have hfalse : Ps.any (fun P => decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1)) = false :=
        Bool.eq_false_iff.mpr hany
      have hall0 : ∀ j : Fin Ps.length,
          MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) = 0 := by
        intro j
        rcases hbool _ (List.getElem_mem j.isLt) x with h0 | h1
        · exact h0
        · exfalso
          have hmem : Ps[j.val]'j.isLt ∈ Ps := List.getElem_mem j.isLt
          have htr : Ps.any (fun P => decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1)) = true :=
            List.any_eq_true.mpr ⟨_, hmem, decide_eq_true h1⟩
          rw [htr] at hfalse; cases hfalse
      have hempty : (Finset.univ.filter fun A : Fin r → Fin Ps.length → ZMod p =>
          MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) ≠
            target x) = ∅ := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_not, smolenskyOrPoly_eval, target, hfalse, MultilinearPoly.boolToRing, Bool.false_eq_true,
          ↓reduceIte]
        have hz : ∀ t : Fin r, ∑ j : Fin Ps.length,
            A t j * MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) = 0 := by
          intro t; exact Finset.sum_eq_zero fun j _ => by rw [hall0 j, mul_zero]
        simp [hz]
      rw [hempty, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
  have hdouble : ∑ A : Fin r → Fin Ps.length → ZMod p, errCard A =
      ∑ x : Fin n → Bool, (Finset.univ.filter fun A : Fin r → Fin Ps.length → ZMod p =>
        MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) ≠
          target x).card := by
    simp only [errCard, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : p ^ r * ∑ A : Fin r → Fin Ps.length → ZMod p, errCard A ≤
      Fintype.card (Fin r → Fin Ps.length → ZMod p) * 2 ^ n := by
    rw [hdouble, Finset.mul_sum]
    calc ∑ x : Fin n → Bool, p ^ r * (Finset.univ.filter fun A : Fin r → Fin Ps.length → ZMod p =>
            MultilinearPoly.eval (smolenskyOrPoly (p := p) Ps A) (MultilinearPoly.boolVecToRing x) ≠
              target x).card
          ≤ ∑ _x : Fin n → Bool, Fintype.card (Fin r → Fin Ps.length → ZMod p) :=
            Finset.sum_le_sum fun x _ => hper_x x
      _ = Fintype.card (Fin n → Bool) * Fintype.card (Fin r → Fin Ps.length → ZMod p) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card (Fin r → Fin Ps.length → ZMod p) * 2 ^ n := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
  have hΩ_ne : (Finset.univ : Finset (Fin r → Fin Ps.length → ZMod p)).Nonempty :=
    ⟨fun _ _ => 0, Finset.mem_univ _⟩
  have hΩ_pos : 0 < Fintype.card (Fin r → Fin Ps.length → ZMod p) := Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩
  obtain ⟨A₀, _, hA₀⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin r → Fin Ps.length → ZMod p)) errCard hΩ_ne
  have hmin_le : Fintype.card (Fin r → Fin Ps.length → ZMod p) * errCard A₀ ≤
      ∑ A : Fin r → Fin Ps.length → ZMod p, errCard A := by
    calc Fintype.card (Fin r → Fin Ps.length → ZMod p) * errCard A₀
          = ∑ _A : Fin r → Fin Ps.length → ZMod p, errCard A₀ := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ A : Fin r → Fin Ps.length → ZMod p, errCard A :=
            Finset.sum_le_sum fun A _ => hA₀ A (Finset.mem_univ A)
  have hA₀_err : p ^ r * errCard A₀ ≤ 2 ^ n := by
    have hmul : Fintype.card (Fin r → Fin Ps.length → ZMod p) * (p ^ r * errCard A₀) ≤
        Fintype.card (Fin r → Fin Ps.length → ZMod p) * 2 ^ n := by
      calc Fintype.card (Fin r → Fin Ps.length → ZMod p) * (p ^ r * errCard A₀)
            = p ^ r * (Fintype.card (Fin r → Fin Ps.length → ZMod p) * errCard A₀) := by ring
        _ ≤ p ^ r * ∑ A : Fin r → Fin Ps.length → ZMod p, errCard A := Nat.mul_le_mul_left _ hmin_le
        _ ≤ Fintype.card (Fin r → Fin Ps.length → ZMod p) * 2 ^ n := hsum_le
    exact Nat.le_of_mul_le_mul_left hmul hΩ_pos
  refine ⟨smolenskyOrPoly (p := p) Ps A₀, ?_, ?_, hA₀_err⟩
  · have hdeg' := smolenskyOrPoly_degLe (p := p) Ps hdeg A₀
    rwa [mul_assoc]
  · intro x; rw [smolenskyOrPoly_eval]; split_ifs <;> simp

private theorem ac0ModP_approx_aux {n r : Nat} (hr : 1 ≤ r) :
    ∀ (m : Nat) (C : AC0ModPCircuit p n), C.size ≤ m →
      ∃ P : MultilinearPoly (ZMod p) n,
        P.degLe ((r * (p - 1)) ^ C.depth) ∧
        P.isBoolValued ∧
        p ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
          MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing (C.eval x)).card ≤
          C.size * 2 ^ n := by
  classical
  have hbase_pos : 1 ≤ r * (p - 1) := by
    have hp : 1 ≤ p - 1 := Nat.le_sub_of_add_le (Fact.out : p.Prime).two_le
    exact Nat.mul_pos hr hp
  intro m
  induction m with
  | zero =>
      intro C hsz
      exact False.elim (Nat.not_lt_of_ge hsz C.size_pos)
  | succ m ih =>
      have hlist : ∀ (cs : List (AC0ModPCircuit p n)),
          AC0ModPCircuit.size.listSumSize cs ≤ m →
          ∃ Ps : List (MultilinearPoly (ZMod p) n),
            ∃ hlen : Ps.length = cs.length,
              (∀ P ∈ Ps, P.degLe ((r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs)) ∧
              (∀ P ∈ Ps, P.isBoolValued) ∧
              p ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
                ∃ (j : Fin cs.length),
                  MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)).card ≤
                AC0ModPCircuit.size.listSumSize cs * 2 ^ n := by
        intro cs
        induction cs with
        | nil =>
            intro _
            refine ⟨[], rfl, ?_, ?_, ?_⟩
            · intro _ h; cases h
            · intro _ h; cases h
            · have hemp : (Finset.univ.filter fun x : Fin n → Bool =>
                  ∃ j : Fin ([] : List (AC0ModPCircuit p n)).length,
                    let emptyPs : List (MultilinearPoly (ZMod p) n) := []
                    let emptyCs : List (AC0ModPCircuit p n) := []
                    MultilinearPoly.eval (emptyPs[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing ((emptyCs[j.val]'j.isLt).eval x)) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun _ _ ⟨j, _⟩ => Fin.elim0 j
              rw [hemp, Finset.card_empty]; simp
        | cons c cs ihc =>
            intro hsum
            dsimp only [AC0ModPCircuit.size.listSumSize] at hsum ⊢
            obtain ⟨P, hPdeg, hPbool, hPerr⟩ := ih c (by omega)
            obtain ⟨Ps, hlen, hPsdeg, hPsbool, hPserr⟩ := ihc (by omega)
            let Ps' := P :: Ps
            let cs' := c :: cs
            have hlen' : Ps'.length = cs'.length := by simp [Ps', cs', hlen]
            refine ⟨Ps', hlen', ⟨?_, ?_, ?_⟩⟩
            · intro Q hQ
              dsimp only [AC0ModPCircuit.depth.listMaxDepth]
              rcases List.mem_cons.mp hQ with rfl | hrQ
              · exact MultilinearPoly.degLe_mono hPdeg (Nat.pow_le_pow_right hbase_pos (Nat.le_max_left _ _))
              · exact MultilinearPoly.degLe_mono (hPsdeg Q hrQ)
                  (Nat.pow_le_pow_right hbase_pos (Nat.le_max_right _ _))
            · intro Q hQ
              rcases List.mem_cons.mp hQ with rfl | hrQ
              · exact hPbool
              · exact hPsbool Q hrQ
            · have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
                  ∃ j : Fin cs'.length,
                    MultilinearPoly.eval (Ps'[j.val]'(hlen'.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing ((cs'[j.val]'j.isLt).eval x)) ⊆
                  (Finset.univ.filter fun x : Fin n → Bool =>
                    MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing (c.eval x)) ∪
                  (Finset.univ.filter fun x : Fin n → Bool =>
                    ∃ j : Fin cs.length,
                      MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                        MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)) := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                obtain ⟨⟨k, hk⟩, hne⟩ := hx
                cases k with
                | zero => left; simpa [Ps', cs'] using hne
                | succ k => right; exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, by simpa [Ps', cs'] using hne⟩
              have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              calc p ^ r * _
                    ≤ p ^ r * _ + p ^ r * _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcard
                _ ≤ c.size * 2 ^ n + AC0ModPCircuit.size.listSumSize cs * 2 ^ n :=
                      Nat.add_le_add hPerr hPserr
                _ = (c.size + AC0ModPCircuit.size.listSumSize cs) * 2 ^ n := (Nat.add_mul _ _ _).symm
      intro C hsz
      cases C with
      | var i =>
          refine ⟨MultilinearPoly.var i,
            by simpa [AC0ModPCircuit.depth] using MultilinearPoly.degLe_var (R := ZMod p) i,
            fun x => by
              simp only [MultilinearPoly.eval_var, MultilinearPoly.boolVecToRing,
                MultilinearPoly.boolToRing]
              cases x i <;> simp, ?_⟩
          have hemp : (Finset.univ.filter fun x : Fin n → Bool =>
              MultilinearPoly.eval (MultilinearPoly.var (R := ZMod p) i) (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.var (p := p) i).eval x)) = ∅ := by
            ext x; simp [AC0ModPCircuit.eval, MultilinearPoly.boolVecToRing]
          rw [hemp, Finset.card_empty]; simp
      | const b =>
          refine ⟨MultilinearPoly.const (MultilinearPoly.boolToRing b),
            MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const _) (Nat.zero_le _),
            fun x => by cases b <;> simp [MultilinearPoly.boolToRing], ?_⟩
          have hemp : (Finset.univ.filter fun x : Fin n → Bool =>
              MultilinearPoly.eval (MultilinearPoly.const (MultilinearPoly.boolToRing (R := ZMod p) b))
                (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.const (p := p) (n := n) b).eval x)) = ∅ := by
            ext x; simp [AC0ModPCircuit.eval]
          rw [hemp, Finset.card_empty]; simp
      | neg c =>
          dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
          obtain ⟨P, hPdeg, hPbool, hPerr⟩ := ih c (by omega)
          refine ⟨MultilinearPoly.compl P, MultilinearPoly.degLe_compl hPdeg, ?_, ?_⟩
          · intro x; rw [MultilinearPoly.eval_compl]
            rcases hPbool x with h0 | h1
            · right; rw [h0]; ring
            · left; rw [h1]; ring
          · have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
                MultilinearPoly.eval (MultilinearPoly.compl P) (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing ((AC0ModPCircuit.neg c).eval x)) ⊆
                (Finset.univ.filter fun x : Fin n → Bool =>
                  MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing (c.eval x)) := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, MultilinearPoly.eval_compl,
                AC0ModPCircuit.eval] at hx ⊢
              intro heq; apply hx; rw [heq]
              cases c.eval x <;> simp [MultilinearPoly.boolToRing]
            have hle := Nat.mul_le_mul_left (p ^ r) (Finset.card_le_card hsub)
            calc p ^ r * _ ≤ c.size * 2 ^ n := Nat.le_trans hle hPerr
              _ ≤ (1 + c.size) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      | bigOr cs =>
          dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
          obtain ⟨Ps, hlen, hPsdeg, hPsbool, hPserr⟩ := hlist cs (by omega)
          obtain ⟨Q, hQdeg, hQbool, hQerr⟩ := smolensky_or_approx_modP (p := p) (r := r) Ps hPsdeg hPsbool
          have hpow : r * (p - 1) * (r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs =
              (r * (p - 1)) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
            rw [Nat.add_comm, pow_succ']
          refine ⟨Q, hpow ▸ hQdeg, hQbool, ?_⟩
          have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
              MultilinearPoly.eval Q (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.bigOr cs).eval x)) ⊆
              (Finset.univ.filter fun x : Fin n → Bool =>
                MultilinearPoly.eval Q (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing (Ps.any fun P =>
                    decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1))) ∪
              (Finset.univ.filter fun x : Fin n → Bool =>
                ∃ j : Fin cs.length,
                  MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)) := by
            intro x hx
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_cases hall : ∃ j : Fin cs.length,
                MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)
            · exact Or.inr hall
            · left
              push Not at hall
              have hany_eq : (Ps.any fun P =>
                  decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1)) =
                  (AC0ModPCircuit.bigOr cs).eval x := by
                dsimp only [AC0ModPCircuit.eval]
                rw [AC0ModPCircuit.evalListAny_eq]
                apply Bool.eq_iff_iff.mpr
                simp only [List.any_eq_true]
                constructor
                · rintro ⟨P, hPmem, hP1⟩
                  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hPmem
                  have hk' : k < cs.length := by omega
                  have hm := hall ⟨k, hk'⟩
                  have h1 : MultilinearPoly.eval (Ps[k]'hk) (MultilinearPoly.boolVecToRing x) = 1 :=
                    of_decide_eq_true hP1
                  rw [h1] at hm
                  refine ⟨cs[k]'hk', List.getElem_mem hk', ?_⟩
                  cases hb : (cs[k]'hk').eval x with
                  | true => rfl
                  | false => rw [hb] at hm; simp [MultilinearPoly.boolToRing] at hm
                · rintro ⟨c, hcmem, hc1⟩
                  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcmem
                  have hk' : k < Ps.length := by omega
                  have hm := hall ⟨k, hk⟩
                  rw [hc1] at hm
                  exact ⟨Ps[k]'hk', List.getElem_mem hk', decide_eq_true hm⟩
              rwa [hany_eq]
          have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          calc p ^ r * _
                ≤ p ^ r * _ + p ^ r * _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcard
            _ ≤ 2 ^ n + AC0ModPCircuit.size.listSumSize cs * 2 ^ n := Nat.add_le_add hQerr hPserr
            _ = (1 + AC0ModPCircuit.size.listSumSize cs) * 2 ^ n := by ring
      | bigAnd cs =>
          dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
          obtain ⟨Ps, hlen, hPsdeg, hPsbool, hPserr⟩ := hlist cs (by omega)
          let Ps' := Ps.map MultilinearPoly.compl
          have hPs'deg : ∀ P ∈ Ps', P.degLe ((r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs) := by
            intro P hP; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
            exact MultilinearPoly.degLe_compl (hPsdeg Q hQ)
          have hPs'bool : ∀ P ∈ Ps', P.isBoolValued := by
            intro P hP; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
            intro x; rw [MultilinearPoly.eval_compl]
            rcases hPsbool Q hQ x with h0 | h1
            · right; rw [h0]; ring
            · left; rw [h1]; ring
          obtain ⟨Q', hQ'deg, hQ'bool, hQ'err⟩ := smolensky_or_approx_modP (p := p) (r := r) Ps' hPs'deg hPs'bool
          have hpow : r * (p - 1) * (r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs =
              (r * (p - 1)) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
            rw [Nat.add_comm, pow_succ']
          refine ⟨MultilinearPoly.compl Q', MultilinearPoly.degLe_compl (hpow ▸ hQ'deg), ?_, ?_⟩
          · intro x; rw [MultilinearPoly.eval_compl]
            rcases hQ'bool x with h0 | h1
            · right; rw [h0]; ring
            · left; rw [h1]; ring
          · have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
                MultilinearPoly.eval (MultilinearPoly.compl Q') (MultilinearPoly.boolVecToRing x) ≠
                  MultilinearPoly.boolToRing ((AC0ModPCircuit.bigAnd cs).eval x)) ⊆
                (Finset.univ.filter fun x : Fin n → Bool =>
                  MultilinearPoly.eval Q' (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing (Ps'.any fun P =>
                      decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1))) ∪
                (Finset.univ.filter fun x : Fin n → Bool =>
                  ∃ j : Fin cs.length,
                    MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                      MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              by_cases hall : ∃ j : Fin cs.length,
                  MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)
              · exact Or.inr hall
              · left
                push Not at hall
                have hany_eq : (Ps'.any fun P =>
                    decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = 1)) =
                    !((AC0ModPCircuit.bigAnd cs).eval x) := by
                  dsimp only [AC0ModPCircuit.eval, Ps']
                  rw [AC0ModPCircuit.evalListAll_eq, List.any_map]
                  apply Bool.eq_iff_iff.mpr
                  simp only [List.any_eq_true, Function.comp_def, Bool.not_eq_true',
                    List.all_eq_false]
                  constructor
                  · rintro ⟨P, hPmem, hP1⟩
                    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hPmem
                    have hk' : k < cs.length := by omega
                    have hm := hall ⟨k, hk'⟩
                    have h1 : 1 - MultilinearPoly.eval (Ps[k]'hk) (MultilinearPoly.boolVecToRing x) = 1 := by
                      simpa [MultilinearPoly.eval_compl] using of_decide_eq_true hP1
                    have h0 : MultilinearPoly.eval (Ps[k]'hk) (MultilinearPoly.boolVecToRing x) = 0 := by
                      have := congrArg (fun z : ZMod p => 1 - z) h1
                      simpa using this
                    rw [h0] at hm
                    refine ⟨cs[k]'hk', List.getElem_mem hk', ?_⟩
                    cases hb : (cs[k]'hk').eval x with
                    | false => simp
                    | true => rw [hb] at hm; simp [MultilinearPoly.boolToRing] at hm
                  · rintro ⟨c, hcmem, hc0⟩
                    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcmem
                    have hk' : k < Ps.length := by omega
                    have hm := hall ⟨k, hk⟩
                    have hcf : (cs[k]'hk).eval x = false := Bool.eq_false_iff.mpr hc0
                    rw [hcf] at hm
                    refine ⟨Ps[k]'hk', List.getElem_mem hk', decide_eq_true ?_⟩
                    rw [MultilinearPoly.eval_compl, hm]; simp [MultilinearPoly.boolToRing]
                rw [hany_eq]
                intro heq; apply hx
                rw [MultilinearPoly.eval_compl, heq]
                cases (AC0ModPCircuit.bigAnd cs).eval x <;> simp [MultilinearPoly.boolToRing]
            have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            calc p ^ r * _
                  ≤ p ^ r * _ + p ^ r * _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcard
              _ ≤ 2 ^ n + AC0ModPCircuit.size.listSumSize cs * 2 ^ n := Nat.add_le_add hQ'err hPserr
              _ = (1 + AC0ModPCircuit.size.listSumSize cs) * 2 ^ n := by ring
      | modPGate r₀ cs =>
          dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.depth] at hsz ⊢
          obtain ⟨Ps, hlen, hPsdeg, _, hPserr⟩ := hlist cs (by omega)
          obtain ⟨hMdeg, hMbool, hMeval⟩ := modPGate_exact_poly (p := p) r₀ Ps hPsdeg
          have hdeg_le : (p - 1) * (r * (p - 1)) ^ AC0ModPCircuit.depth.listMaxDepth cs ≤
              (r * (p - 1)) ^ (1 + AC0ModPCircuit.depth.listMaxDepth cs) := by
            rw [Nat.add_comm, pow_succ']
            exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hr)
          refine ⟨modPGatePoly (p := p) r₀ Ps, MultilinearPoly.degLe_mono hMdeg hdeg_le, hMbool, ?_⟩
          have hsub : (Finset.univ.filter fun x : Fin n → Bool =>
              MultilinearPoly.eval (modPGatePoly (p := p) r₀ Ps) (MultilinearPoly.boolVecToRing x) ≠
                MultilinearPoly.boolToRing ((AC0ModPCircuit.modPGate r₀ cs).eval x)) ⊆
              (Finset.univ.filter fun x : Fin n → Bool =>
                ∃ j : Fin cs.length,
                  MultilinearPoly.eval (Ps[j.val]'(hlen.symm ▸ j.isLt)) (MultilinearPoly.boolVecToRing x) ≠
                    MultilinearPoly.boolToRing ((cs[j.val]'j.isLt).eval x)) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_contra hno
            push Not at hno
            apply hx
            let bs : List Bool := cs.map (fun c => c.eval x)
            have hblen : bs.length = Ps.length := by simp [bs, hlen]
            have hmatch : ∀ j : Fin Ps.length,
                MultilinearPoly.eval (Ps[j.val]'j.isLt) (MultilinearPoly.boolVecToRing x) =
                  MultilinearPoly.boolToRing (bs[j.val]'(hblen.symm ▸ j.isLt)) := fun j => by
              have hm := hno ⟨j.val, hlen ▸ j.isLt⟩
              simpa [bs] using hm
            rw [hMeval x bs hblen hmatch]
            dsimp only [AC0ModPCircuit.eval]
            rw [AC0ModPCircuit.evalListCount_eq]
            have hcnt : bs.countP id = cs.countP (fun c => c.eval x) := by
              simp [bs, List.countP_map]
            rw [hcnt]
          have hle := Nat.mul_le_mul_left (p ^ r) (Finset.card_le_card hsub)
          calc p ^ r * _ ≤ AC0ModPCircuit.size.listSumSize cs * 2 ^ n := Nat.le_trans hle hPserr
            _ ≤ (1 + AC0ModPCircuit.size.listSumSize cs) * 2 ^ n :=
                Nat.mul_le_mul_right _ (by omega)

/-- **Smolensky's Main Approximation Theorem (`ac0ModP_approximated_by_low_deg_poly`):**
Every `AC0ModPCircuit p n` (`p` prime) of depth `d` and size `S` is approximated for any error
parameter `r ≥ 1` by a `{0, 1}`-valued multilinear polynomial `P` over `ZMod p` of total degree
`≤ (r * (p - 1)) ^ C.depth` (hence `≤ (2 * r * (p - 1)) ^ C.depth`), differing from `C` on at most
a `C.size / p ^ r` (hence `C.size / 2 ^ r`) fraction of `{0, 1}^n`. -/
theorem ac0ModP_approximated_by_low_deg_poly {n r : Nat} (hr : 1 ≤ r)
    (C : AC0ModPCircuit p n) :
    ∃ P : MultilinearPoly (ZMod p) n,
      P.degLe ((r * (p - 1)) ^ C.depth) ∧
      P.degLe ((2 * r * (p - 1)) ^ C.depth) ∧
      P.isBoolValued ∧
      p ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (C.eval x)).card ≤
        C.size * 2 ^ n ∧
      2 ^ r * (Finset.univ.filter fun x : Fin n → Bool =>
        MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing (C.eval x)).card ≤
        C.size * 2 ^ n := by
  obtain ⟨P, hdeg, hbool, herr⟩ := ac0ModP_approx_aux (p := p) hr C.size C (Nat.le_refl _)
  have h2le : r * (p - 1) ≤ 2 * r * (p - 1) := by
    have : r ≤ 2 * r := by omega
    exact Nat.mul_le_mul_right (p - 1) this
  have h2p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r
  refine ⟨P, hdeg, MultilinearPoly.degLe_mono hdeg (Nat.pow_le_pow_left h2le _), hbool, herr,
    Nat.le_trans (Nat.mul_le_mul_right _ h2p) herr⟩

end SmolenskyApprox

end PNP.ModularBoundedArith

