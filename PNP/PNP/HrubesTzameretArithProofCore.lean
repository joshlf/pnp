/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkowitzNC2DeterminantCore
import PNP.AlgebraicEquationalFregeDefs
import Mathlib.Data.Nat.Log

/-!
# Hrubeš–Tzameret Arithmetic Equational Proof Systems (`P_f` and `P_c`) & Matrix Algebra

This module formalizes the polynomial-identity equational proof systems **`P_f(R)`** (over
arithmetic formulas `AlgFormula R n`) and **`P_c(R)`** (over straight-line arithmetic DAG circuits
`AlgBuilder R n`) introduced by Pavel Hrubeš and Iddo Tzameret (*Short Proofs for the Determinant
Identities*, *SIAM J. Comput.* 44(2):340–383, 2015, doi:10.1137/130917788; *STOC* 2012,
doi:10.1145/2213977.2213998) over arbitrary commutative rings `[CommRing R]`:

1. **Arithmetic Formula Equational Proof System `P_f(R)` (`Section 1`):**
   - Equips `AlgFormula R n` with syntactic formula depth (`AlgFormula.depth`), proves
     `size ≤ 2^(depth + 1) - 1`, decidable structural equality `algFormulaEqb`, and substitution
     `AlgFormula.subst`.
   - Defines `PFProof R hyps lhs rhs` (explicit equational derivations of `lhs = rhs` from
     hypotheses `hyps` over `[CommRing R]` without Boolean axioms), Cook–Reckhow polynomial-time
     verifier `PFProof.checkBool`, unconditional `MvPolynomial` / `R`-algebra soundness
     (`PFProof.sound`, `PFProof.sound_toMvPoly`), substitution (`PFProof.subst`), and builder
     combinators (`PFBuilder`, `PFRes`, including linear-size derivations of `0 * f = 0`,
     `(-1) * f = -f`, and `f + (-1) * f = 0`).

2. **Arithmetic Circuit Equational Proof System `P_c(R)` (`Section 2`):**
   - Defines `PCProof R hyps lhs rhs` over well-formed straight-line `AlgBuilder R n` DAGs with
     syntactic wire-level ring axioms, gate congruence rules, and Cook–Reckhow verifier
     `PCProof.checkBool`.
   - Proves unconditional soundness (`PCProof.sound`, `PCProof.sound_toMvPoly`), compositional DAG
     substitution (`PCProof.subst`), and **bounded-depth formula unfolding** (`pcProof_to_pfProof`):
     any `PCProof` of gate/line size `S` and wire depth `≤ K` unfolds to a `PFProof` of size
     `O(S · 2^K)`.

3. **Balanced `O(log n)`-Depth Matrix Algebra, Trace Cyclicity, & Series Bounds (`Section 3`):**
   - Certifies DAG validity preservation (`algGatesValid`) across `BerkowitzNC2DeterminantCore`
     parallel builders and introduces `PCState`/`PCRes` compositional builders.
   - Proves `O(log L)`-depth `P_c(R)` summation laws for `emitBalSum` (`pcBalSum_congr`,
     `pcBalSum_add`, `pcBalSum_mul_left`, `pcBalSum_mul_right`, `pcBalSum_single`,
     `pcBalSum_zeroTail`, `pcBalSum_fubini`, `pcBalSum_perm`, `pcBalSum_append`), `O(log n)`-depth
     matrix algebra (`pcMatMulAssoc`, `pcMatMulLeftDistrib`, `pcMatMulRightDistrib`, `pcMatOneMul`,
     `pcMatMulOne`, `pcTraceMulComm`, `pcTracePowComm`), and polynomial-size `P_c(R)` /
     quasipolynomial-size `P_f(R)` proof bounds for matrix power-series truncation and Berkowitz
     circuit evaluation.
-/

namespace PNP.HrubesTzameretArithProofCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore (flatMatIdx)
open PNP.BerkowitzNC2Determinant
open PNP.AlgebraicEquationalFrege

/-! ## Section 1: Arithmetic Formula Proof System (`P_f(R)`) -/

/-- Syntactic AST depth of an `AlgFormula`: constants and variables have depth `0`. -/
def _root_.PNP.AlgebraicEquationalFrege.AlgFormula.depth {R : Type} {n : Nat} :
    AlgFormula R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .add f g => max f.depth g.depth + 1
  | .mul f g => max f.depth g.depth + 1
  | .neg f => f.depth + 1

/-- Every `AlgFormula` has AST size bounded exponentially by its depth:
`f.size ≤ 2 ^ (f.depth + 1) - 1`. -/
theorem algFormula_size_le_two_pow_depth_succ {R : Type} {n : Nat} :
    ∀ f : AlgFormula R n, f.size ≤ 2 ^ (f.depth + 1) - 1
  | .const _ | .var _ => by simp [AlgFormula.size, AlgFormula.depth]
  | .neg f => by
      have ih := algFormula_size_le_two_pow_depth_succ f
      have hpos : 1 ≤ 2 ^ (f.depth + 1) := Nat.one_le_two_pow
      simp only [AlgFormula.size, AlgFormula.depth]; rw [Nat.pow_succ]; omega
  | .add f g | .mul f g => by
      have ihf := algFormula_size_le_two_pow_depth_succ f
      have ihg := algFormula_size_le_two_pow_depth_succ g
      have hmf := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.le_max_left f.depth g.depth))
      have hmg := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.succ_le_succ (Nat.le_max_right f.depth g.depth))
      have h1 : 1 ≤ 2 ^ (f.depth + 1) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (g.depth + 1) := Nat.one_le_two_pow
      simp only [AlgFormula.size, AlgFormula.depth]; rw [Nat.pow_succ]; omega

/-- Corollary: `f.size ≤ 2 ^ (f.depth + 1)`. -/
theorem algFormula_size_le_two_pow {R : Type} {n : Nat} (f : AlgFormula R n) :
    f.size ≤ 2 ^ (f.depth + 1) :=
  Nat.le_trans (algFormula_size_le_two_pow_depth_succ f) (Nat.sub_le _ _)

/-- Decidable Boolean equality on `AlgFormula R n` given `[DecidableEq R]`. -/
def algFormulaEqb {R : Type} [DecidableEq R] {n : Nat} :
    AlgFormula R n → AlgFormula R n → Bool
  | .const a, .const b => decide (a = b)
  | .var i, .var j => decide (i = j)
  | .add f₁ g₁, .add f₂ g₂ => algFormulaEqb f₁ f₂ && algFormulaEqb g₁ g₂
  | .mul f₁ g₁, .mul f₂ g₂ => algFormulaEqb f₁ f₂ && algFormulaEqb g₁ g₂
  | .neg f₁, .neg f₂ => algFormulaEqb f₁ f₂
  | _, _ => false

/-- Correctness of `algFormulaEqb`: `algFormulaEqb f g = true ↔ f = g`. -/
theorem algFormulaEqb_eq_true_iff {R : Type} [DecidableEq R] {n : Nat} :
    ∀ f g : AlgFormula R n, algFormulaEqb f g = true ↔ f = g
  | .const a, .const b => by simp [algFormulaEqb]
  | .var i, .var j => by simp [algFormulaEqb]
  | .add f₁ g₁, .add f₂ g₂ => by
      simp [algFormulaEqb, algFormulaEqb_eq_true_iff f₁ f₂, algFormulaEqb_eq_true_iff g₁ g₂]
  | .mul f₁ g₁, .mul f₂ g₂ => by
      simp [algFormulaEqb, algFormulaEqb_eq_true_iff f₁ f₂, algFormulaEqb_eq_true_iff g₁ g₂]
  | .neg f₁, .neg f₂ => by simp [algFormulaEqb, algFormulaEqb_eq_true_iff f₁ f₂]
  | .const _, .var _ | .const _, .add _ _ | .const _, .mul _ _ | .const _, .neg _
  | .var _, .const _ | .var _, .add _ _ | .var _, .mul _ _ | .var _, .neg _
  | .add _ _, .const _ | .add _ _, .var _ | .add _ _, .mul _ _ | .add _ _, .neg _
  | .mul _ _, .const _ | .mul _ _, .var _ | .mul _ _, .add _ _ | .mul _ _, .neg _
  | .neg _, .const _ | .neg _, .var _ | .neg _, .add _ _ | .neg _, .mul _ _ => by
      simp [algFormulaEqb]

/-- Simultaneous variable substitution `x_v ↦ σ v` inside an `AlgFormula R k`. -/
def algFormulaSubst {R : Type} {k n : Nat}
    (σ : Fin k → AlgFormula R n) : AlgFormula R k → AlgFormula R n
  | .const c => .const c
  | .var v => σ v
  | .add f g => .add (algFormulaSubst σ f) (algFormulaSubst σ g)
  | .mul f g => .mul (algFormulaSubst σ f) (algFormulaSubst σ g)
  | .neg f => .neg (algFormulaSubst σ f)

/-- Evaluation semantics of `algFormulaSubst`: evaluating `(algFormulaSubst σ f)` at `x` equals
evaluating `f` at `fun v => (σ v).evalHom ι x`. -/
theorem algFormulaSubst_evalHom {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {k n : Nat}
    (σ : Fin k → AlgFormula R n) (f : AlgFormula R k) (x : Fin n → S) :
    (algFormulaSubst σ f).evalHom ι x = f.evalHom ι (fun v => (σ v).evalHom ι x) := by
  induction f with
  | const _ | var _ => rfl
  | add _ _ ihf ihg | mul _ _ ihf ihg => simp only [algFormulaSubst, AlgFormula.evalHom, ihf, ihg]
  | neg _ ihf => simp only [algFormulaSubst, AlgFormula.evalHom, ihf]

/-- AST size bound for `algFormulaSubst`: `(algFormulaSubst σ f).size ≤ f.size * S` when every
replacement formula satisfies `(σ v).size ≤ S`. -/
theorem algFormulaSubst_size_le {R : Type} {k n : Nat}
    (σ : Fin k → AlgFormula R n) (S : Nat) (hS : 1 ≤ S) (hσ : ∀ v, (σ v).size ≤ S) :
    ∀ f : AlgFormula R k, (algFormulaSubst σ f).size ≤ f.size * S
  | .const _ => by simp only [algFormulaSubst, AlgFormula.size, Nat.one_mul]; exact hS
  | .var v => by simp only [algFormulaSubst, AlgFormula.size, Nat.one_mul]; exact hσ v
  | .add f g | .mul f g => by
      have ihf := algFormulaSubst_size_le σ S hS hσ f
      have ihg := algFormulaSubst_size_le σ S hS hσ g
      simp only [algFormulaSubst, AlgFormula.size, Nat.add_mul, Nat.one_mul]; omega
  | .neg f => by
      have ihf := algFormulaSubst_size_le σ S hS hσ f
      simp only [algFormulaSubst, AlgFormula.size, Nat.add_mul, Nat.one_mul]; omega

/-- Ring-axiom substitution compatibility: `algFormulaSubst σ` sends an `AlgRingAx` schema to the
corresponding `AlgRingAx` schema over the target variables. -/
def algRingAxSubst {R : Type} {k n : Nat} (σ : Fin k → AlgFormula R n) :
    AlgRingAx R k → AlgRingAx R n
  | .addAssoc f g h => .addAssoc (algFormulaSubst σ f) (algFormulaSubst σ g) (algFormulaSubst σ h)
  | .addComm f g => .addComm (algFormulaSubst σ f) (algFormulaSubst σ g)
  | .zeroAdd f => .zeroAdd (algFormulaSubst σ f)
  | .addNeg f => .addNeg (algFormulaSubst σ f)
  | .mulAssoc f g h => .mulAssoc (algFormulaSubst σ f) (algFormulaSubst σ g) (algFormulaSubst σ h)
  | .mulComm f g => .mulComm (algFormulaSubst σ f) (algFormulaSubst σ g)
  | .oneMul f => .oneMul (algFormulaSubst σ f)
  | .leftDistrib f g h =>
      .leftDistrib (algFormulaSubst σ f) (algFormulaSubst σ g) (algFormulaSubst σ h)
  | .constAdd a b => .constAdd a b
  | .constMul a b => .constMul a b
  | .constNeg a => .constNeg a

/-- `algRingAxSubst` commutes with `AlgRingAx.lhs` and `AlgRingAx.rhs`. -/
theorem algRingAxSubst_lhs_rhs {R : Type} [CommRing R] {k n : Nat}
    (σ : Fin k → AlgFormula R n) (ax : AlgRingAx R k) :
    (algRingAxSubst σ ax).lhs = algFormulaSubst σ ax.lhs ∧
    (algRingAxSubst σ ax).rhs = algFormulaSubst σ ax.rhs := by
  cases ax <;> simp [algRingAxSubst, algFormulaSubst, AlgRingAx.lhs, AlgRingAx.rhs]

/-- Justification rules of the arithmetic formula proof system `P_f(R)` (without Boolean axioms). -/
inductive PFRule (R : Type) (n : Nat) : Type where
  | ringAx (ax : AlgRingAx R n)
  | refl (f : AlgFormula R n)
  | symm (i : Nat)
  | trans (i j : Nat)
  | congrAdd (i j : Nat)
  | congrMul (i j : Nat)
  | congrNeg (i : Nat)
  | hyp (idx : Nat)

/-- Single equational line `lhs = rhs` in a `P_f(R)` derivation. -/
structure PFLine (R : Type) (n : Nat) : Type where
  rule : PFRule R n
  lhs : AlgFormula R n
  rhs : AlgFormula R n

/-- Syntactic symbol size of a `PFLine`. -/
def PFLine.size {R : Type} {n : Nat} (l : PFLine R n) : Nat :=
  l.lhs.size + l.rhs.size + 1

/-- Local validity of a `PFLine` relative to hypotheses `hyps` and prior lines `prev`. -/
def PFLine.Valid {R : Type} [CommRing R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n))
    (prev : List (AlgFormula R n × AlgFormula R n))
    (l : PFLine R n) : Prop :=
  match l.rule with
  | .ringAx ax => l.lhs = ax.lhs ∧ l.rhs = ax.rhs
  | .refl f => l.lhs = f ∧ l.rhs = f
  | .symm i => ∃ _ : i < prev.length, l.lhs = prev[i].2 ∧ l.rhs = prev[i].1
  | .trans i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        prev[i].2 = prev[j].1 ∧ l.lhs = prev[i].1 ∧ l.rhs = prev[j].2
  | .congrAdd i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        l.lhs = (prev[i].1).add (prev[j].1) ∧ l.rhs = (prev[i].2).add (prev[j].2)
  | .congrMul i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        l.lhs = (prev[i].1).mul (prev[j].1) ∧ l.rhs = (prev[i].2).mul (prev[j].2)
  | .congrNeg i =>
      ∃ _ : i < prev.length, l.lhs = (prev[i].1).neg ∧ l.rhs = (prev[i].2).neg
  | .hyp idx =>
      ∃ _ : idx < hyps.length, l.lhs = hyps[idx].1 ∧ l.rhs = hyps[idx].2

private def optBool {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some a => f a
  | none => false

private theorem list_getElem?_eq_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : ∃ hi : i < xs.length, xs[i]'hi = x := by
  have hi : i < xs.length := by
    by_contra hc; rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h; cases h
  rw [List.getElem?_eq_getElem hi] at h
  exact ⟨hi, Option.some.inj h⟩

private theorem optBool_iff {α : Type} {o : Option α} {f : α → Bool} {P : α → Prop}
    (hf : ∀ a, f a = true ↔ P a) :
    optBool o f = true ↔ ∃ a, o = some a ∧ P a := by
  cases o with
  | none => simp [optBool]
  | some a => simp [optBool, hf]

private theorem optBool_lt_iff {α : Type} {xs : List α} {i : Nat}
    {f : α → Bool} {P : α → Prop} (hf : ∀ a, f a = true ↔ P a) :
    optBool xs[i]? f = true ↔ ∃ hi : i < xs.length, P (xs[i]'hi) := by
  rw [optBool_iff hf]
  constructor
  · rintro ⟨a, ha, hP⟩; obtain ⟨hi, rfl⟩ := list_getElem?_eq_some_lt ha; exact ⟨hi, hP⟩
  · rintro ⟨hi, hP⟩; exact ⟨xs[i]'hi, List.getElem?_eq_getElem hi, hP⟩

private theorem optBool2_lt_iff {α : Type} {xs : List α} {i j : Nat}
    {f : α → α → Bool} {P : α → α → Prop} (hf : ∀ a b, f a b = true ↔ P a b) :
    optBool xs[i]? (fun a => optBool xs[j]? (f a)) = true ↔
      ∃ hi : i < xs.length, ∃ hj : j < xs.length, P (xs[i]'hi) (xs[j]'hj) :=
  optBool_lt_iff (P := fun a => ∃ hj : j < xs.length, P a (xs[j]'hj))
    (fun a => optBool_lt_iff (hf a))

/-- Polynomial-time computable local checker for `PFLine.Valid`. -/
def PFLine.checkBool {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n))
    (prev : List (AlgFormula R n × AlgFormula R n))
    (l : PFLine R n) : Bool :=
  match l.rule with
  | .ringAx ax => algFormulaEqb l.lhs ax.lhs && algFormulaEqb l.rhs ax.rhs
  | .refl f => algFormulaEqb l.lhs f && algFormulaEqb l.rhs f
  | .symm i => optBool prev[i]? fun p => algFormulaEqb l.lhs p.2 && algFormulaEqb l.rhs p.1
  | .trans i j =>
      optBool prev[i]? fun p₁ => optBool prev[j]? fun p₂ =>
        algFormulaEqb p₁.2 p₂.1 && algFormulaEqb l.lhs p₁.1 && algFormulaEqb l.rhs p₂.2
  | .congrAdd i j =>
      optBool prev[i]? fun p₁ => optBool prev[j]? fun p₂ =>
        algFormulaEqb l.lhs (p₁.1.add p₂.1) && algFormulaEqb l.rhs (p₁.2.add p₂.2)
  | .congrMul i j =>
      optBool prev[i]? fun p₁ => optBool prev[j]? fun p₂ =>
        algFormulaEqb l.lhs (p₁.1.mul p₂.1) && algFormulaEqb l.rhs (p₁.2.mul p₂.2)
  | .congrNeg i => optBool prev[i]? fun p => algFormulaEqb l.lhs p.1.neg && algFormulaEqb l.rhs p.2.neg
  | .hyp idx => optBool hyps[idx]? fun h => algFormulaEqb l.lhs h.1 && algFormulaEqb l.rhs h.2

/-- Equivalence of `PFLine.checkBool` and `PFLine.Valid`. -/
theorem PFLine.checkBool_eq_true_iff {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n))
    (prev : List (AlgFormula R n × AlgFormula R n))
    (l : PFLine R n) :
    l.checkBool hyps prev = true ↔ l.Valid hyps prev := by
  cases hr : l.rule <;> rw [PFLine.checkBool, PFLine.Valid, hr] <;> dsimp only
  · simp [algFormulaEqb_eq_true_iff]
  · simp [algFormulaEqb_eq_true_iff]
  · exact optBool_lt_iff (P := fun p : AlgFormula R n × AlgFormula R n => l.lhs = p.2 ∧ l.rhs = p.1)
      (fun _ => by simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff])
  · exact optBool2_lt_iff (P := fun p₁ p₂ : AlgFormula R n × AlgFormula R n =>
        p₁.2 = p₂.1 ∧ l.lhs = p₁.1 ∧ l.rhs = p₂.2)
      (fun _ _ => by simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff, and_assoc])
  · exact optBool2_lt_iff (P := fun p₁ p₂ : AlgFormula R n × AlgFormula R n =>
        l.lhs = p₁.1.add p₂.1 ∧ l.rhs = p₁.2.add p₂.2)
      (fun _ _ => by simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff])
  · exact optBool2_lt_iff (P := fun p₁ p₂ : AlgFormula R n × AlgFormula R n =>
        l.lhs = p₁.1.mul p₂.1 ∧ l.rhs = p₁.2.mul p₂.2)
      (fun _ _ => by simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff])
  · exact optBool_lt_iff (P := fun p : AlgFormula R n × AlgFormula R n => l.lhs = p.1.neg ∧ l.rhs = p.2.neg)
      (fun _ => by simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff])
  · exact optBool_lt_iff (P := fun h : AlgFormula R n × AlgFormula R n => l.lhs = h.1 ∧ l.rhs = h.2)
      (fun _ => by simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff])

/-- Sequential validity of a `PFLine` list starting from `prev`. -/
def PFValid {R : Type} [CommRing R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) :
    List (AlgFormula R n × AlgFormula R n) → List (PFLine R n) → Prop
  | _, [] => True
  | prev, l :: ls => l.Valid hyps prev ∧ PFValid hyps (prev ++ [(l.lhs, l.rhs)]) ls

/-- Computable Boolean checker for `PFValid`. -/
def PFValid.checkBool {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) :
    List (AlgFormula R n × AlgFormula R n) → List (PFLine R n) → Bool
  | _, [] => true
  | prev, l :: ls => l.checkBool hyps prev && PFValid.checkBool hyps (prev ++ [(l.lhs, l.rhs)]) ls

/-- Equivalence of `PFValid.checkBool` and `PFValid`. -/
theorem PFValid.checkBool_eq_true_iff {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) :
    ∀ prev (ls : List (PFLine R n)),
      PFValid.checkBool hyps prev ls = true ↔ PFValid hyps prev ls
  | _, [] => by simp [PFValid.checkBool, PFValid]
  | prev, l :: ls => by
      simp [PFValid.checkBool, PFValid, PFLine.checkBool_eq_true_iff,
        PFValid.checkBool_eq_true_iff hyps (prev ++ [(l.lhs, l.rhs)]) ls]

/-- Appending two valid blocks of `PFLine`s preserves `PFValid`. -/
theorem pfValid_append {R : Type} [CommRing R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) :
    ∀ (prev : List (AlgFormula R n × AlgFormula R n)) (ls₁ ls₂ : List (PFLine R n)),
      PFValid hyps prev ls₁ →
      PFValid hyps (prev ++ ls₁.map fun l => (l.lhs, l.rhs)) ls₂ →
      PFValid hyps prev (ls₁ ++ ls₂)
  | _, [], _, _, h2 => by simpa using h2
  | prev, l :: ls₁, ls₂, ⟨hl, h1⟩, h2 => by
      refine ⟨hl, pfValid_append hyps (prev ++ [(l.lhs, l.rhs)]) ls₁ ls₂ h1 ?_⟩
      simpa [List.append_assoc] using h2

/-- Concrete **`P_f(R)` Proof (`PFProof`)**: an equational derivation of `lhs = rhs` from
hypotheses `hyps` over `[CommRing R]` without Boolean axioms. -/
structure PFProof (R : Type) [CommRing R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) (lhs rhs : AlgFormula R n) : Type where
  lines : List (PFLine R n)
  valid : PFValid hyps [] lines
  nonempty : lines ≠ []
  derives : (lines.getLast nonempty).lhs = lhs ∧ (lines.getLast nonempty).rhs = rhs

/-- Total syntactic symbol size of a `PFProof`. -/
def PFProof.size {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {lhs rhs : AlgFormula R n}
    (π : PFProof R hyps lhs rhs) : Nat :=
  (π.lines.map PFLine.size).sum + 1

/-- Cook–Reckhow polynomial-time proof verifier for `P_f(R)`. -/
def checkPFProof {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) (lhs rhs : AlgFormula R n)
    (lines : List (PFLine R n)) : Bool :=
  PFValid.checkBool hyps [] lines &&
  match lines.getLast? with
  | some l => algFormulaEqb l.lhs lhs && algFormulaEqb l.rhs rhs
  | none => false

/-- Building a verified `PFProof` from a passing `checkPFProof` trace. -/
def pfProofOfCheck {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) (lhs rhs : AlgFormula R n)
    (lines : List (PFLine R n)) (hc : checkPFProof hyps lhs rhs lines = true) :
    PFProof R hyps lhs rhs := by
  unfold checkPFProof at hc
  rw [Bool.and_eq_true] at hc
  have hval := (PFValid.checkBool_eq_true_iff hyps [] lines).mp hc.1
  cases hls : lines with
  | nil => simp [hls] at hc
  | cons a tl =>
      have hne : lines ≠ [] := by simp [hls]
      have hlast : lines.getLast? = some (lines.getLast hne) := by
        rw [List.getLast?_eq_some_getLast hne]
      have hc2 := hc.2
      rw [hlast] at hc2
      simp only [Bool.and_eq_true, algFormulaEqb_eq_true_iff] at hc2
      exact ⟨lines, hval, hne, hc2⟩

private theorem pfValid_sound_aux {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (hyps : List (AlgFormula R n × AlgFormula R n)) (x : Fin n → S)
    (hhyps : ∀ p ∈ hyps, p.1.evalHom ι x = p.2.evalHom ι x) :
    ∀ (ls : List (PFLine R n)) (prev : List (AlgFormula R n × AlgFormula R n)),
      (∀ p ∈ prev, p.1.evalHom ι x = p.2.evalHom ι x) → PFValid hyps prev ls →
      ∀ l ∈ ls, l.lhs.evalHom ι x = l.rhs.evalHom ι x
  | [], _, _, _, _, hl => False.elim (List.not_mem_nil hl)
  | l :: ls, prev, hprev, ⟨hvl, hvs⟩, l', hl' => by
      have hl_eq : l.lhs.evalHom ι x = l.rhs.evalHom ι x := by
        cases hr : l.rule <;> simp only [PFLine.Valid, hr] at hvl
        · rw [hvl.1, hvl.2]; exact AlgRingAx.evalHom_eq ι _ x
        · rw [hvl.1, hvl.2]
        · obtain ⟨hi, h1, h2⟩ := hvl; rw [h1, h2]; exact (hprev _ (List.getElem_mem hi)).symm
        · obtain ⟨hi, hj, hm, h1, h2⟩ := hvl; rw [h1, h2]
          exact (hprev _ (List.getElem_mem hi)).trans
            ((congrArg (fun f => f.evalHom ι x) hm).trans (hprev _ (List.getElem_mem hj)))
        · obtain ⟨hi, hj, h1, h2⟩ := hvl; rw [h1, h2]; dsimp only [AlgFormula.evalHom]
          rw [hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj)]
        · obtain ⟨hi, hj, h1, h2⟩ := hvl; rw [h1, h2]; dsimp only [AlgFormula.evalHom]
          rw [hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj)]
        · obtain ⟨hi, h1, h2⟩ := hvl; rw [h1, h2]; dsimp only [AlgFormula.evalHom]; rw [hprev _ (List.getElem_mem hi)]
        · obtain ⟨hidx, h1, h2⟩ := hvl; rw [h1, h2]; exact hhyps _ (List.getElem_mem hidx)
      rcases List.mem_cons.mp hl' with rfl | hmem
      · exact hl_eq
      · exact pfValid_sound_aux ι hyps x hhyps ls (prev ++ [(l.lhs, l.rhs)]) (fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hprev p hp1
          · obtain rfl := List.mem_singleton.mp hp2; exact hl_eq) hvs l' hmem

/-- **Unconditional Ring Soundness of `P_f(R)` (`PFProof.sound`):**
Over every commutative `R`-algebra `(S, ι)` and variable assignment `x : Fin n → S`, any `PFProof`
of `lhs = rhs` from `hyps` guarantees `lhs.evalHom ι x = rhs.evalHom ι x` whenever all `hyps`
hold at `(ι, x)`. -/
theorem PFProof.sound {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {lhs rhs : AlgFormula R n}
    (π : PFProof R hyps lhs rhs) (x : Fin n → S)
    (hhyps : ∀ p ∈ hyps, p.1.evalHom ι x = p.2.evalHom ι x) :
    lhs.evalHom ι x = rhs.evalHom ι x := by
  have hlast := pfValid_sound_aux ι hyps x hhyps π.lines []
    (fun _ h => False.elim (List.not_mem_nil h)) π.valid (π.lines.getLast π.nonempty)
    (List.getLast_mem π.nonempty)
  obtain ⟨hl, hr⟩ := π.derives; rwa [hl, hr] at hlast

/-- **Formal Polynomial Identity Soundness (`PFProof.sound_toMvPoly`):**
An assumption-free `PFProof R [] lhs rhs` establishes exact formal identity
`lhs.toMvPoly = rhs.toMvPoly` in `MvPolynomial (Fin n) R`. -/
theorem PFProof.sound_toMvPoly {R : Type} [CommRing R] {n : Nat} {lhs rhs : AlgFormula R n}
    (π : PFProof R [] lhs rhs) : lhs.toMvPoly = rhs.toMvPoly :=
  π.sound MvPolynomial.C MvPolynomial.X (fun _ h => False.elim (List.not_mem_nil h))

/-- Substitute formulas `σ : Fin k → AlgFormula R n` through a single `PFLine`. -/
def pfLineSubst {R : Type} {k n : Nat} (σ : Fin k → AlgFormula R n)
    (l : PFLine R k) : PFLine R n :=
  let r' : PFRule R n := match l.rule with
    | .ringAx ax => .ringAx (algRingAxSubst σ ax)
    | .refl f => .refl (algFormulaSubst σ f)
    | .symm i => .symm i | .trans i j => .trans i j
    | .congrAdd i j => .congrAdd i j | .congrMul i j => .congrMul i j
    | .congrNeg i => .congrNeg i | .hyp idx => .hyp idx
  { rule := r', lhs := algFormulaSubst σ l.lhs, rhs := algFormulaSubst σ l.rhs }

/-- Simultaneous substitution preserves `PFValid`. -/
theorem pfValid_subst {R : Type} [CommRing R] {k n : Nat} (σ : Fin k → AlgFormula R n)
    (hyps : List (AlgFormula R k × AlgFormula R k)) :
    ∀ (ls : List (PFLine R k)) (prev : List (AlgFormula R k × AlgFormula R k)),
      PFValid hyps prev ls →
      PFValid (hyps.map fun p => (algFormulaSubst σ p.1, algFormulaSubst σ p.2))
        (prev.map fun p => (algFormulaSubst σ p.1, algFormulaSubst σ p.2))
        (ls.map (pfLineSubst σ))
  | [], _, _ => trivial
  | l :: ls, prev, ⟨hvl, hvs⟩ => by
      have hvl' : (pfLineSubst σ l).Valid
          (hyps.map fun p => (algFormulaSubst σ p.1, algFormulaSubst σ p.2))
          (prev.map fun p => (algFormulaSubst σ p.1, algFormulaSubst σ p.2)) := by
        cases hr : l.rule <;> simp only [pfLineSubst, PFLine.Valid, hr] at hvl ⊢
        · obtain ⟨h1, h2⟩ := hvl; have ha := algRingAxSubst_lhs_rhs σ ‹_›
          rw [h1, h2, ha.1, ha.2]; exact ⟨rfl, rfl⟩
        · obtain ⟨h1, h2⟩ := hvl; rw [h1, h2]; exact ⟨rfl, rfl⟩
        · obtain ⟨hi, h1, h2⟩ := hvl; refine ⟨by simp [hi], ?_, ?_⟩ <;> simp [h1, h2]
        · obtain ⟨hi, hj, hm, h1, h2⟩ := hvl
          refine ⟨by simp [hi], by simp [hj], ?_, ?_, ?_⟩ <;> simp [hm, h1, h2]
        · obtain ⟨hi, hj, h1, h2⟩ := hvl
          refine ⟨by simp [hi], by simp [hj], ?_, ?_⟩ <;> simp [h1, h2, algFormulaSubst]
        · obtain ⟨hi, hj, h1, h2⟩ := hvl
          refine ⟨by simp [hi], by simp [hj], ?_, ?_⟩ <;> simp [h1, h2, algFormulaSubst]
        · obtain ⟨hi, h1, h2⟩ := hvl
          refine ⟨by simp [hi], ?_, ?_⟩ <;> simp [h1, h2, algFormulaSubst]
        · obtain ⟨hidx, h1, h2⟩ := hvl; refine ⟨by simp [hidx], ?_, ?_⟩ <;> simp [h1, h2]
      refine ⟨hvl', ?_⟩
      simpa [List.map_append, List.map_singleton, pfLineSubst] using
        pfValid_subst σ hyps ls (prev ++ [(l.lhs, l.rhs)]) hvs

/-- Compositional substitution on `PFProof` with multiplicative size bound `≤ π.size * S`. -/
def PFProof.subst {R : Type} [CommRing R] {k n : Nat}
    {hyps : List (AlgFormula R k × AlgFormula R k)} {lhs rhs : AlgFormula R k}
    (σ : Fin k → AlgFormula R n) (π : PFProof R hyps lhs rhs) :
    PFProof R (hyps.map fun p => (algFormulaSubst σ p.1, algFormulaSubst σ p.2))
      (algFormulaSubst σ lhs) (algFormulaSubst σ rhs) :=
  { lines := π.lines.map (pfLineSubst σ)
    valid := pfValid_subst σ hyps π.lines [] π.valid
    nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
    derives := by
      have hne : π.lines.map (pfLineSubst σ) ≠ [] := by
        intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
      rw [List.getLast_map]
      obtain ⟨hl, hr⟩ := π.derives
      simp [pfLineSubst, hl, hr] }

/-- Size bound for `PFProof.subst`: `(π.subst σ).size ≤ π.size * S` when each `σ v` has
size `≤ S` (`1 ≤ S`). -/
theorem PFProof.subst_size_le {R : Type} [CommRing R] {k n : Nat}
    {hyps : List (AlgFormula R k × AlgFormula R k)} {lhs rhs : AlgFormula R k}
    (σ : Fin k → AlgFormula R n) (S : Nat) (hS : 1 ≤ S) (hσ : ∀ v, (σ v).size ≤ S)
    (π : PFProof R hyps lhs rhs) : (π.subst σ).size ≤ π.size * S := by
  dsimp only [PFProof.subst, PFProof.size]
  have hmap : ((π.lines.map (pfLineSubst σ)).map PFLine.size).sum ≤ (π.lines.map PFLine.size).sum * S := by
    induction π.lines with
    | nil => simp
    | cons l _ ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have hl : (pfLineSubst σ l).size ≤ l.size * S := by
          dsimp only [pfLineSubst, PFLine.size]
          have h1 := algFormulaSubst_size_le σ S hS hσ l.lhs
          have h2 := algFormulaSubst_size_le σ S hS hσ l.rhs
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        omega
  rw [Nat.add_mul, Nat.one_mul]; omega

/-! ### Incremental Builder (`PFBuilder`, `PFRes`) and Equational Combinators -/

/-- Incremental builder accumulating valid `PFLine`s for hypotheses `hyps`. -/
structure PFBuilder (R : Type) [CommRing R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) : Type where
  lines : List (PFLine R n)
  valid : PFValid hyps [] lines

/-- Empty `PFBuilder`. -/
def PFBuilder.empty (R : Type) [CommRing R] {n : Nat}
    (hyps : List (AlgFormula R n × AlgFormula R n)) : PFBuilder R hyps :=
  ⟨[], trivial⟩

/-- Syntactic symbol count accumulated so far in a `PFBuilder`. -/
def PFBuilder.size {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) : Nat :=
  (b.lines.map PFLine.size).sum

/-- Prefix relation between two `PFBuilder` states. -/
def PFBuilder.IsPrefix {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b₁ b₂ : PFBuilder R hyps) : Prop :=
  ∃ tail, b₂.lines = b₁.lines ++ tail

/-- Reflexivity of `PFBuilder.IsPrefix`. -/
theorem PFBuilder.IsPrefix.refl {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) : b.IsPrefix b :=
  ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `PFBuilder.IsPrefix`. -/
theorem PFBuilder.IsPrefix.trans {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {b₁ b₂ b₃ : PFBuilder R hyps}
    (h12 : b₁.IsPrefix b₂) (h23 : b₂.IsPrefix b₃) : b₁.IsPrefix b₃ := by
  obtain ⟨t1, h1⟩ := h12; obtain ⟨t2, h2⟩ := h23
  exact ⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩

/-- Certificate that builder `b` contains `f = g` at line index `i`. -/
def PFBuilder.HasEq {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps)
    (i : Nat) (f g : AlgFormula R n) : Prop :=
  ∃ hi : i < b.lines.length, (b.lines[i]'hi).lhs = f ∧ (b.lines[i]'hi).rhs = g

/-- Monotonicity of `PFBuilder.HasEq` along `IsPrefix`. -/
theorem PFBuilder.HasEq.mono {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {b₁ b₂ : PFBuilder R hyps}
    (hp : b₁.IsPrefix b₂) {i : Nat} {f g : AlgFormula R n} (h : b₁.HasEq i f g) : b₂.HasEq i f g := by
  obtain ⟨tail, htail⟩ := hp; obtain ⟨hi, hl, hr⟩ := h
  have hi2 : i < b₂.lines.length := by rw [htail, List.length_append]; omega
  have he : b₂.lines[i]'hi2 = b₁.lines[i]'hi := by simp only [htail, List.getElem_append_left hi]
  exact ⟨hi2, by rw [he, hl], by rw [he, hr]⟩

/-- Result wrapper for an incremental `P_f(R)` derivation proving `f = g` within `bound` extra
symbols. -/
structure PFRes {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b₀ : PFBuilder R hyps)
    (f g : AlgFormula R n) (bound : Nat) : Type where
  b : PFBuilder R hyps
  idx : Nat
  pref : b₀.IsPrefix b
  size_le : b.size ≤ b₀.size + bound
  hasEq : b.HasEq idx f g

/-- Relax the symbol budget of a `PFRes`. -/
def PFRes.weaken {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {b₀ : PFBuilder R hyps}
    {f g : AlgFormula R n} {B₁ B₂ : Nat} (r : PFRes b₀ f g B₁) (hle : B₁ ≤ B₂) : PFRes b₀ f g B₂ :=
  ⟨r.b, r.idx, r.pref, Nat.le_trans r.size_le (Nat.add_le_add_left hle _), r.hasEq⟩

/-- Extract a finalized `PFProof` from a `PFRes`. -/
def PFRes.toProof {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {b₀ : PFBuilder R hyps}
    {f g : AlgFormula R n} {B : Nat} (r : PFRes b₀ f g B) : PFProof R hyps f g :=
  let refLine : PFLine R n := { rule := .refl g, lhs := g, rhs := g }
  let b1 : PFBuilder R hyps :=
    { lines := r.b.lines ++ [refLine]
      valid := pfValid_append hyps [] r.b.lines [refLine] r.b.valid (by simpa using ⟨⟨rfl, rfl⟩, trivial⟩) }
  let hi1 : r.idx < (b1.lines.map fun x => (x.lhs, x.rhs)).length := by
    obtain ⟨hi, _, _⟩ := r.hasEq; simp [b1, List.length_append]; omega
  let hj1 : r.b.lines.length < (b1.lines.map fun x => (x.lhs, x.rhs)).length := by simp [b1, List.length_append]
  let endLine : PFLine R n := { rule := .trans r.idx r.b.lines.length, lhs := f, rhs := g }
  let endValid : endLine.Valid hyps (b1.lines.map fun x => (x.lhs, x.rhs)) := by
    obtain ⟨hi, hl, hr⟩ := r.hasEq; let ps := b1.lines.map fun x => (x.lhs, x.rhs)
    have h1 : ps[r.idx]'hi1 = (f, g) := by
      dsimp only [ps]; rw [List.getElem_map]; simp only [b1, List.getElem_append_left hi, hl, hr]
    have h2 : ps[r.b.lines.length]'hj1 = (g, g) := by dsimp only [ps]; rw [List.getElem_map]; simp [b1, refLine]
    refine ⟨hi1, hj1, ?_, ?_, ?_⟩
    · change ps[r.idx].2 = ps[r.b.lines.length].1; rw [h1, h2]
    · change f = ps[r.idx].1; rw [h1]
    · change g = ps[r.b.lines.length].2; rw [h2]
  let allLines := b1.lines ++ [endLine]
  have hallNe : allLines ≠ [] := by simp [allLines, b1]
  { lines := allLines
    valid := pfValid_append hyps [] b1.lines [endLine] b1.valid (by simpa using ⟨endValid, trivial⟩)
    nonempty := hallNe
    derives := by rw [show allLines.getLast hallNe = endLine from List.getLast_append_singleton ..]; exact ⟨rfl, rfl⟩ }

/-- Push a validated `PFLine` onto a `PFBuilder`. -/
def pfPush {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (l : PFLine R n) (hl : l.Valid hyps (b.lines.map fun x => (x.lhs, x.rhs))) :
    PFRes b l.lhs l.rhs l.size :=
  let b' : PFBuilder R hyps :=
    { lines := b.lines ++ [l], valid := pfValid_append hyps [] b.lines [l] b.valid (by simpa using ⟨hl, trivial⟩) }
  ⟨b', b.lines.length, ⟨[l], rfl⟩,
    by dsimp only [b', PFBuilder.size]; rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton],
    ⟨by dsimp only [b']; rw [List.length_append, List.length_singleton]; omega, by simp [b'], by simp [b']⟩⟩

/-- Push any `AlgRingAx` onto a `PFBuilder`. -/
def pfRing {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (ax : AlgRingAx R n) : PFRes b ax.lhs ax.rhs (ax.lhs.size + ax.rhs.size + 1) :=
  pfPush b { rule := .ringAx ax, lhs := ax.lhs, rhs := ax.rhs } ⟨rfl, rfl⟩

/-- Push `(f + g) + h = f + (g + h)`. -/
def pfAddAssoc {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f g h : AlgFormula R n) :
    PFRes b ((f.add g).add h) (f.add (g.add h)) (2 * (f.size + g.size + h.size) + 7) :=
  (pfRing b (.addAssoc f g h)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `f + g = g + f`. -/
def pfAddComm {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f g : AlgFormula R n) : PFRes b (f.add g) (g.add f) (2 * (f.size + g.size) + 3) :=
  (pfRing b (.addComm f g)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `0 + f = f`. -/
def pfZeroAdd {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f : AlgFormula R n) : PFRes b ((AlgFormula.const 0).add f) f (2 * f.size + 3) :=
  (pfRing b (.zeroAdd f)).weaken (by simp only [AlgRingAx.rhs, AlgFormula.size]; omega)

/-- Push `f + (-f) = 0`. -/
def pfAddNeg {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f : AlgFormula R n) : PFRes b (f.add f.neg) (.const 0) (2 * f.size + 4) :=
  (pfRing b (.addNeg f)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `(f * g) * h = f * (g * h)`. -/
def pfMulAssoc {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f g h : AlgFormula R n) :
    PFRes b ((f.mul g).mul h) (f.mul (g.mul h)) (2 * (f.size + g.size + h.size) + 7) :=
  (pfRing b (.mulAssoc f g h)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `f * g = g * f`. -/
def pfMulComm {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f g : AlgFormula R n) : PFRes b (f.mul g) (g.mul f) (2 * (f.size + g.size) + 3) :=
  (pfRing b (.mulComm f g)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `1 * f = f`. -/
def pfOneMul {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f : AlgFormula R n) : PFRes b ((AlgFormula.const 1).mul f) f (2 * f.size + 3) :=
  (pfRing b (.oneMul f)).weaken (by simp only [AlgRingAx.rhs, AlgFormula.size]; omega)

/-- Push `f * (g + h) = f * g + f * h`. -/
def pfLeftDistrib {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f g h : AlgFormula R n) :
    PFRes b (f.mul (g.add h)) ((f.mul g).add (f.mul h)) (3 * f.size + 2 * (g.size + h.size) + 6) :=
  (pfRing b (.leftDistrib f g h)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `const a + const c = const (a + c)`. -/
def pfConstAdd {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (a c : R) : PFRes b ((AlgFormula.const a).add (.const c)) (.const (a + c)) 5 :=
  (pfRing b (.constAdd a c)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `const a * const c = const (a * c)`. -/
def pfConstMul {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (a c : R) : PFRes b ((AlgFormula.const a).mul (.const c)) (.const (a * c)) 5 :=
  (pfRing b (.constMul a c)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `-(const a) = const (-a)`. -/
def pfConstNeg {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (a : R) : PFRes b (AlgFormula.const a).neg (.const (-a)) 4 :=
  (pfRing b (.constNeg a)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push reflexivity `f = f`. -/
def pfRefl {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) (f : AlgFormula R n) :
    PFRes b f f (2 * f.size + 1) :=
  (pfPush b { rule := .refl f, lhs := f, rhs := f } ⟨rfl, rfl⟩).weaken (by simp [PFLine.size]; omega)

/-- Push symmetry `g = f` from `f = g`. -/
def pfSymm {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) {i : Nat}
    {f g : AlgFormula R n} (h : b.HasEq i f g) : PFRes b g f (g.size + f.size + 1) :=
  pfPush b { rule := .symm i, lhs := g, rhs := f }
    (by obtain ⟨hi, hl, hr⟩ := h; exact ⟨by simpa using hi, by simp [hr], by simp [hl]⟩)

/-- Push transitivity `f = h` from `f = g` and `g = h`. -/
def pfTrans {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) {i j : Nat}
    {f g h : AlgFormula R n} (h1 : b.HasEq i f g) (h2 : b.HasEq j g h) : PFRes b f h (f.size + h.size + 1) :=
  pfPush b { rule := .trans i j, lhs := f, rhs := h }
    (by obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
        exact ⟨by simpa using hi, by simpa using hj, by simp [hr1, hl2], by simp [hl1], by simp [hr2]⟩)

/-- Push addition congruence `f₁ + f₂ = g₁ + g₂`. -/
def pfCongrAdd {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) {i j : Nat}
    {f1 g1 f2 g2 : AlgFormula R n} (h1 : b.HasEq i f1 g1) (h2 : b.HasEq j f2 g2) :
    PFRes b (f1.add f2) (g1.add g2) (f1.size + f2.size + g1.size + g2.size + 3) :=
  (pfPush b { rule := .congrAdd i j, lhs := f1.add f2, rhs := g1.add g2 }
    (by obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
        exact ⟨by simpa using hi, by simpa using hj, by simp [hl1, hl2], by simp [hr1, hr2]⟩)).weaken
    (by simp [PFLine.size, AlgFormula.size]; omega)

/-- Push multiplication congruence `f₁ * f₂ = g₁ * g₂`. -/
def pfCongrMul {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) {i j : Nat}
    {f1 g1 f2 g2 : AlgFormula R n} (h1 : b.HasEq i f1 g1) (h2 : b.HasEq j f2 g2) :
    PFRes b (f1.mul f2) (g1.mul g2) (f1.size + f2.size + g1.size + g2.size + 3) :=
  (pfPush b { rule := .congrMul i j, lhs := f1.mul f2, rhs := g1.mul g2 }
    (by obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
        exact ⟨by simpa using hi, by simpa using hj, by simp [hl1, hl2], by simp [hr1, hr2]⟩)).weaken
    (by simp [PFLine.size, AlgFormula.size]; omega)

/-- Push negation congruence `-f = -g`. -/
def pfCongrNeg {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} (b : PFBuilder R hyps) {i : Nat}
    {f g : AlgFormula R n} (h : b.HasEq i f g) : PFRes b f.neg g.neg (f.size + g.size + 3) :=
  (pfPush b { rule := .congrNeg i, lhs := f.neg, rhs := g.neg }
    (by obtain ⟨hi, hl, hr⟩ := h; exact ⟨by simpa using hi, by simp [hl], by simp [hr]⟩)).weaken
    (by simp [PFLine.size, AlgFormula.size]; omega)

/-- Push hypothesis `hyps[idx].1 = hyps[idx].2`. -/
def pfHyp {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (idx : Nat) (hidx : idx < hyps.length) :
    PFRes b (hyps[idx]'hidx).1 (hyps[idx]'hidx).2 ((hyps[idx]'hidx).1.size + (hyps[idx]'hidx).2.size + 1) :=
  pfPush b { rule := .hyp idx, lhs := (hyps[idx]'hidx).1, rhs := (hyps[idx]'hidx).2 } ⟨hidx, rfl, rfl⟩

/-- Prefix-aware transitivity composition on `PFRes`. -/
def PFRes.thenTransP {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    {b₀ : PFBuilder R hyps} {f g h : AlgFormula R n} {B₁ B₂ : Nat} (r1 : PFRes b₀ f g B₁)
    (k : ∀ b : PFBuilder R hyps, b₀.IsPrefix b → PFRes b g h B₂) :
    PFRes b₀ f h (B₁ + B₂ + f.size + h.size + 1) :=
  let r2 := k r1.b r1.pref; let r3 := pfTrans r2.b (r1.hasEq.mono r2.pref) r2.hasEq
  ⟨r3.b, r3.idx, r1.pref.trans (r2.pref.trans r3.pref),
    by have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le; omega, r3.hasEq⟩

/-- Prefix-aware addition congruence on `PFRes`. -/
def pfCongrAddP {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    {b₀ : PFBuilder R hyps} {f1 g1 f2 g2 : AlgFormula R n} {B₁ B₂ : Nat} (r1 : PFRes b₀ f1 g1 B₁)
    (k2 : ∀ b : PFBuilder R hyps, b₀.IsPrefix b → PFRes b f2 g2 B₂) :
    PFRes b₀ (f1.add f2) (g1.add g2) (B₁ + B₂ + f1.size + f2.size + g1.size + g2.size + 3) :=
  let r2 := k2 r1.b r1.pref; let r3 := pfCongrAdd r2.b (r1.hasEq.mono r2.pref) r2.hasEq
  ⟨r3.b, r3.idx, r1.pref.trans (r2.pref.trans r3.pref),
    by have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le; omega, r3.hasEq⟩

/-- Prefix-aware multiplication congruence on `PFRes`. -/
def pfCongrMulP {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    {b₀ : PFBuilder R hyps} {f1 g1 f2 g2 : AlgFormula R n} {B₁ B₂ : Nat} (r1 : PFRes b₀ f1 g1 B₁)
    (k2 : ∀ b : PFBuilder R hyps, b₀.IsPrefix b → PFRes b f2 g2 B₂) :
    PFRes b₀ (f1.mul f2) (g1.mul g2) (B₁ + B₂ + f1.size + f2.size + g1.size + g2.size + 3) :=
  let r2 := k2 r1.b r1.pref; let r3 := pfCongrMul r2.b (r1.hasEq.mono r2.pref) r2.hasEq
  ⟨r3.b, r3.idx, r1.pref.trans (r2.pref.trans r3.pref),
    by have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le; omega, r3.hasEq⟩

/-- Symmetry combinator on `PFRes`. -/
def pfSymmM {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    {b₀ : PFBuilder R hyps} {f g : AlgFormula R n} {B : Nat} (r : PFRes b₀ f g B) :
    PFRes b₀ g f (B + g.size + f.size + 1) :=
  let r2 := pfSymm r.b r.hasEq
  ⟨r2.b, r2.idx, r.pref.trans r2.pref, by have s1 := r.size_le; have s2 := r2.size_le; omega, r2.hasEq⟩

/-- Derive `f + 0 = f` in linear size. -/
def pfAddZero {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f : AlgFormula R n) : PFRes b (f.add (.const 0)) f (12 * f.size + 16) :=
  ((pfAddComm b f (.const 0)).thenTransP fun b1 _ => pfZeroAdd b1 f).weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `(f + g) * h = f * h + g * h` in linear size. -/
def pfRightDistrib {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f g h : AlgFormula R n) :
    PFRes b ((f.add g).mul h) ((f.mul h).add (g.mul h)) (25 * (f.size + g.size + h.size) + 40) :=
  (((pfMulComm b (f.add g) h).thenTransP fun b1 _ => pfLeftDistrib b1 h f g).thenTransP
    fun b2 _ => pfCongrAddP (pfMulComm b2 h f) (fun b3 _ => pfMulComm b3 h g)).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Cancellation: from `x + z = y + z`, derive `x = y` in linear size. -/
def pfAddRightCancel {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) {i : Nat} {x y z : AlgFormula R n} (h : b.HasEq i (x.add z) (y.add z)) :
    PFRes b x y (100 * (x.size + y.size + z.size) + 200) :=
  let r1 := pfSymmM (pfAddZero b x)
  let r2 := r1.thenTransP fun b1 _ => pfCongrAddP (pfRefl b1 x) (fun b2 _ => pfSymmM (pfAddNeg b2 z))
  let r3 := r2.thenTransP fun b1 _ => pfSymmM (pfAddAssoc b1 x z z.neg)
  let r4 := r3.thenTransP fun b1 hp1 =>
    pfCongrAddP (⟨b1, i, PFBuilder.IsPrefix.refl b1, Nat.le_refl _, h.mono hp1⟩ : PFRes b1 (x.add z) (y.add z) 0)
      (fun b2 _ => pfRefl b2 z.neg)
  let r5 := r4.thenTransP fun b1 _ => pfAddAssoc b1 y z z.neg
  let r6 := r5.thenTransP fun b1 _ => pfCongrAddP (pfRefl b1 y) (fun b2 _ => pfAddNeg b2 z)
  (r6.thenTransP fun b1 _ => pfAddZero b1 y).weaken (by simp only [AlgFormula.size]; omega)

private theorem ht_add_budget {a b c x y z : Nat} (h1 : b ≤ a + x) (h2 : c ≤ b + y) (h3 : x + y ≤ z) :
    c ≤ a + z := by omega

/-- Derive `0 * f = 0` in linear size. -/
def pfZeroMul {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f : AlgFormula R n) :
    PFRes b ((AlgFormula.const 0).mul f) (.const 0) (350 * f.size + 1500) :=
  let zf := (AlgFormula.const (0 : R)).mul f
  have h00 : (0 : R) + 0 = 0 := add_zero 0
  let r0 := pfSymmM (pfConstAdd b (0 : R) 0)
  let r0' : PFRes b (.const 0) ((AlgFormula.const 0).add (.const 0)) 16 := by
    rw [h00] at r0; exact r0.weaken (by simp [AlgFormula.size])
  let req : PFRes b zf (((AlgFormula.const 0).add (.const 0)).mul f) (4 * f.size + 25) :=
    (pfCongrMulP r0' (fun b1 _ => pfRefl b1 f)).weaken (by dsimp only [AlgFormula.size]; omega)
  let rsum : PFRes b zf (zf.add zf) (35 * f.size + 180) :=
    (req.thenTransP fun b1 _ => pfRightDistrib b1 (.const 0) (.const 0) f).weaken
      (by dsimp only [zf, AlgFormula.size]; omega)
  let rpad : PFRes b (zf.add zf) ((AlgFormula.const 0).add zf) (50 * f.size + 220) :=
    ((pfSymmM rsum).thenTransP fun b1 _ => pfSymmM (pfZeroAdd b1 zf)).weaken
      (by dsimp only [zf, AlgFormula.size]; omega)
  let rcanc : PFRes rpad.b zf (.const 0) (200 * f.size + 700) :=
    (pfAddRightCancel rpad.b rpad.hasEq).weaken (by
      have h1 : zf.size = f.size + 2 := by dsimp only [zf, AlgFormula.size]; omega
      have h0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
      rw [h1, h0]; omega)
  ⟨rcanc.b, rcanc.idx, rpad.pref.trans rcanc.pref, ht_add_budget rpad.size_le rcanc.size_le (by omega), rcanc.hasEq⟩

/-- Derive `f + (-1) * f = 0` in linear size (crucial for unfolding `P_c` `.addNeg` into `P_f`). -/
def pfAddNegOneMul {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (b : PFBuilder R hyps) (f : AlgFormula R n) :
    PFRes b (f.add ((AlgFormula.const (-1)).mul f)) (.const 0) (450 * f.size + 1800) :=
  have hsum : (1 : R) + (-1) = 0 := add_neg_cancel 1
  let r1 := pfCongrAddP (pfSymmM (pfOneMul b f)) (fun b1 _ => pfRefl b1 ((AlgFormula.const (-1)).mul f))
  let r2 := r1.thenTransP fun b1 _ => pfSymmM (pfRightDistrib b1 (.const 1) (.const (-1)) f)
  let r3 := r2.thenTransP fun b1 _ => pfCongrMulP (pfConstAdd b1 1 (-1)) (fun b2 _ => pfRefl b2 f)
  let r4 := r3.thenTransP fun b1 _ => by rw [hsum]; exact pfZeroMul b1 f
  r4.weaken (by simp only [AlgFormula.size]; omega)

/-! ## Section 2: Arithmetic Circuit Equational Proof System (`P_c(R)`) -/

/-- Justification rules of the arithmetic circuit proof system `P_c(R)` operating over wire indices
in a shared straight-line DAG `AlgBuilder R n`. -/
inductive PCRule : Type where
  | refl
  | sameGate
  | symm (i : Nat)
  | trans (i j : Nat)
  | congrAdd (i j : Nat)
  | congrMul (i j : Nat)
  | addAssoc
  | addComm
  | zeroAdd
  | addNeg
  | mulAssoc
  | mulComm
  | oneMul
  | leftDistrib
  | constAdd
  | constMul
  | hyp (idx : Nat)
  deriving DecidableEq, Repr

/-- Single equational line `lhs = rhs` between wire indices `lhs, rhs : Nat` in `P_c(R)`. -/
structure PCLine : Type where
  rule : PCRule
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- Local validity of a `PCLine` relative to DAG `b`, hypotheses `hyps`, and prior lines `prev`. -/
def PCLine.Valid {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n)
    (hyps : List (Nat × Nat)) (prev : List (Nat × Nat)) (l : PCLine) : Prop :=
  l.lhs < b.gates.length ∧ l.rhs < b.gates.length ∧
  match l.rule with
  | .refl => l.lhs = l.rhs
  | .sameGate => b.gates[l.lhs]? = b.gates[l.rhs]?
  | .symm i => ∃ _ : i < prev.length, l.lhs = prev[i].2 ∧ l.rhs = prev[i].1
  | .trans i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        prev[i].2 = prev[j].1 ∧ l.lhs = prev[i].1 ∧ l.rhs = prev[j].2
  | .congrAdd i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        ∃ a₁ b₁ a₂ b₂,
          b.gates[l.lhs]? = some (.add a₁ b₁) ∧
          b.gates[l.rhs]? = some (.add a₂ b₂) ∧
          prev[i] = (a₁, a₂) ∧ prev[j] = (b₁, b₂)
  | .congrMul i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        ∃ a₁ b₁ a₂ b₂,
          b.gates[l.lhs]? = some (.mul a₁ b₁) ∧
          b.gates[l.rhs]? = some (.mul a₂ b₂) ∧
          prev[i] = (a₁, a₂) ∧ prev[j] = (b₁, b₂)
  | .addAssoc =>
      ∃ ab x y z yz,
        b.gates[l.lhs]? = some (.add ab z) ∧ b.gates[ab]? = some (.add x y) ∧
        b.gates[l.rhs]? = some (.add x yz) ∧ b.gates[yz]? = some (.add y z)
  | .addComm =>
      ∃ x y, b.gates[l.lhs]? = some (.add x y) ∧ b.gates[l.rhs]? = some (.add y x)
  | .zeroAdd =>
      ∃ z, b.gates[l.lhs]? = some (.add z l.rhs) ∧ b.gates[z]? = some (.const 0)
  | .addNeg =>
      ∃ x mx m1,
        b.gates[l.lhs]? = some (.add x mx) ∧ b.gates[mx]? = some (.mul m1 x) ∧
        b.gates[m1]? = some (.const (-1)) ∧ b.gates[l.rhs]? = some (.const 0)
  | .mulAssoc =>
      ∃ ab x y z yz,
        b.gates[l.lhs]? = some (.mul ab z) ∧ b.gates[ab]? = some (.mul x y) ∧
        b.gates[l.rhs]? = some (.mul x yz) ∧ b.gates[yz]? = some (.mul y z)
  | .mulComm =>
      ∃ x y, b.gates[l.lhs]? = some (.mul x y) ∧ b.gates[l.rhs]? = some (.mul y x)
  | .oneMul =>
      ∃ o, b.gates[l.lhs]? = some (.mul o l.rhs) ∧ b.gates[o]? = some (.const 1)
  | .leftDistrib =>
      ∃ x yz y z xy xz,
        b.gates[l.lhs]? = some (.mul x yz) ∧ b.gates[yz]? = some (.add y z) ∧
        b.gates[l.rhs]? = some (.add xy xz) ∧
        b.gates[xy]? = some (.mul x y) ∧ b.gates[xz]? = some (.mul x z)
  | .constAdd =>
      ∃ u v x y,
        b.gates[l.lhs]? = some (.add u v) ∧ b.gates[u]? = some (.const x) ∧
        b.gates[v]? = some (.const y) ∧ b.gates[l.rhs]? = some (.const (x + y))
  | .constMul =>
      ∃ u v x y,
        b.gates[l.lhs]? = some (.mul u v) ∧ b.gates[u]? = some (.const x) ∧
        b.gates[v]? = some (.const y) ∧ b.gates[l.rhs]? = some (.const (x * y))
  | .hyp idx =>
      ∃ _ : idx < hyps.length, l.lhs = hyps[idx].1 ∧ l.rhs = hyps[idx].2

private theorem optBool_mp {α : Type} {o : Option α} {f : α → Bool}
    (h : optBool o f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private def gateAdd? {R : Type} {n : Nat} : AlgGate R n → Option (Nat × Nat)
  | .add x y => some (x, y) | _ => none

private def gateMul? {R : Type} {n : Nat} : AlgGate R n → Option (Nat × Nat)
  | .mul x y => some (x, y) | _ => none

private def gateConst? {R : Type} {n : Nat} : AlgGate R n → Option R
  | .const c => some c | _ => none

private def optWire {R α : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat)
    (p : AlgGate R n → Option α) (f : α → Bool) : Bool :=
  optBool b.gates[w]? fun g => optBool (p g) f

private theorem optWireAdd_mp {R : Type} {n : Nat} {b : AlgBuilder R n} {w : Nat}
    {f : Nat × Nat → Bool} (h : optWire b w gateAdd? f = true) :
    ∃ x y, b.gates[w]? = some (.add x y) ∧ f (x, y) = true := by
  obtain ⟨g, hg, h1⟩ := optBool_mp h; obtain ⟨p, hp, h2⟩ := optBool_mp h1
  cases g <;> simp [gateAdd?] at hp; subst hp; exact ⟨_, _, hg, h2⟩

private theorem optWireMul_mp {R : Type} {n : Nat} {b : AlgBuilder R n} {w : Nat}
    {f : Nat × Nat → Bool} (h : optWire b w gateMul? f = true) :
    ∃ x y, b.gates[w]? = some (.mul x y) ∧ f (x, y) = true := by
  obtain ⟨g, hg, h1⟩ := optBool_mp h; obtain ⟨p, hp, h2⟩ := optBool_mp h1
  cases g <;> simp [gateMul?] at hp; subst hp; exact ⟨_, _, hg, h2⟩

private theorem optWireConst_mp {R : Type} {n : Nat} {b : AlgBuilder R n} {w : Nat}
    {f : R → Bool} (h : optWire b w gateConst? f = true) :
    ∃ c, b.gates[w]? = some (.const c) ∧ f c = true := by
  obtain ⟨g, hg, h1⟩ := optBool_mp h; obtain ⟨c, hp, h2⟩ := optBool_mp h1
  cases g <;> simp [gateConst?] at hp; subst hp; exact ⟨_, hg, h2⟩

/-- Polynomial-time computable local checker for `PCLine.Valid`. -/
def PCLine.checkBool {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (b : AlgBuilder R n) (hyps : List (Nat × Nat)) (prev : List (Nat × Nat)) (l : PCLine) : Bool :=
  decide (l.lhs < b.gates.length) && decide (l.rhs < b.gates.length) &&
  match l.rule with
  | .refl => decide (l.lhs = l.rhs)
  | .sameGate => decide (b.gates[l.lhs]? = b.gates[l.rhs]?)
  | .symm i => optBool prev[i]? fun p => decide (l.lhs = p.2) && decide (l.rhs = p.1)
  | .trans i j => optBool prev[i]? fun p₁ => optBool prev[j]? fun p₂ =>
      decide (p₁.2 = p₂.1) && decide (l.lhs = p₁.1) && decide (l.rhs = p₂.2)
  | .congrAdd i j => optBool prev[i]? fun p₁ => optBool prev[j]? fun p₂ =>
      optWire b l.lhs gateAdd? fun (a₁, b₁) => optWire b l.rhs gateAdd? fun (a₂, b₂) =>
        decide (p₁ = (a₁, a₂)) && decide (p₂ = (b₁, b₂))
  | .congrMul i j => optBool prev[i]? fun p₁ => optBool prev[j]? fun p₂ =>
      optWire b l.lhs gateMul? fun (a₁, b₁) => optWire b l.rhs gateMul? fun (a₂, b₂) =>
        decide (p₁ = (a₁, a₂)) && decide (p₂ = (b₁, b₂))
  | .addAssoc => optWire b l.lhs gateAdd? fun (ab, z) => optWire b l.rhs gateAdd? fun (x, yz) =>
      optWire b ab gateAdd? fun (x', y) => optWire b yz gateAdd? fun (y', z') =>
        decide (x = x') && decide (y = y') && decide (z = z')
  | .addComm => optWire b l.lhs gateAdd? fun (x, y) => optWire b l.rhs gateAdd? fun (y', x') =>
      decide (x = x') && decide (y = y')
  | .zeroAdd => optWire b l.lhs gateAdd? fun (z, r') =>
      decide (l.rhs = r') && optWire b z gateConst? fun c => decide (c = 0)
  | .addNeg => optWire b l.lhs gateAdd? fun (x, mx) => optWire b l.rhs gateConst? fun c0 =>
      decide (c0 = 0) && optWire b mx gateMul? fun (m1, x') =>
        decide (x = x') && optWire b m1 gateConst? fun c1 => decide (c1 = -1)
  | .mulAssoc => optWire b l.lhs gateMul? fun (ab, z) => optWire b l.rhs gateMul? fun (x, yz) =>
      optWire b ab gateMul? fun (x', y) => optWire b yz gateMul? fun (y', z') =>
        decide (x = x') && decide (y = y') && decide (z = z')
  | .mulComm => optWire b l.lhs gateMul? fun (x, y) => optWire b l.rhs gateMul? fun (y', x') =>
      decide (x = x') && decide (y = y')
  | .oneMul => optWire b l.lhs gateMul? fun (o, r') =>
      decide (l.rhs = r') && optWire b o gateConst? fun c => decide (c = 1)
  | .leftDistrib => optWire b l.lhs gateMul? fun (x, yz) => optWire b l.rhs gateAdd? fun (xy, xz) =>
      optWire b yz gateAdd? fun (y, z) => optWire b xy gateMul? fun (x₁, y') =>
      optWire b xz gateMul? fun (x₂, z') =>
        decide (x = x₁) && decide (x = x₂) && decide (y = y') && decide (z = z')
  | .constAdd => optWire b l.lhs gateAdd? fun (u, v) => optWire b l.rhs gateConst? fun s =>
      optWire b u gateConst? fun x => optWire b v gateConst? fun y => decide (x + y = s)
  | .constMul => optWire b l.lhs gateMul? fun (u, v) => optWire b l.rhs gateConst? fun p =>
      optWire b u gateConst? fun x => optWire b v gateConst? fun y => decide (x * y = p)
  | .hyp idx => optBool hyps[idx]? fun h => decide (l.lhs = h.1) && decide (l.rhs = h.2)

/-- Soundness of `PCLine.checkBool` (`checkBool = true → Valid`). -/
theorem PCLine.valid_of_checkBool {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (b : AlgBuilder R n) (hyps : List (Nat × Nat)) (prev : List (Nat × Nat)) (l : PCLine)
    (hc : l.checkBool b hyps prev = true) : l.Valid b hyps prev := by
  unfold PCLine.checkBool at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1.1, hc.1.2, ?_⟩; have hb := hc.2
  cases hrule : l.rule <;> rw [hrule] at hb <;> dsimp only at hb ⊢
  · simpa [PCLine.Valid, hrule] using hb
  · simpa [PCLine.Valid, hrule] using hb
  · obtain ⟨p, hpi, hp⟩ := optBool_mp hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hi, hpi'⟩ := list_getElem?_eq_some_lt hpi; exact ⟨hi, hpi' ▸ hp.1, hpi' ▸ hp.2⟩
  · obtain ⟨p₁, hpi, hb⟩ := optBool_mp hb; obtain ⟨p₂, hpj, hp⟩ := optBool_mp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hi, hpi'⟩ := list_getElem?_eq_some_lt hpi; obtain ⟨hj, hpj'⟩ := list_getElem?_eq_some_lt hpj
    exact ⟨hi, hj, hpi' ▸ hpj' ▸ hp.1.1, hpi' ▸ hp.1.2, hpj' ▸ hp.2⟩
  · obtain ⟨p₁, hpi, hb1⟩ := optBool_mp hb; obtain ⟨p₂, hpj, hb2⟩ := optBool_mp hb1
    obtain ⟨a₁, b₁, hgl, hb3⟩ := optWireAdd_mp hb2; obtain ⟨a₂, b₂, hgr, hb4⟩ := optWireAdd_mp hb3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb4
    obtain ⟨hi, hpi'⟩ := list_getElem?_eq_some_lt hpi; obtain ⟨hj, hpj'⟩ := list_getElem?_eq_some_lt hpj
    exact ⟨hi, hj, a₁, b₁, a₂, b₂, hgl, hgr, hpi' ▸ hb4.1, hpj' ▸ hb4.2⟩
  · obtain ⟨p₁, hpi, hb1⟩ := optBool_mp hb; obtain ⟨p₂, hpj, hb2⟩ := optBool_mp hb1
    obtain ⟨a₁, b₁, hgl, hb3⟩ := optWireMul_mp hb2; obtain ⟨a₂, b₂, hgr, hb4⟩ := optWireMul_mp hb3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb4
    obtain ⟨hi, hpi'⟩ := list_getElem?_eq_some_lt hpi; obtain ⟨hj, hpj'⟩ := list_getElem?_eq_some_lt hpj
    exact ⟨hi, hj, a₁, b₁, a₂, b₂, hgl, hgr, hpi' ▸ hb4.1, hpj' ▸ hb4.2⟩
  · obtain ⟨ab, z, hgl, hb1⟩ := optWireAdd_mp hb; obtain ⟨x, yz, hgr, hb2⟩ := optWireAdd_mp hb1
    obtain ⟨x', y, hga, hb3⟩ := optWireAdd_mp hb2; obtain ⟨y', z', hgb, hb4⟩ := optWireAdd_mp hb3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb4; rcases hb4 with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨ab, x, y, z, yz, hgl, hga, hgr, hgb⟩
  · obtain ⟨x, y, hgl, hb1⟩ := optWireAdd_mp hb; obtain ⟨y', x', hgr, hb2⟩ := optWireAdd_mp hb1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2; rcases hb2 with ⟨rfl, rfl⟩; exact ⟨x, y, hgl, hgr⟩
  · obtain ⟨z, r', hgl, hb1⟩ := optWireAdd_mp hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
    rcases hb1 with ⟨rfl, hz⟩; obtain ⟨c, hgz, hc0⟩ := optWireConst_mp hz
    simp only [decide_eq_true_eq] at hc0; subst hc0; exact ⟨z, hgl, hgz⟩
  · obtain ⟨x, mx, hgl, hb1⟩ := optWireAdd_mp hb; obtain ⟨c0, hgr, hb2⟩ := optWireConst_mp hb1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2; rcases hb2 with ⟨rfl, hmx⟩
    obtain ⟨m1, x', hgmx, hb3⟩ := optWireMul_mp hmx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb3
    rcases hb3 with ⟨rfl, hm1⟩; obtain ⟨c1, hgm1, hc1⟩ := optWireConst_mp hm1
    simp only [decide_eq_true_eq] at hc1; subst hc1; exact ⟨x, mx, m1, hgl, hgmx, hgm1, hgr⟩
  · obtain ⟨ab, z, hgl, hb1⟩ := optWireMul_mp hb; obtain ⟨x, yz, hgr, hb2⟩ := optWireMul_mp hb1
    obtain ⟨x', y, hga, hb3⟩ := optWireMul_mp hb2; obtain ⟨y', z', hgb, hb4⟩ := optWireMul_mp hb3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb4; rcases hb4 with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨ab, x, y, z, yz, hgl, hga, hgr, hgb⟩
  · obtain ⟨x, y, hgl, hb1⟩ := optWireMul_mp hb; obtain ⟨y', x', hgr, hb2⟩ := optWireMul_mp hb1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2; rcases hb2 with ⟨rfl, rfl⟩; exact ⟨x, y, hgl, hgr⟩
  · obtain ⟨o, r', hgl, hb1⟩ := optWireMul_mp hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
    rcases hb1 with ⟨rfl, ho⟩; obtain ⟨c, hgo, hc⟩ := optWireConst_mp ho
    simp only [decide_eq_true_eq] at hc; subst hc; exact ⟨o, hgl, hgo⟩
  · obtain ⟨x, yz, hgl, hb1⟩ := optWireMul_mp hb; obtain ⟨xy, xz, hgr, hb2⟩ := optWireAdd_mp hb1
    obtain ⟨y, z, hgy, hb3⟩ := optWireAdd_mp hb2; obtain ⟨x₁, y', hgx1, hb4⟩ := optWireMul_mp hb3
    obtain ⟨x₂, z', hgx2, hb5⟩ := optWireMul_mp hb4; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb5
    rcases hb5 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, yz, y, z, xy, xz, hgl, hgy, hgr, hgx1, hgx2⟩
  · obtain ⟨u, v, hgl, hb1⟩ := optWireAdd_mp hb; obtain ⟨s, hgr, hb2⟩ := optWireConst_mp hb1
    obtain ⟨x, hgu, hb3⟩ := optWireConst_mp hb2; obtain ⟨y, hgv, hb4⟩ := optWireConst_mp hb3
    simp only [decide_eq_true_eq] at hb4; subst hb4; exact ⟨u, v, x, y, hgl, hgu, hgv, hgr⟩
  · obtain ⟨u, v, hgl, hb1⟩ := optWireMul_mp hb; obtain ⟨p, hgr, hb2⟩ := optWireConst_mp hb1
    obtain ⟨x, hgu, hb3⟩ := optWireConst_mp hb2; obtain ⟨y, hgv, hb4⟩ := optWireConst_mp hb3
    simp only [decide_eq_true_eq] at hb4; subst hb4; exact ⟨u, v, x, y, hgl, hgu, hgv, hgr⟩
  · obtain ⟨h, hhi, hp⟩ := optBool_mp hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hidx, hhi'⟩ := list_getElem?_eq_some_lt hhi; exact ⟨hidx, hhi' ▸ hp.1, hhi' ▸ hp.2⟩

/-- Sequential validity of a `PCLine` list on DAG `b`. -/
def PCValid {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n) (hyps : List (Nat × Nat)) :
    List (Nat × Nat) → List PCLine → Prop
  | _, [] => True
  | prev, l :: ls => l.Valid b hyps prev ∧ PCValid b hyps (prev ++ [(l.lhs, l.rhs)]) ls

/-- Computable Boolean checker for `PCValid`. -/
def PCValid.checkBool {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (b : AlgBuilder R n) (hyps : List (Nat × Nat)) :
    List (Nat × Nat) → List PCLine → Bool
  | _, [] => true
  | prev, l :: ls => l.checkBool b hyps prev && PCValid.checkBool b hyps (prev ++ [(l.lhs, l.rhs)]) ls

/-- Soundness of `PCValid.checkBool`. -/
theorem PCValid.valid_of_checkBool {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (b : AlgBuilder R n) (hyps : List (Nat × Nat)) :
    ∀ prev ls, PCValid.checkBool b hyps prev ls = true → PCValid b hyps prev ls
  | _, [], _ => trivial
  | prev, l :: ls, hc => by
      simp only [PCValid.checkBool, Bool.and_eq_true] at hc
      exact ⟨l.valid_of_checkBool b hyps prev hc.1,
        PCValid.valid_of_checkBool b hyps (prev ++ [(l.lhs, l.rhs)]) ls hc.2⟩

/-- Appending two valid `PCLine` lists preserves `PCValid`. -/
theorem pcValid_append {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n)
    (hyps : List (Nat × Nat)) :
    ∀ (prev : List (Nat × Nat)) (ls₁ ls₂ : List PCLine),
      PCValid b hyps prev ls₁ →
      PCValid b hyps (prev ++ ls₁.map fun l => (l.lhs, l.rhs)) ls₂ →
      PCValid b hyps prev (ls₁ ++ ls₂)
  | _, [], _, _, h2 => by simpa using h2
  | prev, l :: ls₁, ls₂, ⟨hl, h1⟩, h2 => by
      refine ⟨hl, pcValid_append b hyps (prev ++ [(l.lhs, l.rhs)]) ls₁ ls₂ h1 ?_⟩
      simpa [List.append_assoc] using h2

/-- `PCLine.Valid` is preserved when `b` is extended to `b'` via `AlgBuilder.IsPrefix`. -/
theorem PCLine.Valid.mono {R : Type} [CommRing R] {n : Nat} {b b' : AlgBuilder R n}
    (hp : b.IsPrefix b') {hyps prev} {l : PCLine} (h : l.Valid b hyps prev) : l.Valid b' hyps prev := by
  obtain ⟨extra, he⟩ := hp
  have hlen : b.gates.length ≤ b'.gates.length := by rw [he, List.length_append]; omega
  have hget : ∀ {w : Nat} {g : AlgGate R n}, b.gates[w]? = some g → b'.gates[w]? = some g := fun {w _} hwg => by
    have hlt : w < b.gates.length := by
      by_contra hc; rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hwg; cases hwg
    rw [he, List.getElem?_append_left hlt]; exact hwg
  rcases h with ⟨hl, hr, hbody⟩
  refine ⟨Nat.lt_of_lt_of_le hl hlen, Nat.lt_of_lt_of_le hr hlen, ?_⟩
  cases hru : l.rule <;> simp only [hru] at hbody ⊢
  · exact hbody
  · rw [he, List.getElem?_append_left hl, List.getElem?_append_left hr]; exact hbody
  · exact hbody
  · exact hbody
  · obtain ⟨hi, hj, a₁, b₁, a₂, b₂, h1, h2, h3, h4⟩ := hbody
    exact ⟨hi, hj, a₁, b₁, a₂, b₂, hget h1, hget h2, h3, h4⟩
  · obtain ⟨hi, hj, a₁, b₁, a₂, b₂, h1, h2, h3, h4⟩ := hbody
    exact ⟨hi, hj, a₁, b₁, a₂, b₂, hget h1, hget h2, h3, h4⟩
  · obtain ⟨ab, x, y, z, yz, h1, h2, h3, h4⟩ := hbody
    exact ⟨ab, x, y, z, yz, hget h1, hget h2, hget h3, hget h4⟩
  · obtain ⟨x, y, h1, h2⟩ := hbody; exact ⟨x, y, hget h1, hget h2⟩
  · obtain ⟨z, h1, h2⟩ := hbody; exact ⟨z, hget h1, hget h2⟩
  · obtain ⟨x, mx, m1, h1, h2, h3, h4⟩ := hbody; exact ⟨x, mx, m1, hget h1, hget h2, hget h3, hget h4⟩
  · obtain ⟨ab, x, y, z, yz, h1, h2, h3, h4⟩ := hbody
    exact ⟨ab, x, y, z, yz, hget h1, hget h2, hget h3, hget h4⟩
  · obtain ⟨x, y, h1, h2⟩ := hbody; exact ⟨x, y, hget h1, hget h2⟩
  · obtain ⟨o, h1, h2⟩ := hbody; exact ⟨o, hget h1, hget h2⟩
  · obtain ⟨x, yz, y, z, xy, xz, h1, h2, h3, h4, h5⟩ := hbody
    exact ⟨x, yz, y, z, xy, xz, hget h1, hget h2, hget h3, hget h4, hget h5⟩
  · obtain ⟨u, v, x, y, h1, h2, h3, h4⟩ := hbody; exact ⟨u, v, x, y, hget h1, hget h2, hget h3, hget h4⟩
  · obtain ⟨u, v, x, y, h1, h2, h3, h4⟩ := hbody; exact ⟨u, v, x, y, hget h1, hget h2, hget h3, hget h4⟩
  · exact hbody

/-- `PCValid` is preserved when `b` is extended via `AlgBuilder.IsPrefix`. -/
theorem PCValid.mono {R : Type} [CommRing R] {n : Nat} {b b' : AlgBuilder R n}
    (hp : b.IsPrefix b') {hyps : List (Nat × Nat)} :
    ∀ {prev ls}, PCValid b hyps prev ls → PCValid b' hyps prev ls
  | _, [], _ => trivial
  | _, _ :: _, ⟨hl, htl⟩ => ⟨hl.mono hp, htl.mono hp⟩

/-- Concrete **`P_c(R)` Proof (`PCProof`)**: an equational derivation of wire equality `lhs = rhs`
from wire hypotheses `hyps` over an acyclic straight-line algebraic DAG `b : AlgBuilder R n`. -/
structure PCProof (R : Type) [CommRing R] (n : Nat)
    (hyps : List (Nat × Nat)) (lhs rhs : Nat) : Type where
  b : AlgBuilder R n
  wf : algGatesValid 0 b.gates = true
  lhs_lt : lhs < b.gates.length
  rhs_lt : rhs < b.gates.length
  hyps_lt : ∀ p ∈ hyps, p.1 < b.gates.length ∧ p.2 < b.gates.length
  lines : List PCLine
  valid : PCValid b hyps [] lines
  nonempty : lines ≠ []
  derives : (lines.getLast nonempty).lhs = lhs ∧ (lines.getLast nonempty).rhs = rhs

/-- Total syntactic size (`b.gates.length + lines.length + 1`) of a `PCProof`. -/
def PCProof.size {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) : Nat :=
  π.b.gates.length + π.lines.length + 1

/-- Number of gates in the underlying DAG of `π`. -/
def PCProof.numGates {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) : Nat :=
  π.b.gates.length

/-- Number of derivation lines in `π`. -/
def PCProof.numLines {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) : Nat :=
  π.lines.length

/-- Maximum syntactic gate depth across all gates `< π.b.gates.length`. -/
def PCProof.maxDepth {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) : Nat :=
  (evalGateDepths [] π.b.gates).foldl max 0

/-- Maximum formal syntactic degree across all gates `< π.b.gates.length`. -/
def PCProof.maxDegree {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) : Nat :=
  (evalGateDegs [] π.b.gates).foldl max 0

/-- Cook–Reckhow polynomial-time proof verifier for `P_c(R)`. -/
def checkPCProof {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (b : AlgBuilder R n) (hyps : List (Nat × Nat)) (lhs rhs : Nat)
    (lines : List PCLine) : Bool :=
  algGatesValid 0 b.gates &&
  decide (lhs < b.gates.length) &&
  decide (rhs < b.gates.length) &&
  hyps.all (fun p => decide (p.1 < b.gates.length) && decide (p.2 < b.gates.length)) &&
  PCValid.checkBool b hyps [] lines &&
  match lines.getLast? with
  | some l => decide (l.lhs = lhs) && decide (l.rhs = rhs)
  | none => false

/-- Building a verified `PCProof` from a passing `checkPCProof` trace. -/
def pcProofOfCheck {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (b : AlgBuilder R n) (hyps : List (Nat × Nat)) (lhs rhs : Nat)
    (lines : List PCLine) (hc : checkPCProof b hyps lhs rhs lines = true) :
    PCProof R n hyps lhs rhs := by
  unfold checkPCProof at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨hwf, hl⟩, hr⟩, hhyps⟩, hvalb⟩, hlast⟩
  have hval := PCValid.valid_of_checkBool b hyps [] lines hvalb
  cases hls : lines with
  | nil => simp [hls] at hlast
  | cons a tl =>
      have hne : lines ≠ [] := by simp [hls]
      have hgl : lines.getLast? = some (lines.getLast hne) :=
        List.getLast?_eq_some_getLast hne
      rw [hgl] at hlast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlast
      exact ⟨b, hwf, hl, hr, fun p hp => hhyps p hp, lines, hval, hne, hlast⟩

/-! ### Unfolding Wire Formulas & Bounded-Depth Compilation `P_c(R) → P_f(R)` -/

/-- Step function turning one `AlgGate R n` into an `AlgFormula R n` given prior wire formulas. -/
def evalGateFormula {R : Type} [Zero R] {n : Nat} (fs : List (AlgFormula R n)) :
    AlgGate R n → AlgFormula R n
  | .const c => .const c
  | .var v => .var v
  | .add i j => .add (fs.getD i (.const 0)) (fs.getD j (.const 0))
  | .mul i j => .mul (fs.getD i (.const 0)) (fs.getD j (.const 0))

/-- Sequential formula list for a gate list starting from `fs`. -/
def evalGateFormulas {R : Type} [Zero R] {n : Nat} (fs : List (AlgFormula R n)) :
    List (AlgGate R n) → List (AlgFormula R n)
  | [] => fs
  | g :: gs => evalGateFormulas (fs ++ [evalGateFormula fs g]) gs

/-- Unfolded AST formula `AlgFormula R n` denoted by wire `w` in builder `b`. -/
def wireToFormula {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n) (w : Nat) :
    AlgFormula R n :=
  (evalGateFormulas [] b.gates).getD w (.const 0)

private theorem evalGateFormulas_length {R : Type} [Zero R] {n : Nat}
    (fs : List (AlgFormula R n)) (gs : List (AlgGate R n)) :
    (evalGateFormulas fs gs).length = fs.length + gs.length := by
  induction gs generalizing fs with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalGateFormulas, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalGateFormulas_append {R : Type} [Zero R] {n : Nat}
    (fs : List (AlgFormula R n)) (gs₁ gs₂ : List (AlgGate R n)) :
    evalGateFormulas fs (gs₁ ++ gs₂) = evalGateFormulas (evalGateFormulas fs gs₁) gs₂ := by
  induction gs₁ generalizing fs with
  | nil => rfl
  | cons g gs₁ ih => exact ih (fs ++ [evalGateFormula fs g])

private theorem evalGateFormulas_prefix_getD {R : Type} [Zero R] {n : Nat}
    (fs : List (AlgFormula R n)) (gs : List (AlgGate R n)) (i : Nat) (hi : i < fs.length) :
    (evalGateFormulas fs gs).getD i (.const 0) = fs.getD i (.const 0) := by
  induction gs generalizing fs with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (fs ++ [evalGateFormula fs g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalGateFormulas, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem foldl_max_ge_elem (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons y ys ih =>
      have h1 := ih (max acc y)
      refine ⟨Nat.le_trans (Nat.le_max_left acc y) h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right acc x) h1.1
      · exact h1.2 x hmem

private theorem wireToFormula_depth_le_foldl {R : Type} [Zero R] {n : Nat}
    (gs : List (AlgGate R n)) :
    (evalGateFormulas [] gs).length = (evalGateDepths [] gs).length ∧
    ∀ w : Nat, ((evalGateFormulas [] gs).getD w (.const 0)).depth = (evalGateDepths [] gs).getD w 0 := by
  suffices h : ∀ (gs : List (AlgGate R n)) (fs : List (AlgFormula R n)) (ds : List Nat),
      fs.length = ds.length → (∀ w : Nat, (fs.getD w (.const 0)).depth = ds.getD w 0) →
      (evalGateFormulas fs gs).length = (evalGateDepths ds gs).length ∧
      ∀ w : Nat, ((evalGateFormulas fs gs).getD w (.const 0)).depth = (evalGateDepths ds gs).getD w 0 from
    h gs [] [] rfl (fun _ => rfl)
  intro gs; induction gs with
  | nil => intro fs ds hlen hbd; exact ⟨hlen, hbd⟩
  | cons g _ ih =>
      intro fs ds hlen hbd; let f := evalGateFormula fs g; let d := evalGateDepth ds g
      have hfd : f.depth = d := by
        cases g with
        | const _ | var _ => rfl
        | add i j | mul i j => dsimp only [f, d, evalGateFormula, evalGateDepth, AlgFormula.depth]; rw [hbd i, hbd j]
      apply ih (fs ++ [f]) (ds ++ [d]) (by simp [hlen]) fun w => by
        by_cases hw : w < fs.length
        · have hwd : w < ds.length := hlen ▸ hw
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw, List.getElem?_append_left hwd]
          exact hbd w
        · by_cases hwe : w = fs.length
          · subst hwe; simp [List.getD_eq_getElem?_getD, hlen, hfd]
          · have h1 : (fs ++ [f]).length ≤ w := by simp; omega
            have h2 : (ds ++ [d]).length ≤ w := by simp [← hlen]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2, AlgFormula.depth]

/-- Exact depth equality: `(wireToFormula b w).depth = b.wireDepth w`. -/
theorem wireToFormula_depth {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n) (w : Nat) :
    (wireToFormula b w).depth = b.wireDepth w :=
  (wireToFormula_depth_le_foldl b.gates).2 w

/-- Exact evaluation correspondence: `(wireToFormula b w).evalHom ι x = b.evalWire ι x w`. -/
theorem wireToFormula_evalHom {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat}
    (b : AlgBuilder R n) (w : Nat) (x : Fin n → S) :
    (wireToFormula b w).evalHom ι x = b.evalWire ι x w := by
  suffices h : ∀ (gs : List (AlgGate R n)) (fs : List (AlgFormula R n)) (vals : List S),
      fs.length = vals.length → (∀ k : Nat, (fs.getD k (.const 0)).evalHom ι x = vals.getD k 0) →
      ∀ k : Nat, ((evalGateFormulas fs gs).getD k (.const 0)).evalHom ι x =
        (evalAlgGates ι x vals gs).getD k 0 from
    h b.gates [] [] rfl (fun _ => by simp [AlgFormula.evalHom]) w
  intro gs; induction gs with
  | nil => intro fs vals _ hbd k; exact hbd k
  | cons g _ ih =>
      intro fs vals hlen hbd; let f := evalGateFormula fs g; let v := evalAlgGate ι x vals g
      have hfv : f.evalHom ι x = v := by
        cases g with
        | const _ | var _ => rfl
        | add i j | mul i j => dsimp only [f, v, evalGateFormula, evalAlgGate, AlgFormula.evalHom]; rw [hbd i, hbd j]
      apply ih (fs ++ [f]) (vals ++ [v]) (by simp [hlen]) fun k => by
        by_cases hk : k < fs.length
        · have hkv : k < vals.length := hlen ▸ hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_append_left hkv]
          exact hbd k
        · by_cases hke : k = fs.length
          · subst hke; simp [List.getD_eq_getElem?_getD, hlen, hfv]
          · have h1 : (fs ++ [f]).length ≤ k := by simp; omega
            have h2 : (vals ++ [v]).length ≤ k := by simp [← hlen]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2, AlgFormula.evalHom]

private theorem evalGateFormulas_at_gate {R : Type} [Zero R] {n : Nat} :
    ∀ (gs₁ : List (AlgGate R n)) (g : AlgGate R n) (gs₂ : List (AlgGate R n)),
      (evalGateFormulas [] (gs₁ ++ g :: gs₂)).getD gs₁.length (.const 0) =
        evalGateFormula (evalGateFormulas [] gs₁) g := by
  intro gs₁ g gs₂; rw [evalGateFormulas_append, evalGateFormulas]
  have hi : gs₁.length < (evalGateFormulas [] gs₁ ++ [evalGateFormula (evalGateFormulas [] gs₁) g]).length := by
    rw [List.length_append, List.length_singleton, evalGateFormulas_length, List.length_nil, Nat.zero_add]; omega
  rw [evalGateFormulas_prefix_getD _ _ gs₁.length hi]
  have hlen : (evalGateFormulas [] gs₁).length = gs₁.length := by
    rw [evalGateFormulas_length, List.length_nil, Nat.zero_add]
  simp [hlen, List.getD_eq_getElem?_getD]

private theorem wireToFormula_at {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n)
    {w : Nat} (hw : w < b.gates.length) :
    wireToFormula b w = evalGateFormula (evalGateFormulas [] (b.gates.take w)) (b.gates[w]'hw) := by
  unfold wireToFormula
  have hsp : b.gates = b.gates.take w ++ (b.gates[w]'hw :: b.gates.drop (w + 1)) := by
    rw [← List.drop_eq_getElem_cons hw]; exact (List.take_append_drop w b.gates).symm
  have htk : (b.gates.take w).length = w := by simp [List.length_take]; omega
  have hbase := evalGateFormulas_at_gate (b.gates.take w) (b.gates[w]'hw) (b.gates.drop (w + 1))
  rwa [← hsp, htk] at hbase

private theorem wireToFormula_take_getD {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n)
    {k w : Nat} (hk : k < w) (hw : w ≤ b.gates.length) :
    (evalGateFormulas [] (b.gates.take w)).getD k (.const 0) = wireToFormula b k := by
  unfold wireToFormula
  have hlt : k < (evalGateFormulas [] (b.gates.take w)).length := by
    rw [evalGateFormulas_length, List.length_nil, Nat.zero_add, List.length_take]; omega
  conv_rhs => rw [← List.take_append_drop w b.gates, evalGateFormulas_append]
  exact (evalGateFormulas_prefix_getD _ _ k hlt).symm

private theorem algGatesValid_append {R : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (AlgGate R n)) (idx : Nat),
      algGatesValid idx (gs₁ ++ gs₂) = (algGatesValid idx gs₁ && algGatesValid (idx + gs₁.length) gs₂)
  | [], _, _ => by simp [algGatesValid]
  | _ :: gs₁, gs₂, idx => by
      simp only [List.cons_append, algGatesValid, algGatesValid_append gs₁ gs₂ (idx + 1), List.length_cons,
        Bool.and_assoc]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem algGatesValid_at {R : Type} {n : Nat} (gs : List (AlgGate R n))
    (hval : algGatesValid 0 gs = true) {w : Nat} (hw : w < gs.length) : (gs[w]'hw).valid w = true := by
  have hsp : gs = gs.take w ++ (gs[w]'hw :: gs.drop (w + 1)) := by
    rw [← List.drop_eq_getElem_cons hw]; exact (List.take_append_drop w gs).symm
  rw [hsp, algGatesValid_append, Bool.and_eq_true] at hval
  have h2 := hval.2; simp only [algGatesValid, Bool.and_eq_true, List.length_take] at h2
  rw [Nat.zero_add, Nat.min_eq_left (Nat.le_of_lt hw)] at h2
  exact h2.1

/-- Structural expansion of `wireToFormula b w` when `algGatesValid 0 b.gates = true`:
each `.const`, `.var`, `.add`, `.mul` gate unfolds directly to the corresponding `AlgFormula`. -/
theorem wireToFormula_eq_of_gate {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n)
    (hwf : algGatesValid 0 b.gates = true) {w : Nat} (hw : w < b.gates.length) :
    wireToFormula b w =
      match b.gates[w]'hw with
      | .const c => .const c | .var v => .var v
      | .add i j => .add (wireToFormula b i) (wireToFormula b j)
      | .mul i j => .mul (wireToFormula b i) (wireToFormula b j) := by
  rw [wireToFormula_at b hw]; have hvg := algGatesValid_at b.gates hwf hw
  cases hg : b.gates[w]'hw with
  | const _ | var _ => rfl
  | add i j | mul i j =>
      dsimp only [evalGateFormula]; rw [hg] at hvg
      simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvg
      rw [wireToFormula_take_getD b hvg.1 (Nat.le_of_lt hw), wireToFormula_take_getD b hvg.2 (Nat.le_of_lt hw)]

private theorem wireToFormula_const_of_getElem? {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n)
    (hwf : algGatesValid 0 b.gates = true) {w : Nat} {c : R} (hg : b.gates[w]? = some (.const c)) :
    wireToFormula b w = .const c := by
  obtain ⟨hw, heq⟩ := list_getElem?_eq_some_lt hg; rw [wireToFormula_eq_of_gate b hwf hw, heq]

private theorem wireToFormula_add_of_getElem? {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n)
    (hwf : algGatesValid 0 b.gates = true) {w a c : Nat} (hg : b.gates[w]? = some (.add a c)) :
    wireToFormula b w = (wireToFormula b a).add (wireToFormula b c) := by
  obtain ⟨hw, heq⟩ := list_getElem?_eq_some_lt hg; rw [wireToFormula_eq_of_gate b hwf hw, heq]

private theorem wireToFormula_mul_of_getElem? {R : Type} [Zero R] {n : Nat} (b : AlgBuilder R n)
    (hwf : algGatesValid 0 b.gates = true) {w a c : Nat} (hg : b.gates[w]? = some (.mul a c)) :
    wireToFormula b w = (wireToFormula b a).mul (wireToFormula b c) := by
  obtain ⟨hw, heq⟩ := list_getElem?_eq_some_lt hg; rw [wireToFormula_eq_of_gate b hwf hw, heq]

private def PFRes.castEq {R : Type} [CommRing R] {n : Nat}
    {hyps : List (AlgFormula R n × AlgFormula R n)} {b₀ : PFBuilder R hyps}
    {f₁ f₂ g₁ g₂ : AlgFormula R n} {B : Nat}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (r : PFRes b₀ f₁ g₁ B) : PFRes b₀ f₂ g₂ B :=
  hf ▸ hg ▸ r

private theorem wireToFormula_size_le_of_maxDepth {R : Type} [Zero R] {n : Nat}
    (b : AlgBuilder R n) (K : Nat) (hK : ∀ w < b.gates.length, b.wireDepth w ≤ K)
    {w : Nat} (hw : w < b.gates.length) :
    (wireToFormula b w).size ≤ 2 ^ (K + 1) := by
  have h1 := algFormula_size_le_two_pow (wireToFormula b w)
  rw [wireToFormula_depth] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (hK w hw)))

private theorem pcProof_wireDepth_le_maxDepth {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs)
    {w : Nat} (hw : w < π.b.gates.length) :
    π.b.wireDepth w ≤ π.maxDepth := by
  unfold AlgBuilder.wireDepth PCProof.maxDepth
  let ds := evalGateDepths [] π.b.gates
  have hlen : ds.length = π.b.gates.length := by
    dsimp only [ds]
    have h0 : ∀ (acc : List Nat) (l : List (AlgGate R n)),
        (evalGateDepths acc l).length = acc.length + l.length := by
      intro acc l
      induction l generalizing acc with
      | nil => exact (Nat.add_zero _).symm
      | cons g' l' ihl =>
          rw [evalGateDepths, ihl, List.length_append, List.length_singleton, List.length_cons]
          omega
    exact (h0 [] π.b.gates).trans (Nat.zero_add _)
  have hmem : ds[w]'(hlen ▸ hw) ∈ ds := List.getElem_mem (hlen ▸ hw)
  have hget : ds.getD w 0 = ds[w]'(hlen ▸ hw) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hw), Option.getD_some]
  change ds.getD w 0 ≤ ds.foldl max 0
  rw [hget]
  exact (foldl_max_ge_elem ds 0).2 _ hmem

private def binGate {R : Type} {n : Nat} (isMul : Bool) (a b : Nat) : AlgGate R n :=
  if isMul then .mul a b else .add a b

private def binForm {R : Type} {n : Nat} (isMul : Bool) (f g : AlgFormula R n) : AlgFormula R n :=
  if isMul then f.mul g else f.add g

private theorem binGate_inj {R : Type} {n : Nat} {isMul : Bool} {a₁ b₁ a₂ b₂ : Nat}
    (h : (binGate (R := R) (n := n) isMul a₁ b₁) = binGate isMul a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  cases isMul <;> simp only [binGate, Bool.false_eq_true, ↓reduceIte, AlgGate.add.injEq,
    AlgGate.mul.injEq] at h <;> exact h

private theorem binForm_size {R : Type} {n : Nat} (isMul : Bool) (f g : AlgFormula R n) :
    (binForm isMul f g).size = f.size + g.size + 1 := by
  cases isMul <;> rfl

private theorem wireToFormula_bin_of_getElem? {R : Type} [Zero R] {n : Nat} (isMul : Bool)
    (b : AlgBuilder R n) (hwf : algGatesValid 0 b.gates = true) {w x y : Nat}
    (hg : b.gates[w]? = some (binGate isMul x y)) :
    wireToFormula b w = binForm isMul (wireToFormula b x) (wireToFormula b y) := by
  cases isMul
  · exact wireToFormula_add_of_getElem? b hwf hg
  · exact wireToFormula_mul_of_getElem? b hwf hg

private def unwrapBin {R : Type} {n : Nat} (isMul : Bool) (b : AlgBuilder R n) (w : Nat)
    (h : ∃ x y, b.gates[w]? = some (binGate isMul x y)) :
    { p : Nat × Nat // b.gates[w]? = some (binGate isMul p.1 p.2) } :=
  match hg : b.gates[w]? with
  | some (.add x y) => if hm : isMul
      then False.elim (by obtain ⟨_, _, hx⟩ := h; rw [hg] at hx; simp [binGate, hm] at hx)
      else ⟨(x, y), by simp [binGate, hm]⟩
  | some (.mul x y) => if hm : isMul
      then ⟨(x, y), by simp [binGate, hm]⟩
      else False.elim (by obtain ⟨_, _, hx⟩ := h; rw [hg] at hx; simp [binGate, hm] at hx)
  | none | some (.const _) | some (.var _) =>
      False.elim (by obtain ⟨_, _, hx⟩ := h; rw [hg] at hx; cases isMul <;> cases hx)

private def unwrapConst {R : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat)
    (h : ∃ c, b.gates[w]? = some (.const c)) : { c : R // b.gates[w]? = some (.const c) } :=
  match hg : b.gates[w]? with
  | some (.const c) => ⟨c, rfl⟩
  | none | some (.var _) | some (.add _ _) | some (.mul _ _) =>
      False.elim (by obtain ⟨_, hc⟩ := h; rw [hg] at hc; cases hc)

private def pfCongrBin {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (isMul : Bool) (b : PFBuilder R hyps) {i j : Nat} {f1 g1 f2 g2 : AlgFormula R n}
    (h1 : b.HasEq i f1 g1) (h2 : b.HasEq j f2 g2) :
    PFRes b (binForm isMul f1 f2) (binForm isMul g1 g2) (f1.size + f2.size + g1.size + g2.size + 3) :=
  match isMul with | false => pfCongrAdd b h1 h2 | true => pfCongrMul b h1 h2

private def pfAssocBin {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (isMul : Bool) (b : PFBuilder R hyps) (f g h : AlgFormula R n) :
    PFRes b (binForm isMul (binForm isMul f g) h) (binForm isMul f (binForm isMul g h))
      (2 * (f.size + g.size + h.size) + 7) :=
  match isMul with | false => pfAddAssoc b f g h | true => pfMulAssoc b f g h

private def pfCommBin {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (isMul : Bool) (b : PFBuilder R hyps) (f g : AlgFormula R n) :
    PFRes b (binForm isMul f g) (binForm isMul g f) (2 * (f.size + g.size) + 3) :=
  match isMul with | false => pfAddComm b f g | true => pfMulComm b f g

private def pfUnitBin {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (isMul : Bool) (b : PFBuilder R hyps) (f : AlgFormula R n) :
    PFRes b (binForm isMul (.const (if isMul then 1 else 0)) f) f (2 * f.size + 3) :=
  match isMul with | false => pfZeroAdd b f | true => pfOneMul b f

private def pfConstBin {R : Type} [CommRing R] {n : Nat} {hyps : List (AlgFormula R n × AlgFormula R n)}
    (isMul : Bool) (b : PFBuilder R hyps) (a c : R) :
    PFRes b (binForm isMul (.const a) (.const c)) (.const (if isMul then a * c else a + c)) 5 :=
  match isMul with | false => pfConstAdd b a c | true => pfConstMul b a c

private structure PFCtx (R : Type) [CommRing R] (n : Nat) (hyps : List (Nat × Nat)) : Type where
  b : AlgBuilder R n
  wf : algGatesValid 0 b.gates = true
  K : Nat
  b0 : PFBuilder R (hyps.map fun p => (wireToFormula b p.1, wireToFormula b p.2))

private def pcRuleCongrBin {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (ctx : PFCtx R n hyps) (prev : List (Nat × Nat)) (idxMap : List Nat)
    (hidx : ∀ k, (hk : k < prev.length) → ctx.b0.HasEq (idxMap.getD k 0)
      (wireToFormula ctx.b (prev[k]'hk).1) (wireToFormula ctx.b (prev[k]'hk).2))
    (lhs rhs i j : Nat) (hszl : (wireToFormula ctx.b lhs).size ≤ 2 ^ (ctx.K + 1))
    (hszr : (wireToFormula ctx.b rhs).size ≤ 2 ^ (ctx.K + 1))
    (hV : ∃ _ : i < prev.length, ∃ _ : j < prev.length, ∃ a₁ b₁ a₂ b₂,
      ctx.b.gates[lhs]? = some (binGate isMul a₁ b₁) ∧
      ctx.b.gates[rhs]? = some (binGate isMul a₂ b₂) ∧
      prev[i] = (a₁, a₂) ∧ prev[j] = (b₁, b₂)) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin isMul ctx.b lhs (by obtain ⟨_, _, a₁, b₁, _, _, h1, _⟩ := hV; exact ⟨a₁, b₁, h1⟩)
  let gr := unwrapBin isMul ctx.b rhs (by obtain ⟨_, _, _, _, a₂, b₂, _, h2, _⟩ := hV; exact ⟨a₂, b₂, h2⟩)
  have hi : i < prev.length := by obtain ⟨hi, _⟩ := hV; exact hi
  have hj : j < prev.length := by obtain ⟨_, hj, _⟩ := hV; exact hj
  have hp : prev[i]'hi = (gl.1.1, gr.1.1) ∧ prev[j]'hj = (gl.1.2, gr.1.2) := by
    obtain ⟨_, _, _, _, _, _, e1, e2, p1, p2⟩ := hV; rw [gl.2] at e1; rw [gr.2] at e2
    have k1 := binGate_inj (Option.some.inj e1); have k2 := binGate_inj (Option.some.inj e2)
    rw [← k1.1, ← k2.1] at p1; rw [← k1.2, ← k2.2] at p2; exact ⟨p1, p2⟩
  have hpi : ctx.b0.HasEq (idxMap.getD i 0) (wireToFormula ctx.b gl.1.1)
      (wireToFormula ctx.b gr.1.1) := by have h := hidx i hi; rwa [hp.1] at h
  have hpj : ctx.b0.HasEq (idxMap.getD j 0) (wireToFormula ctx.b gl.1.2)
      (wireToFormula ctx.b gr.1.2) := by have h := hidx j hj; rwa [hp.2] at h
  have he1 := wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gl.2
  have he2 := wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gr.2
  have hsz : (wireToFormula ctx.b gl.1.1).size + (wireToFormula ctx.b gl.1.2).size +
      (wireToFormula ctx.b gr.1.1).size + (wireToFormula ctx.b gr.1.2).size + 3 ≤
      900 * 2 ^ (ctx.K + 1) + 2000 := by
    have s1 : (wireToFormula ctx.b lhs).size = (wireToFormula ctx.b gl.1.1).size +
        (wireToFormula ctx.b gl.1.2).size + 1 := by rw [he1, binForm_size]
    have s2 : (wireToFormula ctx.b rhs).size = (wireToFormula ctx.b gr.1.1).size +
        (wireToFormula ctx.b gr.1.2).size + 1 := by rw [he2, binForm_size]
    omega
  ((pfCongrBin isMul ctx.b0 hpi hpj).weaken hsz).castEq he1.symm he2.symm

private def pcRuleAssocBin {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (ctx : PFCtx R n hyps) (lhs rhs : Nat)
    (hszl : (wireToFormula ctx.b lhs).size ≤ 2 ^ (ctx.K + 1))
    (hV : ∃ ab x y z yz, ctx.b.gates[lhs]? = some (binGate isMul ab z) ∧
      ctx.b.gates[ab]? = some (binGate isMul x y) ∧
      ctx.b.gates[rhs]? = some (binGate isMul x yz) ∧
      ctx.b.gates[yz]? = some (binGate isMul y z)) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin isMul ctx.b lhs (by obtain ⟨ab, _, _, z, _, h1, _⟩ := hV; exact ⟨ab, z, h1⟩)
  let gr := unwrapBin isMul ctx.b rhs (by obtain ⟨_, x, _, _, yz, _, _, h3, _⟩ := hV; exact ⟨x, yz, h3⟩)
  let ga := unwrapBin isMul ctx.b gl.1.1 (by
    obtain ⟨_, x, y, _, _, h1, h2, _⟩ := hV; rw [gl.2] at h1
    rw [(binGate_inj (Option.some.inj h1)).1]; exact ⟨x, y, h2⟩)
  let gb := unwrapBin isMul ctx.b gr.1.2 (by
    obtain ⟨_, _, y, z, _, _, _, h3, h4⟩ := hV; rw [gr.2] at h3
    rw [(binGate_inj (Option.some.inj h3)).2]; exact ⟨y, z, h4⟩)
  have hprop : gr.1.1 = ga.1.1 ∧ ga.1.2 = gb.1.1 ∧ gl.1.2 = gb.1.2 := by
    obtain ⟨_, _, _, _, _, h1, h2, h3, h4⟩ := hV; rw [gl.2] at h1; rw [gr.2] at h3
    have k1 := binGate_inj (Option.some.inj h1); have k3 := binGate_inj (Option.some.inj h3)
    rw [← k1.1, ga.2] at h2; rw [← k3.2, gb.2] at h4
    have k2 := binGate_inj (Option.some.inj h2); have k4 := binGate_inj (Option.some.inj h4)
    exact ⟨k3.1.trans k2.1.symm, k2.2.trans k4.1.symm, k1.2.trans k4.2.symm⟩
  have he1 : wireToFormula ctx.b lhs = binForm isMul
      (binForm isMul (wireToFormula ctx.b gr.1.1) (wireToFormula ctx.b ga.1.2))
      (wireToFormula ctx.b gl.1.2) := by
    rw [wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gl.2,
      wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf ga.2, hprop.1]
  have he2 : wireToFormula ctx.b rhs = binForm isMul (wireToFormula ctx.b gr.1.1)
      (binForm isMul (wireToFormula ctx.b ga.1.2) (wireToFormula ctx.b gl.1.2)) := by
    rw [wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gr.2,
      wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gb.2, hprop.2.1, hprop.2.2]
  have hsz : 2 * ((wireToFormula ctx.b gr.1.1).size + (wireToFormula ctx.b ga.1.2).size +
      (wireToFormula ctx.b gl.1.2).size) + 7 ≤ 900 * 2 ^ (ctx.K + 1) + 2000 := by
    have s1 : (wireToFormula ctx.b lhs).size = (wireToFormula ctx.b gr.1.1).size +
        (wireToFormula ctx.b ga.1.2).size + (wireToFormula ctx.b gl.1.2).size + 2 := by
      rw [he1, binForm_size, binForm_size]; omega
    omega
  ((pfAssocBin isMul ctx.b0 (wireToFormula ctx.b gr.1.1) (wireToFormula ctx.b ga.1.2)
    (wireToFormula ctx.b gl.1.2)).weaken hsz).castEq he1.symm he2.symm

private def pcRuleCommBin {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (ctx : PFCtx R n hyps) (lhs rhs : Nat)
    (hszl : (wireToFormula ctx.b lhs).size ≤ 2 ^ (ctx.K + 1))
    (hV : ∃ x y, ctx.b.gates[lhs]? = some (binGate isMul x y) ∧
      ctx.b.gates[rhs]? = some (binGate isMul y x)) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin isMul ctx.b lhs (by obtain ⟨x, y, h1, _⟩ := hV; exact ⟨x, y, h1⟩)
  let gr := unwrapBin isMul ctx.b rhs (by obtain ⟨x, y, _, h2⟩ := hV; exact ⟨y, x, h2⟩)
  have hprop : gl.1.1 = gr.1.2 ∧ gl.1.2 = gr.1.1 := by
    obtain ⟨_, _, h1, h2⟩ := hV; rw [gl.2] at h1; rw [gr.2] at h2
    have k1 := binGate_inj (Option.some.inj h1); have k2 := binGate_inj (Option.some.inj h2)
    exact ⟨k1.1.trans k2.2.symm, k1.2.trans k2.1.symm⟩
  have he1 := wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gl.2
  have he2 : wireToFormula ctx.b rhs =
      binForm isMul (wireToFormula ctx.b gl.1.2) (wireToFormula ctx.b gl.1.1) := by
    rw [wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gr.2, hprop.1, hprop.2]
  have hsz : 2 * ((wireToFormula ctx.b gl.1.1).size + (wireToFormula ctx.b gl.1.2).size) + 3 ≤
      900 * 2 ^ (ctx.K + 1) + 2000 := by
    have s1 : (wireToFormula ctx.b lhs).size = (wireToFormula ctx.b gl.1.1).size +
        (wireToFormula ctx.b gl.1.2).size + 1 := by rw [he1, binForm_size]
    omega
  ((pfCommBin isMul ctx.b0 (wireToFormula ctx.b gl.1.1) (wireToFormula ctx.b gl.1.2)).weaken hsz).castEq
    he1.symm he2.symm

private def pcRuleUnitBin {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (ctx : PFCtx R n hyps) (lhs rhs : Nat)
    (hszr : (wireToFormula ctx.b rhs).size ≤ 2 ^ (ctx.K + 1))
    (hV : ∃ u, ctx.b.gates[lhs]? = some (binGate isMul u rhs) ∧
      ctx.b.gates[u]? = some (.const (if isMul then 1 else 0))) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin isMul ctx.b lhs (by obtain ⟨u, h1, _⟩ := hV; exact ⟨u, rhs, h1⟩)
  have hprop : gl.1.2 = rhs ∧ ctx.b.gates[gl.1.1]? = some (.const (if isMul then 1 else 0)) := by
    obtain ⟨_, h1, h2⟩ := hV; rw [gl.2] at h1
    have k := binGate_inj (Option.some.inj h1); rw [k.1]; exact ⟨k.2, h2⟩
  have he1 : wireToFormula ctx.b lhs =
      binForm isMul (.const (if isMul then 1 else 0)) (wireToFormula ctx.b rhs) := by
    rw [wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gl.2,
      wireToFormula_const_of_getElem? ctx.b ctx.wf hprop.2, hprop.1]
  ((pfUnitBin isMul ctx.b0 (wireToFormula ctx.b rhs)).weaken (by omega)).castEq he1.symm rfl

private def pcRuleAddNeg {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (ctx : PFCtx R n hyps) (lhs rhs : Nat) (hszl : (wireToFormula ctx.b lhs).size ≤ 2 ^ (ctx.K + 1))
    (hV : ∃ x mx m1, ctx.b.gates[lhs]? = some (.add x mx) ∧ ctx.b.gates[mx]? = some (.mul m1 x) ∧
      ctx.b.gates[m1]? = some (.const (-1)) ∧ ctx.b.gates[rhs]? = some (.const 0)) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin false ctx.b lhs (by obtain ⟨x, mx, _, h1, _⟩ := hV; exact ⟨x, mx, h1⟩)
  let gmx := unwrapBin true ctx.b gl.1.2 (by
    obtain ⟨_, _, m1, h1, h2, _⟩ := hV; rw [gl.2] at h1
    rw [(binGate_inj (Option.some.inj h1)).2]; exact ⟨m1, _, h2⟩)
  have hprop : gl.1.1 = gmx.1.2 ∧ ctx.b.gates[gmx.1.1]? = some (.const (-1)) ∧
      ctx.b.gates[rhs]? = some (.const 0) := by
    obtain ⟨_, _, _, h1, h2, h3, h4⟩ := hV; rw [gl.2] at h1
    have k1 := binGate_inj (Option.some.inj h1); rw [← k1.2, gmx.2] at h2
    have k2 := binGate_inj (Option.some.inj h2); rw [← k2.1] at h3
    exact ⟨k1.1.trans k2.2.symm, h3, h4⟩
  have he1 : wireToFormula ctx.b lhs =
      (wireToFormula ctx.b gl.1.1).add ((AlgFormula.const (-1)).mul (wireToFormula ctx.b gl.1.1)) := by
    rw [wireToFormula_add_of_getElem? ctx.b ctx.wf gl.2,
      wireToFormula_mul_of_getElem? ctx.b ctx.wf gmx.2,
      wireToFormula_const_of_getElem? ctx.b ctx.wf hprop.2.1, hprop.1]
  have he2 : wireToFormula ctx.b rhs = .const 0 := wireToFormula_const_of_getElem? ctx.b ctx.wf hprop.2.2
  have hsz : 450 * (wireToFormula ctx.b gl.1.1).size + 1800 ≤ 900 * 2 ^ (ctx.K + 1) + 2000 := by
    have s1 : (wireToFormula ctx.b lhs).size = 2 * (wireToFormula ctx.b gl.1.1).size + 3 := by
      rw [he1]; simp [AlgFormula.size]; omega
    omega
  ((pfAddNegOneMul ctx.b0 (wireToFormula ctx.b gl.1.1)).weaken hsz).castEq he1.symm he2.symm

private theorem pcRuleLeftDistrib_rhs {R : Type} [CommRing R] {n : Nat}
    {b : AlgBuilder R n} (hwf : algGatesValid 0 b.gates = true)
    {lhs rhs x yz y z : Nat}
    (h1 : b.gates[lhs]? = some (.mul x yz)) (h2 : b.gates[yz]? = some (.add y z))
    (hV : ∃ x' yz' y' z' xy' xz', b.gates[lhs]? = some (.mul x' yz') ∧
      b.gates[yz']? = some (.add y' z') ∧ b.gates[rhs]? = some (.add xy' xz') ∧
      b.gates[xy']? = some (.mul x' y') ∧ b.gates[xz']? = some (.mul x' z')) :
    wireToFormula b rhs =
      ((wireToFormula b x).mul (wireToFormula b y)).add
        ((wireToFormula b x).mul (wireToFormula b z)) := by
  obtain ⟨x', yz', y', z', xy', xz', e1, e2, e3, e4, e5⟩ := hV
  rw [h1] at e1; have k1 := AlgGate.mul.inj (Option.some.inj e1)
  rw [← k1.2, h2] at e2; have k2 := AlgGate.add.inj (Option.some.inj e2)
  rw [wireToFormula_add_of_getElem? b hwf e3, wireToFormula_mul_of_getElem? b hwf e4,
    wireToFormula_mul_of_getElem? b hwf e5, k1.1, k2.1, k2.2]

private def pcRuleLeftDistrib {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (ctx : PFCtx R n hyps) (lhs rhs : Nat) (hszl : (wireToFormula ctx.b lhs).size ≤ 2 ^ (ctx.K + 1))
    (hV : ∃ x yz y z xy xz, ctx.b.gates[lhs]? = some (.mul x yz) ∧
      ctx.b.gates[yz]? = some (.add y z) ∧ ctx.b.gates[rhs]? = some (.add xy xz) ∧
      ctx.b.gates[xy]? = some (.mul x y) ∧ ctx.b.gates[xz]? = some (.mul x z)) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin true ctx.b lhs (by obtain ⟨x, yz, _, _, _, _, h1, _⟩ := hV; exact ⟨x, yz, h1⟩)
  let gy := unwrapBin false ctx.b gl.1.2 (by
    obtain ⟨_, _, y, z, _, _, h1, h2, _⟩ := hV; rw [gl.2] at h1
    rw [(binGate_inj (Option.some.inj h1)).2]; exact ⟨y, z, h2⟩)
  have he1 : wireToFormula ctx.b lhs =
      (wireToFormula ctx.b gl.1.1).mul ((wireToFormula ctx.b gy.1.1).add (wireToFormula ctx.b gy.1.2)) := by
    rw [wireToFormula_mul_of_getElem? ctx.b ctx.wf gl.2, wireToFormula_add_of_getElem? ctx.b ctx.wf gy.2]
  have he2 : wireToFormula ctx.b rhs =
      ((wireToFormula ctx.b gl.1.1).mul (wireToFormula ctx.b gy.1.1)).add
        ((wireToFormula ctx.b gl.1.1).mul (wireToFormula ctx.b gy.1.2)) :=
    pcRuleLeftDistrib_rhs ctx.wf gl.2 gy.2 hV
  have hsz : 3 * (wireToFormula ctx.b gl.1.1).size +
      2 * ((wireToFormula ctx.b gy.1.1).size + (wireToFormula ctx.b gy.1.2).size) + 6 ≤
      900 * 2 ^ (ctx.K + 1) + 2000 := by
    have s1 : (wireToFormula ctx.b lhs).size = (wireToFormula ctx.b gl.1.1).size +
        (wireToFormula ctx.b gy.1.1).size + (wireToFormula ctx.b gy.1.2).size + 2 := by
      rw [he1]; simp [AlgFormula.size]; omega
    omega
  ((pfLeftDistrib ctx.b0 (wireToFormula ctx.b gl.1.1) (wireToFormula ctx.b gy.1.1)
    (wireToFormula ctx.b gy.1.2)).weaken hsz).castEq he1.symm he2.symm

private def pcRuleConstBin {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (ctx : PFCtx R n hyps) (lhs rhs : Nat)
    (hV : ∃ u v x y, ctx.b.gates[lhs]? = some (binGate isMul u v) ∧ ctx.b.gates[u]? = some (.const x) ∧
      ctx.b.gates[v]? = some (.const y) ∧
      ctx.b.gates[rhs]? = some (.const (if isMul then x * y else x + y))) :
    PFRes ctx.b0 (wireToFormula ctx.b lhs) (wireToFormula ctx.b rhs) (900 * 2 ^ (ctx.K + 1) + 2000) :=
  let gl := unwrapBin isMul ctx.b lhs (by obtain ⟨u, v, _, _, h1, _⟩ := hV; exact ⟨u, v, h1⟩)
  let gr := unwrapConst ctx.b rhs (by obtain ⟨_, _, x, y, _, _, _, h4⟩ := hV; exact ⟨_, h4⟩)
  let gu := unwrapConst ctx.b gl.1.1 (by
    obtain ⟨_, _, x, _, h1, h2, _⟩ := hV; rw [gl.2] at h1
    rw [(binGate_inj (Option.some.inj h1)).1]; exact ⟨x, h2⟩)
  let gv := unwrapConst ctx.b gl.1.2 (by
    obtain ⟨_, _, _, y, h1, _, h3, _⟩ := hV; rw [gl.2] at h1
    rw [(binGate_inj (Option.some.inj h1)).2]; exact ⟨y, h3⟩)
  have hop : (if isMul then gu.1 * gv.1 else gu.1 + gv.1) = gr.1 := by
    obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := hV; rw [gl.2] at h1; rw [gr.2] at h4
    have k1 := binGate_inj (Option.some.inj h1); rw [← k1.1, gu.2] at h2; rw [← k1.2, gv.2] at h3
    simp only [Option.some.injEq, AlgGate.const.injEq] at h2 h3 h4
    cases isMul <;> simp [h2, h3, h4]
  have he1 : wireToFormula ctx.b lhs = binForm isMul (.const gu.1) (.const gv.1) := by
    rw [wireToFormula_bin_of_getElem? isMul ctx.b ctx.wf gl.2,
      wireToFormula_const_of_getElem? ctx.b ctx.wf gu.2,
      wireToFormula_const_of_getElem? ctx.b ctx.wf gv.2]
  have he2 : wireToFormula ctx.b rhs = .const (if isMul then gu.1 * gv.1 else gu.1 + gv.1) := by
    rw [wireToFormula_const_of_getElem? ctx.b ctx.wf gr.2, hop]
  ((pfConstBin isMul ctx.b0 gu.1 gv.1).weaken (by have h := @Nat.one_le_two_pow (ctx.K + 1); omega)).castEq
    he1.symm he2.symm

private def pcLineToPFRes {R : Type} [CommRing R] {n : Nat}
    (b : AlgBuilder R n) (hwf : algGatesValid 0 b.gates = true) (hyps : List (Nat × Nat))
    (K : Nat) (hK : ∀ w < b.gates.length, b.wireDepth w ≤ K)
    (b0 : PFBuilder R (hyps.map fun p => (wireToFormula b p.1, wireToFormula b p.2)))
    (prev : List (Nat × Nat)) (idxMap : List Nat)
    (hidx : ∀ k, (hk : k < prev.length) →
      b0.HasEq (idxMap.getD k 0) (wireToFormula b (prev[k]'hk).1) (wireToFormula b (prev[k]'hk).2))
    (l : PCLine) (hl : l.Valid b hyps prev) :
    PFRes b0 (wireToFormula b l.lhs) (wireToFormula b l.rhs) (900 * 2 ^ (K + 1) + 2000) :=
  let ctx : PFCtx R n hyps := ⟨b, hwf, K, b0⟩
  have hll : l.lhs < b.gates.length := hl.1
  have hrl : l.rhs < b.gates.length := hl.2.1
  have hszl : (wireToFormula b l.lhs).size ≤ 2 ^ (K + 1) := wireToFormula_size_le_of_maxDepth b K hK hll
  have hszr : (wireToFormula b l.rhs).size ≤ 2 ^ (K + 1) := wireToFormula_size_le_of_maxDepth b K hK hrl
  have hpow : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
  match hr : l.rule with
  | .refl =>
      have heq : l.lhs = l.rhs := by simpa [PCLine.Valid, hr] using hl.2.2
      (pfRefl b0 (wireToFormula b l.lhs)).weaken (by omega) |>.castEq rfl (congrArg _ heq)
  | .sameGate =>
      have heq : wireToFormula b l.lhs = wireToFormula b l.rhs := by
        have hgs : b.gates[l.lhs]? = b.gates[l.rhs]? := by simpa [PCLine.Valid, hr] using hl.2.2
        have hge : b.gates[l.lhs]'hll = b.gates[l.rhs]'hrl :=
          Option.some.inj (by rwa [← List.getElem?_eq_getElem hll, ← List.getElem?_eq_getElem hrl])
        rw [wireToFormula_eq_of_gate b hwf hll, wireToFormula_eq_of_gate b hwf hrl, hge]
      (pfRefl b0 (wireToFormula b l.lhs)).weaken (by omega) |>.castEq rfl heq
  | .symm i =>
      have hprop : ∃ hi : i < prev.length, l.lhs = (prev[i]'hi).2 ∧ l.rhs = (prev[i]'hi).1 := by
        simpa [PCLine.Valid, hr] using hl.2.2
      have hi : i < prev.length := by obtain ⟨hi, _⟩ := hprop; exact hi
      have h12 : l.lhs = (prev[i]'hi).2 ∧ l.rhs = (prev[i]'hi).1 := by obtain ⟨_, h1, h2⟩ := hprop; exact ⟨h1, h2⟩
      have hp' : b0.HasEq (idxMap.getD i 0) (wireToFormula b l.rhs) (wireToFormula b l.lhs) := by
        have h := hidx i hi; rwa [← h12.1, ← h12.2] at h
      (pfSymm b0 hp').weaken (by omega)
  | .trans i j =>
      have hprop : ∃ hi : i < prev.length, ∃ hj : j < prev.length,
          (prev[i]'hi).2 = (prev[j]'hj).1 ∧ l.lhs = (prev[i]'hi).1 ∧ l.rhs = (prev[j]'hj).2 := by
        simpa [PCLine.Valid, hr] using hl.2.2
      have hi : i < prev.length := by obtain ⟨hi, _⟩ := hprop; exact hi
      have hj : j < prev.length := by obtain ⟨_, hj, _⟩ := hprop; exact hj
      have hb : (prev[i]'hi).2 = (prev[j]'hj).1 ∧ l.lhs = (prev[i]'hi).1 ∧ l.rhs = (prev[j]'hj).2 := by
        obtain ⟨_, _, hb⟩ := hprop; exact hb
      have hpi : b0.HasEq (idxMap.getD i 0) (wireToFormula b l.lhs) (wireToFormula b (prev[i]'hi).2) := by
        have h := hidx i hi; rwa [← hb.2.1] at h
      have hpj : b0.HasEq (idxMap.getD j 0) (wireToFormula b (prev[i]'hi).2) (wireToFormula b l.rhs) := by
        have h := hidx j hj; rwa [← hb.1, ← hb.2.2] at h
      (pfTrans b0 hpi hpj).weaken (by omega)
  | .congrAdd i j => pcRuleCongrBin false ctx prev idxMap hidx l.lhs l.rhs i j hszl hszr
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .congrMul i j => pcRuleCongrBin true ctx prev idxMap hidx l.lhs l.rhs i j hszl hszr
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .addAssoc => pcRuleAssocBin false ctx l.lhs l.rhs hszl
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .addComm => pcRuleCommBin false ctx l.lhs l.rhs hszl
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .zeroAdd => pcRuleUnitBin false ctx l.lhs l.rhs hszr
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .addNeg => pcRuleAddNeg ctx l.lhs l.rhs hszl (by simpa [PCLine.Valid, hr, ctx] using hl.2.2)
  | .mulAssoc => pcRuleAssocBin true ctx l.lhs l.rhs hszl
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .mulComm => pcRuleCommBin true ctx l.lhs l.rhs hszl
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .oneMul => pcRuleUnitBin true ctx l.lhs l.rhs hszr
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .leftDistrib => pcRuleLeftDistrib ctx l.lhs l.rhs hszl (by simpa [PCLine.Valid, hr, ctx] using hl.2.2)
  | .constAdd => pcRuleConstBin false ctx l.lhs l.rhs
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .constMul => pcRuleConstBin true ctx l.lhs l.rhs
      (by simpa [PCLine.Valid, hr, ctx, binGate] using hl.2.2)
  | .hyp idx =>
      have hV : ∃ hi : idx < hyps.length, l.lhs = (hyps[idx]'hi).1 ∧ l.rhs = (hyps[idx]'hi).2 := by
        simpa [PCLine.Valid, hr] using hl.2.2
      have hi : idx < hyps.length := by obtain ⟨hi, _⟩ := hV; exact hi
      have h12 : l.lhs = (hyps[idx]'hi).1 ∧ l.rhs = (hyps[idx]'hi).2 := by obtain ⟨_, h1, h2⟩ := hV; exact ⟨h1, h2⟩
      let fhyps := hyps.map fun p => (wireToFormula b p.1, wireToFormula b p.2)
      have hi' : idx < fhyps.length := by simp [fhyps, hi]
      have hfe1 : (fhyps[idx]'hi').1 = wireToFormula b l.lhs := by dsimp only [fhyps]; simp [h12.1]
      have hfe2 : (fhyps[idx]'hi').2 = wireToFormula b l.rhs := by dsimp only [fhyps]; simp [h12.2]
      have hsz : (fhyps[idx]'hi').1.size + (fhyps[idx]'hi').2.size + 1 ≤ 900 * 2 ^ (K + 1) + 2000 := by
        rw [hfe1, hfe2]; omega
      PFRes.castEq hfe1 hfe2 ((pfHyp b0 idx hi').weaken hsz)

private def pcLinesToPFBuilder {R : Type} [CommRing R] {n : Nat}
    (b : AlgBuilder R n) (hwf : algGatesValid 0 b.gates = true) (hyps : List (Nat × Nat))
    (K : Nat) (hK : ∀ w < b.gates.length, b.wireDepth w ≤ K) :
    ∀ (ls : List PCLine) (prev : List (Nat × Nat))
      (b0 : PFBuilder R (hyps.map fun p => (wireToFormula b p.1, wireToFormula b p.2))) (idxMap : List Nat),
      idxMap.length = prev.length →
      (∀ k, (hk : k < prev.length) →
        b0.HasEq (idxMap.getD k 0) (wireToFormula b (prev[k]'hk).1) (wireToFormula b (prev[k]'hk).2)) →
      PCValid b hyps prev ls →
      Σ' b1 : PFBuilder R (hyps.map fun p => (wireToFormula b p.1, wireToFormula b p.2)), Σ' outMap : List Nat,
        b0.IsPrefix b1 ∧ b1.size ≤ b0.size + ls.length * (900 * 2 ^ (K + 1) + 2000) ∧
        outMap.length = prev.length + ls.length ∧
        ∀ k, (hk : k < prev.length + ls.length) →
          let xs := prev ++ ls.map fun l => (l.lhs, l.rhs)
          let hkx : k < xs.length := by simp only [xs, List.length_append, List.length_map]; exact hk
          b1.HasEq (outMap.getD k 0) (wireToFormula b (xs[k]'hkx).1) (wireToFormula b (xs[k]'hkx).2)
  | [], _, b0, idxMap, hlen, hidx, _ =>
      ⟨b0, idxMap, PFBuilder.IsPrefix.refl b0, by simp, hlen,
        fun k hk => by simpa [List.append_nil] using hidx k hk⟩
  | l :: ls, prev, b0, idxMap, hlen, hidx, ⟨hvl, htl⟩ =>
      let r1 := pcLineToPFRes b hwf hyps K hK b0 prev idxMap hidx l hvl
      let idxMap1 := idxMap ++ [r1.idx]; let xs := prev ++ [(l.lhs, l.rhs)]
      have hlen1 : idxMap1.length = xs.length := by simp [idxMap1, xs, hlen]
      have hidx1 : ∀ k, (hk : k < xs.length) → r1.b.HasEq (idxMap1.getD k 0)
          (wireToFormula b (xs[k]'hk).1) (wireToFormula b (xs[k]'hk).2) := fun k hk => by
        by_cases hk0 : k < prev.length
        · have hk_idx : k < idxMap.length := hlen ▸ hk0
          have hget : idxMap1.getD k 0 = idxMap.getD k 0 := by
            simp [idxMap1, List.getD_eq_getElem?_getD, List.getElem?_append_left hk_idx]
          rw [hget, List.getElem_append_left hk0]; exact (hidx k hk0).mono r1.pref
        · have hke : k = prev.length := by dsimp only [xs] at hk; simp at hk; omega
          subst hke
          have hget : idxMap1.getD prev.length 0 = r1.idx := by
            simp [idxMap1, ← hlen, List.getD_eq_getElem?_getD]
          rw [hget, show xs[prev.length]'hk = (l.lhs, l.rhs) by simp [xs]]; exact r1.hasEq
      let rest := pcLinesToPFBuilder b hwf hyps K hK ls xs r1.b idxMap1 hlen1 hidx1 htl
      ⟨rest.1, rest.2.1, r1.pref.trans rest.2.2.1,
       ht_add_budget r1.size_le rest.2.2.2.1 (by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega),
       by have hl2 := rest.2.2.2.2.1; have hxs : xs.length = prev.length + 1 := by simp [xs]
          rw [hl2, hxs, List.length_cons]; omega,
       fun k hk => by
         have hk' : k < xs.length + ls.length := by
           have hxs : xs.length = prev.length + 1 := by simp [xs]
           rw [hxs]; simp only [List.length_cons] at hk; omega
         simpa only [xs, List.map_cons, List.cons_append, List.append_assoc, List.nil_append] using
           rest.2.2.2.2.2 k hk'⟩

/-- **Bounded-Depth Unfolding Compiler (`pcProof_to_pfProof`):**
Any `PCProof` of `lhs = rhs` from `hyps` over DAG `b` compiles to a valid `PFProof` of
`wireToFormula b lhs = wireToFormula b rhs` from unfolded hypotheses, with size linear in
`π.numLines` and exponential only in `π.maxDepth`. -/
def pcProof_to_pfProof {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} {lhs rhs : Nat}
    (π : PCProof R n hyps lhs rhs) :
    PFProof R (hyps.map fun p => (wireToFormula π.b p.1, wireToFormula π.b p.2))
      (wireToFormula π.b lhs) (wireToFormula π.b rhs) :=
  let b0 := PFBuilder.empty R (hyps.map fun p => (wireToFormula π.b p.1, wireToFormula π.b p.2))
  let res := pcLinesToPFBuilder π.b π.wf hyps π.maxDepth (fun _ hw => pcProof_wireDepth_le_maxDepth π hw)
    π.lines [] b0 [] rfl (fun _ hk => by simp at hk) π.valid
  have hne : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  let lastIdx := π.lines.length - 1
  have hlt : lastIdx < ([] : List (Nat × Nat)).length + π.lines.length := by simp; omega
  let xs := ([] : List (Nat × Nat)) ++ π.lines.map fun l => (l.lhs, l.rhs)
  have hxs : lastIdx < xs.length := by simpa [xs] using hlt
  have hgl : π.lines[lastIdx]'(by omega) = π.lines.getLast π.nonempty := List.getLast_eq_getElem π.nonempty |>.symm
  have heq' : res.1.HasEq (res.2.1.getD lastIdx 0) (wireToFormula π.b lhs) (wireToFormula π.b rhs) := by
    have heq := res.2.2.2.2.2 lastIdx hlt
    change res.1.HasEq (res.2.1.getD lastIdx 0)
      (wireToFormula π.b (xs[lastIdx]'hxs).1) (wireToFormula π.b (xs[lastIdx]'hxs).2) at heq
    rwa [show (xs[lastIdx]'hxs).1 = lhs by simp [xs, hgl, π.derives.1],
      show (xs[lastIdx]'hxs).2 = rhs by simp [xs, hgl, π.derives.2]] at heq
  PFRes.toProof ⟨res.1, res.2.1.getD lastIdx 0, res.2.2.1, res.2.2.2.1, heq'⟩

/-- Explicit size bound on `pcProof_to_pfProof π`: `O(π.numLines · 2^π.maxDepth)`. -/
theorem pcProof_to_pfProof_size_le {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) :
    (pcProof_to_pfProof π).size ≤
      π.lines.length * (900 * 2 ^ (π.maxDepth + 1) + 2000) + 4 * 2 ^ (π.maxDepth + 1) + 6 := by
  dsimp only [pcProof_to_pfProof, PFRes.toProof, PFProof.size]
  let b0 := PFBuilder.empty R (hyps.map fun p => (wireToFormula π.b p.1, wireToFormula π.b p.2))
  let res := pcLinesToPFBuilder π.b π.wf hyps π.maxDepth (fun _ hw => pcProof_wireDepth_le_maxDepth π hw)
    π.lines [] b0 [] rfl (fun _ hk => by simp at hk) π.valid
  have hfl := wireToFormula_size_le_of_maxDepth π.b π.maxDepth (fun _ hw => pcProof_wireDepth_le_maxDepth π hw) π.lhs_lt
  have hfr := wireToFormula_size_le_of_maxDepth π.b π.maxDepth (fun _ hw => pcProof_wireDepth_le_maxDepth π hw) π.rhs_lt
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, PFLine.size]
  change res.1.size + _ + _ + 1 ≤ _
  have hsz2 : res.1.size ≤ π.lines.length * (900 * 2 ^ (π.maxDepth + 1) + 2000) :=
    Nat.le_trans res.2.2.2.1 (by rw [show b0.size = 0 from rfl, Nat.zero_add])
  omega

/-- **Unconditional Ring Soundness of `P_c(R)` (`PCProof.sound`):**
Over every commutative `R`-algebra `(S, ι)` and assignment `x : Fin n → S`, a `PCProof` of
`lhs = rhs` from `hyps` implies `π.b.evalWire ι x lhs = π.b.evalWire ι x rhs` whenever all
`hyps` hold at `(ι, x)`. -/
theorem PCProof.sound {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) (x : Fin n → S)
    (hhyps : ∀ p ∈ hyps, π.b.evalWire ι x p.1 = π.b.evalWire ι x p.2) :
    π.b.evalWire ι x lhs = π.b.evalWire ι x rhs := by
  have h := (pcProof_to_pfProof π).sound ι x (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; simpa only [wireToFormula_evalHom] using hhyps p hp)
  simpa only [wireToFormula_evalHom] using h

/-- **Formal Polynomial Identity Soundness (`PCProof.sound_toMvPoly`):**
An assumption-free `PCProof R n [] lhs rhs` establishes exact formal identity
`(π.b.toCircuit lhs).toMvPoly = (π.b.toCircuit rhs).toMvPoly` in `MvPolynomial (Fin n) R`. -/
theorem PCProof.sound_toMvPoly {R : Type} [CommRing R] {n : Nat} {lhs rhs : Nat}
    (π : PCProof R n [] lhs rhs) :
    (π.b.toCircuit lhs).toMvPoly = (π.b.toCircuit rhs).toMvPoly :=
  π.sound MvPolynomial.C MvPolynomial.X (fun _ h => False.elim (List.not_mem_nil h))

/-! ### Compositional Substitution on `PCProof` -/

private def substPCGate {R : Type} {k : Nat} (n : Nat) (subList : List Nat) (offset idx : Nat) :
    AlgGate R k → AlgGate R n
  | .const c => .const c
  | .var v => .add (subList.getD v.val 0) 0
  | .add i j => .add (if i < idx then offset + i else 0) (if j < idx then offset + j else 0)
  | .mul i j => .mul (if i < idx then offset + i else 0) (if j < idx then offset + j else 0)

private def substPCGates {R : Type} {k : Nat} (n : Nat) (subList : List Nat) (offset : Nat) :
    Nat → List (AlgGate R k) → List (AlgGate R n)
  | _, [] => []
  | idx, g :: gs => substPCGate n subList offset idx g :: substPCGates n subList offset (idx + 1) gs

private theorem substPCGates_length {R : Type} {k n : Nat} (subList : List Nat) (offset idx : Nat)
    (gs : List (AlgGate R k)) : (substPCGates n subList offset idx gs).length = gs.length := by
  induction gs generalizing idx with | nil => rfl | cons _ gs ih => simp [substPCGates, ih]

private theorem substPCGates_valid {R : Type} {k : Nat} (n : Nat) (subList : List Nat) (offset : Nat)
    (h0 : 0 < offset) (hsub : ∀ v : Fin k, subList.getD v.val 0 < offset) :
    ∀ (idx : Nat) (gs : List (AlgGate R k)), algGatesValid idx gs = true →
      algGatesValid (offset + idx) (substPCGates n subList offset idx gs) = true
  | _, [], _ => rfl
  | idx, g :: gs, hv => by
      simp only [algGatesValid, Bool.and_eq_true] at hv
      have hgate : @AlgGate.valid R n (offset + idx) (substPCGate n subList offset idx g) = true := by
        cases g with
        | const _ => rfl
        | var v =>
            simp only [substPCGate, AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Nat.lt_of_lt_of_le (hsub v) (Nat.le_add_right _ _),
              Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _)⟩
        | add i j | mul i j =>
            have hgv := hv.1
            simp only [substPCGate, AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv ⊢
            simp only [hgv.1, hgv.2, ↓reduceIte]; omega
      have hrest := substPCGates_valid n subList offset h0 hsub (idx + 1) gs hv.2
      simp only [substPCGates, algGatesValid, Bool.and_eq_true]
      exact ⟨hgate, by rwa [show offset + idx + 1 = offset + (idx + 1) by omega]⟩

private theorem substPCGates_getElem? {R : Type} {k n : Nat} (subList : List Nat) (offset : Nat)
    (gs : List (AlgGate R k)) (hwf : algGatesValid 0 gs = true) {w : Nat} (hw : w < gs.length) :
    let out := substPCGates n subList offset 0 gs
    out[w]? = some (match gs[w]'hw with
      | .const c => .const c | .var v => .add (subList.getD v.val 0) 0
      | .add i j => .add (offset + i) (offset + j) | .mul i j => .mul (offset + i) (offset + j)) := by
  have hgen : ∀ (idx : Nat) (l : List (AlgGate R k)) (w' : Nat) (hw' : w' < l.length),
      algGatesValid idx l = true →
      let out := substPCGates n subList offset idx l
      out[w']? = some (match l[w']'hw' with
        | .const c => .const c | .var v => .add (subList.getD v.val 0) 0
        | .add i j => .add (offset + i) (offset + j) | .mul i j => .mul (offset + i) (offset + j)) := by
    intro idx l
    induction l generalizing idx with
    | nil => intro _ hw'; exact absurd hw' (Nat.not_lt_zero _)
    | cons g gs ih =>
        intro w' hw' hv; simp only [algGatesValid, Bool.and_eq_true] at hv
        cases w' with
        | zero =>
            simp only [substPCGates, substPCGate, List.getElem?_cons_zero, List.getElem_cons_zero]; congr 1
            cases hg : g with
            | const _ | var _ => rfl
            | add i j | mul i j =>
                rw [hg] at hv; have hgv := hv.1
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgv; simp [hgv.1, hgv.2]
        | succ w'' => exact ih (idx + 1) w'' (Nat.lt_of_succ_lt_succ hw') hv.2
  exact hgen 0 gs w hw hwf

/-- Shift wire indices inside a `PCLine` by `off` (used by `PCProof.subst`). -/
def shiftPCLine (off : Nat) (l : PCLine) : PCLine :=
  { rule := l.rule, lhs := off + l.lhs, rhs := off + l.rhs }

private theorem pcValid_subst_shift {R : Type} [CommRing R] {k n : Nat}
    (bSrc : AlgBuilder R k) (hwfSrc : algGatesValid 0 bSrc.gates = true)
    (bTgt : AlgBuilder R n) (subList : List Nat) (bNew : AlgBuilder R n)
    (hbNew : bNew.gates = bTgt.gates ++ substPCGates n subList bTgt.gates.length 0 bSrc.gates)
    (hyps : List (Nat × Nat)) :
    ∀ (prev : List (Nat × Nat)) (ls : List PCLine),
      PCValid bSrc hyps prev ls →
      PCValid bNew (hyps.map fun p => (bTgt.gates.length + p.1, bTgt.gates.length + p.2))
        (prev.map fun p => (bTgt.gates.length + p.1, bTgt.gates.length + p.2))
        (ls.map (shiftPCLine bTgt.gates.length)) := by
  let off := bTgt.gates.length
  have hlenNew : bNew.gates.length = off + bSrc.gates.length := by
    rw [hbNew, List.length_append, substPCGates_length]
  have hgate : ∀ {w : Nat} {g : AlgGate R k}, bSrc.gates[w]? = some g →
      bNew.gates[off + w]? = some (match g with
        | .const c => .const c | .var v => .add (subList.getD v.val 0) 0
        | .add i j => .add (off + i) (off + j) | .mul i j => .mul (off + i) (off + j)) := by
    intro w g hwg
    have hw : w < bSrc.gates.length := by
      by_contra hc; rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hwg; cases hwg
    rw [List.getElem?_eq_getElem hw] at hwg
    rw [hbNew, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      substPCGates_getElem? subList off bSrc.gates hwfSrc hw, Option.some.inj hwg]
  intro prev ls hval
  induction ls generalizing prev with
  | nil => trivial
  | cons l ls ih =>
      rcases hval with ⟨⟨hll, hrl, hrule⟩, htl⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · dsimp only [shiftPCLine]; rw [hlenNew]; exact Nat.add_lt_add_left hll _
      · dsimp only [shiftPCLine]; rw [hlenNew]; exact Nat.add_lt_add_left hrl _
      cases hr : l.rule <;> simp only [shiftPCLine, hr] at hrule ⊢
      · rw [hrule]
      · rw [List.getElem?_eq_getElem hll, List.getElem?_eq_getElem hrl] at hrule
        rw [hgate (List.getElem?_eq_getElem hll), hgate (List.getElem?_eq_getElem hrl), Option.some.inj hrule]
      · obtain ⟨hi, h1, h2⟩ := hrule; exact ⟨by simp [hi], by simp [h1], by simp [h2]⟩
      · obtain ⟨hi, hj, hm, h1, h2⟩ := hrule
        exact ⟨by simp [hi], by simp [hj], by simp [hm], by simp [h1], by simp [h2]⟩
      · obtain ⟨hi, hj, a₁, b₁, a₂, b₂, hg1, hg2, hp1, hp2⟩ := hrule
        exact ⟨by simp [hi], by simp [hj], off + a₁, off + b₁, off + a₂, off + b₂,
          hgate hg1, hgate hg2, by dsimp only [off]; simp [hp1], by dsimp only [off]; simp [hp2]⟩
      · obtain ⟨hi, hj, a₁, b₁, a₂, b₂, hg1, hg2, hp1, hp2⟩ := hrule
        exact ⟨by simp [hi], by simp [hj], off + a₁, off + b₁, off + a₂, off + b₂,
          hgate hg1, hgate hg2, by dsimp only [off]; simp [hp1], by dsimp only [off]; simp [hp2]⟩
      · obtain ⟨ab, x, y, z, yz, hg1, hg2, hg3, hg4⟩ := hrule
        exact ⟨off + ab, off + x, off + y, off + z, off + yz, hgate hg1, hgate hg2, hgate hg3, hgate hg4⟩
      · obtain ⟨x, y, hg1, hg2⟩ := hrule; exact ⟨off + x, off + y, hgate hg1, hgate hg2⟩
      · obtain ⟨z, hg1, hg2⟩ := hrule; exact ⟨off + z, hgate hg1, hgate hg2⟩
      · obtain ⟨x, mx, m1, hg1, hg2, hg3, hg4⟩ := hrule
        exact ⟨off + x, off + mx, off + m1, hgate hg1, hgate hg2, hgate hg3, hgate hg4⟩
      · obtain ⟨ab, x, y, z, yz, hg1, hg2, hg3, hg4⟩ := hrule
        exact ⟨off + ab, off + x, off + y, off + z, off + yz, hgate hg1, hgate hg2, hgate hg3, hgate hg4⟩
      · obtain ⟨x, y, hg1, hg2⟩ := hrule; exact ⟨off + x, off + y, hgate hg1, hgate hg2⟩
      · obtain ⟨o, hg1, hg2⟩ := hrule; exact ⟨off + o, hgate hg1, hgate hg2⟩
      · obtain ⟨x, yz, y, z, xy, xz, hg1, hg2, hg3, hg4, hg5⟩ := hrule
        exact ⟨off + x, off + yz, off + y, off + z, off + xy, off + xz,
          hgate hg1, hgate hg2, hgate hg3, hgate hg4, hgate hg5⟩
      · obtain ⟨u, v, x, y, hg1, hg2, hg3, hg4⟩ := hrule
        exact ⟨off + u, off + v, x, y, hgate hg1, hgate hg2, hgate hg3, hgate hg4⟩
      · obtain ⟨u, v, x, y, hg1, hg2, hg3, hg4⟩ := hrule
        exact ⟨off + u, off + v, x, y, hgate hg1, hgate hg2, hgate hg3, hgate hg4⟩
      · obtain ⟨hidx, h1, h2⟩ := hrule; exact ⟨by simp [hidx], by simp [h1], by simp [h2]⟩
      · simpa [List.map_append, List.map_singleton, shiftPCLine] using ih (prev ++ [(l.lhs, l.rhs)]) htl

/-- Compositional substitution on `PCProof`: embeds a `k`-variable `PCProof` onto a seeded,
well-formed `n`-variable builder `bTgt` at variable wires `subWires : Fin k → Nat`. -/
def PCProof.subst {R : Type} [CommRing R] {k n : Nat}
    (bTgt : AlgBuilder R n) (hsTgt : bTgt.Seeded) (hwfTgt : algGatesValid 0 bTgt.gates = true)
    (subWires : Fin k → Nat) (hsub : ∀ v : Fin k, subWires v < bTgt.gates.length)
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R k hyps lhs rhs) :
    PCProof R n (hyps.map fun p => (bTgt.gates.length + p.1, bTgt.gates.length + p.2))
      (bTgt.gates.length + lhs) (bTgt.gates.length + rhs) :=
  let subList := (List.finRange k).map subWires
  let off := bTgt.gates.length
  let bNew : AlgBuilder R n := { gates := bTgt.gates ++ substPCGates n subList off 0 π.b.gates }
  have hlen3 : 3 ≤ off := AlgBuilder.IsPrefix.length_le hsTgt
  have hsubList : ∀ v : Fin k, subList.getD v.val 0 < off := fun v => by
    have hget : subList.getD v.val 0 = subWires v := by simp [subList, List.getD_eq_getElem?_getD]
    rw [hget]; exact hsub v
  have hwfNew : algGatesValid 0 bNew.gates = true := by
    dsimp only [bNew]; rw [algGatesValid_append, Bool.and_eq_true, Nat.zero_add]
    exact ⟨hwfTgt, substPCGates_valid n subList off (by omega) hsubList 0 π.b.gates π.wf⟩
  have hlenNew : bNew.gates.length = off + π.b.gates.length := by
    simp [bNew, List.length_append, substPCGates_length, off]
  { b := bNew, wf := hwfNew,
    lhs_lt := by rw [hlenNew]; exact Nat.add_lt_add_left π.lhs_lt _,
    rhs_lt := by rw [hlenNew]; exact Nat.add_lt_add_left π.rhs_lt _,
    hyps_lt := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; have hqt := π.hyps_lt q hq
      rw [hlenNew]; exact ⟨Nat.add_lt_add_left hqt.1 _, Nat.add_lt_add_left hqt.2 _⟩,
    lines := π.lines.map (shiftPCLine off),
    valid := pcValid_subst_shift π.b π.wf bTgt subList bNew rfl hyps [] π.lines π.valid,
    nonempty := by intro h; exact π.nonempty (List.map_eq_nil_iff.mp h),
    derives := by rw [List.getLast_map]; obtain ⟨hl, hr⟩ := π.derives; simp [shiftPCLine, hl, hr, off] }

private theorem evalAlgGates_append_local {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (x : Fin n → S) (vals : List S) (gs₁ gs₂ : List (AlgGate R n)) :
    evalAlgGates ι x vals (gs₁ ++ gs₂) = evalAlgGates ι x (evalAlgGates ι x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g _ ih => exact ih (vals ++ [evalAlgGate ι x vals g])

private theorem ht_getD_append_left {α : Type} {xs ys : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem ht_getD_append_right {α : Type} {xs ys : List α} {i : Nat} {d : α}
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem substPCGates_eval {R S : Type} [CommRing R] [CommRing S] {k n : Nat}
    (ι : R →+* S) (x : Fin n → S) (subList : List Nat) (y : Fin k → S)
    (prefixVals : List S) (h1 : 1 ≤ prefixVals.length) (h0 : prefixVals.getD 0 0 = 0)
    (hsub_lt : ∀ v : Fin k, subList.getD v.val 0 < prefixVals.length)
    (hsub : ∀ v : Fin k, prefixVals.getD (subList.getD v.val 0) 0 = y v)
    (gs : List (AlgGate R k)) (localVals : List S) :
    evalAlgGates ι x (prefixVals ++ localVals) (substPCGates n subList prefixVals.length localVals.length gs) =
      prefixVals ++ evalAlgGates ι y localVals gs := by
  induction gs generalizing localVals with
  | nil => rfl
  | cons g _ ih =>
      have hwire : ∀ w : Nat,
          (prefixVals ++ localVals).getD (if w < localVals.length then prefixVals.length + w else 0) 0 =
            localVals.getD w 0 := fun w => by
        by_cases hw : w < localVals.length
        · simp only [hw, ↓reduceIte]; rw [ht_getD_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        · have hge : localVals.length ≤ w := by omega
          simp only [hw, ↓reduceIte]; rw [ht_getD_append_left h1, h0]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      have hg : evalAlgGate ι x (prefixVals ++ localVals)
          (substPCGate n subList prefixVals.length localVals.length g) = evalAlgGate ι y localVals g := by
        cases g with
        | const _ => rfl
        | var v =>
            dsimp only [substPCGate, evalAlgGate]
            rw [ht_getD_append_left (hsub_lt v), ht_getD_append_left h1, hsub v, h0, add_zero]
        | add i j | mul i j => dsimp only [substPCGate, evalAlgGate]; rw [hwire i, hwire j]
      dsimp only [substPCGates, evalAlgGates]; rw [hg, List.append_assoc]
      have hlen : localVals.length + 1 = (localVals ++ [evalAlgGate ι y localVals g]).length := by simp
      rw [hlen]; exact ih (localVals ++ [evalAlgGate ι y localVals g])

/-- Wire evaluation semantics of `PCProof.subst`: wire `bTgt.gates.length + w` evaluates `π.b`
at `fun v => bTgt.evalWire ι x (subWires v)`. -/
theorem PCProof.subst_evalWire {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {k n : Nat}
    (bTgt : AlgBuilder R n) (hsTgt : bTgt.Seeded) (hwfTgt : algGatesValid 0 bTgt.gates = true)
    (subWires : Fin k → Nat) (hsub : ∀ v : Fin k, subWires v < bTgt.gates.length)
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R k hyps lhs rhs) (x : Fin n → S) (w : Nat) :
    (π.subst bTgt hsTgt hwfTgt subWires hsub).b.evalWire ι x (bTgt.gates.length + w) =
      π.b.evalWire ι (fun v => bTgt.evalWire ι x (subWires v)) w := by
  dsimp only [PCProof.subst, AlgBuilder.evalWire]; rw [evalAlgGates_append_local]
  have hprefLen : (evalAlgGates ι x [] bTgt.gates).length = bTgt.gates.length := by
    have hlen : ∀ (vals : List S) (l : List (AlgGate R n)),
        (evalAlgGates ι x vals l).length = vals.length + l.length := fun vals l => by
      induction l generalizing vals with
      | nil => exact (Nat.add_zero _).symm
      | cons _ _ ih => rw [evalAlgGates, ih, List.length_append, List.length_singleton, List.length_cons]; omega
    exact (hlen [] bTgt.gates).trans (Nat.zero_add _)
  have hb := hsTgt.base_wires ι x
  have h1 : 1 ≤ (evalAlgGates ι x [] bTgt.gates).length := by rw [hprefLen]; omega
  have hsub_lt : ∀ v : Fin k,
      ((List.finRange k).map subWires).getD v.val 0 < (evalAlgGates ι x [] bTgt.gates).length := fun v => by
    have hv : v.val < ((List.finRange k).map subWires).length := by simp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some,
      List.getElem_map, List.getElem_finRange]
    rw [hprefLen]; exact hsub v
  have hsub_ev : ∀ v : Fin k, (evalAlgGates ι x [] bTgt.gates).getD
      (((List.finRange k).map subWires).getD v.val 0) 0 = bTgt.evalWire ι x (subWires v) := fun v => by
    have hv : v.val < ((List.finRange k).map subWires).length := by simp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some,
      List.getElem_map, List.getElem_finRange]; rfl
  have hgen := substPCGates_eval ι x ((List.finRange k).map subWires)
    (fun v => bTgt.evalWire ι x (subWires v)) (evalAlgGates ι x [] bTgt.gates)
    h1 hb.2.1 hsub_lt hsub_ev π.b.gates []
  simp only [List.append_nil, List.length_nil, hprefLen] at hgen
  rw [hgen, ht_getD_append_right (by rw [hprefLen]; exact Nat.le_add_right _ _),
    hprefLen, Nat.add_sub_cancel_left]; rfl

/-! ### Incremental Builder (`PCState`, `PCRes`) and Core Circuit-Proof Combinators -/

/-- Incremental builder accumulating both straight-line DAG gates (`b : AlgBuilder R n`) and valid
`P_c(R)` equational lines relative to wire hypotheses `hyps`. -/
structure PCState (R : Type) [CommRing R] (n : Nat) (hyps : List (Nat × Nat)) : Type where
  b : AlgBuilder R n
  seeded : b.Seeded
  wf : algGatesValid 0 b.gates = true
  hyps_lt : ∀ p ∈ hyps, p.1 < b.gates.length ∧ p.2 < b.gates.length
  lines : List PCLine
  valid : PCValid b hyps [] lines

/-- Initial `PCState` for `hyps = []` seeded with wires `0 = 0`, `1 = 1`, `2 = -1`. -/
def PCState.init (R : Type) [CommRing R] (n : Nat) : PCState R n [] :=
  ⟨AlgBuilder.init R n, AlgBuilder.IsPrefix.refl _, rfl, fun _ h => False.elim (List.not_mem_nil h), [], trivial⟩

/-- Prefix relation between two `PCState`s (`b` and `lines` both grow monotonically). -/
def PCState.IsPrefix {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} (s₁ s₂ : PCState R n hyps) : Prop :=
  s₁.b.IsPrefix s₂.b ∧ ∃ tail : List PCLine, s₂.lines = s₁.lines ++ tail

/-- Reflexivity of `PCState.IsPrefix`. -/
theorem PCState.IsPrefix.refl {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) : s.IsPrefix s :=
  ⟨AlgBuilder.IsPrefix.refl _, [], (List.append_nil _).symm⟩

/-- Transitivity of `PCState.IsPrefix`. -/
theorem PCState.IsPrefix.trans {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ s₃ : PCState R n hyps} (h12 : s₁.IsPrefix s₂) (h23 : s₂.IsPrefix s₃) : s₁.IsPrefix s₃ :=
  ⟨h12.1.trans h23.1, by
    obtain ⟨t1, h1⟩ := h12.2; obtain ⟨t2, h2⟩ := h23.2
    exact ⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩⟩

/-- Certificate that `PCState` `s` derives `w₁ = w₂` at line index `i`. -/
def PCState.HasEq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (i w₁ w₂ : Nat) : Prop :=
  ∃ hi : i < s.lines.length, (s.lines[i]'hi).lhs = w₁ ∧ (s.lines[i]'hi).rhs = w₂

/-- Monotonicity of `PCState.HasEq` along `PCState.IsPrefix`. -/
theorem PCState.HasEq.mono {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ : PCState R n hyps} (hp : s₁.IsPrefix s₂) {i w₁ w₂ : Nat} (h : s₁.HasEq i w₁ w₂) :
    s₂.HasEq i w₁ w₂ := by
  obtain ⟨tail, htail⟩ := hp.2; obtain ⟨hi, hl, hr⟩ := h
  have hi2 : i < s₂.lines.length := by rw [htail, List.length_append]; omega
  have he : s₂.lines[i]'hi2 = s₁.lines[i]'hi := by simp only [htail, List.getElem_append_left hi]
  exact ⟨hi2, by rw [he, hl], by rw [he, hr]⟩

/-- Result of an incremental `P_c(R)` step proving `w₁ = w₂` using `≤ G` extra gates and `≤ L`
extra proof lines. -/
structure PCRes {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (w₁ w₂ G L : Nat) : Type where
  s : PCState R n hyps
  idx : Nat
  pref : s₀.IsPrefix s
  gates_le : s.b.gates.length ≤ s₀.b.gates.length + G
  lines_le : s.lines.length ≤ s₀.lines.length + L
  w1_lt : w₁ < s.b.gates.length
  w2_lt : w₂ < s.b.gates.length
  hasEq : s.HasEq idx w₁ w₂

/-- Relax gate and line budgets of a `PCRes`. -/
def PCRes.weaken {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G₁ G₂ L₁ L₂ : Nat}
    (r : PCRes s₀ w₁ w₂ G₁ L₁) (hG : G₁ ≤ G₂) (hL : L₁ ≤ L₂) : PCRes s₀ w₁ w₂ G₂ L₂ :=
  ⟨r.s, r.idx, r.pref, Nat.le_trans r.gates_le (Nat.add_le_add_left hG _),
    Nat.le_trans r.lines_le (Nat.add_le_add_left hL _), r.w1_lt, r.w2_lt, r.hasEq⟩

/-- Push one valid `AlgGate` onto a `PCState`, returning the new state and output wire index. -/
def PCState.pushGate {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (g : AlgGate R n) (hg : g.valid s.b.gates.length = true) :
    { p : PCState R n hyps × Nat //
      s.IsPrefix p.1 ∧ p.1.b.gates = s.b.gates ++ [g] ∧ p.1.lines = s.lines ∧ p.2 = s.b.gates.length } :=
  let b' : AlgBuilder R n := { gates := s.b.gates ++ [g] }; let hp : s.b.IsPrefix b' := ⟨[g], rfl⟩
  let hwf' : algGatesValid 0 b'.gates = true := by
    dsimp only [b']; rw [algGatesValid_append, Bool.and_eq_true, Nat.zero_add]
    exact ⟨s.wf, by simpa [algGatesValid] using hg⟩
  let s' : PCState R n hyps := ⟨b', s.seeded.mono hp, hwf', fun q hq => let h := s.hyps_lt q hq
    ⟨Nat.lt_of_lt_of_le h.1 hp.length_le, Nat.lt_of_lt_of_le h.2 hp.length_le⟩, s.lines, s.valid.mono hp⟩
  ⟨(s', s.b.gates.length), ⟨hp, [], (List.append_nil _).symm⟩, rfl, rfl, rfl⟩

/-- Push one validated `PCLine` onto a `PCState`. -/
def PCState.pushLine {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (l : PCLine) (hl : l.Valid s.b hyps (s.lines.map fun x => (x.lhs, x.rhs))) :
    PCRes s l.lhs l.rhs 0 1 :=
  let s' : PCState R n hyps := ⟨s.b, s.seeded, s.wf, s.hyps_lt, s.lines ++ [l],
    pcValid_append s.b hyps [] s.lines [l] s.valid (by simpa using ⟨hl, trivial⟩)⟩
  ⟨s', s.lines.length, ⟨AlgBuilder.IsPrefix.refl _, [l], rfl⟩, by simp [s'], by simp [s'],
    hl.1, hl.2.1, ⟨by simp [s'], by simp [s'], by simp [s']⟩⟩

/-- Finalize a `PCRes` into a standalone `PCProof`. -/
def PCRes.toProof {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G L : Nat} (r : PCRes s₀ w₁ w₂ G L) : PCProof R n hyps w₁ w₂ :=
  let refLine : PCLine := { rule := .refl, lhs := w₂, rhs := w₂ }
  let r1 := r.s.pushLine refLine ⟨r.w2_lt, r.w2_lt, rfl⟩
  let hi1 : r.idx < (r1.s.lines.map fun x => (x.lhs, x.rhs)).length := by
    obtain ⟨hi, _, _⟩ := r.hasEq; simp [r1, PCState.pushLine]; omega
  let hj1 : r.s.lines.length < (r1.s.lines.map fun x => (x.lhs, x.rhs)).length := by simp [r1, PCState.pushLine]
  let endLine : PCLine := { rule := .trans r.idx r.s.lines.length, lhs := w₁, rhs := w₂ }
  let hend : endLine.Valid r1.s.b hyps (r1.s.lines.map fun x => (x.lhs, x.rhs)) := by
    obtain ⟨hi, hl, hr⟩ := r.hasEq; let ps := r1.s.lines.map fun x => (x.lhs, x.rhs)
    have h1 : ps[r.idx]'hi1 = (w₁, w₂) := by
      dsimp only [ps]; rw [List.getElem_map]; simp only [r1, PCState.pushLine, List.getElem_append_left hi, hl, hr]
    have h2 : ps[r.s.lines.length]'hj1 = (w₂, w₂) := by
      dsimp only [ps]; rw [List.getElem_map]; simp [r1, PCState.pushLine, refLine]
    refine ⟨r.w1_lt, r.w2_lt, hi1, hj1, ?_, ?_, ?_⟩
    · change (ps[r.idx]'hi1).2 = (ps[r.s.lines.length]'hj1).1; rw [h1, h2]
    · change w₁ = (ps[r.idx]'hi1).1; rw [h1]
    · change w₂ = (ps[r.s.lines.length]'hj1).2; rw [h2]
  let r2 := r1.s.pushLine endLine hend
  have hne : r2.s.lines ≠ [] := by simp [r2, PCState.pushLine]
  ⟨r2.s.b, r2.s.wf, r2.w1_lt, r2.w2_lt, r2.s.hyps_lt, r2.s.lines, r2.s.valid, hne, by
    dsimp only [r2, PCState.pushLine]; rw [List.getLast_append_singleton]; exact ⟨rfl, rfl⟩⟩

/-- Push reflexivity `w = w` in `0` gates and `1` line. -/
def pcRefl {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length) : PCRes s w w 0 1 :=
  s.pushLine { rule := .refl, lhs := w, rhs := w } ⟨hw, hw, rfl⟩

/-- Push same-gate equality `w₁ = w₂` when `s.b.gates[w₁]? = s.b.gates[w₂]?`. -/
def pcSameGate {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {w₁ w₂ : Nat} (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length)
    (heq : s.b.gates[w₁]? = s.b.gates[w₂]?) : PCRes s w₁ w₂ 0 1 :=
  s.pushLine { rule := .sameGate, lhs := w₁, rhs := w₂ } ⟨h1, h2, heq⟩

/-- Push symmetry `w₂ = w₁` from `w₁ = w₂`. -/
def pcSymm {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {i w₁ w₂ : Nat} (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length)
    (h : s.HasEq i w₁ w₂) : PCRes s w₂ w₁ 0 1 :=
  s.pushLine { rule := .symm i, lhs := w₂, rhs := w₁ }
    (by obtain ⟨hi, hl, hr⟩ := h; exact ⟨h2, h1, by simpa using hi, by simp [hr], by simp [hl]⟩)

/-- Push transitivity `w₁ = w₃` from `w₁ = w₂` and `w₂ = w₃`. -/
def pcTrans {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {i j w₁ w₂ w₃ : Nat} (h1lt : w₁ < s.b.gates.length) (h3lt : w₃ < s.b.gates.length)
    (h1 : s.HasEq i w₁ w₂) (h2 : s.HasEq j w₂ w₃) : PCRes s w₁ w₃ 0 1 :=
  s.pushLine { rule := .trans i j, lhs := w₁, rhs := w₃ } (by
    obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
    exact ⟨h1lt, h3lt, by simpa using hi, by simpa using hj, by simp [hr1, hl2], by simp [hl1], by simp [hr2]⟩)

/-- Prefix-aware sequential composition of `PCRes` derivations via transitivity. -/
def PCRes.thenTransP {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ w₃ G₁ G₂ L₁ L₂ : Nat} (r1 : PCRes s₀ w₁ w₂ G₁ L₁)
    (k : ∀ s : PCState R n hyps, s₀.IsPrefix s → PCRes s w₂ w₃ G₂ L₂) :
    PCRes s₀ w₁ w₃ (G₁ + G₂) (L₁ + L₂ + 1) :=
  let r2 := k r1.s r1.pref
  let r3 := pcTrans r2.s (Nat.lt_of_lt_of_le r1.w1_lt r2.pref.1.length_le) r2.w2_lt (r1.hasEq.mono r2.pref) r2.hasEq
  ⟨r3.s, r3.idx, r1.pref.trans (r2.pref.trans r3.pref),
    by have g1 := r1.gates_le; have g2 := r2.gates_le; have g3 := r3.gates_le; omega,
    by have l1 := r1.lines_le; have l2 := r2.lines_le; have l3 := r3.lines_le; omega, r3.w1_lt, r3.w2_lt, r3.hasEq⟩

/-- Symmetry combinator on `PCRes`. -/
def pcSymmM {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G L : Nat} (r : PCRes s₀ w₁ w₂ G L) : PCRes s₀ w₂ w₁ G (L + 1) :=
  let r2 := pcSymm r.s r.w1_lt r.w2_lt r.hasEq
  ⟨r2.s, r2.idx, r.pref.trans r2.pref, by have g1 := r.gates_le; have g2 := r2.gates_le; omega,
    by have l1 := r.lines_le; have l2 := r2.lines_le; omega, r2.w1_lt, r2.w2_lt, r2.hasEq⟩

/-- Push hypothesis `hyps[idx].1 = hyps[idx].2`. -/
def pcHyp {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (idx : Nat) (hidx : idx < hyps.length) :
    PCRes s (hyps[idx]'hidx).1 (hyps[idx]'hidx).2 0 1 :=
  let hmem := s.hyps_lt _ (List.getElem_mem hidx)
  s.pushLine { rule := .hyp idx, lhs := (hyps[idx]'hidx).1, rhs := (hyps[idx]'hidx).2 } ⟨hmem.1, hmem.2, hidx, rfl, rfl⟩

/-- Emit addition gate `w₁ + w₂` on `PCState`. -/
def pcEmitAdd {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {w₁ w₂ : Nat} (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length) :
    { p : PCState R n hyps × Nat //
      s.IsPrefix p.1 ∧ p.1.b.gates = s.b.gates ++ [.add w₁ w₂] ∧ p.1.lines = s.lines ∧ p.2 = s.b.gates.length } :=
  s.pushGate (.add w₁ w₂) (by simp [AlgGate.valid, h1, h2])

/-- Emit multiplication gate `w₁ * w₂` on `PCState`. -/
def pcEmitMul {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {w₁ w₂ : Nat} (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length) :
    { p : PCState R n hyps × Nat //
      s.IsPrefix p.1 ∧ p.1.b.gates = s.b.gates ++ [.mul w₁ w₂] ∧ p.1.lines = s.lines ∧ p.2 = s.b.gates.length } :=
  s.pushGate (.mul w₁ w₂) (by simp [AlgGate.valid, h1, h2])

/-- Emit constant gate `.const c` on `PCState`. -/
def pcEmitConst {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} (s : PCState R n hyps) (c : R) :
    { p : PCState R n hyps × Nat //
      s.IsPrefix p.1 ∧ p.1.b.gates = s.b.gates ++ [.const c] ∧ p.1.lines = s.lines ∧ p.2 = s.b.gates.length } :=
  s.pushGate (.const c) rfl

/-- Emit variable gate `.var v` on `PCState`. -/
def pcEmitVar {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} (s : PCState R n hyps) (v : Fin n) :
    { p : PCState R n hyps × Nat //
      s.IsPrefix p.1 ∧ p.1.b.gates = s.b.gates ++ [.var v] ∧ p.1.lines = s.lines ∧ p.2 = s.b.gates.length } :=
  s.pushGate (.var v) rfl

/-- Push `congrAdd` on already-constructed `.add` wires `lhs, rhs`. -/
def pcCongrAddWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {i j lhs rhs a₁ b₁ a₂ b₂ : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.add a₁ b₁)) (hgr : s.b.gates[rhs]? = some (.add a₂ b₂))
    (h1 : s.HasEq i a₁ a₂) (h2 : s.HasEq j b₁ b₂) : PCRes s lhs rhs 0 1 :=
  s.pushLine { rule := .congrAdd i j, lhs := lhs, rhs := rhs } (by
    obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
    exact ⟨hll, hrl, by simpa using hi, by simpa using hj, a₁, b₁, a₂, b₂,
      hgl, hgr, by simp [hl1, hr1], by simp [hl2, hr2]⟩)

/-- Push `congrMul` on already-constructed `.mul` wires `lhs, rhs`. -/
def pcCongrMulWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {i j lhs rhs a₁ b₁ a₂ b₂ : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.mul a₁ b₁)) (hgr : s.b.gates[rhs]? = some (.mul a₂ b₂))
    (h1 : s.HasEq i a₁ a₂) (h2 : s.HasEq j b₁ b₂) : PCRes s lhs rhs 0 1 :=
  s.pushLine { rule := .congrMul i j, lhs := lhs, rhs := rhs } (by
    obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
    exact ⟨hll, hrl, by simpa using hi, by simpa using hj, a₁, b₁, a₂, b₂,
      hgl, hgr, by simp [hl1, hr1], by simp [hl2, hr2]⟩)

/-- Push `addComm` proving `a + b = b + a` given existing `.add` wires `lhs, rhs`. -/
def pcAddCommWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs rhs a b : Nat} (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.add a b)) (hgr : s.b.gates[rhs]? = some (.add b a)) : PCRes s lhs rhs 0 1 :=
  s.pushLine { rule := .addComm, lhs := lhs, rhs := rhs } ⟨hll, hrl, a, b, hgl, hgr⟩

/-- Push `mulComm` proving `a * b = b * a` given existing `.mul` wires `lhs, rhs`. -/
def pcMulCommWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs rhs a b : Nat} (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.mul a b)) (hgr : s.b.gates[rhs]? = some (.mul b a)) : PCRes s lhs rhs 0 1 :=
  s.pushLine { rule := .mulComm, lhs := lhs, rhs := rhs } ⟨hll, hrl, a, b, hgl, hgr⟩

/-- Push `zeroAdd` proving `0 + w = w` on an existing `.add z w` wire where `z` is `.const 0`. -/
def pcZeroAddWire {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs z w : Nat} (hll : lhs < s.b.gates.length) (hw : w < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.add z w)) (hgz : s.b.gates[z]? = some (.const 0)) : PCRes s lhs w 0 1 :=
  s.pushLine { rule := .zeroAdd, lhs := lhs, rhs := w } ⟨hll, hw, z, hgl, hgz⟩

/-- Push `oneMul` proving `1 * w = w` on an existing `.mul o w` wire where `o` is `.const 1`. -/
def pcOneMulWire {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs o w : Nat} (hll : lhs < s.b.gates.length) (hw : w < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.mul o w)) (hgo : s.b.gates[o]? = some (.const 1)) : PCRes s lhs w 0 1 :=
  s.pushLine { rule := .oneMul, lhs := lhs, rhs := w } ⟨hll, hw, o, hgl, hgo⟩

/-- Derive `0 + w = w` by emitting `.add 0 w` on `s` (`1` gate, `1` line). -/
def pcZeroAdd {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length) : Σ' lhs : Nat, PCRes s lhs w 1 1 :=
  have hs3 : 3 ≤ s.b.gates.length := s.seeded.length_le
  let p := pcEmitAdd s (by omega : 0 < s.b.gates.length) hw
  have h0eq : p.1.1.b.gates[0]? = some (.const 0) := by
    obtain ⟨extra, he⟩ := s.seeded; rw [p.2.2.1, he, List.append_assoc]; rfl
  have hgl : p.1.1.b.gates[p.1.2]? = some (.add 0 w) := by
    rw [p.2.2.1, p.2.2.2.2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hw1 : p.1.2 < p.1.1.b.gates.length := by rw [p.2.2.1, p.2.2.2.2]; simp
  let r := pcZeroAddWire p.1.1 hw1 (Nat.lt_of_lt_of_le hw p.2.1.1.length_le) hgl h0eq
  ⟨p.1.2, ⟨r.s, r.idx, p.2.1.trans r.pref,
    by have g2 := r.gates_le; rw [p.2.2.1, List.length_append, List.length_singleton] at g2; omega,
    by have l2 := r.lines_le; rw [p.2.2.2.1] at l2; exact l2, r.w1_lt, r.w2_lt, r.hasEq⟩⟩

/-! ## Section 3: Balanced Matrix Algebra, Trace Cyclicity, & Berkowitz Bounds -/

/-! ### DAG Well-Formedness (`algGatesValid`), All-Gate Depth (`AllWireDepthBounded`), & `PCState.liftEmit` -/

private theorem ht_seeded_len3 {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) : 3 ≤ b.gates.length := hs.length_le

private theorem ht_getD_zero_cases {α : Type} (xs : List α) (d : α) :
    xs.getD 0 d ∈ xs ∨ xs.getD 0 d = d := by
  cases xs with | nil => exact Or.inr rfl | cons _ _ => exact Or.inl List.mem_cons_self

/-- `AlgBuilder.push` preserves `algGatesValid 0` whenever `g.valid b.gates.length = true`. -/
theorem algGatesValid_push {R : Type} {V : Nat} {b : AlgBuilder R V} (hwf : algGatesValid 0 b.gates = true)
    (g : AlgGate R V) (hg : g.valid b.gates.length = true) :
    algGatesValid 0 (b.push g).1.gates = true := by
  dsimp only [AlgBuilder.push]; rw [algGatesValid_append, Bool.and_eq_true, Nat.zero_add]
  exact ⟨hwf, by simpa [algGatesValid] using hg⟩

/-- `AlgBuilder.emitAdd` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitAdd {R : Type} {V : Nat} {b : AlgBuilder R V} (hwf : algGatesValid 0 b.gates = true)
    {i j : Nat} (hi : i < b.gates.length) (hj : j < b.gates.length) :
    algGatesValid 0 (b.emitAdd i j).1.gates = true :=
  algGatesValid_push hwf (.add i j) (by simp [AlgGate.valid, hi, hj])

/-- `AlgBuilder.emitMul` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitMul {R : Type} {V : Nat} {b : AlgBuilder R V} (hwf : algGatesValid 0 b.gates = true)
    {i j : Nat} (hi : i < b.gates.length) (hj : j < b.gates.length) :
    algGatesValid 0 (b.emitMul i j).1.gates = true :=
  algGatesValid_push hwf (.mul i j) (by simp [AlgGate.valid, hi, hj])

/-- `AlgBuilder.emitNeg` preserves `algGatesValid 0` on seeded builders. -/
theorem algGatesValid_emitNeg {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true) {w : Nat} (hw : w < b.gates.length) :
    algGatesValid 0 (b.emitNeg w).1.gates = true :=
  have := ht_seeded_len3 hs
  algGatesValid_push hwf (.mul 2 w) (by simp [AlgGate.valid, hw]; omega)

/-- Generic `algGatesValid 0` preservation across `emitFinFun`. -/
theorem algGatesValid_emitFinFun {R : Type} {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β) (Q : AlgBuilder R V → Fin k → β → Prop)
      (_hQ : ∀ {b₁ b₂} (i : Fin k) (y : β), Q b₁ i y → b₁.IsPrefix b₂ → Q b₂ i y)
      {b : AlgBuilder R V} (_hwf : algGatesValid 0 b.gates = true)
      (_hf : ∀ {b' : AlgBuilder R V} (i : Fin k), b.IsPrefix b' → algGatesValid 0 b'.gates = true →
        b'.IsPrefix (f b' i).1 ∧ algGatesValid 0 (f b' i).1.gates = true ∧ Q (f b' i).1 i (f b' i).2),
      let res := emitFinFun k f b
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ i : Fin k, Q res.1 i (res.2 i)
  | 0, _, _, _, b, hwf, _ => ⟨AlgBuilder.IsPrefix.refl b, hwf, fun i => i.elim0⟩
  | k + 1, f, Q, hQ, b, hwf, hf => by
      dsimp only [emitFinFun]; have h0 := hf 0 (AlgBuilder.IsPrefix.refl b) hwf; let s0 := f b 0
      have ih := algGatesValid_emitFinFun k (fun b' j => f b' j.succ) (fun b' j y => Q b' j.succ y)
        (fun j y hq hp => hQ j.succ y hq hp) h0.2.1 (fun j hpb' hwf' => hf j.succ (h0.1.trans hpb') hwf')
      refine ⟨h0.1.trans ih.1, ih.2.1, fun i => Fin.cases (hQ 0 s0.2 h0.2.2 ih.1) (fun j => ih.2.2 j) i⟩

/-- Generic `algGatesValid 0` preservation across `emitMatFromFn`. -/
theorem algGatesValid_emitMatFromFn {R : Type} {V r c : Nat}
    (f : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat) {b : AlgBuilder R V}
    (hwf : algGatesValid 0 b.gates = true) (hf : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c),
      b.IsPrefix b' → algGatesValid 0 b'.gates = true →
      b'.IsPrefix (f b' i j).1 ∧ algGatesValid 0 (f b' i j).1.gates = true ∧ (f b' i j).2 < (f b' i j).1.gates.length) :
    let res := emitMatFromFn r c f b
    b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ i j, res.2 i j < res.1.gates.length := by
  dsimp only [emitMatFromFn]
  have hout := algGatesValid_emitFinFun r (fun b₁ i => emitFinFun c (fun b₂ j => f b₂ i j) b₁)
    (fun b' i row => ∀ j : Fin c, row j < b'.gates.length)
    (fun i row hq hp j => Nat.lt_of_lt_of_le (hq j) hp.length_le) hwf
    (fun i hpi hwfi => algGatesValid_emitFinFun c (fun b₂ j => f b₂ i j)
      (fun b' _ w => w < b'.gates.length) (fun _ _ hw hp => Nat.lt_of_lt_of_le hw hp.length_le)
      hwfi (fun j hpj hwfj => hf i j (hpi.trans hpj) hwfj))
  exact ⟨hout.1, hout.2.1, fun i j => hout.2.2 i j⟩

/-- `emitPairAddPass` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitPairAddPass {R : Type} {V : Nat} :
    ∀ (ws : List Nat) (b : AlgBuilder R V),
      algGatesValid 0 b.gates = true → (∀ w ∈ ws, w < b.gates.length) →
      let res := emitPairAddPass b ws
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ w ∈ res.2, w < res.1.gates.length
  | [], b, hwf, _ => ⟨AlgBuilder.IsPrefix.refl b, hwf, fun _ h => nomatch h⟩
  | [w], b, hwf, hws => ⟨AlgBuilder.IsPrefix.refl b, hwf, hws⟩
  | w₁ :: w₂ :: rest, b, hwf, hws => by
      dsimp only [emitPairAddPass]
      have hw1 := hws w₁ List.mem_cons_self; have hw2 := hws w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      let s1 := b.emitAdd w₁ w₂; have hp1 : b.IsPrefix s1.1 := ⟨[.add w₁ w₂], rfl⟩
      have hwf1 := algGatesValid_emitAdd hwf hw1 hw2
      have ih := algGatesValid_emitPairAddPass rest s1.1 hwf1
        (fun u hu => Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) hp1.length_le)
      refine ⟨hp1.trans ih.1, ih.2.1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · exact Nat.lt_of_lt_of_le (by simp [s1, AlgBuilder.emitAdd, AlgBuilder.push]) ih.1.length_le
      · exact ih.2.2 u htl

/-- `emitBalSumLoop` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitBalSumLoop {R : Type} {V : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (ws : List Nat),
      algGatesValid 0 b.gates = true → (∀ w ∈ ws, w < b.gates.length) →
      let res := emitBalSumLoop t b ws
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ w ∈ res.2, w < res.1.gates.length
  | 0, b, ws, hwf, hws => ⟨AlgBuilder.IsPrefix.refl b, hwf, hws⟩
  | t + 1, b, ws, hwf, hws => by
      dsimp only [emitBalSumLoop]; have hp := algGatesValid_emitPairAddPass ws b hwf hws
      have ih := algGatesValid_emitBalSumLoop t (emitPairAddPass b ws).1 (emitPairAddPass b ws).2 hp.2.1 hp.2.2
      exact ⟨hp.1.trans ih.1, ih.2.1, ih.2.2⟩

/-- `emitBalSum` preserves `algGatesValid 0` and outputs an in-bounds wire on seeded builders. -/
theorem algGatesValid_emitBalSum {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true) (ws : List Nat) (hws : ∀ w ∈ ws, w < b.gates.length) :
    let res := emitBalSum b ws
    b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ res.2 < res.1.gates.length := by
  have := ht_seeded_len3 hs
  cases ws with
  | nil => dsimp only [emitBalSum]; exact ⟨AlgBuilder.IsPrefix.refl b, hwf, by omega⟩
  | cons w₀ tl =>
      have hl := algGatesValid_emitBalSumLoop (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl) hwf hws
      dsimp only [emitBalSum]; refine ⟨hl.1, hl.2.1, ?_⟩
      rcases ht_getD_zero_cases (emitBalSumLoop (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl)).2 0 with hm | heq
      · exact hl.2.2 _ hm
      · rw [heq]; have := hl.1.length_le; omega

/-- `emitMatMul` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitMatMul {R : Type} [CommRing R] {V r m c : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true)
    {A : Matrix (Fin r) (Fin m) Nat} {B : Matrix (Fin m) (Fin c) Nat}
    (hA : ∀ i l, A i l < b.gates.length) (hB : ∀ l j, B l j < b.gates.length) :
    let res := emitMatMul b A B
    b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ i j, res.2 i j < res.1.gates.length := by
  refine algGatesValid_emitMatFromFn (fun b' i j => emitDotProd A B i j b') hwf fun {b'} i j hpb hwf' => ?_
  dsimp only [emitDotProd]
  have hP := algGatesValid_emitFinFun m (fun b₁ l => b₁.emitMul (A i l) (B l j))
    (fun b₂ _ w => w < b₂.gates.length) (fun _ _ hw hp => Nat.lt_of_lt_of_le hw hp.length_le) hwf'
    (fun {b₁} l hpb1 hwf1 => by
      have htot := hpb.trans hpb1
      exact ⟨⟨[.mul (A i l) (B l j)], rfl⟩,
        algGatesValid_emitMul hwf1 (Nat.lt_of_lt_of_le (hA i l) htot.length_le)
          (Nat.lt_of_lt_of_le (hB l j) htot.length_le), by simp [AlgBuilder.emitMul, AlgBuilder.push]⟩)
  let sP := emitFinFun m (fun b₁ l => b₁.emitMul (A i l) (B l j)) b'
  have hS := algGatesValid_emitBalSum ((hs.mono hpb).mono hP.1) hP.2.1 ((List.finRange m).map sP.2)
    (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw; exact hP.2.2 l)
  exact ⟨hP.1.trans hS.1, hS.2.1, hS.2.2⟩

private theorem ht_algGatesValid_emitLeftMulList {R : Type} [CommRing R] {V m : Nat} (P : Matrix (Fin m) (Fin m) Nat) :
    ∀ (qs : List (Matrix (Fin m) (Fin m) Nat)) {b : AlgBuilder R V},
      b.Seeded → algGatesValid 0 b.gates = true →
      (∀ i j, P i j < b.gates.length) → (∀ Q ∈ qs, ∀ i j, Q i j < b.gates.length) →
      let res := emitLeftMulList b P qs
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ M ∈ res.2, ∀ i j, M i j < res.1.gates.length
  | [], b, _, hwf, _, _ => ⟨AlgBuilder.IsPrefix.refl b, hwf, fun _ h => nomatch h⟩
  | Q :: qs, b, hs, hwf, hP, hqs => by
      dsimp only [emitLeftMulList]
      have hm1 := algGatesValid_emitMatMul hs hwf hP (hqs Q List.mem_cons_self)
      have ih := ht_algGatesValid_emitLeftMulList P qs (hs.mono hm1.1) hm1.2.1
        (fun i j => Nat.lt_of_lt_of_le (hP i j) hm1.1.length_le)
        (fun Q' hQ' i j => Nat.lt_of_lt_of_le (hqs Q' (List.mem_cons_of_mem _ hQ') i j) hm1.1.length_le)
      refine ⟨hm1.1.trans ih.1, ih.2.1, fun M hM i j => ?_⟩
      rcases List.mem_cons.mp hM with rfl | htl
      · exact Nat.lt_of_lt_of_le (hm1.2.2 i j) ih.1.length_le
      · exact ih.2.2 M htl i j

private theorem ht_algGatesValid_emitMatPowTable {R : Type} [CommRing R] {V m : Nat} (M : Matrix (Fin m) (Fin m) Nat) :
    ∀ (L : Nat) {b : AlgBuilder R V}, b.Seeded → algGatesValid 0 b.gates = true → (∀ i j, M i j < b.gates.length) →
      let res := emitMatPowTable L b M
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧
      (∀ i j, res.2.1 i j < res.1.gates.length) ∧ ∀ Q ∈ res.2.2, ∀ i j, Q i j < res.1.gates.length
  | 0, b, hs, hwf, hM => by
      dsimp only [emitMatPowTable]
      refine ⟨AlgBuilder.IsPrefix.refl b, hwf, hM, fun Q hQ i j => ?_⟩
      rcases List.mem_singleton.mp hQ with rfl
      have := ht_seeded_len3 hs; dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega
  | L + 1, b, hs, hwf, hM => by
      dsimp only [emitMatPowTable]
      have ih := ht_algGatesValid_emitMatPowTable M L hs hwf hM; let s0 := emitMatPowTable L b M
      have hSq := algGatesValid_emitMatMul (hs.mono ih.1) ih.2.1 ih.2.2.1 ih.2.2.1
      let sSq := emitMatMul s0.1 s0.2.1 s0.2.1
      have hHi := ht_algGatesValid_emitLeftMulList s0.2.1 s0.2.2 ((hs.mono ih.1).mono hSq.1) hSq.2.1
        (fun i j => Nat.lt_of_lt_of_le (ih.2.2.1 i j) hSq.1.length_le)
        (fun Q hQ i j => Nat.lt_of_lt_of_le (ih.2.2.2 Q hQ i j) hSq.1.length_le)
      refine ⟨ih.1.trans (hSq.1.trans hHi.1), hHi.2.1,
        fun i j => Nat.lt_of_lt_of_le (hSq.2.2 i j) hHi.1.length_le, fun Q hQ i j => ?_⟩
      rcases List.mem_append.mp hQ with h1 | h2
      · exact Nat.lt_of_lt_of_le (ih.2.2.2 Q h1 i j) (hSq.1.trans hHi.1).length_le
      · exact hHi.2.2 Q h2 i j

/-- `emitMatPows` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitMatPows {R : Type} [CommRing R] {V m : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true) (d : Nat)
    {M : Matrix (Fin m) (Fin m) Nat} (hM : ∀ i j, M i j < b.gates.length) :
    let res := emitMatPows b d M
    b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ k i j, res.2 k i j < res.1.gates.length := by
  have ht := ht_algGatesValid_emitMatPowTable M (Nat.log2 (d + 1) + 1) hs hwf hM
  refine ⟨ht.1, ht.2.1, fun k i j => ?_⟩
  dsimp only [emitMatPows]; let xs := (emitMatPowTable (Nat.log2 (d + 1) + 1) b M).2.2
  by_cases hk : k.val < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact ht.2.2.2 (xs[k.val]'hk) (List.getElem_mem hk) i j
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
    have := ht_seeded_len3 (hs.mono ht.1); dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega

private theorem ht_algGatesValid_emitPairMatMulPass {R : Type} [CommRing R] {V d : Nat} :
    ∀ (mats : List (Matrix (Fin d) (Fin d) Nat)) {b : AlgBuilder R V},
      b.Seeded → algGatesValid 0 b.gates = true → (∀ M ∈ mats, ∀ i j, M i j < b.gates.length) →
      let res := emitPairMatMulPass b mats
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ M ∈ res.2, ∀ i j, M i j < res.1.gates.length
  | [], b, _, hwf, _ => ⟨AlgBuilder.IsPrefix.refl b, hwf, fun _ h => nomatch h⟩
  | [M], b, _, hwf, hm => ⟨AlgBuilder.IsPrefix.refl b, hwf, hm⟩
  | M₁ :: M₂ :: rest, b, hs, hwf, hm => by
      dsimp only [emitPairMatMulPass]
      have hm1 := algGatesValid_emitMatMul hs hwf (hm M₁ List.mem_cons_self)
        (hm M₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      have ih := ht_algGatesValid_emitPairMatMulPass rest (hs.mono hm1.1) hm1.2.1
        (fun Q hQ i j => Nat.lt_of_lt_of_le
          (hm Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ)) i j) hm1.1.length_le)
      refine ⟨hm1.1.trans ih.1, ih.2.1, fun Q hQ i j => ?_⟩
      rcases List.mem_cons.mp hQ with rfl | htl
      · exact Nat.lt_of_lt_of_le (hm1.2.2 i j) ih.1.length_le
      · exact ih.2.2 Q htl i j

private theorem ht_algGatesValid_emitBalMatProdLoop {R : Type} [CommRing R] {V d : Nat} :
    ∀ (t : Nat) {b : AlgBuilder R V} (mats : List (Matrix (Fin d) (Fin d) Nat)),
      b.Seeded → algGatesValid 0 b.gates = true → (∀ M ∈ mats, ∀ i j, M i j < b.gates.length) →
      let res := emitBalMatProdLoop t b mats
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ M ∈ res.2, ∀ i j, M i j < res.1.gates.length
  | 0, b, mats, _, hwf, hm => ⟨AlgBuilder.IsPrefix.refl b, hwf, hm⟩
  | t + 1, b, mats, hs, hwf, hm => by
      dsimp only [emitBalMatProdLoop]; have hp := ht_algGatesValid_emitPairMatMulPass mats hs hwf hm
      have ih := ht_algGatesValid_emitBalMatProdLoop t (emitPairMatMulPass b mats).2 (hs.mono hp.1) hp.2.1 hp.2.2
      exact ⟨hp.1.trans ih.1, ih.2.1, ih.2.2⟩

/-- `emitBalMatProd` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitBalMatProd {R : Type} [CommRing R] {V d : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true)
    (mats : List (Matrix (Fin d) (Fin d) Nat)) (hm : ∀ M ∈ mats, ∀ i j, M i j < b.gates.length) :
    let res := emitBalMatProd b mats
    b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ i j, res.2 i j < res.1.gates.length := by
  cases mats with
  | nil =>
      refine ⟨AlgBuilder.IsPrefix.refl b, hwf, fun i j => ?_⟩
      have := ht_seeded_len3 hs; dsimp only [emitBalMatProd, idWireMat, Matrix.of_apply]; split_ifs <;> omega
  | cons M₀ tl =>
      have hl := ht_algGatesValid_emitBalMatProdLoop (Nat.log2 (M₀ :: tl).length + 1) (M₀ :: tl) hs hwf hm
      refine ⟨hl.1, hl.2.1, fun i j => ?_⟩; dsimp only [emitBalMatProd]
      rcases ht_getD_zero_cases
        (emitBalMatProdLoop (Nat.log2 (M₀ :: tl).length + 1) b (M₀ :: tl)).2 (idWireMat d) with hm' | heq
      · exact hl.2.2 _ hm' i j
      · rw [heq]; have := ht_seeded_len3 (hs.mono hl.1)
        dsimp only [idWireMat, Matrix.of_apply]; split_ifs <;> omega

/-- `emitSinglePaddedToeplitz` preserves `algGatesValid 0`. -/
theorem algGatesValid_emitSinglePaddedToeplitz {R : Type} [CommRing R] {V n : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true)
    {W : Matrix (Fin n) (Fin n) Nat} (hW : ∀ i j, W i j < b.gates.length) (t : Fin n) :
    let res := emitSinglePaddedToeplitz b W t
    b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ ∀ i j, res.2 i j < res.1.gates.length := by
  dsimp only [emitSinglePaddedToeplitz]
  let m := n - 1 - t.val; let subW := berkTrailingSubmat W t
  let rowW : Matrix (Fin 1) (Fin m) Nat := Matrix.of fun _ j => subW 0 j.succ
  let colW : Matrix (Fin m) (Fin 1) Nat := Matrix.of fun i _ => subW i.succ 0
  let minW : Matrix (Fin m) (Fin m) Nat := subW.submatrix Fin.succ Fin.succ
  have hP := algGatesValid_emitMatPows hs hwf m (M := minW) (fun _ _ => hW _ _)
  let sP := emitMatPows b m minW; have hsP := hs.mono hP.1
  have hw00 : subW 0 0 < b.gates.length := by dsimp only [subW, berkTrailingSubmat, Matrix.of_apply]; exact hW _ _
  have hN0 := algGatesValid_emitNeg hsP hP.2.1 (Nat.lt_of_lt_of_le hw00 hP.1.length_le)
  let sN := sP.1.emitNeg (subW 0 0); have hpN : sP.1.IsPrefix sN.1 := ⟨[.mul 2 (subW 0 0)], rfl⟩
  have hsN := hsP.mono hpN
  have hQ := algGatesValid_emitFinFun (m + 1) (fun b' k =>
      let s1 := emitMatMul b' rowW (sP.2 k); let s2 := emitMatMul s1.1 s1.2 colW; s2.1.emitNeg (s2.2 0 0))
    (fun b' _ w => w < b'.gates.length) (fun _ _ hw hp => Nat.lt_of_lt_of_le hw hp.length_le) hN0
    (fun {b'} k hpb' hwf' => by
      have htot := hP.1.trans (hpN.trans hpb'); have hsb' := hsN.mono hpb'
      have hm1 := algGatesValid_emitMatMul hsb' hwf' (A := rowW) (B := sP.2 k)
        (fun _ j => Nat.lt_of_lt_of_le (hW _ _) htot.length_le)
        (fun i j => Nat.lt_of_lt_of_le (hP.2.2 k i j) (hpN.trans hpb').length_le)
      let s1 := emitMatMul b' rowW (sP.2 k)
      have hm2 := algGatesValid_emitMatMul (hsb'.mono hm1.1) hm1.2.1 (A := s1.2) (B := colW)
        hm1.2.2 (fun i _ => Nat.lt_of_lt_of_le (hW _ _) (htot.trans hm1.1).length_le)
      let s2 := emitMatMul s1.1 s1.2 colW; have hp3 : s2.1.IsPrefix (s2.1.emitNeg (s2.2 0 0)).1 := ⟨[.mul 2 _], rfl⟩
      exact ⟨hm1.1.trans (hm2.1.trans hp3), algGatesValid_emitNeg ((hsb'.mono hm1.1).mono hm2.1) hm2.2.1 (hm2.2.2 0 0),
        by simp [AlgBuilder.emitNeg, AlgBuilder.push]⟩)
  refine ⟨hP.1.trans (hpN.trans hQ.1), hQ.2.1, fun i j => ?_⟩
  have hs3 : 3 ≤ (emitSinglePaddedToeplitz b W t).1.gates.length := ht_seeded_len3 (hsN.mono hQ.1)
  change assemblePaddedToeplitzWires n (n - 1 - t.val) sN.2 _ i j < (emitSinglePaddedToeplitz b W t).1.gates.length
  dsimp only [assemblePaddedToeplitzWires, Matrix.of_apply]
  split_ifs
  · omega
  · omega
  · exact Nat.lt_of_lt_of_le (show sN.2 < sN.1.gates.length by simp [sN, AlgBuilder.emitNeg, AlgBuilder.push])
      hQ.1.length_le
  · exact hQ.2.2 ⟨i.val - j.val - 2, by omega⟩
  · omega
  · omega

/-- `emitBerkowitzCharPoly`, `emitBerkowitzDet`, `emitBerkowitzAdj`, and `initVarMat` preserve
`algGatesValid 0` (`berkowitzDetCirc`, `berkowitzCharPolyCirc`, `berkowitzAdjCirc` are `WellFormed`). -/
theorem algGatesValid_berkowitz {R : Type} [CommRing R] {V n : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (hwf : algGatesValid 0 b.gates = true)
    {W : Matrix (Fin n) (Fin n) Nat} (hW : ∀ i j, W i j < b.gates.length) :
    (b.IsPrefix (emitBerkowitzCharPoly b W).1 ∧ algGatesValid 0 (emitBerkowitzCharPoly b W).1.gates = true ∧
      ∀ i, (emitBerkowitzCharPoly b W).2 i < (emitBerkowitzCharPoly b W).1.gates.length) ∧
    (b.IsPrefix (emitBerkowitzDet b W).1 ∧ algGatesValid 0 (emitBerkowitzDet b W).1.gates = true ∧
      (emitBerkowitzDet b W).2 < (emitBerkowitzDet b W).1.gates.length) ∧
    (b.IsPrefix (emitBerkowitzAdj b W).1 ∧ algGatesValid 0 (emitBerkowitzAdj b W).1.gates = true ∧
      ∀ i j, (emitBerkowitzAdj b W).2 i j < (emitBerkowitzAdj b W).1.gates.length) := by
  have hTs := algGatesValid_emitFinFun n (fun b' t => emitSinglePaddedToeplitz b' W t)
    (fun b' _ T => ∀ i j, T i j < b'.gates.length) (fun _ T hq hp i j => Nat.lt_of_lt_of_le (hq i j) hp.length_le) hwf
    (fun {b'} t hpb' hwf' => algGatesValid_emitSinglePaddedToeplitz (hs.mono hpb') hwf'
      (fun i j => Nat.lt_of_lt_of_le (hW i j) hpb'.length_le) t)
  let sTs := emitFinFun n (fun b' t => emitSinglePaddedToeplitz b' W t) b
  have hPr := algGatesValid_emitBalMatProd (hs.mono hTs.1) hTs.2.1 ((List.finRange n).map sTs.2)
    (fun M hM i j => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM; exact hTs.2.2 t i j)
  have hChar : b.IsPrefix (emitBerkowitzCharPoly b W).1 ∧ algGatesValid 0 (emitBerkowitzCharPoly b W).1.gates = true ∧
      ∀ i, (emitBerkowitzCharPoly b W).2 i < (emitBerkowitzCharPoly b W).1.gates.length :=
    ⟨hTs.1.trans hPr.1, hPr.2.1, fun i => hPr.2.2 i 0⟩
  have hDet : b.IsPrefix (emitBerkowitzDet b W).1 ∧ algGatesValid 0 (emitBerkowitzDet b W).1.gates = true ∧
      (emitBerkowitzDet b W).2 < (emitBerkowitzDet b W).1.gates.length := by
    dsimp only [emitBerkowitzDet]; split_ifs
    · exact ⟨hChar.1, hChar.2.1, hChar.2.2 (Fin.last n)⟩
    · have hpN : (emitBerkowitzCharPoly b W).1.IsPrefix
          ((emitBerkowitzCharPoly b W).1.emitNeg ((emitBerkowitzCharPoly b W).2 (Fin.last n))).1 := ⟨[.mul 2 _], rfl⟩
      exact ⟨hChar.1.trans hpN, algGatesValid_emitNeg (hs.mono hChar.1) hChar.2.1 (hChar.2.2 (Fin.last n)),
        by simp [AlgBuilder.emitNeg, AlgBuilder.push]⟩
  have hAdj : b.IsPrefix (emitBerkowitzAdj b W).1 ∧ algGatesValid 0 (emitBerkowitzAdj b W).1.gates = true ∧
      ∀ i j, (emitBerkowitzAdj b W).2 i j < (emitBerkowitzAdj b W).1.gates.length := by
    dsimp only [emitBerkowitzAdj]; have hsC := hs.mono hChar.1
    have hP := algGatesValid_emitMatPows hsC hChar.2.1 n (fun i j => Nat.lt_of_lt_of_le (hW i j) hChar.1.length_le)
    let sC := emitBerkowitzCharPoly b W; let sP := emitMatPows sC.1 n W
    have hm := algGatesValid_emitMatFromFn (fun b' i k =>
        let sT := emitFinFun n (fun b₂ j => b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k)) b'
        let sS := emitBalSum sT.1 ((List.finRange n).map sT.2)
        if (n - 1) % 2 = 0 then sS else sS.1.emitNeg sS.2) hP.2.1 (fun {b'} i k hpb' hwf' => by
      have hs' := (hsC.mono hP.1).mono hpb'
      have hT := algGatesValid_emitFinFun n
        (fun b₂ j => b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k))
        (fun b₃ _ w => w < b₃.gates.length) (fun _ _ hw hp => Nat.lt_of_lt_of_le hw hp.length_le) hwf'
        (fun {b₂} j hpb₂ hwf₂ => by
          have hc_lt := Nat.lt_of_lt_of_le (hChar.2.2 ⟨j.val, by omega⟩) (hP.1.trans (hpb'.trans hpb₂)).length_le
          have hp_lt := Nat.lt_of_lt_of_le (hP.2.2 ⟨n - 1 - j.val, by omega⟩ i k) (hpb'.trans hpb₂).length_le
          exact ⟨⟨[.mul _ _], rfl⟩, algGatesValid_emitMul hwf₂ hc_lt hp_lt,
            by simp [AlgBuilder.emitMul, AlgBuilder.push]⟩)
      let sT := emitFinFun n (fun b₂ j => b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k)) b'
      have hS := algGatesValid_emitBalSum (hs'.mono hT.1) hT.2.1 ((List.finRange n).map sT.2)
        (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact hT.2.2 j)
      let sS := emitBalSum sT.1 ((List.finRange n).map sT.2)
      split_ifs
      · exact ⟨hT.1.trans hS.1, hS.2.1, hS.2.2⟩
      · have hpN : sS.1.IsPrefix (sS.1.emitNeg sS.2).1 := ⟨[.mul 2 sS.2], rfl⟩
        exact ⟨hT.1.trans (hS.1.trans hpN), algGatesValid_emitNeg ((hs'.mono hT.1).mono hS.1) hS.2.1 hS.2.2,
          by simp [AlgBuilder.emitNeg, AlgBuilder.push]⟩)
    exact ⟨hChar.1.trans (hP.1.trans hm.1), hm.2.1, hm.2.2⟩
  exact ⟨hChar, hDet, hAdj⟩

/-- `initVarMat` yields a seeded, `algGatesValid 0` builder and `WellFormed` Berkowitz circuits. -/
theorem algGatesValid_initVarMat_and_circuits (R : Type) [CommRing R] (n : Nat) :
    ((initVarMat R n).1.Seeded ∧ algGatesValid 0 (initVarMat R n).1.gates = true ∧
      ∀ i j, (initVarMat R n).2 i j < (initVarMat R n).1.gates.length) ∧
    (berkowitzDetCirc R n).WellFormed = true := by
  have hm := algGatesValid_emitMatFromFn (fun b i j => b.emitVar (flatMatIdx i j))
    (b := AlgBuilder.init R (n * n)) rfl (fun {b'} i j _ hwf' =>
      ⟨⟨[.var (flatMatIdx i j)], rfl⟩, algGatesValid_push hwf' _ rfl, by simp [AlgBuilder.emitVar, AlgBuilder.push]⟩)
  have hs0 : (initVarMat R n).1.Seeded := AlgBuilder.Seeded.mono (AlgBuilder.IsPrefix.refl _) hm.1
  have hDet := (algGatesValid_berkowitz hs0 hm.2.1 hm.2.2).2.1
  dsimp only [initVarMat] at hDet
  refine ⟨⟨hs0, hm.2.1, hm.2.2⟩, ?_⟩
  dsimp only [AlgCircuit.WellFormed, berkowitzDetCirc, AlgBuilder.toCircuit, initVarMat]
  simp [hDet.2.1, hDet.2.2]

/-- Uniform all-gate depth bound `AllWireDepthBounded b K`: every wire `< b.gates.length`
has syntactic depth at most `K`. -/
def AllWireDepthBounded {R : Type} {V : Nat} (b : AlgBuilder R V) (K : Nat) : Prop :=
  ∀ w < b.gates.length, b.wireDepth w ≤ K

/-- Relax an `AllWireDepthBounded` bound from `K₁` to `K₂ ≥ K₁`. -/
theorem allWireDepthBounded_weaken {R : Type} {V : Nat} {b : AlgBuilder R V} {K₁ K₂ : Nat}
    (hle : K₁ ≤ K₂) (h : AllWireDepthBounded b K₁) : AllWireDepthBounded b K₂ :=
  fun w hw => Nat.le_trans (h w hw) hle

private theorem ht_foldl_max_le (xs : List Nat) (acc K : Nat) (ha : acc ≤ K) (hxs : ∀ x ∈ xs, x ≤ K) :
    xs.foldl max acc ≤ K := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons y _ ih =>
      exact ih (max acc y) (max_le ha (hxs y List.mem_cons_self))
        (fun x hx => hxs x (List.mem_cons_of_mem _ hx))

private theorem ht_evalGateDepths_len {R : Type} {V : Nat} (ds : List Nat) (gs : List (AlgGate R V)) :
    (evalGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons _ _ ih => rw [evalGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Equivalence between `AllWireDepthBounded b K` and `(evalGateDepths [] b.gates).foldl max 0 ≤ K`. -/
theorem allWireDepthBounded_iff_foldl_max {R : Type} {V : Nat} (b : AlgBuilder R V) (K : Nat) :
    AllWireDepthBounded b K ↔ (evalGateDepths [] b.gates).foldl max 0 ≤ K := by
  have hlen : (evalGateDepths [] b.gates).length = b.gates.length := by
    rw [ht_evalGateDepths_len, List.length_nil, Nat.zero_add]
  let ds := evalGateDepths [] b.gates
  constructor
  · intro h; refine ht_foldl_max_le ds 0 K (Nat.zero_le K) fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hx
    have hget : b.wireDepth w = ds[w]'hw := by
      simp [AlgBuilder.wireDepth, ds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw]
    rw [← hget]; exact h w (hlen ▸ hw)
  · intro h w hw; have hw' : w < ds.length := hlen ▸ hw
    have hmem : ds[w]'hw' ∈ ds := List.getElem_mem hw'
    have hget : b.wireDepth w = ds[w]'hw' := by
      simp [AlgBuilder.wireDepth, ds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw']
    rw [hget]; exact Nat.le_trans ((foldl_max_ge_elem ds 0).2 _ hmem) h

/-- Bound `PCProof.maxDepth` from `AllWireDepthBounded π.b K`. -/
theorem PCProof.maxDepth_le_of_allWireDepthBounded {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R n hyps lhs rhs) {K : Nat}
    (h : AllWireDepthBounded π.b K) : π.maxDepth ≤ K :=
  (allWireDepthBounded_iff_foldl_max π.b K).mp h

private theorem ht_evalGateDepths_append {R : Type} {V : Nat} (ds : List Nat) (gs₁ gs₂ : List (AlgGate R V)) :
    evalGateDepths ds (gs₁ ++ gs₂) = evalGateDepths (evalGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with | nil => rfl | cons g _ ih => exact ih (ds ++ [evalGateDepth ds g])

private theorem ht_push_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (g : AlgGate R V) :
    (b.push g).1.wireDepth (b.push g).2 = evalGateDepth (evalGateDepths [] b.gates) g := by
  unfold AlgBuilder.push AlgBuilder.wireDepth; dsimp only; rw [ht_evalGateDepths_append, evalGateDepths, evalGateDepths]
  have hlen : (evalGateDepths [] b.gates).length = b.gates.length := by
    rw [ht_evalGateDepths_len, List.length_nil, Nat.zero_add]
  rw [← hlen]; simp [List.getD_eq_getElem?_getD]

/-- `AlgBuilder.push` updates `AllWireDepthBounded` by taking `max K d_new`. -/
theorem allWireDepthBounded_push {R : Type} {V : Nat} {b : AlgBuilder R V} {K Knew : Nat}
    (hb : AllWireDepthBounded b K) (g : AlgGate R V) (hg : evalGateDepth (evalGateDepths [] b.gates) g ≤ Knew) :
    AllWireDepthBounded (b.push g).1 (max K Knew) := fun w hw => by
  have hp : b.IsPrefix (b.push g).1 := ⟨[g], rfl⟩
  dsimp only [AlgBuilder.push] at hw; rw [List.length_append, List.length_singleton] at hw
  by_cases hlt : w < b.gates.length
  · rw [wireDepth_eq_of_isPrefix hp hlt]; exact Nat.le_trans (hb w hlt) (Nat.le_max_left K Knew)
  · have heq : w = b.gates.length := by omega
    subst heq; exact Nat.le_trans ((ht_push_wireDepth b g).trans_le hg) (Nat.le_max_right K Knew)

private theorem ht_emitPairAddPass_allDepth {R : Type} {V : Nat} :
    ∀ (ws : List Nat) (b : AlgBuilder R V) (Kall Kws : Nat),
      AllWireDepthBounded b Kall → (∀ w ∈ ws, w < b.gates.length ∧ b.wireDepth w ≤ Kws) →
      let res := emitPairAddPass b ws
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall (Kws + 1)) ∧
      ∀ w ∈ res.2, w < res.1.gates.length ∧ res.1.wireDepth w ≤ Kws + 1
  | [], b, _, _, hK, _ => by
      dsimp only [emitPairAddPass]
      exact ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun _ h => nomatch h⟩
  | [w], b, _, _, hK, hws => by
      dsimp only [emitPairAddPass]
      refine ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun u hu => ?_⟩
      rcases List.mem_singleton.mp hu with rfl
      have h := hws u List.mem_cons_self; exact ⟨h.1, Nat.le_trans h.2 (Nat.le_succ _)⟩
  | w₁ :: w₂ :: rest, b, Kall, Kws, hK, hws => by
      dsimp only [emitPairAddPass]
      have hw1 := hws w₁ List.mem_cons_self; have hw2 := hws w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnew : evalGateDepth (evalGateDepths [] b.gates) (@AlgGate.add R V w₁ w₂) ≤ Kws + 1 :=
        Nat.succ_le_succ (max_le hw1.2 hw2.2)
      let s1 := b.emitAdd w₁ w₂; have hK1 := allWireDepthBounded_push hK (@AlgGate.add R V w₁ w₂) hnew
      have hp1 : b.IsPrefix s1.1 := ⟨[.add w₁ w₂], rfl⟩
      have ih := ht_emitPairAddPass_allDepth rest s1.1 (max Kall (Kws + 1)) Kws hK1 (fun u hu => by
        have h := hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
        exact ⟨Nat.lt_of_lt_of_le h.1 hp1.length_le, (wireDepth_eq_of_isPrefix hp1 h.1).symm ▸ h.2⟩)
      have hmax : max (max Kall (Kws + 1)) (Kws + 1) = max Kall (Kws + 1) := by omega
      refine ⟨hp1.trans ih.1, hmax ▸ ih.2.1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · have hs1_lt : s1.2 < s1.1.gates.length := by simp [s1, AlgBuilder.emitAdd, AlgBuilder.push]
        exact ⟨Nat.lt_of_lt_of_le hs1_lt ih.1.length_le, by
          rw [wireDepth_eq_of_isPrefix ih.1 hs1_lt]; exact (ht_push_wireDepth b (@AlgGate.add R V w₁ w₂)).trans_le hnew⟩
      · exact ih.2.2 u htl

/-- All-gate depth preservation across `emitBalSumLoop`. -/
theorem emitBalSumLoop_allDepth {R : Type} {V : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (ws : List Nat) (Kall Kws : Nat),
      AllWireDepthBounded b Kall → (∀ w ∈ ws, w < b.gates.length ∧ b.wireDepth w ≤ Kws) →
      let res := emitBalSumLoop t b ws
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall (Kws + t)) ∧
      ∀ w ∈ res.2, w < res.1.gates.length ∧ res.1.wireDepth w ≤ Kws + t
  | 0, b, ws, Kall, Kws, hK, hws => by
      dsimp only [emitBalSumLoop]
      exact ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK,
        fun w hw => ⟨(hws w hw).1, by simpa using (hws w hw).2⟩⟩
  | t + 1, b, ws, Kall, Kws, hK, hws => by
      dsimp only [emitBalSumLoop]; have hp := ht_emitPairAddPass_allDepth ws b Kall Kws hK hws
      have ih := emitBalSumLoop_allDepth t (emitPairAddPass b ws).1 (emitPairAddPass b ws).2
        (max Kall (Kws + 1)) (Kws + 1) hp.2.1 hp.2.2
      have hmax : max (max Kall (Kws + 1)) (Kws + 1 + t) = max Kall (Kws + (t + 1)) := by omega
      refine ⟨hp.1.trans ih.1, hmax ▸ ih.2.1, fun w hw => ?_⟩
      have h := ih.2.2 w hw; exact ⟨h.1, by omega⟩

/-- All-gate depth preservation across `emitBalSum`: output wire depth is at most
`Kws + Nat.log2 ws.length + 1`, and every gate in the resulting DAG has depth at most
`max Kall (Kws + Nat.log2 ws.length + 1)`. -/
theorem emitBalSum_allDepth {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    (ws : List Nat) {Kall Kws : Nat} (hK : AllWireDepthBounded b Kall)
    (hws : ∀ w ∈ ws, w < b.gates.length ∧ b.wireDepth w ≤ Kws) :
    let res := emitBalSum b ws
    b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall (Kws + Nat.log2 ws.length + 1)) ∧
    res.2 < res.1.gates.length ∧ res.1.wireDepth res.2 ≤ Kws + Nat.log2 ws.length + 1 := by
  have := ht_seeded_len3 hs
  cases ws with
  | nil =>
      dsimp only [emitBalSum]
      have h0 : b.wireDepth 0 = 0 := by rw [wireDepth_eq_of_isPrefix hs (by simp [AlgBuilder.init])]; rfl
      exact ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, by omega,
        by rw [h0]; exact Nat.zero_le _⟩
  | cons w₀ tl =>
      have hl := emitBalSumLoop_allDepth (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl) Kall Kws hK hws
      dsimp only [emitBalSum]
      have hmax : max Kall (Kws + (Nat.log2 (w₀ :: tl).length + 1)) =
          max Kall (Kws + Nat.log2 (w₀ :: tl).length + 1) := by omega
      refine ⟨hl.1, hmax ▸ hl.2.1, ?_⟩
      rcases ht_getD_zero_cases (emitBalSumLoop (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl)).2 0 with hm | heq
      · have h := hl.2.2 _ hm; exact ⟨h.1, by omega⟩
      · rw [heq]; have := hl.1.length_le
        have h0 : (emitBalSumLoop (Nat.log2 (w₀ :: tl).length + 1) b (w₀ :: tl)).1.wireDepth 0 = 0 := by
          rw [wireDepth_eq_of_isPrefix (hs.mono hl.1) (by simp [AlgBuilder.init])]; rfl
        exact ⟨by omega, by rw [h0]; exact Nat.zero_le _⟩

/-- Initial builder `AlgBuilder.init R V` satisfies `AllWireDepthBounded _ 0`. -/
theorem allWireDepthBounded_init (R : Type) [CommRing R] (V : Nat) :
    AllWireDepthBounded (AlgBuilder.init R V) 0 := fun w hw => by
  simp only [AlgBuilder.init, List.length_cons, List.length_nil] at hw
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl <;> rfl

/-- Lift an arbitrary `AlgBuilder` extension `(b', hp, hwf)` into `PCState`, preserving all
derived proof lines (`s.IsPrefix s'`, `s'.lines = s.lines`). -/
def PCState.liftEmit {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (b' : AlgBuilder R n) (hp : s.b.IsPrefix b') (hwf : algGatesValid 0 b'.gates = true) :
    { s' : PCState R n hyps // s.IsPrefix s' ∧ s'.b = b' ∧ s'.lines = s.lines } :=
  let s' : PCState R n hyps := ⟨b', s.seeded.mono hp, hwf, fun q hq => let h := s.hyps_lt q hq
    ⟨Nat.lt_of_lt_of_le h.1 hp.length_le, Nat.lt_of_lt_of_le h.2 hp.length_le⟩, s.lines, s.valid.mono hp⟩
  ⟨s', ⟨hp, [], (List.append_nil _).symm⟩, rfl, rfl⟩

/-! ### Part 3.2: Depth-Bounded Ring Combinators & `O(log L)` Balanced-Sum Algebra -/

/-- `PCState.pushGate` updates `AllWireDepthBounded` to `max Kall Knew` and sets the new wire
depth to `evalGateDepth (evalGateDepths [] s.b.gates) g`. -/
theorem pcPushGate_allDepth {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (g : AlgGate R n) (hg : g.valid s.b.gates.length = true)
    {Kall Knew : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hd : evalGateDepth (evalGateDepths [] s.b.gates) g ≤ Knew) :
    let p := s.pushGate g hg
    AllWireDepthBounded p.1.1.b (max Kall Knew) ∧ p.1.1.b.wireDepth p.1.2 ≤ Knew := by
  have heq1 : (s.pushGate g hg).1.1.b = (s.b.push g).1 := by simp [PCState.pushGate, AlgBuilder.push]
  have heq2 : (s.pushGate g hg).1.2 = (s.b.push g).2 := by simp [PCState.pushGate, AlgBuilder.push]
  dsimp only; rw [heq1, heq2]
  exact ⟨allWireDepthBounded_push hK g hd, (ht_push_wireDepth s.b g).trans_le hd⟩

/-- Gate-depth preservation for `pcEmitAdd`: output depth is `max d(w₁) d(w₂) + 1`. -/
theorem pcEmitAdd_allDepth {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {w₁ w₂ : Nat} (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length)
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hd1 : s.b.wireDepth w₁ ≤ Kws) (hd2 : s.b.wireDepth w₂ ≤ Kws) :
    let p := pcEmitAdd s h1 h2
    AllWireDepthBounded p.1.1.b (max Kall (Kws + 1)) ∧ p.1.1.b.wireDepth p.1.2 ≤ Kws + 1 :=
  pcPushGate_allDepth s (.add w₁ w₂) _ hK (Nat.succ_le_succ (max_le hd1 hd2))

/-- Gate-depth preservation for `pcEmitMul`: output depth is `max d(w₁) d(w₂) + 1`. -/
theorem pcEmitMul_allDepth {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {w₁ w₂ : Nat} (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length)
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hd1 : s.b.wireDepth w₁ ≤ Kws) (hd2 : s.b.wireDepth w₂ ≤ Kws) :
    let p := pcEmitMul s h1 h2
    AllWireDepthBounded p.1.1.b (max Kall (Kws + 1)) ∧ p.1.1.b.wireDepth p.1.2 ≤ Kws + 1 :=
  pcPushGate_allDepth s (.mul w₁ w₂) _ hK (Nat.succ_le_succ (max_le hd1 hd2))

/-- Emit negation wire `.mul 2 w` (`(-1) * w`) onto `PCState`. -/
def pcEmitNeg {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length) :
    { p : PCState R n hyps × Nat //
      s.IsPrefix p.1 ∧ p.1.b.gates = s.b.gates ++ [.mul 2 w] ∧ p.1.lines = s.lines ∧ p.2 = s.b.gates.length } :=
  have := ht_seeded_len3 s.seeded
  pcEmitMul s (by omega) hw

/-- Gate-depth preservation for `pcEmitNeg`: output depth is `d(w) + 1`. -/
theorem pcEmitNeg_allDepth {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {w : Nat} (hw : w < s.b.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdw : s.b.wireDepth w ≤ Kw) :
    let p := pcEmitNeg s w hw
    AllWireDepthBounded p.1.1.b (max Kall (Kw + 1)) ∧ p.1.1.b.wireDepth p.1.2 ≤ Kw + 1 := by
  have hd2 : s.b.wireDepth 2 = 0 := by
    rw [wireDepth_eq_of_isPrefix s.seeded (by simp [AlgBuilder.init])]; rfl
  have := ht_seeded_len3 s.seeded
  exact pcEmitMul_allDepth s (by omega) hw hK (by rw [hd2]; exact Nat.zero_le _) hdw

/-- Seeded constants `0`, `1`, `-1` at wires `0`, `1`, `2` of any `Seeded` builder. -/
theorem pcSeeded_const {R : Type} [CommRing R] {n : Nat} {b : AlgBuilder R n} (hs : b.Seeded) :
    b.gates[0]? = some (.const 0) ∧ b.gates[1]? = some (.const 1) ∧ b.gates[2]? = some (.const (-1)) := by
  obtain ⟨extra, he⟩ := hs; rw [he]; simp [AlgBuilder.init]

/-- Seeded constant wires `0`, `1`, `2` all have syntactic depth `0`. -/
theorem pcSeeded_base_depth {R : Type} [CommRing R] {n : Nat} {b : AlgBuilder R n} (hs : b.Seeded) :
    b.wireDepth 0 = 0 ∧ b.wireDepth 1 = 0 ∧ b.wireDepth 2 = 0 := by
  have hd := fun w (hw : w < (AlgBuilder.init R n).gates.length) => wireDepth_eq_of_isPrefix hs hw
  exact ⟨by rw [hd 0 (by simp [AlgBuilder.init])]; rfl,
    by rw [hd 1 (by simp [AlgBuilder.init])]; rfl,
    by rw [hd 2 (by simp [AlgBuilder.init])]; rfl⟩

/-- Gate definitions are preserved across `PCState.IsPrefix`. -/
theorem PCState.pref_gate {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ : PCState R n hyps} (hp : s₁.IsPrefix s₂) {w : Nat} {g : AlgGate R n}
    (h : s₁.b.gates[w]? = some g) : s₂.b.gates[w]? = some g := by
  obtain ⟨tail, he⟩ := hp.1
  have hw : w < s₁.b.gates.length := by
    by_contra hc; rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h; cases h
  rw [he, List.getElem?_append_left hw, h]

/-- Wire indices stay in bounds across `PCState.IsPrefix`. -/
theorem PCState.pref_lt {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ : PCState R n hyps} (hp : s₁.IsPrefix s₂) {w : Nat}
    (hw : w < s₁.b.gates.length) : w < s₂.b.gates.length :=
  Nat.lt_of_lt_of_le hw hp.1.length_le

/-- Sequential transitivity composition of two `PCRes` proofs (`G₁ + G₂` gates, `L₁ + L₂ + 1` lines). -/
def PCRes.compose {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ w₃ G₁ G₂ L₁ L₂ : Nat}
    (r1 : PCRes s₀ w₁ w₂ G₁ L₁) (r2 : PCRes r1.s w₂ w₃ G₂ L₂) :
    PCRes s₀ w₁ w₃ (G₁ + G₂) (L₁ + L₂ + 1) :=
  let r3 := pcTrans r2.s (PCState.pref_lt r2.pref r1.w1_lt) r2.w2_lt (r1.hasEq.mono r2.pref) r2.hasEq
  ⟨r3.s, r3.idx, r1.pref.trans (r2.pref.trans r3.pref),
    by have g1 := r1.gates_le; have g2 := r2.gates_le; have g3 := r3.gates_le; omega,
    by have l1 := r1.lines_le; have l2 := r2.lines_le; have l3 := r3.lines_le; omega,
    r3.w1_lt, r3.w2_lt, r3.hasEq⟩

/-! ### Part 3.3: All-Gate `O(log² n)` Depth Bounds for Berkowitz Circuits in `P_c(R)` -/

private theorem ht_nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) h)
    exact (Nat.le_log2 hb).mpr (le_trans (Nat.log2_self_le ha) h)

/-- Generic all-gate depth preservation across `emitFinFun`. -/
theorem allWireDepthBounded_emitFinFun {R : Type} {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β)
      (Q : AlgBuilder R V → Fin k → β → Prop)
      (_hQ : ∀ {b₁ b₂} (i : Fin k) (y : β), Q b₁ i y → b₁.IsPrefix b₂ → Q b₂ i y)
      {b : AlgBuilder R V} (Kall Kout : Nat) (_hK : AllWireDepthBounded b Kall)
      (_hf : ∀ {b' : AlgBuilder R V} (i : Fin k), b.IsPrefix b' → AllWireDepthBounded b' (max Kall Kout) →
        b'.IsPrefix (f b' i).1 ∧ AllWireDepthBounded (f b' i).1 (max Kall Kout) ∧ Q (f b' i).1 i (f b' i).2),
      let res := emitFinFun k f b
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧ ∀ i : Fin k, Q res.1 i (res.2 i)
  | 0, _, _, _, b, Kall, Kout, hK, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun i => i.elim0⟩
  | k + 1, f, Q, hQ, b, Kall, Kout, hK, hf => by
      dsimp only [emitFinFun]
      have h0 := hf 0 (AlgBuilder.IsPrefix.refl b) (allWireDepthBounded_weaken (Nat.le_max_left _ _) hK)
      let s0 := f b 0
      have hmax : max (max Kall Kout) Kout = max Kall Kout := by omega
      have ih := allWireDepthBounded_emitFinFun k (fun b' j => f b' j.succ) (fun b' j y => Q b' j.succ y)
        (fun j y hq hp => hQ j.succ y hq hp) (max Kall Kout) Kout h0.2.1
        (fun j hpb' hKb' => by
          have hm := hf j.succ (h0.1.trans hpb') (hmax ▸ hKb')
          exact ⟨hm.1, hmax.symm ▸ hm.2.1, hm.2.2⟩)
      refine ⟨h0.1.trans ih.1, hmax ▸ ih.2.1, fun i => Fin.cases (hQ 0 s0.2 h0.2.2 ih.1) (fun j => ih.2.2 j) i⟩

/-- Generic all-gate depth preservation across `emitMatFromFn`. -/
theorem allWireDepthBounded_emitMatFromFn {R : Type} {V r c : Nat}
    (f : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat) {b : AlgBuilder R V}
    (Kall Kout : Nat) (hK : AllWireDepthBounded b Kall)
    (hf : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c),
      b.IsPrefix b' → AllWireDepthBounded b' (max Kall Kout) →
      b'.IsPrefix (f b' i j).1 ∧ AllWireDepthBounded (f b' i j).1 (max Kall Kout) ∧
        (f b' i j).2 < (f b' i j).1.gates.length ∧ (f b' i j).1.wireDepth (f b' i j).2 ≤ Kout) :
    let res := emitMatFromFn r c f b
    b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
      ∀ i j, res.2 i j < res.1.gates.length ∧ res.1.wireDepth (res.2 i j) ≤ Kout := by
  dsimp only [emitMatFromFn]
  have hmax : max (max Kall Kout) Kout = max Kall Kout := by omega
  have hout := allWireDepthBounded_emitFinFun r (fun b₁ i => emitFinFun c (fun b₂ j => f b₂ i j) b₁)
    (fun b' _ row => ∀ j : Fin c, row j < b'.gates.length ∧ b'.wireDepth (row j) ≤ Kout)
    (fun _ row hq hp j => ⟨Nat.lt_of_lt_of_le (hq j).1 hp.length_le,
      (wireDepth_eq_of_isPrefix hp (hq j).1).symm ▸ (hq j).2⟩) Kall Kout hK
    (fun i hpi hKi => by
      have hin := allWireDepthBounded_emitFinFun c (fun b₂ j => f b₂ i j)
        (fun b' _ w => w < b'.gates.length ∧ b'.wireDepth w ≤ Kout)
        (fun _ _ hw hp => ⟨Nat.lt_of_lt_of_le hw.1 hp.length_le,
          (wireDepth_eq_of_isPrefix hp hw.1).symm ▸ hw.2⟩) (max Kall Kout) Kout hKi
        (fun j hpj hKj => by
          have hm := hf i j (hpi.trans hpj) (hmax ▸ hKj)
          exact ⟨hm.1, hmax.symm ▸ hm.2.1, hm.2.2⟩)
      exact ⟨hin.1, hmax ▸ hin.2.1, hin.2.2⟩)
  exact ⟨hout.1, hout.2.1, fun i j => hout.2.2 i j⟩

/-- All-gate depth preservation across `emitMatMul`. -/
theorem emitMatMul_allDepth {R : Type} [CommRing R] {V r m c : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    {Kall KA KB : Nat} {A : Matrix (Fin r) (Fin m) Nat} {B : Matrix (Fin m) (Fin c) Nat}
    (hK : AllWireDepthBounded b Kall)
    (hA : ∀ i l, A i l < b.gates.length ∧ b.wireDepth (A i l) ≤ KA)
    (hB : ∀ l j, B l j < b.gates.length ∧ b.wireDepth (B l j) ≤ KB) :
    let res := emitMatMul b A B; let Kout := max KA KB + Nat.log2 m + 2
    b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
      ∀ i j, res.2 i j < res.1.gates.length ∧ res.1.wireDepth (res.2 i j) ≤ Kout := by
  let K0 := max KA KB; let Kout := K0 + Nat.log2 m + 2
  refine allWireDepthBounded_emitMatFromFn (fun b' i j => emitDotProd A B i j b') Kall Kout hK
    (fun {b'} i j hpb hKb => ?_)
  dsimp only [emitDotProd]
  have hP := allWireDepthBounded_emitFinFun m (fun b₁ l => b₁.emitMul (A i l) (B l j))
    (fun b₂ _ w => w < b₂.gates.length ∧ b₂.wireDepth w ≤ K0 + 1)
    (fun _ _ hw hp => ⟨Nat.lt_of_lt_of_le hw.1 hp.length_le, (wireDepth_eq_of_isPrefix hp hw.1).symm ▸ hw.2⟩)
    (max Kall Kout) (K0 + 1) hKb (fun {b₁} l hpb1 hKb1 => by
      have htot := hpb.trans hpb1
      have hAi := hA i l; have hBj := hB l j
      have hd : evalGateDepth (evalGateDepths [] b₁.gates) (@AlgGate.mul R V (A i l) (B l j)) ≤ K0 + 1 := by
        have d1 : b₁.wireDepth (A i l) ≤ K0 := by
          rw [wireDepth_eq_of_isPrefix htot hAi.1]; exact Nat.le_trans hAi.2 (Nat.le_max_left _ _)
        have d2 : b₁.wireDepth (B l j) ≤ K0 := by
          rw [wireDepth_eq_of_isPrefix htot hBj.1]; exact Nat.le_trans hBj.2 (Nat.le_max_right _ _)
        exact Nat.succ_le_succ (max_le d1 d2)
      refine ⟨⟨[.mul _ _], rfl⟩, ?_, by simp [AlgBuilder.emitMul, AlgBuilder.push], ?_⟩
      · exact allWireDepthBounded_weaken (by omega)
          (allWireDepthBounded_push hKb1 (@AlgGate.mul R V (A i l) (B l j)) hd)
      · exact (ht_push_wireDepth b₁ (@AlgGate.mul R V (A i l) (B l j))).trans_le hd)
  let sP := emitFinFun m (fun b₁ l => b₁.emitMul (A i l) (B l j)) b'
  have hS := emitBalSum_allDepth (hs.mono (hpb.trans hP.1)) ((List.finRange m).map sP.2)
    (Kall := max (max Kall Kout) (K0 + 1)) (Kws := K0 + 1)
    hP.2.1 (fun w hw => by obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw; exact hP.2.2 l)
  have hlen : ((List.finRange m).map sP.2).length = m := by simp
  rw [hlen] at hS
  refine ⟨hP.1.trans hS.1, allWireDepthBounded_weaken (by dsimp only [K0, Kout]; omega) hS.2.1,
    hS.2.2.1, Nat.le_trans hS.2.2.2 (by dsimp only [K0, Kout]; omega)⟩

private theorem ht_emitLeftMulList_allDepth {R : Type} [CommRing R] {V m : Nat}
    (P : Matrix (Fin m) (Fin m) Nat) :
    ∀ (qs : List (Matrix (Fin m) (Fin m) Nat)) {b : AlgBuilder R V} (Kall KP KQ : Nat),
      b.Seeded → AllWireDepthBounded b Kall →
      (∀ i j, P i j < b.gates.length ∧ b.wireDepth (P i j) ≤ KP) →
      (∀ Q ∈ qs, ∀ i j, Q i j < b.gates.length ∧ b.wireDepth (Q i j) ≤ KQ) →
      let res := emitLeftMulList b P qs; let Kout := max KP KQ + Nat.log2 m + 2
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
        ∀ M ∈ res.2, ∀ i j, M i j < res.1.gates.length ∧ res.1.wireDepth (M i j) ≤ Kout
  | [], b, Kall, KP, KQ, _, hK, _, _ => ⟨AlgBuilder.IsPrefix.refl b,
      allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun _ h => nomatch h⟩
  | Q :: qs, b, Kall, KP, KQ, hs, hK, hP, hqs => by
      dsimp only [emitLeftMulList]
      have hm1 := emitMatMul_allDepth hs hK hP (hqs Q List.mem_cons_self)
      let Kout := max KP KQ + Nat.log2 m + 2
      have ih := ht_emitLeftMulList_allDepth P qs (max Kall Kout) KP KQ (hs.mono hm1.1) hm1.2.1
        (fun i j => ⟨Nat.lt_of_lt_of_le (hP i j).1 hm1.1.length_le, by
          rw [wireDepth_eq_of_isPrefix hm1.1 (hP i j).1]; exact (hP i j).2⟩)
        (fun Q' hQ' i j => have h := hqs Q' (List.mem_cons_of_mem _ hQ') i j
          ⟨Nat.lt_of_lt_of_le h.1 hm1.1.length_le, by rw [wireDepth_eq_of_isPrefix hm1.1 h.1]; exact h.2⟩)
      have hmax : max (max Kall Kout) Kout = max Kall Kout := by omega
      refine ⟨hm1.1.trans ih.1, hmax ▸ ih.2.1, fun M hM i j => ?_⟩
      rcases List.mem_cons.mp hM with rfl | htl
      · have h := hm1.2.2 i j
        exact ⟨Nat.lt_of_lt_of_le h.1 ih.1.length_le, by rw [wireDepth_eq_of_isPrefix ih.1 h.1]; exact h.2⟩
      · exact ih.2.2 M htl i j

private theorem ht_emitMatPowTable_allDepth {R : Type} [CommRing R] {V m : Nat} (M : Matrix (Fin m) (Fin m) Nat) :
    ∀ (L : Nat) {b : AlgBuilder R V} (Kall K : Nat), b.Seeded → AllWireDepthBounded b Kall →
      (∀ i j, M i j < b.gates.length ∧ b.wireDepth (M i j) ≤ K) →
      let res := emitMatPowTable L b M; let Kout := K + L * (Nat.log2 m + 2)
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
        (∀ i j, res.2.1 i j < res.1.gates.length ∧ res.1.wireDepth (res.2.1 i j) ≤ Kout) ∧
        ∀ Q ∈ res.2.2, ∀ i j, Q i j < res.1.gates.length ∧ res.1.wireDepth (Q i j) ≤ Kout
  | 0, b, Kall, K, hs, hK, hM => by
      dsimp only [emitMatPowTable]
      have hd0 := pcSeeded_base_depth hs; have := ht_seeded_len3 hs
      refine ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK,
        fun i j => ⟨(hM i j).1, by simp [(hM i j).2]⟩, fun Q hQ i j => ?_⟩
      rcases List.mem_singleton.mp hQ with rfl
      dsimp only [idWireMat, Matrix.of_apply]; split_ifs
      · exact ⟨by omega, by rw [hd0.2.1]; exact Nat.zero_le _⟩
      · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩
  | L + 1, b, Kall, K, hs, hK, hM => by
      dsimp only [emitMatPowTable]
      have ih := ht_emitMatPowTable_allDepth M L Kall K hs hK hM; let s0 := emitMatPowTable L b M
      have hSq := emitMatMul_allDepth (hs.mono ih.1) ih.2.1 ih.2.2.1 ih.2.2.1
      let KL := K + L * (Nat.log2 m + 2)
      have hHi := ht_emitLeftMulList_allDepth s0.2.1 s0.2.2 (max (max Kall KL) (max KL KL + Nat.log2 m + 2)) KL KL
        ((hs.mono ih.1).mono hSq.1) hSq.2.1
        (fun i j => ⟨Nat.lt_of_lt_of_le (ih.2.2.1 i j).1 hSq.1.length_le,
          by rw [wireDepth_eq_of_isPrefix hSq.1 (ih.2.2.1 i j).1]; exact (ih.2.2.1 i j).2⟩)
        (fun Q hQ i j => have h := ih.2.2.2 Q hQ i j
          ⟨Nat.lt_of_lt_of_le h.1 hSq.1.length_le, by rw [wireDepth_eq_of_isPrefix hSq.1 h.1]; exact h.2⟩)
      have harith : max (max (max Kall KL) (max KL KL + Nat.log2 m + 2)) (max KL KL + Nat.log2 m + 2) =
          max Kall (K + (L + 1) * (Nat.log2 m + 2)) := by
        dsimp only [KL]; rw [Nat.succ_mul]; omega
      have hstep : max KL KL + Nat.log2 m + 2 = K + (L + 1) * (Nat.log2 m + 2) := by
        dsimp only [KL]; rw [Nat.succ_mul]; omega
      refine ⟨ih.1.trans (hSq.1.trans hHi.1), harith ▸ hHi.2.1, fun i j => ?_, fun Q hQ i j => ?_⟩
      · have h := hSq.2.2 i j
        exact ⟨Nat.lt_of_lt_of_le h.1 hHi.1.length_le,
          by rw [wireDepth_eq_of_isPrefix hHi.1 h.1]; exact Nat.le_trans h.2 (by rw [hstep])⟩
      · rcases List.mem_append.mp hQ with h1 | h2
        · have h := ih.2.2.2 Q h1 i j; have hp := hSq.1.trans hHi.1
          exact ⟨Nat.lt_of_lt_of_le h.1 hp.length_le,
            by rw [wireDepth_eq_of_isPrefix hp h.1]; have hk := h.2; rw [Nat.succ_mul]; omega⟩
        · have h := hHi.2.2 Q h2 i j; exact ⟨h.1, Nat.le_trans h.2 (by rw [hstep])⟩

/-- All-gate depth preservation across `emitMatPows`: every gate has depth
`≤ max Kall (K + (Nat.log2 (d + 1) + 1) * (Nat.log2 m + 2))`. -/
theorem emitMatPows_allDepth {R : Type} [CommRing R] {V m : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    (d Kall K : Nat) {M : Matrix (Fin m) (Fin m) Nat} (hK : AllWireDepthBounded b Kall)
    (hM : ∀ i j, M i j < b.gates.length ∧ b.wireDepth (M i j) ≤ K) :
    let res := emitMatPows b d M; let Kout := K + (Nat.log2 (d + 1) + 1) * (Nat.log2 m + 2)
    b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
      ∀ k i j, res.2 k i j < res.1.gates.length ∧ res.1.wireDepth (res.2 k i j) ≤ Kout := by
  have ht := ht_emitMatPowTable_allDepth M (Nat.log2 (d + 1) + 1) Kall K hs hK hM
  refine ⟨ht.1, ht.2.1, fun k i j => ?_⟩; dsimp only [emitMatPows]
  let xs := (emitMatPowTable (Nat.log2 (d + 1) + 1) b M).2.2
  by_cases hk : k.val < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact ht.2.2.2 (xs[k.val]'hk) (List.getElem_mem hk) i j
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
    have hd0 := pcSeeded_base_depth (hs.mono ht.1); have := ht_seeded_len3 (hs.mono ht.1)
    dsimp only [idWireMat, Matrix.of_apply]; split_ifs
    · exact ⟨by omega, by rw [hd0.2.1]; exact Nat.zero_le _⟩
    · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩

private theorem ht_emitPairMatMulPass_allDepth {R : Type} [CommRing R] {V d : Nat} :
    ∀ (mats : List (Matrix (Fin d) (Fin d) Nat)) {b : AlgBuilder R V} (Kall K : Nat),
      b.Seeded → AllWireDepthBounded b Kall →
      (∀ M ∈ mats, ∀ i j, M i j < b.gates.length ∧ b.wireDepth (M i j) ≤ K) →
      let res := emitPairMatMulPass b mats; let Kout := K + Nat.log2 d + 2
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
        ∀ M ∈ res.2, ∀ i j, M i j < res.1.gates.length ∧ res.1.wireDepth (M i j) ≤ Kout
  | [], b, Kall, K, _, hK, _ => ⟨AlgBuilder.IsPrefix.refl b,
      allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun _ h => nomatch h⟩
  | [M], b, Kall, K, _, hK, hm => by
      dsimp only [emitPairMatMulPass]
      refine ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun Q hQ i j => ?_⟩
      rcases List.mem_singleton.mp hQ with rfl; have h := hm Q List.mem_cons_self i j
      exact ⟨h.1, Nat.le_trans h.2 (by omega)⟩
  | M₁ :: M₂ :: rest, b, Kall, K, hs, hK, hm => by
      dsimp only [emitPairMatMulPass]
      have hm1 := emitMatMul_allDepth hs hK (hm M₁ List.mem_cons_self)
        (hm M₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      let Kout := K + Nat.log2 d + 2
      have hmax : max K K + Nat.log2 d + 2 = Kout := by omega
      rw [hmax] at hm1
      have ih := ht_emitPairMatMulPass_allDepth rest (max Kall Kout) K (hs.mono hm1.1) hm1.2.1
        (fun Q hQ i j => have h := hm Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ)) i j
          ⟨Nat.lt_of_lt_of_le h.1 hm1.1.length_le, by rw [wireDepth_eq_of_isPrefix hm1.1 h.1]; exact h.2⟩)
      have hmax2 : max (max Kall Kout) Kout = max Kall Kout := by omega
      refine ⟨hm1.1.trans ih.1, hmax2 ▸ ih.2.1, fun Q hQ i j => ?_⟩
      rcases List.mem_cons.mp hQ with rfl | htl
      · have h := hm1.2.2 i j
        exact ⟨Nat.lt_of_lt_of_le h.1 ih.1.length_le, by rw [wireDepth_eq_of_isPrefix ih.1 h.1]; exact h.2⟩
      · exact ih.2.2 Q htl i j

private theorem ht_emitBalMatProdLoop_allDepth {R : Type} [CommRing R] {V d : Nat} :
    ∀ (t : Nat) {b : AlgBuilder R V} (mats : List (Matrix (Fin d) (Fin d) Nat)) (Kall K : Nat),
      b.Seeded → AllWireDepthBounded b Kall →
      (∀ M ∈ mats, ∀ i j, M i j < b.gates.length ∧ b.wireDepth (M i j) ≤ K) →
      let res := emitBalMatProdLoop t b mats; let Kout := K + t * (Nat.log2 d + 2)
      b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
        ∀ M ∈ res.2, ∀ i j, M i j < res.1.gates.length ∧ res.1.wireDepth (M i j) ≤ Kout
  | 0, b, mats, Kall, K, _, hK, hm => by
      dsimp only [emitBalMatProdLoop]
      exact ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK,
        fun M hM i j => ⟨(hm M hM i j).1, Nat.le_trans (hm M hM i j).2 (by omega)⟩⟩
  | t + 1, b, mats, Kall, K, hs, hK, hm => by
      dsimp only [emitBalMatProdLoop]; have hp := ht_emitPairMatMulPass_allDepth mats Kall K hs hK hm
      have ih := ht_emitBalMatProdLoop_allDepth t (emitPairMatMulPass b mats).2 (max Kall (K + Nat.log2 d + 2))
        (K + Nat.log2 d + 2) (hs.mono hp.1) hp.2.1 hp.2.2
      have h1 : max (max Kall (K + Nat.log2 d + 2)) (K + Nat.log2 d + 2 + t * (Nat.log2 d + 2)) =
          max Kall (K + (t + 1) * (Nat.log2 d + 2)) := by rw [Nat.succ_mul]; omega
      have h2 : K + Nat.log2 d + 2 + t * (Nat.log2 d + 2) = K + (t + 1) * (Nat.log2 d + 2) := by
        rw [Nat.succ_mul]; omega
      refine ⟨hp.1.trans ih.1, h1 ▸ ih.2.1, fun M hM i j => have h := ih.2.2 M hM i j; ⟨h.1, h2 ▸ h.2⟩⟩

/-- All-gate depth preservation across `emitBalMatProd`. -/
theorem emitBalMatProd_allDepth {R : Type} [CommRing R] {V d : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    (mats : List (Matrix (Fin d) (Fin d) Nat)) (Kall K : Nat) (hK : AllWireDepthBounded b Kall)
    (hm : ∀ M ∈ mats, ∀ i j, M i j < b.gates.length ∧ b.wireDepth (M i j) ≤ K) :
    let res := emitBalMatProd b mats; let Kout := K + (Nat.log2 mats.length + 1) * (Nat.log2 d + 2)
    b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
      ∀ i j, res.2 i j < res.1.gates.length ∧ res.1.wireDepth (res.2 i j) ≤ Kout := by
  cases mats with
  | nil =>
      have hd0 := pcSeeded_base_depth hs; have := ht_seeded_len3 hs
      refine ⟨AlgBuilder.IsPrefix.refl b, allWireDepthBounded_weaken (Nat.le_max_left _ _) hK, fun i j => ?_⟩
      dsimp only [emitBalMatProd, idWireMat, Matrix.of_apply]; split_ifs
      · exact ⟨by omega, by rw [hd0.2.1]; exact Nat.zero_le _⟩
      · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩
  | cons M₀ tl =>
      have hl := ht_emitBalMatProdLoop_allDepth (Nat.log2 (M₀ :: tl).length + 1) (M₀ :: tl) Kall K hs hK hm
      refine ⟨hl.1, hl.2.1, fun i j => ?_⟩; dsimp only [emitBalMatProd]
      rcases ht_getD_zero_cases
        (emitBalMatProdLoop (Nat.log2 (M₀ :: tl).length + 1) b (M₀ :: tl)).2 (idWireMat d) with hm' | heq
      · exact hl.2.2 _ hm' i j
      · rw [heq]; have hd0 := pcSeeded_base_depth (hs.mono hl.1); have := ht_seeded_len3 (hs.mono hl.1)
        dsimp only [idWireMat, Matrix.of_apply]; split_ifs
        · exact ⟨by omega, by rw [hd0.2.1]; exact Nat.zero_le _⟩
        · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩

/-- All-gate depth preservation across `emitSinglePaddedToeplitz` (`+ 7 * (Nat.log2 (n + 2) + 1)^2`). -/
theorem emitSinglePaddedToeplitz_allDepth {R : Type} [CommRing R] {V n : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    (Kall K : Nat) (hK : AllWireDepthBounded b Kall)
    {W : Matrix (Fin n) (Fin n) Nat} (hW : ∀ i j, W i j < b.gates.length ∧ b.wireDepth (W i j) ≤ K) (t : Fin n) :
    let res := emitSinglePaddedToeplitz b W t; let Kout := K + 7 * (Nat.log2 (n + 2) + 1) ^ 2
    b.IsPrefix res.1 ∧ AllWireDepthBounded res.1 (max Kall Kout) ∧
      ∀ i j, res.2 i j < res.1.gates.length ∧ res.1.wireDepth (res.2 i j) ≤ Kout := by
  let L := Nat.log2 (n + 2) + 1; let Kout := K + 7 * L ^ 2
  have hL : 1 ≤ L := by dsimp only [L]; omega
  let m := n - 1 - t.val; let subW := berkTrailingSubmat W t
  let rowW : Matrix (Fin 1) (Fin m) Nat := Matrix.of fun _ j => subW 0 j.succ
  let colW : Matrix (Fin m) (Fin 1) Nat := Matrix.of fun i _ => subW i.succ 0
  let minW : Matrix (Fin m) (Fin m) Nat := subW.submatrix Fin.succ Fin.succ
  have hm_lt : m < n := by dsimp only [m]; have := t.isLt; omega
  have hlogm1 : Nat.log2 (m + 1) + 1 ≤ L := by
    have := ht_nat_log2_mono (by omega : m + 1 ≤ n + 2); dsimp only [L]; omega
  have hstepm : Nat.log2 m + 2 ≤ 2 * L := by
    have := ht_nat_log2_mono (by omega : m ≤ n + 2); dsimp only [L]; omega
  have hP := emitMatPows_allDepth hs m Kall K hK (M := minW) (fun _ _ => hW _ _)
  let sP := emitMatPows b m minW; have hsP := hs.mono hP.1
  let Kp := K + (Nat.log2 (m + 1) + 1) * (Nat.log2 m + 2)
  have hKp : Kp ≤ K + 2 * L ^ 2 := by
    have hmul : (Nat.log2 (m + 1) + 1) * (Nat.log2 m + 2) ≤ L * (2 * L) := Nat.mul_le_mul hlogm1 hstepm
    have hsq : L * (2 * L) = 2 * L ^ 2 := by ring
    omega
  have hw00 : subW 0 0 < b.gates.length ∧ b.wireDepth (subW 0 0) ≤ K := hW _ _
  have hwf0 : subW 0 0 < sP.1.gates.length := Nat.lt_of_lt_of_le hw00.1 hP.1.length_le
  have hdw0 : sP.1.wireDepth (subW 0 0) ≤ K := by rw [wireDepth_eq_of_isPrefix hP.1 hw00.1]; exact hw00.2
  have hd_n0 : evalGateDepth (evalGateDepths [] sP.1.gates) (@AlgGate.mul R V 2 (subW 0 0)) ≤ K + 1 := by
    have hd2 : (evalGateDepths [] sP.1.gates).getD 2 0 = 0 := (pcSeeded_base_depth hsP).2.2
    dsimp only [evalGateDepth]; rw [hd2]; exact Nat.succ_le_succ (max_le (Nat.zero_le _) hdw0)
  let sN := sP.1.emitNeg (subW 0 0); have hpN : sP.1.IsPrefix sN.1 := ⟨[.mul 2 _], rfl⟩
  have hKN : AllWireDepthBounded sN.1 (max (max Kall Kp) (K + 1)) := allWireDepthBounded_push hP.2.1 (.mul 2 _) hd_n0
  have hdN_w : sN.1.wireDepth sN.2 ≤ K + 1 := (ht_push_wireDepth sP.1 _).trans_le hd_n0
  have hsqL : 1 ≤ L ^ 2 := by nlinarith
  have hKout_N : max (max Kall Kp) (K + 1) ≤ max Kall Kout := by dsimp only [Kout]; omega
  have hQ := allWireDepthBounded_emitFinFun (m + 1) (fun b' k =>
      let s1 := emitMatMul b' rowW (sP.2 k); let s2 := emitMatMul s1.1 s1.2 colW; s2.1.emitNeg (s2.2 0 0))
    (fun b' _ w => w < b'.gates.length ∧ b'.wireDepth w ≤ Kout)
    (fun _ _ hw hp => ⟨Nat.lt_of_lt_of_le hw.1 hp.length_le, (wireDepth_eq_of_isPrefix hp hw.1).symm ▸ hw.2⟩)
    (max Kall Kout) Kout (allWireDepthBounded_weaken hKout_N hKN) (fun {b'} k hpb' hKb' => by
      have htot := hP.1.trans (hpN.trans hpb'); have hsb' := (hsP.mono hpN).mono hpb'
      have hKb'_eq : AllWireDepthBounded b' (max Kall Kout) := by simpa [Nat.max_assoc, Nat.max_self] using hKb'
      have hm1 := emitMatMul_allDepth hsb' hKb'_eq (KA := K) (KB := Kp) (A := rowW) (B := sP.2 k)
        (fun i' j' => have hw : rowW i' j' < b.gates.length ∧ b.wireDepth (rowW i' j') ≤ K := hW _ _
          ⟨Nat.lt_of_lt_of_le hw.1 htot.length_le, by rw [wireDepth_eq_of_isPrefix htot hw.1]; exact hw.2⟩)
        (fun i j => have h := hP.2.2 k i j
          ⟨Nat.lt_of_lt_of_le h.1 (hpN.trans hpb').length_le,
           by rw [wireDepth_eq_of_isPrefix (hpN.trans hpb') h.1]; exact h.2⟩)
      let s1 := emitMatMul b' rowW (sP.2 k)
      have hm2 := emitMatMul_allDepth (hsb'.mono hm1.1) hm1.2.1 (KA := max K Kp + Nat.log2 m + 2) (KB := K)
        (A := s1.2) (B := colW) hm1.2.2
        (fun i' j' => have hw : colW i' j' < b.gates.length ∧ b.wireDepth (colW i' j') ≤ K := hW _ _
          ⟨Nat.lt_of_lt_of_le hw.1 (htot.trans hm1.1).length_le,
           by rw [wireDepth_eq_of_isPrefix (htot.trans hm1.1) hw.1]; exact hw.2⟩)
      let s2 := emitMatMul s1.1 s1.2 colW; let hp3 : s2.1.IsPrefix (s2.1.emitNeg (s2.2 0 0)).1 := ⟨[.mul 2 _], rfl⟩
      have hd00 : s2.1.wireDepth (s2.2 0 0) ≤ max (max K Kp + Nat.log2 m + 2) K + Nat.log2 m + 2 :=
        (hm2.2.2 0 0).2
      have h4L : 4 * L + 1 ≤ 5 * L ^ 2 := by nlinarith
      have hle_out : max (max K Kp + Nat.log2 m + 2) K + Nat.log2 m + 2 + 1 ≤ Kout := by
        dsimp only [Kout]; omega
      have hn_d : evalGateDepth (evalGateDepths [] s2.1.gates) (@AlgGate.mul R V 2 (s2.2 0 0)) ≤ Kout := by
        have hd2 : (evalGateDepths [] s2.1.gates).getD 2 0 = 0 :=
          (pcSeeded_base_depth ((hsb'.mono hm1.1).mono hm2.1)).2.2
        dsimp only [evalGateDepth]; rw [hd2]
        exact (Nat.succ_le_succ (max_le (Nat.zero_le _) hd00)).trans hle_out
      have hK3 := allWireDepthBounded_push hm2.2.1 (.mul 2 (s2.2 0 0)) hn_d
      refine ⟨hm1.1.trans (hm2.1.trans hp3), allWireDepthBounded_weaken (by dsimp only [Kout] at *; omega) hK3,
        by simp [AlgBuilder.emitNeg, AlgBuilder.push], (ht_push_wireDepth s2.1 _).trans_le hn_d⟩)
  let sQ := emitFinFun (m + 1) (fun b' k =>
    let s1 := emitMatMul b' rowW (sP.2 k); let s2 := emitMatMul s1.1 s1.2 colW; s2.1.emitNeg (s2.2 0 0)) sN.1
  have hres1 : (emitSinglePaddedToeplitz b W t).1 = sQ.1 := rfl
  have hres2 : (emitSinglePaddedToeplitz b W t).2 = assemblePaddedToeplitzWires n m sN.2 sQ.2 := rfl
  have hKout_eq : K + 7 * (Nat.log2 (n + 2) + 1) ^ 2 = Kout := rfl
  have hmaxQ : max (max Kall Kout) Kout = max Kall Kout := by omega
  refine ⟨hres1.symm ▸ (hP.1.trans (hpN.trans hQ.1)), hres1.symm ▸ hKout_eq ▸ (hmaxQ ▸ hQ.2.1), fun i j => ?_⟩
  rw [hres1, hres2]; change _ < sQ.1.gates.length ∧ sQ.1.wireDepth _ ≤ Kout
  have hlen3 : 3 ≤ sQ.1.gates.length := ht_seeded_len3 ((hsP.mono hpN).mono hQ.1)
  have hd0 := pcSeeded_base_depth ((hsP.mono hpN).mono hQ.1)
  dsimp only [assemblePaddedToeplitzWires, Matrix.of_apply]; split_ifs
  · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩
  · exact ⟨by omega, by rw [hd0.2.1]; exact Nat.zero_le _⟩
  · have hNlt : sN.2 < sN.1.gates.length := by simp [sN, AlgBuilder.emitNeg, AlgBuilder.push]
    exact ⟨Nat.lt_of_lt_of_le hNlt hQ.1.length_le,
      by rw [wireDepth_eq_of_isPrefix hQ.1 hNlt]; dsimp only [Kout]; omega⟩
  · exact hQ.2.2 ⟨i.val - j.val - 2, by omega⟩
  · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩
  · exact ⟨by omega, by rw [hd0.1]; exact Nat.zero_le _⟩

/-- **All-Gate `O(log² n)` Depth Bound for Berkowitz Circuits & Derived `PCProof`s (`berkowitzDetCirc_allDepth`):**
Every internal gate in `berkowitzDetCirc R n` (not merely the output wire) has syntactic depth
`≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2`; consequently, any `PCProof` extending `initVarMat` + `emitBerkowitzDet`
with depth `≤ K` compiles via `pcProof_to_pfProof` to a `PFProof` of size `O(numLines · 2^K)`. -/
theorem berkowitzDetCirc_allDepth (R : Type) [CommRing R] (n : Nat) :
    let L := Nat.log2 (n + 2) + 1
    AllWireDepthBounded { gates := (berkowitzDetCirc R n).gates } (10 * L ^ 2) := by
  let L := Nat.log2 (n + 2) + 1
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have h0 := allWireDepthBounded_emitMatFromFn (fun b i j => b.emitVar (flatMatIdx i j))
    (b := AlgBuilder.init R (n * n)) 0 0 (allWireDepthBounded_init R (n * n)) (fun {b'} i j _ hKb' => by
      dsimp only [AlgBuilder.emitVar]
      exact ⟨⟨[.var (flatMatIdx i j)], rfl⟩,
        allWireDepthBounded_push hKb' (.var (flatMatIdx i j)) (Nat.zero_le 0),
        by simp [AlgBuilder.push], (ht_push_wireDepth b' (.var (flatMatIdx i j))).trans_le (Nat.zero_le 0)⟩)
  let s0 := initVarMat R n
  have hs0 : s0.1.Seeded := h0.1
  have hKeq : 0 + 7 * (Nat.log2 (n + 2) + 1) ^ 2 = 7 * L ^ 2 := by dsimp only [L]; ring
  have hmax0 : max (0 : Nat) (7 * L ^ 2) = 7 * L ^ 2 := by omega
  have hmaxTs : max (7 * L ^ 2) (0 + 7 * (Nat.log2 (n + 2) + 1) ^ 2) = 7 * L ^ 2 := by rw [hKeq, Nat.max_self]
  have hTs := allWireDepthBounded_emitFinFun n (fun b' t => emitSinglePaddedToeplitz b' s0.2 t)
    (fun b' _ T => ∀ i j, T i j < b'.gates.length ∧ b'.wireDepth (T i j) ≤ 7 * L ^ 2)
    (fun _ T hq hp i j => ⟨Nat.lt_of_lt_of_le (hq i j).1 hp.length_le,
      (wireDepth_eq_of_isPrefix hp (hq i j).1).symm ▸ (hq i j).2⟩) 0 (7 * L ^ 2)
    h0.2.1 (fun {b'} t hpb' hKb' => by
      have hm := emitSinglePaddedToeplitz_allDepth (hs0.mono hpb') (7 * L ^ 2) 0
        (hmax0 ▸ hKb') (fun i j => ⟨Nat.lt_of_lt_of_le (h0.2.2 i j).1 hpb'.length_le,
          by rw [wireDepth_eq_of_isPrefix hpb' (h0.2.2 i j).1]; exact (h0.2.2 i j).2⟩) t
      exact ⟨hm.1, hmaxTs ▸ hm.2.1, fun i j => ⟨(hm.2.2 i j).1, hKeq ▸ (hm.2.2 i j).2⟩⟩)
  let sTs := emitFinFun n (fun b' t => emitSinglePaddedToeplitz b' s0.2 t) s0.1
  have hPr := emitBalMatProd_allDepth (hs0.mono hTs.1) ((List.finRange n).map sTs.2)
    (7 * L ^ 2) (7 * L ^ 2) (hmax0 ▸ hTs.2.1) (fun M hM i j => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM; exact hTs.2.2 t i j)
  have h9 : 7 * L ^ 2 + (Nat.log2 ((List.finRange n).map sTs.2).length + 1) * (Nat.log2 (n + 1) + 2) ≤
      9 * L ^ 2 := by
    have h1 : Nat.log2 n + 1 ≤ L := by have := ht_nat_log2_mono (by omega : n ≤ n + 2); dsimp only [L]; omega
    have h2 : Nat.log2 (n + 1) + 2 ≤ 2 * L := by
      have := ht_nat_log2_mono (by omega : n + 1 ≤ n + 2); dsimp only [L]; omega
    have hmul : (Nat.log2 n + 1) * (Nat.log2 (n + 1) + 2) ≤ L * (2 * L) := Nat.mul_le_mul h1 h2
    have hsq : L * (2 * L) = 2 * L ^ 2 := by ring
    simp only [List.length_map, List.length_finRange]; omega
  let sC := emitBerkowitzCharPoly s0.1 s0.2
  have hKC : AllWireDepthBounded sC.1 (9 * L ^ 2) :=
    allWireDepthBounded_weaken (by omega) hPr.2.1
  have hdC : sC.1.wireDepth (sC.2 (Fin.last n)) ≤ 9 * L ^ 2 := Nat.le_trans (hPr.2.2 (Fin.last n) 0).2 h9
  change AllWireDepthBounded (emitBerkowitzDet s0.1 s0.2).1 (10 * L ^ 2)
  dsimp only [emitBerkowitzDet]; split_ifs
  · exact allWireDepthBounded_weaken (by omega) hKC
  · have hd2 : (evalGateDepths [] sC.1.gates).getD 2 0 = 0 :=
      (pcSeeded_base_depth (hs0.mono (hTs.1.trans hPr.1))).2.2
    have hsq : 1 ≤ L ^ 2 := by nlinarith
    have hn_d : evalGateDepth (evalGateDepths [] sC.1.gates) (@AlgGate.mul R (n * n) 2 (sC.2 (Fin.last n))) ≤
        10 * L ^ 2 := by
      dsimp only [evalGateDepth]; rw [hd2]
      exact (Nat.succ_le_succ (max_le (Nat.zero_le _) hdC)).trans (by omega)
    exact allWireDepthBounded_weaken (by omega) (allWireDepthBounded_push hKC (.mul 2 _) hn_d)

/-- Explicit size-vs-depth bridge for any `PCProof` satisfying `AllWireDepthBounded π.b K`
(such as proofs extending `berkowitzDetCirc R n` by `O(log² n)`-depth steps). -/
theorem berkowitzDetCirc_pc_bounds {R : Type} [CommRing R] {n : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R (n * n) hyps lhs rhs)
    {K : Nat} (hK : AllWireDepthBounded π.b K) :
    π.maxDepth ≤ K ∧
    (pcProof_to_pfProof π).size ≤ π.lines.length * (900 * 2 ^ (K + 1) + 2000) + 4 * 2 ^ (K + 1) + 6 := by
  have hm := π.maxDepth_le_of_allWireDepthBounded hK
  have hpow : 2 ^ (π.maxDepth + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hm, le_trans (pcProof_to_pfProof_size_le π) ?_⟩
  nlinarith

end PNP.HrubesTzameretArithProofCore

