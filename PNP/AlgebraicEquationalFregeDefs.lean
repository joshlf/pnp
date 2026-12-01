/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IdealProofSystemSimulations
import PNP.AlgebraicProofSimulations
import PNP.PolynomialCalculusPHPCore

/-!
# Grigoriev–Hirsch Algebraic Formula Equational Proof System (`AlgFrege`)

This module formalizes the equational algebraic-formula proof system `AlgFrege` of Grigoriev
and Hirsch (TCS 303(1):83–102, 2003) over an arbitrary commutative ring `R`, proving:

1. **Syntactic Formulas & Equational Derivations (`AlgFormula`, `AlgFregeProof`):**
   - Algebraic formulas `AlgFormula R n` built from constants, variables `x_i`, `+`, `*`, `-` with
     exact AST formula size `AlgFormula.size` (no monomial expansion).
   - Equational derivations `AlgFregeProof R axioms` proving equations `lhs = rhs` from initial
     polynomial axioms `h_k = 0` and Boolean axioms `x_i^2 = x_i` via ring-identity axioms,
     equivalence/congruence rules, and ideal combination rules, refuting `axioms` by deriving
     `1 = 0`.
2. **Unconditional Soundness (`algFrege_ring_sound`, `algFregeCNFSystem`):**
   Every valid `AlgFregeProof R cnf` over `[CommRing R] [Nontrivial R]` certifies unsatisfiability.
3. **Algebraic Simulation Hierarchy:**
   - `algFrege_p_simulates_in_ips`: `IPS_R` and `IPS_LIN_R` `p`-simulate `AlgFrege_R`.
   - `pcr_p_simulates_in_algFrege`, `pc_p_simulates_in_algFrege`: `AlgFrege_R` `p`-simulates both
     `PCR_R` and `PC_R` over every `[CommRing R] [Nontrivial R]`.
   - `dagFrege_p_simulates_in_algFrege`: `AlgFrege_R` `p`-simulates `DAG`-Frege over every
     `[CommRing R] [Nontrivial R]` via idempotent Boolean case-splitting over 3-variable templates.

## Prior Art & Attribution

Our CNF proof-system interface, `IPS` circuit compilation (`IPSBld`, `PureWire`, `LinWire`),
`PolynomialCalculus` / `PCR` bridges, and `DAG`-Frege structures build on existing formalizations
in this repository as well as external Lean 4 proof-complexity priors:
- `cslib-community/cslib-frontier` (`CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/*`,
  `Nullstellensatz/*`)
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexity.lean`, `ProofComplexity/Helpers/L109.lean`).
-/

namespace PNP.AlgebraicEquationalFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.IdealProofSystem
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations

/-! ## Section 1: Algebraic Formulas and CNF Axiom Encoding -/

/-- Algebraic formula AST over a commutative ring `R` in `n` variables, measured without
expanding products into monomials. -/
inductive AlgFormula (R : Type) (n : Nat) : Type where
  | const (c : R)
  | var (i : Fin n)
  | add (f g : AlgFormula R n)
  | mul (f g : AlgFormula R n)
  | neg (f : AlgFormula R n)

/-- Subtraction formula `f - g` built as `f + (-g)`. -/
@[reducible] def AlgFormula.sub {R : Type} {n : Nat} (f g : AlgFormula R n) : AlgFormula R n :=
  .add f (.neg g)

/-- Boolean-negation algebraic formula `1 - f`. -/
@[reducible] def AlgFormula.oneSub {R : Type} [One R] {n : Nat} (f : AlgFormula R n) : AlgFormula R n :=
  .add (.const 1) (.neg f)

/-- Exact AST size (node count) of an `AlgFormula`. -/
def AlgFormula.size {R : Type} {n : Nat} : AlgFormula R n → Nat
  | .const _ => 1
  | .var _ => 1
  | .add f g => f.size + g.size + 1
  | .mul f g => f.size + g.size + 1
  | .neg f => f.size + 1

/-- Every `AlgFormula` has AST size at least `1`. -/
theorem AlgFormula.one_le_size {R : Type} {n : Nat} (f : AlgFormula R n) : 1 ≤ f.size := by
  cases f <;> simp [AlgFormula.size]

/-- Size of `AlgFormula.sub`. -/
@[simp] theorem AlgFormula.size_sub {R : Type} {n : Nat} (f g : AlgFormula R n) :
    (f.sub g).size = f.size + g.size + 2 := by
  simp [AlgFormula.size]; omega

/-- Size of `AlgFormula.oneSub`. -/
@[simp] theorem AlgFormula.size_oneSub {R : Type} [One R] {n : Nat} (f : AlgFormula R n) :
    f.oneSub.size = f.size + 3 := by
  simp [AlgFormula.size]; omega

/-- Evaluate an `AlgFormula R n` in any `R`-algebra `S` along ring homomorphism `ι : R →+* S`. -/
def AlgFormula.evalHom {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat} :
    AlgFormula R n → (Fin n → S) → S
  | .const c, _ => ι c
  | .var i, x => x i
  | .add f g, x => f.evalHom ι x + g.evalHom ι x
  | .mul f g, x => f.evalHom ι x * g.evalHom ι x
  | .neg f, x => -(f.evalHom ι x)

/-- Evaluate an `AlgFormula R n` in its base ring `R`. -/
def AlgFormula.eval {R : Type} [CommRing R] {n : Nat} (f : AlgFormula R n) (x : Fin n → R) : R :=
  f.evalHom (RingHom.id R) x

/-- Evaluation of `AlgFormula.sub`. -/
@[simp] theorem AlgFormula.evalHom_sub {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (f g : AlgFormula R n) (x : Fin n → S) :
    (f.sub g).evalHom ι x = f.evalHom ι x - g.evalHom ι x := by
  simp [AlgFormula.evalHom, sub_eq_add_neg]

/-- Evaluation of `AlgFormula.oneSub`. -/
@[simp] theorem AlgFormula.evalHom_oneSub {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (f : AlgFormula R n) (x : Fin n → S) :
    f.oneSub.evalHom ι x = 1 - f.evalHom ι x := by
  simp [AlgFormula.evalHom, sub_eq_add_neg]

/-- Multivariate polynomial denoted by an `AlgFormula`. -/
noncomputable def AlgFormula.toMvPoly {R : Type} [CommRing R] {n : Nat}
    (f : AlgFormula R n) : MvPolynomial (Fin n) R :=
  f.evalHom MvPolynomial.C MvPolynomial.X

/-- Evaluating `f.toMvPoly` in `S` along `(ι, x)` equals `f.evalHom ι x`. -/
theorem AlgFormula.eval₂Hom_toMvPoly {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (f : AlgFormula R n) (x : Fin n → S) :
    MvPolynomial.eval₂Hom ι x f.toMvPoly = f.evalHom ι x := by
  induction f with
  | const c => simp [AlgFormula.toMvPoly, AlgFormula.evalHom]
  | var i => simp [AlgFormula.toMvPoly, AlgFormula.evalHom]
  | add f g ihf ihg =>
      simp only [AlgFormula.toMvPoly, AlgFormula.evalHom, map_add] at ihf ihg ⊢
      rw [ihf, ihg]
  | mul f g ihf ihg =>
      simp only [AlgFormula.toMvPoly, AlgFormula.evalHom, map_mul] at ihf ihg ⊢
      rw [ihf, ihg]
  | neg f ihf =>
      simp only [AlgFormula.toMvPoly, AlgFormula.evalHom, map_neg] at ihf ⊢
      rw [ihf]

/-- Fold a list of `AlgFormula`s into an algebraic sum tree. -/
def AlgFormula.sumList (R : Type) [Zero R] {n : Nat} : List (AlgFormula R n) → AlgFormula R n
  | [] => .const 0
  | f :: fs => .add f (sumList R fs)

/-- Fold a list of `AlgFormula`s into an algebraic product tree. -/
def AlgFormula.prodList (R : Type) [One R] {n : Nat} : List (AlgFormula R n) → AlgFormula R n
  | [] => .const 1
  | f :: fs => .mul f (prodList R fs)

/-- Evaluation of `AlgFormula.sumList`. -/
@[simp] theorem AlgFormula.evalHom_sumList {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (fs : List (AlgFormula R n)) (x : Fin n → S) :
    (AlgFormula.sumList R fs).evalHom ι x = (fs.map fun f => f.evalHom ι x).sum := by
  induction fs with
  | nil => simp [AlgFormula.sumList, AlgFormula.evalHom]
  | cons f fs ih =>
      simp only [AlgFormula.sumList, AlgFormula.evalHom, List.map_cons, List.sum_cons, ih]

/-- Evaluation of `AlgFormula.prodList`. -/
@[simp] theorem AlgFormula.evalHom_prodList {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (fs : List (AlgFormula R n)) (x : Fin n → S) :
    (AlgFormula.prodList R fs).evalHom ι x = (fs.map fun f => f.evalHom ι x).prod := by
  induction fs with
  | nil => simp [AlgFormula.prodList, AlgFormula.evalHom]
  | cons f fs ih =>
      simp only [AlgFormula.prodList, AlgFormula.evalHom, List.map_cons, List.prod_cons, ih]

/-- Size bound on `AlgFormula.sumList`. -/
theorem AlgFormula.size_sumList {R : Type} [Zero R] {n : Nat} (fs : List (AlgFormula R n)) :
    (AlgFormula.sumList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 := by
  induction fs with
  | nil => simp [AlgFormula.sumList, AlgFormula.size]
  | cons f fs ih =>
      simp only [AlgFormula.sumList, AlgFormula.size, List.map_cons, List.sum_cons,
        List.length_cons, ih]
      omega

/-- Size bound on `AlgFormula.prodList`. -/
theorem AlgFormula.size_prodList {R : Type} [One R] {n : Nat} (fs : List (AlgFormula R n)) :
    (AlgFormula.prodList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 := by
  induction fs with
  | nil => simp [AlgFormula.prodList, AlgFormula.size]
  | cons f fs ih =>
      simp only [AlgFormula.prodList, AlgFormula.size, List.map_cons, List.sum_cons,
        List.length_cons, ih]
      omega

/-- Falsity-encoded algebraic formula for a CNF literal: `1 - x_v` for positive literals,
`x_v` for negated literals (`0` iff satisfied). -/
def litToAlgFormula (R : Type) [One R] {n : Nat} (l : Lit n) : AlgFormula R n :=
  if l.sign then (AlgFormula.var l.var).oneSub else AlgFormula.var l.var

/-- Size of `litToAlgFormula` is at most `4`. -/
theorem litToAlgFormula_size_le (R : Type) [One R] {n : Nat} (l : Lit n) :
    (litToAlgFormula R l).size ≤ 4 := by
  dsimp only [litToAlgFormula]
  cases l.sign <;> simp [AlgFormula.size]

/-- Evaluation of `litToAlgFormula` at a Boolean assignment `a`. -/
theorem litToAlgFormula_evalHom (R : Type) {S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (l : Lit n) (a : Assignment n) :
    (litToAlgFormula R l).evalHom ι (boolAssignToRing S a) = if l.eval a then 0 else 1 := by
  rcases l with ⟨v, s⟩
  cases s <;> cases ha : a v <;>
    simp [litToAlgFormula, Lit.eval, boolAssignToRing, AlgFormula.oneSub, AlgFormula.evalHom, ha]

/-- Falsity-encoded algebraic formula for a CNF clause `c`: product of literal falsities. -/
def clauseToAlgFormula (R : Type) [One R] {n : Nat} (c : Clause n) : AlgFormula R n :=
  AlgFormula.prodList R (c.map (litToAlgFormula R))

/-- Size bound on `clauseToAlgFormula`: linear in `c.length`. -/
theorem clauseToAlgFormula_size_le (R : Type) [One R] {n : Nat} (c : Clause n) :
    (clauseToAlgFormula R c).size ≤ 5 * c.length + 1 := by
  dsimp only [clauseToAlgFormula]
  rw [AlgFormula.size_prodList, List.length_map, List.map_map]
  have hsum : (c.map (AlgFormula.size ∘ litToAlgFormula R)).sum ≤ 4 * c.length := by
    induction c with
    | nil => simp
    | cons l ls ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have hl := litToAlgFormula_size_le R l
        dsimp only [Function.comp_def] at ih ⊢
        omega
  omega

/-- Evaluating `clauseToAlgFormula R c` agrees with `clauseToCircuit R c`. -/
theorem clauseToAlgFormula_evalHom_eq {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (c : Clause n) (x : Fin n → S) :
    (clauseToAlgFormula R c).evalHom ι x = (clauseToCircuit R c).evalHom ι x := by
  rw [evalHom_clauseToCircuit]
  dsimp only [clauseToAlgFormula]
  rw [AlgFormula.evalHom_prodList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  dsimp only [Function.comp_def, litToAlgFormula]
  cases l.sign <;> simp [AlgFormula.evalHom, sub_eq_add_neg]

/-- At any Boolean assignment `a`, `clauseToAlgFormula R c` vanishes iff `c` is satisfied. -/
theorem clauseToAlgFormula_evalHom_bool (R : Type) {S : Type} [CommRing R] [CommRing S]
    (ι : R →+* S) {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToAlgFormula R c).evalHom ι (boolAssignToRing S a) = if Clause.eval c a then 0 else 1 := by
  induction c with
  | nil =>
      simp only [clauseToAlgFormula, List.map_nil, AlgFormula.prodList, AlgFormula.evalHom, map_one]
      rfl
  | cons l ls ih =>
      simp only [clauseToAlgFormula, List.map_cons, AlgFormula.prodList, AlgFormula.evalHom] at ih ⊢
      rw [litToAlgFormula_evalHom, ih]
      change (if l.eval a then (0 : S) else 1) * (if Clause.eval ls a then 0 else 1) =
        if (l.eval a || Clause.eval ls a) then 0 else 1
      cases l.eval a <;> cases Clause.eval ls a <;> simp

/-- List of falsity-encoded algebraic formulas representing `cnf : CNF n`. -/
def cnfToAlgAxioms (R : Type) [One R] {n : Nat} (cnf : CNF n) : List (AlgFormula R n) :=
  cnf.map (clauseToAlgFormula R)

/-- Total formula size of `cnfToAlgAxioms R cnf` is `O(cnfSize cnf)`. -/
theorem cnfToAlgAxioms_size_le (R : Type) [One R] {n : Nat} (cnf : CNF n) :
    ((cnfToAlgAxioms R cnf).map AlgFormula.size).sum ≤ 5 * cnfSize cnf := by
  induction cnf with
  | nil => simp [cnfToAlgAxioms, cnfSize]
  | cons c cs ih =>
      simp only [cnfToAlgAxioms, cnfSize, List.map_cons, List.sum_cons] at ih ⊢
      have hc := clauseToAlgFormula_size_le R c
      omega

/-! ## Section 2: Equational Algebraic Frege Proof System (`AlgFregeProof`) -/

/-- Ring-identity axiom schemas of `AlgFrege`. -/
inductive AlgRingAx (R : Type) (n : Nat) : Type where
  | addAssoc (f g h : AlgFormula R n)
  | addComm (f g : AlgFormula R n)
  | zeroAdd (f : AlgFormula R n)
  | addNeg (f : AlgFormula R n)
  | mulAssoc (f g h : AlgFormula R n)
  | mulComm (f g : AlgFormula R n)
  | oneMul (f : AlgFormula R n)
  | leftDistrib (f g h : AlgFormula R n)
  | constAdd (a b : R)
  | constMul (a b : R)
  | constNeg (a : R)

/-- Left-hand side formula of an `AlgRingAx`. -/
@[reducible] def AlgRingAx.lhs {R : Type} [Zero R] [One R] {n : Nat} : AlgRingAx R n → AlgFormula R n
  | .addAssoc f g h => (f.add g).add h
  | .addComm f g => f.add g
  | .zeroAdd f => (AlgFormula.const 0).add f
  | .addNeg f => f.add f.neg
  | .mulAssoc f g h => (f.mul g).mul h
  | .mulComm f g => f.mul g
  | .oneMul f => (AlgFormula.const 1).mul f
  | .leftDistrib f g h => f.mul (g.add h)
  | .constAdd a b => (AlgFormula.const a).add (AlgFormula.const b)
  | .constMul a b => (AlgFormula.const a).mul (AlgFormula.const b)
  | .constNeg a => (AlgFormula.const a).neg

/-- Right-hand side formula of an `AlgRingAx`. -/
@[reducible] def AlgRingAx.rhs {R : Type} [Add R] [Mul R] [Neg R] [Zero R] {n : Nat} :
    AlgRingAx R n → AlgFormula R n
  | .addAssoc f g h => f.add (g.add h)
  | .addComm f g => g.add f
  | .zeroAdd f => f
  | .addNeg _ => AlgFormula.const 0
  | .mulAssoc f g h => f.mul (g.mul h)
  | .mulComm f g => g.mul f
  | .oneMul f => f
  | .leftDistrib f g h => (f.mul g).add (f.mul h)
  | .constAdd a b => AlgFormula.const (a + b)
  | .constMul a b => AlgFormula.const (a * b)
  | .constNeg a => AlgFormula.const (-a)

/-- Every `AlgRingAx` holds identically in any `R`-algebra `S`. -/
theorem AlgRingAx.evalHom_eq {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) {n : Nat}
    (ax : AlgRingAx R n) (x : Fin n → S) :
    ax.lhs.evalHom ι x = ax.rhs.evalHom ι x := by
  cases ax <;> simp [AlgRingAx.rhs, AlgFormula.evalHom, add_assoc, add_comm,
    mul_assoc, mul_comm, mul_add]

/-- Justification rules for an equational line in `AlgFrege`. -/
inductive AlgEqRule (R : Type) (n : Nat) : Type where
  | ringAx (ax : AlgRingAx R n)
  | refl (f : AlgFormula R n)
  | symm (i : Nat)
  | trans (i j : Nat)
  | congrAdd (i j : Nat)
  | congrMul (i j : Nat)
  | congrNeg (i : Nat)
  | axiomEq (idx : Nat)
  | boolEq (v : Fin n)
  | idealAdd (i j : Nat)
  | idealMul (h : AlgFormula R n) (i : Nat)

/-- Single derived equational line `lhs = rhs` in an `AlgFrege` proof. -/
structure AlgEqLine (R : Type) (n : Nat) : Type where
  rule : AlgEqRule R n
  lhs : AlgFormula R n
  rhs : AlgFormula R n

/-- Syntactic symbol size of an `AlgEqLine`. -/
def AlgEqLine.size {R : Type} {n : Nat} (l : AlgEqLine R n) : Nat :=
  l.lhs.size + l.rhs.size + 1

/-- Local validity of a single `AlgEqLine` relative to `axioms` and previously derived pairs
`prev`. -/
def AlgEqLine.Valid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgFormula R n)) (prev : List (AlgFormula R n × AlgFormula R n))
    (l : AlgEqLine R n) : Prop :=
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
  | .axiomEq idx =>
      ∃ _ : idx < axioms.length, l.lhs = axioms[idx] ∧ l.rhs = .const 0
  | .boolEq v => l.lhs = (AlgFormula.var v).mul (AlgFormula.var v) ∧ l.rhs = AlgFormula.var v
  | .idealAdd i j =>
      ∃ _ : i < prev.length, ∃ _ : j < prev.length,
        prev[i].2 = .const 0 ∧ prev[j].2 = .const 0 ∧
        l.lhs = (prev[i].1).add (prev[j].1) ∧ l.rhs = .const 0
  | .idealMul h i =>
      ∃ _ : i < prev.length,
        prev[i].2 = .const 0 ∧ l.lhs = h.mul (prev[i].1) ∧ l.rhs = .const 0

/-- Sequential validity of a list of `AlgEqLine`s starting from `prev`. -/
def AlgFregeValid {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgFormula R n)) :
    List (AlgFormula R n × AlgFormula R n) → List (AlgEqLine R n) → Prop
  | _, [] => True
  | prev, l :: ls => l.Valid axioms prev ∧ AlgFregeValid axioms (prev ++ [(l.lhs, l.rhs)]) ls

/-- Appending two valid blocks of `AlgEqLine`s preserves `AlgFregeValid`. -/
theorem algFregeValid_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgFormula R n)) :
    ∀ (prev : List (AlgFormula R n × AlgFormula R n)) (ls₁ ls₂ : List (AlgEqLine R n)),
      AlgFregeValid axioms prev ls₁ →
      AlgFregeValid axioms (prev ++ ls₁.map fun l => (l.lhs, l.rhs)) ls₂ →
      AlgFregeValid axioms prev (ls₁ ++ ls₂)
  | _, [], _, _, h2 => by simpa using h2
  | prev, l :: ls₁, ls₂, ⟨hl, h1⟩, h2 => by
      refine ⟨hl, algFregeValid_append axioms (prev ++ [(l.lhs, l.rhs)]) ls₁ ls₂ h1 ?_⟩
      simpa [List.append_assoc] using h2

/-- Concrete `AlgFrege` refutation of `axioms` over `[CommRing R]` deriving `1 = 0`. -/
structure AlgFregeProof (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgFormula R n)) : Type where
  lines : List (AlgEqLine R n)
  valid : AlgFregeValid axioms [] lines
  nonempty : lines ≠ []
  derives_one_eq_zero :
    (lines.getLast nonempty).lhs = .const 1 ∧ (lines.getLast nonempty).rhs = .const 0

/-- Syntactic formula size of an `AlgFregeProof`. -/
def AlgFregeProof.size {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (π : AlgFregeProof R axioms) : Nat :=
  (π.lines.map AlgEqLine.size).sum + 1

private theorem algFregeValid_sound_aux {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {n : Nat} (axioms : List (AlgFormula R n)) (x : Fin n → S)
    (hbool : ∀ v : Fin n, x v * x v = x v)
    (hax : ∀ f ∈ axioms, f.evalHom ι x = 0) :
    ∀ (ls : List (AlgEqLine R n)) (prev : List (AlgFormula R n × AlgFormula R n)),
      (∀ p ∈ prev, p.1.evalHom ι x = p.2.evalHom ι x) →
      AlgFregeValid axioms prev ls →
      ∀ l ∈ ls, l.lhs.evalHom ι x = l.rhs.evalHom ι x
  | [], _, _, _, _, hl => False.elim (List.not_mem_nil hl)
  | l :: ls, prev, hprev, ⟨hvl, hvs⟩, l', hl' => by
      have hl_eq : l.lhs.evalHom ι x = l.rhs.evalHom ι x := by
        cases hr : l.rule with
        | ringAx ax =>
            simp only [AlgEqLine.Valid, hr] at hvl
            rw [hvl.1, hvl.2]
            exact ax.evalHom_eq ι x
        | refl f =>
            simp only [AlgEqLine.Valid, hr] at hvl
            rw [hvl.1, hvl.2]
        | symm i =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, h1, h2⟩ := hvl
            rw [h1, h2]
            exact (hprev _ (List.getElem_mem hi)).symm
        | trans i j =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, hj, hmid, h1, h2⟩ := hvl
            rw [h1, h2]
            exact (hprev _ (List.getElem_mem hi)).trans
              ((congrArg (fun f => f.evalHom ι x) hmid).trans (hprev _ (List.getElem_mem hj)))
        | congrAdd i j =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, hj, h1, h2⟩ := hvl
            rw [h1, h2]
            dsimp only [AlgFormula.evalHom]
            rw [hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj)]
        | congrMul i j =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, hj, h1, h2⟩ := hvl
            rw [h1, h2]
            dsimp only [AlgFormula.evalHom]
            rw [hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj)]
        | congrNeg i =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, h1, h2⟩ := hvl
            rw [h1, h2]
            dsimp only [AlgFormula.evalHom]
            rw [hprev _ (List.getElem_mem hi)]
        | axiomEq idx =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hidx, h1, h2⟩ := hvl
            rw [h1, h2, AlgFormula.evalHom, map_zero]
            exact hax _ (List.getElem_mem hidx)
        | boolEq v =>
            simp only [AlgEqLine.Valid, hr] at hvl
            rw [hvl.1, hvl.2]
            exact hbool v
        | idealAdd i j =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, hj, hz1, hz2, h1, h2⟩ := hvl
            have hi_eq := hprev _ (List.getElem_mem hi)
            have hj_eq := hprev _ (List.getElem_mem hj)
            rw [hz1, AlgFormula.evalHom, map_zero] at hi_eq
            rw [hz2, AlgFormula.evalHom, map_zero] at hj_eq
            rw [h1, h2]
            simp [AlgFormula.evalHom, hi_eq, hj_eq]
        | idealMul h i =>
            simp only [AlgEqLine.Valid, hr] at hvl
            obtain ⟨hi, hz, h1, h2⟩ := hvl
            have hi_eq := hprev _ (List.getElem_mem hi)
            rw [hz, AlgFormula.evalHom, map_zero] at hi_eq
            rw [h1, h2]
            simp [AlgFormula.evalHom, hi_eq]
      rcases List.mem_cons.mp hl' with rfl | hmem
      · exact hl_eq
      · refine algFregeValid_sound_aux ι axioms x hbool hax ls (prev ++ [(l.lhs, l.rhs)]) ?_ hvs l' hmem
        intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hprev p hp1
        · obtain rfl := List.mem_singleton.mp hp2
          exact hl_eq

/-- **Ring Soundness of `AlgFrege` (`algFrege_ring_sound`):**
No Boolean assignment in any nontrivial `R`-algebra `S` can simultaneously vanish on all `axioms`
when an `AlgFregeProof R axioms` exists. -/
theorem algFrege_ring_sound {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (ι : R →+* S) {n : Nat} {axioms : List (AlgFormula R n)}
    (π : AlgFregeProof R axioms) (x : Fin n → S)
    (hbool : ∀ v : Fin n, x v * x v = x v)
    (hax : ∀ f ∈ axioms, f.evalHom ι x = 0) : False := by
  have hlast := algFregeValid_sound_aux ι axioms x hbool hax π.lines []
    (fun _ h => False.elim (List.not_mem_nil h)) π.valid (π.lines.getLast π.nonempty)
    (List.getLast_mem π.nonempty)
  obtain ⟨hl, hr⟩ := π.derives_one_eq_zero
  rw [hl, hr, AlgFormula.evalHom, AlgFormula.evalHom, map_one, map_zero] at hlast
  exact one_ne_zero hlast

/-- **Unconditional CNF Soundness of `AlgFrege` (`algFrege_cnf_sound`):**
Any `AlgFregeProof R (cnfToAlgAxioms R cnf)` over `[CommRing R] [Nontrivial R]` certifies
`cnf.Unsatisfiable`. -/
theorem algFrege_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : AlgFregeProof R (cnfToAlgAxioms R cnf)) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      refine algFrege_ring_sound (RingHom.id R) π (boolAssignToRing R a) (fun v => ?_) (fun f hf => ?_)
      · dsimp only [boolAssignToRing]
        cases a v <;> simp
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
        have hce : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp ha c hc
        rw [clauseToAlgFormula_evalHom_bool R (RingHom.id R) c a, hce]
        rfl

/-- `AlgFrege_R` packaged as a standard `CNFProofSystem` over any nontrivial commutative ring `R`. -/
def algFregeCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof := fun cnf => AlgFregeProof R (cnfToAlgAxioms R cnf)
  size := fun π => π.size
  sound := fun π => algFrege_cnf_sound π

/-! ## Section 3: Incremental Builder and Reusable Equational Combinators -/

/-- Incremental builder accumulating valid `AlgEqLine`s for `axioms`. -/
structure AlgFregeBuilder (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgFormula R n)) : Type where
  lines : List (AlgEqLine R n)
  valid : AlgFregeValid axioms [] lines

/-- Empty `AlgFregeBuilder`. -/
def AlgFregeBuilder.empty (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgFormula R n)) :
    AlgFregeBuilder R axioms :=
  ⟨[], trivial⟩

/-- Total syntactic size accumulated so far in an `AlgFregeBuilder`. -/
def AlgFregeBuilder.size {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : Nat :=
  (b.lines.map AlgEqLine.size).sum

/-- Line-prefix relation between two builders. -/
def AlgFregeBuilder.IsPrefix {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b₁ b₂ : AlgFregeBuilder R axioms) : Prop :=
  ∃ tail, b₂.lines = b₁.lines ++ tail

/-- Reflexivity of `AlgFregeBuilder.IsPrefix`. -/
theorem AlgFregeBuilder.IsPrefix.refl {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms) : b.IsPrefix b :=
  ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `AlgFregeBuilder.IsPrefix`. -/
theorem AlgFregeBuilder.IsPrefix.trans {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} {b₁ b₂ b₃ : AlgFregeBuilder R axioms}
    (h12 : b₁.IsPrefix b₂) (h23 : b₂.IsPrefix b₃) : b₁.IsPrefix b₃ := by
  obtain ⟨t1, h1⟩ := h12
  obtain ⟨t2, h2⟩ := h23
  exact ⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩

/-- Certificate that builder `b` derives `f = g` at line index `i`. -/
def AlgFregeBuilder.HasEq {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (i : Nat) (f g : AlgFormula R n) : Prop :=
  ∃ hi : i < b.lines.length, (b.lines[i]'hi).lhs = f ∧ (b.lines[i]'hi).rhs = g

/-- Monotonicity of `HasEq` along `IsPrefix`. -/
theorem AlgFregeBuilder.HasEq.mono {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} {b₁ b₂ : AlgFregeBuilder R axioms}
    (hp : b₁.IsPrefix b₂) {i : Nat} {f g : AlgFormula R n}
    (h : b₁.HasEq i f g) : b₂.HasEq i f g := by
  obtain ⟨tail, htail⟩ := hp
  obtain ⟨hi, hl, hr⟩ := h
  have hi2 : i < b₂.lines.length := by rw [htail, List.length_append]; omega
  refine ⟨hi2, ?_, ?_⟩
  · have he : b₂.lines[i]'hi2 = b₁.lines[i]'hi := by simp only [htail, List.getElem_append_left hi]
    rw [he, hl]
  · have he : b₂.lines[i]'hi2 = b₁.lines[i]'hi := by simp only [htail, List.getElem_append_left hi]
    rw [he, hr]

/-- Result wrapper for an incremental derivation step proving `f = g` within `bound` additional
symbols. -/
structure AFRes {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b₀ : AlgFregeBuilder R axioms) (f g : AlgFormula R n) (bound : Nat) : Type where
  b : AlgFregeBuilder R axioms
  idx : Nat
  pref : b₀.IsPrefix b
  size_le : b.size ≤ b₀.size + bound
  hasEq : b.HasEq idx f g

/-- Relax the symbol budget of an `AFRes`. -/
def AFRes.weaken {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f g : AlgFormula R n} {B₁ B₂ : Nat}
    (r : AFRes b₀ f g B₁) (hle : B₁ ≤ B₂) : AFRes b₀ f g B₂ :=
  ⟨r.b, r.idx, r.pref, Nat.le_trans r.size_le (Nat.add_le_add_left hle _), r.hasEq⟩

/-- Extract a complete `AlgFregeProof` from an `AFRes` deriving `1 = 0`. -/
def AFRes.toProof {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {B : Nat}
    (r : AFRes b₀ (.const 1) (.const 0) B) (hlast : r.idx = r.b.lines.length - 1) :
    AlgFregeProof R axioms :=
  have hne : r.b.lines ≠ [] := by
    intro h
    obtain ⟨hi, _, _⟩ := r.hasEq
    rw [h, List.length_nil] at hi
    omega
  { lines := r.b.lines
    valid := r.b.valid
    nonempty := hne
    derives_one_eq_zero := by
      obtain ⟨hi, hl, hr⟩ := r.hasEq
      have hidx : r.b.lines.getLast hne = r.b.lines[r.idx]'hi := by
        rw [List.getLast_eq_getElem]; congr 1; exact hlast.symm
      rw [hidx]
      exact ⟨hl, hr⟩ }

/-- Push a single validated `AlgEqLine` onto an `AlgFregeBuilder`. -/
def afPushLine {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (l : AlgEqLine R n)
    (hl : l.Valid axioms (b.lines.map fun x => (x.lhs, x.rhs))) :
    AFRes b l.lhs l.rhs l.size :=
  let b' : AlgFregeBuilder R axioms :=
    { lines := b.lines ++ [l]
      valid := algFregeValid_append axioms [] b.lines [l] b.valid (by simpa using ⟨hl, trivial⟩) }
  { b := b'
    idx := b.lines.length
    pref := ⟨[l], rfl⟩
    size_le := by
      dsimp only [b', AlgFregeBuilder.size]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    hasEq := by
      have hi : b.lines.length < b'.lines.length := by
        dsimp only [b']; rw [List.length_append, List.length_singleton]; omega
      exact ⟨hi, by simp [b'], by simp [b']⟩ }

/-- Push any `AlgRingAx`. -/
def afRing {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (ax : AlgRingAx R n) :
    AFRes b ax.lhs ax.rhs (ax.lhs.size + ax.rhs.size + 1) :=
  afPushLine b { rule := .ringAx ax, lhs := ax.lhs, rhs := ax.rhs } ⟨rfl, rfl⟩

/-- Push `(f + g) + h = f + (g + h)`. -/
def afAddAssoc {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g h : AlgFormula R n) :
    AFRes b ((f.add g).add h) (f.add (g.add h)) (2 * (f.size + g.size + h.size) + 7) :=
  (afRing b (.addAssoc f g h)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `f + g = g + f`. -/
def afAddComm {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g : AlgFormula R n) :
    AFRes b (f.add g) (g.add f) (2 * (f.size + g.size) + 3) :=
  (afRing b (.addComm f g)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `0 + f = f`. -/
def afZeroAdd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b ((AlgFormula.const 0).add f) f (2 * f.size + 3) :=
  (afRing b (.zeroAdd f)).weaken (by simp only [AlgRingAx.rhs, AlgFormula.size]; omega)

/-- Push `f + (-f) = 0`. -/
def afAddNeg {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b (f.add f.neg) (.const 0) (2 * f.size + 4) :=
  (afRing b (.addNeg f)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `(f * g) * h = f * (g * h)`. -/
def afMulAssoc {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g h : AlgFormula R n) :
    AFRes b ((f.mul g).mul h) (f.mul (g.mul h)) (2 * (f.size + g.size + h.size) + 7) :=
  (afRing b (.mulAssoc f g h)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `f * g = g * f`. -/
def afMulComm {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g : AlgFormula R n) :
    AFRes b (f.mul g) (g.mul f) (2 * (f.size + g.size) + 3) :=
  (afRing b (.mulComm f g)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `1 * f = f`. -/
def afOneMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b ((AlgFormula.const 1).mul f) f (2 * f.size + 3) :=
  (afRing b (.oneMul f)).weaken (by simp only [AlgRingAx.rhs, AlgFormula.size]; omega)

/-- Push `f * (g + h) = f * g + f * h`. -/
def afLeftDistrib {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g h : AlgFormula R n) :
    AFRes b (f.mul (g.add h)) ((f.mul g).add (f.mul h)) (3 * f.size + 2 * (g.size + h.size) + 6) :=
  (afRing b (.leftDistrib f g h)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `const a + const b = const (a + b)`. -/
def afConstAdd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a c : R) :
    AFRes b ((AlgFormula.const a).add (.const c)) (.const (a + c)) 5 :=
  (afRing b (.constAdd a c)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `const a * const b = const (a * b)`. -/
def afConstMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a c : R) :
    AFRes b ((AlgFormula.const a).mul (.const c)) (.const (a * c)) 5 :=
  (afRing b (.constMul a c)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push `-(const a) = const (-a)`. -/
def afConstNeg {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a : R) :
    AFRes b (AlgFormula.const a).neg (.const (-a)) 4 :=
  (afRing b (.constNeg a)).weaken (by simp only [AlgFormula.size]; omega)

/-- Push reflexivity `f = f`. -/
def afRefl {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b f f (2 * f.size + 1) :=
  (afPushLine b { rule := .refl f, lhs := f, rhs := f } ⟨rfl, rfl⟩).weaken
    (by simp [AlgEqLine.size]; omega)

/-- Push symmetry `g = f` from `f = g`. -/
def afSymm {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f g : AlgFormula R n}
    (h : b.HasEq i f g) : AFRes b g f (g.size + f.size + 1) :=
  afPushLine b { rule := .symm i, lhs := g, rhs := f }
    (by obtain ⟨hi, hl, hr⟩ := h; exact ⟨by simpa using hi, by simp [hr], by simp [hl]⟩)

/-- Push transitivity `f = h` from `f = g` and `g = h`. -/
def afTrans {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i j : Nat} {f g h : AlgFormula R n}
    (h1 : b.HasEq i f g) (h2 : b.HasEq j g h) : AFRes b f h (f.size + h.size + 1) :=
  afPushLine b { rule := .trans i j, lhs := f, rhs := h }
    (by
      obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
      exact ⟨by simpa using hi, by simpa using hj, by simp [hr1, hl2], by simp [hl1], by simp [hr2]⟩)

/-- Push addition congruence `f₁ + f₂ = g₁ + g₂`. -/
def afCongrAdd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i j : Nat} {f1 g1 f2 g2 : AlgFormula R n}
    (h1 : b.HasEq i f1 g1) (h2 : b.HasEq j f2 g2) :
    AFRes b (f1.add f2) (g1.add g2) (f1.size + f2.size + g1.size + g2.size + 3) :=
  (afPushLine b { rule := .congrAdd i j, lhs := f1.add f2, rhs := g1.add g2 }
    (by
      obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
      exact ⟨by simpa using hi, by simpa using hj, by simp [hl1, hl2], by simp [hr1, hr2]⟩)).weaken
    (by simp [AlgEqLine.size, AlgFormula.size]; omega)

/-- Push multiplication congruence `f₁ * f₂ = g₁ * g₂`. -/
def afCongrMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i j : Nat} {f1 g1 f2 g2 : AlgFormula R n}
    (h1 : b.HasEq i f1 g1) (h2 : b.HasEq j f2 g2) :
    AFRes b (f1.mul f2) (g1.mul g2) (f1.size + f2.size + g1.size + g2.size + 3) :=
  (afPushLine b { rule := .congrMul i j, lhs := f1.mul f2, rhs := g1.mul g2 }
    (by
      obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
      exact ⟨by simpa using hi, by simpa using hj, by simp [hl1, hl2], by simp [hr1, hr2]⟩)).weaken
    (by simp [AlgEqLine.size, AlgFormula.size]; omega)

/-- Push negation congruence `-f = -g`. -/
def afCongrNeg {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f g : AlgFormula R n}
    (h : b.HasEq i f g) : AFRes b f.neg g.neg (f.size + g.size + 3) :=
  (afPushLine b { rule := .congrNeg i, lhs := f.neg, rhs := g.neg }
    (by obtain ⟨hi, hl, hr⟩ := h; exact ⟨by simpa using hi, by simp [hl], by simp [hr]⟩)).weaken
    (by simp [AlgEqLine.size, AlgFormula.size]; omega)

/-- Push axiom `axioms[idx] = 0`. -/
def afAxiom {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (idx : Nat) (hidx : idx < axioms.length) :
    AFRes b (axioms[idx]'hidx) (.const 0) ((axioms[idx]'hidx).size + 2) :=
  (afPushLine b { rule := .axiomEq idx, lhs := axioms[idx]'hidx, rhs := .const 0 }
    ⟨hidx, rfl, rfl⟩).weaken (by simp [AlgEqLine.size, AlgFormula.size])

/-- Push Boolean axiom `x_v * x_v = x_v`. -/
def afBool {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (v : Fin n) :
    AFRes b ((AlgFormula.var v).mul (.var v)) (.var v) 5 :=
  (afPushLine b { rule := .boolEq v, lhs := (AlgFormula.var v).mul (.var v), rhs := .var v }
    ⟨rfl, rfl⟩).weaken (by simp [AlgEqLine.size, AlgFormula.size])

/-- Push ideal addition `f + g = 0` from `f = 0` and `g = 0`. -/
def afIdealAdd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i j : Nat} {f g : AlgFormula R n}
    (h1 : b.HasEq i f (.const 0)) (h2 : b.HasEq j g (.const 0)) :
    AFRes b (f.add g) (.const 0) (f.size + g.size + 3) :=
  (afPushLine b { rule := .idealAdd i j, lhs := f.add g, rhs := .const 0 }
    (by
      obtain ⟨hi, hl1, hr1⟩ := h1; obtain ⟨hj, hl2, hr2⟩ := h2
      exact ⟨by simpa using hi, by simpa using hj, by simp [hr1], by simp [hr2],
        by simp [hl1, hl2], rfl⟩)).weaken (by simp [AlgEqLine.size, AlgFormula.size])

/-- Push ideal multiplication `h * f = 0` from `f = 0`. -/
def afIdealMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (h : AlgFormula R n) {i : Nat} {f : AlgFormula R n}
    (hf : b.HasEq i f (.const 0)) :
    AFRes b (h.mul f) (.const 0) (h.size + f.size + 3) :=
  (afPushLine b { rule := .idealMul h i, lhs := h.mul f, rhs := .const 0 }
    (by
      obtain ⟨hi, hl, hr⟩ := hf
      exact ⟨by simpa using hi, by simp [hr], by simp [hl], rfl⟩)).weaken
    (by simp [AlgEqLine.size, AlgFormula.size])

/-- Wrap a pre-existing `HasEq` as an `AFRes` at `0` cost. -/
def afUseEq {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f g : AlgFormula R n}
    (h : b.HasEq i f g) : AFRes b f g 0 :=
  ⟨b, i, AlgFregeBuilder.IsPrefix.refl b, Nat.le_refl _, h⟩

/-- Prefix-aware sequential composition of `AFRes` steps via transitivity. -/
def AFRes.thenTransP {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f g h : AlgFormula R n} {B₁ B₂ : Nat}
    (r1 : AFRes b₀ f g B₁) (k : ∀ b : AlgFregeBuilder R axioms, b₀.IsPrefix b → AFRes b g h B₂) :
    AFRes b₀ f h (B₁ + B₂ + f.size + h.size + 1) :=
  let r2 := k r1.b r1.pref
  let r3 := afTrans r2.b (r1.hasEq.mono r2.pref) r2.hasEq
  { b := r3.b
    idx := r3.idx
    pref := r1.pref.trans (r2.pref.trans r3.pref)
    size_le := by have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le; omega
    hasEq := r3.hasEq }

/-- Prefix-aware addition congruence on `AFRes`. -/
def afCongrAddP {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f1 g1 f2 g2 : AlgFormula R n} {B₁ B₂ : Nat}
    (r1 : AFRes b₀ f1 g1 B₁)
    (k2 : ∀ b : AlgFregeBuilder R axioms, b₀.IsPrefix b → AFRes b f2 g2 B₂) :
    AFRes b₀ (f1.add f2) (g1.add g2) (B₁ + B₂ + f1.size + f2.size + g1.size + g2.size + 3) :=
  let r2 := k2 r1.b r1.pref
  let r3 := afCongrAdd r2.b (r1.hasEq.mono r2.pref) r2.hasEq
  { b := r3.b
    idx := r3.idx
    pref := r1.pref.trans (r2.pref.trans r3.pref)
    size_le := by have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le; omega
    hasEq := r3.hasEq }

/-- Prefix-aware multiplication congruence on `AFRes`. -/
def afCongrMulP {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f1 g1 f2 g2 : AlgFormula R n} {B₁ B₂ : Nat}
    (r1 : AFRes b₀ f1 g1 B₁)
    (k2 : ∀ b : AlgFregeBuilder R axioms, b₀.IsPrefix b → AFRes b f2 g2 B₂) :
    AFRes b₀ (f1.mul f2) (g1.mul g2) (B₁ + B₂ + f1.size + f2.size + g1.size + g2.size + 3) :=
  let r2 := k2 r1.b r1.pref
  let r3 := afCongrMul r2.b (r1.hasEq.mono r2.pref) r2.hasEq
  { b := r3.b
    idx := r3.idx
    pref := r1.pref.trans (r2.pref.trans r3.pref)
    size_le := by have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le; omega
    hasEq := r3.hasEq }

/-- Push negation congruence on `AFRes`. -/
def afCongrNegM {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f g : AlgFormula R n} {B : Nat}
    (r : AFRes b₀ f g B) : AFRes b₀ f.neg g.neg (B + f.size + g.size + 3) :=
  let r2 := afCongrNeg r.b r.hasEq
  { b := r2.b, idx := r2.idx, pref := r.pref.trans r2.pref,
    size_le := by have s1 := r.size_le; have s2 := r2.size_le; omega,
    hasEq := r2.hasEq }

/-- Push symmetry on `AFRes`. -/
def afSymmM {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f g : AlgFormula R n} {B : Nat}
    (r : AFRes b₀ f g B) : AFRes b₀ g f (B + g.size + f.size + 1) :=
  let r2 := afSymm r.b r.hasEq
  { b := r2.b, idx := r2.idx, pref := r.pref.trans r2.pref,
    size_le := by have s1 := r.size_le; have s2 := r2.size_le; omega,
    hasEq := r2.hasEq }

/-- Derive `f + 0 = f` in linear size. -/
def afAddZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b (f.add (.const 0)) f (12 * f.size + 16) :=
  ((afAddComm b f (.const 0)).thenTransP fun b1 _ => afZeroAdd b1 f).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Derive `f * 1 = f` in linear size. -/
def afMulOne {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b (f.mul (.const 1)) f (12 * f.size + 16) :=
  ((afMulComm b f (.const 1)).thenTransP fun b1 _ => afOneMul b1 f).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Derive `(-f) + f = 0` in linear size. -/
def afNegAddSelf {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b (f.neg.add f) (.const 0) (12 * f.size + 16) :=
  ((afAddComm b f.neg f).thenTransP fun b1 _ => afAddNeg b1 f).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Derive `(f + g) * h = f * h + g * h` in linear size. -/
def afRightDistrib {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g h : AlgFormula R n) :
    AFRes b ((f.add g).mul h) ((f.mul h).add (g.mul h)) (25 * (f.size + g.size + h.size) + 40) :=
  ((afMulComm b (f.add g) h).thenTransP
    (fun b1 _ => afLeftDistrib b1 h f g)).thenTransP
    (fun b2 _ => afCongrAddP (afMulComm b2 h f) (fun b3 _ => afMulComm b3 h g))
    |>.weaken (by simp only [AlgFormula.size]; omega)

/-- Cancellation helper: from `x + z = y + z`, derive `x = y`. -/
def afAddRightCancel {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {x y z : AlgFormula R n}
    (h : b.HasEq i (x.add z) (y.add z)) :
    AFRes b x y (100 * (x.size + y.size + z.size) + 200) :=
  let r1 := afSymmM (afAddZero b x)
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 x) (fun b2 _ => afSymmM (afAddNeg b2 z))
  let r3 := r2.thenTransP fun b1 _ => afSymmM (afAddAssoc b1 x z z.neg)
  let r4 := r3.thenTransP fun b1 hp1 =>
    afCongrAddP (afUseEq b1 (h.mono hp1)) (fun b2 _ => afRefl b2 z.neg)
  let r5 := r4.thenTransP fun b1 _ => afAddAssoc b1 y z z.neg
  let r6 := r5.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 y) (fun b2 _ => afAddNeg b2 z)
  let r7 := r6.thenTransP fun b1 _ => afAddZero b1 y
  r7.weaken (by simp only [AlgFormula.size]; omega)

/-- Monadic bind on `AFRes`, threading prefix monotonicity and line bounds cleanly. -/
def AFRes.chain {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b₀ : AlgFregeBuilder R axioms} {f₁ g₁ f₂ g₂ : AlgFormula R n} {B₁ B₂ : Nat}
    (r : AFRes b₀ f₁ g₁ B₁)
    (k : ∀ (b1 : AlgFregeBuilder R axioms), b₀.IsPrefix b1 → ∀ i : Nat, b1.HasEq i f₁ g₁ → AFRes b1 f₂ g₂ B₂) :
    AFRes b₀ f₂ g₂ (B₁ + B₂) :=
  let r2 := k r.b r.pref r.idx r.hasEq
  { b := r2.b
    idx := r2.idx
    pref := r.pref.trans r2.pref
    size_le := Nat.le_trans r2.size_le (by have := r.size_le; omega)
    hasEq := r2.hasEq }

/-- Derive `0 * f = 0` in linear size. -/
def afZeroMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b ((AlgFormula.const 0).mul f) (.const 0) (300 * f.size + 1000) :=
  let r0 := afConstAdd b (0 : R) (0 : R)
  let r0' : AFRes b ((AlgFormula.const (0 : R)).add (.const 0)) (.const 0) 5 :=
    { b := r0.b, idx := r0.idx, pref := r0.pref, size_le := r0.size_le,
      hasEq := by obtain ⟨hi, hl, hr⟩ := r0.hasEq; exact ⟨hi, hl, by simpa [add_zero] using hr⟩ }
  let rB := (afCongrMulP (afSymmM r0') (fun b1 _ => afRefl b1 f)).thenTransP
    fun b1 _ => afRightDistrib b1 (.const 0) (.const 0) f
  (rB.chain fun b1 _ _ hB =>
    ((afZeroAdd b1 ((AlgFormula.const 0).mul f)).thenTransP fun b2 hp2 =>
      afUseEq b2 (hB.mono hp2)).chain fun b2 _ _ hC =>
      afSymmM (afAddRightCancel b2 hC)).weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `f * 0 = 0` in linear size. -/
def afMulZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b (f.mul (.const 0)) (.const 0) (320 * f.size + 1050) :=
  ((afMulComm b f (.const 0)).thenTransP fun b1 _ => afZeroMul b1 f).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Derive `f * g = 0` from `f = 0` in linear size. -/
def afIdealMulRight {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f : AlgFormula R n}
    (hf : b.HasEq i f (.const 0)) (g : AlgFormula R n) :
    AFRes b (f.mul g) (.const 0) (12 * (f.size + g.size) + 20) :=
  ((afMulComm b f g).thenTransP fun b1 hp1 => afIdealMul b1 g (hf.mono hp1)).weaken
    (by simp only [AlgFormula.size]; omega)

/-- Derive `f - g = 0` from `f = g`. -/
def afSubEqZeroOfEq {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f g : AlgFormula R n}
    (h : b.HasEq i f g) : AFRes b (f.sub g) (.const 0) (14 * (f.size + g.size) + 20) :=
  ((afCongrAddP (afUseEq b h) (fun b1 _ => afRefl b1 g.neg)).thenTransP
    fun b2 _ => afAddNeg b2 g).weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `f = g` from `f - g = 0`. -/
def afEqOfSubEqZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f g : AlgFormula R n}
    (h : b.HasEq i (f.sub g) (.const 0)) :
    AFRes b f g (80 * (f.size + g.size) + 150) :=
  let r1 := afSymmM (afAddZero b f)
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 f) (fun b2 _ => afSymmM (afNegAddSelf b2 g))
  let r3 := r2.thenTransP fun b1 _ => afSymmM (afAddAssoc b1 f g.neg g)
  let r4 := r3.thenTransP fun b1 hp1 =>
    afCongrAddP (afUseEq b1 (h.mono hp1)) (fun b2 _ => afRefl b2 g)
  let r5 := r4.thenTransP fun b1 _ => afZeroAdd b1 g
  r5.weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `-(-f) = f` in linear size. -/
def afNegNeg {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b f.neg.neg f (400 * f.size + 700) :=
  (((afNegAddSelf b f.neg).thenTransP fun b1 _ => afSymmM (afAddNeg b1 f)).chain
    fun b2 _ _ h => afAddRightCancel b2 h).weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `(-f) * g = -(f * g)` in linear size. -/
def afNegMulLeft {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g : AlgFormula R n) :
    AFRes b (f.neg.mul g) (f.mul g).neg (900 * (f.size + g.size) + 2200) :=
  (((((afSymmM (afRightDistrib b f.neg f g)).thenTransP fun b1 _ =>
    afCongrMulP (afNegAddSelf b1 f) (fun b2 _ => afRefl b2 g)).thenTransP
      fun b1 _ => afZeroMul b1 g).thenTransP fun b1 _ =>
      afSymmM (afNegAddSelf b1 (f.mul g))).chain fun b2 _ _ h =>
    afAddRightCancel b2 h).weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `f * (-g) = -(f * g)` in linear size. -/
def afNegMulRight {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g : AlgFormula R n) :
    AFRes b (f.mul g.neg) (f.mul g).neg (950 * (f.size + g.size) + 2300) :=
  ((afMulComm b f g.neg).thenTransP (fun b1 _ => afNegMulLeft b1 g f)).thenTransP
    (fun b2 _ => afCongrNegM (afMulComm b2 g f)) |>.weaken
    (by simp only [AlgFormula.size]; omega)

private def afNegAddSumZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g : AlgFormula R n) :
    AFRes b ((f.neg.add g.neg).add (f.add g)) (.const 0) (200 * (f.size + g.size) + 350) :=
  let r1 := afAddAssoc b f.neg g.neg (f.add g)
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 f.neg) (fun b2 _ => afSymmM (afAddAssoc b2 g.neg f g))
  let r3 := r2.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 f.neg) (fun b2 _ =>
      afCongrAddP (afAddComm b2 g.neg f) (fun b3 _ => afRefl b3 g))
  let r4 := r3.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 f.neg) (fun b2 _ => afAddAssoc b2 f g.neg g)
  let r5 := r4.thenTransP fun b1 _ => afSymmM (afAddAssoc b1 f.neg f (g.neg.add g))
  let r6 := r5.thenTransP fun b1 _ => afCongrAddP (afNegAddSelf b1 f) (fun b2 _ => afNegAddSelf b2 g)
  let r7 := r6.thenTransP fun b1 _ => afAddZero b1 (.const 0)
  r7.weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `-(f + g) = (-f) + (-g)` in linear size. -/
def afNegAdd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f g : AlgFormula R n) :
    AFRes b (f.add g).neg (f.neg.add g.neg) (600 * (f.size + g.size) + 1200) :=
  (((afNegAddSelf b (f.add g)).thenTransP fun b1 _ => afSymmM (afNegAddSumZero b1 f g)).chain
    fun b2 _ _ h => afAddRightCancel b2 h).weaken (by simp only [AlgFormula.size]; omega)

/-- Derive `1 - (1 - f) = f` in linear size. -/
def afOneSubOneSub {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (f : AlgFormula R n) :
    AFRes b f.oneSub.oneSub f (1400 * f.size + 3600) :=
  let r1 := afCongrAddP (afRefl b (.const 1)) (fun b1 _ => afNegAdd b1 (.const 1) f.neg)
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 (.const 1))
      (fun b2 _ => afCongrAddP (afRefl b2 (AlgFormula.const 1).neg) (fun b3 _ => afNegNeg b3 f))
  let r3 := r2.thenTransP fun b1 _ => afSymmM (afAddAssoc b1 (.const 1) (AlgFormula.const 1).neg f)
  let r4 := r3.thenTransP fun b1 _ =>
    afCongrAddP (afAddNeg b1 (.const 1)) (fun b2 _ => afRefl b2 f)
  let r5 := r4.thenTransP fun b1 _ => afZeroAdd b1 f
  r5.weaken (by simp only [AlgFormula.size]; omega)

/-- Derive subtraction congruence `f1 - f2 = g1 - g2`. -/
def afCongrSub {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i j : Nat} {f1 g1 f2 g2 : AlgFormula R n}
    (h1 : b.HasEq i f1 g1) (h2 : b.HasEq j f2 g2) :
    AFRes b (f1.sub f2) (g1.sub g2) (f1.size + g1.size + 3 * (f2.size + g2.size) + 12) :=
  let r1 := afCongrNeg b h2
  let r2 := afCongrAdd r1.b (h1.mono r1.pref) r1.hasEq
  { b := r2.b, idx := r2.idx, pref := r1.pref.trans r2.pref,
    size_le := by have s1 := r1.size_le; have s2 := r2.size_le; simp [AlgFormula.size] at s1 s2; omega,
    hasEq := r2.hasEq }

/-- From `K * K = K`, derive `K * (1 - K) = 0`. -/
def afIdemMulOneSub {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {K : AlgFormula R n}
    (hK : b.HasEq i (K.mul K) K) :
    AFRes b (K.mul K.oneSub) (.const 0) (2000 * K.size + 2600) :=
  let r1 := afLeftDistrib b K (.const 1) K.neg
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrAddP (afMulOne b1 K) (fun b2 _ => afNegMulRight b2 K K)
  let r3 := r2.thenTransP fun b1 hp1 =>
    afCongrAddP (afRefl b1 K) (fun b2 hp2 => afCongrNegM (afUseEq b2 (hK.mono (hp1.trans hp2))))
  let r4 := r3.thenTransP fun b1 _ => afAddNeg b1 K
  r4.weaken (by simp only [AlgFormula.size]; omega)

/-- From `K * K = K`, derive `(1 - K) * (1 - K) = 1 - K`. -/
def afIdemOneSub {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {K : AlgFormula R n}
    (hK : b.HasEq i (K.mul K) K) :
    AFRes b (K.oneSub.mul K.oneSub) K.oneSub (4200 * K.size + 8200) :=
  let r1 := afRightDistrib b (.const 1) K.neg K.oneSub
  let r2 := r1.thenTransP fun b1 hp1 =>
    afCongrAddP (afOneMul b1 K.oneSub)
      (fun b2 hp2 =>
        (afNegMulLeft b2 K K.oneSub).thenTransP fun b3 hp3 =>
          (afCongrNegM (afIdemMulOneSub b3 (hK.mono (hp1.trans (hp2.trans hp3))))).thenTransP
            fun b4 _ =>
              let r0 := afConstNeg b4 (0 : R)
              { b := r0.b, idx := r0.idx, pref := r0.pref, size_le := r0.size_le,
                hasEq := by
                  obtain ⟨hi, hl, hr⟩ := r0.hasEq
                  exact ⟨hi, hl, by simpa [neg_zero] using hr⟩ })
  let r3 := r2.thenTransP fun b1 _ => afAddZero b1 K.oneSub
  r3.weaken (by simp only [AlgFormula.size]; omega)

/-- **Idempotent Homomorphism Multiplication (`afIdemMulHom`):**
From `K * K = K`, derive `K * (f * g) = (K * f) * (K * g)` in `O(|K| + |f| + |g|)` symbols. -/
def afIdemMulHom {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {K : AlgFormula R n}
    (hK : b.HasEq i (K.mul K) K) (f g : AlgFormula R n) :
    AFRes b (K.mul (f.mul g)) ((K.mul f).mul (K.mul g)) (120 * (K.size + f.size + g.size) + 120) :=
  let r1 := afCongrMulP (afSymmM (afUseEq b hK)) (fun b1 _ => afRefl b1 (f.mul g))
  let r2 := r1.thenTransP fun b1 _ => afMulAssoc b1 K K (f.mul g)
  let r3 := r2.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 K) (fun b2 _ => afSymmM (afMulAssoc b2 K f g))
  let r4 := r3.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 K) (fun b2 _ => afMulComm b2 (K.mul f) g)
  let r5 := r4.thenTransP fun b1 _ => afSymmM (afMulAssoc b1 K g (K.mul f))
  let r6 := r5.thenTransP fun b1 _ => afMulComm b1 (K.mul g) (K.mul f)
  r6.weaken (by simp only [AlgFormula.size]; omega)

/-- From `A * A = A` and `B * B = B`, derive `(A * B) * (A * B) = A * B`. -/
def afIdemMulPair {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i j : Nat} {A B : AlgFormula R n}
    (hA : b.HasEq i (A.mul A) A) (hB : b.HasEq j (B.mul B) B) :
    AFRes b ((A.mul B).mul (A.mul B)) (A.mul B) (100 * (A.size + B.size) + 120) :=
  let r1 := afMulAssoc b A B (A.mul B)
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 A) (fun b2 _ => afMulComm b2 B (A.mul B))
  let r3 := r2.thenTransP fun b1 _ =>
    afCongrMulP (afRefl b1 A) (fun b2 _ => afMulAssoc b2 A B B)
  let r4 := r3.thenTransP fun b1 hp1 =>
    afCongrMulP (afRefl b1 A) (fun b2 hp2 =>
      afCongrMulP (afRefl b2 A) (fun b3 hp3 => afUseEq b3 (hB.mono (hp1.trans (hp2.trans hp3)))))
  let r5 := r4.thenTransP fun b1 _ => afSymmM (afMulAssoc b1 A A B)
  let r6 := r5.thenTransP fun b1 hp1 =>
    afCongrMulP (afUseEq b1 (hA.mono hp1)) (fun b2 _ => afRefl b2 B)
  r6.weaken (by simp only [AlgFormula.size]; omega)

/-- Three-variable formula template used to discharge all Boolean identities and `FregeAxiom`s in
constant overhead. -/
inductive Term3 (R : Type) : Type where
  | const (c : R)
  | var (j : Fin 3)
  | add (f g : Term3 R)
  | mul (f g : Term3 R)
  | neg (f : Term3 R)

/-- AST size of a `Term3`. -/
def Term3.size {R : Type} : Term3 R → Nat
  | .const _ => 1
  | .var _ => 1
  | .add f g => f.size + g.size + 1
  | .mul f g => f.size + g.size + 1
  | .neg f => f.size + 1

/-- Minimum size of every `Term3` is `1`. -/
theorem Term3.one_le_size {R : Type} (t : Term3 R) : 1 ≤ t.size := by
  cases t <;> simp [Term3.size]

/-- Instantiate a `Term3` with three `AlgFormula`s. -/
def Term3.subst {R : Type} {n : Nat} (xs : Fin 3 → AlgFormula R n) : Term3 R → AlgFormula R n
  | .const c => .const c
  | .var j => xs j
  | .add f g => (Term3.subst xs f).add (Term3.subst xs g)
  | .mul f g => (Term3.subst xs f).mul (Term3.subst xs g)
  | .neg f => (Term3.subst xs f).neg

/-- Evaluate a `Term3` at three Booleans (`0`/`1` in `R`). -/
def Term3.evalBool {R : Type} [CommRing R] (bits : Fin 3 → Bool) : Term3 R → R
  | .const c => c
  | .var j => if bits j then 1 else 0
  | .add f g => f.evalBool bits + g.evalBool bits
  | .mul f g => f.evalBool bits * g.evalBool bits
  | .neg f => -(f.evalBool bits)

/-- Size bound for `(t.subst xs).size`. -/
theorem Term3.subst_size_le {R : Type} {n : Nat} (xs : Fin 3 → AlgFormula R n) (t : Term3 R) :
    (t.subst xs).size ≤ t.size * ((xs 0).size + (xs 1).size + (xs 2).size + 1) := by
  let B := (xs 0).size + (xs 1).size + (xs 2).size + 1
  change (t.subst xs).size ≤ t.size * B
  induction t with
  | const c => simp [Term3.subst, Term3.size, AlgFormula.size]; omega
  | var j => fin_cases j <;> simp [Term3.subst, Term3.size] <;> omega
  | add f g ihf ihg =>
      simp only [Term3.subst, Term3.size, AlgFormula.size]
      have hm : (f.size + g.size + 1) * B = f.size * B + g.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | mul f g ihf ihg =>
      simp only [Term3.subst, Term3.size, AlgFormula.size]
      have hm : (f.size + g.size + 1) * B = f.size * B + g.size * B + B := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  | neg f ihf =>
      simp only [Term3.subst, Term3.size, AlgFormula.size]
      have hm : (f.size + 1) * B = f.size * B + B := by rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem idem_sq_step_add_mul {a b C : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    C * (a * a) + C * (b * b) + C * (a + b + 1) ≤ C * ((a + b + 1) * (a + b + 1)) := by
  have h1 : a * a + b * b + (a + b + 1) ≤ (a + b + 1) * (a + b + 1) := by
    have hmul : a * b ≥ 1 := Nat.mul_le_mul ha hb
    have hexp : (a + b + 1) * (a + b + 1) =
        a * a + b * b + 2 * (a * b) + 2 * a + 2 * b + 1 := by ring
    omega
  calc C * (a * a) + C * (b * b) + C * (a + b + 1)
      = C * (a * a + b * b + (a + b + 1)) := by ring
    _ ≤ C * ((a + b + 1) * (a + b + 1)) := Nat.mul_le_mul_left C h1

private theorem idem_sq_step_neg {a C : Nat} :
    C * (a * a) + C * (a + 1) ≤ C * ((a + 1) * (a + 1)) := by
  have h1 : a * a + (a + 1) ≤ (a + 1) * (a + 1) := by
    have hexp : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
    omega
  calc C * (a * a) + C * (a + 1) = C * (a * a + (a + 1)) := by ring
    _ ≤ C * ((a + 1) * (a + 1)) := Nat.mul_le_mul_left C h1

/-- Given an idempotent `K` (`K * K = K`) satisfying `K * xs j = K * (const bit_j)` for `j < 3`,
derive `K * (t.subst xs) = K * (const (t.evalBool bits))` in `O(t.size^2 * (|K| + ∑ |xs j|))`. -/
def afIdemProjTerm3 {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {iK : Nat} {K : AlgFormula R n}
    (hK : b.HasEq iK (K.mul K) K) (xs : Fin 3 → AlgFormula R n)
    (bits : Fin 3 → Bool) (iV : Fin 3 → Nat)
    (hV : ∀ j, b.HasEq (iV j) (K.mul (xs j)) (K.mul (.const (if bits j then 1 else 0))))
    (t : Term3 R) :
    AFRes b (K.mul (t.subst xs)) (K.mul (.const (t.evalBool bits)))
      (5000 * (t.size * t.size) * (K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2)) :=
  let S := K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2
  have hKS : K.size ≤ S := by omega
  have hS : 2 ≤ S := by omega
  have hB_le : (xs 0).size + (xs 1).size + (xs 2).size + 1 ≤ S := by omega
  match t with
  | .const c =>
      (afRefl b (K.mul (.const c))).weaken (by
        simp only [Term3.size, AlgFormula.size]
        have hm := Nat.mul_le_mul_left 5000 hS
        dsimp only [S] at hm
        omega)
  | .var j =>
      { b := b, idx := iV j, pref := AlgFregeBuilder.IsPrefix.refl b,
        size_le := by omega, hasEq := hV j }
  | .add f g =>
      let c1 := f.evalBool bits; let c2 := g.evalBool bits
      let fs := f.subst xs; let gs := g.subst xs
      let r1 := afLeftDistrib b K fs gs
      let r2 := r1.thenTransP fun b1 hp1 =>
        afCongrAddP
          (afIdemProjTerm3 b1 (hK.mono hp1) xs bits iV (fun j => (hV j).mono hp1) f)
          (fun b2 hp2 => afIdemProjTerm3 b2 (hK.mono (hp1.trans hp2)) xs bits iV
            (fun j => (hV j).mono (hp1.trans hp2)) g)
      let r3 := r2.thenTransP fun b3 _ => afSymmM (afLeftDistrib b3 K (.const c1) (.const c2))
      let r4 := r3.thenTransP fun b4 _ =>
        afCongrMulP (afRefl b4 K) (fun b5 _ => afConstAdd b5 c1 c2)
      r4.weaken (by
        have hfs : fs.size ≤ f.size * S := Nat.le_trans (f.subst_size_le xs) (Nat.mul_le_mul_left f.size hB_le)
        have hgs : gs.size ≤ g.size * S := Nat.le_trans (g.subst_size_le xs) (Nat.mul_le_mul_left g.size hB_le)
        have hstep := idem_sq_step_add_mul (a := f.size) (b := g.size) (C := 5000 * S) f.one_le_size g.one_le_size
        have hre1 : (5000 * S) * (f.size * f.size) = 5000 * (f.size * f.size) * S := by ring
        have hre2 : (5000 * S) * (g.size * g.size) = 5000 * (g.size * g.size) * S := by ring
        have hre3 : (5000 * S) * ((f.size + g.size + 1) * (f.size + g.size + 1)) =
            5000 * ((f.size + g.size + 1) * (f.size + g.size + 1)) * S := by ring
        have hstep' : 5000 * (f.size * f.size) * S + 5000 * (g.size * g.size) * S +
            (5000 * S) * (f.size + g.size + 1) ≤
            5000 * ((f.size + g.size + 1) * (f.size + g.size + 1)) * S := by
          rw [← hre1, ← hre2, ← hre3]; exact hstep
        have hK1 : 24 * K.size ≤ 24 * (S * (f.size + g.size + 1)) :=
          Nat.mul_le_mul_left 24 (Nat.le_trans hKS (Nat.le_mul_of_pos_right S (by omega)))
        have hfs1 : 6 * fs.size ≤ 6 * (S * (f.size + g.size + 1)) :=
          Nat.mul_le_mul_left 6 (Nat.le_trans hfs (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left S (by omega)))
        have hgs1 : 6 * gs.size ≤ 6 * (S * (f.size + g.size + 1)) :=
          Nat.mul_le_mul_left 6 (Nat.le_trans hgs (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left S (by omega)))
        have hone1 : 70 ≤ 70 * (S * (f.size + g.size + 1)) := by
          have := Nat.mul_le_mul hS (by omega : 1 ≤ f.size + g.size + 1)
          omega
        have hu : 5000 * (S * (f.size + g.size + 1)) = 5000 * S * (f.size + g.size + 1) :=
          (Nat.mul_assoc _ _ _).symm
        dsimp only [S] at hstep' hK1 hfs1 hgs1 hone1 hu
        change _ ≤ 5000 * ((f.size + g.size + 1) * (f.size + g.size + 1)) *
            (K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2)
        simp only [AlgFormula.size]
        omega)
  | .mul f g =>
      let c1 := f.evalBool bits; let c2 := g.evalBool bits
      let fs := f.subst xs; let gs := g.subst xs
      let r1 := afIdemMulHom b hK fs gs
      let r2 := r1.thenTransP fun b1 hp1 =>
        afCongrMulP
          (afIdemProjTerm3 b1 (hK.mono hp1) xs bits iV (fun j => (hV j).mono hp1) f)
          (fun b2 hp2 => afIdemProjTerm3 b2 (hK.mono (hp1.trans hp2)) xs bits iV
            (fun j => (hV j).mono (hp1.trans hp2)) g)
      let r3 := r2.thenTransP fun b3 hp3 => afSymmM (afIdemMulHom b3 (hK.mono hp3) (.const c1) (.const c2))
      let r4 := r3.thenTransP fun b4 _ =>
        afCongrMulP (afRefl b4 K) (fun b5 _ => afConstMul b5 c1 c2)
      r4.weaken (by
        have hfs : fs.size ≤ f.size * S := Nat.le_trans (f.subst_size_le xs) (Nat.mul_le_mul_left f.size hB_le)
        have hgs : gs.size ≤ g.size * S := Nat.le_trans (g.subst_size_le xs) (Nat.mul_le_mul_left g.size hB_le)
        have hstep := idem_sq_step_add_mul (a := f.size) (b := g.size) (C := 5000 * S) f.one_le_size g.one_le_size
        have hre1 : (5000 * S) * (f.size * f.size) = 5000 * (f.size * f.size) * S := by ring
        have hre2 : (5000 * S) * (g.size * g.size) = 5000 * (g.size * g.size) * S := by ring
        have hre3 : (5000 * S) * ((f.size + g.size + 1) * (f.size + g.size + 1)) =
            5000 * ((f.size + g.size + 1) * (f.size + g.size + 1)) * S := by ring
        have hstep' : 5000 * (f.size * f.size) * S + 5000 * (g.size * g.size) * S +
            (5000 * S) * (f.size + g.size + 1) ≤
            5000 * ((f.size + g.size + 1) * (f.size + g.size + 1)) * S := by
          rw [← hre1, ← hre2, ← hre3]; exact hstep
        have hK1 : 260 * K.size ≤ 260 * (S * (f.size + g.size + 1)) :=
          Nat.mul_le_mul_left 260 (Nat.le_trans hKS (Nat.le_mul_of_pos_right S (by omega)))
        have hfs1 : 130 * fs.size ≤ 130 * (S * (f.size + g.size + 1)) :=
          Nat.mul_le_mul_left 130 (Nat.le_trans hfs (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left S (by omega)))
        have hgs1 : 130 * gs.size ≤ 130 * (S * (f.size + g.size + 1)) :=
          Nat.mul_le_mul_left 130 (Nat.le_trans hgs (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left S (by omega)))
        have hone1 : 600 ≤ 600 * (S * (f.size + g.size + 1)) := by
          have hm : 2 ≤ S * (f.size + g.size + 1) := by
            simpa using Nat.mul_le_mul hS (by omega : 1 ≤ f.size + g.size + 1)
          exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 600 hm)
        have hu : 5000 * (S * (f.size + g.size + 1)) = 5000 * S * (f.size + g.size + 1) :=
          (Nat.mul_assoc _ _ _).symm
        dsimp only [S] at hstep' hK1 hfs1 hgs1 hone1 hu
        change _ ≤ 5000 * ((f.size + g.size + 1) * (f.size + g.size + 1)) *
            (K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2)
        simp only [AlgFormula.size]
        omega)
  | .neg f =>
      let c1 := f.evalBool bits; let fs := f.subst xs
      let r1 := afNegMulRight b K fs
      let r2 := r1.thenTransP fun b1 hp1 =>
        afCongrNegM (afIdemProjTerm3 b1 (hK.mono hp1) xs bits iV (fun j => (hV j).mono hp1) f)
      let r3 := r2.thenTransP fun b2 _ => afSymmM (afNegMulRight b2 K (.const c1))
      let r4 := r3.thenTransP fun b3 _ => afCongrMulP (afRefl b3 K) (fun b4 _ => afConstNeg b4 c1)
      r4.weaken (by
        have hfs : fs.size ≤ f.size * S := Nat.le_trans (f.subst_size_le xs) (Nat.mul_le_mul_left f.size hB_le)
        have hstep := idem_sq_step_neg (a := f.size) (C := 5000 * S)
        have hre1 : (5000 * S) * (f.size * f.size) = 5000 * (f.size * f.size) * S := by ring
        have hre3 : (5000 * S) * ((f.size + 1) * (f.size + 1)) =
            5000 * ((f.size + 1) * (f.size + 1)) * S := by ring
        have hstep' : 5000 * (f.size * f.size) * S + (5000 * S) * (f.size + 1) ≤
            5000 * ((f.size + 1) * (f.size + 1)) * S := by
          rw [← hre1, ← hre3]; exact hstep
        have hK1 : 1920 * K.size ≤ 1920 * (S * (f.size + 1)) :=
          Nat.mul_le_mul_left 1920 (Nat.le_trans hKS (Nat.le_mul_of_pos_right S (by omega)))
        have hfs1 : 960 * fs.size ≤ 960 * (S * (f.size + 1)) :=
          Nat.mul_le_mul_left 960 (Nat.le_trans hfs (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left S (by omega)))
        have hone1 : 6000 ≤ 1500 * (S * (f.size + 1)) := by
          have hf1 : 2 ≤ f.size + 1 := by have := f.one_le_size; omega
          have hm : 4 ≤ S * (f.size + 1) := Nat.le_trans (by decide) (Nat.mul_le_mul hS hf1)
          exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 1500 hm)
        have hu : 5000 * (S * (f.size + 1)) = 5000 * S * (f.size + 1) := (Nat.mul_assoc _ _ _).symm
        dsimp only [S] at hstep' hK1 hfs1 hone1 hu
        change _ ≤ 5000 * ((f.size + 1) * (f.size + 1)) *
            (K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2)
        simp only [AlgFormula.size]
        omega)

private def afPickBit {R : Type} [One R] {n : Nat} (F : AlgFormula R n) : Bool → AlgFormula R n
  | true => F
  | false => F.oneSub

private theorem afPickBit_size_le {R : Type} [One R] {n : Nat} (F : AlgFormula R n) (b : Bool) :
    (afPickBit F b).size ≤ F.size + 3 := by
  cases b with
  | true => dsimp [afPickBit]; omega
  | false => simp [afPickBit, AlgFormula.oneSub, AlgFormula.size]; omega

private def afPickBitIdem {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {iF : Nat} {F : AlgFormula R n}
    (hF : b.HasEq iF (F.mul F) F) (bit : Bool) :
    AFRes b ((afPickBit F bit).mul (afPickBit F bit)) (afPickBit F bit) (4200 * F.size + 8200) :=
  match bit with
  | true => (afUseEq b hF).weaken (by omega)
  | false => (afIdemOneSub b hF).weaken (by omega)

private def afPickBitMul {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {iF : Nat} {F : AlgFormula R n}
    (hF : b.HasEq iF (F.mul F) F) (bit : Bool) :
    AFRes b ((afPickBit F bit).mul F)
      ((afPickBit F bit).mul (.const (if bit then 1 else 0))) (2600 * F.size + 5200) :=
  match bit with
  | true =>
      ((afUseEq b hF).thenTransP fun b1 _ => afSymmM (afMulOne b1 F)).weaken
        (by simp only [AlgFormula.size]; omega)
  | false =>
      (((afMulComm b F.oneSub F).thenTransP fun b1 hp1 =>
        afIdemMulOneSub b1 (hF.mono hp1)).thenTransP fun b2 _ =>
          afSymmM (afMulZero b2 F.oneSub)).weaken
        (by simp only [AlgFormula.size]; omega)

private def afOneSubAddSelf {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (F : AlgFormula R n) :
    AFRes b (F.oneSub.add F) (.const 1) (50 * F.size + 100) :=
  let r1 := afAddAssoc b (.const 1) F.neg F
  let r2 := r1.thenTransP fun b1 _ =>
    afCongrAddP (afRefl b1 (.const 1)) (fun b2 _ => afNegAddSelf b2 F)
  let r3 := r2.thenTransP fun b3 _ => afAddZero b3 (.const 1)
  r3.weaken (by simp only [AlgFormula.size]; omega)

private def afCombineSplit {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 i1 : Nat} (P F E : AlgFormula R n)
    (h0 : b.HasEq i0 ((P.mul (afPickBit F false)).mul E) (.const 0))
    (h1 : b.HasEq i1 ((P.mul (afPickBit F true)).mul E) (.const 0)) :
    AFRes b (P.mul E) (.const 0) (300 * (P.size + F.size + E.size) + 600) :=
  let c1 := afSymmM (afCongrMulP (afMulOne b P) (fun b' _ => afRefl b' E))
  let c2 := c1.thenTransP fun b1 _ =>
    afCongrMulP (afCongrMulP (afRefl b1 P) (fun b2 _ => afSymmM (afOneSubAddSelf b2 F)))
      (fun b2 _ => afRefl b2 E)
  let c3 := c2.thenTransP fun b1 _ =>
    afCongrMulP (afLeftDistrib b1 P F.oneSub F) (fun b2 _ => afRefl b2 E)
  let c4 := c3.thenTransP fun b1 _ => afRightDistrib b1 (P.mul F.oneSub) (P.mul F) E
  let c5 := c4.thenTransP fun b1 hp => afIdealAdd b1 (h0.mono hp) (h1.mono hp)
  c5.weaken (by simp only [AlgFormula.size]; omega)

private def afCombineSplitTop {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 i1 : Nat} (F E : AlgFormula R n)
    (h0 : b.HasEq i0 ((afPickBit F false).mul E) (.const 0))
    (h1 : b.HasEq i1 ((afPickBit F true).mul E) (.const 0)) :
    AFRes b E (.const 0) (300 * (F.size + E.size) + 600) :=
  let c1 := afSymmM (afOneMul b E)
  let c2 := c1.thenTransP fun b1 _ =>
    afCongrMulP (afSymmM (afOneSubAddSelf b1 F)) (fun b2 _ => afRefl b2 E)
  let c3 := c2.thenTransP fun b1 _ => afRightDistrib b1 F.oneSub F E
  let c4 := c3.thenTransP fun b1 hp => afIdealAdd b1 (h0.mono hp) (h1.mono hp)
  c4.weaken (by simp only [AlgFormula.size]; omega)

private def afCornerEq0 {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (K0 K1 K2 X : AlgFormula R n) (c : R)
    {iM : Nat} (hM : b.HasEq iM (K0.mul X) (K0.mul (.const c))) :
    AFRes b (((K0.mul K1).mul K2).mul X) (((K0.mul K1).mul K2).mul (.const c))
      (200 * (K0.size + K1.size + K2.size + X.size) + 400) :=
  let K01 := K0.mul K1
  let s1 := afMulAssoc b K01 K2 X
  let s2 := s1.thenTransP fun b' _ =>
    afCongrMulP (afRefl b' K01) (fun b'' _ => afMulComm b'' K2 X)
  let s3 := s2.thenTransP fun b' _ => afSymmM (afMulAssoc b' K01 X K2)
  let s4 := s3.thenTransP fun b' _ =>
    afCongrMulP (afMulAssoc b' K0 K1 X) (fun b'' _ => afRefl b'' K2)
  let s5 := s4.thenTransP fun b' _ =>
    afCongrMulP (afCongrMulP (afRefl b' K0) (fun b'' _ => afMulComm b'' K1 X))
      (fun b'' _ => afRefl b'' K2)
  let s6 := s5.thenTransP fun b' _ =>
    afCongrMulP (afSymmM (afMulAssoc b' K0 X K1)) (fun b'' _ => afRefl b'' K2)
  let s7 := s6.thenTransP fun b' hp =>
    afCongrMulP (afCongrMulP (afUseEq b' (hM.mono hp)) (fun b'' _ => afRefl b'' K1))
      (fun b'' _ => afRefl b'' K2)
  let s8 := s7.thenTransP fun b' _ =>
    afCongrMulP (afMulAssoc b' K0 (.const c) K1) (fun b'' _ => afRefl b'' K2)
  let s9 := s8.thenTransP fun b' _ =>
    afCongrMulP (afCongrMulP (afRefl b' K0) (fun b'' _ => afMulComm b'' (.const c) K1))
      (fun b'' _ => afRefl b'' K2)
  let s10 := s9.thenTransP fun b' _ =>
    afCongrMulP (afSymmM (afMulAssoc b' K0 K1 (.const c))) (fun b'' _ => afRefl b'' K2)
  let s11 := s10.thenTransP fun b' _ => afMulAssoc b' K01 (.const c) K2
  let s12 := s11.thenTransP fun b' _ =>
    afCongrMulP (afRefl b' K01) (fun b'' _ => afMulComm b'' (.const c) K2)
  let s13 := s12.thenTransP fun b' _ => afSymmM (afMulAssoc b' K01 K2 (.const c))
  s13.weaken (by simp only [K01, AlgFormula.size]; omega)

private def afCornerEq1 {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (K0 K1 K2 X : AlgFormula R n) (c : R)
    {iM : Nat} (hM : b.HasEq iM (K1.mul X) (K1.mul (.const c))) :
    AFRes b (((K0.mul K1).mul K2).mul X) (((K0.mul K1).mul K2).mul (.const c))
      (160 * (K0.size + K1.size + K2.size + X.size) + 300) :=
  let K01 := K0.mul K1
  let s1 := afMulAssoc b K01 K2 X
  let s2 := s1.thenTransP fun b' _ =>
    afCongrMulP (afRefl b' K01) (fun b'' _ => afMulComm b'' K2 X)
  let s3 := s2.thenTransP fun b' _ => afSymmM (afMulAssoc b' K01 X K2)
  let s4 := s3.thenTransP fun b' _ =>
    afCongrMulP (afMulAssoc b' K0 K1 X) (fun b'' _ => afRefl b'' K2)
  let s5 := s4.thenTransP fun b' hp =>
    afCongrMulP (afCongrMulP (afRefl b' K0) (fun b'' hp2 => afUseEq b'' (hM.mono (hp.trans hp2))))
      (fun b'' _ => afRefl b'' K2)
  let s6 := s5.thenTransP fun b' _ =>
    afCongrMulP (afSymmM (afMulAssoc b' K0 K1 (.const c))) (fun b'' _ => afRefl b'' K2)
  let s7 := s6.thenTransP fun b' _ => afMulAssoc b' K01 (.const c) K2
  let s8 := s7.thenTransP fun b' _ =>
    afCongrMulP (afRefl b' K01) (fun b'' _ => afMulComm b'' (.const c) K2)
  let s9 := s8.thenTransP fun b' _ => afSymmM (afMulAssoc b' K01 K2 (.const c))
  s9.weaken (by simp only [K01, AlgFormula.size]; omega)

private def afCornerEq2 {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (K01 K2 X : AlgFormula R n) (c : R)
    {iM : Nat} (hM : b.HasEq iM (K2.mul X) (K2.mul (.const c))) :
    AFRes b ((K01.mul K2).mul X) ((K01.mul K2).mul (.const c))
      (80 * (K01.size + K2.size + X.size) + 150) :=
  let s1 := afMulAssoc b K01 K2 X
  let s2 := s1.thenTransP fun b' hp =>
    afCongrMulP (afRefl b' K01) (fun b'' hp2 => afUseEq b'' (hM.mono (hp.trans hp2)))
  let s3 := s2.thenTransP fun b' _ => afSymmM (afMulAssoc b' K01 K2 (.const c))
  s3.weaken (by simp only [AlgFormula.size]; omega)

private def afCornerZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 i1 i2 : Nat} (xs : Fin 3 → AlgFormula R n)
    (hx0 : b.HasEq i0 ((xs 0).mul (xs 0)) (xs 0))
    (hx1 : b.HasEq i1 ((xs 1).mul (xs 1)) (xs 1))
    (hx2 : b.HasEq i2 ((xs 2).mul (xs 2)) (xs 2))
    (b0 b1 b2 : Bool) (t : Term3 R) (hz : t.evalBool ![b0, b1, b2] = 0) :
    AFRes b ((((afPickBit (xs 0) b0).mul (afPickBit (xs 1) b1)).mul (afPickBit (xs 2) b2)).mul
      (t.subst xs)) (.const 0)
      (24000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12)) :=
  let K0 := afPickBit (xs 0) b0
  let K1 := afPickBit (xs 1) b1
  let K2 := afPickBit (xs 2) b2
  let K01 := K0.mul K1
  let K := K01.mul K2
  let bits : Fin 3 → Bool := ![b0, b1, b2]
  ((afPickBitIdem b hx0 b0).chain fun bld1 p1 _ hId0 =>
  (afPickBitIdem bld1 (hx1.mono p1) b1).chain fun bld2 p2 _ hId1 =>
  (afPickBitIdem bld2 (hx2.mono (p1.trans p2)) b2).chain fun bld3 p3 _ hId2 =>
  (afIdemMulPair bld3 (hId0.mono (p2.trans p3)) (hId1.mono p3)).chain fun bld4 p4 _ hId01 =>
  (afIdemMulPair bld4 hId01 (hId2.mono p4)).chain fun bld5 p5 _ hIdK =>
  (afPickBitMul bld5 (hx0.mono (p1.trans (p2.trans (p3.trans (p4.trans p5))))) b0).chain fun bld6 p6 _ hm0 =>
  (afCornerEq0 bld6 K0 K1 K2 (xs 0) (if bits 0 then 1 else 0) hm0).chain fun bld7 p7 iEq0 hEq0 =>
  (afPickBitMul bld7 (hx1.mono (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans p7))))))) b1).chain
    fun bld8 p8 _ hm1 =>
  (afCornerEq1 bld8 K0 K1 K2 (xs 1) (if bits 1 then 1 else 0) hm1).chain fun bld9 p9 iEq1 hEq1 =>
  (afPickBitMul bld9 (hx2.mono (p1.trans (p2.trans (p3.trans (p4.trans
    (p5.trans (p6.trans (p7.trans (p8.trans p9))))))))) b2).chain fun bld10 p10 _ hm2 =>
  (afCornerEq2 bld10 K01 K2 (xs 2) (if bits 2 then 1 else 0) hm2).chain fun bld11 p11 iEq2 hEq2 =>
  let iV : Fin 3 → Nat := ![iEq0, iEq1, iEq2]
  have hV : ∀ j, bld11.HasEq (iV j) (K.mul (xs j)) (K.mul (.const (if bits j then 1 else 0))) := by
    intro j
    fin_cases j
    · exact hEq0.mono (p8.trans (p9.trans (p10.trans p11)))
    · exact hEq1.mono (p10.trans p11)
    · exact hEq2
  (afIdemProjTerm3 bld11 (hIdK.mono (p6.trans (p7.trans (p8.trans (p9.trans (p10.trans p11))))))
    xs bits iV hV t).thenTransP fun bld12 _ =>
    let rZero := afMulZero bld12 K
    { b := rZero.b, idx := rZero.idx, pref := rZero.pref, size_le := rZero.size_le,
      hasEq := by
        obtain ⟨hi, hl, hr⟩ := rZero.hasEq
        exact ⟨hi, hl.trans (by dsimp only [bits]; rw [hz]), hr⟩ }).weaken (by
    have hk0 : K0.size ≤ (xs 0).size + 3 := afPickBit_size_le _ _
    have hk1 : K1.size ≤ (xs 1).size + 3 := afPickBit_size_le _ _
    have hk2 : K2.size ≤ (xs 2).size + 3 := afPickBit_size_le _ _
    have hK_sz : K.size ≤ (xs 0).size + (xs 1).size + (xs 2).size + 11 := by
      simp only [K, K01, AlgFormula.size]; omega
    have hts : (t.subst xs).size ≤ t.size * ((xs 0).size + (xs 1).size + (xs 2).size + 1) :=
      t.subst_size_le xs
    let W := (xs 0).size + (xs 1).size + (xs 2).size + 12
    let M := (t.size * t.size + 1) * W
    have hW_pos : 12 ≤ W := by omega
    have ht_sq : 1 ≤ t.size * t.size := by
      have := t.one_le_size; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ this)
    have ht2 : 2 ≤ t.size * t.size + 1 := by omega
    have h24 : 24 ≤ M := Nat.le_trans (by decide) (Nat.mul_le_mul ht2 hW_pos)
    have hWM : W ≤ M := Nat.le_mul_of_pos_left W (by omega)
    have hS_bd : K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2 ≤ 2 * W := by omega
    have h1 : 5000 * (t.size * t.size) * (K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2) ≤
        10000 * M := by
      calc 5000 * (t.size * t.size) * (K.size + (xs 0).size + (xs 1).size + (xs 2).size + 2)
          ≤ 5000 * (t.size * t.size) * (2 * W) := Nat.mul_le_mul_left _ hS_bd
        _ = 10000 * (t.size * t.size) * W := by ring
        _ ≤ 10000 * (t.size * t.size + 1) * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_left 10000 (Nat.le_succ _))
        _ = 10000 * M := Nat.mul_assoc _ _ _
    have h2 : (t.subst xs).size ≤ M := by
      have ht1 : t.size ≤ t.size * t.size + 1 := by
        have := Nat.le_mul_of_pos_right t.size t.one_le_size; omega
      exact Nat.le_trans hts (Nat.mul_le_mul ht1 (by omega))
    have hM_out : 24000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        24000 * M := Nat.mul_assoc _ _ _
    rw [hM_out]
    dsimp only [K, K01, K0, K1, K2] at *
    simp only [AlgFormula.size] at *
    omega)

private def afSplit2 {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 i1 i2 : Nat} (xs : Fin 3 → AlgFormula R n)
    (hx0 : b.HasEq i0 ((xs 0).mul (xs 0)) (xs 0))
    (hx1 : b.HasEq i1 ((xs 1).mul (xs 1)) (xs 1))
    (hx2 : b.HasEq i2 ((xs 2).mul (xs 2)) (xs 2))
    (b0 b1 : Bool) (t : Term3 R) (hz : ∀ b2 : Bool, t.evalBool ![b0, b1, b2] = 0) :
    AFRes b (((afPickBit (xs 0) b0).mul (afPickBit (xs 1) b1)).mul (t.subst xs)) (.const 0)
      (50000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12)) :=
  ((afCornerZero b xs hx0 hx1 hx2 b0 b1 false t (hz false)).chain fun b1_f p1 _ h0 =>
  (afCornerZero b1_f xs (hx0.mono p1) (hx1.mono p1) (hx2.mono p1) b0 b1 true t (hz true)).chain
    fun b2_f p2 _ h1 =>
    afCombineSplit b2_f ((afPickBit (xs 0) b0).mul (afPickBit (xs 1) b1)) (xs 2) (t.subst xs)
      (h0.mono p2) h1).weaken (by
    let W := (xs 0).size + (xs 1).size + (xs 2).size + 12
    let M := (t.size * t.size + 1) * W
    have hk0 := afPickBit_size_le (xs 0) b0
    have hk1 := afPickBit_size_le (xs 1) b1
    have hP : ((afPickBit (xs 0) b0).mul (afPickBit (xs 1) b1)).size ≤ W := by
      simp only [AlgFormula.size]; omega
    have hW_pos : 12 ≤ W := by omega
    have ht_sq : 1 ≤ t.size * t.size := by
      have := t.one_le_size; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ this)
    have ht2 : 2 ≤ t.size * t.size + 1 := by omega
    have h24 : 24 ≤ M := Nat.le_trans (by decide) (Nat.mul_le_mul ht2 hW_pos)
    have hWM : W ≤ M := Nat.le_mul_of_pos_left W (by omega)
    have hts : (t.subst xs).size ≤ M := by
      have ht1 : t.size ≤ t.size * t.size + 1 := by
        have := Nat.le_mul_of_pos_right t.size t.one_le_size; omega
      exact Nat.le_trans (t.subst_size_le xs) (Nat.mul_le_mul ht1 (by omega))
    have hM_c : 24000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        24000 * M := Nat.mul_assoc _ _ _
    have hM_out : 50000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        50000 * M := Nat.mul_assoc _ _ _
    rw [hM_c, hM_out]
    omega)

private def afSplit1 {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 i1 i2 : Nat} (xs : Fin 3 → AlgFormula R n)
    (hx0 : b.HasEq i0 ((xs 0).mul (xs 0)) (xs 0))
    (hx1 : b.HasEq i1 ((xs 1).mul (xs 1)) (xs 1))
    (hx2 : b.HasEq i2 ((xs 2).mul (xs 2)) (xs 2))
    (b0 : Bool) (t : Term3 R) (hz : ∀ b1 b2 : Bool, t.evalBool ![b0, b1, b2] = 0) :
    AFRes b ((afPickBit (xs 0) b0).mul (t.subst xs)) (.const 0)
      (102000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12)) :=
  ((afSplit2 b xs hx0 hx1 hx2 b0 false t (hz false)).chain fun b1_f p1 _ h0 =>
  (afSplit2 b1_f xs (hx0.mono p1) (hx1.mono p1) (hx2.mono p1) b0 true t (hz true)).chain
    fun b2_f p2 _ h1 =>
    afCombineSplit b2_f (afPickBit (xs 0) b0) (xs 1) (t.subst xs) (h0.mono p2) h1).weaken (by
    let W := (xs 0).size + (xs 1).size + (xs 2).size + 12
    let M := (t.size * t.size + 1) * W
    have hk0 := afPickBit_size_le (xs 0) b0
    have hW_pos : 12 ≤ W := by omega
    have ht_sq : 1 ≤ t.size * t.size := by
      have := t.one_le_size; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ this)
    have ht2 : 2 ≤ t.size * t.size + 1 := by omega
    have h24 : 24 ≤ M := Nat.le_trans (by decide) (Nat.mul_le_mul ht2 hW_pos)
    have hWM : W ≤ M := Nat.le_mul_of_pos_left W (by omega)
    have hts : (t.subst xs).size ≤ M := by
      have ht1 : t.size ≤ t.size * t.size + 1 := by
        have := Nat.le_mul_of_pos_right t.size t.one_le_size; omega
      exact Nat.le_trans (t.subst_size_le xs) (Nat.mul_le_mul ht1 (by omega))
    have hM_c : 50000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        50000 * M := Nat.mul_assoc _ _ _
    have hM_out : 102000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        102000 * M := Nat.mul_assoc _ _ _
    rw [hM_c, hM_out]
    omega)

/-- **8-Corner Boolean Template Prover (`afProveTerm3Zero`):**
From `xs 0, xs 1, xs 2` satisfying `x * x = x`, prove `t.subst xs = 0` for any `Term3 R`
vanishing at all `8` Boolean points `(b0, b1, b2) ∈ {false, true}^3`. -/
def afProveTerm3Zero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i0 i1 i2 : Nat} (xs : Fin 3 → AlgFormula R n)
    (hx0 : b.HasEq i0 ((xs 0).mul (xs 0)) (xs 0))
    (hx1 : b.HasEq i1 ((xs 1).mul (xs 1)) (xs 1))
    (hx2 : b.HasEq i2 ((xs 2).mul (xs 2)) (xs 2))
    (t : Term3 R) (hz : ∀ b0 b1 b2 : Bool, t.evalBool ![b0, b1, b2] = 0) :
    AFRes b (t.subst xs) (.const 0)
      (206000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12)) :=
  ((afSplit1 b xs hx0 hx1 hx2 false t (hz false)).chain fun b1_f p1 _ h0 =>
  (afSplit1 b1_f xs (hx0.mono p1) (hx1.mono p1) (hx2.mono p1) true t (hz true)).chain
    fun b2_f p2 _ h1 =>
    afCombineSplitTop b2_f (xs 0) (t.subst xs) (h0.mono p2) h1).weaken (by
    let W := (xs 0).size + (xs 1).size + (xs 2).size + 12
    let M := (t.size * t.size + 1) * W
    have hW_pos : 12 ≤ W := by omega
    have ht_sq : 1 ≤ t.size * t.size := by
      have := t.one_le_size; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ this)
    have ht2 : 2 ≤ t.size * t.size + 1 := by omega
    have h24 : 24 ≤ M := Nat.le_trans (by decide) (Nat.mul_le_mul ht2 hW_pos)
    have hWM : W ≤ M := Nat.le_mul_of_pos_left W (by omega)
    have hts : (t.subst xs).size ≤ M := by
      have ht1 : t.size ≤ t.size * t.size + 1 := by
        have := Nat.le_mul_of_pos_right t.size t.one_le_size; omega
      exact Nat.le_trans (t.subst_size_le xs) (Nat.mul_le_mul ht1 (by omega))
    have hM_c : 102000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        102000 * M := Nat.mul_assoc _ _ _
    have hM_out : 206000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) =
        206000 * M := Nat.mul_assoc _ _ _
    rw [hM_c, hM_out]
    omega)

/-- Every algebraic formula has size at least `1`. -/
@[simp] theorem AlgFormula.size_pos {R : Type} {n : Nat} (f : AlgFormula R n) : 1 ≤ f.size := by
  cases f <;> simp [AlgFormula.size]

private theorem list_sum_eraseIdx_size {R : Type} {n : Nat} (fs : List (AlgFormula R n)) (k : Nat)
    (hk : k < fs.length) :
    ((fs.eraseIdx k).map AlgFormula.size).sum + (fs[k]'hk).size = (fs.map AlgFormula.size).sum := by
  induction fs generalizing k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons y ys ih =>
      cases k with
      | zero =>
          simp only [List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero, List.map_cons, List.sum_cons]
          omega
      | succ k' =>
          have hk' : k' < ys.length := by simpa using hk
          have ih' := ih k' hk'
          simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          omega

private theorem list_sum_pair_fst_le {R : Type} {n : Nat}
    (ps : List (AlgFormula R n × AlgFormula R n)) :
    ((ps.map Prod.fst).map AlgFormula.size).sum ≤
      (ps.map (fun q => q.1.size + q.2.size + 1)).sum := by
  induction ps with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_pair_snd_le {R : Type} {n : Nat}
    (ps : List (AlgFormula R n × AlgFormula R n)) :
    ((ps.map Prod.snd).map AlgFormula.size).sum ≤
      (ps.map (fun q => q.1.size + q.2.size + 1)).sum := by
  induction ps with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem list_len_le_pair_sum {R : Type} {n : Nat}
    (ps : List (AlgFormula R n × AlgFormula R n)) :
    ps.length ≤ (ps.map (fun q => q.1.size + q.2.size + 1)).sum := by
  induction ps with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem list_sum_mul_map_le {R : Type} {n : Nat} (c : AlgFormula R n)
    (fs : List (AlgFormula R n)) :
    ((fs.map (c.mul ·)).map AlgFormula.size).sum ≤
      (fs.map AlgFormula.size).sum + fs.length * (c.size + 1) := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, AlgFormula.size]
      have hm : (xs.length + 1) * (c.size + 1) = xs.length * (c.size + 1) + (c.size + 1) := by
        simp only [Nat.add_mul, Nat.one_mul]
      omega

private theorem list_sum_zipWith_add_le {R : Type} {n : Nat} :
    ∀ (fs gs : List (AlgFormula R n)), fs.length = gs.length →
      ((List.zipWith AlgFormula.add fs gs).map AlgFormula.size).sum ≤
        (fs.map AlgFormula.size).sum + (gs.map AlgFormula.size).sum + fs.length
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have h' : xs.length = ys.length := by simpa using h
      have ih := list_sum_zipWith_add_le xs ys h'
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.length_cons, AlgFormula.size]
      omega

/-- Derive `sumList fs = 0` given `f = 0` for each `f ∈ fs`. -/
def afSumListZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (fs : List (AlgFormula R n))
    (hz : ∀ (f : AlgFormula R n), f ∈ fs → Σ' i, b.HasEq i f (.const 0)) :
    AFRes b (AlgFormula.sumList R fs) (.const 0)
      (5 * ((fs.map AlgFormula.size).sum + 2) * (fs.length + 2) + 10) :=
  match fs with
  | [] => (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | f :: rest =>
      let h_f := hz f List.mem_cons_self
      let r1 := afSumListZero b rest (fun g hg => hz g (List.mem_cons_of_mem f hg))
      let r2 := afIdealAdd r1.b (h_f.2.mono r1.pref) r1.hasEq
      { b := r2.b, idx := r2.idx, pref := r1.pref.trans r2.pref,
        size_le := by
          have s1 := r1.size_le; have s2 := r2.size_le
          have hs : (AlgFormula.sumList R rest).size = (rest.map AlgFormula.size).sum + rest.length + 1 :=
            AlgFormula.size_sumList rest
          have hf : 1 ≤ f.size := AlgFormula.size_pos f
          have hl : rest.length ≤ f.size * rest.length := by
            simpa using Nat.mul_le_mul_right rest.length hf
          have hexp :
              5 * (f.size + (rest.map AlgFormula.size).sum + 2) * (rest.length + 1 + 2) =
              5 * ((rest.map AlgFormula.size).sum + 2) * (rest.length + 2) +
                5 * ((rest.map AlgFormula.size).sum + 2) + 5 * (f.size * rest.length) + 15 * f.size := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
          simp only [List.map_cons, List.sum_cons, List.length_cons] at s1 s2 ⊢
          omega
        hasEq := r2.hasEq }

/-- Derive `sumList fs = sumList gs` given pairwise equalities `fs[k] = gs[k]`. -/
def afSumListCongr {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) :
    ∀ (ps : List (AlgFormula R n × AlgFormula R n)),
      (∀ p ∈ ps, Σ' i, b.HasEq i p.1 p.2) →
      AFRes b (AlgFormula.sumList R (ps.map Prod.fst)) (AlgFormula.sumList R (ps.map Prod.snd))
        (8 * ((ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) * (ps.length + 2) + 10)
  | [], _ => (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | p :: ps, hp =>
      let h1 := hp p List.mem_cons_self
      let r_tl := afSumListCongr b ps (fun q hq => hp q (List.mem_cons_of_mem p hq))
      let r2 := afCongrAdd r_tl.b (h1.2.mono r_tl.pref) r_tl.hasEq
      { b := r2.b, idx := r2.idx, pref := r_tl.pref.trans r2.pref,
        size_le := by
          have s1 := r_tl.size_le; have s2 := r2.size_le
          have hs1 : (AlgFormula.sumList R (ps.map Prod.fst)).size =
              ((ps.map Prod.fst).map AlgFormula.size).sum + (ps.map Prod.fst).length + 1 :=
            AlgFormula.size_sumList _
          have hs2 : (AlgFormula.sumList R (ps.map Prod.snd)).size =
              ((ps.map Prod.snd).map AlgFormula.size).sum + (ps.map Prod.snd).length + 1 :=
            AlgFormula.size_sumList _
          have hsum_fst := list_sum_pair_fst_le ps
          have hsum_snd := list_sum_pair_snd_le ps
          have hlen_le := list_len_le_pair_sum ps
          have hwl : ps.length ≤ (p.1.size + p.2.size + 1) * ps.length := by
            simpa using Nat.mul_le_mul_right ps.length (by omega : 1 ≤ p.1.size + p.2.size + 1)
          have hexp :
              8 * (p.1.size + p.2.size + 1 + (ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) *
                (ps.length + 1 + 2) =
              8 * ((ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) * (ps.length + 2) +
                8 * ((ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) +
                8 * ((p.1.size + p.2.size + 1) * ps.length) + 24 * (p.1.size + p.2.size + 1) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
          simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons] at s1 s2 hs1 hs2 ⊢
          omega
        hasEq := r2.hasEq }

/-- Derive `prodList fs = prodList gs` given pairwise equalities `fs[k] = gs[k]`. -/
def afProdListCongr {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) :
    ∀ (ps : List (AlgFormula R n × AlgFormula R n)),
      (∀ p ∈ ps, Σ' i, b.HasEq i p.1 p.2) →
      AFRes b (AlgFormula.prodList R (ps.map Prod.fst)) (AlgFormula.prodList R (ps.map Prod.snd))
        (8 * ((ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) * (ps.length + 2) + 10)
  | [], _ => (afRefl b (.const 1)).weaken (by simp [AlgFormula.size])
  | p :: ps, hp =>
      let h1 := hp p List.mem_cons_self
      let r_tl := afProdListCongr b ps (fun q hq => hp q (List.mem_cons_of_mem p hq))
      let r2 := afCongrMul r_tl.b (h1.2.mono r_tl.pref) r_tl.hasEq
      { b := r2.b, idx := r2.idx, pref := r_tl.pref.trans r2.pref,
        size_le := by
          have s1 := r_tl.size_le; have s2 := r2.size_le
          have hs1 : (AlgFormula.prodList R (ps.map Prod.fst)).size =
              ((ps.map Prod.fst).map AlgFormula.size).sum + (ps.map Prod.fst).length + 1 :=
            AlgFormula.size_prodList _
          have hs2 : (AlgFormula.prodList R (ps.map Prod.snd)).size =
              ((ps.map Prod.snd).map AlgFormula.size).sum + (ps.map Prod.snd).length + 1 :=
            AlgFormula.size_prodList _
          have hsum_fst := list_sum_pair_fst_le ps
          have hsum_snd := list_sum_pair_snd_le ps
          have hlen_le := list_len_le_pair_sum ps
          have hwl : ps.length ≤ (p.1.size + p.2.size + 1) * ps.length := by
            simpa using Nat.mul_le_mul_right ps.length (by omega : 1 ≤ p.1.size + p.2.size + 1)
          have hexp :
              8 * (p.1.size + p.2.size + 1 + (ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) *
                (ps.length + 1 + 2) =
              8 * ((ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) * (ps.length + 2) +
                8 * ((ps.map (fun p => p.1.size + p.2.size + 1)).sum + 2) +
                8 * ((p.1.size + p.2.size + 1) * ps.length) + 24 * (p.1.size + p.2.size + 1) := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
          simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons] at s1 s2 hs1 hs2 ⊢
          omega
        hasEq := r2.hasEq }

/-- Derive `c * sumList fs = sumList (fs.map (c.mul ·))` in quadratic size. -/
def afMulSumListLeft {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (c : AlgFormula R n) :
    ∀ fs : List (AlgFormula R n),
      AFRes b (c.mul (AlgFormula.sumList R fs)) (AlgFormula.sumList R (fs.map (c.mul ·)))
        (20 * ((fs.map AlgFormula.size).sum + (fs.length + 1) * (c.size + 1) + 2) * (fs.length + 2) +
          320 * c.size + 1080)
  | [] => (afMulZero b c).weaken (by simp; omega)
  | f :: rest =>
      let r1 := afLeftDistrib b c f (AlgFormula.sumList R rest)
      let r2 := afCongrAddP (afRefl r1.b (c.mul f)) (fun b1 _ => afMulSumListLeft b1 c rest)
      let r3 := afTrans r2.b (r1.hasEq.mono r2.pref) r2.hasEq
      { b := r3.b, idx := r3.idx, pref := r1.pref.trans (r2.pref.trans r3.pref),
        size_le := by
          have s1 := r1.size_le; have s2 := r2.size_le; have s3 := r3.size_le
          have hs1 : (AlgFormula.sumList R rest).size = (rest.map AlgFormula.size).sum + rest.length + 1 :=
            AlgFormula.size_sumList rest
          have hs2 : (AlgFormula.sumList R (rest.map (c.mul ·))).size =
              ((rest.map (c.mul ·)).map AlgFormula.size).sum + rest.length + 1 := by
            rw [AlgFormula.size_sumList, List.length_map]
          have hmap := list_sum_mul_map_le c rest
          have hm : (rest.length + 1 + 1) * (c.size + 1) =
              (rest.length + 1) * (c.size + 1) + (c.size + 1) := by
            simp only [Nat.add_mul, Nat.one_mul]
          have hm1 : (rest.length + 1) * (c.size + 1) =
              rest.length * (c.size + 1) + (c.size + 1) := by
            simp only [Nat.add_mul, Nat.one_mul]
          have hl_c : rest.length ≤ rest.length * (c.size + 1) := by
            simpa using Nat.mul_le_mul_left rest.length (by omega : 1 ≤ c.size + 1)
          have hl_d : rest.length ≤ (f.size + (c.size + 1)) * rest.length := by
            simpa using Nat.mul_le_mul_right rest.length (by omega : 1 ≤ f.size + (c.size + 1))
          have hexp :
              20 * (f.size + (rest.map AlgFormula.size).sum + (rest.length + 1 + 1) * (c.size + 1) + 2) *
                (rest.length + 1 + 2) =
              20 * ((rest.map AlgFormula.size).sum + (rest.length + 1) * (c.size + 1) + 2) *
                (rest.length + 2) +
                20 * ((rest.map AlgFormula.size).sum + (rest.length + 1) * (c.size + 1) + 2) +
                20 * ((f.size + (c.size + 1)) * rest.length) + 60 * (f.size + (c.size + 1)) := by
            rw [hm]; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.one_mul]; omega
          simp only [List.map_cons, AlgFormula.size, List.sum_cons,
            List.length_cons] at s1 s2 s3 hs1 hs2 ⊢
          omega
        hasEq := r3.hasEq }

/-- Derive `sumList fs + sumList gs = sumList (List.zipWith AlgFormula.add fs gs)` for equal-length
lists `fs` and `gs`. -/
def afSumListAddZip {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) :
    ∀ (fs gs : List (AlgFormula R n)), fs.length = gs.length →
      AFRes b ((AlgFormula.sumList R fs).add (AlgFormula.sumList R gs))
        (AlgFormula.sumList R (List.zipWith AlgFormula.add fs gs))
        (64 * ((fs.map AlgFormula.size).sum + (gs.map AlgFormula.size).sum + fs.length + 2) * (fs.length + 2) + 32)
  | [], [], _ => (afAddZero b (.const 0)).weaken (by simp [AlgFormula.size])
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | f :: fs, g :: gs, hlen =>
      have hlen' : fs.length = gs.length := by simpa using hlen
      let sf := AlgFormula.sumList R fs
      let sg := AlgFormula.sumList R gs
      let r1 := afAddAssoc b f sf (g.add sg)
      let r2 := r1.thenTransP fun b1 _ =>
        afCongrAddP (afRefl b1 f) (fun b2 _ => afSymmM (afAddAssoc b2 sf g sg))
      let r3 := r2.thenTransP fun b1 _ =>
        afCongrAddP (afRefl b1 f) (fun b2 _ =>
          afCongrAddP (afAddComm b2 sf g) (fun b3 _ => afRefl b3 sg))
      let r4 := r3.thenTransP fun b1 _ =>
        afCongrAddP (afRefl b1 f) (fun b2 _ => afAddAssoc b2 g sf sg)
      let r5 := r4.thenTransP fun b1 _ => afSymmM (afAddAssoc b1 f g (sf.add sg))
      let r6 := r5.thenTransP fun b1 _ =>
        afCongrAddP (afRefl b1 (f.add g)) (fun b2 _ => afSumListAddZip b2 fs gs hlen')
      r6.weaken (by
        have hsf : sf.size = (fs.map AlgFormula.size).sum + fs.length + 1 := AlgFormula.size_sumList fs
        have hsg : sg.size = (gs.map AlgFormula.size).sum + gs.length + 1 := AlgFormula.size_sumList gs
        have hsz : (AlgFormula.sumList R (List.zipWith AlgFormula.add fs gs)).size ≤
            (fs.map AlgFormula.size).sum + (gs.map AlgFormula.size).sum + 2 * fs.length + 1 := by
          rw [AlgFormula.size_sumList, List.length_zipWith, hlen', Nat.min_self]
          have := list_sum_zipWith_add_le fs gs hlen'
          omega
        have hdl : fs.length ≤ (f.size + g.size + 1) * fs.length := by
          simpa using Nat.mul_le_mul_right fs.length (by omega : 1 ≤ f.size + g.size + 1)
        have hexp :
            64 * (f.size + (fs.map AlgFormula.size).sum + (g.size + (gs.map AlgFormula.size).sum) +
              (fs.length + 1) + 2) * (fs.length + 1 + 2) =
            64 * ((fs.map AlgFormula.size).sum + (gs.map AlgFormula.size).sum + fs.length + 2) *
              (fs.length + 2) +
              64 * ((fs.map AlgFormula.size).sum + (gs.map AlgFormula.size).sum + fs.length + 2) +
              64 * ((f.size + g.size + 1) * fs.length) + 192 * (f.size + g.size + 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
        dsimp only [sf, sg] at hsf hsg ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons, AlgFormula.size] at *
        omega)

/-- Derive `sumList fs = fs[k] + sumList (fs.eraseIdx k)` for any `k < fs.length`. -/
def afSumListExtract {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) :
    ∀ (fs : List (AlgFormula R n)) (k : Nat) (hk : k < fs.length),
      AFRes b (AlgFormula.sumList R fs) ((fs[k]'hk).add (AlgFormula.sumList R (fs.eraseIdx k)))
        (40 * ((fs.map AlgFormula.size).sum + fs.length + 2) * (fs.length + 2) + 10)
  | [], k, hk => absurd hk (Nat.not_lt_zero k)
  | f :: fs, 0, hk =>
      (afRefl b (f.add (AlgFormula.sumList R fs))).weaken (by
        have hs : (AlgFormula.sumList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 :=
          AlgFormula.size_sumList fs
        have hm : 40 * (f.size + (fs.map AlgFormula.size).sum + (fs.length + 1) + 2) * 3 ≤
            40 * (f.size + (fs.map AlgFormula.size).sum + (fs.length + 1) + 2) * (fs.length + 1 + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [AlgFormula.size, List.map_cons, List.sum_cons, List.length_cons]
        omega)
  | f :: fs, k + 1, hk =>
      have hk' : k < fs.length := by simpa using hk
      let s_er := AlgFormula.sumList R (fs.eraseIdx k)
      let xk := fs[k]'hk'
      let r1 := afCongrAddP (afRefl b f) (fun b1 _ => afSumListExtract b1 fs k hk')
      let r2 := r1.thenTransP fun b1 _ => afSymmM (afAddAssoc b1 f xk s_er)
      let r3 := r2.thenTransP fun b1 _ =>
        afCongrAddP (afAddComm b1 f xk) (fun b2 _ => afRefl b2 s_er)
      let r4 := r3.thenTransP fun b1 _ => afAddAssoc b1 xk f s_er
      r4.weaken (by
        have hfs : (AlgFormula.sumList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 :=
          AlgFormula.size_sumList fs
        have hser : s_er.size = ((fs.eraseIdx k).map AlgFormula.size).sum + (fs.eraseIdx k).length + 1 :=
          AlgFormula.size_sumList (fs.eraseIdx k)
        have her_len : (fs.eraseIdx k).length = fs.length - 1 := by
          rw [List.length_eraseIdx]; split_ifs; all_goals omega
        have her_sum := list_sum_eraseIdx_size fs k hk'
        have hdl : fs.length ≤ (f.size + 1) * fs.length := by
          simpa using Nat.mul_le_mul_right fs.length (by omega : 1 ≤ f.size + 1)
        have hexp :
            40 * (f.size + (fs.map AlgFormula.size).sum + (fs.length + 1) + 2) * (fs.length + 1 + 2) =
            40 * ((fs.map AlgFormula.size).sum + fs.length + 2) * (fs.length + 2) +
              40 * ((fs.map AlgFormula.size).sum + fs.length + 2) +
              40 * ((f.size + 1) * fs.length) + 120 * (f.size + 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
        dsimp only [s_er, xk] at hser ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons, AlgFormula.size] at *
        omega)

/-- Derive `prodList fs = fs[k] * prodList (fs.eraseIdx k)` for any `k < fs.length`. -/
def afProdListExtract {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) :
    ∀ (fs : List (AlgFormula R n)) (k : Nat) (hk : k < fs.length),
      AFRes b (AlgFormula.prodList R fs) ((fs[k]'hk).mul (AlgFormula.prodList R (fs.eraseIdx k)))
        (40 * ((fs.map AlgFormula.size).sum + fs.length + 2) * (fs.length + 2) + 10)
  | [], k, hk => absurd hk (Nat.not_lt_zero k)
  | f :: fs, 0, hk =>
      (afRefl b (f.mul (AlgFormula.prodList R fs))).weaken (by
        have hs : (AlgFormula.prodList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 :=
          AlgFormula.size_prodList fs
        have hm : 40 * (f.size + (fs.map AlgFormula.size).sum + (fs.length + 1) + 2) * 3 ≤
            40 * (f.size + (fs.map AlgFormula.size).sum + (fs.length + 1) + 2) * (fs.length + 1 + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [AlgFormula.size, List.map_cons, List.sum_cons, List.length_cons]
        omega)
  | f :: fs, k + 1, hk =>
      have hk' : k < fs.length := by simpa using hk
      let p_er := AlgFormula.prodList R (fs.eraseIdx k)
      let xk := fs[k]'hk'
      let r1 := afCongrMulP (afRefl b f) (fun b1 _ => afProdListExtract b1 fs k hk')
      let r2 := r1.thenTransP fun b1 _ => afSymmM (afMulAssoc b1 f xk p_er)
      let r3 := r2.thenTransP fun b1 _ =>
        afCongrMulP (afMulComm b1 f xk) (fun b2 _ => afRefl b2 p_er)
      let r4 := r3.thenTransP fun b1 _ => afMulAssoc b1 xk f p_er
      r4.weaken (by
        have hfs : (AlgFormula.prodList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 :=
          AlgFormula.size_prodList fs
        have hser : p_er.size = ((fs.eraseIdx k).map AlgFormula.size).sum + (fs.eraseIdx k).length + 1 :=
          AlgFormula.size_prodList (fs.eraseIdx k)
        have her_len : (fs.eraseIdx k).length = fs.length - 1 := by
          rw [List.length_eraseIdx]; split_ifs; all_goals omega
        have her_sum := list_sum_eraseIdx_size fs k hk'
        have hdl : fs.length ≤ (f.size + 1) * fs.length := by
          simpa using Nat.mul_le_mul_right fs.length (by omega : 1 ≤ f.size + 1)
        have hexp :
            40 * (f.size + (fs.map AlgFormula.size).sum + (fs.length + 1) + 2) * (fs.length + 1 + 2) =
            40 * ((fs.map AlgFormula.size).sum + fs.length + 2) * (fs.length + 2) +
              40 * ((fs.map AlgFormula.size).sum + fs.length + 2) +
              40 * ((f.size + 1) * fs.length) + 120 * (f.size + 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
        dsimp only [p_er, xk] at hser ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons, AlgFormula.size] at *
        omega)

/-- Derive `prodList fs = 0` when factor `fs[k] = 0` is already proved. -/
def afProdListZeroOfMem {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (fs : List (AlgFormula R n)) (k : Nat) (hk : k < fs.length)
    {iZ : Nat} (hz : b.HasEq iZ (fs[k]'hk) (.const 0)) :
    AFRes b (AlgFormula.prodList R fs) (.const 0)
      (40 * ((fs.map AlgFormula.size).sum + fs.length + 2) * (fs.length + 2) +
        400 * ((fs.map AlgFormula.size).sum + fs.length + 3) + 700) :=
  let r1 := afProdListExtract b fs k hk
  let r2 := r1.thenTransP fun b1 hp1 => afIdealMulRight b1 (hz.mono hp1) (AlgFormula.prodList R (fs.eraseIdx k))
  r2.weaken (by
    have hps : (AlgFormula.prodList R fs).size = (fs.map AlgFormula.size).sum + fs.length + 1 :=
      AlgFormula.size_prodList fs
    have hser : (AlgFormula.prodList R (fs.eraseIdx k)).size =
        ((fs.eraseIdx k).map AlgFormula.size).sum + (fs.eraseIdx k).length + 1 :=
      AlgFormula.size_prodList (fs.eraseIdx k)
    have her_len : (fs.eraseIdx k).length ≤ fs.length := by
      rw [List.length_eraseIdx]; split_ifs; all_goals omega
    have her_sum : ((fs.eraseIdx k).map AlgFormula.size).sum + (fs[k]'hk).size = (fs.map AlgFormula.size).sum :=
      list_sum_eraseIdx_size fs k hk
    simp only [AlgFormula.size] at *
    omega)

end PNP.AlgebraicEquationalFrege
