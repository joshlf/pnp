/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC02FregeWRPBarrier
import PNP.AC0FregePHPLowerBound
import PNP.BussFregePHPPolyProof
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Grochow–Pitassi Ideal Proof System (`IPS`) Core: Algebraic Circuits, Soundness, & `NS`/`PC` Simulation

This module formalizes the foundational algebraic circuit semantics, proof system definitions,
unconditional soundness, and algebraic proof simulations for the **Ideal Proof System (`IPS` and
`IPS_LIN`)** introduced by Joshua A. Grochow and Toniann Pitassi (*Circuit Complexity, Proof
Complexity, and Polynomial Identity Testing: The Ideal Proof System*, J. ACM 65(6), Article 37,
2018):

1. **Algebraic DAG Circuits (`AlgGate`, `AlgCircuit`) over Commutative Rings (`Section 1`):**
   - Straight-line algebraic DAG circuits with `const`, `var`, `add`, and `mul` gates over any
     commutative ring `R` (instantiable at `ℤ`, `ℚ`, `ZMod p`, and `ZMod 2`), equipped with
     syntactic gate count (`numGates`, `size`), syntactic formal degree (`formalDegree`), and
     universal `R`-algebra evaluation (`evalHom`) specializing to pointwise evaluation (`eval`).
   - Universal formal polynomial identity (`PolyEq`, `IsZeroPoly`, `IsOnePoly`) proved equivalent
     to equality in `MvPolynomial (Fin n) R` (`polyEq_iff_toMvPoly_eq`,
     `isZeroPoly_iff_toMvPoly_eq_zero`, `isOnePoly_iff_toMvPoly_eq_one`), together with an explicit
     separation over `ZMod 2` (`boolAxiom_eval_zmod2_zero`, `boolAxiom_not_isZeroPoly_zmod2`)
     demonstrating that `IsZeroPoly` captures genuine formal polynomial vanishing rather than mere
     pointwise vanishing on a finite ground ring.
   - Monotone straight-line DAG builder (`AlgBuilder`), compositional DAG substitution
     (`AlgCircuit.subst`) with additive gate bound and multiplicative formal degree bound, and
     Boolean/CNF arithmetization (`cnfToPolySystem`).

2. **Grochow–Pitassi `IPS`, Linear-`IPS` (`IPS_LIN`), & Hilbert Nullstellensatz (`Section 2`):**
   - Formalizes `IPSProof R axioms`, `LinearIPSProof R axioms`, and sparse monomial-sum
     `NSProof R axioms` with placeholder variables `(x, y, z)` enforcing exact formal polynomial
     identities `C(x, 0, 0) = 0` and `C(x, f(x), x² - x) = 1`.
   - Proves unconditional soundness (`ips_sound`, `ips_cnf_sound`, `ips_cnf_sound_unSatWord`) over
     every nontrivial commutative ring `R`, packaging `ipsCNFSystem R`, `linearIPSCNFSystem R`, and
     `nsCNFSystem R` as `CNFProofSystem`s.

3. **Polynomial-Size `IPS` Simulation of Nullstellensatz & Polynomial Calculus (`Section 3`):**
   - Establishes the unified `PureInX` / `LinearInYZ` builder extraction theorem
     (`extractIPSAndLinearIPS`) simultaneously producing `IPSProof` and `LinearIPSProof`
     certificates from ideal-linear DAG wires.
   - Proves `ips_p_simulates_ns` / `ips_cnf_p_simulates_ns` (embedding sparse `NSProof` into
     `LinearIPSProof` and `IPSProof` with polynomial circuit size) and `ips_p_simulates_f2pc`
     (compiling multilinear `𝔽₂` Polynomial Calculus `F2PCProof` from `PNP.AC02FregeWRPBarrier`
     into `LinearIPSProof (ZMod 2)` and `IPSProof (ZMod 2)` with explicit cubic size overhead).

Companion module `PNP.IdealProofSystemAndValiant` builds on this core to construct the `O(n^3)`
`IPS_LIN` / `IPS` refutation of `PHP_n`, prove exponential separations over `TreeRes`, `DAGRes`,
and `AC⁰`-Frege, establish `IPS` `p`-simulation of `Frege` and Extended Frege (`EF`), and prove
the Grochow–Pitassi conditional `VP ≠ VNP` lower-bound bridge and proof-complexity synthesis.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.IdealProofSystem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP

/-! ## Section 1: Straight-Line Algebraic DAG Circuits & Formal Polynomial Semantics -/

/-- Single gate in a straight-line algebraic DAG circuit over coefficient type `R` and `n`
input variables `Fin n`. Wire indices `i, j : Nat` reference previously computed gates. -/
inductive AlgGate (R : Type) (n : Nat) where
  | const (c : R)
  | var (v : Fin n)
  | add (i j : Nat)
  | mul (i j : Nat)
  deriving DecidableEq, Repr

/-- Straight-line algebraic DAG circuit over coefficient type `R` and `n` input variables.
Out-of-range wire indices evaluate safely to `0`. -/
structure AlgCircuit (R : Type) (n : Nat) where
  gates : List (AlgGate R n)
  out : Nat
  deriving DecidableEq, Repr

/-- Number of gates in an algebraic circuit `C`. -/
def AlgCircuit.numGates {R : Type} {n : Nat} (C : AlgCircuit R n) : Nat :=
  C.gates.length

/-- Positive syntactic size measure `C.gates.length + 1` of an algebraic circuit `C`. -/
def AlgCircuit.size {R : Type} {n : Nat} (C : AlgCircuit R n) : Nat :=
  C.gates.length + 1

/-- Every `AlgCircuit` has positive syntactic `size`. -/
theorem AlgCircuit.one_le_size {R : Type} {n : Nat} (C : AlgCircuit R n) : 1 ≤ C.size :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Local acyclicity check verifying that gate references strictly precede `bound`. -/
def AlgGate.valid {R : Type} {n : Nat} (bound : Nat) : AlgGate R n → Bool
  | .const _ => true
  | .var _ => true
  | .add i j => decide (i < bound) && decide (j < bound)
  | .mul i j => decide (i < bound) && decide (j < bound)

/-- Sequential acyclicity check over a gate list starting at wire index `idx`. -/
def algGatesValid {R : Type} {n : Nat} : Nat → List (AlgGate R n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && algGatesValid (idx + 1) gs

/-- Well-formedness predicate for an algebraic DAG circuit: all internal gate wires reference
strictly earlier gates and `out < gates.length`. -/
def AlgCircuit.WellFormed {R : Type} {n : Nat} (C : AlgCircuit R n) : Bool :=
  algGatesValid 0 C.gates && decide (C.out < C.gates.length)

/-- Evaluate a single `AlgGate R n` in a target structure `S` given prior wire values `vals`. -/
def evalAlgGate {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) (vals : List S) : AlgGate R n → S
  | .const c => constMap c
  | .var v => varMap v
  | .add i j => vals.getD i 0 + vals.getD j 0
  | .mul i j => vals.getD i 0 * vals.getD j 0

/-- Sequentially evaluate a list of `AlgGate R n`s, appending each gate's value to `vals`. -/
def evalAlgGates {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S)
    (vals : List S) : List (AlgGate R n) → List S
  | [] => vals
  | g :: gs => evalAlgGates constMap varMap (vals ++ [evalAlgGate constMap varMap vals g]) gs

/-- Evaluate an `AlgCircuit R n` in any commutative `R`-algebra `S` via ring homomorphism `ι`. -/
def AlgCircuit.evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (C : AlgCircuit R n) (x : Fin n → S) : S :=
  (evalAlgGates ι x [] C.gates).getD C.out 0

/-- Pointwise semantic evaluation of `C : AlgCircuit R n` on `x : Fin n → R`. -/
def AlgCircuit.eval {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (x : Fin n → R) : R :=
  C.evalHom (RingHom.id R) x

/-- Compute the formal syntactic degree of a single gate from prior gate degrees `degs`. -/
def evalGateDeg {R : Type} {n : Nat} (degs : List Nat) : AlgGate R n → Nat
  | .const _ => 0
  | .var _ => 1
  | .add i j => max (degs.getD i 0) (degs.getD j 0)
  | .mul i j => degs.getD i 0 + degs.getD j 0

/-- Accumulate formal syntactic degrees across a topological list of `AlgGate`s. -/
def evalGateDegs {R : Type} {n : Nat} (degs : List Nat) : List (AlgGate R n) → List Nat
  | [] => degs
  | g :: gs => evalGateDegs (degs ++ [evalGateDeg degs g]) gs

/-- Formal syntactic degree of the output wire of `C : AlgCircuit R n`. -/
def AlgCircuit.formalDegree {R : Type} {n : Nat} (C : AlgCircuit R n) : Nat :=
  (evalGateDegs [] C.gates).getD C.out 0

/-- Maximum formal syntactic degree across all gates in `C : AlgCircuit R n`. -/
def AlgCircuit.maxGateDegree {R : Type} {n : Nat} (C : AlgCircuit R n) : Nat :=
  (evalGateDegs [] C.gates).foldl max 0

private theorem evalAlgGates_length {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) (vals : List S) (gs : List (AlgGate R n)) :
    (evalAlgGates constMap varMap vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalAlgGates, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalAlgGates_append {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) (vals : List S) (gs₁ gs₂ : List (AlgGate R n)) :
    evalAlgGates constMap varMap vals (gs₁ ++ gs₂) =
      evalAlgGates constMap varMap (evalAlgGates constMap varMap vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => exact ih (vals ++ [evalAlgGate constMap varMap vals g])

private theorem evalAlgGates_prefix_getD {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (constMap : R → S) (varMap : Fin n → S) (vals : List S) (gs : List (AlgGate R n))
    (i : Nat) (hi : i < vals.length) (d : S) :
    (evalAlgGates constMap varMap vals gs).getD i d = vals.getD i d := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (vals ++ [evalAlgGate constMap varMap vals g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalAlgGates, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalGateDegs_length {R : Type} {n : Nat}
    (degs : List Nat) (gs : List (AlgGate R n)) :
    (evalGateDegs degs gs).length = degs.length + gs.length := by
  induction gs generalizing degs with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalGateDegs, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalGateDegs_append {R : Type} {n : Nat}
    (degs : List Nat) (gs₁ gs₂ : List (AlgGate R n)) :
    evalGateDegs degs (gs₁ ++ gs₂) = evalGateDegs (evalGateDegs degs gs₁) gs₂ := by
  induction gs₁ generalizing degs with
  | nil => rfl
  | cons g gs₁ ih => exact ih (degs ++ [evalGateDeg degs g])

private theorem evalGateDegs_prefix_getD {R : Type} {n : Nat}
    (degs : List Nat) (gs : List (AlgGate R n)) (i : Nat) (hi : i < degs.length) :
    (evalGateDegs degs gs).getD i 0 = degs.getD i 0 := by
  induction gs generalizing degs with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (degs ++ [evalGateDeg degs g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalGateDegs, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_snoc_self {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem map_finRange_getD {α : Type} {k : Nat} (f : Fin k → α) (v : Fin k) (d : α) :
    ((List.finRange k).map f).getD v.val d = f v := by
  have hlt : v.val < ((List.finRange k).map f).length := by simp [v.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp

private theorem map_finRange_getElem? {α : Type} {k : Nat} (f : Fin k → α) (v : Fin k) :
    let xs := (List.finRange k).map f
    xs[v.val]? = some (f v) := by
  intro xs
  have hlt : v.val < xs.length := by simp [xs, v.isLt]
  rw [List.getElem?_eq_getElem hlt]
  simp [xs]

/-- Ring homomorphisms commute with `AlgCircuit.evalHom`
(`φ (C.evalHom ι x) = C.evalHom (φ.comp ι) (φ ∘ x)`). -/
theorem AlgCircuit.map_evalHom {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {n : Nat}
    (ι : R →+* S) (φ : S →+* T) (C : AlgCircuit R n) (x : Fin n → S) :
    φ (C.evalHom ι x) = C.evalHom (φ.comp ι) (fun v => φ (x v)) := by
  have hgen : ∀ (gs : List (AlgGate R n)) (vals : List S),
      (evalAlgGates ι x vals gs).map φ =
        evalAlgGates (φ.comp ι) (fun v => φ (x v)) (vals.map φ) gs := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vals
        have hg : φ (evalAlgGate ι x vals g) =
            evalAlgGate (φ.comp ι) (fun v => φ (x v)) (vals.map φ) g := by
          have hget : ∀ k : Nat, φ (vals.getD k 0) = (vals.map φ).getD k 0 := fun k => by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
            cases vals[k]? with
            | none => exact map_zero φ
            | some v => rfl
          cases g with
          | const c => rfl
          | var v => rfl
          | add i j => dsimp only [evalAlgGate]; rw [map_add, hget i, hget j]
          | mul i j => dsimp only [evalAlgGate]; rw [map_mul, hget i, hget j]
        rw [evalAlgGates, ih, evalAlgGates, List.map_append, List.map_singleton, hg]
  unfold AlgCircuit.evalHom
  let outVals := evalAlgGates ι x [] C.gates
  have h : outVals.map φ = evalAlgGates (φ.comp ι) (fun v => φ (x v)) [] C.gates :=
    hgen C.gates []
  rw [← h]
  change φ (outVals.getD C.out 0) = (outVals.map φ).getD C.out 0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases outVals[C.out]? with
  | none => exact map_zero φ
  | some v => rfl

/-- Specializing `AlgCircuit.map_evalHom` at `ι = RingHom.id R`: any ring homomorphism `φ : R →+* S`
maps `C.eval x` to `C.evalHom φ (φ ∘ x)`. -/
theorem AlgCircuit.map_eval {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (φ : R →+* S) (C : AlgCircuit R n) (x : Fin n → R) :
    φ (C.eval x) = C.evalHom φ (fun v => φ (x v)) := by
  simpa [AlgCircuit.eval] using C.map_evalHom (RingHom.id R) φ x

/-- Universal formal polynomial equality between two algebraic circuits `C₁, C₂ : AlgCircuit R n`:
they evaluate identically across every commutative `R`-algebra `(S, ι)` and input tuple `x`. -/
def AlgCircuit.PolyEq {R : Type} [CommRing R] {n : Nat}
    (C₁ C₂ : AlgCircuit R n) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    C₁.evalHom ι x = C₂.evalHom ι x

/-- Formal polynomial zero predicate: `C` computes the zero polynomial in `R[x_0, …, x_{n-1}]`. -/
def AlgCircuit.IsZeroPoly {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S), C.evalHom ι x = 0

/-- Formal polynomial unit predicate: `C` computes the constant `1` polynomial in `R[x_0, …, x_{n-1}]`. -/
def AlgCircuit.IsOnePoly {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S), C.evalHom ι x = 1

/-- Reflexivity of `AlgCircuit.PolyEq`. -/
theorem AlgCircuit.PolyEq.refl {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n) :
    C.PolyEq C :=
  fun _ _ => rfl

/-- Symmetry of `AlgCircuit.PolyEq`. -/
theorem AlgCircuit.PolyEq.symm {R : Type} [CommRing R] {n : Nat} {C₁ C₂ : AlgCircuit R n}
    (h : C₁.PolyEq C₂) : C₂.PolyEq C₁ :=
  fun ι x => (h ι x).symm

/-- Transitivity of `AlgCircuit.PolyEq`. -/
theorem AlgCircuit.PolyEq.trans {R : Type} [CommRing R] {n : Nat} {C₁ C₂ C₃ : AlgCircuit R n}
    (h₁₂ : C₁.PolyEq C₂) (h₂₃ : C₂.PolyEq C₃) : C₁.PolyEq C₃ :=
  fun ι x => (h₁₂ ι x).trans (h₂₃ ι x)

/-- Canonical `MvPolynomial (Fin n) R` computed by an algebraic circuit `C`. -/
noncomputable def AlgCircuit.toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) : MvPolynomial (Fin n) R :=
  C.evalHom MvPolynomial.C MvPolynomial.X

/-- Evaluating `C.toMvPoly` via `MvPolynomial.eval₂Hom ι x` recovers `C.evalHom ι x` in every
commutative `R`-algebra `S`. -/
theorem AlgCircuit.eval₂Hom_toMvPoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (C : AlgCircuit R n) (x : Fin n → S) :
    (MvPolynomial.eval₂Hom ι x) C.toMvPoly = C.evalHom ι x := by
  unfold AlgCircuit.toMvPoly
  rw [C.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) MvPolynomial.X]
  have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by ext r; simp
  have hx : (fun v => (MvPolynomial.eval₂Hom ι x) (MvPolynomial.X v)) = x := by funext v; simp
  rw [hc, hx]

/-- **Equivalence of Universal `PolyEq` and `MvPolynomial` Equality:**
Two algebraic circuits satisfy `C₁.PolyEq C₂` if and only if they compute the exact same formal
multivariate polynomial in `MvPolynomial (Fin n) R`. -/
theorem AlgCircuit.polyEq_iff_toMvPoly_eq {R : Type} [CommRing R] {n : Nat}
    (C₁ C₂ : AlgCircuit R n) :
    C₁.PolyEq C₂ ↔ C₁.toMvPoly = C₂.toMvPoly := by
  constructor
  · intro h; exact h MvPolynomial.C MvPolynomial.X
  · intro h S _ ι x; rw [← C₁.eval₂Hom_toMvPoly ι x, ← C₂.eval₂Hom_toMvPoly ι x, h]

/-- `C.IsZeroPoly` holds if and only if `C.toMvPoly = 0` in `MvPolynomial (Fin n) R`. -/
theorem AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) :
    C.IsZeroPoly ↔ C.toMvPoly = 0 := by
  constructor
  · intro h; exact h MvPolynomial.C MvPolynomial.X
  · intro h S _ ι x; rw [← C.eval₂Hom_toMvPoly ι x, h, map_zero]

/-- `C.IsOnePoly` holds if and only if `C.toMvPoly = 1` in `MvPolynomial (Fin n) R`. -/
theorem AlgCircuit.isOnePoly_iff_toMvPoly_eq_one {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) :
    C.IsOnePoly ↔ C.toMvPoly = 1 := by
  constructor
  · intro h; exact h MvPolynomial.C MvPolynomial.X
  · intro h S _ ι x; rw [← C.eval₂Hom_toMvPoly ι x, h, map_one]

/-- The total degree of `C.toMvPoly` in `MvPolynomial (Fin n) R` is bounded above by the
syntactic `formalDegree` of `C`. -/
theorem AlgCircuit.totalDegree_toMvPoly_le {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) :
    C.toMvPoly.totalDegree ≤ C.formalDegree := by
  have hx_deg : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
    intro i
    by_cases h10 : (1 : R) = 0
    · have hzero : (MvPolynomial.X i : MvPolynomial (Fin n) R) = 0 := by
        rw [← one_mul (MvPolynomial.X i), ← MvPolynomial.C_1, h10, MvPolynomial.C_0, zero_mul]
      rw [hzero]; simp
    · have : Nontrivial R := ⟨⟨1, 0, h10⟩⟩
      rw [MvPolynomial.totalDegree_X]
  have hgen : ∀ (gs : List (AlgGate R n)) (vals : List (MvPolynomial (Fin n) R)) (degs : List Nat),
      vals.length = degs.length →
      (∀ k : Nat, (vals.getD k 0).totalDegree ≤ degs.getD k 0) →
      (evalAlgGates MvPolynomial.C MvPolynomial.X vals gs).length =
        (evalGateDegs degs gs).length ∧
      ∀ k : Nat,
        ((evalAlgGates MvPolynomial.C MvPolynomial.X vals gs).getD k 0).totalDegree ≤
          (evalGateDegs degs gs).getD k 0 := by
    intro gs
    induction gs with
    | nil => intro vals degs hlen hbd; exact ⟨hlen, hbd⟩
    | cons g gs ih =>
        intro vals degs hlen hbd
        let v := evalAlgGate MvPolynomial.C MvPolynomial.X vals g
        let d := evalGateDeg degs g
        have hvd : v.totalDegree ≤ d := by
          cases g with
          | const c => simp [v, d, evalAlgGate, evalGateDeg]
          | var i => simpa [v, d, evalAlgGate, evalGateDeg] using hx_deg i
          | add i j =>
              dsimp only [v, d, evalAlgGate, evalGateDeg]
              exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max (hbd i) (hbd j))
          | mul i j =>
              dsimp only [v, d, evalAlgGate, evalGateDeg]
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hbd i) (hbd j))
        apply ih (vals ++ [v]) (degs ++ [d]) (by simp [hlen])
        intro k
        by_cases hk : k < vals.length
        · have hkd : k < degs.length := hlen ▸ hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
            List.getElem?_append_left hkd]
          exact hbd k
        · by_cases hkeq : k = vals.length
          · subst hkeq
            rw [getD_snoc_self, hlen, getD_snoc_self]
            exact hvd
          · have hlen1 : (vals ++ [v]).length ≤ k := by simp; omega
            have hlen2 : (degs ++ [d]).length ≤ k := by simp [← hlen]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen1,
              List.getElem?_eq_none hlen2]
  exact (hgen C.gates [] [] rfl (fun _ => by simp)).2 C.out

/-! ### Monotone Straight-Line DAG Builder (`AlgBuilder`) & Compositional DAG Substitution -/

-- Remap a local gate wire `w` at gate index `localIdx`, routing out-of-bounds wires to wire `0`.
private def remapLocalWire (offset localIdx w : Nat) : Nat :=
  if w < localIdx then offset + w else 0

-- Translate gates of a `k`-variable circuit into an `n`-variable builder at `offset`.
private def substOuterGates {R : Type} {k : Nat} (n : Nat) (subWires : List Nat) (offset : Nat) :
    Nat → List (AlgGate R k) → List (AlgGate R n)
  | _, [] => []
  | idx, g :: gs =>
      let g' : AlgGate R n := match g with
        | .const c => .const c
        | .var v => .add (subWires.getD v.val 0) 0
        | .add i j => .add (remapLocalWire offset idx i) (remapLocalWire offset idx j)
        | .mul i j => .mul (remapLocalWire offset idx i) (remapLocalWire offset idx j)
      g' :: substOuterGates n subWires offset (idx + 1) gs

private theorem substOuterGates_length {R : Type} {k : Nat} (n : Nat)
    (subWires : List Nat) (offset idx : Nat) (gs : List (AlgGate R k)) :
    (substOuterGates n subWires offset idx gs).length = gs.length := by
  induction gs generalizing idx with
  | nil => rfl
  | cons _ gs ih => simp [substOuterGates, ih]

private theorem substOuterGates_eval {R S : Type} [CommRing R] [CommRing S] {k n : Nat}
    (ι : R →+* S) (x : Fin n → S) (subWires : List Nat) (y : Fin k → S)
    (prefixVals localVals : List S)
    (h1 : 1 ≤ prefixVals.length)
    (h0 : prefixVals.getD 0 0 = 0)
    (hsub_lt : ∀ v : Fin k, subWires.getD v.val 0 < prefixVals.length)
    (hsub : ∀ v : Fin k, prefixVals.getD (subWires.getD v.val 0) 0 = y v)
    (gs : List (AlgGate R k)) :
    evalAlgGates ι x (prefixVals ++ localVals)
        (substOuterGates n subWires prefixVals.length localVals.length gs) =
      prefixVals ++ evalAlgGates ι y localVals gs := by
  induction gs generalizing localVals with
  | nil => rfl
  | cons g gs ih =>
      have hwire : ∀ w : Nat,
          (prefixVals ++ localVals).getD
            (remapLocalWire prefixVals.length localVals.length w) 0 =
          localVals.getD w 0 := fun w => by
        unfold remapLocalWire
        by_cases hw : w < localVals.length
        · simp only [hw, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right prefixVals.length w),
            Nat.add_sub_cancel_left]
        · have hge : localVals.length ≤ w := by omega
          simp only [hw, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
            ← List.getD_eq_getElem?_getD, h0, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hge, Option.getD_none]
      have hgate :
          evalAlgGate ι x (prefixVals ++ localVals)
            (match g with
             | .const c => .const c
             | .var v => .add (subWires.getD v.val 0) 0
             | .add i j =>
                 .add (remapLocalWire prefixVals.length localVals.length i)
                      (remapLocalWire prefixVals.length localVals.length j)
             | .mul i j =>
                 .mul (remapLocalWire prefixVals.length localVals.length i)
                      (remapLocalWire prefixVals.length localVals.length j)) =
          evalAlgGate ι y localVals g := by
        cases g with
        | const _ => rfl
        | var v =>
            dsimp only [evalAlgGate]
            have hlt := hsub_lt v
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              ← List.getD_eq_getElem?_getD, hsub v, List.getD_eq_getElem?_getD,
              List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD, h0, add_zero]
        | add i j => dsimp only [evalAlgGate]; rw [hwire i, hwire j]
        | mul i j => dsimp only [evalAlgGate]; rw [hwire i, hwire j]
      dsimp only [substOuterGates, evalAlgGates]
      rw [hgate, List.append_assoc]
      have hlen : localVals.length + 1 =
          (localVals ++ [evalAlgGate ι y localVals g]).length := by simp
      rw [hlen]
      exact ih (localVals ++ [evalAlgGate ι y localVals g])

private theorem substOuterGates_deg {R : Type} {k : Nat} (n : Nat)
    (subWires : List Nat) (Dmax : Nat) (prefixDegs localDegs outerDegs : List Nat)
    (h1 : 1 ≤ prefixDegs.length)
    (h0 : prefixDegs.getD 0 0 = 0)
    (hsub_lt : ∀ v : Fin k, subWires.getD v.val 0 < prefixDegs.length)
    (hsub_deg : ∀ v : Fin k, prefixDegs.getD (subWires.getD v.val 0) 0 ≤ Dmax)
    (hlen : localDegs.length = outerDegs.length)
    (hbd : ∀ idx : Nat, localDegs.getD idx 0 ≤ outerDegs.getD idx 0 * Dmax)
    (gs : List (AlgGate R k)) :
    (evalGateDegs (prefixDegs ++ localDegs)
        (substOuterGates n subWires prefixDegs.length localDegs.length gs)).length =
      prefixDegs.length + (evalGateDegs outerDegs gs).length ∧
    ∀ idx : Nat,
      (evalGateDegs (prefixDegs ++ localDegs)
          (substOuterGates n subWires prefixDegs.length localDegs.length gs)).getD
        (prefixDegs.length + idx) 0 ≤
      (evalGateDegs outerDegs gs).getD idx 0 * Dmax := by
  induction gs generalizing localDegs outerDegs with
  | nil =>
      refine ⟨by simp [substOuterGates, evalGateDegs, hlen], fun idx => ?_⟩
      dsimp only [substOuterGates, evalGateDegs]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right prefixDegs.length idx),
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact hbd idx
  | cons g gs ih =>
      let g' : AlgGate R n := match g with
        | .const c => .const c
        | .var v => .add (subWires.getD v.val 0) 0
        | .add i j =>
            .add (remapLocalWire prefixDegs.length localDegs.length i)
                 (remapLocalWire prefixDegs.length localDegs.length j)
        | .mul i j =>
            .mul (remapLocalWire prefixDegs.length localDegs.length i)
                 (remapLocalWire prefixDegs.length localDegs.length j)
      let dL := evalGateDeg (prefixDegs ++ localDegs) g'
      let dO := evalGateDeg outerDegs g
      have hwire : ∀ w : Nat,
          (prefixDegs ++ localDegs).getD
            (remapLocalWire prefixDegs.length localDegs.length w) 0 ≤
          outerDegs.getD w 0 * Dmax := fun w => by
        unfold remapLocalWire
        by_cases hw : w < localDegs.length
        · simp only [hw, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_add_right prefixDegs.length w),
            Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
          exact hbd w
        · simp only [hw, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
            ← List.getD_eq_getElem?_getD, h0]
          exact Nat.zero_le _
      have hd_le : dL ≤ dO * Dmax := by
        cases g with
        | const _ => simp [dL, dO, g', evalGateDeg]
        | var v =>
            dsimp only [dL, dO, g', evalGateDeg]
            have hlt := hsub_lt v
            have h1w : (prefixDegs ++ localDegs).getD (subWires.getD v.val 0) 0 =
                prefixDegs.getD (subWires.getD v.val 0) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                ← List.getD_eq_getElem?_getD]
            have h2w : (prefixDegs ++ localDegs).getD 0 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
                ← List.getD_eq_getElem?_getD, h0]
            rw [h1w, h2w, Nat.max_zero, Nat.one_mul]
            exact hsub_deg v
        | add i j =>
            dsimp only [dL, dO, g', evalGateDeg]
            refine Nat.max_le.mpr ⟨?_, ?_⟩
            · exact Nat.le_trans (hwire i) (Nat.mul_le_mul_right Dmax (Nat.le_max_left _ _))
            · exact Nat.le_trans (hwire j) (Nat.mul_le_mul_right Dmax (Nat.le_max_right _ _))
        | mul i j =>
            dsimp only [dL, dO, g', evalGateDeg]
            rw [Nat.add_mul]
            exact Nat.add_le_add (hwire i) (hwire j)
      have hstep := ih (localDegs ++ [dL]) (outerDegs ++ [dO]) (by simp [hlen]) (fun idx => by
        by_cases hk : idx < localDegs.length
        · have hko : idx < outerDegs.length := hlen ▸ hk
          have h1w : (localDegs ++ [dL]).getD idx 0 = localDegs.getD idx 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
          have h2w : (outerDegs ++ [dO]).getD idx 0 = outerDegs.getD idx 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hko, ← List.getD_eq_getElem?_getD]
          rw [h1w, h2w]
          exact hbd idx
        · by_cases hkeq : idx = localDegs.length
          · subst hkeq
            rw [getD_snoc_self, hlen, getD_snoc_self]
            exact hd_le
          · have hge1 : (localDegs ++ [dL]).length ≤ idx := by simp; omega
            have hge2 : (outerDegs ++ [dO]).length ≤ idx := by simp [← hlen]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
              List.getElem?_eq_none hge2])
      have hlen_step : (localDegs ++ [dL]).length = localDegs.length + 1 := by simp
      rw [← List.append_assoc, hlen_step] at hstep
      exact hstep

/-- Monotone straight-line DAG builder over `R` and `n` variables, always initialized with
wire `0 = 0`, wire `1 = 1`, and wire `2 = -1` for constant-overhead algebraic sharing. -/
structure AlgBuilder (R : Type) (n : Nat) where
  gates : List (AlgGate R n)

/-- Initial `AlgBuilder R n` containing `[.const 0, .const 1, .const (-1)]` at wires `0, 1, 2`. -/
def AlgBuilder.init (R : Type) [CommRing R] (n : Nat) : AlgBuilder R n :=
  { gates := [.const 0, .const 1, .const (-1)] }

/-- Prefix relation on `AlgBuilder`: `b₁.IsPrefix b₂` means `b₂.gates` extends `b₁.gates`. -/
def AlgBuilder.IsPrefix {R : Type} {n : Nat} (b₁ b₂ : AlgBuilder R n) : Prop :=
  ∃ extra : List (AlgGate R n), b₂.gates = b₁.gates ++ extra

/-- Standard invariant on an `AlgBuilder`: starts with `[0, 1, -1]` at wires `0, 1, 2`. -/
def AlgBuilder.Seeded {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n) : Prop :=
  (AlgBuilder.init R n).IsPrefix b

/-- Evaluate wire `w` of builder `b` in commutative `R`-algebra `(S, ι)` at `x`. -/
def AlgBuilder.evalWire {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (ι : R →+* S) (x : Fin n → S) (w : Nat) : S :=
  (evalAlgGates ι x [] b.gates).getD w 0

/-- Formal syntactic degree of wire `w` in builder `b`. -/
def AlgBuilder.wireDeg {R : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat) : Nat :=
  (evalGateDegs [] b.gates).getD w 0

/-- Finalize builder `b` at output wire `w` as an `AlgCircuit R n`. -/
def AlgBuilder.toCircuit {R : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat) : AlgCircuit R n :=
  { gates := b.gates, out := w }

/-- Evaluating `(b.toCircuit w).evalHom ι x` equals `b.evalWire ι x w`. -/
@[simp] theorem AlgBuilder.evalHom_toCircuit {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (w : Nat) (ι : R →+* S) (x : Fin n → S) :
    (b.toCircuit w).evalHom ι x = b.evalWire ι x w := rfl

/-- Formal degree of `b.toCircuit w` equals `b.wireDeg w`. -/
@[simp] theorem AlgBuilder.formalDegree_toCircuit {R : Type} {n : Nat}
    (b : AlgBuilder R n) (w : Nat) :
    (b.toCircuit w).formalDegree = b.wireDeg w := rfl

/-- Reflexivity of `AlgBuilder.IsPrefix`. -/
theorem AlgBuilder.IsPrefix.refl {R : Type} {n : Nat} (b : AlgBuilder R n) : b.IsPrefix b :=
  ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `AlgBuilder.IsPrefix`. -/
theorem AlgBuilder.IsPrefix.trans {R : Type} {n : Nat} {b₁ b₂ b₃ : AlgBuilder R n}
    (h₁₂ : b₁.IsPrefix b₂) (h₂₃ : b₂.IsPrefix b₃) : b₁.IsPrefix b₃ := by
  obtain ⟨e₁, he₁⟩ := h₁₂
  obtain ⟨e₂, he₂⟩ := h₂₃
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

/-- `AlgBuilder.IsPrefix` preserves `Seeded`. -/
theorem AlgBuilder.Seeded.mono {R : Type} [CommRing R] {n : Nat} {b₁ b₂ : AlgBuilder R n}
    (h : b₁.Seeded) (hp : b₁.IsPrefix b₂) : b₂.Seeded :=
  AlgBuilder.IsPrefix.trans h hp

/-- `AlgBuilder.init R n` is seeded and has `3` gates. -/
theorem AlgBuilder.init_seeded (R : Type) [CommRing R] (n : Nat) :
    (AlgBuilder.init R n).Seeded ∧ (AlgBuilder.init R n).gates.length = 3 :=
  ⟨AlgBuilder.IsPrefix.refl _, rfl⟩

/-- `AlgBuilder.IsPrefix` is monotone in gate length. -/
theorem AlgBuilder.IsPrefix.length_le {R : Type} {n : Nat} {b₁ b₂ : AlgBuilder R n}
    (hp : b₁.IsPrefix b₂) : b₁.gates.length ≤ b₂.gates.length := by
  obtain ⟨e, he⟩ := hp; rw [he, List.length_append]; omega

/-- Any wire `w < b₁.gates.length` keeps its exact `evalWire` value in any extension `b₂`. -/
theorem AlgBuilder.IsPrefix.evalWire_eq {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b₁ b₂ : AlgBuilder R n} (hp : b₁.IsPrefix b₂) {w : Nat} (hw : w < b₁.gates.length)
    (ι : R →+* S) (x : Fin n → S) :
    b₂.evalWire ι x w = b₁.evalWire ι x w := by
  obtain ⟨e, he⟩ := hp
  unfold AlgBuilder.evalWire
  rw [he, evalAlgGates_append]
  apply evalAlgGates_prefix_getD
  rw [evalAlgGates_length]; simp; exact hw

/-- Any wire `w < b₁.gates.length` keeps its exact `wireDeg` in any extension `b₂`. -/
theorem AlgBuilder.IsPrefix.wireDeg_eq {R : Type} {n : Nat}
    {b₁ b₂ : AlgBuilder R n} (hp : b₁.IsPrefix b₂) {w : Nat} (hw : w < b₁.gates.length) :
    b₂.wireDeg w = b₁.wireDeg w := by
  obtain ⟨e, he⟩ := hp
  unfold AlgBuilder.wireDeg
  rw [he, evalGateDegs_append]
  apply evalGateDegs_prefix_getD
  rw [evalGateDegs_length]; simp; exact hw

/-- Seeded wire values: wire `0` is `0`, wire `1` is `1`, and wire `2` is `-1` (each of degree `0`). -/
theorem AlgBuilder.Seeded.base_wires {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (ι : R →+* S) (x : Fin n → S) :
    3 ≤ b.gates.length ∧
    b.evalWire ι x 0 = 0 ∧ b.evalWire ι x 1 = 1 ∧ b.evalWire ι x 2 = -1 ∧
    b.wireDeg 0 = 0 ∧ b.wireDeg 1 = 0 ∧ b.wireDeg 2 = 0 := by
  have hi0 : 0 < (AlgBuilder.init R n).gates.length := by simp [AlgBuilder.init]
  have hi1 : 1 < (AlgBuilder.init R n).gates.length := by simp [AlgBuilder.init]
  have hi2 : 2 < (AlgBuilder.init R n).gates.length := by simp [AlgBuilder.init]
  refine ⟨by have := hs.length_le; simpa [AlgBuilder.init] using this, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs.evalWire_eq hi0 ι x]; simp [AlgBuilder.init, AlgBuilder.evalWire, evalAlgGates, evalAlgGate]
  · rw [hs.evalWire_eq hi1 ι x]; simp [AlgBuilder.init, AlgBuilder.evalWire, evalAlgGates, evalAlgGate]
  · rw [hs.evalWire_eq hi2 ι x]; simp [AlgBuilder.init, AlgBuilder.evalWire, evalAlgGates, evalAlgGate]
  · rw [hs.wireDeg_eq hi0]; rfl
  · rw [hs.wireDeg_eq hi1]; rfl
  · rw [hs.wireDeg_eq hi2]; rfl

/-- Append a single gate `g` to `b`, returning the extended builder and the new output wire. -/
def AlgBuilder.push {R : Type} {n : Nat} (b : AlgBuilder R n) (g : AlgGate R n) :
    AlgBuilder R n × Nat :=
  ({ gates := b.gates ++ [g] }, b.gates.length)

private theorem AlgBuilder.push_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (g : AlgGate R n) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.push g).1 ∧
    (b.push g).1.gates.length = b.gates.length + 1 ∧
    (b.push g).2 < (b.push g).1.gates.length ∧
    (b.push g).1.evalWire ι x (b.push g).2 = evalAlgGate ι x (evalAlgGates ι x [] b.gates) g ∧
    (b.push g).1.wireDeg (b.push g).2 = evalGateDeg (evalGateDegs [] b.gates) g := by
  dsimp only [AlgBuilder.push]
  refine ⟨⟨[g], rfl⟩, by simp, by simp, ?_, ?_⟩
  · unfold AlgBuilder.evalWire
    rw [evalAlgGates_append, evalAlgGates, evalAlgGates]
    have hlen : (evalAlgGates ι x [] b.gates).length = b.gates.length := by
      simp [evalAlgGates_length]
    rw [← hlen, getD_snoc_self]
  · unfold AlgBuilder.wireDeg
    rw [evalGateDegs_append, evalGateDegs, evalGateDegs]
    have hlen : (evalGateDegs [] b.gates).length = b.gates.length := by
      simp [evalGateDegs_length]
    rw [← hlen, getD_snoc_self]

/-- Emit constant `c : R` in `1` gate. -/
def AlgBuilder.emitConst {R : Type} {n : Nat} (b : AlgBuilder R n) (c : R) :
    AlgBuilder R n × Nat :=
  b.push (.const c)

/-- Emit variable `v : Fin n` in `1` gate. -/
def AlgBuilder.emitVar {R : Type} {n : Nat} (b : AlgBuilder R n) (v : Fin n) :
    AlgBuilder R n × Nat :=
  b.push (.var v)

/-- Emit sum `w₁ + w₂` in `1` gate. -/
def AlgBuilder.emitAdd {R : Type} {n : Nat} (b : AlgBuilder R n) (w₁ w₂ : Nat) :
    AlgBuilder R n × Nat :=
  b.push (.add w₁ w₂)

/-- Emit product `w₁ * w₂` in `1` gate. -/
def AlgBuilder.emitMul {R : Type} {n : Nat} (b : AlgBuilder R n) (w₁ w₂ : Nat) :
    AlgBuilder R n × Nat :=
  b.push (.mul w₁ w₂)

/-- Emit negation `-w` in `1` gate (`(-1) * w`, using seeded wire `2 = -1`). -/
def AlgBuilder.emitNeg {R : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat) :
    AlgBuilder R n × Nat :=
  b.push (.mul 2 w)

/-- Emit difference `w₁ - w₂` in `2` gates (`w₁ + (-1) * w₂`). -/
def AlgBuilder.emitSub {R : Type} {n : Nat} (b : AlgBuilder R n) (w₁ w₂ : Nat) :
    AlgBuilder R n × Nat :=
  let s1 := b.emitNeg w₂
  s1.1.emitAdd w₁ s1.2

/-- Emit `1 - w` in `2` gates (using seeded wire `1 = 1`). -/
def AlgBuilder.emitOneSub {R : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat) :
    AlgBuilder R n × Nat :=
  b.emitSub 1 w

/-- Emit Boolean idempotence defect `w ^ 2 - w` in `3` gates. -/
def AlgBuilder.emitSqSub {R : Type} {n : Nat} (b : AlgBuilder R n) (w : Nat) :
    AlgBuilder R n × Nat :=
  let s1 := b.emitMul w w
  s1.1.emitSub s1.2 w

/-- Emit the sum of a list of wires in `ws.length` gates (empty list returns wire `0`). -/
def AlgBuilder.emitSum {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List Nat → AlgBuilder R n × Nat
  | [] => (b, 0)
  | [w] => b.emitAdd w 0
  | w :: ws =>
      let s1 := b.emitSum ws
      s1.1.emitAdd w s1.2

/-- Emit the product of a list of wires in `ws.length` gates (empty list returns wire `1`). -/
def AlgBuilder.emitProd {R : Type} {n : Nat} (b : AlgBuilder R n) :
    List Nat → AlgBuilder R n × Nat
  | [] => (b, 1)
  | [w] => b.emitMul w 1
  | w :: ws =>
      let s1 := b.emitProd ws
      s1.1.emitMul w s1.2

/-- Embed an existing circuit `C : AlgCircuit R k` onto seeded builder `b : AlgBuilder R n` by
mapping each input variable `v : Fin k` of `C` to ambient wire `varWires v` (`< b.gates.length`),
adding `C.numGates` gates. -/
def AlgBuilder.embedCircuit {R : Type} {k n : Nat} (b : AlgBuilder R n)
    (C : AlgCircuit R k) (varWires : Fin k → Nat) : AlgBuilder R n × Nat :=
  let subList := (List.finRange k).map varWires
  let off := b.gates.length
  let newGates := b.gates ++ substOuterGates n subList off 0 C.gates
  let outW := if C.out < C.gates.length then off + C.out else 0
  ({ gates := newGates }, outW)

/-- Specification of `AlgBuilder.emitConst`. -/
theorem AlgBuilder.emitConst_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (c : R) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitConst c).1 ∧
    (b.emitConst c).1.gates.length = b.gates.length + 1 ∧
    (b.emitConst c).2 < (b.emitConst c).1.gates.length ∧
    (b.emitConst c).1.evalWire ι x (b.emitConst c).2 = ι c ∧
    (b.emitConst c).1.wireDeg (b.emitConst c).2 = 0 :=
  b.push_spec (.const c) ι x

/-- Specification of `AlgBuilder.emitVar`. -/
theorem AlgBuilder.emitVar_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (v : Fin n) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitVar v).1 ∧
    (b.emitVar v).1.gates.length = b.gates.length + 1 ∧
    (b.emitVar v).2 < (b.emitVar v).1.gates.length ∧
    (b.emitVar v).1.evalWire ι x (b.emitVar v).2 = x v ∧
    (b.emitVar v).1.wireDeg (b.emitVar v).2 = 1 :=
  b.push_spec (.var v) ι x

/-- Specification of `AlgBuilder.emitAdd`. -/
theorem AlgBuilder.emitAdd_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (w₁ w₂ : Nat) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitAdd w₁ w₂).1 ∧
    (b.emitAdd w₁ w₂).1.gates.length = b.gates.length + 1 ∧
    (b.emitAdd w₁ w₂).2 < (b.emitAdd w₁ w₂).1.gates.length ∧
    (b.emitAdd w₁ w₂).1.evalWire ι x (b.emitAdd w₁ w₂).2 =
      b.evalWire ι x w₁ + b.evalWire ι x w₂ ∧
    (b.emitAdd w₁ w₂).1.wireDeg (b.emitAdd w₁ w₂).2 =
      max (b.wireDeg w₁) (b.wireDeg w₂) :=
  b.push_spec (.add w₁ w₂) ι x

/-- Specification of `AlgBuilder.emitMul`. -/
theorem AlgBuilder.emitMul_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) (w₁ w₂ : Nat) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitMul w₁ w₂).1 ∧
    (b.emitMul w₁ w₂).1.gates.length = b.gates.length + 1 ∧
    (b.emitMul w₁ w₂).2 < (b.emitMul w₁ w₂).1.gates.length ∧
    (b.emitMul w₁ w₂).1.evalWire ι x (b.emitMul w₁ w₂).2 =
      b.evalWire ι x w₁ * b.evalWire ι x w₂ ∧
    (b.emitMul w₁ w₂).1.wireDeg (b.emitMul w₁ w₂).2 =
      b.wireDeg w₁ + b.wireDeg w₂ :=
  b.push_spec (.mul w₁ w₂) ι x

/-- Specification of `AlgBuilder.emitNeg` on a seeded builder. -/
theorem AlgBuilder.emitNeg_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (w : Nat) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitNeg w).1 ∧
    (b.emitNeg w).1.gates.length = b.gates.length + 1 ∧
    (b.emitNeg w).2 < (b.emitNeg w).1.gates.length ∧
    (b.emitNeg w).1.evalWire ι x (b.emitNeg w).2 = -b.evalWire ι x w ∧
    (b.emitNeg w).1.wireDeg (b.emitNeg w).2 = b.wireDeg w := by
  have hb := hs.base_wires ι x
  have hp := b.push_spec (.mul 2 w) ι x
  dsimp only [AlgBuilder.emitNeg]
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, ?_⟩
  · rw [hp.2.2.2.1]; dsimp only [evalAlgGate]
    change b.evalWire ι x 2 * b.evalWire ι x w = _
    rw [hb.2.2.2.1, neg_one_mul]
  · rw [hp.2.2.2.2]; dsimp only [evalGateDeg]
    change b.wireDeg 2 + b.wireDeg w = _
    rw [hb.2.2.2.2.2.2, Nat.zero_add]

/-- Specification of `AlgBuilder.emitSub` on a seeded builder (`w₁ < b.gates.length`). -/
theorem AlgBuilder.emitSub_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) {w₁ : Nat} (hw₁ : w₁ < b.gates.length) (w₂ : Nat)
    (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitSub w₁ w₂).1 ∧
    (b.emitSub w₁ w₂).1.gates.length = b.gates.length + 2 ∧
    (b.emitSub w₁ w₂).2 < (b.emitSub w₁ w₂).1.gates.length ∧
    (b.emitSub w₁ w₂).1.evalWire ι x (b.emitSub w₁ w₂).2 =
      b.evalWire ι x w₁ - b.evalWire ι x w₂ ∧
    (b.emitSub w₁ w₂).1.wireDeg (b.emitSub w₁ w₂).2 =
      max (b.wireDeg w₁) (b.wireDeg w₂) := by
  dsimp only [AlgBuilder.emitSub]
  have hn := AlgBuilder.emitNeg_spec hs w₂ ι x
  have ha := AlgBuilder.emitAdd_spec (b.emitNeg w₂).1 w₁ (b.emitNeg w₂).2 ι x
  refine ⟨hn.1.trans ha.1, by rw [ha.2.1, hn.2.1], ha.2.2.1, ?_, ?_⟩
  · rw [ha.2.2.2.1, hn.1.evalWire_eq hw₁, hn.2.2.2.1, sub_eq_add_neg]
  · rw [ha.2.2.2.2, hn.1.wireDeg_eq hw₁, hn.2.2.2.2]

/-- Specification of `AlgBuilder.emitOneSub` on a seeded builder (`1 - w`). -/
theorem AlgBuilder.emitOneSub_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (w : Nat) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitOneSub w).1 ∧
    (b.emitOneSub w).1.gates.length = b.gates.length + 2 ∧
    (b.emitOneSub w).2 < (b.emitOneSub w).1.gates.length ∧
    (b.emitOneSub w).1.evalWire ι x (b.emitOneSub w).2 = 1 - b.evalWire ι x w ∧
    (b.emitOneSub w).1.wireDeg (b.emitOneSub w).2 = b.wireDeg w := by
  have hb := hs.base_wires ι x
  have hsub := AlgBuilder.emitSub_spec hs (w₁ := 1) (by have := hb.1; omega) w ι x
  dsimp only [AlgBuilder.emitOneSub]
  refine ⟨hsub.1, hsub.2.1, hsub.2.2.1, ?_, ?_⟩
  · rw [hsub.2.2.2.1, hb.2.2.1]
  · rw [hsub.2.2.2.2, hb.2.2.2.2.2.1, Nat.zero_max]

/-- Specification of `AlgBuilder.emitSqSub` on a seeded builder (`w ^ 2 - w`). -/
theorem AlgBuilder.emitSqSub_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) {w : Nat} (hw : w < b.gates.length)
    (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.emitSqSub w).1 ∧
    (b.emitSqSub w).1.gates.length = b.gates.length + 3 ∧
    (b.emitSqSub w).2 < (b.emitSqSub w).1.gates.length ∧
    (b.emitSqSub w).1.evalWire ι x (b.emitSqSub w).2 =
      b.evalWire ι x w ^ 2 - b.evalWire ι x w ∧
    (b.emitSqSub w).1.wireDeg (b.emitSqSub w).2 = 2 * b.wireDeg w := by
  dsimp only [AlgBuilder.emitSqSub]
  have hm := b.emitMul_spec w w ι x
  have hs₁ : (b.emitMul w w).1.Seeded := hs.mono hm.1
  have hsub := AlgBuilder.emitSub_spec hs₁ hm.2.2.1 w ι x
  refine ⟨hm.1.trans hsub.1, by rw [hsub.2.1, hm.2.1], hsub.2.2.1, ?_, ?_⟩
  · rw [hsub.2.2.2.1, hm.2.2.2.1, hm.1.evalWire_eq hw]; ring
  · rw [hsub.2.2.2.2, hm.2.2.2.2, hm.1.wireDeg_eq hw]; omega

/-- Specification of `AlgBuilder.emitSum` on a seeded builder when all wires in `ws` are `< b.gates.length`. -/
theorem AlgBuilder.emitSum_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat} :
    ∀ (ws : List Nat) {b : AlgBuilder R n} (hs : b.Seeded)
      (hws : ∀ w ∈ ws, w < b.gates.length) (ι : R →+* S) (x : Fin n → S),
      b.IsPrefix (b.emitSum ws).1 ∧
      (b.emitSum ws).1.gates.length = b.gates.length + ws.length ∧
      (b.emitSum ws).2 < (b.emitSum ws).1.gates.length ∧
      (b.emitSum ws).1.evalWire ι x (b.emitSum ws).2 = (ws.map (b.evalWire ι x)).sum ∧
      ∀ D : Nat, (∀ w ∈ ws, b.wireDeg w ≤ D) → (b.emitSum ws).1.wireDeg (b.emitSum ws).2 ≤ D
  | [], b, hs, _, ι, x => by
      have hb := hs.base_wires ι x
      dsimp only [AlgBuilder.emitSum, List.length_nil]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, by have := hb.1; omega,
        by simp [hb.2.1], fun D _ => by rw [hb.2.2.2.2.1]; exact Nat.zero_le D⟩
  | [w], b, hs, _, ι, x => by
      have hb := hs.base_wires ι x
      have ha := b.emitAdd_spec w 0 ι x
      dsimp only [AlgBuilder.emitSum]
      refine ⟨ha.1, ha.2.1, ha.2.2.1, ?_, fun D hD => ?_⟩
      · rw [ha.2.2.2.1, hb.2.1]; simp
      · rw [ha.2.2.2.2, hb.2.2.2.2.1, Nat.max_zero]
        exact hD w List.mem_cons_self
  | w₁ :: w₂ :: ws, b, hs, hws, ι, x => by
      dsimp only [AlgBuilder.emitSum]
      have hih := AlgBuilder.emitSum_spec (w₂ :: ws) hs
        (fun u hu => hws u (List.mem_cons_of_mem w₁ hu)) ι x
      have ha := (b.emitSum (w₂ :: ws)).1.emitAdd_spec w₁ (b.emitSum (w₂ :: ws)).2 ι x
      have hw₁_lt : w₁ < b.gates.length := hws w₁ List.mem_cons_self
      refine ⟨hih.1.trans ha.1,
        by rw [ha.2.1, hih.2.1]; simp only [List.length_cons]; omega,
        ha.2.2.1, ?_, fun D hD => ?_⟩
      · rw [ha.2.2.2.1, hih.1.evalWire_eq hw₁_lt, hih.2.2.2.1]
        change b.evalWire ι x w₁ + (List.map (b.evalWire ι x) (w₂ :: ws)).sum =
          (b.evalWire ι x w₁ :: List.map (b.evalWire ι x) (w₂ :: ws)).sum
        rw [List.sum_cons]
      · rw [ha.2.2.2.2, hih.1.wireDeg_eq hw₁_lt]
        exact Nat.max_le.mpr ⟨hD w₁ List.mem_cons_self,
          hih.2.2.2.2 D (fun u hu => hD u (List.mem_cons_of_mem w₁ hu))⟩

/-- Specification of `AlgBuilder.emitProd` on a seeded builder when all wires in `ws` are `< b.gates.length`. -/
theorem AlgBuilder.emitProd_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat} :
    ∀ (ws : List Nat) {b : AlgBuilder R n} (hs : b.Seeded)
      (hws : ∀ w ∈ ws, w < b.gates.length) (ι : R →+* S) (x : Fin n → S),
      b.IsPrefix (b.emitProd ws).1 ∧
      (b.emitProd ws).1.gates.length = b.gates.length + ws.length ∧
      (b.emitProd ws).2 < (b.emitProd ws).1.gates.length ∧
      (b.emitProd ws).1.evalWire ι x (b.emitProd ws).2 = (ws.map (b.evalWire ι x)).prod ∧
      ∀ d : Nat, (∀ w ∈ ws, b.wireDeg w ≤ d) →
        (b.emitProd ws).1.wireDeg (b.emitProd ws).2 ≤ ws.length * d
  | [], b, hs, _, ι, x => by
      have hb := hs.base_wires ι x
      dsimp only [AlgBuilder.emitProd, List.length_nil]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, by have := hb.1; omega,
        by simp [hb.2.2.1], fun _ _ => by rw [hb.2.2.2.2.2.1]; exact Nat.zero_le _⟩
  | [w], b, hs, _, ι, x => by
      have hb := hs.base_wires ι x
      have hm := b.emitMul_spec w 1 ι x
      dsimp only [AlgBuilder.emitProd]
      refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_, fun d hd => ?_⟩
      · rw [hm.2.2.2.1, hb.2.2.1]; simp
      · rw [hm.2.2.2.2, hb.2.2.2.2.2.1, Nat.add_zero, List.length_singleton, Nat.one_mul]
        exact hd w List.mem_cons_self
  | w₁ :: w₂ :: ws, b, hs, hws, ι, x => by
      dsimp only [AlgBuilder.emitProd]
      have hih := AlgBuilder.emitProd_spec (w₂ :: ws) hs
        (fun u hu => hws u (List.mem_cons_of_mem w₁ hu)) ι x
      have hm := (b.emitProd (w₂ :: ws)).1.emitMul_spec w₁ (b.emitProd (w₂ :: ws)).2 ι x
      have hw₁_lt : w₁ < b.gates.length := hws w₁ List.mem_cons_self
      refine ⟨hih.1.trans hm.1,
        by rw [hm.2.1, hih.2.1]; simp only [List.length_cons]; omega,
        hm.2.2.1, ?_, fun d hd => ?_⟩
      · rw [hm.2.2.2.1, hih.1.evalWire_eq hw₁_lt, hih.2.2.2.1]
        change b.evalWire ι x w₁ * (List.map (b.evalWire ι x) (w₂ :: ws)).prod =
          (b.evalWire ι x w₁ :: List.map (b.evalWire ι x) (w₂ :: ws)).prod
        rw [List.prod_cons]
      · rw [hm.2.2.2.2, hih.1.wireDeg_eq hw₁_lt]
        have hrhs : (w₁ :: w₂ :: ws).length * d = d + (w₂ :: ws).length * d := by
          rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
        rw [hrhs]
        exact Nat.add_le_add (hd w₁ List.mem_cons_self)
          (hih.2.2.2.2 d (fun u hu => hd u (List.mem_cons_of_mem w₁ hu)))

/-- Specification of `AlgBuilder.embedCircuit` on a seeded builder. -/
theorem AlgBuilder.embedCircuit_spec {R S : Type} [CommRing R] [CommRing S] {k n : Nat}
    {b : AlgBuilder R n} (hs : b.Seeded) (C : AlgCircuit R k) (varWires : Fin k → Nat)
    (hvars : ∀ v : Fin k, varWires v < b.gates.length) (ι : R →+* S) (x : Fin n → S) :
    b.IsPrefix (b.embedCircuit C varWires).1 ∧
    (b.embedCircuit C varWires).1.gates.length = b.gates.length + C.numGates ∧
    (b.embedCircuit C varWires).2 < (b.embedCircuit C varWires).1.gates.length ∧
    (b.embedCircuit C varWires).1.evalWire ι x (b.embedCircuit C varWires).2 =
      C.evalHom ι (fun v => b.evalWire ι x (varWires v)) ∧
    ∀ Dmax : Nat, (∀ v : Fin k, b.wireDeg (varWires v) ≤ Dmax) →
      (b.embedCircuit C varWires).1.wireDeg (b.embedCircuit C varWires).2 ≤
        C.formalDegree * Dmax := by
  have hb := hs.base_wires ι x
  have hb_len : 3 ≤ b.gates.length := hb.1
  let subList := (List.finRange k).map varWires
  let pVals := evalAlgGates ι x [] b.gates
  have hpVals_len : pVals.length = b.gates.length := by simp [pVals, evalAlgGates_length]
  have hp1 : 1 ≤ pVals.length := by omega
  have hp0 : pVals.getD 0 0 = 0 := hb.2.1
  have hsub_get : ∀ v : Fin k, subList.getD v.val 0 = varWires v := fun v =>
    map_finRange_getD varWires v 0
  have hsub_lt : ∀ v : Fin k, subList.getD v.val 0 < pVals.length := fun v => by
    rw [hsub_get v, hpVals_len]; exact hvars v
  have hsub_val : ∀ v : Fin k, pVals.getD (subList.getD v.val 0) 0 =
      b.evalWire ι x (varWires v) := fun v => by
    rw [hsub_get v]; rfl
  dsimp only [AlgBuilder.embedCircuit]
  have hslen : (substOuterGates n subList b.gates.length 0 C.gates).length = C.gates.length :=
    substOuterGates_length n subList b.gates.length 0 C.gates
  refine ⟨⟨substOuterGates n subList b.gates.length 0 C.gates, rfl⟩,
    by rw [List.length_append, substOuterGates_length]; rfl, ?_, ?_, fun Dmax hD => ?_⟩
  · split_ifs with hout
    · rw [List.length_append, substOuterGates_length]; omega
    · rw [List.length_append, substOuterGates_length]; omega
  · unfold AlgBuilder.evalWire at *
    unfold AlgCircuit.evalHom
    dsimp only
    rw [evalAlgGates_append]
    change (evalAlgGates ι x pVals
      (substOuterGates n subList b.gates.length ([] : List S).length C.gates)).getD _ 0 = _
    rw [← hpVals_len]
    have hout := substOuterGates_eval ι x subList
      (fun v => (evalAlgGates ι x [] b.gates).getD (varWires v) 0)
      pVals [] hp1 hp0 hsub_lt hsub_val C.gates
    simp only [List.append_nil] at hout
    rw [hout, hpVals_len]
    split_ifs with hlt
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpVals_len]; omega),
        hpVals_len, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    · have hge : (evalAlgGates ι (fun v => (evalAlgGates ι x [] b.gates).getD (varWires v) 0)
          [] C.gates).length ≤ C.out := by rw [evalAlgGates_length]; simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp1,
        ← List.getD_eq_getElem?_getD, hp0, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge, Option.getD_none]
  · let pDegs := evalGateDegs [] b.gates
    have hpDegs_len : pDegs.length = b.gates.length := by simp [pDegs, evalGateDegs_length]
    have hpd1 : 1 ≤ pDegs.length := by omega
    have hpd0 : pDegs.getD 0 0 = 0 := hb.2.2.2.2.1
    unfold AlgBuilder.wireDeg AlgCircuit.formalDegree
    dsimp only
    rw [evalGateDegs_append]
    change (evalGateDegs pDegs
      (substOuterGates n subList b.gates.length ([] : List Nat).length C.gates)).getD _ 0 ≤ _
    rw [← hpDegs_len]
    have hout := substOuterGates_deg n subList Dmax pDegs [] [] hpd1 hpd0
      (fun v => by rw [hsub_get v, hpDegs_len]; exact hvars v)
      (fun v => by rw [hsub_get v]; exact hD v)
      rfl (fun _ => by simp) C.gates
    simp only [List.append_nil] at hout
    split_ifs with hlt
    · exact hout.2 C.out
    · rw [evalGateDegs_prefix_getD pDegs _ 0 hpd1, hpd0]; exact Nat.zero_le _

private def emitBaseVars {R : Type} {N : Nat} (b : AlgBuilder R N) :
    List (Fin N) → AlgBuilder R N
  | [] => b
  | v :: vs => emitBaseVars (b.emitVar v).1 vs

private theorem emitBaseVars_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat} :
    ∀ (vs : List (Fin N)) (b : AlgBuilder R N) (ι : R →+* S) (x : Fin N → S),
      b.IsPrefix (emitBaseVars b vs) ∧
      (emitBaseVars b vs).gates.length = b.gates.length + vs.length ∧
      ∀ (k : Nat) (hk : k < vs.length),
        (emitBaseVars b vs).evalWire ι x (b.gates.length + k) = x (vs[k]'hk) ∧
        (emitBaseVars b vs).wireDeg (b.gates.length + k) = 1
  | [], b, _, _ => ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun _ hk => nomatch hk⟩
  | v :: vs, b, ι, x => by
      dsimp only [emitBaseVars]
      have hv := b.emitVar_spec v ι x
      have hw_eq : (b.emitVar v).2 = b.gates.length := rfl
      have hih := emitBaseVars_spec vs (b.emitVar v).1 ι x
      refine ⟨hv.1.trans hih.1,
        by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega,
        fun k hk => ?_⟩
      cases k with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [← hw_eq]
          exact ⟨(hih.1.evalWire_eq hv.2.2.1 ι x).trans hv.2.2.2.1,
            (hih.1.wireDeg_eq hv.2.2.1).trans hv.2.2.2.2⟩
      | succ k' =>
          have hk' : k' < vs.length := by simp only [List.length_cons] at hk; omega
          have heq_idx : b.gates.length + (k' + 1) = (b.emitVar v).1.gates.length + k' := by
            rw [hv.2.1]; omega
          rw [heq_idx]
          exact hih.2.2 k' hk'

-- Embed a list of `m`-variable circuits sequentially onto `b` whose wires `3 .. 3 + m - 1` hold `x_0..x_{m-1}`.
private def embedCircuitList {R : Type} {m : Nat} (b : AlgBuilder R m) :
    List (AlgCircuit R m) → AlgBuilder R m × List Nat
  | [] => (b, [])
  | D :: Ds =>
      let s1 := b.embedCircuit D (fun u => 3 + u.val)
      let s2 := embedCircuitList s1.1 Ds
      (s2.1, s1.2 :: s2.2)

private theorem embedCircuitList_spec {R S : Type} [CommRing R] [CommRing S] {m : Nat}
    (ι : R →+* S) (x : Fin m → S) :
    ∀ (Ds : List (AlgCircuit R m)) {b : AlgBuilder R m}
      (hs : b.Seeded) (h3m : 3 + m ≤ b.gates.length)
      (hbase : ∀ u : Fin m, b.evalWire ι x (3 + u.val) = x u ∧ b.wireDeg (3 + u.val) = 1),
      b.IsPrefix (embedCircuitList b Ds).1 ∧
      (embedCircuitList b Ds).1.gates.length =
        b.gates.length + (Ds.map AlgCircuit.numGates).sum ∧
      (embedCircuitList b Ds).2.length = Ds.length ∧
      (∀ k : Nat, (embedCircuitList b Ds).2.getD k 0 < (embedCircuitList b Ds).1.gates.length) ∧
      (∀ k : Nat, (embedCircuitList b Ds).1.evalWire ι x
          ((embedCircuitList b Ds).2.getD k 0) =
        match Ds[k]? with
        | some D => D.evalHom ι x
        | none => 0) ∧
      ∀ Dmax : Nat, (∀ D ∈ Ds, D.formalDegree ≤ Dmax) →
        ∀ k : Nat, (embedCircuitList b Ds).1.wireDeg ((embedCircuitList b Ds).2.getD k 0) ≤ Dmax
  | [], b, hs, _, _ => by
      have hb := hs.base_wires ι x
      dsimp only [embedCircuitList]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl,
        fun _ => by simp; have := hb.1; omega, fun _ => by simp [hb.2.1],
        fun _ _ _ => by simp [hb.2.2.2.2.1]⟩
  | D :: Ds, b, hs, h3m, hbase => by
      dsimp only [embedCircuitList]
      have hem := AlgBuilder.embedCircuit_spec hs D (fun u => 3 + u.val) (fun u => by omega) ι x
      have hs₁ : (b.embedCircuit D (fun u => 3 + u.val)).1.Seeded := hs.mono hem.1
      have hbase₁ : ∀ u : Fin m,
          (b.embedCircuit D (fun u => 3 + u.val)).1.evalWire ι x (3 + u.val) = x u ∧
          (b.embedCircuit D (fun u => 3 + u.val)).1.wireDeg (3 + u.val) = 1 := fun u =>
        ⟨(hem.1.evalWire_eq (by omega) ι x).trans (hbase u).1,
         (hem.1.wireDeg_eq (by omega)).trans (hbase u).2⟩
      have hih := embedCircuitList_spec ι x Ds hs₁ (Nat.le_trans h3m hem.1.length_le) hbase₁
      refine ⟨hem.1.trans hih.1,
        by rw [hih.2.1, hem.2.1]; simp only [List.map_cons, List.sum_cons]; omega,
        by simp [hih.2.2.1], ?_, ?_, fun Dmax hD k => ?_⟩
      · intro k
        cases k with
        | zero => simp only [List.getD_cons_zero]; exact Nat.lt_of_lt_of_le hem.2.2.1 hih.1.length_le
        | succ k' => simp only [List.getD_cons_succ]; exact hih.2.2.2.1 k'
      · intro k
        cases k with
        | zero =>
            simp only [List.getD_cons_zero, List.getElem?_cons_zero]
            rw [hih.1.evalWire_eq hem.2.2.1, hem.2.2.2.1]
            congr 1; funext u; exact (hbase u).1
        | succ k' =>
            simp only [List.getD_cons_succ, List.getElem?_cons_succ]
            exact hih.2.2.2.2.1 k'
      · cases k with
        | zero =>
            simp only [List.getD_cons_zero]
            rw [hih.1.wireDeg_eq hem.2.2.1]
            have hd1 := hem.2.2.2.2 1 (fun u => by rw [(hbase u).2])
            rw [Nat.mul_one] at hd1
            exact Nat.le_trans hd1 (hD D List.mem_cons_self)
        | succ k' =>
            simp only [List.getD_cons_succ]
            exact hih.2.2.2.2.2 Dmax (fun E hE => hD E (List.mem_cons_of_mem D hE)) k'

/-- Total gate count across a substitution family `sub : Fin n → AlgCircuit R m`. -/
def sumSubNumGates {R : Type} {n m : Nat} (sub : Fin n → AlgCircuit R m) : Nat :=
  ((List.finRange n).map (fun v => (sub v).numGates)).sum

/-- **DAG Composition / Substitution (`AlgCircuit.subst`):**
Substitute `sub v : AlgCircuit R m` for each input variable `v : Fin n` of `C : AlgCircuit R n`,
sharing each `sub v` wire across all variable occurrences in `C` without tree blowup. -/
def AlgCircuit.subst {R : Type} [CommRing R] {n m : Nat}
    (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) : AlgCircuit R m :=
  let b₀ := emitBaseVars (AlgBuilder.init R m) (List.finRange m)
  let s1 := embedCircuitList b₀ ((List.finRange n).map sub)
  let s2 := s1.1.embedCircuit C (fun v => s1.2.getD v.val 0)
  s2.1.toCircuit s2.2

private theorem subst_builder_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (ι : R →+* S) (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) (x : Fin m → S) :
    (C.subst sub).numGates = 3 + m + sumSubNumGates sub + C.numGates ∧
    (C.subst sub).evalHom ι x = C.evalHom ι (fun v => (sub v).evalHom ι x) ∧
    ∀ Dmax : Nat, (∀ v : Fin n, (sub v).formalDegree ≤ Dmax) →
      (C.subst sub).formalDegree ≤ C.formalDegree * Dmax := by
  unfold AlgCircuit.subst AlgCircuit.numGates sumSubNumGates
  have hinit := AlgBuilder.init_seeded R m
  have hb₀ := emitBaseVars_spec (List.finRange m) (AlgBuilder.init R m) ι x
  let b₀ := emitBaseVars (AlgBuilder.init R m) (List.finRange m)
  have hs₀ : b₀.Seeded := hinit.1.mono hb₀.1
  have hb₀_len : b₀.gates.length = 3 + m := by rw [hb₀.2.1, hinit.2, List.length_finRange]
  have hbase : ∀ u : Fin m, b₀.evalWire ι x (3 + u.val) = x u ∧ b₀.wireDeg (3 + u.val) = 1 :=
    fun u => by
      have hk : u.val < (List.finRange m).length := by simp [u.isLt]
      have hv := hb₀.2.2 u.val hk; rw [hinit.2] at hv; simpa using hv
  have hs1 := embedCircuitList_spec ι x ((List.finRange n).map sub) hs₀ (by omega) hbase
  let s1 := embedCircuitList b₀ ((List.finRange n).map sub)
  have hs2 := AlgBuilder.embedCircuit_spec (hs₀.mono hs1.1) C (fun v => s1.2.getD v.val 0)
    (fun v => hs1.2.2.2.1 v.val) ι x
  refine ⟨by dsimp only [AlgBuilder.toCircuit]; rw [hs2.2.1, hs1.2.1, hb₀_len, List.map_map]; rfl,
    ?_, fun Dmax hD => ?_⟩
  · rw [AlgBuilder.evalHom_toCircuit, hs2.2.2.2.1]
    congr 1; funext v
    have hv := hs1.2.2.2.2.1 v.val
    let subMapped := (List.finRange n).map sub
    have hget : subMapped[v.val]? = some (sub v) := map_finRange_getElem? sub v
    change _ = match subMapped[v.val]? with | some D => D.evalHom ι x | none => 0 at hv
    rw [hget] at hv; exact hv
  · rw [AlgBuilder.formalDegree_toCircuit]
    exact hs2.2.2.2.2 Dmax fun v =>
      hs1.2.2.2.2.2 Dmax (fun D hmem => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem; exact hD u) v.val

/-- **Exact Additive Gate Count for DAG Substitution:**
`(C.subst sub).numGates = 3 + m + sumSubNumGates sub + C.numGates`. -/
theorem AlgCircuit.numGates_subst {R : Type} [CommRing R] {n m : Nat}
    (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) :
    (C.subst sub).numGates = 3 + m + sumSubNumGates sub + C.numGates :=
  (subst_builder_spec (RingHom.id R) C sub (fun _ => (0 : R))).1

/-- Syntactic `size` bound for DAG substitution:
`(C.subst sub).size ≤ C.size + sumSubNumGates sub + m + 3`. -/
theorem AlgCircuit.size_subst_le {R : Type} [CommRing R] {n m : Nat}
    (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) :
    (C.subst sub).size ≤ C.size + sumSubNumGates sub + m + 3 := by
  unfold AlgCircuit.size
  have h := C.numGates_subst sub
  unfold AlgCircuit.numGates at h; omega

/-- **Semantic Correctness of DAG Substitution (`AlgCircuit.evalHom_subst`):**
Evaluating `C.subst sub` in any commutative `R`-algebra `(S, ι)` at `x` equals evaluating `C` at
`fun v => (sub v).evalHom ι x`, with no well-formedness side conditions required. -/
theorem AlgCircuit.evalHom_subst {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (ι : R →+* S) (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) (x : Fin m → S) :
    (C.subst sub).evalHom ι x = C.evalHom ι (fun v => (sub v).evalHom ι x) :=
  (subst_builder_spec ι C sub x).2.1

/-- Pointwise evaluation specialization of `AlgCircuit.evalHom_subst`. -/
@[simp] theorem AlgCircuit.eval_subst {R : Type} [CommRing R] {n m : Nat}
    (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) (x : Fin m → R) :
    (C.subst sub).eval x = C.eval (fun v => (sub v).eval x) :=
  C.evalHom_subst (RingHom.id R) sub x

/-- **Formal Syntactic Degree Bound for DAG Substitution:**
If every `sub v` has `formalDegree ≤ Dmax`, then `(C.subst sub).formalDegree ≤ C.formalDegree * Dmax`. -/
theorem AlgCircuit.formalDegree_subst_le {R : Type} [CommRing R] {n m : Nat}
    (C : AlgCircuit R n) (sub : Fin n → AlgCircuit R m) (Dmax : Nat)
    (hD : ∀ v : Fin n, (sub v).formalDegree ≤ Dmax) :
    (C.subst sub).formalDegree ≤ C.formalDegree * Dmax :=
  (subst_builder_spec (RingHom.id R) C sub (fun _ => (0 : R))).2.2 Dmax hD

/-! ### Standalone Primitive Circuits, Boolean Arithmetization, & `ZMod 2` Separation -/

/-- Constant `c : R` as a `1`-gate `AlgCircuit R n`. -/
def AlgCircuit.const {R : Type} (n : Nat) (c : R) : AlgCircuit R n :=
  { gates := [.const c], out := 0 }

/-- Input variable `v : Fin n` as a `1`-gate `AlgCircuit R n`. -/
def AlgCircuit.var (R : Type) {n : Nat} (v : Fin n) : AlgCircuit R n :=
  { gates := [.var v], out := 0 }

/-- Boolean negation circuit `1 - x_v` over `R` (`5` gates, formal degree `1`). -/
def AlgCircuit.boolNotVar (R : Type) [CommRing R] {n : Nat} (v : Fin n) : AlgCircuit R n :=
  { gates := [.const 1, .const (-1), .var v, .mul 1 2, .add 0 3], out := 4 }

/-- Boolean conjunction circuit `x_u * x_v` over `R` (`3` gates, formal degree `2`). -/
def AlgCircuit.boolAndVars (R : Type) {n : Nat} (u v : Fin n) : AlgCircuit R n :=
  { gates := [.var u, .var v, .mul 0 1], out := 2 }

/-- Boolean disjunction circuit `x_u + x_v - x_u * x_v` over `R` (`7` gates, formal degree `2`). -/
def AlgCircuit.boolOrVars (R : Type) [CommRing R] {n : Nat} (u v : Fin n) : AlgCircuit R n :=
  { gates := [.const (-1), .var u, .var v, .add 1 2, .mul 1 2, .mul 0 4, .add 3 5], out := 6 }

/-- Boolean idempotence axiom circuit `x_v ^ 2 - x_v` over `R` (`5` gates, formal degree `2`). -/
def boolAxiomCircuit (R : Type) [CommRing R] {n : Nat} (v : Fin n) : AlgCircuit R n :=
  { gates := [.const (-1), .var v, .mul 1 1, .mul 0 1, .add 2 3], out := 4 }

/-- Evaluate `AlgCircuit.const n c` in any `R`-algebra. -/
@[simp] theorem AlgCircuit.evalHom_const {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (c : R) (x : Fin n → S) :
    (AlgCircuit.const n c).evalHom ι x = ι c := rfl

/-- Evaluate `AlgCircuit.var R v` in any `R`-algebra. -/
@[simp] theorem AlgCircuit.evalHom_var {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (v : Fin n) (x : Fin n → S) :
    (AlgCircuit.var R v).evalHom ι x = x v := rfl

/-- Evaluate `AlgCircuit.boolNotVar R v` in any `R`-algebra (`1 - x v`). -/
@[simp] theorem AlgCircuit.evalHom_boolNotVar {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (v : Fin n) (x : Fin n → S) :
    (AlgCircuit.boolNotVar R v).evalHom ι x = 1 - x v := by
  simp only [AlgCircuit.boolNotVar, AlgCircuit.evalHom, evalAlgGates, evalAlgGate,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
    map_one, map_neg]
  ring

/-- Evaluate `AlgCircuit.boolAndVars R u v` in any `R`-algebra (`x u * x v`). -/
@[simp] theorem AlgCircuit.evalHom_boolAndVars {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (u v : Fin n) (x : Fin n → S) :
    (AlgCircuit.boolAndVars R u v).evalHom ι x = x u * x v := rfl

/-- Evaluate `AlgCircuit.boolOrVars R u v` in any `R`-algebra (`x u + x v - x u * x v`). -/
@[simp] theorem AlgCircuit.evalHom_boolOrVars {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (u v : Fin n) (x : Fin n → S) :
    (AlgCircuit.boolOrVars R u v).evalHom ι x = x u + x v - x u * x v := by
  simp only [AlgCircuit.boolOrVars, AlgCircuit.evalHom, evalAlgGates, evalAlgGate,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, map_neg, map_one]
  ring

/-- Evaluate `boolAxiomCircuit R v` in any `R`-algebra (`x v ^ 2 - x v`). -/
@[simp] theorem evalHom_boolAxiomCircuit {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (v : Fin n) (x : Fin n → S) :
    (boolAxiomCircuit R v).evalHom ι x = x v ^ 2 - x v := by
  simp only [boolAxiomCircuit, AlgCircuit.evalHom, evalAlgGates, evalAlgGate,
    List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, map_neg, map_one]
  ring

/-- Formal syntactic degree of `boolAxiomCircuit R v` is `2`. -/
@[simp] theorem formalDegree_boolAxiomCircuit (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    (boolAxiomCircuit R v).formalDegree = 2 := rfl

/-- Embed a Boolean truth assignment `a : Assignment n` into `{0, 1}^n ⊆ R^n`. -/
def boolAssignToRing (R : Type) [Zero R] [One R] {n : Nat} (a : Assignment n) : Fin n → R :=
  fun v => if a v then 1 else 0

/-- Every Boolean assignment satisfies `x_v ^ 2 - x_v = 0` in every commutative ring `R`. -/
@[simp] theorem boolAxiomCircuit_eval_bool (R : Type) [CommRing R] {n : Nat}
    (v : Fin n) (a : Assignment n) :
    (boolAxiomCircuit R v).eval (boolAssignToRing R a) = 0 := by
  unfold AlgCircuit.eval
  rw [evalHom_boolAxiomCircuit]
  unfold boolAssignToRing
  cases a v <;> simp

-- Constructive 4-element field `𝔽₄ = 𝔽₂[α]/(α² + α + 1)` witnessing `α² - α ≠ 0` over `ZMod 2`.
@[ext]
private structure GF4 where
  c0 : ZMod 2
  c1 : ZMod 2
  deriving DecidableEq

private def gf4Add (x y : GF4) : GF4 := ⟨x.c0 + y.c0, x.c1 + y.c1⟩
private def gf4Neg (x : GF4) : GF4 := ⟨-x.c0, -x.c1⟩
private def gf4Sub (x y : GF4) : GF4 := ⟨x.c0 - y.c0, x.c1 - y.c1⟩
private def gf4Mul (x y : GF4) : GF4 :=
  ⟨x.c0 * y.c0 + x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c1⟩

private instance : CommRing GF4 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := gf4Add
  neg := gf4Neg
  sub := gf4Sub
  mul := gf4Mul
  nsmul k x := ⟨k • x.c0, k • x.c1⟩
  zsmul k x := ⟨k • x.c0, k • x.c1⟩
  natCast k := ⟨k, 0⟩
  intCast k := ⟨k, 0⟩
  add_assoc a b c := by
    change gf4Add (gf4Add a b) c = gf4Add a (gf4Add b c); ext <;> dsimp [gf4Add] <;> ring
  zero_add a := by change gf4Add ⟨0, 0⟩ a = a; ext <;> dsimp [gf4Add] <;> ring
  add_zero a := by change gf4Add a ⟨0, 0⟩ = a; ext <;> dsimp [gf4Add] <;> ring
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' k _ := by ext <;> exact SubNegMonoid.zsmul_succ' k _
  zsmul_neg' k _ := by ext <;> exact SubNegMonoid.zsmul_neg' k _
  sub_eq_add_neg a b := by
    change gf4Sub a b = gf4Add a (gf4Neg b); ext <;> dsimp [gf4Sub, gf4Add, gf4Neg] <;> ring
  neg_add_cancel a := by
    change gf4Add (gf4Neg a) a = ⟨0, 0⟩; ext <;> dsimp [gf4Add, gf4Neg] <;> ring
  add_comm a b := by change gf4Add a b = gf4Add b a; ext <;> dsimp [gf4Add] <;> ring
  mul_assoc a b c := by
    change gf4Mul (gf4Mul a b) c = gf4Mul a (gf4Mul b c); ext <;> dsimp [gf4Mul] <;> ring
  one_mul a := by change gf4Mul ⟨1, 0⟩ a = a; ext <;> dsimp [gf4Mul] <;> ring
  mul_one a := by change gf4Mul a ⟨1, 0⟩ = a; ext <;> dsimp [gf4Mul] <;> ring
  zero_mul a := by change gf4Mul ⟨0, 0⟩ a = ⟨0, 0⟩; ext <;> dsimp [gf4Mul] <;> ring
  mul_zero a := by change gf4Mul a ⟨0, 0⟩ = ⟨0, 0⟩; ext <;> dsimp [gf4Mul] <;> ring
  left_distrib a b c := by
    change gf4Mul a (gf4Add b c) = gf4Add (gf4Mul a b) (gf4Mul a c)
    ext <;> dsimp [gf4Mul, gf4Add] <;> ring
  right_distrib a b c := by
    change gf4Mul (gf4Add a b) c = gf4Add (gf4Mul a c) (gf4Mul b c)
    ext <;> dsimp [gf4Mul, gf4Add] <;> ring
  mul_comm a b := by change gf4Mul a b = gf4Mul b a; ext <;> dsimp [gf4Mul] <;> ring
  natCast_zero := by ext <;> [exact Nat.cast_zero; rfl]
  natCast_succ k := by ext <;> [exact Nat.cast_succ k; exact (add_zero (0 : ZMod 2)).symm]
  intCast_ofNat k := by ext <;> [exact Int.cast_natCast k; rfl]
  intCast_negSucc k := by ext <;> [exact Int.cast_negSucc k; exact (neg_zero (G := ZMod 2)).symm]

private def zmod2ToGF4 : ZMod 2 →+* GF4 where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by change GF4.mk (a * b) 0 = gf4Mul ⟨a, 0⟩ ⟨b, 0⟩; ext <;> dsimp [gf4Mul] <;> ring
  map_zero' := rfl
  map_add' a b := by
    change GF4.mk (a + b) 0 = gf4Add ⟨a, 0⟩ ⟨b, 0⟩
    ext <;> [rfl; exact (add_zero (0 : ZMod 2)).symm]

/-- Over `ZMod 2`, `x_0 ^ 2 - x_0` vanishes at every point `x : Fin 1 → ZMod 2`. -/
theorem boolAxiom_eval_zmod2_zero (x : Fin 1 → ZMod 2) :
    (boolAxiomCircuit (ZMod 2) (0 : Fin 1)).eval x = 0 := by
  unfold AlgCircuit.eval
  rw [evalHom_boolAxiomCircuit]
  match x 0 with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨k + 2, hk⟩ => exact False.elim (by change k + 2 < 2 at hk; omega)

/-- **Formal vs. Pointwise Separation over `ZMod 2` (`[propext, Quot.sound]`):**
Although `boolAxiomCircuit (ZMod 2) 0` vanishes pointwise on `ZMod 2`, it is *not* formally zero
(`¬ IsZeroPoly`), witnessed constructively over the quadratic extension `𝔽₄ = 𝔽₂[α]/(α² + α + 1)`. -/
theorem boolAxiom_not_isZeroPoly_zmod2 :
    ¬ (boolAxiomCircuit (ZMod 2) (0 : Fin 1)).IsZeroPoly := by
  intro hz
  have h := hz zmod2ToGF4 (fun _ => ⟨0, 1⟩)
  rw [evalHom_boolAxiomCircuit] at h
  change GF4.mk (0 * 0 + 1 * 1 - 0) (0 * 1 + 1 * 0 + 1 * 1 - 1) = GF4.mk 0 0 at h
  have h1 : (1 : ZMod 2) = 0 := by simpa using congrArg GF4.c0 h
  exact one_ne_zero h1

/-- Falsity polynomial circuit for a literal `l : Lit n`: `1 - x_v` for `x_v`, `x_v` for `¬x_v`. -/
def litFalseCircuit (R : Type) [CommRing R] {n : Nat} (l : Lit n) : AlgCircuit R n :=
  if l.sign then AlgCircuit.boolNotVar R l.var else AlgCircuit.var R l.var

-- Build the falsity product `∏_{l ∈ c} litFalse(l)` inside an `AlgBuilder`.
private def emitClauseLits {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n) :
    List (Lit n) → AlgBuilder R n × List Nat
  | [] => (b, [])
  | l :: ls =>
      let s1 :=
        if l.sign then
          let sv := b.emitVar l.var
          sv.1.emitOneSub sv.2
        else
          b.emitVar l.var
      let s2 := emitClauseLits s1.1 ls
      (s2.1, s1.2 :: s2.2)

/-- Falsity algebraic circuit `clauseToCircuit R c` of a CNF clause `c : Clause n`:
computes `∏_{l ∈ c} litFalse(l)`, evaluating on `{0, 1}^n` to `0` iff `c` is satisfied and `1`
iff `c` is falsified (`[] ↦ 1`). -/
def clauseToCircuit (R : Type) [CommRing R] {n : Nat} (c : Clause n) : AlgCircuit R n :=
  let s1 := emitClauseLits (AlgBuilder.init R n) c
  let s2 := s1.1.emitProd s1.2
  s2.1.toCircuit s2.2

/-- System of polynomial equations `F_c(x) = 0` associated to `cnf : CNF n` over ring `R`. -/
def cnfToPolySystem (R : Type) [CommRing R] {n : Nat} (cnf : CNF n) : List (AlgCircuit R n) :=
  cnf.map (clauseToCircuit R)

private theorem emitClauseLits_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat} :
    ∀ (c : List (Lit n)) {b : AlgBuilder R n} (hs : b.Seeded) (ι : R →+* S) (x : Fin n → S),
      b.IsPrefix (emitClauseLits b c).1 ∧
      (emitClauseLits b c).1.gates.length ≤ b.gates.length + 3 * c.length ∧
      (emitClauseLits b c).2.length = c.length ∧
      (∀ w ∈ (emitClauseLits b c).2, w < (emitClauseLits b c).1.gates.length) ∧
      (∀ w ∈ (emitClauseLits b c).2, (emitClauseLits b c).1.wireDeg w ≤ 1) ∧
      (emitClauseLits b c).2.map ((emitClauseLits b c).1.evalWire ι x) =
        c.map (fun l => if l.sign then 1 - x l.var else x l.var)
  | [], b, _, _, _ => by
      dsimp only [emitClauseLits]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl, ?_, ?_, rfl⟩
      · intro _ h; cases h
      · intro _ h; cases h
  | l :: ls, b, hs, ι, x => by
      dsimp only [emitClauseLits]
      let s1 :=
        if l.sign then
          let sv := b.emitVar l.var
          sv.1.emitOneSub sv.2
        else
          b.emitVar l.var
      have hs1 : b.IsPrefix s1.1 ∧ s1.1.gates.length ≤ b.gates.length + 3 ∧
          s1.2 < s1.1.gates.length ∧ s1.1.wireDeg s1.2 ≤ 1 ∧
          s1.1.evalWire ι x s1.2 = (if l.sign then 1 - x l.var else x l.var) := by
        dsimp only [s1]
        cases hsgn : l.sign with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hv := b.emitVar_spec l.var ι x
            exact ⟨hv.1, by rw [hv.2.1]; omega, hv.2.2.1, by rw [hv.2.2.2.2], hv.2.2.2.1⟩
        | true =>
            simp only [↓reduceIte]
            have hv := b.emitVar_spec l.var ι x
            have ho := AlgBuilder.emitOneSub_spec (hs.mono hv.1) (b.emitVar l.var).2 ι x
            refine ⟨hv.1.trans ho.1, by rw [ho.2.1, hv.2.1], ho.2.2.1, ?_, ?_⟩
            · rw [ho.2.2.2.2, hv.2.2.2.2]
            · rw [ho.2.2.2.1, hv.2.2.2.1]
      have hih := emitClauseLits_spec ls (hs.mono hs1.1) ι x
      change b.IsPrefix (emitClauseLits s1.1 ls).1 ∧
        (emitClauseLits s1.1 ls).1.gates.length ≤ b.gates.length + 3 * (l :: ls).length ∧
        (s1.2 :: (emitClauseLits s1.1 ls).2).length = (l :: ls).length ∧
        (∀ w ∈ s1.2 :: (emitClauseLits s1.1 ls).2, w < (emitClauseLits s1.1 ls).1.gates.length) ∧
        (∀ w ∈ s1.2 :: (emitClauseLits s1.1 ls).2, (emitClauseLits s1.1 ls).1.wireDeg w ≤ 1) ∧
        (s1.2 :: (emitClauseLits s1.1 ls).2).map ((emitClauseLits s1.1 ls).1.evalWire ι x) =
          (l :: ls).map (fun lt => if lt.sign then 1 - x lt.var else x lt.var)
      refine ⟨hs1.1.trans hih.1, ?_, by simp [hih.2.2.1], ?_, ?_, ?_⟩
      · have h1 := hs1.2.1
        have h2 := hih.2.1
        simp only [List.length_cons]; omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hrest
        · exact Nat.lt_of_lt_of_le hs1.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hrest
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hrest
        · rw [hih.1.wireDeg_eq hs1.2.2.1]; exact hs1.2.2.2.1
        · exact hih.2.2.2.2.1 w hrest
      · simp only [List.map_cons]
        rw [hih.1.evalWire_eq hs1.2.2.1, hs1.2.2.2.2, hih.2.2.2.2.2]

/-- Exact universal `R`-algebra evaluation of `clauseToCircuit R c`. -/
theorem evalHom_clauseToCircuit {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (c : Clause n) (x : Fin n → S) :
    (clauseToCircuit R c).evalHom ι x =
      (c.map (fun l => if l.sign then 1 - x l.var else x l.var)).prod := by
  unfold clauseToCircuit
  have hs₀ := (AlgBuilder.init_seeded R n).1
  have hlits := emitClauseLits_spec c hs₀ ι x
  have hprod := AlgBuilder.emitProd_spec (emitClauseLits (AlgBuilder.init R n) c).2
    (hs₀.mono hlits.1) hlits.2.2.2.1 ι x
  rw [AlgBuilder.evalHom_toCircuit, hprod.2.2.2.1, hlits.2.2.2.2.2]

/-- Gate size and formal degree bounds of `clauseToCircuit R c`:
`numGates ≤ 4 * c.length + 3` and `formalDegree ≤ c.length`. -/
theorem clauseToCircuit_bounds (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    (clauseToCircuit R c).numGates ≤ 4 * c.length + 3 ∧
    (clauseToCircuit R c).formalDegree ≤ c.length := by
  unfold clauseToCircuit AlgCircuit.numGates
  have hs₀ := AlgBuilder.init_seeded R n
  have hlits := emitClauseLits_spec c hs₀.1 (RingHom.id R) (fun _ => 0)
  have hprod := AlgBuilder.emitProd_spec (emitClauseLits (AlgBuilder.init R n) c).2
    (hs₀.1.mono hlits.1) hlits.2.2.2.1 (RingHom.id R) (fun _ => 0)
  refine ⟨?_, ?_⟩
  · dsimp only [AlgBuilder.toCircuit]
    rw [hprod.2.1, hlits.2.2.1]
    have h2 := hlits.2.1
    have hinit : (AlgBuilder.init R n).gates.length = 3 := hs₀.2
    omega
  · rw [AlgBuilder.formalDegree_toCircuit]
    have hd := hprod.2.2.2.2 1 hlits.2.2.2.2.1
    rw [hlits.2.2.1, Nat.mul_one] at hd
    exact hd

/-- On `{0, 1}^n`, `clauseToCircuit R c` evaluates to `0` if `c.eval a = true` and `1` if `c.eval a = false`. -/
theorem clauseToCircuit_eval_bool (R : Type) [CommRing R] {n : Nat}
    (c : Clause n) (a : Assignment n) :
    (clauseToCircuit R c).eval (boolAssignToRing R a) = if c.eval a then 0 else 1 := by
  unfold AlgCircuit.eval
  rw [evalHom_clauseToCircuit]
  induction c with
  | nil => simp
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, Clause.eval_cons]
      have hl : (if l.sign then 1 - boolAssignToRing R a l.var else boolAssignToRing R a l.var) =
          (if l.eval a then (0 : R) else 1) := by
        unfold boolAssignToRing Lit.eval
        cases l.sign <;> cases a l.var <;> simp
      rw [hl, ih]
      clear hl ih
      by_cases h1 : l.eval a = true <;> by_cases h2 : Clause.eval ls a = true <;> simp [h1, h2]

/-! ## Section 2: Grochow–Pitassi `IPS`, Linear-`IPS` (`IPS_LIN`), `NS`, & Soundness -/

/-- Variable layout `n + m + n` for an `IPS` certificate `C(x, y, z)` over `n` input variables
`x_0..x_{n-1}`, `m` axiom placeholders `y_0..y_{m-1}`, and `n` Boolean-axiom placeholders
`z_0..z_{n-1}`: sets `y = 0, z = 0`. -/
def ipsZeroSub (R : Type) [Zero R] {n m : Nat} (idx : Fin (n + m + n)) : AlgCircuit R n :=
  if h : idx.val < n then
    AlgCircuit.var R ⟨idx.val, h⟩
  else
    AlgCircuit.const n 0

/-- Substitution mapping `(x, y, z)` to `(x_i, axioms[j](x), x_i^2 - x_i)`. -/
def ipsAxiomSub (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n))
    (idx : Fin (n + axioms.length + n)) : AlgCircuit R n :=
  if hx : idx.val < n then
    AlgCircuit.var R ⟨idx.val, hx⟩
  else if hy : idx.val < n + axioms.length then
    axioms[idx.val - n]'(by omega)
  else
    boolAxiomCircuit R ⟨idx.val - (n + axioms.length), by omega⟩

/-- Substitute `y = 0, z = 0` into an `IPS` candidate circuit `C(x, y, z)`. -/
def substZeroPlaceholders {R : Type} [CommRing R] {n m : Nat}
    (cert : AlgCircuit R (n + m + n)) : AlgCircuit R n :=
  cert.subst (ipsZeroSub R)

/-- Substitute `y_j = axioms[j](x)` and `z_i = x_i^2 - x_i` into an `IPS` candidate circuit `C(x, y, z)`. -/
def substAxioms {R : Type} [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n))
    (cert : AlgCircuit R (n + axioms.length + n)) : AlgCircuit R n :=
  cert.subst (ipsAxiomSub R axioms)

/-- **Grochow–Pitassi (2018, Definition 2.1) Ideal Proof System (`IPSProof R axioms`):**
An algebraic circuit `cert(x, y, z)` over `n` input variables, `m = axioms.length` axiom
placeholders, and `n` Boolean-axiom placeholders certifying unsatisfiability of `axioms = 0`
over `{0, 1}^n` via the two formal polynomial identities:
1. `zero_at_origin`: `cert(x, 0, 0) = 0` identically (`(substZeroPlaceholders cert).IsZeroPoly`),
2. `one_at_axioms`: `cert(x, f(x), x² - x) = 1` identically (`(substAxioms axioms cert).IsOnePoly`). -/
structure IPSProof (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n)) where
  cert : AlgCircuit R (n + axioms.length + n)
  zero_at_origin : (substZeroPlaceholders cert).IsZeroPoly
  one_at_axioms : (substAxioms axioms cert).IsOnePoly

/-- Syntactic circuit size of an `IPSProof`. -/
def IPSProof.size {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : IPSProof R axioms) : Nat :=
  π.cert.size

/-- Formal syntactic degree of the certificate circuit of an `IPSProof`. -/
def IPSProof.formalDegree {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : IPSProof R axioms) : Nat :=
  π.cert.formalDegree

/-- **`MvPolynomial` Characterization of `IPSProof`:**
A circuit `cert : AlgCircuit R (n + axioms.length + n)` satisfies the two `IPSProof` conditions
if and only if `(substZeroPlaceholders cert).toMvPoly = 0` and
`(substAxioms axioms cert).toMvPoly = 1` in `MvPolynomial (Fin n) R`. -/
theorem ipsProof_iff_mvPolynomial {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (cert : AlgCircuit R (n + axioms.length + n)) :
    ((substZeroPlaceholders cert).IsZeroPoly ∧ (substAxioms axioms cert).IsOnePoly) ↔
      ((substZeroPlaceholders cert).toMvPoly = 0 ∧ (substAxioms axioms cert).toMvPoly = 1) := by
  rw [AlgCircuit.isZeroPoly_iff_toMvPoly_eq_zero, AlgCircuit.isOnePoly_iff_toMvPoly_eq_one]

/-- **Unconditional Soundness of `IPS` (`ips_sound`, `100%` `[propext, Quot.sound]`):**
Over any nontrivial commutative ring `R` (`1 ≠ 0`), if `IPSProof R axioms` is inhabited, then no
Boolean assignment `a : Assignment n` can simultaneously vanish on all `F ∈ axioms`. -/
theorem ips_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : IPSProof R axioms) (a : Assignment n)
    (hax : ∀ F ∈ axioms, F.eval (boolAssignToRing R a) = 0) : False := by
  let x := boolAssignToRing R a
  have hz : (substZeroPlaceholders π.cert).eval x = 0 :=
    π.zero_at_origin (RingHom.id R) x
  have ho : (substAxioms axioms π.cert).eval x = 1 :=
    π.one_at_axioms (RingHom.id R) x
  unfold substZeroPlaceholders at hz
  unfold substAxioms at ho
  rw [AlgCircuit.eval_subst] at hz ho
  have hsub_eq :
      (fun idx => (ipsAxiomSub R axioms idx).eval x) =
        (fun idx => (ipsZeroSub R idx).eval x) := by
    funext idx
    unfold ipsAxiomSub ipsZeroSub
    by_cases hx : idx.val < n
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      by_cases hy : idx.val < n + axioms.length
      · simp only [hy, ↓reduceDIte]
        have hmem : axioms[idx.val - n]'(by omega) ∈ axioms := List.getElem_mem _
        rw [hax _ hmem]; rfl
      · simp only [hy, ↓reduceDIte]
        rw [boolAxiomCircuit_eval_bool]; rfl
  rw [hsub_eq, hz] at ho
  exact zero_ne_one ho

/-- **Unconditional CNF Soundness of `IPS` (`ips_cnf_sound`, `100%` `[propext, Quot.sound]`):**
Over any nontrivial commutative ring `R`, any `IPSProof R (cnfToPolySystem R cnf)` certifies
`cnf.Unsatisfiable`. -/
theorem ips_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : IPSProof R (cnfToPolySystem R cnf)) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      refine ips_sound π a (fun F hF => ?_)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hF
      have hce : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp ha c hc
      rw [clauseToCircuit_eval_bool, hce]; simp

/-- Soundness of `IPS` wired directly to `OptimalProofSystems.unSatWord`. -/
theorem ips_cnf_sound_unSatWord {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : IPSProof R (cnfToPolySystem R cnf)) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (ips_cnf_sound π)

/-- Grochow–Pitassi `IPS` over nontrivial commutative ring `R` packaged as a `CNFProofSystem`. -/
def ipsCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := IPSProof R (cnfToPolySystem R cnf)
  size π := π.size
  sound π := ips_cnf_sound π

-- Build `∑_j g_j(x) * y_j + ∑_i h_i(x) * z_i` inside `AlgBuilder R (n + m + n)`.
private def buildLinearIPSCertAux1 {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) :
    Nat → List (AlgCircuit R n) → AlgBuilder R (n + m + n) × List Nat
  | _, [] => (b, [])
  | j, G :: Gs =>
      if hj : j < m then
        let s1 := b.embedCircuit G (fun v => 3 + v.val)
        let s2 := s1.1.emitVar ⟨n + j, by omega⟩
        let s3 := s2.1.emitMul s1.2 s2.2
        let s4 := buildLinearIPSCertAux1 s3.1 (j + 1) Gs
        (s4.1, s3.2 :: s4.2)
      else
        (b, [])

private def buildLinearIPSCertAux2 {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) (boolMults : Fin n → AlgCircuit R n) :
    List (Fin n) → AlgBuilder R (n + m + n) × List Nat
  | [] => (b, [])
  | i :: is =>
      let s1 := b.embedCircuit (boolMults i) (fun v => 3 + v.val)
      let s2 := s1.1.emitVar ⟨n + m + i.val, by omega⟩
      let s3 := s2.1.emitMul s1.2 s2.2
      let s4 := buildLinearIPSCertAux2 s3.1 boolMults is
      (s4.1, s3.2 :: s4.2)

/-- Canonical linear `IPS` certificate circuit `C(x, y, z) = ∑_j G_j(x) * y_j + ∑_i H_i(x) * z_i`
built by sharing base input variables `x_0..x_{n-1}` at wires `3 .. 3 + n - 1`. -/
def linearIPSCertCircuit {R : Type} [CommRing R] {n m : Nat}
    (axMults : List (AlgCircuit R n)) (boolMults : Fin n → AlgCircuit R n) :
    AlgCircuit R (n + m + n) :=
  let b₀ := emitBaseVars (AlgBuilder.init R (n + m + n))
    ((List.finRange n).map fun v => ⟨v.val, by omega⟩)
  let s1 := buildLinearIPSCertAux1 b₀ 0 axMults
  let s2 := buildLinearIPSCertAux2 s1.1 boolMults (List.finRange n)
  let s3 := s2.1.emitSum (s1.2 ++ s2.2)
  s3.1.toCircuit s3.2

/-- **Linear Ideal Proof System (`LinearIPSProof R axioms`, `IPS_LIN`, Grochow–Pitassi 2018):**
Explicit multiplier circuits `axMults` ($G_1(x), \dots, G_m(x)$) and `boolMults`
($H_0(x), \dots, H_{n-1}(x)$) satisfying the formal Nullstellensatz/ideal identity
`∑_j G_j(x) · axioms[j](x) + ∑_i H_i(x) · (x_i² - x_i) = 1`. -/
structure LinearIPSProof (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n)) where
  axMults : List (AlgCircuit R n)
  axLen : axMults.length = axioms.length
  boolMults : Fin n → AlgCircuit R n
  sum_eq_one : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      (axMults[j.val]'(by rw [axLen]; exact j.isLt)).evalHom ι x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      (boolMults i).evalHom ι x * (x i ^ 2 - x i)).sum = 1

/-- Total gate size of a `LinearIPSProof`: sum of multiplier gate counts plus `axioms.length + n + 1`. -/
def LinearIPSProof.size {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : LinearIPSProof R axioms) : Nat :=
  (π.axMults.map AlgCircuit.numGates).sum + sumSubNumGates π.boolMults +
    axioms.length + n + 1

private theorem buildLinearIPSCertAux1_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (ι : R →+* S) (xyz : Fin (n + m + n) → S) :
    ∀ (Gs : List (AlgCircuit R n)) (j : Nat) {b : AlgBuilder R (n + m + n)}
      (hs : b.Seeded) (h3n : 3 + n ≤ b.gates.length)
      (hbase : ∀ v : Fin n, b.evalWire ι xyz (3 + v.val) = xyz ⟨v.val, by omega⟩)
      (hj : j + Gs.length ≤ m),
      b.IsPrefix (buildLinearIPSCertAux1 b j Gs).1 ∧
      (buildLinearIPSCertAux1 b j Gs).1.gates.length =
        b.gates.length + (Gs.map AlgCircuit.numGates).sum + 2 * Gs.length ∧
      (∀ w ∈ (buildLinearIPSCertAux1 b j Gs).2, w < (buildLinearIPSCertAux1 b j Gs).1.gates.length) ∧
      (buildLinearIPSCertAux1 b j Gs).2.length = Gs.length ∧
      (buildLinearIPSCertAux1 b j Gs).2.map ((buildLinearIPSCertAux1 b j Gs).1.evalWire ι xyz) =
        (List.finRange Gs.length).map fun k =>
          (Gs[k.val]'k.isLt).evalHom ι (fun v => xyz ⟨v.val, by omega⟩) *
            xyz ⟨n + (j + k.val), by omega⟩
  | [], _, b, _, _, _, _ => by
      dsimp only [buildLinearIPSCertAux1]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, ?_, rfl, rfl⟩
      intro _ h; cases h
  | G :: Gs, j, b, hs, h3n, hbase, hj => by
      have hj_lt : j < m := by simp only [List.length_cons] at hj; omega
      dsimp only [buildLinearIPSCertAux1]
      simp only [hj_lt, ↓reduceDIte]
      let s1 := b.embedCircuit G (fun v => 3 + v.val)
      have hem := AlgBuilder.embedCircuit_spec hs G (fun v => 3 + v.val)
        (fun v => by omega) ι xyz
      let s2 := s1.1.emitVar ⟨n + j, by omega⟩
      have hvy := s1.1.emitVar_spec ⟨n + j, by omega⟩ ι xyz
      let s3 := s2.1.emitMul s1.2 s2.2
      have hmp := s2.1.emitMul_spec s1.2 s2.2 ι xyz
      have hp₁₃ : b.IsPrefix s3.1 := hem.1.trans (hvy.1.trans hmp.1)
      have hwp_val : s3.1.evalWire ι xyz s3.2 =
          G.evalHom ι (fun v => xyz ⟨v.val, by omega⟩) * xyz ⟨n + j, by omega⟩ := by
        rw [hmp.2.2.2.1, hvy.1.evalWire_eq hem.2.2.1, hem.2.2.2.1, hvy.2.2.2.1]
        congr 2; funext v; exact hbase v
      have hih := buildLinearIPSCertAux1_spec ι xyz Gs (j + 1) (hs.mono hp₁₃)
        (Nat.le_trans h3n hp₁₃.length_le)
        (fun v => (hp₁₃.evalWire_eq (by omega) ι xyz).trans (hbase v))
        (by simp only [List.length_cons] at hj; omega)
      refine ⟨hp₁₃.trans hih.1, ?_, ?_, ?_, ?_⟩
      · change (buildLinearIPSCertAux1 s3.1 (j + 1) Gs).1.gates.length = _
        rw [hih.2.1, hmp.2.1, hvy.2.1, hem.2.1]
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact Nat.lt_of_lt_of_le hmp.2.2.1 hih.1.length_le
        · exact hih.2.2.1 w hr
      · change ((s3.2 :: (buildLinearIPSCertAux1 s3.1 (j + 1) Gs).2)).length = (G :: Gs).length
        simp [hih.2.2.2.1]
      · rw [List.map_cons, hih.1.evalWire_eq hmp.2.2.1, hwp_val, hih.2.2.2.2]
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        cases idx with
        | zero => simp
        | succ idx' =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange, Fin.val_mk]
            have hidx : n + (j + 1 + idx') = n + (j + (idx' + 1)) := by omega
            congr 2; ext; exact hidx

private theorem buildLinearIPSCertAux2_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (ι : R →+* S) (xyz : Fin (n + m + n) → S) (boolMults : Fin n → AlgCircuit R n) :
    ∀ (is : List (Fin n)) {b : AlgBuilder R (n + m + n)}
      (hs : b.Seeded) (h3n : 3 + n ≤ b.gates.length)
      (hbase : ∀ v : Fin n, b.evalWire ι xyz (3 + v.val) = xyz ⟨v.val, by omega⟩),
      b.IsPrefix (buildLinearIPSCertAux2 b boolMults is).1 ∧
      (buildLinearIPSCertAux2 b boolMults is).1.gates.length =
        b.gates.length + (is.map fun i => (boolMults i).numGates).sum + 2 * is.length ∧
      (∀ w ∈ (buildLinearIPSCertAux2 b boolMults is).2,
        w < (buildLinearIPSCertAux2 b boolMults is).1.gates.length) ∧
      (buildLinearIPSCertAux2 b boolMults is).2.length = is.length ∧
      (buildLinearIPSCertAux2 b boolMults is).2.map
          ((buildLinearIPSCertAux2 b boolMults is).1.evalWire ι xyz) =
        is.map fun i =>
          (boolMults i).evalHom ι (fun v => xyz ⟨v.val, by omega⟩) *
            xyz ⟨n + m + i.val, by omega⟩
  | [], b, _, _, _ => by
      dsimp only [buildLinearIPSCertAux2]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, ?_, rfl, rfl⟩
      intro _ h; cases h
  | i :: is, b, hs, h3n, hbase => by
      dsimp only [buildLinearIPSCertAux2]
      let s1 := b.embedCircuit (boolMults i) (fun v => 3 + v.val)
      have hem := AlgBuilder.embedCircuit_spec hs (boolMults i) (fun v => 3 + v.val)
        (fun v => by omega) ι xyz
      let s2 := s1.1.emitVar ⟨n + m + i.val, by omega⟩
      have hvz := s1.1.emitVar_spec ⟨n + m + i.val, by omega⟩ ι xyz
      let s3 := s2.1.emitMul s1.2 s2.2
      have hmp := s2.1.emitMul_spec s1.2 s2.2 ι xyz
      have hp₁₃ : b.IsPrefix s3.1 := hem.1.trans (hvz.1.trans hmp.1)
      have hwp_val : s3.1.evalWire ι xyz s3.2 =
          (boolMults i).evalHom ι (fun v => xyz ⟨v.val, by omega⟩) *
            xyz ⟨n + m + i.val, by omega⟩ := by
        rw [hmp.2.2.2.1, hvz.1.evalWire_eq hem.2.2.1, hem.2.2.2.1, hvz.2.2.2.1]
        congr 2; funext v; exact hbase v
      have hih := buildLinearIPSCertAux2_spec ι xyz boolMults is (hs.mono hp₁₃)
        (Nat.le_trans h3n hp₁₃.length_le)
        (fun v => (hp₁₃.evalWire_eq (by omega) ι xyz).trans (hbase v))
      refine ⟨hp₁₃.trans hih.1, ?_, ?_, ?_, ?_⟩
      · change (buildLinearIPSCertAux2 s3.1 boolMults is).1.gates.length = _
        rw [hih.2.1, hmp.2.1, hvz.2.1, hem.2.1]
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact Nat.lt_of_lt_of_le hmp.2.2.1 hih.1.length_le
        · exact hih.2.2.1 w hr
      · change (s3.2 :: (buildLinearIPSCertAux2 s3.1 boolMults is).2).length = (i :: is).length
        simp [hih.2.2.2.1]
      · rw [List.map_cons, hih.1.evalWire_eq hmp.2.2.1, hwp_val, hih.2.2.2.2, List.map_cons]

/-- Universal `R`-algebra evaluation and exact gate count of `linearIPSCertCircuit`. -/
theorem linearIPSCertCircuit_spec {R S : Type} [CommRing R] [CommRing S] {n m : Nat}
    (axMults : List (AlgCircuit R n)) (hLen : axMults.length = m)
    (boolMults : Fin n → AlgCircuit R n) (ι : R →+* S) (xyz : Fin (n + m + n) → S) :
    (linearIPSCertCircuit (m := m) axMults boolMults).evalHom ι xyz =
      ((List.finRange axMults.length).map fun j =>
        (axMults[j.val]'j.isLt).evalHom ι (fun v => xyz ⟨v.val, by omega⟩) *
          xyz ⟨n + j.val, by omega⟩).sum +
      ((List.finRange n).map fun i =>
        (boolMults i).evalHom ι (fun v => xyz ⟨v.val, by omega⟩) *
          xyz ⟨n + m + i.val, by omega⟩).sum ∧
    (linearIPSCertCircuit (m := m) axMults boolMults).numGates =
      3 + 4 * n + 3 * m + (axMults.map AlgCircuit.numGates).sum + sumSubNumGates boolMults := by
  unfold linearIPSCertCircuit
  have hinit := AlgBuilder.init_seeded R (n + m + n)
  let baseList : List (Fin (n + m + n)) := (List.finRange n).map fun v => ⟨v.val, by omega⟩
  have hb₀ := emitBaseVars_spec baseList (AlgBuilder.init R (n + m + n)) ι xyz
  let b₀ := emitBaseVars (AlgBuilder.init R (n + m + n)) baseList
  have hs₀ : b₀.Seeded := hinit.1.mono hb₀.1
  have hb₀_len : b₀.gates.length = 3 + n := by
    rw [hb₀.2.1, hinit.2]; simp [baseList]
  have hbase : ∀ v : Fin n, b₀.evalWire ι xyz (3 + v.val) = xyz ⟨v.val, by omega⟩ := fun v => by
    have hk : v.val < baseList.length := by simp [baseList]
    have hv := (hb₀.2.2 v.val hk).1
    rw [hinit.2] at hv
    simpa [baseList] using hv
  let s1 := buildLinearIPSCertAux1 b₀ 0 axMults
  have ha₁ := buildLinearIPSCertAux1_spec ι xyz axMults 0 hs₀ (by omega) hbase (by omega)
  have hs₁ : s1.1.Seeded := hs₀.mono ha₁.1
  have hs1_len : 3 + n ≤ s1.1.gates.length := Nat.le_trans (by omega) ha₁.1.length_le
  let s2 := buildLinearIPSCertAux2 s1.1 boolMults (List.finRange n)
  have ha₂ := buildLinearIPSCertAux2_spec ι xyz boolMults (List.finRange n) hs₁
    hs1_len (fun v => (ha₁.1.evalWire_eq (by omega) ι xyz).trans (hbase v))
  have hs₂ : s2.1.Seeded := hs₁.mono ha₂.1
  have hws_lt : ∀ w ∈ s1.2 ++ s2.2, w < s2.1.gates.length := fun w hw => by
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · exact Nat.lt_of_lt_of_le (ha₁.2.2.1 w hw₁) ha₂.1.length_le
    · exact ha₂.2.2.1 w hw₂
  have hsum := AlgBuilder.emitSum_spec (s1.2 ++ s2.2) hs₂ hws_lt ι xyz
  refine ⟨?_, ?_⟩
  · rw [AlgBuilder.evalHom_toCircuit, hsum.2.2.2.1, List.map_append, List.sum_append]
    have hmap₁ : s1.2.map (s2.1.evalWire ι xyz) = s1.2.map (s1.1.evalWire ι xyz) :=
      List.map_congr_left fun w hw => ha₂.1.evalWire_eq (ha₁.2.2.1 w hw) ι xyz
    rw [hmap₁, ha₁.2.2.2.2, ha₂.2.2.2.2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _; simp [Nat.zero_add]
  · unfold sumSubNumGates
    change (s2.1.emitSum (s1.2 ++ s2.2)).1.gates.length = _
    rw [hsum.2.1, List.length_append, ha₁.2.2.2.1, ha₂.2.2.2.1, List.length_finRange,
      ha₂.2.1, List.length_finRange, ha₁.2.1, hb₀_len, hLen]
    omega

/-- **Embed `LinearIPSProof` (`IPS_LIN`) into `IPSProof` with Linear Circuit Size (`100%` `[propext, Quot.sound]`):**
Every `π : LinearIPSProof R axioms` compiles into an `IPSProof R axioms` of gate count
`3 + 4 * n + 3 * axioms.length + (π.axMults.map numGates).sum + sumSubNumGates π.boolMults`. -/
def linearIPS_to_ips {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : LinearIPSProof R axioms) : IPSProof R axioms where
  cert := linearIPSCertCircuit π.axMults π.boolMults
  zero_at_origin := by
    intro S _ ι x
    unfold substZeroPlaceholders
    rw [AlgCircuit.evalHom_subst, (linearIPSCertCircuit_spec π.axMults π.axLen π.boolMults ι
      (fun idx => (ipsZeroSub R idx).evalHom ι x)).1]
    have hs1 : ((List.finRange π.axMults.length).map fun j =>
        (π.axMults[j.val]'j.isLt).evalHom ι
          (fun v => (ipsZeroSub R (m := axioms.length) ⟨v.val, by omega⟩).evalHom ι x) *
          (ipsZeroSub R (m := axioms.length)
            ⟨n + j.val, by have := π.axLen; have := j.isLt; omega⟩).evalHom ι x).sum = 0 := by
      apply List.sum_eq_zero; intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
      simp [ipsZeroSub, show ¬ (n + j.val < n) by omega]
    have hs2 : ((List.finRange n).map fun i =>
        (π.boolMults i).evalHom ι
          (fun v => (ipsZeroSub R (m := axioms.length) ⟨v.val, by omega⟩).evalHom ι x) *
          (ipsZeroSub R (m := axioms.length) ⟨n + axioms.length + i.val, by omega⟩).evalHom ι x).sum = 0 := by
      apply List.sum_eq_zero; intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      simp [ipsZeroSub, show ¬ (n + axioms.length + i.val < n) by omega]
    rw [hs1, hs2, add_zero]
  one_at_axioms := by
    intro S _ ι x
    unfold substAxioms
    rw [AlgCircuit.evalHom_subst, (linearIPSCertCircuit_spec π.axMults π.axLen π.boolMults ι
      (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x)).1]
    have hx_base : (fun v : Fin n => (ipsAxiomSub R axioms ⟨v.val, by omega⟩).evalHom ι x) = x := by
      funext v; simp [ipsAxiomSub, v.isLt]
    have h1 : ((List.finRange π.axMults.length).map fun j =>
        (π.axMults[j.val]'j.isLt).evalHom ι
          (fun v => (ipsAxiomSub R axioms ⟨v.val, by omega⟩).evalHom ι x) *
          (ipsAxiomSub R axioms ⟨n + j.val, by have := π.axLen; have := j.isLt; omega⟩).evalHom ι x) =
      ((List.finRange axioms.length).map fun j =>
        (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x) := by
      rw [hx_base]
      refine List.ext_getElem (by simp [π.axLen]) fun k hk1 hk2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_mk]
      congr 1
      simp [ipsAxiomSub, show ¬ (n + k < n) by omega,
        show n + k < n + axioms.length by simp at hk2; omega, Nat.add_sub_cancel_left]
    have h2 : ((List.finRange n).map fun i =>
        (π.boolMults i).evalHom ι (fun v => (ipsAxiomSub R axioms ⟨v.val, by omega⟩).evalHom ι x) *
          (ipsAxiomSub R axioms ⟨n + axioms.length + i.val, by omega⟩).evalHom ι x) =
      ((List.finRange n).map fun i => (π.boolMults i).evalHom ι x * (x i ^ 2 - x i)) := by
      rw [hx_base]; apply List.map_congr_left; intro i _; congr 1
      simp [ipsAxiomSub, show ¬ (n + axioms.length + i.val < n) by omega,
        show ¬ (n + axioms.length + i.val < n + axioms.length) by omega, Nat.add_sub_cancel_left]
    rw [h1, h2]; exact π.sum_eq_one ι x

/-- Linear size bound for `linearIPS_to_ips`: `(linearIPS_to_ips π).size ≤ 4 * π.size + 4`. -/
theorem linearIPS_to_ips_size_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : LinearIPSProof R axioms) :
    (linearIPS_to_ips π).size ≤ 4 * π.size + 4 := by
  unfold IPSProof.size AlgCircuit.size linearIPS_to_ips
  have h := (linearIPSCertCircuit_spec π.axMults π.axLen π.boolMults
    (RingHom.id R) (fun _ => 0)).2
  change (linearIPSCertCircuit π.axMults π.boolMults).numGates + 1 ≤ _
  rw [h]
  dsimp only [LinearIPSProof.size]
  omega

/-- Unconditional CNF soundness of `LinearIPSProof`. -/
theorem linearIPS_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : LinearIPSProof R (cnfToPolySystem R cnf)) : cnf.Unsatisfiable :=
  ips_cnf_sound (linearIPS_to_ips π)

/-- Linear-`IPS` (`IPS_LIN`) over nontrivial commutative ring `R` packaged as a `CNFProofSystem`. -/
def linearIPSCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := LinearIPSProof R (cnfToPolySystem R cnf)
  size π := π.size
  sound π := linearIPS_cnf_sound π

/-- Sparse monomial represented as a list of variable indices `List (Fin n)`. -/
abbrev AlgMonomial (n : Nat) := List (Fin n)

/-- Sparse multivariate polynomial represented as an explicit list of `(coeff, monomial)` terms. -/
abbrev SparsePoly (R : Type) (n : Nat) := List (R × AlgMonomial n)

/-- Evaluate a `SparsePoly R n` in any commutative `R`-algebra `(S, ι)` at `x`. -/
def SparsePoly.evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p : SparsePoly R n) (x : Fin n → S) : S :=
  (p.map fun (c, m) => ι c * (m.map x).prod).sum

/-- Monomial symbol size of a `SparsePoly R n`: `∑_{(c, m) ∈ p} (m.length + 1)`. -/
def SparsePoly.symbolSize {R : Type} {n : Nat} (p : SparsePoly R n) : Nat :=
  (p.map fun t => t.2.length + 1).sum

/-- **Hilbert Nullstellensatz Refutation (`NSProof R axioms`):**
Sparse monomial-sum multiplier polynomials `axPolys` and `boolPolys` witnessing
`∑_j P_j(x) · axioms[j](x) + ∑_i Q_i(x) · (x_i² - x_i) = 1`. -/
structure NSProof (R : Type) [CommRing R] {n : Nat} (axioms : List (AlgCircuit R n)) where
  axPolys : List (SparsePoly R n)
  axLen : axPolys.length = axioms.length
  boolPolys : Fin n → SparsePoly R n
  sum_eq_one : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)).evalHom ι x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      (boolPolys i).evalHom ι x * (x i ^ 2 - x i)).sum = 1

/-- Total monomial symbol size of an `NSProof`. -/
def NSProof.size {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : NSProof R axioms) : Nat :=
  (π.axPolys.map SparsePoly.symbolSize).sum +
    ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum +
    axioms.length + n + 1

/-! ## Section 3: Polynomial-Size `IPS` Simulation of Nullstellensatz & `𝔽₂`-PC -/

/-! ### Part 3A: `PureInX` / `LinearInYZ` Extraction & Simulation of Hilbert Nullstellensatz -/

/-- Assignment on `Fin (n + m + n)` keeping `x` from `xyz`, setting `y_j = 1`, and zeroing all other
placeholder coordinates. -/
def unitYPoint {S : Type} [Zero S] [One S] {n m : Nat}
    (xyz : Fin (n + m + n) → S) (j : Fin m) (idx : Fin (n + m + n)) : S :=
  if idx.val < n then xyz idx
  else if idx.val = n + j.val then 1
  else 0

/-- Assignment on `Fin (n + m + n)` keeping `x` from `xyz`, setting `z_i = 1`, and zeroing all other
placeholder coordinates. -/
def unitZPoint {S : Type} [Zero S] [One S] {n m : Nat}
    (xyz : Fin (n + m + n) → S) (i : Fin n) (idx : Fin (n + m + n)) : S :=
  if idx.val < n then xyz idx
  else if idx.val = n + m + i.val then 1
  else 0

/-- Circuit substitution realizing `unitYPoint` for extracting the `j`-th axiom multiplier `G_j(x)`. -/
def unitYCircuitSub (R : Type) [Zero R] [One R] {n m : Nat}
    (j : Fin m) (idx : Fin (n + m + n)) : AlgCircuit R n :=
  if hx : idx.val < n then AlgCircuit.var R ⟨idx.val, hx⟩
  else if idx.val = n + j.val then AlgCircuit.const n 1
  else AlgCircuit.const n 0

/-- Circuit substitution realizing `unitZPoint` for extracting the `i`-th Boolean multiplier `H_i(x)`. -/
def unitZCircuitSub (R : Type) [Zero R] [One R] {n m : Nat}
    (i : Fin n) (idx : Fin (n + m + n)) : AlgCircuit R n :=
  if hx : idx.val < n then AlgCircuit.var R ⟨idx.val, hx⟩
  else if idx.val = n + m + i.val then AlgCircuit.const n 1
  else AlgCircuit.const n 0

/-- Wire `w` of builder `b` depends only on the first `n` (`x`) coordinates of `Fin (n + m + n)`. -/
def PureInX {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) (w : Nat) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz₁ xyz₂ : Fin (n + m + n) → S),
    (∀ v : Fin n, xyz₁ ⟨v.val, by omega⟩ = xyz₂ ⟨v.val, by omega⟩) →
    b.evalWire ι xyz₁ w = b.evalWire ι xyz₂ w

/-- Wire `w` of builder `b` is a homogeneous `R[x]`-linear combination of `(y_0..y_{m-1}, z_0..z_{n-1})`. -/
def LinearInYZ {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) (w : Nat) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin (n + m + n) → S),
    b.evalWire ι xyz w =
      ((List.finRange m).map fun j =>
        b.evalWire ι (unitYPoint xyz j) w * xyz ⟨n + j.val, by omega⟩).sum +
      ((List.finRange n).map fun i =>
        b.evalWire ι (unitZPoint xyz i) w * xyz ⟨n + m + i.val, by omega⟩).sum

/-- Initial seeded `IPS` builder `AlgBuilder R (n + m + n)` with wires `0 = 0`, `1 = 1`, `2 = -1`
and wires `3 .. 3 + n - 1` holding the `n` base variables `x_0 .. x_{n-1}`. -/
def initIPSBuilder (R : Type) [CommRing R] (n m : Nat) : AlgBuilder R (n + m + n) :=
  emitBaseVars (AlgBuilder.init R (n + m + n))
    ((List.finRange n).map fun v => ⟨v.val, by omega⟩)

/-- Specification of `initIPSBuilder`: seeded, `3 + n` gates, and each base wire `3 + u.val` is
`PureInX`, has formal degree `1`, and evaluates to `xyz ⟨u.val, _⟩`. -/
theorem initIPSBuilder_spec (R : Type) [CommRing R] (n m : Nat) :
    let b₀ := initIPSBuilder R n m
    b₀.Seeded ∧
    b₀.gates.length = 3 + n ∧
    (∀ u : Fin n, PureInX b₀ (3 + u.val) ∧ b₀.wireDeg (3 + u.val) = 1) ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin (n + m + n) → S) (u : Fin n),
      b₀.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩ := by
  unfold initIPSBuilder
  have hinit := AlgBuilder.init_seeded R (n + m + n)
  let baseList : List (Fin (n + m + n)) := (List.finRange n).map fun v => ⟨v.val, by omega⟩
  have hb₀_id := emitBaseVars_spec baseList (AlgBuilder.init R (n + m + n))
    (RingHom.id R) (fun _ => (0 : R))
  have hev : ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin (n + m + n) → S) (u : Fin n),
      (emitBaseVars (AlgBuilder.init R (n + m + n)) baseList).evalWire ι xyz (3 + u.val) =
        xyz ⟨u.val, by omega⟩ := fun {S} _ ι xyz u => by
    have hb := emitBaseVars_spec baseList (AlgBuilder.init R (n + m + n)) ι xyz
    have hk : u.val < baseList.length := by simp [baseList]
    have hv := (hb.2.2 u.val hk).1
    rw [hinit.2] at hv; simpa [baseList] using hv
  refine ⟨hinit.1.mono hb₀_id.1, ?_, fun u => ⟨?_, ?_⟩, hev⟩
  · rw [hb₀_id.2.1, hinit.2]; simp [baseList]
  · intro S _ ι a₁ a₂ hag; rw [hev ι a₁ u, hev ι a₂ u, hag u]
  · have hk : u.val < baseList.length := by simp [baseList]
    have hv := (hb₀_id.2.2 u.val hk).2
    rw [hinit.2] at hv; exact hv

/-- Monotonicity of `PureInX` along `AlgBuilder.IsPrefix`. -/
theorem pureInX_mono {R : Type} [CommRing R] {n m : Nat}
    {b₁ b₂ : AlgBuilder R (n + m + n)} (hp : b₁.IsPrefix b₂) {w : Nat}
    (hw : w < b₁.gates.length) (h : PureInX b₁ w) : PureInX b₂ w := by
  intro S _ ι xyz₁ xyz₂ hag
  rw [hp.evalWire_eq hw, hp.evalWire_eq hw]
  exact h ι xyz₁ xyz₂ hag

/-- Monotonicity of `LinearInYZ` along `AlgBuilder.IsPrefix`. -/
theorem linearInYZ_mono {R : Type} [CommRing R] {n m : Nat}
    {b₁ b₂ : AlgBuilder R (n + m + n)} (hp : b₁.IsPrefix b₂) {w : Nat}
    (hw : w < b₁.gates.length) (h : LinearInYZ b₁ w) : LinearInYZ b₂ w := by
  intro S _ ι xyz
  rw [hp.evalWire_eq hw, h ι xyz]
  congr 1
  · apply congrArg List.sum; apply List.map_congr_left; intro j _
    rw [hp.evalWire_eq hw]
  · apply congrArg List.sum; apply List.map_congr_left; intro i _
    rw [hp.evalWire_eq hw]

/-- Seeded wire `0` (`0`) satisfies `LinearInYZ`. -/
theorem linearInYZ_zero {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) : LinearInYZ b 0 := by
  intro S _ ι xyz
  rw [(hs.base_wires ι xyz).2.1]
  have hs1 : ((List.finRange m).map fun j =>
      b.evalWire ι (unitYPoint xyz j) 0 * xyz ⟨n + j.val, by omega⟩).sum = 0 := by
    apply List.sum_eq_zero; intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    rw [(hs.base_wires ι (unitYPoint xyz j)).2.1, zero_mul]
  have hs2 : ((List.finRange n).map fun i =>
      b.evalWire ι (unitZPoint xyz i) 0 * xyz ⟨n + m + i.val, by omega⟩).sum = 0 := by
    apply List.sum_eq_zero; intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    rw [(hs.base_wires ι (unitZPoint xyz i)).2.1, zero_mul]
  rw [hs1, hs2, add_zero]

private theorem sum_finRange_single {S : Type} [CommRing S] {k : Nat}
    (j₀ : Fin k) (val : S) :
    ((List.finRange k).map fun j => if j = j₀ then val else 0).sum = val := by
  have hgen : ∀ (xs : List (Fin k)), xs.Nodup →
      (xs.map fun j => if j = j₀ then val else 0).sum = if j₀ ∈ xs then val else 0 := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, ih hnd.2]
        by_cases hx : x = j₀
        · subst hx; simp [hnd.1]
        · have hne : j₀ ≠ x := fun h => hx h.symm
          simp [hx, hne]
  rw [hgen (List.finRange k) (List.nodup_finRange k)]
  simp [List.mem_finRange]

/-- Emitting axiom placeholder variable `y_{j₀}` satisfies `LinearInYZ`. -/
theorem linearInYZ_emitVarY {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) (j₀ : Fin m) :
    LinearInYZ (b.emitVar ⟨n + j₀.val, by omega⟩).1 (b.emitVar ⟨n + j₀.val, by omega⟩).2 := by
  intro S _ ι xyz
  rw [(b.emitVar_spec ⟨n + j₀.val, by omega⟩ ι xyz).2.2.2.1]
  have hs1 : ((List.finRange m).map fun j =>
      (b.emitVar ⟨n + j₀.val, by omega⟩).1.evalWire ι (unitYPoint xyz j)
        (b.emitVar ⟨n + j₀.val, by omega⟩).2 * xyz ⟨n + j.val, by omega⟩).sum =
      xyz ⟨n + j₀.val, by omega⟩ := by
    have hmap : ((List.finRange m).map fun j =>
        (b.emitVar ⟨n + j₀.val, by omega⟩).1.evalWire ι (unitYPoint xyz j)
          (b.emitVar ⟨n + j₀.val, by omega⟩).2 * xyz ⟨n + j.val, by omega⟩) =
        ((List.finRange m).map fun j => if j = j₀ then xyz ⟨n + j₀.val, by omega⟩ else 0) := by
      apply List.map_congr_left; intro j _
      rw [(b.emitVar_spec ⟨n + j₀.val, by omega⟩ ι (unitYPoint xyz j)).2.2.2.1]
      dsimp only [unitYPoint]
      have hnotx : ¬ (n + j₀.val < n) := by omega
      simp only [hnotx, ↓reduceDIte]
      by_cases hj : j = j₀
      · subst hj; simp
      · have hne : j₀.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hne, hj]
    rw [hmap]; exact sum_finRange_single j₀ _
  have hs2 : ((List.finRange n).map fun i =>
      (b.emitVar ⟨n + j₀.val, by omega⟩).1.evalWire ι (unitZPoint xyz i)
        (b.emitVar ⟨n + j₀.val, by omega⟩).2 * xyz ⟨n + m + i.val, by omega⟩).sum = 0 := by
    apply List.sum_eq_zero; intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    rw [(b.emitVar_spec ⟨n + j₀.val, by omega⟩ ι (unitZPoint xyz i)).2.2.2.1]
    dsimp only [unitZPoint]
    have h1 : ¬ (n + j₀.val < n) := by omega
    have h2 : n + j₀.val ≠ n + m + i.val := by have := j₀.isLt; omega
    simp [h1, h2]
  rw [hs1, hs2, add_zero]

/-- Emitting Boolean-axiom placeholder variable `z_{i₀}` satisfies `LinearInYZ`. -/
theorem linearInYZ_emitVarZ {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) (i₀ : Fin n) :
    LinearInYZ (b.emitVar ⟨n + m + i₀.val, by omega⟩).1
      (b.emitVar ⟨n + m + i₀.val, by omega⟩).2 := by
  intro S _ ι xyz
  rw [(b.emitVar_spec ⟨n + m + i₀.val, by omega⟩ ι xyz).2.2.2.1]
  have hs1 : ((List.finRange m).map fun j =>
      (b.emitVar ⟨n + m + i₀.val, by omega⟩).1.evalWire ι (unitYPoint xyz j)
        (b.emitVar ⟨n + m + i₀.val, by omega⟩).2 * xyz ⟨n + j.val, by omega⟩).sum = 0 := by
    apply List.sum_eq_zero; intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    rw [(b.emitVar_spec ⟨n + m + i₀.val, by omega⟩ ι (unitYPoint xyz j)).2.2.2.1]
    dsimp only [unitYPoint]
    have h1 : ¬ (n + m + i₀.val < n) := by omega
    have h2 : n + m + i₀.val ≠ n + j.val := by have := j.isLt; omega
    simp [h1, h2]
  have hs2 : ((List.finRange n).map fun i =>
      (b.emitVar ⟨n + m + i₀.val, by omega⟩).1.evalWire ι (unitZPoint xyz i)
        (b.emitVar ⟨n + m + i₀.val, by omega⟩).2 * xyz ⟨n + m + i.val, by omega⟩).sum =
      xyz ⟨n + m + i₀.val, by omega⟩ := by
    have hmap : ((List.finRange n).map fun i =>
        (b.emitVar ⟨n + m + i₀.val, by omega⟩).1.evalWire ι (unitZPoint xyz i)
          (b.emitVar ⟨n + m + i₀.val, by omega⟩).2 * xyz ⟨n + m + i.val, by omega⟩) =
        ((List.finRange n).map fun i => if i = i₀ then xyz ⟨n + m + i₀.val, by omega⟩ else 0) := by
      apply List.map_congr_left; intro i _
      rw [(b.emitVar_spec ⟨n + m + i₀.val, by omega⟩ ι (unitZPoint xyz i)).2.2.2.1]
      dsimp only [unitZPoint]
      have hnotx : ¬ (n + m + i₀.val < n) := by omega
      simp only [hnotx, ↓reduceDIte]
      by_cases hi : i = i₀
      · subst hi; simp
      · have hne : i₀.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [hne, hi]
    rw [hmap]; exact sum_finRange_single i₀ _
  rw [hs1, hs2, zero_add]

private theorem list_sum_add_distrib {S : Type} [CommSemiring S] {α : Type}
    (xs : List α) (f g : α → S) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

private theorem list_mul_sum_distrib {S : Type} [CommSemiring S] {α : Type}
    (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-- `LinearInYZ` is closed under `AlgBuilder.emitAdd`. -/
theorem linearInYZ_emitAdd {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} {w₁ w₂ : Nat}
    (h₁ : LinearInYZ b w₁) (h₂ : LinearInYZ b w₂) :
    LinearInYZ (b.emitAdd w₁ w₂).1 (b.emitAdd w₁ w₂).2 := by
  intro S _ ι xyz
  rw [(b.emitAdd_spec w₁ w₂ ι xyz).2.2.2.1, h₁ ι xyz, h₂ ι xyz]
  have hm1 : ((List.finRange m).map fun j =>
      (b.emitAdd w₁ w₂).1.evalWire ι (unitYPoint xyz j) (b.emitAdd w₁ w₂).2 *
        xyz ⟨n + j.val, by omega⟩).sum =
      ((List.finRange m).map fun j => b.evalWire ι (unitYPoint xyz j) w₁ *
        xyz ⟨n + j.val, by omega⟩).sum +
      ((List.finRange m).map fun j => b.evalWire ι (unitYPoint xyz j) w₂ *
        xyz ⟨n + j.val, by omega⟩).sum := by
    rw [← list_sum_add_distrib]
    apply congrArg List.sum; apply List.map_congr_left; intro j _
    rw [(b.emitAdd_spec w₁ w₂ ι (unitYPoint xyz j)).2.2.2.1, add_mul]
  have hm2 : ((List.finRange n).map fun i =>
      (b.emitAdd w₁ w₂).1.evalWire ι (unitZPoint xyz i) (b.emitAdd w₁ w₂).2 *
        xyz ⟨n + m + i.val, by omega⟩).sum =
      ((List.finRange n).map fun i => b.evalWire ι (unitZPoint xyz i) w₁ *
        xyz ⟨n + m + i.val, by omega⟩).sum +
      ((List.finRange n).map fun i => b.evalWire ι (unitZPoint xyz i) w₂ *
        xyz ⟨n + m + i.val, by omega⟩).sum := by
    rw [← list_sum_add_distrib]
    apply congrArg List.sum; apply List.map_congr_left; intro i _
    rw [(b.emitAdd_spec w₁ w₂ ι (unitZPoint xyz i)).2.2.2.1, add_mul]
  rw [hm1, hm2]; ring

/-- Multiplying a `PureInX` wire on the left by a `LinearInYZ` wire preserves `LinearInYZ`. -/
theorem linearInYZ_emitMul_pure_left {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} {wp wl : Nat}
    (hpure : PureInX b wp) (hlin : LinearInYZ b wl) :
    LinearInYZ (b.emitMul wp wl).1 (b.emitMul wp wl).2 := by
  intro S _ ι xyz
  rw [(b.emitMul_spec wp wl ι xyz).2.2.2.1, hlin ι xyz, mul_add,
    list_mul_sum_distrib, list_mul_sum_distrib]
  congr 1
  · apply congrArg List.sum; apply List.map_congr_left; intro j _
    rw [(b.emitMul_spec wp wl ι (unitYPoint xyz j)).2.2.2.1,
      hpure ι xyz (unitYPoint xyz j) (fun v => by simp [unitYPoint, v.isLt]), mul_assoc]
  · apply congrArg List.sum; apply List.map_congr_left; intro i _
    rw [(b.emitMul_spec wp wl ι (unitZPoint xyz i)).2.2.2.1,
      hpure ι xyz (unitZPoint xyz i) (fun v => by simp [unitZPoint, v.isLt]), mul_assoc]

/-- Seeded constant wires `0, 1, 2` (`0, 1, -1`) all satisfy `PureInX`. -/
theorem pureInX_const012 {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) :
    PureInX b 0 ∧ PureInX b 1 ∧ PureInX b 2 :=
  ⟨fun {S} [CommRing S] ι a₁ a₂ _ => by rw [(hs.base_wires ι a₁).2.1, (hs.base_wires ι a₂).2.1],
   fun {S} [CommRing S] ι a₁ a₂ _ => by rw [(hs.base_wires ι a₁).2.2.1, (hs.base_wires ι a₂).2.2.1],
   fun {S} [CommRing S] ι a₁ a₂ _ => by
     rw [(hs.base_wires ι a₁).2.2.2.1, (hs.base_wires ι a₂).2.2.2.1]⟩

/-- `LinearInYZ` is closed under `AlgBuilder.emitNeg` on a seeded builder. -/
theorem linearInYZ_emitNeg {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) {wl : Nat} (hlin : LinearInYZ b wl) :
    LinearInYZ (b.emitNeg wl).1 (b.emitNeg wl).2 :=
  linearInYZ_emitMul_pure_left (R := R) (pureInX_const012 hs).2.2 hlin

private theorem emitSum_isPrefix {R : Type} {n : Nat} :
    ∀ (ws : List Nat) (b : AlgBuilder R n), b.IsPrefix (b.emitSum ws).1
  | [], b => AlgBuilder.IsPrefix.refl b
  | [w], b => ⟨[.add w 0], rfl⟩
  | w₁ :: w₂ :: ws, b =>
      (emitSum_isPrefix (w₂ :: ws) b).trans ⟨[.add w₁ (b.emitSum (w₂ :: ws)).2], rfl⟩

/-- `LinearInYZ` is closed under `AlgBuilder.emitSub` on a seeded builder. -/
theorem linearInYZ_emitSub {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) {w₁ w₂ : Nat}
    (hw₁ : w₁ < b.gates.length) (h₁ : LinearInYZ b w₁) (h₂ : LinearInYZ b w₂) :
    LinearInYZ (b.emitSub w₁ w₂).1 (b.emitSub w₁ w₂).2 :=
  linearInYZ_emitAdd (R := R) (linearInYZ_mono ⟨[.mul 2 w₂], rfl⟩ hw₁ h₁) (linearInYZ_emitNeg hs h₂)

/-- `LinearInYZ` is closed under `AlgBuilder.emitSum` on a seeded builder. -/
theorem linearInYZ_emitSum {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) (ws : List Nat)
    (hws : ∀ w ∈ ws, w < b.gates.length) (hlin : ∀ w ∈ ws, LinearInYZ b w) :
    LinearInYZ (b.emitSum ws).1 (b.emitSum ws).2 := by
  induction ws with
  | nil => exact linearInYZ_zero hs
  | cons w₁ rest ih =>
      cases rest with
      | nil => exact linearInYZ_emitAdd (hlin w₁ List.mem_cons_self) (linearInYZ_zero hs)
      | cons w₂ ws' =>
          dsimp only [AlgBuilder.emitSum]
          apply linearInYZ_emitAdd
          · apply linearInYZ_mono (emitSum_isPrefix (w₂ :: ws') b) (hws w₁ List.mem_cons_self)
            exact hlin w₁ List.mem_cons_self
          · apply ih
            · intro u hu; exact hws u (List.mem_cons_of_mem w₁ hu)
            · intro u hu; exact hlin u (List.mem_cons_of_mem w₁ hu)

/-- `AlgBuilder.emitConst` satisfies `PureInX`. -/
theorem pureInX_emitConst {R : Type} [CommRing R] {n m : Nat}
    (b : AlgBuilder R (n + m + n)) (c : R) :
    PureInX (b.emitConst c).1 (b.emitConst c).2 := by
  intro S _ ι a₁ a₂ _
  rw [(b.emitConst_spec c ι a₁).2.2.2.1, (b.emitConst_spec c ι a₂).2.2.2.1]

/-- `PureInX` is closed under `AlgBuilder.emitAdd`. -/
theorem pureInX_emitAdd {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} {w₁ w₂ : Nat} (h₁ : PureInX b w₁) (h₂ : PureInX b w₂) :
    PureInX (b.emitAdd w₁ w₂).1 (b.emitAdd w₁ w₂).2 := by
  intro S _ ι a₁ a₂ hag
  rw [(b.emitAdd_spec w₁ w₂ ι a₁).2.2.2.1, (b.emitAdd_spec w₁ w₂ ι a₂).2.2.2.1,
    h₁ ι a₁ a₂ hag, h₂ ι a₁ a₂ hag]

/-- `PureInX` is closed under `AlgBuilder.emitMul`. -/
theorem pureInX_emitMul {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} {w₁ w₂ : Nat} (h₁ : PureInX b w₁) (h₂ : PureInX b w₂) :
    PureInX (b.emitMul w₁ w₂).1 (b.emitMul w₁ w₂).2 := by
  intro S _ ι a₁ a₂ hag
  rw [(b.emitMul_spec w₁ w₂ ι a₁).2.2.2.1, (b.emitMul_spec w₁ w₂ ι a₂).2.2.2.1,
    h₁ ι a₁ a₂ hag, h₂ ι a₁ a₂ hag]

/-- `PureInX` is closed under `AlgBuilder.emitSub` on a seeded builder. -/
theorem pureInX_emitSub {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) {w₁ w₂ : Nat}
    (hw₁ : w₁ < b.gates.length) (h₁ : PureInX b w₁) (h₂ : PureInX b w₂) :
    PureInX (b.emitSub w₁ w₂).1 (b.emitSub w₁ w₂).2 := by
  intro S _ ι a₁ a₂ hag
  rw [(b.emitSub_spec hs hw₁ w₂ ι a₁).2.2.2.1, (b.emitSub_spec hs hw₁ w₂ ι a₂).2.2.2.1,
    h₁ ι a₁ a₂ hag, h₂ ι a₁ a₂ hag]

/-- `PureInX` is closed under `AlgBuilder.emitOneSub` on a seeded builder. -/
theorem pureInX_emitOneSub {R : Type} [CommRing R] {n m : Nat}
    {b : AlgBuilder R (n + m + n)} (hs : b.Seeded) {w : Nat} (h : PureInX b w) :
    PureInX (b.emitOneSub w).1 (b.emitOneSub w).2 := by
  intro S _ ι a₁ a₂ hag
  rw [(b.emitOneSub_spec hs w ι a₁).2.2.2.1, (b.emitOneSub_spec hs w ι a₂).2.2.2.1,
    h ι a₁ a₂ hag]

/-- `PureInX` is closed under `AlgBuilder.emitSum` on a seeded builder. -/
theorem pureInX_emitSum {R : Type} [CommRing R] {n m : Nat}
    (ws : List Nat) {b : AlgBuilder R (n + m + n)} (hs : b.Seeded)
    (hws : ∀ w ∈ ws, w < b.gates.length) (hp : ∀ w ∈ ws, PureInX b w) :
    PureInX (b.emitSum ws).1 (b.emitSum ws).2 := by
  intro S _ ι a₁ a₂ hag
  rw [(b.emitSum_spec ws hs hws ι a₁).2.2.2.1, (b.emitSum_spec ws hs hws ι a₂).2.2.2.1]
  apply congrArg List.sum; apply List.map_congr_left; intro w hw
  exact hp w hw ι a₁ a₂ hag

/-- `PureInX` is closed under `AlgBuilder.emitProd` on a seeded builder. -/
theorem pureInX_emitProd {R : Type} [CommRing R] {n m : Nat}
    (ws : List Nat) {b : AlgBuilder R (n + m + n)} (hs : b.Seeded)
    (hws : ∀ w ∈ ws, w < b.gates.length) (hp : ∀ w ∈ ws, PureInX b w) :
    PureInX (b.emitProd ws).1 (b.emitProd ws).2 := by
  intro S _ ι a₁ a₂ hag
  rw [(b.emitProd_spec ws hs hws ι a₁).2.2.2.1, (b.emitProd_spec ws hs hws ι a₂).2.2.2.1]
  apply congrArg List.prod; apply List.map_congr_left; intro w hw
  exact hp w hw ι a₁ a₂ hag

/-- **Unified `LinearInYZ` Extraction Theorem (`100%` `[propext, Quot.sound]`):**
Any wire `w` of builder `b : AlgBuilder R (n + axioms.length + n)` satisfying `LinearInYZ b w`
and evaluating to `1` under `ipsAxiomSub` simultaneously yields:
1. an `IPSProof R axioms` of exact size `b.gates.length + 1`, and
2. an explicit `LinearIPSProof R axioms` extracted by substituting unit placeholder vectors! -/
def extractIPSAndLinearIPS {R : Type} [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n))
    (b : AlgBuilder R (n + axioms.length + n)) (w : Nat)
    (hlin : LinearInYZ b w)
    (hone : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      b.evalWire ι (fun idx => (ipsAxiomSub R axioms idx).evalHom ι x) w = 1) :
    IPSProof R axioms × LinearIPSProof R axioms :=
  let cert := b.toCircuit w
  let ips : IPSProof R axioms :=
    { cert := cert
      zero_at_origin := fun {S} [CommRing S] ι x => by
        unfold substZeroPlaceholders
        rw [AlgCircuit.evalHom_subst, AlgBuilder.evalHom_toCircuit,
          hlin ι (fun idx => (ipsZeroSub R (m := axioms.length) idx).evalHom ι x)]
        have hs1 : ((List.finRange axioms.length).map fun j =>
            b.evalWire ι (unitYPoint (fun idx =>
                (ipsZeroSub R (m := axioms.length) idx).evalHom ι x) j) w *
              (ipsZeroSub R (m := axioms.length)
                ⟨n + j.val, by have := j.isLt; omega⟩).evalHom ι x).sum = 0 := by
          apply List.sum_eq_zero; intro u hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
          simp [ipsZeroSub, show ¬ (n + j.val < n) by omega]
        have hs2 : ((List.finRange n).map fun i =>
            b.evalWire ι (unitZPoint (fun idx =>
                (ipsZeroSub R (m := axioms.length) idx).evalHom ι x) i) w *
              (ipsZeroSub R (m := axioms.length)
                ⟨n + axioms.length + i.val, by have := i.isLt; omega⟩).evalHom ι x).sum = 0 := by
          apply List.sum_eq_zero; intro u hu; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          simp [ipsZeroSub, show ¬ (n + axioms.length + i.val < n) by omega]
        rw [hs1, hs2, add_zero]
      one_at_axioms := fun {S} [CommRing S] ι x => by
        unfold substAxioms
        rw [AlgCircuit.evalHom_subst, AlgBuilder.evalHom_toCircuit]
        exact hone ι x }
  let lin : LinearIPSProof R axioms :=
    { axMults := (List.finRange axioms.length).map fun j => cert.subst (unitYCircuitSub R j)
      axLen := by simp
      boolMults := fun i => cert.subst (unitZCircuitSub R i)
      sum_eq_one := fun {S} [CommRing S] ι x => by
        let xyz_ax : Fin (n + axioms.length + n) → S :=
          fun idx => (ipsAxiomSub R axioms idx).evalHom ι x
        have h1 := hone ι x
        rw [hlin ι xyz_ax] at h1
        rw [← h1]
        congr 1
        · apply congrArg List.sum; apply List.map_congr_left; intro j _
          rw [List.getElem_map]
          let fr := List.finRange axioms.length
          have hfin : fr[j.val]'(by simp [fr, j.isLt]) = j := by ext; simp [fr]
          change ((cert.subst (unitYCircuitSub R (fr[j.val]'(by simp [fr, j.isLt])))).evalHom ι x) *
            (axioms[j.val]'j.isLt).evalHom ι x = _
          rw [hfin, AlgCircuit.evalHom_subst, AlgBuilder.evalHom_toCircuit]
          have hpt : (fun idx => (unitYCircuitSub R j idx).evalHom ι x) = unitYPoint xyz_ax j := by
            funext idx; unfold unitYCircuitSub unitYPoint
            by_cases hx : idx.val < n
            · simp [hx, xyz_ax, ipsAxiomSub]
            · simp only [hx, ↓reduceDIte]
              by_cases heq : idx.val = n + j.val <;> simp [heq]
          have hy : xyz_ax ⟨n + j.val, by have := j.isLt; omega⟩ =
              (axioms[j.val]'j.isLt).evalHom ι x := by
            dsimp only [xyz_ax, ipsAxiomSub]
            simp [show ¬ (n + j.val < n) by omega,
              show n + j.val < n + axioms.length by have := j.isLt; omega, Nat.add_sub_cancel_left]
          rw [hpt, hy]
        · apply congrArg List.sum; apply List.map_congr_left; intro i _
          rw [AlgCircuit.evalHom_subst, AlgBuilder.evalHom_toCircuit]
          have hpt : (fun idx => (unitZCircuitSub R i idx).evalHom ι x) = unitZPoint xyz_ax i := by
            funext idx; unfold unitZCircuitSub unitZPoint
            by_cases hx : idx.val < n
            · simp [hx, xyz_ax, ipsAxiomSub]
            · simp only [hx, ↓reduceDIte]
              by_cases heq : idx.val = n + axioms.length + i.val <;> simp [heq]
          have hz : xyz_ax ⟨n + axioms.length + i.val, by have := i.isLt; omega⟩ =
              x i ^ 2 - x i := by
            dsimp only [xyz_ax, ipsAxiomSub]
            simp [show ¬ (n + axioms.length + i.val < n) by omega,
              show ¬ (n + axioms.length + i.val < n + axioms.length) by omega, Nat.add_sub_cancel_left]
          rw [hpt, hz] }
  (ips, lin)

-- Compile a `SparsePoly R n` into an `AlgCircuit R n` of size `O(symbolSize)`.
private def emitSparseTerms {R : Type} [CommRing R] {n : Nat} (b : AlgBuilder R n) :
    SparsePoly R n → AlgBuilder R n × List Nat
  | [] => (b, [])
  | (c, m) :: ts =>
      let sc := b.emitConst c
      let sm := sc.1.emitProd (m.map fun v => 3 + v.val)
      let st := sm.1.emitMul sc.2 sm.2
      let rest := emitSparseTerms st.1 ts
      (rest.1, st.2 :: rest.2)

/-- Compile a sparse polynomial `p : SparsePoly R n` into an algebraic circuit `AlgCircuit R n`. -/
def sparsePolyToCircuit {R : Type} [CommRing R] {n : Nat} (p : SparsePoly R n) : AlgCircuit R n :=
  let b₀ := emitBaseVars (AlgBuilder.init R n) (List.finRange n)
  let s1 := emitSparseTerms b₀ p
  let s2 := s1.1.emitSum s1.2
  s2.1.toCircuit s2.2

private theorem emitSparseTerms_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (p : SparsePoly R n) {b : AlgBuilder R n} (hs : b.Seeded)
      (h3n : 3 + n ≤ b.gates.length)
      (hbase : ∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v),
      b.IsPrefix (emitSparseTerms b p).1 ∧
      (emitSparseTerms b p).1.gates.length ≤ b.gates.length + 2 * p.symbolSize ∧
      (emitSparseTerms b p).2.length = p.length ∧
      (∀ w ∈ (emitSparseTerms b p).2, w < (emitSparseTerms b p).1.gates.length) ∧
      (emitSparseTerms b p).2.map ((emitSparseTerms b p).1.evalWire ι x) =
        p.map fun (c, m) => ι c * (m.map x).prod
  | [], b, _, _, _ => by
      dsimp only [emitSparseTerms, SparsePoly.symbolSize]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl, ?_, rfl⟩
      intro _ h; cases h
  | (c, m) :: ts, b, hs, h3n, hbase => by
      dsimp only [emitSparseTerms]
      let sc := b.emitConst c
      have hsc := b.emitConst_spec c ι x
      have hsc_seed : sc.1.Seeded := hs.mono hsc.1
      have hsc_len : sc.1.gates.length = b.gates.length + 1 := hsc.2.1
      have hm_lt : ∀ w ∈ m.map (fun v : Fin n => 3 + v.val), w < sc.1.gates.length := by
        intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
        have := v.isLt; omega
      let sm := sc.1.emitProd (m.map fun v => 3 + v.val)
      have hsm := sc.1.emitProd_spec (m.map fun v => 3 + v.val) hsc_seed hm_lt ι x
      let st := sm.1.emitMul sc.2 sm.2
      have hst := sm.1.emitMul_spec sc.2 sm.2 ι x
      have hp₁₃ : b.IsPrefix st.1 := hsc.1.trans (hsm.1.trans hst.1)
      have hst_val : st.1.evalWire ι x st.2 = ι c * (m.map x).prod := by
        rw [hst.2.2.2.1, hsm.1.evalWire_eq hsc.2.2.1, hsc.2.2.2.1, hsm.2.2.2.1, List.map_map]
        congr 1; apply congrArg List.prod; apply List.map_congr_left
        intro v _; dsimp only [Function.comp_def]
        rw [hsc.1.evalWire_eq (by have := v.isLt; omega)]; exact hbase v
      have hih := emitSparseTerms_spec ι x ts (hs.mono hp₁₃)
        (Nat.le_trans h3n hp₁₃.length_le)
        (fun v => (hp₁₃.evalWire_eq (by have := v.isLt; omega) ι x).trans (hbase v))
      refine ⟨hp₁₃.trans hih.1, ?_, ?_, ?_, ?_⟩
      · change (emitSparseTerms st.1 ts).1.gates.length ≤ _
        have h1 := hih.2.1
        have h2 : st.1.gates.length = b.gates.length + m.length + 2 := by
          change (sm.1.emitMul sc.2 sm.2).1.gates.length = _
          rw [hst.2.1, hsm.2.1, hsc.2.1, List.length_map]; omega
        simp only [SparsePoly.symbolSize, List.map_cons, List.sum_cons] at h1 ⊢
        omega
      · change (st.2 :: (emitSparseTerms st.1 ts).2).length = ((c, m) :: ts).length
        simp [hih.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact Nat.lt_of_lt_of_le hst.2.2.1 hih.1.length_le
        · exact hih.2.2.2.1 w hr
      · rw [List.map_cons, hih.1.evalWire_eq hst.2.2.1, hst_val, hih.2.2.2.2, List.map_cons]

/-- Semantic correctness and linear gate-size bound of `sparsePolyToCircuit`. -/
theorem sparsePolyToCircuit_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p : SparsePoly R n) (x : Fin n → S) :
    (sparsePolyToCircuit p).evalHom ι x = p.evalHom ι x ∧
    (sparsePolyToCircuit p).numGates ≤ 3 + n + 3 * p.symbolSize := by
  unfold sparsePolyToCircuit
  have hinit := AlgBuilder.init_seeded R n
  have hb₀ := emitBaseVars_spec (List.finRange n) (AlgBuilder.init R n) ι x
  let b₀ := emitBaseVars (AlgBuilder.init R n) (List.finRange n)
  have hs₀ : b₀.Seeded := hinit.1.mono hb₀.1
  have hb₀_len : b₀.gates.length = 3 + n := by
    change (emitBaseVars (AlgBuilder.init R n) (List.finRange n)).gates.length = 3 + n
    rw [hb₀.2.1, hinit.2, List.length_finRange]
  have hbase : ∀ v : Fin n, b₀.evalWire ι x (3 + v.val) = x v := fun v => by
    have hk : v.val < (List.finRange n).length := by simp [v.isLt]
    have hv := (hb₀.2.2 v.val hk).1; rw [hinit.2] at hv; simpa using hv
  let s1 := emitSparseTerms b₀ p
  have hs1 := emitSparseTerms_spec ι x p hs₀ (by omega) hbase
  have hs2 := s1.1.emitSum_spec s1.2 (hs₀.mono hs1.1) hs1.2.2.2.1 ι x
  refine ⟨by rw [AlgBuilder.evalHom_toCircuit, hs2.2.2.2.1, hs1.2.2.2.2]; rfl, ?_⟩
  unfold AlgCircuit.numGates AlgBuilder.toCircuit
  change (s1.1.emitSum s1.2).1.gates.length ≤ _
  have hplen : p.length ≤ p.symbolSize := by
    unfold SparsePoly.symbolSize; clear * -
    induction p with
    | nil => simp
    | cons hd tl ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hlen2 : (s1.1.emitSum s1.2).1.gates.length = s1.1.gates.length + p.length := by
    rw [hs2.2.1, hs1.2.2.1]
  have hlen1 : s1.1.gates.length ≤ 3 + n + 2 * p.symbolSize := by
    have h := hs1.2.1; rw [hb₀_len] at h; exact h
  omega

/-- **Compile Hilbert Nullstellensatz (`NSProof`) into `LinearIPSProof` (`100%` `[propext, Quot.sound]`):**
Every `π : NSProof R axioms` translates into an explicit `LinearIPSProof R axioms` of polynomial size. -/
def ns_to_linearIPS {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : NSProof R axioms) : LinearIPSProof R axioms where
  axMults := π.axPolys.map sparsePolyToCircuit
  axLen := by simp [π.axLen]
  boolMults := fun i => sparsePolyToCircuit (π.boolPolys i)
  sum_eq_one := fun {S} _ ι x => by
    rw [← π.sum_eq_one ι x]
    congr 1
    · apply congrArg List.sum; apply List.map_congr_left; intro j _
      simp only [List.getElem_map]; rw [(sparsePolyToCircuit_spec ι _ x).1]
    · apply congrArg List.sum; apply List.map_congr_left; intro i _
      rw [(sparsePolyToCircuit_spec ι _ x).1]

/-- Unconditional CNF soundness of Hilbert Nullstellensatz (`NSProof`). -/
theorem ns_cnf_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n}
    (π : NSProof R (cnfToPolySystem R cnf)) : cnf.Unsatisfiable :=
  linearIPS_cnf_sound (ns_to_linearIPS π)

/-- Hilbert Nullstellensatz over nontrivial commutative ring `R` packaged as a `CNFProofSystem`. -/
def nsCNFSystem (R : Type) [CommRing R] [Nontrivial R] : CNFProofSystem where
  Proof cnf := NSProof R (cnfToPolySystem R cnf)
  size π := π.size
  sound π := ns_cnf_sound π

private theorem list_sum_le_sum {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem x ha))

private theorem list_sum_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

/-- **Grochow–Pitassi Simulation of Hilbert Nullstellensatz (`ips_p_simulates_ns`):**
Every `π : NSProof R axioms` compiles to both a `LinearIPSProof R axioms` and an `IPSProof R axioms`
of size at most `20 * (n + 4) * π.size`. -/
theorem ips_p_simulates_ns {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgCircuit R n)}
    (π : NSProof R axioms) :
    ∃ (πL : LinearIPSProof R axioms) (πI : IPSProof R axioms),
      πL.size ≤ 4 * (n + 4) * π.size ∧
      πI.size ≤ 20 * (n + 4) * π.size := by
  let πL := ns_to_linearIPS π
  let πI := linearIPS_to_ips πL
  have hL : πL.size ≤ 4 * (n + 4) * π.size := by
    dsimp only [πL, ns_to_linearIPS, LinearIPSProof.size, sumSubNumGates, NSProof.size]
    have hax_le : ((π.axPolys.map sparsePolyToCircuit).map AlgCircuit.numGates).sum ≤
        π.axPolys.length * (3 + n) + 3 * (π.axPolys.map SparsePoly.symbolSize).sum := by
      simp only [List.map_map, Function.comp_def]
      calc (π.axPolys.map fun p => (sparsePolyToCircuit p).numGates).sum
          ≤ (π.axPolys.map fun p => (3 + n) + 3 * p.symbolSize).sum :=
            list_sum_le_sum _ _ _ fun p _ =>
              (sparsePolyToCircuit_spec (S := R) (RingHom.id R) p (fun _ => 0)).2
        _ = (π.axPolys.map fun _ => 3 + n).sum +
              (π.axPolys.map fun p => 3 * p.symbolSize).sum := list_sum_add_distrib _ _ _
        _ = π.axPolys.length * (3 + n) + 3 * (π.axPolys.map SparsePoly.symbolSize).sum := by
            rw [list_sum_const, ← list_mul_sum_distrib]
    have hbl_le : ((List.finRange n).map fun v => (sparsePolyToCircuit (π.boolPolys v)).numGates).sum ≤
        n * (3 + n) + 3 * ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum := by
      calc ((List.finRange n).map fun v => (sparsePolyToCircuit (π.boolPolys v)).numGates).sum
          ≤ ((List.finRange n).map fun i => (3 + n) + 3 * (π.boolPolys i).symbolSize).sum :=
            list_sum_le_sum _ _ _ fun i _ =>
              (sparsePolyToCircuit_spec (S := R) (RingHom.id R) (π.boolPolys i) (fun _ => 0)).2
        _ = ((List.finRange n).map fun _ => 3 + n).sum +
              ((List.finRange n).map fun i => 3 * (π.boolPolys i).symbolSize).sum :=
            list_sum_add_distrib _ _ _
        _ = n * (3 + n) + 3 * ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum := by
            rw [list_sum_const, List.length_finRange, ← list_mul_sum_distrib]
    rw [π.axLen] at hax_le
    let A := (π.axPolys.map SparsePoly.symbolSize).sum
    let B := ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum
    change ((π.axPolys.map sparsePolyToCircuit).map AlgCircuit.numGates).sum +
      ((List.finRange n).map fun v => (sparsePolyToCircuit (π.boolPolys v)).numGates).sum +
      axioms.length + n + 1 ≤ 4 * (n + 4) * (A + B + axioms.length + n + 1)
    have hp3 : 3 * A + 3 * B + 1 ≤ 4 * (n + 4) * (A + B + 1) := by
      have hm := Nat.mul_le_mul_right (A + B + 1) (show 4 ≤ 4 * (n + 4) by omega)
      omega
    have hbound : axioms.length * (3 + n) + n * (3 + n) + 3 * A + 3 * B + axioms.length + n + 1 ≤
        4 * (n + 4) * (A + B + axioms.length + n + 1) := by
      calc axioms.length * (3 + n) + n * (3 + n) + 3 * A + 3 * B + axioms.length + n + 1
          = (axioms.length + n) * (n + 4) + (3 * A + 3 * B + 1) := by ring
        _ ≤ 4 * (n + 4) * (axioms.length + n) + 4 * (n + 4) * (A + B + 1) := by
            refine Nat.add_le_add ?_ hp3
            calc (axioms.length + n) * (n + 4) = (n + 4) * (axioms.length + n) := Nat.mul_comm _ _
              _ ≤ (4 * (n + 4)) * (axioms.length + n) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (n + 4) * (A + B + axioms.length + n + 1) := by ring
    omega
  have hI_step := linearIPS_to_ips_size_le πL
  have hπ1 : 1 ≤ π.size := by dsimp only [NSProof.size]; omega
  refine ⟨πL, πI, hL, ?_⟩
  dsimp only [πI]
  have hmul4 := Nat.mul_le_mul_left 4 hL
  have h4 : 4 ≤ 4 * (n + 4) * π.size := by
    calc 4 = 4 * 1 * 1 := rfl
      _ ≤ 4 * (n + 4) * π.size := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hπ1
  have h20 : 4 * (4 * (n + 4) * π.size) + 4 * (n + 4) * π.size = 20 * (n + 4) * π.size := by ring
  omega

/-- Over any nontrivial commutative ring `R`, `ipsCNFSystem R` `p`-simulates `nsCNFSystem R`. -/
theorem ips_cnf_p_simulates_ns (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) (nsCNFSystem R) := by
  refine ⟨40, 2, fun {n cnf} π => ?_⟩
  obtain ⟨_, πI, _, hI⟩ := ips_p_simulates_ns π
  refine ⟨πI, ?_⟩
  change πI.size ≤ 40 * (π.size + cnfSize cnf + n + 2) ^ 2
  let Z := π.size + cnfSize cnf + n + 2
  have hnZ : n + 4 ≤ 2 * Z := by dsimp only [Z]; omega
  have hpZ : π.size ≤ Z := by dsimp only [Z]; omega
  calc πI.size ≤ 20 * (n + 4) * π.size := hI
    _ ≤ 20 * (2 * Z) * Z := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hnZ) hpZ
    _ = 40 * Z ^ 2 := by ring

/-! ### Part 3B: Polynomial-Size `IPS` Simulation of Multilinear `𝔽₂` Polynomial Calculus (`F2PCProof`) -/

/-- Formal evaluation of an `F2Poly n` inside any commutative `ZMod 2`-algebra `(S, ι)` at `x`. -/
def f2PolyEvalHom {S : Type} [CommRing S] {n : Nat}
    (p : F2Poly n) (x : Fin n → S) : S :=
  (p.map fun m => (m.map x).prod).sum

/-- Monomial symbol size of an `F2Poly n`: `∑_{m ∈ p} (m.length + 1) + 1`. -/
def f2PolySymbolSize {n : Nat} (p : F2Poly n) : Nat :=
  (p.map fun m => m.length + 1).sum + 1

/-- Standard Polynomial Calculus monomial symbol size of an `F2PCProof cnf`. -/
def f2pcSize {n : Nat} {cnf : CNF n} (π : F2PCProof cnf) : Nat :=
  ((f2PCRun [] π.steps).map f2PolySymbolSize).sum + π.steps.length + 1

/-- Multilinear `𝔽₂` Polynomial Calculus (`F2PCProof`) packaged as a `CNFProofSystem`. -/
def f2PCSystem : CNFProofSystem where
  Proof := F2PCProof
  size := f2pcSize
  sound := f2PC_sound

private theorem char_two_add_self {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (a : S) :
    a + a = 0 := by
  have h2 : (1 : S) + 1 = 0 := by
    rw [← map_one ι, ← map_add]
    have h2z : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2z, map_zero]
  calc a + a = (1 + 1) * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

private theorem char_two_neg_eq_self {S : Type} [CommRing S] (ι : ZMod 2 →+* S) (a : S) :
    -a = a := by
  have h := char_two_add_self ι a
  calc -a = -a + (a + a) := by rw [h, add_zero]
    _ = a := by ring

private theorem char_two_nsmul_parity {S : Type} [CommRing S] (ι : ZMod 2 →+* S)
    (c : Nat) (a : S) :
    c • a = if c % 2 == 1 then a else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [succ_nsmul, ih]
      rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
      · have hc1 : (c + 1) % 2 = 1 := by omega
        simp [h0, hc1]
      · have hc0 : (c + 1) % 2 = 0 := by omega
        simp [h1, hc0, char_two_add_self ι a]

private theorem f2PolyEvalHom_add {S : Type} [CommRing S] {n : Nat}
    (p q : F2Poly n) (x : Fin n → S) :
    f2PolyEvalHom (F2Poly.add p q) x = f2PolyEvalHom p x + f2PolyEvalHom q x := by
  unfold f2PolyEvalHom F2Poly.add
  rw [List.map_append, List.sum_append]

private theorem f2PolyEvalHom_mulMono {S : Type} [CommRing S] {n : Nat}
    (m : F2Monomial n) (p : F2Poly n) (x : Fin n → S) :
    f2PolyEvalHom (F2Poly.mulMono m p) x = (m.map x).prod * f2PolyEvalHom p x := by
  unfold f2PolyEvalHom F2Poly.mulMono
  rw [list_mul_sum_distrib, List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro t _
  dsimp only [Function.comp_def]
  rw [List.map_append, List.prod_append]

private theorem f2PolyEvalHom_mul {S : Type} [CommRing S] {n : Nat}
    (p q : F2Poly n) (x : Fin n → S) :
    f2PolyEvalHom (F2Poly.mul p q) x = f2PolyEvalHom p x * f2PolyEvalHom q x := by
  induction p with
  | nil => simp [F2Poly.mul, f2PolyEvalHom]
  | cons m p ih =>
      unfold F2Poly.mul
      rw [List.flatMap_cons]
      change f2PolyEvalHom (F2Poly.add (q.mulMono m) (F2Poly.mul p q)) x = _
      rw [f2PolyEvalHom_add, f2PolyEvalHom_mulMono, ih]
      unfold f2PolyEvalHom
      rw [List.map_cons, List.sum_cons, add_mul]

private theorem clauseToF2Poly_evalHom_eq {S : Type} [CommRing S] {n : Nat}
    (ι : ZMod 2 →+* S) (c : Clause n) (x : Fin n → S) :
    f2PolyEvalHom (clauseToF2Poly c) x = (clauseToCircuit (ZMod 2) c).evalHom ι x := by
  rw [evalHom_clauseToCircuit]
  induction c with
  | nil => simp [clauseToF2Poly, f2PolyEvalHom]
  | cons l ls ih =>
      rw [clauseToF2Poly, f2PolyEvalHom_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      unfold litNegPoly f2PolyEvalHom
      cases l.sign with
      | false => simp
      | true =>
          simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_nil, List.prod_cons,
            mul_one, List.sum_cons, List.sum_nil, add_zero]
          rw [sub_eq_add_neg, char_two_neg_eq_self ι (x l.var)]

private theorem sum_map_eq_sum_countEq {S : Type} [CommRing S] {α : Type} [DecidableEq α]
    (f : α → S) (reds : List α) :
    ∀ (xs : List α), xs.Nodup → (∀ r ∈ reds, r ∈ xs) →
      (reds.map f).sum = (xs.map fun m => countEq reds m • f m).sum := by
  induction reds with
  | nil =>
      intro xs _ _
      simp only [List.map_nil, List.sum_nil]
      symm; apply List.sum_eq_zero; intro u hu; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hu
      simp [countEq]
  | cons r rs ih =>
      intro xs hnd hsub
      rw [List.map_cons, List.sum_cons,
        ih xs hnd (fun u hu => hsub u (List.mem_cons_of_mem r hu))]
      have hsplit : (xs.map fun m => countEq (r :: rs) m • f m).sum =
          (xs.map fun m => if r = m then f r else 0).sum +
          (xs.map fun m => countEq rs m • f m).sum := by
        rw [← list_sum_add_distrib]
        apply congrArg List.sum; apply List.map_congr_left; intro m _
        dsimp only [countEq]
        by_cases hrm : r = m
        · subst hrm; simp [add_nsmul, one_nsmul]; ring
        · simp [hrm]
      rw [hsplit]
      congr 1
      have hr_in : r ∈ xs := hsub r List.mem_cons_self
      clear ih hsub hsplit
      induction xs with
      | nil => cases hr_in
      | cons x xs ihx =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hr_in with rfl | hrest
          · simp only [↓reduceIte]
            have hz : (xs.map fun m => if r = m then f r else 0).sum = 0 := by
              apply List.sum_eq_zero; intro u hu; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu
              have hne : r ≠ m := fun h => hnd.1 (h ▸ hm)
              simp [hne]
            rw [hz, add_zero]
          · have hne : r ≠ x := fun h => hnd.1 (h ▸ hrest)
            simp only [hne, ↓reduceIte, zero_add]
            exact ihx hnd.2 hrest

private theorem sum_filter_odd_eq_in_char2 {S : Type} [CommRing S] {α : Type} [DecidableEq α]
    (ι : ZMod 2 →+* S) (f : α → S) (reds : List α) :
    ∀ (xs : List α), xs.Nodup → (∀ r ∈ reds, r ∈ xs) →
      (((xs.filter fun m => countEq reds m % 2 == 1)).map f).sum = (reds.map f).sum := by
  intro xs hnd hsub
  rw [sum_map_eq_sum_countEq f reds xs hnd hsub]
  clear hsub
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons, List.map_cons, List.sum_cons, char_two_nsmul_parity ι]
      by_cases ho : (countEq reds x % 2 == 1) = true <;> simp [ho, ih hnd.2]

private theorem f2PolyEvalHom_canonical_eq_map_reduce {S : Type} [CommRing S] {n : Nat}
    (ι : ZMod 2 →+* S) (p : F2Poly n) (x : Fin n → S) :
    f2PolyEvalHom (p.canonical n) x = f2PolyEvalHom (p.map (F2Monomial.reduce n)) x := by
  unfold F2Poly.canonical f2PolyEvalHom
  let reds := p.map (F2Monomial.reduce n)
  exact sum_filter_odd_eq_in_char2 ι (fun m => (m.map x).prod) reds
    (dedupLits reds) (nodup_dedupLits reds) (fun _ hr => mem_dedupLits.mpr hr)

private def dedupMono {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | v :: ms =>
      let d := dedupMono ms
      if v ∈ d then d else v :: d

private theorem dedupMono_nodup_and_mem {n : Nat} :
    ∀ (m : List (Fin n)), (dedupMono m).Nodup ∧ ∀ u : Fin n, u ∈ dedupMono m ↔ u ∈ m
  | [] => ⟨List.nodup_nil, fun _ => Iff.rfl⟩
  | v :: ms => by
      obtain ⟨hnd, hiff⟩ := dedupMono_nodup_and_mem ms
      dsimp only [dedupMono]
      by_cases hv : v ∈ dedupMono ms
      · simp only [hv, ↓reduceIte]
        refine ⟨hnd, fun u => ⟨fun hu => List.mem_cons_of_mem v ((hiff u).mp hu), fun hu => ?_⟩⟩
        rcases List.mem_cons.mp hu with rfl | hr
        · exact hv
        · exact (hiff u).mpr hr
      · simp only [hv, ↓reduceIte]
        exact ⟨List.nodup_cons.mpr ⟨hv, hnd⟩, fun u => by simp [hiff u]⟩

private theorem prod_erase_eq {S : Type} [CommRing S] {α : Type} [DecidableEq α]
    (v : α) (d : List α) (hnd : d.Nodup) (hv : v ∈ d) (f : α → S) :
    (d.map f).prod = f v * ((d.erase v).map f).prod := by
  induction d with
  | nil => cases hv
  | cons u us ih =>
      rw [List.nodup_cons] at hnd
      by_cases huv : u = v
      · subst huv; simp [List.erase_cons_head]
      · have hne : ¬ (u == v) = true := fun h => huv (beq_iff_eq.mp h)
        have hv_tl : v ∈ us := by
          rcases List.mem_cons.mp hv with rfl | hr
          · exact absurd rfl huv
          · exact hr
        rw [List.erase_cons_tail hne, List.map_cons, List.prod_cons, List.map_cons,
          List.prod_cons, ih hnd.2 hv_tl]
        ring

private theorem nodup_erase_and_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (ys : List α), ys.Nodup →
      (ys.erase a).Nodup ∧ ∀ u, u ∈ ys.erase a ↔ (u ∈ ys ∧ u ≠ a)
  | [], _ => ⟨List.nodup_nil, fun _ => by simp⟩
  | y :: ys, hnd => by
      rw [List.nodup_cons] at hnd
      by_cases hya : y = a
      · subst hya
        simp only [List.erase_cons_head, List.mem_cons]
        refine ⟨hnd.2, fun u => ⟨fun hu => ⟨Or.inr hu, fun h => hnd.1 (h ▸ hu)⟩, ?_⟩⟩
        rintro ⟨rfl | hu, hne⟩
        · exact absurd rfl hne
        · exact hu
      · have hne : ¬ (y == a) = true := fun h => hya (beq_iff_eq.mp h)
        obtain ⟨hnd_e, hmem_e⟩ := nodup_erase_and_mem a ys hnd.2
        rw [List.erase_cons_tail hne]
        refine ⟨List.nodup_cons.mpr ⟨fun hin => hnd.1 ((hmem_e y).mp hin).1, hnd_e⟩, fun u => ?_⟩
        simp only [List.mem_cons, hmem_e u]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hya⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩

private theorem prod_map_eq_of_nodup_iff {S : Type} [CommRing S] {α : Type} [DecidableEq α]
    (f : α → S) :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ u, u ∈ l₁ ↔ u ∈ l₂) →
      (l₁.map f).prod = (l₂.map f).prod := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ _ _ hiff
      cases l₂ with
      | nil => rfl
      | cons b _ => nomatch (hiff b).mpr List.mem_cons_self
  | cons a as ih =>
      intro l₂ hnd₁ hnd₂ hiff
      rw [List.nodup_cons] at hnd₁
      have ha_in₂ : a ∈ l₂ := (hiff a).mp List.mem_cons_self
      obtain ⟨hnd₂', hmem₂'⟩ := nodup_erase_and_mem a l₂ hnd₂
      rw [List.map_cons, List.prod_cons, prod_erase_eq a l₂ hnd₂ ha_in₂ f]
      congr 1
      apply ih (l₂.erase a) hnd₁.2 hnd₂'
      intro u
      rw [hmem₂' u]
      exact ⟨fun hu => ⟨(hiff u).mp (List.mem_cons_of_mem a hu), fun h => hnd₁.1 (h ▸ hu)⟩,
        fun ⟨hu₂, hne⟩ => ((List.mem_cons.mp ((hiff u).mpr hu₂)).resolve_left hne)⟩

private theorem dedupMono_prod_eq_reduce {S : Type} [CommRing S] {n : Nat}
    (m : F2Monomial n) (x : Fin n → S) :
    ((dedupMono m).map x).prod = ((m.reduce n).map x).prod := by
  apply prod_map_eq_of_nodup_iff x (dedupMono m) (m.reduce n)
    (dedupMono_nodup_and_mem m).1 ((List.nodup_finRange n).filter _)
  intro u
  rw [(dedupMono_nodup_and_mem m).2 u, F2Monomial.reduce, List.mem_filter]
  simp [List.mem_finRange]

private def emitMonoReduceDiff {n M : Nat} (b : AlgBuilder (ZMod 2) (n + M + n)) :
    List (Fin n) → AlgBuilder (ZMod 2) (n + M + n) × Nat
  | [] => (b, 0)
  | v :: ms =>
      let s0 := emitMonoReduceDiff b ms
      let d := dedupMono ms
      let s1 := s0.1.emitMul (3 + v.val) s0.2
      if v ∈ d then
        let restVars := (d.erase v).map fun u => 3 + u.val
        let s2 := s1.1.emitProd restVars
        let s3 := s2.1.emitVar ⟨n + M + v.val, by omega⟩
        let s4 := s3.1.emitMul s2.2 s3.2
        s4.1.emitSub s1.2 s4.2
      else
        s1

private theorem emitMonoReduceDiff_spec {S : Type} [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit (ZMod 2) n)) (ι : ZMod 2 →+* S) (x : Fin n → S) :
    let xyz_ax : Fin (n + axioms.length + n) → S :=
      fun idx => (ipsAxiomSub (ZMod 2) axioms idx).evalHom ι x
    ∀ (m : List (Fin n)) {b : AlgBuilder (ZMod 2) (n + axioms.length + n)}
      (hs : b.Seeded) (h3n : 3 + n ≤ b.gates.length)
      (hpure_base : ∀ u : Fin n, PureInX b (3 + u.val) ∧
        (∀ xyz, b.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩)),
      b.IsPrefix (emitMonoReduceDiff b m).1 ∧
      (emitMonoReduceDiff b m).1.gates.length ≤ b.gates.length + (m.length + 6) * m.length ∧
      (emitMonoReduceDiff b m).2 < (emitMonoReduceDiff b m).1.gates.length ∧
      LinearInYZ (emitMonoReduceDiff b m).1 (emitMonoReduceDiff b m).2 ∧
      (emitMonoReduceDiff b m).1.evalWire ι xyz_ax (emitMonoReduceDiff b m).2 =
        ((dedupMono m).map x).prod - (m.map x).prod := by
  intro xyz_ax m
  induction m with
  | nil =>
      intro b hs _ _
      have hb := hs.base_wires ι xyz_ax
      dsimp only [emitMonoReduceDiff, dedupMono]
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, by have := hb.1; omega,
        linearInYZ_zero hs, by simp [hb.2.1]⟩
  | cons v ms ih =>
      intro b hs h3n hpure_base
      have hv_lt : v.val < n := v.isLt
      dsimp only [emitMonoReduceDiff]
      let s0 := emitMonoReduceDiff b ms
      have hs0 := ih hs h3n hpure_base
      have hs0_seed : s0.1.Seeded := hs.mono hs0.1
      have h3n₀ : 3 + n ≤ s0.1.gates.length := Nat.le_trans h3n hs0.1.length_le
      have hpure_v : PureInX s0.1 (3 + v.val) :=
        pureInX_mono hs0.1 (by omega) (hpure_base v).1
      let s1 := s0.1.emitMul (3 + v.val) s0.2
      have hs1 := s0.1.emitMul_spec (3 + v.val) s0.2 ι xyz_ax
      have hs1_lin : LinearInYZ s1.1 s1.2 := linearInYZ_emitMul_pure_left hpure_v hs0.2.2.2.1
      have hv_ax : xyz_ax ⟨v.val, by omega⟩ = x v := by
        dsimp only [xyz_ax, ipsAxiomSub]; simp [hv_lt]
      have hs1_val : s1.1.evalWire ι xyz_ax s1.2 =
          x v * (((dedupMono ms).map x).prod - (ms.map x).prod) := by
        rw [hs1.2.2.2.1, hs0.1.evalWire_eq (by omega), (hpure_base v).2 xyz_ax, hv_ax, hs0.2.2.2.2]
      let d := dedupMono ms
      have hd_len : d.length ≤ ms.length := by
        have hsub : ∀ u ∈ d, u ∈ ms := fun u hu => (dedupMono_nodup_and_mem ms).2 u |>.mp hu
        exact nodup_length_le_of_subset d ms (dedupMono_nodup_and_mem ms).1 hsub
      have hl0 : s0.1.gates.length ≤ b.gates.length + (ms.length + 6) * ms.length := hs0.2.1
      by_cases hv : v ∈ d
      · simp only [d, hv, ↓reduceIte]
        have hs1_seed : s1.1.Seeded := hs0_seed.mono hs1.1
        let restVars := (d.erase v).map fun u => 3 + u.val
        have hr_lt : ∀ w ∈ restVars, w < s1.1.gates.length := by
          intro w hw; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
          have hs1_len : s1.1.gates.length = s0.1.gates.length + 1 := hs1.2.1
          have := u.isLt; omega
        have hr_pure : ∀ w ∈ restVars, PureInX s1.1 w := by
          intro w hw; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
          exact pureInX_mono (hs0.1.trans hs1.1) (by have := u.isLt; omega) (hpure_base u).1
        let s2 := s1.1.emitProd restVars
        have hs2 := s1.1.emitProd_spec restVars hs1_seed hr_lt ι xyz_ax
        have hs2_pure : PureInX s2.1 s2.2 := pureInX_emitProd restVars hs1_seed hr_lt hr_pure
        let s3 := s2.1.emitVar ⟨n + axioms.length + v.val, by omega⟩
        have hs3 := s2.1.emitVar_spec ⟨n + axioms.length + v.val, by omega⟩ ι xyz_ax
        have hs3_lin : LinearInYZ s3.1 s3.2 := linearInYZ_emitVarZ s2.1 v
        let s4 := s3.1.emitMul s2.2 s3.2
        have hs4 := s3.1.emitMul_spec s2.2 s3.2 ι xyz_ax
        have hs4_lin : LinearInYZ s4.1 s4.2 :=
          linearInYZ_emitMul_pure_left (pureInX_mono hs3.1 hs2.2.2.1 hs2_pure) hs3_lin
        have hs1_lt_s4 : s1.2 < s4.1.gates.length :=
          Nat.lt_of_lt_of_le hs1.2.2.1 (hs2.1.trans (hs3.1.trans hs4.1)).length_le
        have hs4_seed : s4.1.Seeded := hs1_seed.mono (hs2.1.trans (hs3.1.trans hs4.1))
        let s5 := s4.1.emitSub s1.2 s4.2
        have hs5 := s4.1.emitSub_spec hs4_seed hs1_lt_s4 s4.2 ι xyz_ax
        have hs5_lin : LinearInYZ s5.1 s5.2 :=
          linearInYZ_emitSub hs4_seed hs1_lt_s4
            (linearInYZ_mono (hs2.1.trans (hs3.1.trans hs4.1)) hs1.2.2.1 hs1_lin) hs4_lin
        have hp_all : b.IsPrefix s5.1 :=
          hs0.1.trans (hs1.1.trans (hs2.1.trans (hs3.1.trans (hs4.1.trans hs5.1))))
        refine ⟨hp_all, ?_, hs5.2.2.1, hs5_lin, ?_⟩
        · change s5.1.gates.length ≤ b.gates.length + ((v :: ms).length + 6) * (v :: ms).length
          have hrest_le : restVars.length ≤ ms.length := by
            simp only [restVars, List.length_map]
            exact Nat.le_trans List.length_erase_le hd_len
          have hl5 : s5.1.gates.length = s0.1.gates.length + restVars.length + 5 := by
            change (s4.1.emitSub s1.2 s4.2).1.gates.length = _
            rw [hs5.2.1, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]; omega
          simp only [List.length_cons]
          have halg : (ms.length + 6) * ms.length + ms.length + 5 ≤
              (ms.length + 1 + 6) * (ms.length + 1) := by
            have hmul : (ms.length + 1 + 6) * (ms.length + 1) =
                (ms.length + 6) * ms.length + 2 * ms.length + 7 := by ring
            omega
          omega
        · rw [hs5.2.2.2.1, (hs2.1.trans (hs3.1.trans hs4.1)).evalWire_eq hs1.2.2.1, hs1_val,
            hs4.2.2.2.1, hs3.1.evalWire_eq hs2.2.2.1, hs2.2.2.2.1, hs3.2.2.2.1]
          have hr_eval : (restVars.map (s1.1.evalWire ι xyz_ax)).prod =
              (((d.erase v).map x)).prod := by
            rw [List.map_map]; apply congrArg List.prod; apply List.map_congr_left
            intro u _; dsimp only [Function.comp_def]
            rw [(hs0.1.trans hs1.1).evalWire_eq (by have := u.isLt; omega),
              (hpure_base u).2 xyz_ax]
            dsimp only [xyz_ax, ipsAxiomSub]; simp [u.isLt]
          have hz_eval : xyz_ax ⟨n + axioms.length + v.val, by omega⟩ = x v ^ 2 - x v := by
            dsimp only [xyz_ax, ipsAxiomSub]
            have hnx : ¬ (n + axioms.length + v.val < n) := by omega
            have hny : ¬ (n + axioms.length + v.val < n + axioms.length) := by omega
            simp [hnx, hny, Nat.add_sub_cancel_left]
          rw [hr_eval, hz_eval]
          have hdup : dedupMono (v :: ms) = d := by simp [dedupMono, d, hv]
          have hd_split := prod_erase_eq v d (dedupMono_nodup_and_mem ms).1 hv x
          rw [hdup, List.map_cons, List.prod_cons]
          dsimp only [d] at hd_split ⊢
          rw [hd_split]; ring
      · simp only [d, hv, ↓reduceIte]
        refine ⟨hs0.1.trans hs1.1, ?_, hs1.2.2.1, hs1_lin, ?_⟩
        · change s1.1.gates.length ≤ b.gates.length + ((v :: ms).length + 6) * (v :: ms).length
          have hl1 : s1.1.gates.length = s0.1.gates.length + 1 := hs1.2.1
          simp only [List.length_cons]
          have halg : (ms.length + 6) * ms.length + 1 ≤
              (ms.length + 1 + 6) * (ms.length + 1) := by
            have hmul : (ms.length + 1 + 6) * (ms.length + 1) =
                (ms.length + 6) * ms.length + 2 * ms.length + 7 := by ring
            omega
          omega
        · have hdup : dedupMono (v :: ms) = v :: d := by simp [dedupMono, d, hv]
          rw [hs1_val, hdup, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
          ring

private def emitPolyCanonicalDiff {n M : Nat} (b : AlgBuilder (ZMod 2) (n + M + n)) :
    F2Poly n → AlgBuilder (ZMod 2) (n + M + n) × List Nat
  | [] => (b, [])
  | m :: ms =>
      let sm := emitMonoReduceDiff b m
      let sr := emitPolyCanonicalDiff sm.1 ms
      (sr.1, sm.2 :: sr.2)

private theorem emitPolyCanonicalDiff_spec {S : Type} [CommRing S] {n : Nat}
    (axioms : List (AlgCircuit (ZMod 2) n)) (ι : ZMod 2 →+* S) (x : Fin n → S) :
    let xyz_ax : Fin (n + axioms.length + n) → S :=
      fun idx => (ipsAxiomSub (ZMod 2) axioms idx).evalHom ι x
    ∀ (p : F2Poly n) {b : AlgBuilder (ZMod 2) (n + axioms.length + n)}
      (hs : b.Seeded) (h3n : 3 + n ≤ b.gates.length)
      (hpure_base : ∀ u : Fin n, PureInX b (3 + u.val) ∧
        (∀ xyz, b.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩)),
      b.IsPrefix (emitPolyCanonicalDiff b p).1 ∧
      (emitPolyCanonicalDiff b p).1.gates.length ≤
        b.gates.length + 6 * (f2PolySymbolSize p) ^ 2 ∧
      (emitPolyCanonicalDiff b p).2.length = p.length ∧
      (∀ w ∈ (emitPolyCanonicalDiff b p).2, w < (emitPolyCanonicalDiff b p).1.gates.length) ∧
      (∀ w ∈ (emitPolyCanonicalDiff b p).2, LinearInYZ (emitPolyCanonicalDiff b p).1 w) ∧
      ((emitPolyCanonicalDiff b p).2.map ((emitPolyCanonicalDiff b p).1.evalWire ι xyz_ax)).sum =
        f2PolyEvalHom (p.map (F2Monomial.reduce n)) x - f2PolyEvalHom p x := by
  intro xyz_ax p
  induction p with
  | nil =>
      intro b _ _ _
      dsimp only [emitPolyCanonicalDiff, f2PolyEvalHom]
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl, ?_, ?_, by simp⟩
      · intro _ h; cases h
      · intro _ h; cases h
  | cons m ms ih =>
      intro b hs h3n hpure_base
      dsimp only [emitPolyCanonicalDiff]
      let sm := emitMonoReduceDiff b m
      have hsm := emitMonoReduceDiff_spec axioms ι x m hs h3n hpure_base
      have hsr := ih (hs.mono hsm.1) (Nat.le_trans h3n hsm.1.length_le)
        (fun u => ⟨pureInX_mono hsm.1 (by have := u.isLt; omega) (hpure_base u).1,
          fun xyz => (hsm.1.evalWire_eq (by have := u.isLt; omega) ι xyz).trans
            ((hpure_base u).2 xyz)⟩)
      refine ⟨hsm.1.trans hsr.1, ?_, ?_, ?_, ?_, ?_⟩
      · change (emitPolyCanonicalDiff sm.1 ms).1.gates.length ≤ _
        have h1 : sm.1.gates.length ≤ b.gates.length + (m.length + 6) * m.length := hsm.2.1
        have h2 : (emitPolyCanonicalDiff sm.1 ms).1.gates.length ≤
            sm.1.gates.length + 6 * (f2PolySymbolSize ms) ^ 2 := hsr.2.1
        have hf2_cons : f2PolySymbolSize (m :: ms) = (m.length + 1) + f2PolySymbolSize ms := by
          simp only [f2PolySymbolSize, List.map_cons, List.sum_cons]; omega
        rw [hf2_cons]
        let A := m.length + 1
        let B := f2PolySymbolSize ms
        have hmA : (m.length + 6) * m.length ≤ 6 * A ^ 2 := by
          dsimp only [A]
          have hsq : 6 * (m.length + 1) ^ 2 =
              6 * (m.length * m.length) + 12 * m.length + 6 := by ring
          have hml : (m.length + 6) * m.length = m.length * m.length + 6 * m.length := by ring
          omega
        have hAB : 6 * A ^ 2 + 6 * B ^ 2 ≤ 6 * (A + B) ^ 2 := by
          have hsq : 6 * (A + B) ^ 2 = 6 * A ^ 2 + 6 * B ^ 2 + 12 * (A * B) := by ring
          omega
        dsimp only [A, B] at hmA hAB
        omega
      · simp only [List.length_cons]
        exact congrArg (· + 1) hsr.2.2.1
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact Nat.lt_of_lt_of_le hsm.2.2.1 hsr.1.length_le
        · exact hsr.2.2.2.1 w hr
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact linearInYZ_mono hsr.1 hsm.2.2.1 hsm.2.2.2.1
        · exact hsr.2.2.2.2.1 w hr
      · rw [List.map_cons, List.sum_cons, hsr.1.evalWire_eq hsm.2.2.1, hsm.2.2.2.2,
          dedupMono_prod_eq_reduce, hsr.2.2.2.2.2]
        unfold f2PolyEvalHom
        simp only [List.map_cons, List.sum_cons]
        ring

private def findIdxEq {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else findIdxEq x ys + 1

private theorem findIdxEq_mem {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α), x ∈ xs →
      ∃ (hj : findIdxEq x xs < xs.length), xs[findIdxEq x xs]'hj = x
  | [], _, h => nomatch h
  | y :: ys, x, h => by
      dsimp only [findIdxEq]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        exact ⟨Nat.succ_pos _, rfl⟩
      · simp only [hyx, ↓reduceIte]
        have htl : x ∈ ys := (List.mem_cons.mp h).resolve_left (fun hxy => hyx hxy.symm)
        obtain ⟨hj, hget⟩ := findIdxEq_mem ys x htl
        exact ⟨Nat.succ_lt_succ hj, hget⟩

private def emitF2PCStep {n : Nat} (cnf : CNF n)
    (b : AlgBuilder (ZMod 2) (n + (cnfToPolySystem (ZMod 2) cnf).length + n))
    (prev : List (F2Poly n)) (lineWires : List Nat) :
    F2PCStep n → AlgBuilder (ZMod 2) (n + (cnfToPolySystem (ZMod 2) cnf).length + n) × Nat
  | .axiomClause c =>
      let j := findIdxEq c cnf
      if hj : j < (cnfToPolySystem (ZMod 2) cnf).length then
        b.emitVar ⟨n + j, by omega⟩
      else
        (b, 0)
  | .add i j =>
      b.emitAdd (lineWires.getD i 0) (lineWires.getD j 0)
  | .mulVar i v =>
      b.emitMul (3 + v.val) (lineWires.getD i 0)
  | .canonical i =>
      let p := prev.getD i []
      let sc := emitPolyCanonicalDiff b p
      let ssum := sc.1.emitSum sc.2
      ssum.1.emitAdd (lineWires.getD i 0) ssum.2

private def emitF2PCSteps {n : Nat} (cnf : CNF n)
    (b : AlgBuilder (ZMod 2) (n + (cnfToPolySystem (ZMod 2) cnf).length + n))
    (prev : List (F2Poly n)) (lineWires : List Nat) :
    List (F2PCStep n) →
      AlgBuilder (ZMod 2) (n + (cnfToPolySystem (ZMod 2) cnf).length + n) × List Nat
  | [] => (b, lineWires)
  | s :: ss =>
      let res := emitF2PCStep cnf b prev lineWires s
      emitF2PCSteps cnf res.1 (prev ++ [s.poly prev]) (lineWires ++ [res.2]) ss

private theorem f2PCRun_mem_of_mem_prev {n : Nat} :
    ∀ (steps : List (F2PCStep n)) (prev : List (F2Poly n)) {p : F2Poly n},
      p ∈ prev → p ∈ f2PCRun prev steps
  | [], _, _, hp => hp
  | s :: ss, prev, _, hp =>
      f2PCRun_mem_of_mem_prev ss (prev ++ [s.poly prev]) (List.mem_append_left _ hp)

private theorem getD_snoc {α : Type} (xs : List α) (a d : α) (k : Nat) :
    (xs ++ [a]).getD k d =
      if k < xs.length then xs.getD k d else if k = xs.length then a else d := by
  by_cases hk : k < xs.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, hk]
  · by_cases heq : k = xs.length
    · subst heq; simp [getD_snoc_self]
    · have hge : (xs ++ [a]).length ≤ k := by simp; omega
      simp [hk, heq, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem emitF2PCSteps_spec {S : Type} [CommRing S] {n : Nat}
    (cnf : CNF n) (M_poly : Nat) (ι : ZMod 2 →+* S) (x : Fin n → S) :
    let axioms := cnfToPolySystem (ZMod 2) cnf
    let xyz_ax : Fin (n + axioms.length + n) → S :=
      fun idx => (ipsAxiomSub (ZMod 2) axioms idx).evalHom ι x
    ∀ (steps : List (F2PCStep n)) (prev : List (F2Poly n)) (lineWires : List Nat)
      {b : AlgBuilder (ZMod 2) (n + axioms.length + n)}
      (hs : b.Seeded) (h3n : 3 + n ≤ b.gates.length)
      (hpure_base : ∀ u : Fin n, PureInX b (3 + u.val) ∧
        (∀ xyz, b.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩))
      (hval : f2PCStepsValid cnf prev steps = true)
      (hM : 1 ≤ M_poly ∧ ∀ p ∈ f2PCRun prev steps, f2PolySymbolSize p ≤ M_poly)
      (hlw_len : lineWires.length = prev.length)
      (hlw_lt : ∀ k : Nat, lineWires.getD k 0 < b.gates.length)
      (hlw_lin : ∀ k : Nat, LinearInYZ b (lineWires.getD k 0))
      (hlw_eval : ∀ k : Nat, b.evalWire ι xyz_ax (lineWires.getD k 0) =
        f2PolyEvalHom (prev.getD k []) x),
      let out := emitF2PCSteps cnf b prev lineWires steps
      b.IsPrefix out.1 ∧
      out.1.gates.length ≤ b.gates.length + steps.length * (7 * M_poly ^ 2 + 2) ∧
      out.2.length = (f2PCRun prev steps).length ∧
      (∀ k : Nat, out.2.getD k 0 < out.1.gates.length) ∧
      (∀ k : Nat, LinearInYZ out.1 (out.2.getD k 0)) ∧
      (∀ k : Nat, out.1.evalWire ι xyz_ax (out.2.getD k 0) =
        f2PolyEvalHom ((f2PCRun prev steps).getD k []) x) := by
  intro axioms xyz_ax steps
  induction steps with
  | nil =>
      intro prev lineWires b _ _ _ _ _ hlw_len hlw_lt hlw_lin hlw_eval
      dsimp only [emitF2PCSteps, f2PCRun]
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, hlw_len, hlw_lt, hlw_lin, hlw_eval⟩
  | cons s ss ih =>
      intro prev lineWires b hs h3n hpure_base hval hM hlw_len hlw_lt hlw_lin hlw_eval
      dsimp only [f2PCStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      let res := emitF2PCStep cnf b prev lineWires s
      have hstep :
          b.IsPrefix res.1 ∧
          res.1.gates.length ≤ b.gates.length + (7 * M_poly ^ 2 + 2) ∧
          res.2 < res.1.gates.length ∧
          LinearInYZ res.1 res.2 ∧
          res.1.evalWire ι xyz_ax res.2 = f2PolyEvalHom (s.poly prev) x := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hval.1
            obtain ⟨hj, hget⟩ := findIdxEq_mem cnf c hc
            let j := findIdxEq c cnf
            have hj_ax : j < (cnfToPolySystem (ZMod 2) cnf).length := by
              rw [cnfToPolySystem, List.length_map]; exact hj
            dsimp only [res, emitF2PCStep, F2PCStep.poly]
            simp only [j, hj_ax, ↓reduceDIte]
            have hv := b.emitVar_spec ⟨n + j, by dsimp only [axioms]; omega⟩ ι xyz_ax
            refine ⟨hv.1, by rw [hv.2.1]; omega, hv.2.2.1,
              linearInYZ_emitVarY b ⟨j, hj_ax⟩, ?_⟩
            rw [hv.2.2.2.1, clauseToF2Poly_evalHom_eq ι c x]
            dsimp only [xyz_ax, ipsAxiomSub]
            have hnx : ¬ (n + j < n) := by omega
            have hny : n + j < n + axioms.length := by dsimp only [axioms]; omega
            simp only [hnx, hny, ↓reduceDIte, Nat.add_sub_cancel_left]
            simp only [axioms, cnfToPolySystem, List.getElem_map, j, hget]
        | add i j =>
            dsimp only [res, emitF2PCStep, F2PCStep.poly]
            have ha := b.emitAdd_spec (lineWires.getD i 0) (lineWires.getD j 0) ι xyz_ax
            refine ⟨ha.1, by rw [ha.2.1]; omega, ha.2.2.1,
              linearInYZ_emitAdd (hlw_lin i) (hlw_lin j), ?_⟩
            rw [ha.2.2.2.1, hlw_eval i, hlw_eval j, f2PolyEvalHom_add]
        | mulVar i v =>
            dsimp only [res, emitF2PCStep, F2PCStep.poly]
            have hm := b.emitMul_spec (3 + v.val) (lineWires.getD i 0) ι xyz_ax
            refine ⟨hm.1, by rw [hm.2.1]; omega, hm.2.2.1,
              linearInYZ_emitMul_pure_left (hpure_base v).1 (hlw_lin i), ?_⟩
            rw [hm.2.2.2.1, (hpure_base v).2 xyz_ax, hlw_eval i, f2PolyEvalHom_mulMono]
            dsimp only [xyz_ax, ipsAxiomSub]
            have hv_lt : v.val < n := v.isLt
            simp [hv_lt]
        | canonical i =>
            dsimp only [res, emitF2PCStep, F2PCStep.poly]
            let p := prev.getD i []
            have hp_le : f2PolySymbolSize p ≤ M_poly := by
              by_cases hi : i < prev.length
              · have hp_mem : p ∈ prev := by
                  dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                  exact List.getElem_mem hi
                exact hM.2 p (f2PCRun_mem_of_mem_prev (F2PCStep.canonical i :: ss) prev hp_mem)
              · have hp_nil : p = [] := by
                  dsimp only [p]; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by omega)]; rfl
                rw [hp_nil]; dsimp only [f2PolySymbolSize]; exact hM.1
            let sc := emitPolyCanonicalDiff b p
            have hsc := emitPolyCanonicalDiff_spec axioms ι x p hs h3n hpure_base
            have hsc_seed : sc.1.Seeded := hs.mono hsc.1
            let ssum := sc.1.emitSum sc.2
            have hssum := sc.1.emitSum_spec sc.2 hsc_seed hsc.2.2.2.1 ι xyz_ax
            have hssum_lin : LinearInYZ ssum.1 ssum.2 :=
              linearInYZ_emitSum hsc_seed sc.2 hsc.2.2.2.1 hsc.2.2.2.2.1
            let sadd := ssum.1.emitAdd (lineWires.getD i 0) ssum.2
            have hsadd := ssum.1.emitAdd_spec (lineWires.getD i 0) ssum.2 ι xyz_ax
            have hp_all : b.IsPrefix sadd.1 := hsc.1.trans (hssum.1.trans hsadd.1)
            have hsadd_lin : LinearInYZ sadd.1 sadd.2 :=
              linearInYZ_emitAdd
                (linearInYZ_mono (hsc.1.trans hssum.1) (hlw_lt i) (hlw_lin i))
                hssum_lin
            refine ⟨hp_all, ?_, hsadd.2.2.1, hsadd_lin, ?_⟩
            · change sadd.1.gates.length ≤ b.gates.length + (7 * M_poly ^ 2 + 2)
              have hl1 : sadd.1.gates.length = sc.1.gates.length + p.length + 1 := by
                change (ssum.1.emitAdd (lineWires.getD i 0) ssum.2).1.gates.length = _
                rw [hsadd.2.1, hssum.2.1, hsc.2.2.1]
              have hl0 : sc.1.gates.length ≤ b.gates.length + 6 * (f2PolySymbolSize p) ^ 2 := hsc.2.1
              have hplen : p.length ≤ f2PolySymbolSize p := by
                unfold f2PolySymbolSize
                clear * -
                induction p with
                | nil => simp
                | cons _ tl ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
              have hsq1 : f2PolySymbolSize p ≤ (f2PolySymbolSize p) ^ 2 := by
                have hpos : 1 ≤ f2PolySymbolSize p := by unfold f2PolySymbolSize; omega
                calc f2PolySymbolSize p = f2PolySymbolSize p * 1 := (Nat.mul_one _).symm
                  _ ≤ f2PolySymbolSize p * f2PolySymbolSize p := Nat.mul_le_mul_left _ hpos
                  _ = (f2PolySymbolSize p) ^ 2 := (Nat.pow_two _).symm
              have hsqM : (f2PolySymbolSize p) ^ 2 ≤ M_poly ^ 2 := Nat.pow_le_pow_left hp_le 2
              omega
            · rw [hsadd.2.2.2.1, (hsc.1.trans hssum.1).evalWire_eq (hlw_lt i), hlw_eval i,
                hssum.2.2.2.1, hsc.2.2.2.2.2, ← f2PolyEvalHom_canonical_eq_map_reduce ι p x]
              ring
      have hs' : res.1.Seeded := hs.mono hstep.1
      have h3n' : 3 + n ≤ res.1.gates.length := Nat.le_trans h3n hstep.1.length_le
      have hih := ih (prev ++ [s.poly prev]) (lineWires ++ [res.2]) hs' h3n'
        (fun u => ⟨pureInX_mono hstep.1 (by have := u.isLt; omega) (hpure_base u).1,
          fun xyz => (hstep.1.evalWire_eq (by have := u.isLt; omega) ι xyz).trans
            ((hpure_base u).2 xyz)⟩)
        hval.2 hM (by simp [hlw_len])
        (fun k => by
          rw [getD_snoc]
          split_ifs
          · exact Nat.lt_of_lt_of_le (hlw_lt k) hstep.1.length_le
          · exact hstep.2.2.1
          · omega)
        (fun k => by
          rw [getD_snoc]
          split_ifs
          · exact linearInYZ_mono hstep.1 (hlw_lt k) (hlw_lin k)
          · exact hstep.2.2.2.1
          · exact linearInYZ_zero hs')
        (fun k => by
          rw [getD_snoc, getD_snoc, hlw_len]
          split_ifs
          · rw [hstep.1.evalWire_eq (hlw_lt k), hlw_eval k]
          · exact hstep.2.2.2.2
          · rw [(hs'.base_wires ι xyz_ax).2.1]; simp [f2PolyEvalHom])
      dsimp only [emitF2PCSteps, f2PCRun]
      refine ⟨hstep.1.trans hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2⟩
      have hl1 := hstep.2.1
      have hl2 := hih.2.1
      have hmul_step : (s :: ss).length * (7 * M_poly ^ 2 + 2) =
          ss.length * (7 * M_poly ^ 2 + 2) + (7 * M_poly ^ 2 + 2) := by
        simp only [List.length_cons]; ring
      change (emitF2PCSteps cnf res.1 (prev ++ [s.poly prev]) (lineWires ++ [res.2]) ss).1.gates.length ≤ _
      rw [hmul_step]
      omega

private theorem mem_sum_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) {a : α}, a ∈ xs → f a ≤ (xs.map f).sum
  | [], _, h => nomatch h
  | x :: xs, a, h => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hr
      · omega
      · have := mem_sum_le f xs hr; omega

private theorem f2pcSteps_main_spec {S : Type} [CommRing S] {n : Nat} {cnf : CNF n}
    (π : F2PCProof cnf) (ι : ZMod 2 →+* S) (x : Fin n → S) :
    let axioms := cnfToPolySystem (ZMod 2) cnf
    let out := emitF2PCSteps cnf (initIPSBuilder (ZMod 2) n axioms.length) [] [] π.steps
    let w_out := out.2.getD (π.steps.length - 1) 0
    out.1.gates.length ≤ 3 + n + π.steps.length * (7 * (f2pcSize π) ^ 2 + 2) ∧
    LinearInYZ out.1 w_out ∧
    out.1.evalWire ι (fun idx => (ipsAxiomSub (ZMod 2) axioms idx).evalHom ι x) w_out = 1 := by
  intro axioms out w_out
  have hb₀ := initIPSBuilder_spec (ZMod 2) n axioms.length
  have hs₀ : (initIPSBuilder (ZMod 2) n axioms.length).Seeded := hb₀.1
  have hb₀_len : (initIPSBuilder (ZMod 2) n axioms.length).gates.length = 3 + n := hb₀.2.1
  have hM : 1 ≤ f2pcSize π ∧ ∀ p ∈ f2PCRun [] π.steps, f2PolySymbolSize p ≤ f2pcSize π := by
    refine ⟨by unfold f2pcSize; omega, fun p hp => ?_⟩
    have hle := mem_sum_le f2PolySymbolSize (f2PCRun [] π.steps) hp
    unfold f2pcSize; omega
  have hout := emitF2PCSteps_spec cnf (f2pcSize π) ι x π.steps [] [] hs₀ (by omega)
    (fun u => ⟨(hb₀.2.2.1 u).1, fun xyz => hb₀.2.2.2 ι xyz u⟩) π.valid hM rfl
    (fun _ => by simp; omega) (fun _ => by simp; exact linearInYZ_zero hs₀)
    (fun _ => by simp [(hs₀.base_wires ι _).2.1, f2PolyEvalHom])
  refine ⟨by have h := hout.2.1; rw [hb₀_len] at h; exact h,
    hout.2.2.2.2.1 (π.steps.length - 1), ?_⟩
  have hev := hout.2.2.2.2.2 (π.steps.length - 1)
  change out.1.evalWire ι _ w_out = _ at hev
  rw [hev, π.last_one]; simp [f2PolyEvalHom]

/-- **Compile `F2PCProof` into Both `IPSProof (ZMod 2)` and `LinearIPSProof (ZMod 2)`
(`100%` `[propext, Quot.sound]`):**
Every multilinear `𝔽₂` Polynomial Calculus refutation `π : F2PCProof cnf` compiles to an explicit
`IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) cnf)` of size at most `9 * (f2pcSize π) ^ 3 + n + 4`
and a companion `LinearIPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) cnf)`. -/
def f2pc_to_ips_and_linearIPS {n : Nat} {cnf : CNF n} (π : F2PCProof cnf) :
    IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) cnf) ×
      LinearIPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) cnf) :=
  let axioms := cnfToPolySystem (ZMod 2) cnf
  let out := emitF2PCSteps cnf (initIPSBuilder (ZMod 2) n axioms.length) [] [] π.steps
  extractIPSAndLinearIPS axioms out.1 (out.2.getD (π.steps.length - 1) 0)
    (f2pcSteps_main_spec (S := ZMod 2) π (RingHom.id (ZMod 2)) (fun _ => 0)).2.1
    (fun ι x => (f2pcSteps_main_spec π ι x).2.2)

/-- Explicit cubic circuit-size bound for `f2pc_to_ips_and_linearIPS`. -/
theorem f2pc_to_ips_size_le {n : Nat} {cnf : CNF n} (π : F2PCProof cnf) :
    (f2pc_to_ips_and_linearIPS π).1.size ≤ 9 * (f2pcSize π) ^ 3 + n + 4 := by
  unfold f2pc_to_ips_and_linearIPS extractIPSAndLinearIPS IPSProof.size AlgCircuit.size
    AlgBuilder.toCircuit
  dsimp only
  have h1 := (f2pcSteps_main_spec (S := ZMod 2) π (RingHom.id (ZMod 2)) (fun _ => 0)).1
  have hs1 : 1 ≤ f2pcSize π := by unfold f2pcSize; omega
  have hsteps_le : π.steps.length ≤ f2pcSize π := by unfold f2pcSize; omega
  have hmul : π.steps.length * (7 * (f2pcSize π) ^ 2 + 2) ≤ 9 * (f2pcSize π) ^ 3 := by
    have h2 : 7 * (f2pcSize π) ^ 2 + 2 ≤ 9 * (f2pcSize π) ^ 2 := by
      have hsq1 : 1 ≤ (f2pcSize π) ^ 2 := Nat.one_le_pow 2 (f2pcSize π) hs1
      omega
    calc π.steps.length * (7 * (f2pcSize π) ^ 2 + 2)
        ≤ f2pcSize π * (9 * (f2pcSize π) ^ 2) := Nat.mul_le_mul hsteps_le h2
      _ = 9 * (f2pcSize π) ^ 3 := by ring
  omega

/-- **Grochow–Pitassi Simulation of `𝔽₂` Polynomial Calculus (`ips_p_simulates_f2pc`):**
`ipsCNFSystem (ZMod 2)` `p`-simulates `f2PCSystem` with cubic size overhead. -/
theorem ips_p_simulates_f2pc : PSimulates (ipsCNFSystem (ZMod 2)) f2PCSystem := by
  refine ⟨10, 3, fun {n cnf} π => ?_⟩
  refine ⟨(f2pc_to_ips_and_linearIPS π).1, ?_⟩
  have hb := f2pc_to_ips_size_le π
  let Z := f2pcSize π + cnfSize cnf + n + 2
  change (f2pc_to_ips_and_linearIPS π).1.size ≤ 10 * Z ^ 3
  have hp3 : (f2pcSize π) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left (by dsimp only [Z]; omega) 3
  have hnZ3 : n + 4 ≤ Z ^ 3 := by
    have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
    have hnZ : n + 4 ≤ 2 * Z := by dsimp only [Z]; omega
    have h2Z : 2 * Z ≤ Z ^ 3 := by
      calc 2 * Z ≤ Z * Z := Nat.mul_le_mul_right Z hZ2
        _ = Z * Z * 1 := (Nat.mul_one _).symm
        _ ≤ Z * Z * Z := Nat.mul_le_mul_left _ (by omega)
        _ = Z ^ 3 := by ring
    omega
  omega

end PNP.IdealProofSystem

