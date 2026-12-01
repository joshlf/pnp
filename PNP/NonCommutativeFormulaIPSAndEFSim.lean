/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Tactic.NoncommRing
import PNP.RazShpilkaDeterministicNCPIT
import PNP.PKFregeToFregeCompiler
import PNP.IdealProofSystemSimulations

/-!
# Non-Commutative Formula IPS, Deterministic Verifiability, and Forward `p`-Simulations

This module formalizes the non-commutative Ideal Proof System (`NCFormula-IPS`) of
Hrubeš–Tzameret (*SICOMP* 2015) and Li–Tzameret–Wang (*FOCS* 2013 / *SICOMP* 2018), together with
its extension-variable variant (`NCFormula-ExtIPS`), over arbitrary fields `F`:

* **CNF & Algebraic Axiom Encodings (`Section 1`)**: Non-commutative formula substitution
  `NCFormula.subst`, literal falsity polynomials `litZeroPoly`, clause falsity polynomials
  `clauseZeroPoly_F`, Boolean axioms `boolAxiomPoly` (`x_i^2 - x_i`), and commutator axioms
  `commAxiomPoly` (`x_i x_j - x_j x_i`).
* **Pure Non-Commutative Formula IPS (`Section 2`)**: `NCFormulaIPSProof F cnf`, unconditional
  soundness (`ncFormulaIPS_sound`), deterministic polynomial-time Cook–Reckhow verification via
  Raz–Shpilka (`ncFormulaIPS_check_eq_true_iff`, `ncFormulaIPS_is_cook_reckhow_system`), and
  `ncFormulaIPSSystem F : CNFProofSystem`.
* **Extension-Augmented `NCFormula-ExtIPS` (`Section 3`)**: `NCFormulaExtIPSProof F cnf` using
  acyclic Boolean extension definitions, unconditional soundness (`ncFormulaExtIPS_sound`),
  Cook–Reckhow verifiability, and `ncFormulaExtIPSSystem F : CNFProofSystem`.
* **Null-Witness Calculus & Telescoping Compiler (`Sections 4–5`)**: Bilinear commutator
  expansion (`commWitness`, `O(|U|^2 * |V|^2)`), `FregeFormula` Boolean idempotence expansion
  (`boolIdemWitness`, `O(|φ|^4)`), and polynomial-size telescoping product compilation from
  any `EFDeriv` / `FregeProof` (`compileEFDerivToNCExtIPS`, `compileFregeToNCIPS`).
* **Forward `p`-Simulations (`Section 6`)**:
  - `ncFormulaIPS_p_simulates_pkFrege` (`PSimulates (ncFormulaIPSSystem F) pkFregeSystem`)
  - `ncFormulaIPS_p_simulates_fregeSymbol` (`PSimulates (ncFormulaIPSSystem F) fregeSymbolSystem`)
  - `ncFormulaIPS_p_simulates_dagRes` (`PSimulates (ncFormulaIPSSystem F) dagResSystem`)
  - `ncFormulaIPS_p_simulates_treeRes` (`PSimulates (ncFormulaIPSSystem F) treeResSystem`)
  - `ncFormulaExtIPS_p_simulates_ef` (`PSimulates (ncFormulaExtIPSSystem F) efSymbolSystem`)
  - `ncFormulaExtIPS_p_simulates_er` (`PSimulates (ncFormulaExtIPSSystem F) erSystem`).

## Prior art and references

* Pavel Hrubeš and Iddo Tzameret (2015), *Short proofs for determinant identities*,
  SIAM J. Comput. 44(2):340–383.
* Fu Li, Iddo Tzameret, and Zhengyu Wang (2018), *Non-commutative formulas and their
  applications in propositional proof complexity*, SIAM J. Comput. 47(3):1164–1200.
-/

namespace PNP.NonCommutativeFormulaIPSAndEFSim

open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ExtendedFregeTFNPWitnessing
open PNP.ExtendedResAndPR
open PNP.PKFregeToFregeCompiler
open PNP.BussFregePHP

/-! ## Section 1: Formula Substitution and Algebraic CNF Encodings -/

/-- Substitute an assignment of formulas `σ : Fin n → NCFormula R m` into `F : NCFormula R n`. -/
def substFormula {R : Type*} {n m : Nat} (σ : Fin n → NCFormula R m) :
    NCFormula R n → NCFormula R m
  | .const c => .const c
  | .var i => σ i
  | .add f g => .add (substFormula σ f) (substFormula σ g)
  | .neg f => .neg (substFormula σ f)
  | .mul f g => .mul (substFormula σ f) (substFormula σ g)

/-- Substitution commutes with pointwise evaluation `NCFormula.evalPoint`. -/
@[simp]
theorem evalPoint_substFormula {R : Type*} [Ring R] {n m : Nat}
    (σ : Fin n → NCFormula R m) (F : NCFormula R n) (x : Fin m → R) :
    (substFormula σ F).evalPoint x = F.evalPoint (fun i => (σ i).evalPoint x) := by
  induction F with
  | const c => rfl
  | var i => rfl
  | add f g ihf ihg => simp [substFormula, NCFormula.evalPoint, ihf, ihg]
  | neg f ih => simp [substFormula, NCFormula.evalPoint, ih]
  | mul f g ihf ihg => simp [substFormula, NCFormula.evalPoint, ihf, ihg]

/-- Substitution commutes with formal evaluation `NCFormula.evalFormal`. -/
@[simp]
theorem evalFormal_substFormula {R : Type*} [CommRing R] {n m : Nat}
    (σ : Fin n → NCFormula R m) (F : NCFormula R n) :
    (substFormula σ F).evalFormal =
      evalNCPolyAlg (fun i => (σ i).evalFormal) F.evalFormal := by
  induction F with
  | const c =>
    rw [substFormula, NCFormula.evalFormal, NCFormula.evalFormal, evalNCPolyAlg_ncC]
    rfl
  | var i => simp [substFormula, NCFormula.evalFormal]
  | add f g ihf ihg => simp [substFormula, NCFormula.evalFormal, ihf, ihg]
  | neg f ih => simp [substFormula, NCFormula.evalFormal, ih]
  | mul f g ihf ihg => simp [substFormula, NCFormula.evalFormal, ihf, ihg]

/-- Renaming output variables distributes over `substFormula`. -/
@[simp]
theorem mapVars_substFormula {R : Type*} {n m k : Nat}
    (ρ : Fin m → Fin k) (σ : Fin n → NCFormula R m) (F : NCFormula R n) :
    (substFormula σ F).mapVars ρ = substFormula (fun i => (σ i).mapVars ρ) F := by
  induction F with
  | const _ | var _ => rfl
  | add f g ihf ihg => simp [substFormula, NCFormula.mapVars, ihf, ihg]
  | neg f ih => simp [substFormula, NCFormula.mapVars, ih]
  | mul f g ihf ihg => simp [substFormula, NCFormula.mapVars, ihf, ihg]

/-- If two substitutions agree on `evalFormal` at every variable, their formula substitutions
have identical `evalFormal`. -/
theorem evalFormal_substFormula_congr {R : Type*} [CommRing R] {n m : Nat}
    {σ₁ σ₂ : Fin n → NCFormula R m}
    (h : ∀ i : Fin n, (σ₁ i).evalFormal = (σ₂ i).evalFormal) (F : NCFormula R n) :
    (substFormula σ₁ F).evalFormal = (substFormula σ₂ F).evalFormal := by
  rw [evalFormal_substFormula, evalFormal_substFormula]
  exact congrArg (fun f => evalNCPolyAlg f F.evalFormal) (funext h)

/-- Renaming variables via `mapVars` commutes with `evalFormal` via `renameNCPoly`. -/
@[simp]
theorem evalFormal_mapVars_eq_rename {R : Type*} [CommRing R] {n m : Nat}
    (σ : Fin n → Fin m) (F : NCFormula R n) :
    (F.mapVars σ).evalFormal = renameNCPoly σ F.evalFormal := by
  induction F with
  | const c => simp [NCFormula.mapVars, NCFormula.evalFormal]
  | var i => simp [NCFormula.mapVars, NCFormula.evalFormal]
  | add f g ihf ihg => simp [NCFormula.mapVars, NCFormula.evalFormal, ihf, ihg]
  | neg f ih => simp [NCFormula.mapVars, NCFormula.evalFormal, ih]
  | mul f g ihf ihg => simp [NCFormula.mapVars, NCFormula.evalFormal, ihf, ihg]

/-- `substFormula` after `mapVars` equals `substFormula` with composed substitution. -/
@[simp]
theorem substFormula_mapVars {R : Type*} {n m k : Nat}
    (σ : Fin m → NCFormula R k) (ρ : Fin n → Fin m) (F : NCFormula R n) :
    substFormula σ (F.mapVars ρ) = substFormula (fun i => σ (ρ i)) F := by
  induction F with
  | const _ | var _ => rfl
  | add f g ihf ihg => simp [substFormula, NCFormula.mapVars, ihf, ihg]
  | neg f ih => simp [substFormula, NCFormula.mapVars, ih]
  | mul f g ihf ihg => simp [substFormula, NCFormula.mapVars, ihf, ihg]

/-- Pointwise evaluation of `substFormula` with `σ` replaced by `.var` where variables agree
is invariant when non-variable slots evaluate to `0`. -/
theorem size_substFormula_le {R : Type*} {n m : Nat} (σ : Fin n → NCFormula R m) (B : Nat)
    (hB : ∀ i : Fin n, (σ i).size ≤ B) (hBpos : 1 ≤ B) (F : NCFormula R n) :
    (substFormula σ F).size ≤ B * F.size := by
  induction F with
  | const _ => simpa [substFormula, NCFormula.size] using hBpos
  | var i => simpa [substFormula, NCFormula.size] using hB i
  | add f g ihf ihg =>
    simp only [substFormula, NCFormula.size]
    calc
      (substFormula σ f).size + (substFormula σ g).size + 1 ≤
          B * f.size + B * g.size + B := by omega
      _ = B * (f.size + g.size + 1) := by ring
  | neg f ih =>
    simp only [substFormula, NCFormula.size]
    calc
      (substFormula σ f).size + 1 ≤ B * f.size + B := by omega
      _ = B * (f.size + 1) := by ring
  | mul f g ihf ihg =>
    simp only [substFormula, NCFormula.size]
    calc
      (substFormula σ f).size + (substFormula σ g).size + 1 ≤
          B * f.size + B * g.size + B := by omega
      _ = B * (f.size + g.size + 1) := by ring

/-- Convert a Boolean assignment `a : Assignment n` into a `{0, 1}`-vector over ring `R`. -/
def boolVec (R : Type*) [Zero R] [One R] {n : Nat} (a : Assignment n) : Fin n → R :=
  fun i => if a i then 1 else 0

/-- Literal falsity polynomial: `1 - x_v` for positive literal `v`, and `x_v` for `¬v`. -/
def litZeroPoly (R : Type*) [One R] {n : Nat} (l : Lit n) : NCFormula R n :=
  if l.sign then NCFormula.sub (NCFormula.const 1) (NCFormula.var l.var) else NCFormula.var l.var

/-- Clause falsity polynomial: ordered product of `litZeroPoly` over the literals of `c`.
Evaluates to `0` on `boolVec R a` iff `c.eval a = true`, and `1` otherwise. -/
def clauseZeroPoly (R : Type*) [One R] {n : Nat} (c : Clause n) : NCFormula R n :=
  NCFormula.listProd (c.map (litZeroPoly R))

/-- Boolean idempotence axiom polynomial `x_i^2 - x_i`. -/
def boolAxiomPoly {R : Type*} {n : Nat} (i : Fin n) : NCFormula R n :=
  NCFormula.sub (NCFormula.mul (NCFormula.var i) (NCFormula.var i)) (NCFormula.var i)

/-- Commutator axiom polynomial `x_i * x_j - x_j * x_i`. -/
def commAxiomPoly {R : Type*} {n : Nat} (i j : Fin n) : NCFormula R n :=
  NCFormula.sub (NCFormula.mul (NCFormula.var i) (NCFormula.var j))
    (NCFormula.mul (NCFormula.var j) (NCFormula.var i))

/-- Syntactic size of `boolAxiomPoly i` is `6`. -/
lemma size_boolAxiomPoly {R : Type*} {n : Nat} (i : Fin n) :
    (boolAxiomPoly (R := R) i).size = 6 := by
  simp [boolAxiomPoly, NCFormula.size, NCFormula.sub]

/-- Syntactic size of `commAxiomPoly i j` is `8`. -/
lemma size_commAxiomPoly {R : Type*} {n : Nat} (i j : Fin n) :
    (commAxiomPoly (R := R) i j).size = 8 := by
  simp [commAxiomPoly, NCFormula.size, NCFormula.sub]
/-- Syntactic size of `litZeroPoly R l` is at most `4`. -/
lemma size_litZeroPoly_le {R : Type*} [One R] {n : Nat} (l : Lit n) :
    (litZeroPoly R l).size ≤ 4 := by
  unfold litZeroPoly
  split_ifs <;> simp [NCFormula.size, NCFormula.sub]

private lemma size_listProd_le {R : Type*} [One R] {n : Nat} :
    ∀ (xs : List (NCFormula R n)) (B : Nat), (∀ x ∈ xs, x.size ≤ B) → 1 ≤ B →
      (NCFormula.listProd xs).size ≤ B * xs.length + xs.length + 1
  | [], _, _, _ => by simp [NCFormula.listProd, NCFormula.size]
  | [x], B, h, _ => by
    have hx := h x List.mem_cons_self
    simp only [NCFormula.listProd, List.length_singleton]
    omega
  | x :: y :: rest, B, h, hB => by
    have hx := h x List.mem_cons_self
    have hrest := size_listProd_le (y :: rest) B
      (fun z hz => h z (List.mem_cons_of_mem x hz)) hB
    simp only [NCFormula.listProd, NCFormula.size, List.length_cons] at hrest ⊢
    have hmul : B * (rest.length + 1 + 1) = B * (rest.length + 1) + B := by ring
    omega

/-- Syntactic size of `clauseZeroPoly R c` is at most `5 * c.length + 1`. -/
lemma size_clauseZeroPoly_le {R : Type*} [One R] {n : Nat} (c : Clause n) :
    (clauseZeroPoly R c).size ≤ 5 * c.length + 1 := by
  have h := size_listProd_le (c.map (litZeroPoly R)) 4
    (fun x hx => by
      rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
      exact size_litZeroPoly_le l)
    (by omega)
  simp only [clauseZeroPoly, List.length_map] at h ⊢
  omega

/-- Pointwise evaluation of `litZeroPoly R l` at `boolVec R a`. -/
@[simp]
lemma evalPoint_litZeroPoly_bool {R : Type*} [Ring R] {n : Nat} (a : Assignment n) (l : Lit n) :
    (litZeroPoly R l).evalPoint (boolVec R a) = if l.eval a then 0 else 1 := by
  unfold litZeroPoly Lit.eval boolVec
  cases hl : l.sign <;> cases ha : a l.var <;>
    simp [NCFormula.evalPoint, NCFormula.sub, ha]

/-- Pointwise evaluation of `clauseZeroPoly R c` at `boolVec R a`. -/
@[simp]
theorem evalPoint_clauseZeroPoly_bool {R : Type*} [Ring R] {n : Nat} (a : Assignment n)
    (c : Clause n) :
    (clauseZeroPoly R c).evalPoint (boolVec R a) = if c.eval a then 0 else 1 := by
  unfold clauseZeroPoly
  induction c with
  | nil => simp [NCFormula.listProd, NCFormula.evalPoint, Clause.eval]
  | cons l ls ih =>
    rw [List.map_cons, NCFormula.evalPoint_listProd, List.map_cons, List.prod_cons,
      ← NCFormula.evalPoint_listProd, ih, evalPoint_litZeroPoly_bool, Clause.eval_cons]
    cases l.eval a <;> cases Clause.eval ls a <;> simp

/-- `boolAxiomPoly i` vanishes on every Boolean vector `boolVec R a`. -/
@[simp]
theorem evalPoint_boolAxiomPoly_bool {R : Type*} [Ring R] {n : Nat}
    (a : Assignment n) (i : Fin n) :
    (boolAxiomPoly (R := R) i).evalPoint (boolVec R a) = 0 := by
  simp only [boolAxiomPoly, NCFormula.evalPoint_sub, NCFormula.evalPoint, boolVec]
  cases a i <;> simp

/-- `commAxiomPoly i j` vanishes on every vector `x : Fin n → R` in a commutative ring `R`. -/
@[simp]
theorem evalPoint_commAxiomPoly {R : Type*} [CommRing R] {n : Nat}
    (x : Fin n → R) (i j : Fin n) :
    (commAxiomPoly (R := R) i j).evalPoint x = 0 := by
  simp only [commAxiomPoly, NCFormula.evalPoint_sub, NCFormula.evalPoint]
  ring

/-! ## Section 2: Pure Non-Commutative Formula IPS (`NCFormula-IPS`) -/

/-- Index map substituting base variables `x_i`, clause axioms `clauseZeroPoly c`,
Boolean axioms `boolAxiomPoly i`, and commutator axioms `commAxiomPoly p.1 p.2` into
a certificate formula over `n + cnf.length + n + commPairs.length` indeterminates. -/
def ncIPSAxiomSubst (F : Type*) [One F] {n : Nat} (cnf : CNF n)
    (commPairs : List (Fin n × Fin n)) :
    Fin (n + cnf.length + n + commPairs.length) → NCFormula F n := fun idx =>
  if h1 : idx.val < n then
    NCFormula.var ⟨idx.val, h1⟩
  else if h2 : idx.val < n + cnf.length then
    clauseZeroPoly F (cnf[idx.val - n]'(by omega))
  else if h3 : idx.val < n + cnf.length + n then
    boolAxiomPoly ⟨idx.val - (n + cnf.length), by omega⟩
  else
    let p := commPairs[idx.val - (n + cnf.length + n)]'(by omega)
    commAxiomPoly p.1 p.2

/-- Index map preserving base variables `x_i` while zeroing out all axiom placeholder
indeterminates (`y_j = 0`, `z_i = 0`, `w_{ab} = 0`). -/
def ncIPSZeroSubst (F : Type*) [Zero F] (n m k : Nat) :
    Fin (n + m + n + k) → NCFormula F n := fun idx =>
  if h1 : idx.val < n then NCFormula.var ⟨idx.val, h1⟩ else NCFormula.const 0

private lemma size_ncIPSAxiomSubst_le {F : Type*} [One F] {n : Nat} (cnf : CNF n)
    (commPairs : List (Fin n × Fin n)) (B : Nat)
    (hB : ∀ c ∈ cnf, (clauseZeroPoly F c).size ≤ B) (hB8 : 8 ≤ B)
    (idx : Fin (n + cnf.length + n + commPairs.length)) :
    (ncIPSAxiomSubst F cnf commPairs idx).size ≤ B := by
  have hlt := idx.isLt
  unfold ncIPSAxiomSubst
  split_ifs with h1 h2 h3
  · simp [NCFormula.size]; omega
  · exact hB _ (List.getElem_mem _)
  · rw [size_boolAxiomPoly]; omega
  · rw [size_commAxiomPoly]; omega

/-- Under any satisfying Boolean assignment `a` of `cnf`, all placeholder axioms in
`ncIPSAxiomSubst` evaluate to `0`, so `substFormula (ncIPSAxiomSubst ...)` agrees pointwise
with `substFormula (ncIPSZeroSubst ...)`. -/
theorem evalPoint_ncIPSAxiomSubst_eq_zeroSubst_of_sat {F : Type*} [CommRing F] {n : Nat}
    {cnf : CNF n} {commPairs : List (Fin n × Fin n)} {a : Assignment n}
    (ha : cnf.eval a = true) (C : NCFormula F (n + cnf.length + n + commPairs.length)) :
    (substFormula (ncIPSAxiomSubst F cnf commPairs) C).evalPoint (boolVec F a) =
      (substFormula (ncIPSZeroSubst F n cnf.length commPairs.length) C).evalPoint
        (boolVec F a) := by
  simp only [evalPoint_substFormula]
  congr 1
  ext idx
  unfold ncIPSAxiomSubst ncIPSZeroSubst
  split_ifs with h1 h2 h3
  · rfl
  · have hmem : cnf[idx.val - n]'(by omega) ∈ cnf := List.getElem_mem _
    have hsat := (CNF.eval_eq_true_iff cnf a).mp ha _ hmem
    simp [evalPoint_clauseZeroPoly_bool, hsat, NCFormula.evalPoint]
  · simp [NCFormula.evalPoint]
  · simp [NCFormula.evalPoint]

/-- **Pure Non-Commutative Formula IPS Proof (`NCFormula-IPS_F`, Li–Tzameret–Wang 2018):**
a syntactic non-commutative formula `cert(x, y, z, w)` over `F⟨x, y, z, w⟩` satisfying:
1. `cert(x, 0, 0, 0) = 0` formally in `F⟨x⟩` (`zero_eq`), and
2. `cert(x, clauses(x), bool(x), comm(x)) - 1 = 0` formally in `F⟨x⟩` (`one_eq`). -/
structure NCFormulaIPSProof (F : Type*) [Field F] {n : Nat} (cnf : CNF n) : Type _ where
  -- Explicit list of commutator pairs `[x_i, x_j]` referenced by placeholder variables.
  commPairs : List (Fin n × Fin n)
  -- Non-commutative formula certificate `C(x, y, z, w)`.
  cert : NCFormula F (n + cnf.length + n + commPairs.length)
  -- Formal identity `C(x, 0, 0, 0) = 0` in `NCPoly F n`.
  zero_eq : (substFormula (ncIPSZeroSubst F n cnf.length commPairs.length) cert).evalFormal = 0
  -- Formal identity `C(x, clauses, bool, comm) - 1 = 0` in `NCPoly F n`.
  one_eq : ((substFormula (ncIPSAxiomSubst F cnf commPairs) cert).sub .one).evalFormal = 0

namespace NCFormulaIPSProof

/-- Syntactic proof size of an `NCFormulaIPSProof`: gate count of `cert` plus `commPairs.length`. -/
def size {F : Type*} [Field F] {n : Nat} {cnf : CNF n} (π : NCFormulaIPSProof F cnf) : Nat :=
  π.cert.size + π.commPairs.length

/-- Deterministic polynomial-time Raz–Shpilka verifier on raw certificate data `(commPairs, cert)`. -/
def checkRaw {F : Type*} [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n)
    (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + cnf.length + n + commPairs.length)) : Bool :=
  ncFormulaZeroTest (substFormula (ncIPSZeroSubst F n cnf.length commPairs.length) cert) &&
    ncFormulaZeroTest ((substFormula (ncIPSAxiomSubst F cnf commPairs) cert).sub .one)

/-- Exact field-operation-counted Raz–Shpilka verifier for `(commPairs, cert)`. -/
def checkRawCounted {F : Type*} [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n)
    (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + cnf.length + n + commPairs.length)) : OpCounted Bool :=
  let r0 := ncFormulaZeroTestCounted
    (substFormula (ncIPSZeroSubst F n cnf.length commPairs.length) cert)
  let r1 := ncFormulaZeroTestCounted
    ((substFormula (ncIPSAxiomSubst F cnf commPairs) cert).sub .one)
  ⟨r0.val && r1.val, r0.ops + r1.ops⟩

/-- Boolean verifier on an `NCFormulaIPSProof` value. -/
def check {F : Type*} [Field F] [DecidableEq F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaIPSProof F cnf) : Bool :=
  checkRaw cnf π.commPairs π.cert

/-- Value projection of `checkRawCounted` agrees with `checkRaw`. -/
@[simp]
theorem checkRawCounted_val {F : Type*} [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n)
    (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + cnf.length + n + commPairs.length)) :
    (checkRawCounted cnf commPairs cert).val = checkRaw cnf commPairs cert := by
  simp [checkRawCounted, checkRaw]

/-- `checkRaw cnf commPairs cert = true` iff both formal non-commutative polynomial identities
hold, providing an explicit Cook–Reckhow decision procedure for `NCFormula-IPS_F`. -/
theorem checkRaw_eq_true_iff {F : Type*} [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n)
    (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + cnf.length + n + commPairs.length)) :
    checkRaw cnf commPairs cert = true ↔
      (substFormula (ncIPSZeroSubst F n cnf.length commPairs.length) cert).evalFormal = 0 ∧
      ((substFormula (ncIPSAxiomSubst F cnf commPairs) cert).sub .one).evalFormal = 0 := by
  simp only [checkRaw, Bool.and_eq_true, ncFormulaZeroTest_iff_evalFormal_eq_zero]

/-- Reconstruct a verified `NCFormulaIPSProof F cnf` from any raw pair `(commPairs, cert)`
accepted by `checkRaw`. -/
def ofCheckRaw {F : Type*} [Field F] [DecidableEq F] {n : Nat} {cnf : CNF n}
    (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + cnf.length + n + commPairs.length))
    (h : checkRaw cnf commPairs cert = true) : NCFormulaIPSProof F cnf :=
  let hboth := (checkRaw_eq_true_iff cnf commPairs cert).mp h
  ⟨commPairs, cert, hboth.1, hboth.2⟩

/-- Every `NCFormulaIPSProof` passes `check`. -/
theorem check_eq_true {F : Type*} [Field F] [DecidableEq F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaIPSProof F cnf) : π.check = true :=
  (checkRaw_eq_true_iff cnf π.commPairs π.cert).mpr ⟨π.zero_eq, π.one_eq⟩

end NCFormulaIPSProof

/-- **Unconditional Soundness of `NCFormula-IPS_F`:**
any `NCFormulaIPSProof F cnf` over any field `F` certifies `cnf.Unsatisfiable`. -/
theorem ncFormulaIPS_sound {F : Type*} [Field F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaIPSProof F cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
    exfalso
    have hzero :
        (substFormula (ncIPSZeroSubst F n cnf.length π.commPairs.length) π.cert).evalPoint
          (boolVec F a) = 0 := by
      rw [← NCFormula.evalNCPolyAlg_evalFormal, π.zero_eq, map_zero]
    have hone :
        ((substFormula (ncIPSAxiomSubst F cnf π.commPairs) π.cert).sub .one).evalPoint
          (boolVec F a) = 0 := by
      rw [← NCFormula.evalNCPolyAlg_evalFormal, π.one_eq, map_zero]
    simp only [NCFormula.evalPoint_sub, NCFormula.evalPoint_one, sub_eq_zero] at hone
    rw [evalPoint_ncIPSAxiomSubst_eq_zeroSubst_of_sat ha π.cert, hzero] at hone
    exact zero_ne_one hone

/-- Deterministic polynomial-time field-operation bound for `NCFormulaIPSProof.checkRawCounted`:
verifying `(commPairs, cert)` runs in `O((n + 1) * (B * cert.size)^7)` operations, where
`B = 5 * cnfSize cnf + 8` bounds `clauseZeroPoly` and commutator axiom sizes. -/
theorem ncFormulaIPS_check_opCount_bound {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (cnf : CNF n) (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + cnf.length + n + commPairs.length)) :
    (NCFormulaIPSProof.checkRawCounted cnf commPairs cert).ops ≤
      842 * (n + 1) * ((5 * cnfSize cnf + 8) * cert.size + 3) ^ 7 := by
  dsimp only [NCFormulaIPSProof.checkRawCounted]
  let F0 := substFormula (ncIPSZeroSubst F n cnf.length commPairs.length) cert
  let F1 := (substFormula (ncIPSAxiomSubst F cnf commPairs) cert).sub .one
  have hb0 := ncFormulaZeroTest_opCount_bound F0
  have hb1 := ncFormulaZeroTest_opCount_bound F1
  let B := 5 * cnfSize cnf + 8
  have hB8 : 8 ≤ B := by dsimp [B]; omega
  have hB1 : 1 ≤ B := by omega
  have hF0_sz : F0.size ≤ cert.size := by
    have hs := size_substFormula_le (ncIPSZeroSubst F n cnf.length commPairs.length) 1
      (fun idx => by unfold ncIPSZeroSubst; split_ifs <;> simp [NCFormula.size])
      (by omega) cert
    simpa [one_mul] using hs
  have hF1_sz : F1.size ≤ B * cert.size + 3 := by
    have hcB : ∀ c ∈ cnf, (clauseZeroPoly F c).size ≤ B := fun c hc => by
      have hlen := length_lt_cnfSize hc
      have hcz := size_clauseZeroPoly_le (R := F) c
      dsimp [B]
      omega
    have hs := size_substFormula_le (ncIPSAxiomSubst F cnf commPairs) B
      (size_ncIPSAxiomSubst_le cnf commPairs B hcB hB8) hB1 cert
    dsimp [F1]
    simp only [NCFormula.size, NCFormula.sub, NCFormula.one]
    omega
  have hF0_le : F0.size ≤ B * cert.size + 3 := by
    have hc : cert.size ≤ B * cert.size := Nat.le_mul_of_pos_left _ hB1
    omega
  have hp0 : F0.size ^ 7 ≤ (B * cert.size + 3) ^ 7 := Nat.pow_le_pow_left hF0_le 7
  have hp1 : F1.size ^ 7 ≤ (B * cert.size + 3) ^ 7 := Nat.pow_le_pow_left hF1_sz 7
  have hle0 : 421 * (n + 1) * F0.size ^ 7 ≤ 421 * (n + 1) * (B * cert.size + 3) ^ 7 :=
    Nat.mul_le_mul_left _ hp0
  have hle1 : 421 * (n + 1) * F1.size ^ 7 ≤ 421 * (n + 1) * (B * cert.size + 3) ^ 7 :=
    Nat.mul_le_mul_left _ hp1
  calc
    (ncFormulaZeroTestCounted F0).ops + (ncFormulaZeroTestCounted F1).ops ≤
        421 * (n + 1) * F0.size ^ 7 + 421 * (n + 1) * F1.size ^ 7 := Nat.add_le_add hb0 hb1
    _ ≤ 421 * (n + 1) * (B * cert.size + 3) ^ 7 +
          421 * (n + 1) * (B * cert.size + 3) ^ 7 := Nat.add_le_add hle0 hle1
    _ = 842 * (n + 1) * (B * cert.size + 3) ^ 7 := by ring

/-- Cook–Reckhow verification package for `NCFormula-IPS_F`: over any decidable field `F`,
`checkRawCounted` deterministically verifies refutations in polynomial field arithmetic with
unconditional soundness and completeness with respect to `NCFormulaIPSProof`. -/
theorem ncFormulaIPS_is_cook_reckhow_system (F : Type) [Field F] [DecidableEq F] :
    (∀ {n : Nat} {cnf : CNF n} {commPairs : List (Fin n × Fin n)}
        {cert : NCFormula F (n + cnf.length + n + commPairs.length)},
      (NCFormulaIPSProof.checkRawCounted cnf commPairs cert).val = true → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : NCFormulaIPSProof F cnf),
      (NCFormulaIPSProof.checkRawCounted cnf π.commPairs π.cert).val = true) ∧
    (∀ {n : Nat} {cnf : CNF n} (commPairs : List (Fin n × Fin n))
        (cert : NCFormula F (n + cnf.length + n + commPairs.length)),
      (NCFormulaIPSProof.checkRawCounted cnf commPairs cert).ops ≤
        842 * (n + 1) * ((5 * cnfSize cnf + 8) * cert.size + 3) ^ 7) :=
  ⟨fun {n cnf commPairs cert} h =>
      let hok : NCFormulaIPSProof.checkRaw cnf commPairs cert = true := by
        rw [← NCFormulaIPSProof.checkRawCounted_val cnf commPairs cert]
        exact h
      ncFormulaIPS_sound (NCFormulaIPSProof.ofCheckRaw commPairs cert hok),
   fun {n cnf} π => by
      rw [NCFormulaIPSProof.checkRawCounted_val cnf π.commPairs π.cert]
      exact π.check_eq_true,
   fun {n cnf} commPairs cert => ncFormulaIPS_check_opCount_bound cnf commPairs cert⟩

/-- Pure `NCFormula-IPS_F` packaged as a `CNFProofSystem`. -/
def ncFormulaIPSSystem (F : Type) [Field F] : CNFProofSystem where
  Proof := NCFormulaIPSProof F
  size := NCFormulaIPSProof.size
  sound := ncFormulaIPS_sound

/-! ## Section 3: Extension-Augmented `NCFormula-ExtIPS` -/

/-- Translate a `FregeFormula N` into its Boolean falsity polynomial `NCFormula F N`:
`.var v ↦ 1 - x_v`, `.falsum ↦ 1`, `.imp φ ψ ↦ (1 - F(φ)) * F(ψ)`.
When `x_v = 1` represents `true` and `x_v = 0` represents `false`, this evaluates to `0` iff
the formula is `true`, and `1` iff it is `false`. -/
def fregeFalsityPoly (R : Type*) [One R] {N : Nat} : FregeFormula N → NCFormula R N
  | .var v => NCFormula.sub (NCFormula.const 1) (NCFormula.var v)
  | .falsum => NCFormula.const 1
  | .imp φ ψ =>
    NCFormula.mul (NCFormula.sub (NCFormula.const 1) (fregeFalsityPoly R φ))
      (fregeFalsityPoly R ψ)

/-- Syntactic size of `fregeFalsityPoly R φ` is at most `6 * fregeFormSize φ`. -/
lemma size_fregeFalsityPoly_le {R : Type*} [One R] {N : Nat} :
    ∀ φ : FregeFormula N, (fregeFalsityPoly R φ).size ≤ 6 * φ.formSize
  | .var v => by simp [fregeFalsityPoly, FregeFormula.formSize, NCFormula.size, NCFormula.sub]
  | .falsum => by simp [fregeFalsityPoly, FregeFormula.formSize, NCFormula.size]
  | .imp φ ψ => by
    have h1 := size_fregeFalsityPoly_le (R := R) φ
    have h2 := size_fregeFalsityPoly_le (R := R) ψ
    simp only [fregeFalsityPoly, FregeFormula.formSize, NCFormula.size, NCFormula.sub] at h1 h2 ⊢
    omega

/-- Evaluation of `fregeFalsityPoly R φ` on `boolVec R a` equals `0` iff `φ.eval a = true`, and
`1` iff `φ.eval a = false`. -/
@[simp]
theorem evalPoint_fregeFalsityPoly_bool {R : Type*} [Ring R] {N : Nat}
    (a : Assignment N) :
    ∀ φ : FregeFormula N,
      (fregeFalsityPoly R φ).evalPoint (boolVec R a) = if φ.eval a then 0 else 1
  | .var v => by
    simp only [fregeFalsityPoly, FregeFormula.eval, NCFormula.evalPoint_sub, NCFormula.evalPoint,
      boolVec]
    by_cases hv : a v = true <;> simp [hv]
  | .falsum => by simp [fregeFalsityPoly, FregeFormula.eval, NCFormula.evalPoint]
  | .imp φ ψ => by
    have h1 := evalPoint_fregeFalsityPoly_bool (R := R) a φ
    have h2 := evalPoint_fregeFalsityPoly_bool (R := R) a ψ
    simp only [fregeFalsityPoly, FregeFormula.eval, NCFormula.evalPoint_sub, NCFormula.evalPoint,
      h1, h2]
    by_cases hφ : φ.eval a = true <;> by_cases hψ : ψ.eval a = true <;> simp [hφ, hψ]

/-- Formally in `NCPoly R n`, `fregeFalsityPoly R (clauseToFrege c)` equals `clauseZeroPoly R c`
(without needing any Boolean or commutator axioms). -/
theorem evalFormal_fregeFalsityPoly_clauseToFrege {R : Type*} [CommRing R] {n : Nat} :
    ∀ c : Clause n,
      (fregeFalsityPoly R (clauseToFrege c)).evalFormal = (clauseZeroPoly R c).evalFormal
  | [] => by simp [clauseToFrege, clauseZeroPoly, NCFormula.listProd, fregeFalsityPoly]
  | l :: ls => by
    have ih := evalFormal_fregeFalsityPoly_clauseToFrege (R := R) ls
    have hc : (clauseZeroPoly R (l :: ls)).evalFormal =
        (litZeroPoly R l).evalFormal * (clauseZeroPoly R ls).evalFormal := by
      simp only [clauseZeroPoly, List.map_cons, NCFormula.evalFormal_listProd, List.prod_cons]
    rw [hc, ← ih]
    dsimp only [clauseToFrege, fregeFalsityPoly, FregeFormula.neg, litToFrege]
    cases hl : l.sign <;>
      simp [litZeroPoly, hl, NCFormula.evalFormal_sub, NCFormula.evalFormal, fregeFalsityPoly]

/-- Formal evaluation of `fregeFalsityPoly R (liftFormula m φ)` equals renaming `Fin.castAdd m` on
`fregeFalsityPoly R φ`. -/
lemma evalFormal_fregeFalsityPoly_lift {R : Type*} [CommRing R] {n m : Nat} :
    ∀ φ : FregeFormula n,
      (fregeFalsityPoly R (liftFormula m φ)).evalFormal =
        ((fregeFalsityPoly R φ).mapVars (Fin.castAdd m)).evalFormal
  | .var v => by
    simp [liftFormula, fregeFalsityPoly, NCFormula.evalFormal]
  | .falsum => by
    simp [liftFormula, fregeFalsityPoly, NCFormula.evalFormal]
  | .imp φ ψ => by
    have h1 := evalFormal_fregeFalsityPoly_lift (R := R) (m := m) φ
    have h2 := evalFormal_fregeFalsityPoly_lift (R := R) (m := m) ψ
    simp [liftFormula, fregeFalsityPoly, NCFormula.evalFormal, h1, h2]

/-- Extension axiom polynomial `(1 - x_{n+k}) - fregeFalsityPoly F (extDefs[k])` for extension
variable `n + k`. Note that both `1 - x_{n+k}` and `fregeFalsityPoly` evaluate to `0` on `true`
and `1` on `false`. -/
def extDefAxiomPoly (F : Type*) [One F] {n extCount : Nat}
    (extDefs : List (FregeFormula (n + extCount))) (k : Fin extCount) :
    NCFormula F (n + extCount) :=
  NCFormula.sub (NCFormula.sub (NCFormula.const 1) (NCFormula.var ⟨n + k.val, by omega⟩))
    (fregeFalsityPoly F (extDefs.getD k.val .falsum))

/-- Full axiom substitution for `NCFormula-ExtIPS`: base/extension variables `x_0..x_{n+extCount-1}`,
base CNF clauses, extension axioms, Boolean axioms on all `n + extCount` variables, and
commutators on `commPairs`. -/
def ncExtIPSAxiomSubst (F : Type*) [One F] {n extCount : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + extCount)))
    (commPairs : List (Fin (n + extCount) × Fin (n + extCount))) :
    Fin ((n + extCount) + cnf.length + extCount + (n + extCount) + commPairs.length) →
      NCFormula F (n + extCount) := fun idx =>
  let N := n + extCount
  if h1 : idx.val < N then
    NCFormula.var ⟨idx.val, h1⟩
  else if h2 : idx.val < N + cnf.length then
    (clauseZeroPoly F (cnf[idx.val - N]'(by omega))).mapVars (Fin.castAdd extCount)
  else if h3 : idx.val < N + cnf.length + extCount then
    extDefAxiomPoly F extDefs ⟨idx.val - (N + cnf.length), by omega⟩
  else if h4 : idx.val < N + cnf.length + extCount + N then
    boolAxiomPoly ⟨idx.val - (N + cnf.length + extCount), by omega⟩
  else
    let p := commPairs[idx.val - (N + cnf.length + extCount + N)]'(by omega)
    commAxiomPoly p.1 p.2

/-- Zero substitution for `NCFormula-ExtIPS`: preserves `n + extCount` base/extension variables
and zeroes all axiom placeholders. -/
def ncExtIPSZeroSubst (F : Type*) [Zero F] (N m e k : Nat) :
    Fin (N + m + e + N + k) → NCFormula F N := fun idx =>
  if h1 : idx.val < N then NCFormula.var ⟨idx.val, h1⟩ else NCFormula.const 0

/-- Every extension axiom `extDefAxiomPoly F extDefs k` vanishes on `boolVec F (extendAssign a extDefs)`. -/
theorem evalPoint_extDefAxiomPoly_extendAssign {F : Type*} [Ring F] {n m : Nat}
    (a : Assignment n) (extDefs : List (FregeFormula (n + m))) (hlen : extDefs.length = m)
    (hvalid : extDefsValid n m 0 extDefs = true) (k : Fin m) :
    (extDefAxiomPoly F extDefs k).evalPoint (boolVec F (extendAssign a extDefs)) = 0 := by
  have hev := extendAssign_ext a extDefs hlen hvalid k k.isLt
  simp only [extDefAxiomPoly, NCFormula.evalPoint_sub, NCFormula.evalPoint, boolVec,
    evalPoint_fregeFalsityPoly_bool, List.getD_eq_getElem?_getD, hev]
  cases (extDefs[k.val]?.getD .falsum).eval (extendAssign a extDefs) <;> simp

/-- Under any satisfying assignment `a` of `cnf`, lifting `a` via `extendAssign a extDefs` makes
every axiom placeholder of `ncExtIPSAxiomSubst` vanish. -/
theorem evalPoint_ncExtIPSAxiomSubst_eq_zeroSubst_of_sat {F : Type*} [CommRing F] {n m : Nat}
    {cnf : CNF n} {extDefs : List (FregeFormula (n + m))} (hlen : extDefs.length = m)
    (hvalid : extDefsValid n m 0 extDefs = true)
    {commPairs : List (Fin (n + m) × Fin (n + m))} {a : Assignment n}
    (ha : cnf.eval a = true)
    (C : NCFormula F ((n + m) + cnf.length + m + (n + m) + commPairs.length)) :
    (substFormula (ncExtIPSAxiomSubst F cnf extDefs commPairs) C).evalPoint
        (boolVec F (extendAssign a extDefs)) =
      (substFormula (ncExtIPSZeroSubst F (n + m) cnf.length m commPairs.length) C).evalPoint
        (boolVec F (extendAssign a extDefs)) := by
  simp only [evalPoint_substFormula]
  congr 1
  ext idx
  unfold ncExtIPSAxiomSubst ncExtIPSZeroSubst
  dsimp
  split_ifs with h1 h2 h3 h4
  · rfl
  · have hmem : cnf[idx.val - (n + m)]'(by omega) ∈ cnf := List.getElem_mem _
    have hsat := (CNF.eval_eq_true_iff cnf a).mp ha _ hmem
    have hagree : ∀ i : Fin n,
        boolVec F (extendAssign a extDefs) (Fin.castAdd m i) = boolVec F a i := fun i => by
      simp [boolVec, extendAssign_base a extDefs i]
    have hmap : ∀ G : NCFormula F n,
        (G.mapVars (Fin.castAdd m)).evalPoint (boolVec F (extendAssign a extDefs)) =
          G.evalPoint (boolVec F a) := by
      intro G
      induction G with
      | const c => rfl
      | var i => exact hagree i
      | add f g ihf ihg => simp [NCFormula.mapVars, NCFormula.evalPoint, ihf, ihg]
      | neg f ih => simp [NCFormula.mapVars, NCFormula.evalPoint, ih]
      | mul f g ihf ihg => simp [NCFormula.mapVars, NCFormula.evalPoint, ihf, ihg]
    rw [hmap, evalPoint_clauseZeroPoly_bool, hsat]
    rfl
  · rw [evalPoint_extDefAxiomPoly_extendAssign a extDefs hlen hvalid ⟨idx.val - (n + m + cnf.length), by omega⟩]
    rfl
  · simp [NCFormula.evalPoint]
  · simp [NCFormula.evalPoint]

/-- **Extension-Augmented Non-Commutative Formula IPS (`NCFormula-ExtIPS_F`):**
allows `extCount` acyclic Boolean extension variables `extDefs` alongside `NCFormula`
identities checked in `F⟨x, e⟩`. Equivalent in `p`-simulation power to Extended Frege (`EF`)
over `𝔽₂` (`ZMod 2`). -/
structure NCFormulaExtIPSProof (F : Type*) [Field F] {n : Nat} (cnf : CNF n) : Type _ where
  -- Number of acyclic Boolean extension variables.
  extCount : Nat
  -- Acyclic extension definitions over `n + extCount` variables.
  extDefs : List (FregeFormula (n + extCount))
  -- Exact length match `extDefs.length = extCount`.
  extLen : extDefs.length = extCount
  -- Acyclicity witness `extDefsValid n extCount 0 extDefs = true`.
  extValid : extDefsValid n extCount 0 extDefs = true
  -- Commutator pairs over base + extension variables.
  commPairs : List (Fin (n + extCount) × Fin (n + extCount))
  -- Non-commutative formula certificate over base, extension, and axiom placeholders.
  cert : NCFormula F ((n + extCount) + cnf.length + extCount + (n + extCount) + commPairs.length)
  -- Formal identity `cert(..., 0, 0, 0, 0) = 0`.
  zero_eq :
    (substFormula (ncExtIPSZeroSubst F (n + extCount) cnf.length extCount commPairs.length)
      cert).evalFormal = 0
  -- Formal identity `cert(..., clauses, ext, bool, comm) - 1 = 0`.
  one_eq :
    ((substFormula (ncExtIPSAxiomSubst F cnf extDefs commPairs) cert).sub .one).evalFormal = 0

namespace NCFormulaExtIPSProof

/-- Syntactic proof size of an `NCFormulaExtIPSProof`: extension-definition symbol size plus
certificate gate count and `commPairs.length`. -/
def size {F : Type*} [Field F] {n : Nat} {cnf : CNF n} (π : NCFormulaExtIPSProof F cnf) : Nat :=
  (π.extDefs.map FregeFormula.formSize).sum + π.cert.size + π.commPairs.length

/-- Deterministic Raz–Shpilka verifier for `NCFormulaExtIPSProof`. -/
def check {F : Type*} [Field F] [DecidableEq F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof F cnf) : Bool :=
  decide (π.extDefs.length = π.extCount) &&
    extDefsValid n π.extCount 0 π.extDefs &&
    ncFormulaZeroTest
      (substFormula (ncExtIPSZeroSubst F (n + π.extCount) cnf.length π.extCount π.commPairs.length)
        π.cert) &&
    ncFormulaZeroTest
      ((substFormula (ncExtIPSAxiomSubst F cnf π.extDefs π.commPairs) π.cert).sub .one)

/-- Every `NCFormulaExtIPSProof` passes `check`. -/
theorem check_eq_true {F : Type*} [Field F] [DecidableEq F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof F cnf) : π.check = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ncFormulaZeroTest_iff_evalFormal_eq_zero]
  exact ⟨⟨⟨π.extLen, π.extValid⟩, π.zero_eq⟩, π.one_eq⟩

end NCFormulaExtIPSProof

/-- **Unconditional Soundness of `NCFormula-ExtIPS_F`:**
any `NCFormulaExtIPSProof F cnf` certifies `cnf.Unsatisfiable`. -/
theorem ncFormulaExtIPS_sound {F : Type*} [Field F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof F cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
    exfalso
    let a' := extendAssign a π.extDefs
    have hzero :
        (substFormula (ncExtIPSZeroSubst F (n + π.extCount) cnf.length π.extCount π.commPairs.length)
          π.cert).evalPoint (boolVec F a') = 0 := by
      rw [← NCFormula.evalNCPolyAlg_evalFormal, π.zero_eq, map_zero]
    have hone :
        ((substFormula (ncExtIPSAxiomSubst F cnf π.extDefs π.commPairs) π.cert).sub .one).evalPoint
          (boolVec F a') = 0 := by
      rw [← NCFormula.evalNCPolyAlg_evalFormal, π.one_eq, map_zero]
    simp only [NCFormula.evalPoint_sub, NCFormula.evalPoint_one, sub_eq_zero] at hone
    rw [evalPoint_ncExtIPSAxiomSubst_eq_zeroSubst_of_sat π.extLen π.extValid ha π.cert,
      hzero] at hone
    exact zero_ne_one hone

/-- Extension-augmented `NCFormula-ExtIPS_F` packaged as a `CNFProofSystem`. -/
def ncFormulaExtIPSSystem (F : Type) [Field F] : CNFProofSystem where
  Proof := NCFormulaExtIPSProof F
  size := NCFormulaExtIPSProof.size
  sound := ncFormulaExtIPS_sound

/-- Embed any extension-free `NCFormulaIPSProof F cnf` into `NCFormulaExtIPSProof F cnf`
with `extCount = 0`. -/
def ncFormulaIPSToExtIPS {F : Type*} [Field F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaIPSProof F cnf) : NCFormulaExtIPSProof F cnf where
  extCount := 0
  extDefs := []
  extLen := rfl
  extValid := rfl
  commPairs := π.commPairs.map fun p => (Fin.castAdd 0 p.1, Fin.castAdd 0 p.2)
  cert := π.cert.mapVars (fun idx => ⟨idx.val, by simp⟩)
  zero_eq := by
    rw [substFormula_mapVars]
    have hs :
        substFormula (fun idx => ncExtIPSZeroSubst F (n + 0) cnf.length 0
          (π.commPairs.map fun p => (Fin.castAdd 0 p.1, Fin.castAdd 0 p.2)).length
          ⟨idx.val, by simp⟩) π.cert =
          (substFormula (ncIPSZeroSubst F n cnf.length π.commPairs.length) π.cert).mapVars
            (Fin.castAdd 0) := by
      rw [mapVars_substFormula]
      congr 1
      ext idx
      unfold ncExtIPSZeroSubst ncIPSZeroSubst
      dsimp
      split_ifs <;> first | exact False.elim (by omega) | rfl
    rw [hs, evalFormal_mapVars_eq_rename, π.zero_eq, map_zero]
  one_eq := by
    rw [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, substFormula_mapVars]
    have hs :
        substFormula (fun idx => ncExtIPSAxiomSubst F cnf []
          (π.commPairs.map fun p => (Fin.castAdd 0 p.1, Fin.castAdd 0 p.2))
          ⟨idx.val, by simp⟩) π.cert =
          (substFormula (ncIPSAxiomSubst F cnf π.commPairs) π.cert).mapVars
            (Fin.castAdd 0) := by
      rw [mapVars_substFormula]
      have hmap_any : ∀ (f : Fin n → Fin (n + 0)), (∀ i : Fin n, f i = ⟨i.val, by omega⟩) →
          ∀ G : NCFormula F n, G.mapVars f = G := by
        intro f hf G
        induction G with
        | const c => rfl
        | var v => exact congrArg NCFormula.var (hf v)
        | add a b iha ihb => exact congrArg₂ NCFormula.add iha ihb
        | neg a ih => exact congrArg NCFormula.neg ih
        | mul a b iha ihb => exact congrArg₂ NCFormula.mul iha ihb
      refine congrArg (fun σ => substFormula σ π.cert) (funext fun idx => ?_)
      unfold ncExtIPSAxiomSubst ncIPSAxiomSubst
      dsimp
      split_ifs <;> first
        | exact False.elim (by omega)
        | rfl
        | exact Eq.symm (hmap_any _ (fun _ => rfl) _)
        | (simp only [List.getElem_map]; exact Eq.symm (hmap_any _ (fun _ => rfl) _))
    rw [hs, evalFormal_mapVars_eq_rename]
    have hone : ((substFormula (ncIPSAxiomSubst F cnf π.commPairs) π.cert).sub .one).evalFormal = 0 :=
      π.one_eq
    rw [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, sub_eq_zero] at hone
    rw [hone, map_one, sub_self]

/-! ## Section 4: Null-Witness Calculus, Bilinear Commutators, and Boolean Idempotence -/

/-- Canonical enumeration of all `(N * N)` ordered pairs of variable indices over `Fin N`,
indexed linearly by `a.val * N + b.val`. -/
def allCommPairs (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange (N * N)).map fun k =>
    (⟨k.val / N, Nat.div_lt_of_lt_mul k.isLt⟩,
     ⟨k.val % N, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k.isLt))⟩)

/-- `allCommPairs N` has length `N * N`. -/
@[simp]
lemma length_allCommPairs (N : Nat) : (allCommPairs N).length = N * N := by
  simp [allCommPairs]

/-- Linear index `a.val * N + b.val` of pair `(a, b)` inside `allCommPairs N`. -/
def commPairIdx {N : Nat} (a b : Fin N) : Fin (N * N) :=
  ⟨a.val * N + b.val, by
    have h1 : (a.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N a.isLt
    have h2 : b.val < N := b.isLt
    have h3 : a.val * N + b.val < (a.val + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega⟩

/-- Looking up `commPairIdx a b` in `allCommPairs N` recovers `(a, b)`. -/
@[simp]
lemma getElem_allCommPairs {N : Nat} (a b : Fin N) (xs : List (Fin N × Fin N))
    (hxs : xs = allCommPairs N) (h : (commPairIdx a b).val < xs.length) :
    xs[(commPairIdx a b).val]'h = (a, b) := by
  subst hxs
  simp only [allCommPairs, commPairIdx, List.getElem_map, List.getElem_finRange]
  have hN : 0 < N := Nat.zero_lt_of_lt a.isLt
  have hdiv : (a.val * N + b.val) / N = a.val := by
    rw [Nat.mul_comm a.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (a.val * N + b.val) % N = b.val := by
    rw [Nat.mul_comm a.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  ext <;> simp [hdiv, hmod]

/-- Total variable space dimension for extension-augmented null-witnesses over `n` base
variables, `m` extension variables, `cnfLen` clauses, and all `(n + m)^2` commutators. -/
abbrev extWitnessLen (n m cnfLen : Nat) : Nat :=
  (n + m) + cnfLen + m + (n + m) + (allCommPairs (n + m)).length

/-- Embed a pure formula over `n + m` variables into the extended witness variable space
`extWitnessLen n m cnfLen`. -/
def liftPure {R : Type*} {n m cnfLen : Nat} (U : NCFormula R (n + m)) :
    NCFormula R (extWitnessLen n m cnfLen) :=
  U.mapVars fun i => ⟨i.val, by dsimp [extWitnessLen]; omega⟩

/-- Syntactic size of `liftPure U` equals `U.size`. -/
@[simp]
lemma size_liftPure {R : Type*} {n m cnfLen : Nat} (U : NCFormula R (n + m)) :
    (liftPure (cnfLen := cnfLen) U).size = U.size := by
  induction U <;> simp [liftPure, NCFormula.mapVars, NCFormula.size, *]

private lemma substFormula_var_eq {R : Type*} {N : Nat} :
    ∀ U : NCFormula R N, substFormula NCFormula.var U = U
  | .const _ => rfl
  | .var _ => rfl
  | .add f g => by simp [substFormula, substFormula_var_eq f, substFormula_var_eq g]
  | .neg f => by simp [substFormula, substFormula_var_eq f]
  | .mul f g => by simp [substFormula, substFormula_var_eq f, substFormula_var_eq g]

private lemma substFormula_liftPure_zero {F : Type*} [Zero F] {n m cnfLen : Nat}
    (U : NCFormula F (n + m)) :
    substFormula (ncExtIPSZeroSubst F (n + m) cnfLen m (allCommPairs (n + m)).length)
      (liftPure U) = U := by
  rw [liftPure, substFormula_mapVars]
  have h : (fun i : Fin (n + m) =>
      ncExtIPSZeroSubst F (n + m) cnfLen m (allCommPairs (n + m)).length
        ⟨i.val, by omega⟩) = NCFormula.var := by
    funext i
    unfold ncExtIPSZeroSubst
    simp [i.isLt]
  rw [h, substFormula_var_eq]

private lemma substFormula_liftPure_axiom {F : Type*} [One F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (U : NCFormula F (n + m)) :
    substFormula (ncExtIPSAxiomSubst F cnf extDefs (allCommPairs (n + m))) (liftPure U) = U := by
  rw [liftPure, substFormula_mapVars]
  have h : (fun i : Fin (n + m) =>
      ncExtIPSAxiomSubst F cnf extDefs (allCommPairs (n + m))
        ⟨i.val, by omega⟩) = NCFormula.var := by
    funext i
    unfold ncExtIPSAxiomSubst
    simp [i.isLt]
  rw [h, substFormula_var_eq]

/-- Null-witness invariant: formula `P` over `extWitnessLen n m cnf.length` vanishes formally
under `ncExtIPSZeroSubst` and equals `E.evalFormal` formally under `ncExtIPSAxiomSubst`. -/
def IsNullWitness {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m)))
    (P : NCFormula F (extWitnessLen n m cnf.length)) (E : NCFormula F (n + m)) : Prop :=
  (substFormula (ncExtIPSZeroSubst F (n + m) cnf.length m (allCommPairs (n + m)).length)
    P).evalFormal = 0 ∧
  (substFormula (ncExtIPSAxiomSubst F cnf extDefs (allCommPairs (n + m)))
    P).evalFormal = E.evalFormal

/-- Null-witness target transport along formal equality `E₁.evalFormal = E₂.evalFormal`. -/
lemma isNullWitness_congr {F : Type*} [Field F] {n m : Nat} {cnf : CNF n}
    {extDefs : List (FregeFormula (n + m))} {P : NCFormula F (extWitnessLen n m cnf.length)}
    {E₁ E₂ : NCFormula F (n + m)} (h : IsNullWitness cnf extDefs P E₁)
    (heq : E₁.evalFormal = E₂.evalFormal) :
    IsNullWitness cnf extDefs P E₂ :=
  ⟨h.1, h.2.trans heq⟩

/-- Zero formula `.zero` null-witnesses `.zero`. -/
lemma isNullWitness_zero {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) :
    IsNullWitness (F := F) cnf extDefs .zero .zero := by
  constructor <;> simp [NCFormula.zero, substFormula, NCFormula.evalFormal]

/-- Hypothesis placeholder variable `j` null-witnesses clause `cnf[j]`. -/
lemma isNullWitness_hyp {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (j : Fin cnf.length) :
    IsNullWitness (F := F) cnf extDefs
      (.var ⟨(n + m) + j.val, by dsimp [extWitnessLen]; omega⟩)
      ((clauseZeroPoly F cnf[j]).mapVars (Fin.castAdd m)) := by
  constructor
  · have h0 : ¬ ((n + m) + j.val < n + m) := by omega
    simp [substFormula, ncExtIPSZeroSubst, h0, NCFormula.evalFormal, map_zero]
  · simp only [substFormula, ncExtIPSAxiomSubst]
    have h1 : ¬ ((n + m) + j.val < n + m) := by omega
    have h2 : (n + m) + j.val < (n + m) + cnf.length := by omega
    simp [h1, h2]

/-- Extension placeholder variable `k` null-witnesses `extDefAxiomPoly F extDefs k`. -/
lemma isNullWitness_ext {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (k : Fin m) :
    IsNullWitness (F := F) cnf extDefs
      (.var ⟨(n + m) + cnf.length + k.val, by dsimp [extWitnessLen]; omega⟩)
      (extDefAxiomPoly F extDefs k) := by
  constructor
  · have h0 : ¬ ((n + m) + cnf.length + k.val < n + m) := by omega
    simp [substFormula, ncExtIPSZeroSubst, h0, NCFormula.evalFormal, map_zero]
  · simp only [substFormula, ncExtIPSAxiomSubst]
    have h1 : ¬ ((n + m) + cnf.length + k.val < n + m) := by omega
    have h2 : ¬ ((n + m) + cnf.length + k.val < (n + m) + cnf.length) := by omega
    have h3 : (n + m) + cnf.length + k.val < (n + m) + cnf.length + m := by omega
    simp [h1, h2, h3]

/-- Boolean placeholder variable `i` null-witnesses `boolAxiomPoly i`. -/
lemma isNullWitness_bool {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (i : Fin (n + m)) :
    IsNullWitness (F := F) cnf extDefs
      (.var ⟨(n + m) + cnf.length + m + i.val, by dsimp [extWitnessLen]; omega⟩)
      (boolAxiomPoly i) := by
  constructor
  · have h0 : ¬ ((n + m) + cnf.length + m + i.val < n + m) := by omega
    simp [substFormula, ncExtIPSZeroSubst, h0, NCFormula.evalFormal, map_zero]
  · simp only [substFormula, ncExtIPSAxiomSubst]
    have h1 : ¬ ((n + m) + cnf.length + m + i.val < n + m) := by omega
    have h2 : ¬ ((n + m) + cnf.length + m + i.val < (n + m) + cnf.length) := by omega
    have h3 : ¬ ((n + m) + cnf.length + m + i.val < (n + m) + cnf.length + m) := by omega
    have h4 : (n + m) + cnf.length + m + i.val < (n + m) + cnf.length + m + (n + m) := by omega
    simp [h1, h2, h3, h4]

/-- Commutator placeholder variable `(a, b)` null-witnesses `commAxiomPoly a b`. -/
lemma isNullWitness_comm {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (a b : Fin (n + m)) :
    IsNullWitness (F := F) cnf extDefs
      (.var ⟨(n + m) + cnf.length + m + (n + m) + (commPairIdx a b).val,
        by dsimp [extWitnessLen]; rw [length_allCommPairs]; omega⟩)
      (commAxiomPoly a b) := by
  constructor
  · have h0 : ¬ ((n + m) + cnf.length + m + (n + m) + (commPairIdx a b).val < n + m) := by omega
    simp [substFormula, ncExtIPSZeroSubst, h0, NCFormula.evalFormal, map_zero]
  · simp only [substFormula, ncExtIPSAxiomSubst]
    have h1 : ¬ ((n + m) + cnf.length + m + (n + m) + (commPairIdx a b).val < n + m) := by omega
    have h2 : ¬ ((n + m) + cnf.length + m + (n + m) + (commPairIdx a b).val <
        (n + m) + cnf.length) := by omega
    have h3 : ¬ ((n + m) + cnf.length + m + (n + m) + (commPairIdx a b).val <
        (n + m) + cnf.length + m) := by omega
    have h4 : ¬ ((n + m) + cnf.length + m + (n + m) + (commPairIdx a b).val <
        (n + m) + cnf.length + m + (n + m)) := by omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [getElem_allCommPairs a b (allCommPairs (n + m)) rfl]

/-- Addition closure for `IsNullWitness`. -/
lemma isNullWitness_add {F : Type*} [Field F] {n m : Nat} {cnf : CNF n}
    {extDefs : List (FregeFormula (n + m))}
    {P Q : NCFormula F (extWitnessLen n m cnf.length)} {E₁ E₂ : NCFormula F (n + m)}
    (h1 : IsNullWitness cnf extDefs P E₁) (h2 : IsNullWitness cnf extDefs Q E₂) :
    IsNullWitness cnf extDefs (.add P Q) (.add E₁ E₂) := by
  constructor
  · simp [substFormula, NCFormula.evalFormal, h1.1, h2.1]
  · simp [substFormula, NCFormula.evalFormal, h1.2, h2.2]

/-- Negation closure for `IsNullWitness`. -/
lemma isNullWitness_neg {F : Type*} [Field F] {n m : Nat} {cnf : CNF n}
    {extDefs : List (FregeFormula (n + m))}
    {P : NCFormula F (extWitnessLen n m cnf.length)} {E : NCFormula F (n + m)}
    (h : IsNullWitness cnf extDefs P E) :
    IsNullWitness cnf extDefs (.neg P) (.neg E) := by
  constructor
  · simp [substFormula, NCFormula.evalFormal, h.1]
  · simp [substFormula, NCFormula.evalFormal, h.2]

/-- Subtraction closure for `IsNullWitness`. -/
lemma isNullWitness_sub {F : Type*} [Field F] {n m : Nat} {cnf : CNF n}
    {extDefs : List (FregeFormula (n + m))}
    {P Q : NCFormula F (extWitnessLen n m cnf.length)} {E₁ E₂ : NCFormula F (n + m)}
    (h1 : IsNullWitness cnf extDefs P E₁) (h2 : IsNullWitness cnf extDefs Q E₂) :
    IsNullWitness cnf extDefs (P.sub Q) (E₁.sub E₂) :=
  isNullWitness_add h1 (isNullWitness_neg h2)

/-- Left multiplication closure by any pure formula `U : NCFormula F (n + m)`. -/
lemma isNullWitness_mulLeft {F : Type*} [Field F] {n m : Nat} {cnf : CNF n}
    {extDefs : List (FregeFormula (n + m))} (U : NCFormula F (n + m))
    {P : NCFormula F (extWitnessLen n m cnf.length)} {E : NCFormula F (n + m)}
    (h : IsNullWitness cnf extDefs P E) :
    IsNullWitness cnf extDefs (.mul (liftPure U) P) (.mul U E) := by
  constructor
  · simp [substFormula, NCFormula.evalFormal, substFormula_liftPure_zero, h.1]
  · simp [substFormula, NCFormula.evalFormal, substFormula_liftPure_axiom, h.2]

/-- Right multiplication closure by any pure formula `U : NCFormula F (n + m)`. -/
lemma isNullWitness_mulRight {F : Type*} [Field F] {n m : Nat} {cnf : CNF n}
    {extDefs : List (FregeFormula (n + m))}
    {P : NCFormula F (extWitnessLen n m cnf.length)} {E : NCFormula F (n + m)}
    (h : IsNullWitness cnf extDefs P E) (U : NCFormula F (n + m)) :
    IsNullWitness cnf extDefs (.mul P (liftPure U)) (.mul E U) := by
  constructor
  · simp [substFormula, NCFormula.evalFormal, substFormula_liftPure_zero, h.1]
  · simp [substFormula, NCFormula.evalFormal, substFormula_liftPure_axiom, h.2]

/-- Single-variable commutator expansion witnessing `x_a * V - V * x_a`. -/
def commVarLeft {F : Type*} [Zero F] {n m cnfLen : Nat} (a : Fin (n + m)) :
    NCFormula F (n + m) → NCFormula F (extWitnessLen n m cnfLen)
  | .const _ => .zero
  | .var b => .var ⟨(n + m) + cnfLen + m + (n + m) + (commPairIdx a b).val,
      by dsimp [extWitnessLen]; rw [length_allCommPairs]; omega⟩
  | .add f g => .add (commVarLeft a f) (commVarLeft a g)
  | .neg f => .neg (commVarLeft a f)
  | .mul f g =>
    .add (.mul (commVarLeft a f) (liftPure g)) (.mul (liftPure f) (commVarLeft a g))

private lemma ncFormula_size_pos {R : Type*} {N : Nat} : ∀ F : NCFormula R N, 1 ≤ F.size
  | .const _ | .var _ => Nat.le_refl 1
  | .add f g => by
    have := ncFormula_size_pos f
    simp only [NCFormula.size]; omega
  | .mul f g => by
    have := ncFormula_size_pos f
    simp only [NCFormula.size]; omega
  | .neg f => by
    have := ncFormula_size_pos f
    simp only [NCFormula.size]; omega

/-- Syntactic size of `commVarLeft a V` is at most `2 * V.size ^ 2`. -/
lemma size_commVarLeft_le {F : Type*} [Zero F] {n m cnfLen : Nat} (a : Fin (n + m)) :
    ∀ V : NCFormula F (n + m), (commVarLeft (cnfLen := cnfLen) a V).size ≤ 2 * V.size ^ 2
  | .const _ => by simp [commVarLeft, NCFormula.zero, NCFormula.size]
  | .var _ => by simp [commVarLeft, NCFormula.size]
  | .add f g => by
    have ihf := size_commVarLeft_le (cnfLen := cnfLen) a f
    have ihg := size_commVarLeft_le (cnfLen := cnfLen) a g
    have hf := ncFormula_size_pos f
    have hg := ncFormula_size_pos g
    simp only [commVarLeft, NCFormula.size]
    nlinarith
  | .neg f => by
    have ihf := size_commVarLeft_le (cnfLen := cnfLen) a f
    have hf := ncFormula_size_pos f
    simp only [commVarLeft, NCFormula.size]
    nlinarith
  | .mul f g => by
    have ihf := size_commVarLeft_le (cnfLen := cnfLen) a f
    have ihg := size_commVarLeft_le (cnfLen := cnfLen) a g
    have hf := ncFormula_size_pos f
    have hg := ncFormula_size_pos g
    simp only [commVarLeft, NCFormula.size, size_liftPure]
    nlinarith

/-- Correctness of `commVarLeft a V`: null-witnesses `x_a * V - V * x_a`. -/
theorem isNullWitness_commVarLeft {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (a : Fin (n + m)) :
    ∀ V : NCFormula F (n + m),
      IsNullWitness cnf extDefs (commVarLeft a V) ((NCFormula.var a).mul V |>.sub (V.mul (.var a)))
  | .const c => by
    refine isNullWitness_congr (isNullWitness_zero cnf extDefs) ?_
    simp only [NCFormula.zero, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (0 : F) : NCPoly F (n + m)) = 0 from map_zero _]
    have hc : ncX a * ncC c = ncC c * ncX a := by
      rw [ncC, ← Algebra.commutes c (ncX a)]
    rw [hc, add_neg_cancel]
  | .var b => isNullWitness_comm cnf extDefs a b
  | .add f g => by
    refine isNullWitness_congr
      (isNullWitness_add (isNullWitness_commVarLeft cnf extDefs a f)
        (isNullWitness_commVarLeft cnf extDefs a g)) ?_
    simp only [NCFormula.sub, NCFormula.evalFormal]
    noncomm_ring
  | .neg f => by
    refine isNullWitness_congr (isNullWitness_neg (isNullWitness_commVarLeft cnf extDefs a f)) ?_
    simp only [NCFormula.sub, NCFormula.evalFormal]
    noncomm_ring
  | .mul f g => by
    have ihf := isNullWitness_commVarLeft cnf extDefs a f
    have ihg := isNullWitness_commVarLeft cnf extDefs a g
    refine isNullWitness_congr
      (isNullWitness_add (isNullWitness_mulRight ihf g) (isNullWitness_mulLeft f ihg)) ?_
    simp only [NCFormula.sub, NCFormula.evalFormal]
    noncomm_ring

/-- Bilinear commutator expansion witnessing `U * V - V * U` using quadratically many axiom
terms. -/
def commWitness {F : Type*} [Zero F] {n m cnfLen : Nat} :
    NCFormula F (n + m) → NCFormula F (n + m) → NCFormula F (extWitnessLen n m cnfLen)
  | .const _, _ => .zero
  | .var a, V => commVarLeft a V
  | .add f g, V => .add (commWitness f V) (commWitness g V)
  | .neg f, V => .neg (commWitness f V)
  | .mul f g, V =>
    .add (.mul (liftPure f) (commWitness g V)) (.mul (commWitness f V) (liftPure g))

/-- Syntactic size of `commWitness U V` is at most `2 * U.size ^ 2 * V.size ^ 2`. -/
lemma size_commWitness_le {F : Type*} [Zero F] {n m cnfLen : Nat} :
    ∀ U V : NCFormula F (n + m),
      (commWitness (cnfLen := cnfLen) U V).size ≤ 2 * U.size ^ 2 * V.size ^ 2
  | .const _, V => by
    have hV := ncFormula_size_pos V
    simp only [commWitness, NCFormula.zero, NCFormula.size]
    nlinarith
  | .var a, V => by
    simpa [commWitness, NCFormula.size] using size_commVarLeft_le (cnfLen := cnfLen) a V
  | .add f g, V => by
    have ihf := size_commWitness_le (cnfLen := cnfLen) f V
    have ihg := size_commWitness_le (cnfLen := cnfLen) g V
    have hV := ncFormula_size_pos V
    have hf := ncFormula_size_pos f
    have hg := ncFormula_size_pos g
    have hV2 : 1 ≤ V.size ^ 2 := by nlinarith
    have hfg : 2 * f.size ^ 2 + 2 * g.size ^ 2 + 1 ≤ 2 * (f.size + g.size + 1) ^ 2 := by nlinarith
    simp only [commWitness, NCFormula.size]
    calc (commWitness (cnfLen := cnfLen) f V).size +
          (commWitness (cnfLen := cnfLen) g V).size + 1
        ≤ 2 * f.size ^ 2 * V.size ^ 2 + 2 * g.size ^ 2 * V.size ^ 2 + V.size ^ 2 := by omega
      _ = (2 * f.size ^ 2 + 2 * g.size ^ 2 + 1) * V.size ^ 2 := by ring
      _ ≤ 2 * (f.size + g.size + 1) ^ 2 * V.size ^ 2 := Nat.mul_le_mul_right _ hfg
  | .neg f, V => by
    have ihf := size_commWitness_le (cnfLen := cnfLen) f V
    have hV := ncFormula_size_pos V
    have hf := ncFormula_size_pos f
    simp only [commWitness, NCFormula.size]
    nlinarith
  | .mul f g, V => by
    have ihf := size_commWitness_le (cnfLen := cnfLen) f V
    have ihg := size_commWitness_le (cnfLen := cnfLen) g V
    have hV := ncFormula_size_pos V
    have hf := ncFormula_size_pos f
    have hg := ncFormula_size_pos g
    have hV2 : 1 ≤ V.size ^ 2 := by nlinarith
    have hfg : 2 * f.size ^ 2 + 2 * g.size ^ 2 + f.size + g.size + 3 ≤
        2 * (f.size + g.size + 1) ^ 2 := by nlinarith
    simp only [commWitness, NCFormula.size, size_liftPure]
    calc f.size + (commWitness (cnfLen := cnfLen) g V).size + 1 +
          ((commWitness (cnfLen := cnfLen) f V).size + g.size + 1) + 1
        ≤ 2 * f.size ^ 2 * V.size ^ 2 + 2 * g.size ^ 2 * V.size ^ 2 +
            (f.size + g.size + 3) := by omega
      _ ≤ 2 * f.size ^ 2 * V.size ^ 2 + 2 * g.size ^ 2 * V.size ^ 2 +
            (f.size + g.size + 3) * V.size ^ 2 := by
          have hmul : f.size + g.size + 3 ≤ (f.size + g.size + 3) * V.size ^ 2 :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
      _ = (2 * f.size ^ 2 + 2 * g.size ^ 2 + f.size + g.size + 3) * V.size ^ 2 := by ring
      _ ≤ 2 * (f.size + g.size + 1) ^ 2 * V.size ^ 2 := Nat.mul_le_mul_right _ hfg

/-- Correctness of `commWitness U V`: null-witnesses `U * V - V * U`. -/
theorem isNullWitness_commWitness {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) :
    ∀ U V : NCFormula F (n + m),
      IsNullWitness cnf extDefs (commWitness U V) (U.mul V |>.sub (V.mul U))
  | .const c, V => by
    refine isNullWitness_congr (isNullWitness_zero cnf extDefs) ?_
    simp only [NCFormula.zero, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (0 : F) : NCPoly F (n + m)) = 0 from map_zero _]
    have hc : ncC c * V.evalFormal = V.evalFormal * ncC c := by
      rw [ncC, Algebra.commutes c V.evalFormal]
    rw [hc, add_neg_cancel]
  | .var a, V => isNullWitness_commVarLeft cnf extDefs a V
  | .add f g, V => by
    refine isNullWitness_congr
      (isNullWitness_add (isNullWitness_commWitness cnf extDefs f V)
        (isNullWitness_commWitness cnf extDefs g V)) ?_
    simp only [NCFormula.sub, NCFormula.evalFormal]
    noncomm_ring
  | .neg f, V => by
    refine isNullWitness_congr (isNullWitness_neg (isNullWitness_commWitness cnf extDefs f V)) ?_
    simp only [NCFormula.sub, NCFormula.evalFormal]
    noncomm_ring
  | .mul f g, V => by
    have ihf := isNullWitness_commWitness cnf extDefs f V
    have ihg := isNullWitness_commWitness cnf extDefs g V
    refine isNullWitness_congr
      (isNullWitness_add (isNullWitness_mulLeft f ihg) (isNullWitness_mulRight ihf g)) ?_
    simp only [NCFormula.sub, NCFormula.evalFormal]
    noncomm_ring

/-- Structural witness for Boolean idempotence `P^2 - P` where `P = fregeFalsityPoly F φ`. -/
def boolIdemWitness (F : Type*) [Zero F] [One F] {n m cnfLen : Nat} :
    FregeFormula (n + m) → NCFormula F (extWitnessLen n m cnfLen)
  | .var v => .var ⟨(n + m) + cnfLen + m + v.val, by dsimp [extWitnessLen]; omega⟩
  | .falsum => .zero
  | .imp ψ χ =>
    let A : NCFormula F (n + m) := fregeFalsityPoly F ψ
    let B : NCFormula F (n + m) := fregeFalsityPoly F χ
    let C : NCFormula F (n + m) := NCFormula.sub .one A
    let swapTerm := NCFormula.mul (liftPure C) (NCFormula.mul (commWitness B C) (liftPure B))
    let leftTerm := NCFormula.mul (boolIdemWitness F ψ) (liftPure (NCFormula.mul B B))
    let rightTerm := NCFormula.mul (liftPure C) (boolIdemWitness F χ)
    NCFormula.add swapTerm (NCFormula.add leftTerm rightTerm)

/-- Syntactic size of `boolIdemWitness F φ` is at most `5000 * φ.formSize ^ 5`. -/
lemma size_boolIdemWitness_le {F : Type*} [Zero F] [One F] {n m cnfLen : Nat} :
    ∀ φ : FregeFormula (n + m),
      (boolIdemWitness (cnfLen := cnfLen) F φ).size ≤ 5000 * φ.formSize ^ 5
  | .var _ => by simp [boolIdemWitness, FregeFormula.formSize, NCFormula.size]
  | .falsum => by simp [boolIdemWitness, NCFormula.zero, FregeFormula.formSize, NCFormula.size]
  | .imp ψ χ => by
    have ih1 := size_boolIdemWitness_le (F := F) (cnfLen := cnfLen) ψ
    have ih2 := size_boolIdemWitness_le (F := F) (cnfLen := cnfLen) χ
    have hA : (fregeFalsityPoly F ψ).size ≤ 6 * ψ.formSize := size_fregeFalsityPoly_le ψ
    have hB : (fregeFalsityPoly F χ).size ≤ 6 * χ.formSize := size_fregeFalsityPoly_le χ
    have hψ := FregeFormula.formSize_pos ψ
    have hχ := FregeFormula.formSize_pos χ
    have hc : (NCFormula.sub (.one : NCFormula F (n + m)) (fregeFalsityPoly F ψ)).size ≤
        9 * ψ.formSize := by
      simp only [NCFormula.sub, NCFormula.one, NCFormula.size]
      omega
    have hcw := size_commWitness_le (cnfLen := cnfLen) (fregeFalsityPoly F χ)
      (NCFormula.sub .one (fregeFalsityPoly F ψ))
    have hcw' : (commWitness (cnfLen := cnfLen) (fregeFalsityPoly F χ)
        (NCFormula.sub .one (fregeFalsityPoly F ψ))).size ≤
        5832 * (ψ.formSize ^ 2 * χ.formSize ^ 2) := by
      calc (commWitness _ _).size
          ≤ 2 * (fregeFalsityPoly F χ).size ^ 2 *
              (NCFormula.sub (.one : NCFormula F (n + m)) (fregeFalsityPoly F ψ)).size ^ 2 := hcw
        _ ≤ 2 * (6 * χ.formSize) ^ 2 * (9 * ψ.formSize) ^ 2 := by
            gcongr
        _ = 5832 * (ψ.formSize ^ 2 * χ.formSize ^ 2) := by ring
    let CW := commWitness (cnfLen := cnfLen) (fregeFalsityPoly F χ)
      (NCFormula.sub .one (fregeFalsityPoly F ψ))
    have hcw'' : CW.size ≤ 5832 * (ψ.formSize ^ 2 * χ.formSize ^ 2) := hcw'
    dsimp only [boolIdemWitness]
    simp only [NCFormula.size, size_liftPure, NCFormula.sub, NCFormula.one, FregeFormula.formSize]
    dsimp only [CW] at hcw''
    simp only [NCFormula.sub, NCFormula.one] at hcw''
    have hbinom : ψ.formSize ^ 5 + χ.formSize ^ 5 + 30 * ψ.formSize ^ 2 * χ.formSize ^ 2 +
        5 * ψ.formSize + 5 * χ.formSize + 1 ≤ (1 + ψ.formSize + χ.formSize) ^ 5 := by
      have heq : (1 + ψ.formSize + χ.formSize) ^ 5 =
          (ψ.formSize ^ 5 + χ.formSize ^ 5 + 30 * ψ.formSize ^ 2 * χ.formSize ^ 2 +
            5 * ψ.formSize + 5 * χ.formSize + 1) +
          (5 * ψ.formSize ^ 4 * χ.formSize + 10 * ψ.formSize ^ 3 * χ.formSize ^ 2 +
            10 * ψ.formSize ^ 2 * χ.formSize ^ 3 + 5 * ψ.formSize * χ.formSize ^ 4 +
            5 * ψ.formSize ^ 4 + 20 * ψ.formSize ^ 3 * χ.formSize +
            20 * ψ.formSize * χ.formSize ^ 3 + 5 * χ.formSize ^ 4 +
            10 * ψ.formSize ^ 3 + 30 * ψ.formSize ^ 2 * χ.formSize +
            30 * ψ.formSize * χ.formSize ^ 2 + 10 * χ.formSize ^ 3 +
            10 * ψ.formSize ^ 2 + 20 * ψ.formSize * χ.formSize + 10 * χ.formSize ^ 2) := by ring
      omega
    calc _ ≤ 5000 * ψ.formSize ^ 5 + 5000 * χ.formSize ^ 5 +
            5832 * (ψ.formSize ^ 2 * χ.formSize ^ 2) + 16 * ψ.formSize + 18 * χ.formSize + 11 := by
          omega
      _ ≤ 5000 * (ψ.formSize ^ 5 + χ.formSize ^ 5 + 30 * (ψ.formSize ^ 2 * χ.formSize ^ 2) +
            5 * ψ.formSize + 5 * χ.formSize + 1) := by omega
      _ ≤ 5000 * (1 + ψ.formSize + χ.formSize) ^ 5 := by
          rw [Nat.mul_assoc 30] at hbinom
          exact Nat.mul_le_mul_left 5000 hbinom

/-- Correctness of `boolIdemWitness F φ`: null-witnesses `P^2 - P` for
`P = fregeFalsityPoly F φ`. -/
theorem isNullWitness_boolIdemWitness {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) :
    ∀ φ : FregeFormula (n + m),
      IsNullWitness cnf extDefs (boolIdemWitness F φ)
        ((fregeFalsityPoly F φ).mul (fregeFalsityPoly F φ) |>.sub (fregeFalsityPoly F φ))
  | .var v => by
    refine isNullWitness_congr (isNullWitness_bool cnf extDefs v) ?_
    simp only [boolAxiomPoly, fregeFalsityPoly, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  | .falsum => by
    refine isNullWitness_congr (isNullWitness_zero cnf extDefs) ?_
    simp only [NCFormula.zero, fregeFalsityPoly, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (0 : F) : NCPoly F (n + m)) = 0 from map_zero _,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  | .imp ψ χ => by
    have ih1 := isNullWitness_boolIdemWitness (F := F) cnf extDefs ψ
    have ih2 := isNullWitness_boolIdemWitness (F := F) cnf extDefs χ
    have hcw := isNullWitness_commWitness (F := F) cnf extDefs (fregeFalsityPoly F χ)
      (NCFormula.sub .one (fregeFalsityPoly F ψ))
    have hswap := isNullWitness_mulLeft (NCFormula.sub .one (fregeFalsityPoly F ψ))
      (isNullWitness_mulRight hcw (fregeFalsityPoly F χ))
    have hleft := isNullWitness_mulRight ih1
      (NCFormula.mul (fregeFalsityPoly F χ) (fregeFalsityPoly F χ))
    have hright := isNullWitness_mulLeft (NCFormula.sub .one (fregeFalsityPoly F ψ)) ih2
    refine isNullWitness_congr (isNullWitness_add hswap (isNullWitness_add hleft hright)) ?_
    simp only [fregeFalsityPoly, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring

/-! ## Section 5: Telescoping Product Compilation from Extended Frege -/

private def findClauseFin {n : Nat} : (cnf : CNF n) → FregeFormula n → Option (Fin cnf.length)
  | [], _ => none
  | c :: cs, φ =>
    if clauseToFrege c = φ then some ⟨0, Nat.zero_lt_succ cs.length⟩
    else (findClauseFin cs φ).map fun idx => ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private lemma findClauseFin_spec {n : Nat} :
    ∀ (cnf : CNF n) {φ : FregeFormula n},
      φ ∈ cnf.map clauseToFrege →
        ∃ j : Fin cnf.length, findClauseFin cnf φ = some j ∧ clauseToFrege cnf[j] = φ
  | [], _, h => by simp at h
  | c :: cs, φ, h => by
    rw [List.mem_map] at h
    rcases h with ⟨c', hc', hce⟩
    dsimp only [findClauseFin]
    by_cases heq : clauseToFrege c = φ
    · refine ⟨⟨0, Nat.zero_lt_succ cs.length⟩, by simp [heq], heq⟩
    · have hcs : φ ∈ cs.map clauseToFrege := by
        rcases List.mem_cons.mp hc' with rfl | hmem
        · exact False.elim (heq hce)
        · exact List.mem_map.mpr ⟨c', hmem, hce⟩
      obtain ⟨j, hj1, hj2⟩ := findClauseFin_spec cs hcs
      refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_, ?_⟩
      · simp [heq, hj1]
      · simpa using hj2

/-- Ordered prefix product `∏_{φ ∈ fs} (1 - fregeFalsityPoly F φ)` over `NCFormula F N`. -/
def efPrefixProd (F : Type*) [One F] {N : Nat} (fs : List (FregeFormula N)) : NCFormula F N :=
  fs.foldl (fun acc φ => NCFormula.mul acc (NCFormula.sub .one (fregeFalsityPoly F φ))) .one

private lemma fregeListFormSize_foldl_add {N : Nat} (fs : List (FregeFormula N)) (init : Nat) :
    fs.foldl (fun acc φ => acc + φ.formSize) init = init + fregeListFormSize fs := by
  induction fs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons φ rest ih =>
    have hcons : fregeListFormSize (φ :: rest) = φ.formSize + fregeListFormSize rest := by
      dsimp only [fregeListFormSize]
      simp only [List.foldl_cons, Nat.zero_add]
      exact ih φ.formSize
    simp only [List.foldl_cons]
    rw [ih (init + φ.formSize), hcons, Nat.add_assoc]

private lemma fregeListFormSize_cons {N : Nat} (φ : FregeFormula N) (fs : List (FregeFormula N)) :
    fregeListFormSize (φ :: fs) = φ.formSize + fregeListFormSize fs := by
  dsimp only [fregeListFormSize]
  simp only [List.foldl_cons, Nat.zero_add]
  exact fregeListFormSize_foldl_add fs φ.formSize

private lemma size_efPrefixProd_foldl_le {F : Type*} [One F] {N : Nat} :
    ∀ (fs : List (FregeFormula N)) (init : NCFormula F N),
      (fs.foldl (fun acc φ => NCFormula.mul acc (NCFormula.sub .one (fregeFalsityPoly F φ)))
        init).size ≤ init.size + 10 * fregeListFormSize fs
  | [], init => by simp [fregeListFormSize]
  | φ :: rest, init => by
    have ih := size_efPrefixProd_foldl_le rest
      (NCFormula.mul init (NCFormula.sub .one (fregeFalsityPoly F φ)))
    have hfp : (fregeFalsityPoly F φ).size ≤ 6 * φ.formSize := size_fregeFalsityPoly_le φ
    have hpos := FregeFormula.formSize_pos φ
    have hstep : (NCFormula.mul init (NCFormula.sub (.one : NCFormula F N)
        (fregeFalsityPoly F φ))).size ≤ init.size + 10 * φ.formSize := by
      simp only [NCFormula.size, NCFormula.sub, NCFormula.one]
      omega
    have hfl := fregeListFormSize_cons φ rest
    simp only [List.foldl_cons]
    omega

/-- Syntactic size of `efPrefixProd F fs` is at most `10 * fregeListFormSize fs + 1`. -/
lemma size_efPrefixProd_le {F : Type*} [One F] {N : Nat} (fs : List (FregeFormula N)) :
    (efPrefixProd F fs).size ≤ 10 * fregeListFormSize fs + 1 := by
  have h := size_efPrefixProd_foldl_le (F := F) fs (.one : NCFormula F N)
  have hone : (NCFormula.one : NCFormula F N).size = 1 := rfl
  rw [hone] at h
  dsimp only [efPrefixProd]
  omega

private lemma evalFormal_efPrefixProd_foldl {F : Type*} [CommRing F] {N : Nat}
    (init : NCFormula F N) (fs : List (FregeFormula N)) :
    (fs.foldl (fun acc φ => NCFormula.mul acc (NCFormula.sub .one (fregeFalsityPoly F φ)))
        init).evalFormal = init.evalFormal * (efPrefixProd F fs).evalFormal := by
  induction fs generalizing init with
  | nil => simp [efPrefixProd, NCFormula.one, NCFormula.evalFormal]
  | cons φ rest ih =>
    dsimp only [efPrefixProd]
    have ih1 := ih (NCFormula.mul init (NCFormula.sub .one (fregeFalsityPoly F φ)))
    have ih2 := ih (NCFormula.mul (.one : NCFormula F N) (NCFormula.sub .one (fregeFalsityPoly F φ)))
    rw [List.foldl_cons, ih1, List.foldl_cons, ih2]
    simp only [NCFormula.one, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F N) = 1 from map_one _, one_mul, mul_assoc]

private lemma fregeListFormSize_take_le {N : Nat} :
    ∀ (k : Nat) (fs : List (FregeFormula N)),
      fregeListFormSize (fs.take k) ≤ fregeListFormSize fs
  | 0, _ => by simp [fregeListFormSize]
  | _ + 1, [] => by simp [fregeListFormSize]
  | k + 1, φ :: fs => by
    have ih := fregeListFormSize_take_le k fs
    have h1 := fregeListFormSize_cons φ (fs.take k)
    have h2 := fregeListFormSize_cons φ fs
    simp only [List.take_succ_cons, h1, h2]
    omega

private lemma fregeListFormSize_drop_le {N : Nat} :
    ∀ (k : Nat) (fs : List (FregeFormula N)),
      fregeListFormSize (fs.drop k) ≤ fregeListFormSize fs
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => by simp [fregeListFormSize]
  | k + 1, φ :: fs => by
    have ih := fregeListFormSize_drop_le k fs
    have h2 := fregeListFormSize_cons φ fs
    simp only [List.drop_succ_cons, h2]
    omega

private lemma formSize_getD_le_fregeListFormSize {N : Nat} :
    ∀ (k : Nat) (fs : List (FregeFormula N)), k < fs.length →
      (fs.getD k .falsum).formSize ≤ fregeListFormSize fs
  | 0, [] , h => False.elim (Nat.not_lt_zero _ h)
  | 0, φ :: fs, _ => by
    have h2 := fregeListFormSize_cons φ fs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, h2]
    omega
  | k + 1, [] , h => False.elim (Nat.not_lt_zero _ h)
  | k + 1, φ :: fs, h => by
    have ih := formSize_getD_le_fregeListFormSize k fs (Nat.lt_of_succ_lt_succ h)
    have h2 := fregeListFormSize_cons φ fs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at ih ⊢
    rw [h2]
    omega

/-- Null-witness absorbing factor `P(prev[k])` into the right of `efPrefixProd F prev`:
witnesses `(efPrefixProd F prev) * fregeFalsityPoly F (prev.getD k .falsum)` using only
`prev` commutators and Boolean idempotence on `prev[k]`. -/
def absorbFactorWitness (F : Type*) [Zero F] [One F] {n m cnfLen : Nat}
    (prev : List (FregeFormula (n + m))) (k : Nat) :
    NCFormula F (extWitnessLen n m cnfLen) :=
  let φ := prev.getD k .falsum
  let Pφ := fregeFalsityPoly F φ
  let A : NCFormula F (n + m) := efPrefixProd F (prev.take k)
  let B : NCFormula F (n + m) := efPrefixProd F (prev.drop (k + 1))
  let tComm := NCFormula.mul (liftPure (NCFormula.mul A (NCFormula.sub .one Pφ)))
    (commWitness B Pφ)
  let tBool := NCFormula.mul (liftPure A)
    (NCFormula.mul (NCFormula.neg (boolIdemWitness F φ)) (liftPure B))
  NCFormula.add tComm tBool

/-- Syntactic size of `absorbFactorWitness F prev k` is at most
`6000 * (10 * fregeListFormSize prev + 2) ^ 5`. -/
lemma size_absorbFactorWitness_le {F : Type*} [Zero F] [One F] {n m cnfLen : Nat}
    (prev : List (FregeFormula (n + m))) (k : Nat) (hk : k < prev.length) :
    (absorbFactorWitness (cnfLen := cnfLen) F prev k).size ≤
      6000 * (10 * fregeListFormSize prev + 2) ^ 5 := by
  let S := 10 * fregeListFormSize prev + 2
  have hSpos : 2 ≤ S := by dsimp [S]; omega
  have hφ : (prev.getD k .falsum).formSize ≤ S := by
    have := formSize_getD_le_fregeListFormSize k prev hk
    dsimp [S]; omega
  have hPφ : (fregeFalsityPoly F (prev.getD k .falsum)).size ≤ 6 * S := by
    have := size_fregeFalsityPoly_le (R := F) (prev.getD k .falsum)
    omega
  have hA : (efPrefixProd F (prev.take k)).size ≤ S := by
    have := size_efPrefixProd_le (F := F) (prev.take k)
    have ht := fregeListFormSize_take_le k prev
    dsimp [S]; omega
  have hB : (efPrefixProd F (prev.drop (k + 1))).size ≤ S := by
    have := size_efPrefixProd_le (F := F) (prev.drop (k + 1))
    have hd := fregeListFormSize_drop_le (k + 1) prev
    dsimp [S]; omega
  have hcw : (commWitness (cnfLen := cnfLen) (efPrefixProd F (prev.drop (k + 1)))
      (fregeFalsityPoly F (prev.getD k .falsum))).size ≤ 72 * S ^ 4 := by
    have h0 := size_commWitness_le (cnfLen := cnfLen)
      (efPrefixProd F (prev.drop (k + 1))) (fregeFalsityPoly F (prev.getD k .falsum))
    calc (commWitness _ _).size
        ≤ 2 * (efPrefixProd F (prev.drop (k + 1))).size ^ 2 *
            (fregeFalsityPoly F (prev.getD k .falsum)).size ^ 2 := h0
      _ ≤ 2 * S ^ 2 * (6 * S) ^ 2 := by gcongr
      _ = 72 * S ^ 4 := by ring
  let S5 := S ^ 5
  have hS4 : 72 * S ^ 4 ≤ 72 * S5 := by
    apply Nat.mul_le_mul_left 72
    calc S ^ 4 = S ^ 4 * 1 := by ring
      _ ≤ S ^ 4 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S5 := by dsimp [S5]; ring
  have hcw5 : (commWitness (cnfLen := cnfLen) (efPrefixProd F (prev.drop (k + 1)))
      (fregeFalsityPoly F (prev.getD k .falsum))).size ≤ 72 * S5 := Nat.le_trans hcw hS4
  have hbi : (boolIdemWitness (cnfLen := cnfLen) F (prev.getD k .falsum)).size ≤
      5000 * (prev.getD k .falsum).formSize ^ 5 := size_boolIdemWitness_le _
  have hbiS : (boolIdemWitness (cnfLen := cnfLen) F (prev.getD k .falsum)).size ≤ 5000 * S5 :=
    Nat.le_trans hbi (Nat.mul_le_mul_left 5000 (Nat.pow_le_pow_left hφ 5))
  have hS1 : S ≤ S5 := Nat.le_self_pow (by decide) S
  have h1S5 : 1 ≤ S5 := Nat.one_le_pow 5 S (by omega)
  dsimp only [absorbFactorWitness]
  simp only [NCFormula.size, size_liftPure, NCFormula.sub, NCFormula.one]
  change _ ≤ 6000 * S5
  omega

/-- Correctness of `absorbFactorWitness F prev k`: witnesses
`(efPrefixProd F prev) * fregeFalsityPoly F (prev.getD k .falsum)`. -/
theorem isNullWitness_absorbFactorWitness {F : Type*} [Field F] {n m : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m))) (prev : List (FregeFormula (n + m)))
    (k : Nat) (hk : k < prev.length) :
    IsNullWitness cnf extDefs (absorbFactorWitness F prev k)
      ((efPrefixProd F prev).mul (fregeFalsityPoly F (prev.getD k .falsum))) := by
  let φ := prev.getD k .falsum
  have hφeq : φ = prev[k] := by
    dsimp [φ]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hsplit : prev = prev.take k ++ prev[k] :: prev.drop (k + 1) := by
    have h1 := List.take_append_drop k prev
    have h2 : prev.drop k = prev[k] :: prev.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [← h2, h1]
  have hprod : (efPrefixProd F prev).evalFormal =
      ((efPrefixProd F (prev.take k)).evalFormal *
        (1 - (fregeFalsityPoly F φ).evalFormal)) *
        (efPrefixProd F (prev.drop (k + 1))).evalFormal := by
    conv_lhs => rw [hsplit]
    dsimp only [efPrefixProd]
    rw [List.foldl_append, List.foldl_cons, evalFormal_efPrefixProd_foldl]
    simp only [NCFormula.evalFormal, NCFormula.sub, NCFormula.one,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _, hφeq]
    noncomm_ring
  have hcw := isNullWitness_commWitness (F := F) cnf extDefs
    (efPrefixProd F (prev.drop (k + 1))) (fregeFalsityPoly F φ)
  have ht1 := isNullWitness_mulLeft
    (NCFormula.mul (efPrefixProd F (prev.take k)) (NCFormula.sub .one (fregeFalsityPoly F φ))) hcw
  have hbi := isNullWitness_boolIdemWitness (F := F) cnf extDefs φ
  have ht2 := isNullWitness_mulLeft (efPrefixProd F (prev.take k))
    (isNullWitness_mulRight (isNullWitness_neg hbi) (efPrefixProd F (prev.drop (k + 1))))
  refine isNullWitness_congr (isNullWitness_add ht1 ht2) ?_
  simp only [NCFormula.evalFormal, NCFormula.sub, NCFormula.one,
    show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _, hprod]
  noncomm_ring

/-- Null-witness for a single non-`mp` step `s : EFStep n m`, witnessing
`fregeFalsityPoly F (s.formula extDefs prev)`. -/
def efAxiomStepWitness (F : Type*) [Zero F] [One F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) :
    EFStep n m → NCFormula F (extWitnessLen n m cnf.length)
  | .hyp ψ =>
    match findClauseFin cnf ψ with
    | some j => .var ⟨(n + m) + j.val, by dsimp [extWitnessLen]; omega⟩
    | none => .zero
  | .extFwd i =>
    if hi : i < m then
      let D := extDefs.getD i .falsum
      let PD := fregeFalsityPoly F D
      let wBool := NCFormula.neg (boolIdemWitness F D)
      let wExt := NCFormula.mul
        (.var ⟨(n + m) + cnf.length + i, by dsimp [extWitnessLen]; omega⟩) (liftPure PD)
      NCFormula.sub wBool wExt
    else .zero
  | .extBwd i =>
    if hi : i < m then
      let X : FregeFormula (n + m) := .var ⟨n + i, by omega⟩
      let PX := fregeFalsityPoly F X
      let wBool := NCFormula.neg (boolIdemWitness F X)
      let wExt := NCFormula.mul
        (.var ⟨(n + m) + cnf.length + i, by dsimp [extWitnessLen]; omega⟩) (liftPure PX)
      NCFormula.add wBool wExt
    else .zero
  | .axK φ ψ =>
    let A := fregeFalsityPoly F φ
    let B := fregeFalsityPoly F ψ
    let wBool := NCFormula.mul (NCFormula.neg (boolIdemWitness F φ))
      (liftPure (NCFormula.sub .one B))
    let wComm := NCFormula.mul (liftPure (NCFormula.sub .one A))
      (commWitness (NCFormula.sub .one B) A)
    NCFormula.add wBool wComm
  | .axDN φ => NCFormula.neg (boolIdemWitness F φ)
  | .axS φ ψ χ =>
    let A := fregeFalsityPoly F φ
    let B := fregeFalsityPoly F ψ
    let C := fregeFalsityPoly F χ
    let Uform := FregeFormula.imp φ (FregeFormula.imp ψ χ)
    let U := fregeFalsityPoly F Uform
    let wU := NCFormula.neg (boolIdemWitness F Uform)
    let tA := NCFormula.mul (NCFormula.neg (boolIdemWitness F φ)) (liftPure (NCFormula.mul B C))
    let tComm := NCFormula.mul (liftPure (NCFormula.sub .one A))
      (NCFormula.mul (commWitness B (NCFormula.sub .one A)) (liftPure C))
    let wRest := NCFormula.mul (liftPure (NCFormula.sub .one U)) (NCFormula.sub tA tComm)
    NCFormula.add wU wRest
  | .mp _ _ => .zero

/-- Syntactic size of `efAxiomStepWitness F cnf extDefs s` is at most
`6000 * (s.formula extDefs prev).formSize ^ 5`. -/
lemma size_efAxiomStepWitness_le {F : Type*} [Zero F] [One F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) (prev : List (FregeFormula (n + m))) :
    ∀ s : EFStep n m,
      (efAxiomStepWitness F cnf extDefs s).size ≤
        6000 * (s.formula extDefs prev).formSize ^ 5
  | .hyp ψ => by
    dsimp only [efAxiomStepWitness]
    have hpos := FregeFormula.formSize_pos (EFStep.formula extDefs prev (.hyp ψ))
    cases findClauseFin cnf ψ <;> simp [NCFormula.zero, NCFormula.size] <;>
      exact Nat.le_trans (by decide) (Nat.mul_le_mul_left 6000 (Nat.one_le_pow 5 _ hpos))
  | .extFwd i => by
    dsimp only [efAxiomStepWitness, EFStep.formula]
    split_ifs with hi
    · let D := extDefs.getD i .falsum
      have hbi := size_boolIdemWitness_le (F := F) (cnfLen := cnf.length) D
      have hPD : (fregeFalsityPoly F D).size ≤ 6 * D.formSize := size_fregeFalsityPoly_le D
      have hD : 1 ≤ D.formSize := FregeFormula.formSize_pos D
      have hf : (FregeFormula.imp (.var ⟨n + i, by omega⟩) D).formSize = 2 + D.formSize := by
        simp only [FregeFormula.formSize]
      have hsz : (NCFormula.sub
          (NCFormula.neg (boolIdemWitness (cnfLen := cnf.length) F D))
          (NCFormula.mul
            (.var ⟨(n + m) + cnf.length + i, by dsimp [extWitnessLen]; omega⟩)
            (liftPure (cnfLen := cnf.length) (fregeFalsityPoly F D)))).size ≤
          (boolIdemWitness (cnfLen := cnf.length) F D).size +
            (fregeFalsityPoly F D).size + 6 := by
        simp only [NCFormula.sub, NCFormula.size, size_liftPure]
        omega
      have hpow : D.formSize ^ 5 + 6 * D.formSize + 6 ≤ (2 + D.formSize) ^ 5 := by
        have heq : (2 + D.formSize) ^ 5 =
            D.formSize ^ 5 + 10 * D.formSize ^ 4 + 40 * D.formSize ^ 3 +
              80 * D.formSize ^ 2 + 80 * D.formSize + 32 := by ring
        omega
      calc _ ≤ (boolIdemWitness (cnfLen := cnf.length) F D).size +
            (fregeFalsityPoly F D).size + 6 := hsz
        _ ≤ 5000 * D.formSize ^ 5 + 6 * D.formSize + 6 := by omega
        _ ≤ 6000 * (D.formSize ^ 5 + 6 * D.formSize + 6) := by omega
        _ ≤ 6000 * (2 + D.formSize) ^ 5 := Nat.mul_le_mul_left 6000 hpow
        _ = 6000 * (FregeFormula.imp (.var ⟨n + i, by omega⟩) D).formSize ^ 5 := by rw [hf]
    · have hpos := FregeFormula.formSize_pos (.falsum : FregeFormula (n + m))
      have h1 := Nat.one_le_pow 5 _ hpos
      simp [NCFormula.zero, NCFormula.size]
      omega
  | .extBwd i => by
    dsimp only [efAxiomStepWitness, EFStep.formula]
    split_ifs with hi
    · have hf : (FregeFormula.imp (extDefs.getD i .falsum) (.var ⟨n + i, by omega⟩)).formSize ≥ 3 := by
        have hposD := FregeFormula.formSize_pos (extDefs.getD i .falsum)
        simp only [FregeFormula.formSize] at *
        omega
      have hbi : (boolIdemWitness (cnfLen := cnf.length) F
          (.var ⟨n + i, by omega⟩ : FregeFormula (n + m))).size = 1 := rfl
      have hpx : (fregeFalsityPoly F (.var ⟨n + i, by omega⟩ : FregeFormula (n + m))).size ≤ 4 := by
        simp [fregeFalsityPoly, NCFormula.sub, NCFormula.size]
      have h3 : 243 ≤
          (FregeFormula.imp (extDefs.getD i .falsum) (.var ⟨n + i, by omega⟩)).formSize ^ 5 := by
        calc 243 = 3 ^ 5 := by decide
          _ ≤ _ := Nat.pow_le_pow_left hf 5
      simp only [NCFormula.size, size_liftPure]
      rw [hbi]
      omega
    · have hpos := FregeFormula.formSize_pos (.falsum : FregeFormula (n + m))
      have h1 := Nat.one_le_pow 5 _ hpos
      simp [NCFormula.zero, NCFormula.size]
      omega
  | .axK φ ψ => by
    dsimp only [efAxiomStepWitness, EFStep.formula]
    have hφ := FregeFormula.formSize_pos φ
    have hψ := FregeFormula.formSize_pos ψ
    have hbi := size_boolIdemWitness_le (F := F) (cnfLen := cnf.length) φ
    have hB : (fregeFalsityPoly F ψ).size ≤ 6 * ψ.formSize := size_fregeFalsityPoly_le ψ
    have hA : (fregeFalsityPoly F φ).size ≤ 6 * φ.formSize := size_fregeFalsityPoly_le φ
    have hcw := size_commWitness_le (cnfLen := cnf.length)
      (NCFormula.sub .one (fregeFalsityPoly F ψ)) (fregeFalsityPoly F φ)
    have hcw' : (commWitness (cnfLen := cnf.length)
        (NCFormula.sub .one (fregeFalsityPoly F ψ)) (fregeFalsityPoly F φ)).size ≤
        5832 * (φ.formSize ^ 2 * ψ.formSize ^ 2) := by
      have h1mb : (NCFormula.sub (.one : NCFormula F (n + m)) (fregeFalsityPoly F ψ)).size ≤
          9 * ψ.formSize := by
        simp [NCFormula.sub, NCFormula.one, NCFormula.size]; omega
      calc (commWitness _ _).size
          ≤ 2 * (NCFormula.sub (.one : NCFormula F (n + m)) (fregeFalsityPoly F ψ)).size ^ 2 *
              (fregeFalsityPoly F φ).size ^ 2 := hcw
        _ ≤ 2 * (9 * ψ.formSize) ^ 2 * (6 * φ.formSize) ^ 2 := by gcongr
        _ = 5832 * (φ.formSize ^ 2 * ψ.formSize ^ 2) := by ring
    have hgoal : (φ.imp (ψ.imp φ)).formSize = 2 + 2 * φ.formSize + ψ.formSize := by
      simp only [FregeFormula.formSize]; omega
    have hpow : φ.formSize ^ 5 + 30 * (φ.formSize ^ 2 * ψ.formSize ^ 2) +
        5 * φ.formSize + 5 * ψ.formSize + 1 ≤ (2 + 2 * φ.formSize + ψ.formSize) ^ 5 := by
      have h5 : (1 + φ.formSize + ψ.formSize) ^ 5 ≤ (2 + 2 * φ.formSize + ψ.formSize) ^ 5 :=
        Nat.pow_le_pow_left (by omega) 5
      have heq : (1 + φ.formSize + ψ.formSize) ^ 5 =
          (φ.formSize ^ 5 + 30 * (φ.formSize ^ 2 * ψ.formSize ^ 2) +
            5 * φ.formSize + 5 * ψ.formSize + 1) +
          (ψ.formSize ^ 5 + 5 * φ.formSize ^ 4 * ψ.formSize +
            10 * φ.formSize ^ 3 * ψ.formSize ^ 2 + 10 * φ.formSize ^ 2 * ψ.formSize ^ 3 +
            5 * φ.formSize * ψ.formSize ^ 4 + 5 * φ.formSize ^ 4 +
            20 * φ.formSize ^ 3 * ψ.formSize + 20 * φ.formSize * ψ.formSize ^ 3 +
            5 * ψ.formSize ^ 4 + 10 * φ.formSize ^ 3 + 30 * φ.formSize ^ 2 * ψ.formSize +
            30 * φ.formSize * ψ.formSize ^ 2 + 10 * ψ.formSize ^ 3 +
            10 * φ.formSize ^ 2 + 20 * φ.formSize * ψ.formSize + 10 * ψ.formSize ^ 2) := by ring
      omega
    simp only [NCFormula.size, size_liftPure, NCFormula.sub, NCFormula.one] at hcw' ⊢
    rw [hgoal]
    calc _ ≤ 5000 * φ.formSize ^ 5 + 5832 * (φ.formSize ^ 2 * ψ.formSize ^ 2) +
            12 * φ.formSize + 6 * ψ.formSize + 11 := by omega
      _ ≤ 6000 * (φ.formSize ^ 5 + 30 * (φ.formSize ^ 2 * ψ.formSize ^ 2) +
            5 * φ.formSize + 5 * ψ.formSize + 1) := by omega
      _ ≤ 6000 * (2 + 2 * φ.formSize + ψ.formSize) ^ 5 := Nat.mul_le_mul_left 6000 hpow
  | .axDN φ => by
    dsimp only [efAxiomStepWitness, EFStep.formula]
    have hbi := size_boolIdemWitness_le (F := F) (cnfLen := cnf.length) φ
    have hφ := FregeFormula.formSize_pos φ
    have hgoal : (φ.neg.neg.imp φ).formSize = 2 * φ.formSize + 5 := by
      simp only [FregeFormula.formSize, FregeFormula.neg]; omega
    simp only [NCFormula.size]
    rw [hgoal]
    have hpow : φ.formSize ^ 5 + 1 ≤ (2 * φ.formSize + 5) ^ 5 := by
      have : φ.formSize + 1 ≤ 2 * φ.formSize + 5 := by omega
      have h5 : (φ.formSize + 1) ^ 5 ≤ (2 * φ.formSize + 5) ^ 5 := Nat.pow_le_pow_left this 5
      have heq : (φ.formSize + 1) ^ 5 =
          (φ.formSize ^ 5 + 1) + (5 * φ.formSize ^ 4 + 10 * φ.formSize ^ 3 +
            10 * φ.formSize ^ 2 + 5 * φ.formSize) := by ring
      omega
    omega
  | .axS φ ψ χ => by
    dsimp only [efAxiomStepWitness, EFStep.formula]
    have hφ := FregeFormula.formSize_pos φ
    have hψ := FregeFormula.formSize_pos ψ
    have hχ := FregeFormula.formSize_pos χ
    let Uform := φ.imp (ψ.imp χ)
    let M := φ.formSize + ψ.formSize + χ.formSize
    have hSform : (EFStep.formula extDefs prev (.axS φ ψ χ)).formSize = 6 + 3 * φ.formSize +
        2 * ψ.formSize + 2 * χ.formSize := by
      simp only [EFStep.formula, FregeFormula.formSize]; omega
    have hM : 6 + 3 * φ.formSize + 2 * ψ.formSize + 2 * χ.formSize ≥ 2 * M + 3 := by
      dsimp [M]; omega
    have hUform : Uform.formSize = M + 2 := by
      dsimp [Uform, M]; simp only [FregeFormula.formSize]; omega
    have hbiU := size_boolIdemWitness_le (F := F) (cnfLen := cnf.length) Uform
    have hbiφ := size_boolIdemWitness_le (F := F) (cnfLen := cnf.length) φ
    have hA : (fregeFalsityPoly F φ).size ≤ 6 * φ.formSize := size_fregeFalsityPoly_le φ
    have hB : (fregeFalsityPoly F ψ).size ≤ 6 * ψ.formSize := size_fregeFalsityPoly_le ψ
    have hC : (fregeFalsityPoly F χ).size ≤ 6 * χ.formSize := size_fregeFalsityPoly_le χ
    have hU : (fregeFalsityPoly F Uform).size ≤ 6 * (M + 2) := by
      rw [← hUform]; exact size_fregeFalsityPoly_le Uform
    have hcw : (commWitness (cnfLen := cnf.length) (fregeFalsityPoly F ψ)
        (NCFormula.sub .one (fregeFalsityPoly F φ))).size ≤ 5832 * M ^ 4 := by
      have h0 := size_commWitness_le (cnfLen := cnf.length) (fregeFalsityPoly F ψ)
        (NCFormula.sub .one (fregeFalsityPoly F φ))
      have h1ma : (NCFormula.sub (.one : NCFormula F (n + m)) (fregeFalsityPoly F φ)).size ≤
          9 * φ.formSize := by
        simp [NCFormula.sub, NCFormula.one, NCFormula.size]; omega
      calc (commWitness _ _).size
          ≤ 2 * (fregeFalsityPoly F ψ).size ^ 2 *
              (NCFormula.sub (.one : NCFormula F (n + m)) (fregeFalsityPoly F φ)).size ^ 2 := h0
        _ ≤ 2 * (6 * M) ^ 2 * (9 * M) ^ 2 := by
            have hBm : (fregeFalsityPoly F ψ).size ≤ 6 * M := by dsimp [M]; omega
            have hAm : (NCFormula.sub (.one : NCFormula F (n + m))
                (fregeFalsityPoly F φ)).size ≤ 9 * M := by dsimp [M]; omega
            gcongr
        _ = 5832 * M ^ 4 := by ring
    simp only [NCFormula.size, size_liftPure, NCFormula.sub, NCFormula.one] at hcw ⊢
    have hM3 : 3 ≤ M := by dsimp [M]; omega
    have hSge : 2 * M + 3 ≤
        (EFStep.formula extDefs prev (.axS φ ψ χ)).formSize := by
      dsimp only [EFStep.formula] at hSform ⊢; omega
    have hpow : (2 * M + 3) ^ 5 ≤
        (EFStep.formula extDefs prev (.axS φ ψ χ)).formSize ^ 5 :=
      Nat.pow_le_pow_left hSge 5
    have hmain : 5000 * (M + 2) ^ 5 + 5000 * M ^ 5 + 5832 * M ^ 4 + 32 * M + 45 ≤
        6000 * (2 * M + 3) ^ 5 := by
      have heq1 : (M + 2) ^ 5 = M ^ 5 + 10 * M ^ 4 + 40 * M ^ 3 + 80 * M ^ 2 + 80 * M + 32 := by ring
      have heq2 : (2 * M + 3) ^ 5 =
          32 * M ^ 5 + 240 * M ^ 4 + 720 * M ^ 3 + 1080 * M ^ 2 + 810 * M + 243 := by ring
      rw [heq1, heq2]
      omega
    have hφM : φ.formSize ^ 5 ≤ M ^ 5 := Nat.pow_le_pow_left (by dsimp [M]; omega) 5
    dsimp only [Uform] at hbiU hU hUform ⊢
    calc _ ≤ 5000 * (φ.imp (ψ.imp χ)).formSize ^ 5 + 5000 * φ.formSize ^ 5 + 5832 * M ^ 4 +
            12 * φ.formSize + 12 * ψ.formSize + 12 * χ.formSize + 6 * (M + 2) + 27 := by
          omega
      _ ≤ 5000 * (M + 2) ^ 5 + 5000 * M ^ 5 + 5832 * M ^ 4 + 32 * M + 45 := by
          rw [hUform]; omega
      _ ≤ 6000 * (2 * M + 3) ^ 5 := hmain
      _ ≤ 6000 * (EFStep.formula extDefs prev (.axS φ ψ χ)).formSize ^ 5 := by
          exact Nat.mul_le_mul_left 6000 hpow
  | .mp i j => by
    have hpos := FregeFormula.formSize_pos (EFStep.formula extDefs prev (.mp i j))
    have h1 := Nat.one_le_pow 5 _ hpos
    simp [efAxiomStepWitness, NCFormula.zero, NCFormula.size]
    omega

/-- Correctness of `efAxiomStepWitness`: for every non-`mp` valid `EFStep`, null-witnesses
`fregeFalsityPoly F (s.formula extDefs prev)`. -/
theorem isNullWitness_efAxiomStepWitness {F : Type*} [Field F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) (prev : List (FregeFormula (n + m)))
    (s : EFStep n m) (hs : s.isValid (cnf.map clauseToFrege) extDefs prev = true)
    (hnonmp : ∀ i j, s ≠ .mp i j) :
    IsNullWitness cnf extDefs (efAxiomStepWitness F cnf extDefs s)
      (fregeFalsityPoly F (s.formula extDefs prev)) := by
  cases s with
  | hyp ψ =>
    have hmem : ψ ∈ cnf.map clauseToFrege := of_decide_eq_true hs
    obtain ⟨j, hj1, hj2⟩ := findClauseFin_spec cnf hmem
    dsimp only [efAxiomStepWitness, EFStep.formula]
    rw [hj1]
    refine isNullWitness_congr (isNullWitness_hyp cnf extDefs j) ?_
    rw [← hj2, evalFormal_fregeFalsityPoly_lift, evalFormal_mapVars_eq_rename,
      evalFormal_mapVars_eq_rename, evalFormal_fregeFalsityPoly_clauseToFrege]
  | extFwd i =>
    simp only [EFStep.isValid, Bool.and_eq_true] at hs
    have hi : i < m := of_decide_eq_true hs.1
    dsimp only [efAxiomStepWitness, EFStep.formula]
    simp only [hi, ↓reduceDIte]
    have hbi := isNullWitness_boolIdemWitness (F := F) cnf extDefs (extDefs.getD i .falsum)
    have hwl := isNullWitness_sub (isNullWitness_neg hbi)
      (isNullWitness_mulRight (isNullWitness_ext cnf extDefs ⟨i, hi⟩)
        (fregeFalsityPoly F (extDefs.getD i .falsum)))
    refine isNullWitness_congr hwl ?_
    simp only [extDefAxiomPoly, fregeFalsityPoly, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  | extBwd i =>
    simp only [EFStep.isValid, Bool.and_eq_true] at hs
    have hi : i < m := of_decide_eq_true hs.1
    dsimp only [efAxiomStepWitness, EFStep.formula]
    simp only [hi, ↓reduceDIte]
    let X : FregeFormula (n + m) := .var ⟨n + i, by omega⟩
    have hbi := isNullWitness_boolIdemWitness (F := F) cnf extDefs X
    have hwr := isNullWitness_add (isNullWitness_neg hbi)
      (isNullWitness_mulRight (isNullWitness_ext cnf extDefs ⟨i, hi⟩) (fregeFalsityPoly F X))
    refine isNullWitness_congr hwr ?_
    simp only [extDefAxiomPoly, fregeFalsityPoly, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _, X]
    noncomm_ring
  | axK φ ψ =>
    dsimp only [efAxiomStepWitness, EFStep.formula]
    have hbi := isNullWitness_boolIdemWitness (F := F) cnf extDefs φ
    have hcw := isNullWitness_commWitness (F := F) cnf extDefs
      (NCFormula.sub .one (fregeFalsityPoly F ψ)) (fregeFalsityPoly F φ)
    have h1 := isNullWitness_mulRight (isNullWitness_neg hbi) (NCFormula.sub .one (fregeFalsityPoly F ψ))
    have h2 := isNullWitness_mulLeft (NCFormula.sub .one (fregeFalsityPoly F φ)) hcw
    refine isNullWitness_congr (isNullWitness_add h1 h2) ?_
    simp only [fregeFalsityPoly, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  | axDN φ =>
    dsimp only [efAxiomStepWitness, EFStep.formula]
    have hbi := isNullWitness_boolIdemWitness (F := F) cnf extDefs φ
    refine isNullWitness_congr (isNullWitness_neg hbi) ?_
    simp only [fregeFalsityPoly, FregeFormula.neg, NCFormula.sub, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  | axS φ ψ χ =>
    dsimp only [efAxiomStepWitness, EFStep.formula]
    have hU := isNullWitness_boolIdemWitness (F := F) cnf extDefs (φ.imp (ψ.imp χ))
    have hA := isNullWitness_boolIdemWitness (F := F) cnf extDefs φ
    have hcw := isNullWitness_commWitness (F := F) cnf extDefs (fregeFalsityPoly F ψ)
      (NCFormula.sub .one (fregeFalsityPoly F φ))
    have htA := isNullWitness_mulRight (isNullWitness_neg hA)
      (NCFormula.mul (fregeFalsityPoly F ψ) (fregeFalsityPoly F χ))
    have htC := isNullWitness_mulLeft (NCFormula.sub .one (fregeFalsityPoly F φ))
      (isNullWitness_mulRight hcw (fregeFalsityPoly F χ))
    have hwR := isNullWitness_mulLeft (NCFormula.sub .one (fregeFalsityPoly F (φ.imp (ψ.imp χ))))
      (isNullWitness_sub htA htC)
    refine isNullWitness_congr (isNullWitness_add (isNullWitness_neg hU) hwR) ?_
    simp only [fregeFalsityPoly, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  | mp i j => exact False.elim (hnonmp i j rfl)

/-- Single telescoping step incrementing the prefix product witness `C` from `prev` to
`prev ++ [s.formula extDefs prev]`. -/
def efStepTelescope (F : Type*) [Zero F] [One F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m)))
    (prev : List (FregeFormula (n + m))) (C : NCFormula F (extWitnessLen n m cnf.length))
    (s : EFStep n m) : NCFormula F (extWitnessLen n m cnf.length) :=
  let Δ :=
    match s with
    | .mp i j =>
      let Pψ := fregeFalsityPoly F (s.formula extDefs prev)
      NCFormula.add (absorbFactorWitness F prev j)
        (NCFormula.mul (absorbFactorWitness F prev i) (liftPure Pψ))
    | _ =>
      NCFormula.mul (liftPure (efPrefixProd F prev)) (efAxiomStepWitness F cnf extDefs s)
  NCFormula.add C Δ

private lemma size_efStepTelescope_le {F : Type*} [Zero F] [One F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m)))
    (prev : List (FregeFormula (n + m))) (C : NCFormula F (extWitnessLen n m cnf.length))
    (s : EFStep n m) (hs : s.isValid (cnf.map clauseToFrege) extDefs prev = true)
    (B : Nat) (hPrev : fregeListFormSize prev ≤ B)
    (hStep : (s.formula extDefs prev).formSize ≤ B) (hBpos : 1 ≤ B) :
    (efStepTelescope F cnf extDefs prev C s).size ≤ C.size + 25000 * (10 * B + 2) ^ 5 := by
  let S := 10 * B + 2
  have hS12 : 12 ≤ S := by dsimp [S]; omega
  have hS5 : 1 ≤ S ^ 5 := Nat.one_le_pow 5 S (by omega)
  have hSpos : B ≤ S := by dsimp [S]; omega
  have hP : (efPrefixProd F prev).size ≤ S := by
    have := size_efPrefixProd_le (F := F) prev
    dsimp [S]; omega
  have hAx := size_efAxiomStepWitness_le (F := F) cnf extDefs prev s
  have hpow : (s.formula extDefs prev).formSize ^ 5 ≤ S ^ 5 :=
    Nat.pow_le_pow_left (Nat.le_trans hStep hSpos) 5
  have hPS5 : S ≤ S ^ 5 := Nat.le_self_pow (by decide) S
  dsimp only [efStepTelescope]
  cases s with
  | mp i j =>
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hi : i < prev.length := hs.1.1
    have hj : j < prev.length := hs.1.2
    have hPrevS : 10 * fregeListFormSize prev + 2 ≤ S := by dsimp [S]; omega
    have hai := Nat.le_trans (size_absorbFactorWitness_le (F := F) (cnfLen := cnf.length) prev i hi)
      (Nat.mul_le_mul_left 6000 (Nat.pow_le_pow_left hPrevS 5))
    have haj := Nat.le_trans (size_absorbFactorWitness_le (F := F) (cnfLen := cnf.length) prev j hj)
      (Nat.mul_le_mul_left 6000 (Nat.pow_le_pow_left hPrevS 5))
    have hψ : (fregeFalsityPoly F (EFStep.formula extDefs prev (.mp i j))).size ≤ 6 * B := by
      have := size_fregeFalsityPoly_le (R := F) (EFStep.formula extDefs prev (.mp i j))
      omega
    simp only [NCFormula.size, size_liftPure]
    have hBS5 : 6 * B ≤ S ^ 5 := by
      have : 6 * B ≤ 6 * S := by omega
      have hS1_5 : 6 * S ≤ S ^ 5 := by
        calc 6 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
          _ = S ^ 2 := by ring
          _ ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    change _ ≤ C.size + 25000 * S ^ 5
    omega
  | hyp _ | extFwd _ | extBwd _ | axK _ _ | axS _ _ _ | axDN _ =>
    simp only [NCFormula.size, size_liftPure]
    change _ ≤ C.size + 25000 * S ^ 5
    omega

private theorem isNullWitness_efStepTelescope {F : Type*} [Field F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m)))
    (prev : List (FregeFormula (n + m))) (C : NCFormula F (extWitnessLen n m cnf.length))
    (hC : IsNullWitness cnf extDefs C (.sub .one (efPrefixProd F prev)))
    (s : EFStep n m) (hs : s.isValid (cnf.map clauseToFrege) extDefs prev = true) :
    IsNullWitness cnf extDefs (efStepTelescope F cnf extDefs prev C s)
      (.sub .one (efPrefixProd F (prev ++ [s.formula extDefs prev]))) := by
  have hT_next : (efPrefixProd F (prev ++ [s.formula extDefs prev])).evalFormal =
      (efPrefixProd F prev).evalFormal *
        (1 - (fregeFalsityPoly F (s.formula extDefs prev)).evalFormal) := by
    dsimp only [efPrefixProd]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [NCFormula.evalFormal, NCFormula.sub, NCFormula.one,
      show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
    noncomm_ring
  dsimp only [efStepTelescope]
  have hΔ : IsNullWitness cnf extDefs
      (match s with
      | .mp i j =>
        let Pψ := fregeFalsityPoly F (s.formula extDefs prev)
        NCFormula.add (absorbFactorWitness F prev j)
          (NCFormula.mul (absorbFactorWitness F prev i) (liftPure Pψ))
      | _ =>
        NCFormula.mul (liftPure (efPrefixProd F prev)) (efAxiomStepWitness F cnf extDefs s))
      (.mul (efPrefixProd F prev) (fregeFalsityPoly F (s.formula extDefs prev))) := by
    cases s with
    | mp i j =>
      simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hi : i < prev.length := hs.1.1
      have hj : j < prev.length := hs.1.2
      have hai := isNullWitness_absorbFactorWitness (F := F) cnf extDefs prev i hi
      have haj := isNullWitness_absorbFactorWitness (F := F) cnf extDefs prev j hj
      cases hgetj : prev.getD j .falsum with
      | var _ => rw [hgetj] at hs; simp at hs
      | falsum => rw [hgetj] at hs; simp at hs
      | imp φ ψ =>
        rw [hgetj] at hs haj
        have hgeti : prev.getD i .falsum = φ := of_decide_eq_true hs.2
        rw [hgeti] at hai
        have hform : (EFStep.mp i j).formula extDefs prev = ψ := by
          dsimp only [EFStep.formula]
          rw [hgetj]
        rw [hform]
        refine isNullWitness_congr (isNullWitness_add haj
          (isNullWitness_mulRight hai (fregeFalsityPoly F ψ))) ?_
        simp only [fregeFalsityPoly, NCFormula.sub, NCFormula.evalFormal,
          show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _]
        noncomm_ring
    | hyp ψ =>
      exact isNullWitness_mulLeft _
        (isNullWitness_efAxiomStepWitness cnf extDefs prev (.hyp ψ) hs (fun _ _ h => by cases h))
    | extFwd i =>
      exact isNullWitness_mulLeft _
        (isNullWitness_efAxiomStepWitness cnf extDefs prev (.extFwd i) hs (fun _ _ h => by cases h))
    | extBwd i =>
      exact isNullWitness_mulLeft _
        (isNullWitness_efAxiomStepWitness cnf extDefs prev (.extBwd i) hs (fun _ _ h => by cases h))
    | axK φ ψ =>
      exact isNullWitness_mulLeft _
        (isNullWitness_efAxiomStepWitness cnf extDefs prev (.axK φ ψ) hs (fun _ _ h => by cases h))
    | axS φ ψ χ =>
      exact isNullWitness_mulLeft _
        (isNullWitness_efAxiomStepWitness cnf extDefs prev (.axS φ ψ χ) hs
          (fun _ _ h => by cases h))
    | axDN φ =>
      exact isNullWitness_mulLeft _
        (isNullWitness_efAxiomStepWitness cnf extDefs prev (.axDN φ) hs (fun _ _ h => by cases h))
  refine isNullWitness_congr (isNullWitness_add hC hΔ) ?_
  simp only [NCFormula.evalFormal, NCFormula.sub, NCFormula.one,
    show (ncC (1 : F) : NCPoly F (n + m)) = 1 from map_one _, hT_next]
  noncomm_ring

/-- Sequential telescoping loop producing a null-witness for `1 - efPrefixProd F (efRun ...)`. -/
def efRunTelescope (F : Type*) [Zero F] [One F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) :
    List (FregeFormula (n + m)) → NCFormula F (extWitnessLen n m cnf.length) →
      List (EFStep n m) → NCFormula F (extWitnessLen n m cnf.length)
  | _, C, [] => C
  | prev, C, s :: ss =>
    let C' := efStepTelescope F cnf extDefs prev C s
    efRunTelescope F cnf extDefs (prev ++ [s.formula extDefs prev]) C' ss

private lemma efRun_mono_prefix {n m : Nat} (extDefs : List (FregeFormula (n + m))) :
    ∀ (ss : List (EFStep n m)) (prev : List (FregeFormula (n + m))),
      ∃ suf, efRun extDefs prev ss = prev ++ suf
  | [], prev => ⟨[], by simp [efRun]⟩
  | s :: ss, prev => by
    obtain ⟨suf, hsuf⟩ := efRun_mono_prefix extDefs ss (prev ++ [s.formula extDefs prev])
    refine ⟨[s.formula extDefs prev] ++ suf, ?_⟩
    simpa [efRun, List.append_assoc] using hsuf

private lemma efRunTelescope_spec {F : Type*} [Field F] {n m : Nat}
    (cnf : CNF n) (extDefs : List (FregeFormula (n + m))) :
    ∀ (ss : List (EFStep n m)) (prev : List (FregeFormula (n + m)))
      (C : NCFormula F (extWitnessLen n m cnf.length)),
      IsNullWitness cnf extDefs C (.sub .one (efPrefixProd F prev)) →
      efStepsValid (cnf.map clauseToFrege) extDefs prev ss = true →
      ∀ (B : Nat), fregeListFormSize (efRun extDefs prev ss) ≤ B → 1 ≤ B →
        IsNullWitness cnf extDefs (efRunTelescope F cnf extDefs prev C ss)
          (.sub .one (efPrefixProd F (efRun extDefs prev ss))) ∧
        (efRunTelescope F cnf extDefs prev C ss).size ≤
          C.size + ss.length * (25000 * (10 * B + 2) ^ 5)
  | [], prev, C, hC, _, B, _, _ => by
    simp [efRunTelescope, efRun, hC]
  | s :: ss, prev, C, hC, hv, B, hB, hBpos => by
    simp only [efStepsValid, Bool.and_eq_true] at hv
    simp only [efRun] at hB
    obtain ⟨suf, hsuf⟩ := efRun_mono_prefix extDefs ss (prev ++ [s.formula extDefs prev])
    have hrun_prev : fregeListFormSize (prev ++ [s.formula extDefs prev]) ≤ B := by
      rw [hsuf] at hB
      dsimp only [fregeListFormSize] at hB ⊢
      rw [List.foldl_append, fregeListFormSize_foldl_add suf] at hB
      omega
    have hprev_le : fregeListFormSize prev ≤ B := by
      dsimp only [fregeListFormSize] at hrun_prev ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hrun_prev
      omega
    have hstep_le : (s.formula extDefs prev).formSize ≤ B := by
      dsimp only [fregeListFormSize] at hrun_prev
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hrun_prev
      omega
    have hC' := isNullWitness_efStepTelescope cnf extDefs prev C hC s hv.1
    have hC'_sz := size_efStepTelescope_le (F := F) cnf extDefs prev C s hv.1 B hprev_le hstep_le hBpos
    have ih := efRunTelescope_spec cnf extDefs ss (prev ++ [s.formula extDefs prev])
      (efStepTelescope F cnf extDefs prev C s) hC' hv.2 B hB hBpos
    refine ⟨ih.1, ?_⟩
    simp only [efRunTelescope, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Constructive polynomial-size compilation from any Extended Frege refutation `π : EFProof cnf`
into an `NCFormulaExtIPSProof F cnf` over any field `F`. -/
def compileEFDerivToNCExtIPS (F : Type*) [Field F] {n : Nat} {cnf : CNF n} (π : EFProof cnf) :
    NCFormulaExtIPSProof F cnf where
  extCount := π.extCount
  extDefs := π.extDefs
  extLen := π.extLen
  extValid := π.extValid
  commPairs := allCommPairs (n + π.extCount)
  cert :=
    let Cfin := efRunTelescope F cnf π.extDefs [] .zero π.steps
    let Wbot := absorbFactorWitness F (efRun π.extDefs [] π.steps) (π.steps.length - 1)
    NCFormula.add Cfin Wbot
  zero_eq := by
    have hC0 : IsNullWitness (F := F) cnf π.extDefs .zero (.sub .one (efPrefixProd F [])) := by
      refine isNullWitness_congr (isNullWitness_zero cnf π.extDefs) ?_
      simp [NCFormula.zero, efPrefixProd, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
        show (ncC (0 : F) : NCPoly F (n + π.extCount)) = 0 from map_zero _,
        show (ncC (1 : F) : NCPoly F (n + π.extCount)) = 1 from map_one _]
    have hB : 1 ≤ fregeListFormSize (efRun π.extDefs [] π.steps) + 1 := by omega
    have hT := (efRunTelescope_spec (F := F) cnf π.extDefs π.steps [] .zero hC0 π.valid
      (fregeListFormSize (efRun π.extDefs [] π.steps) + 1) (by omega) hB).1
    have hlen : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
      have := List.length_pos_of_ne_nil π.nonempty
      rw [efRun_length, List.length_nil, Nat.zero_add]
      omega
    have hBot := isNullWitness_absorbFactorWitness (F := F) cnf π.extDefs
      (efRun π.extDefs [] π.steps) (π.steps.length - 1) hlen
    exact (isNullWitness_add hT hBot).1
  one_eq := by
    have hC0 : IsNullWitness (F := F) cnf π.extDefs .zero (.sub .one (efPrefixProd F [])) := by
      refine isNullWitness_congr (isNullWitness_zero cnf π.extDefs) ?_
      simp [NCFormula.zero, efPrefixProd, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
        show (ncC (0 : F) : NCPoly F (n + π.extCount)) = 0 from map_zero _,
        show (ncC (1 : F) : NCPoly F (n + π.extCount)) = 1 from map_one _]
    have hB : 1 ≤ fregeListFormSize (efRun π.extDefs [] π.steps) + 1 := by omega
    have hT := (efRunTelescope_spec (F := F) cnf π.extDefs π.steps [] .zero hC0 π.valid
      (fregeListFormSize (efRun π.extDefs [] π.steps) + 1) (by omega) hB).1
    have hlen : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
      have := List.length_pos_of_ne_nil π.nonempty
      rw [efRun_length, List.length_nil, Nat.zero_add]
      omega
    have hBot := isNullWitness_absorbFactorWitness (F := F) cnf π.extDefs
      (efRun π.extDefs [] π.steps) (π.steps.length - 1) hlen
    rw [π.last_eq] at hBot
    have h1 := (isNullWitness_add hT hBot).2
    rw [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, h1]
    simp only [fregeFalsityPoly, liftFormula, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
      show (ncC (1 : F) : NCPoly F (n + π.extCount)) = 1 from map_one _]
    noncomm_ring

private lemma sum_formSize_eq_fregeListFormSize {N : Nat} :
    ∀ fs : List (FregeFormula N), (fs.map FregeFormula.formSize).sum = fregeListFormSize fs
  | [] => by simp [fregeListFormSize]
  | φ :: fs => by
    have ih := sum_formSize_eq_fregeListFormSize fs
    have hfl := fregeListFormSize_cons φ fs
    simp [hfl, ih]

private lemma length_le_fregeListFormSize {N : Nat} :
    ∀ fs : List (FregeFormula N), fs.length ≤ fregeListFormSize fs
  | [] => by simp [fregeListFormSize]
  | φ :: fs => by
    have ih := length_le_fregeListFormSize fs
    have hpos := FregeFormula.formSize_pos φ
    have hfl := fregeListFormSize_cons φ fs
    simp only [List.length_cons, hfl]
    omega

private lemma compileEFDerivToNCExtIPS_size_bound (F : Type*) [Field F] {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) :
    (compileEFDerivToNCExtIPS F π).size ≤
      8000000000 * (EFDeriv.symbolSize π + cnfSize cnf + n + 2) ^ 6 := by
  let Z := EFDeriv.symbolSize π + cnfSize cnf + n + 2
  have hZ2 : 2 ≤ Z := by dsimp [Z]; omega
  let B := fregeListFormSize (efRun π.extDefs [] π.steps) + 1
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hBZ : B ≤ Z := by
    have hsym : EFDeriv.symbolSize π =
        fregeListFormSize π.extDefs + fregeListFormSize (efRun π.extDefs [] π.steps) := rfl
    dsimp [B, Z]; rw [hsym]; omega
  have hsteps_le : π.steps.length ≤ Z := by
    have h1 := length_le_fregeListFormSize (efRun π.extDefs [] π.steps)
    rw [efRun_length, List.length_nil, Nat.zero_add] at h1
    have hsym : EFDeriv.symbolSize π =
        fregeListFormSize π.extDefs + fregeListFormSize (efRun π.extDefs [] π.steps) := rfl
    dsimp [Z]; rw [hsym]; omega
  have hext_le : π.extCount ≤ Z := by
    have h1 := length_le_fregeListFormSize π.extDefs
    rw [π.extLen] at h1
    have hsym : EFDeriv.symbolSize π =
        fregeListFormSize π.extDefs + fregeListFormSize (efRun π.extDefs [] π.steps) := rfl
    dsimp [Z]; rw [hsym]; omega
  have hC0 : IsNullWitness (F := F) cnf π.extDefs .zero (.sub .one (efPrefixProd F [])) := by
    refine isNullWitness_congr (isNullWitness_zero cnf π.extDefs) ?_
    simp [NCFormula.zero, efPrefixProd, NCFormula.sub, NCFormula.one, NCFormula.evalFormal,
      show (ncC (0 : F) : NCPoly F (n + π.extCount)) = 0 from map_zero _,
      show (ncC (1 : F) : NCPoly F (n + π.extCount)) = 1 from map_one _]
  have hTsz := (efRunTelescope_spec (F := F) cnf π.extDefs π.steps [] .zero hC0 π.valid B
    (by dsimp [B]; omega) hB1).2
  have hlen : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
    have := List.length_pos_of_ne_nil π.nonempty
    rw [efRun_length, List.length_nil, Nat.zero_add]; omega
  have hBotsz := size_absorbFactorWitness_le (F := F) (cnfLen := cnf.length)
    (efRun π.extDefs [] π.steps) (π.steps.length - 1) hlen
  have h10B : 10 * B + 2 ≤ 12 * Z := by omega
  have h10P : 10 * fregeListFormSize (efRun π.extDefs [] π.steps) + 2 ≤ 12 * Z := by
    dsimp [B] at h10B; omega
  have h10B5 : (10 * B + 2) ^ 5 ≤ 12 ^ 5 * Z ^ 5 := by
    calc (10 * B + 2) ^ 5 ≤ (12 * Z) ^ 5 := Nat.pow_le_pow_left h10B 5
      _ = 12 ^ 5 * Z ^ 5 := Nat.mul_pow 12 Z 5
  have h10P5 : (10 * fregeListFormSize (efRun π.extDefs [] π.steps) + 2) ^ 5 ≤ 12 ^ 5 * Z ^ 5 := by
    calc (10 * fregeListFormSize (efRun π.extDefs [] π.steps) + 2) ^ 5
        ≤ (12 * Z) ^ 5 := Nat.pow_le_pow_left h10P 5
      _ = 12 ^ 5 * Z ^ 5 := Nat.mul_pow 12 Z 5
  have hcomm : (allCommPairs (n + π.extCount)).length ≤ Z ^ 2 := by
    rw [length_allCommPairs]
    have hnp : n + π.extCount ≤ Z := by
      have h1 := length_le_fregeListFormSize π.extDefs
      rw [π.extLen] at h1
      dsimp only [Z, EFDeriv.symbolSize]
      omega
    calc (n + π.extCount) * (n + π.extCount) = (n + π.extCount) ^ 2 := by ring
      _ ≤ Z ^ 2 := Nat.pow_le_pow_left hnp 2
  have hZ1_6 : 1 ≤ Z ^ 6 := Nat.one_le_pow 6 Z (by omega)
  have hZ5_6 : Z ^ 5 ≤ Z ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hZ2_6 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hZ1_6' : Z ≤ Z ^ 6 := Nat.le_self_pow (by decide) Z
  have hSsteps : π.steps.length * (25000 * (10 * B + 2) ^ 5) ≤
      25000 * 12 ^ 5 * Z ^ 6 := by
    calc π.steps.length * (25000 * (10 * B + 2) ^ 5)
        ≤ Z * (25000 * (12 ^ 5 * Z ^ 5)) := Nat.mul_le_mul hsteps_le (Nat.mul_le_mul_left _ h10B5)
      _ = 25000 * 12 ^ 5 * Z ^ 6 := by ring
  dsimp only [NCFormulaExtIPSProof.size, compileEFDerivToNCExtIPS]
  rw [sum_formSize_eq_fregeListFormSize]
  have hzero : (NCFormula.zero : NCFormula F (extWitnessLen n π.extCount cnf.length)).size = 1 :=
    rfl
  simp only [NCFormula.size] at hTsz ⊢
  rw [hzero] at hTsz
  have hextDefsZ : fregeListFormSize π.extDefs ≤ Z := by
    have hsym : EFDeriv.symbolSize π =
        fregeListFormSize π.extDefs + fregeListFormSize (efRun π.extDefs [] π.steps) := rfl
    dsimp [Z]; rw [hsym]; omega
  calc fregeListFormSize π.extDefs +
          ((efRunTelescope F cnf π.extDefs [] .zero π.steps).size +
            (absorbFactorWitness F (efRun π.extDefs [] π.steps) (π.steps.length - 1)).size + 1) +
          (allCommPairs (n + π.extCount)).length
      ≤ Z + ((1 + 25000 * 12 ^ 5 * Z ^ 6) + 6000 * (12 ^ 5 * Z ^ 5) + 1) + Z ^ 2 := by
        omega
    _ ≤ Z ^ 6 + (Z ^ 6 + 25000 * 12 ^ 5 * Z ^ 6 + 6000 * 12 ^ 5 * Z ^ 6 + Z ^ 6) + Z ^ 6 := by
        omega
    _ ≤ 8000000000 * Z ^ 6 := by norm_num; omega

/-! ## Section 6: Zero-Extension Projection and Forward `p`-Simulations -/

/-- Project an extension-free (`extCount = 0`) `NCFormulaExtIPSProof` to a pure
`NCFormulaIPSProof`. -/
def ncFormulaExtIPSZeroExtToIPS {F : Type*} [Field F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof F cnf) (hext : π.extCount = 0) : NCFormulaIPSProof F cnf where
  commPairs := π.commPairs.map fun p => (Fin.cast (by rw [hext, Nat.add_zero]) p.1,
    Fin.cast (by rw [hext, Nat.add_zero]) p.2)
  cert := π.cert.mapVars fun idx =>
    ⟨idx.val, by rw [List.length_map]; have := idx.isLt; omega⟩
  zero_eq := by
    rw [substFormula_mapVars]
    let ρ : Fin (n + π.extCount) → Fin n := Fin.cast (by rw [hext, Nat.add_zero])
    have hs :
        substFormula (fun i => ncIPSZeroSubst F n cnf.length
            (π.commPairs.map fun p => (ρ p.1, ρ p.2)).length
            ⟨i.val, by rw [List.length_map]; have := i.isLt; omega⟩) π.cert =
          (substFormula (ncExtIPSZeroSubst F (n + π.extCount) cnf.length π.extCount
            π.commPairs.length) π.cert).mapVars ρ := by
      rw [mapVars_substFormula]
      refine congrArg (fun σ => substFormula σ π.cert) (funext fun idx => ?_)
      unfold ncIPSZeroSubst ncExtIPSZeroSubst
      dsimp
      split_ifs with h1 h1' h1''
      · rfl
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · rfl
    rw [hs, evalFormal_mapVars_eq_rename, π.zero_eq, map_zero]
  one_eq := by
    rw [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, substFormula_mapVars]
    let ρ : Fin (n + π.extCount) → Fin n := Fin.cast (by rw [hext, Nat.add_zero])
    have hmap_cast : ∀ G : NCFormula F n,
        (G.mapVars (Fin.castAdd π.extCount)).mapVars ρ = G := by
      intro G
      induction G with
      | const _ => rfl
      | var v =>
        exact congrArg NCFormula.var (Fin.ext (by simp [ρ]))
      | add a b iha ihb => exact congrArg₂ NCFormula.add iha ihb
      | neg a ih => exact congrArg NCFormula.neg ih
      | mul a b iha ihb => exact congrArg₂ NCFormula.mul iha ihb
    have hs :
        substFormula (fun i => ncIPSAxiomSubst F cnf
            (π.commPairs.map fun p => (ρ p.1, ρ p.2))
            ⟨i.val, by rw [List.length_map]; have := i.isLt; omega⟩) π.cert =
          (substFormula (ncExtIPSAxiomSubst F cnf π.extDefs π.commPairs) π.cert).mapVars ρ := by
      rw [mapVars_substFormula]
      refine congrArg (fun σ => substFormula σ π.cert) (funext fun idx => ?_)
      unfold ncIPSAxiomSubst ncExtIPSAxiomSubst
      dsimp
      split_ifs with h1 h2 h3 h1' h2' h3' h4'
      · rfl
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · have hcl : cnf[idx.val - n]'(by omega) = cnf[idx.val - (n + π.extCount)]'(by omega) := by
          have hcongr : ∀ {i j : Nat} (hi : i < cnf.length) (hj : j < cnf.length),
              i = j → cnf[i]'hi = cnf[j]'hj := by
            intro i j hi hj hij; subst hij; rfl
          exact hcongr _ _ (by omega)
        rw [hcl]
        exact (hmap_cast (clauseZeroPoly F cnf[idx.val - (n + π.extCount)])).symm
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · simp [boolAxiomPoly, NCFormula.mapVars, NCFormula.sub, ρ, Fin.cast, hext]
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · simp [commAxiomPoly, NCFormula.mapVars, NCFormula.sub, List.getElem_map, ρ, Fin.cast, hext]
    rw [hs, evalFormal_mapVars_eq_rename]
    have hone := π.one_eq
    rw [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, sub_eq_zero] at hone
    rw [hone, map_one, sub_self]

private lemma size_ncFormulaExtIPSZeroExtToIPS_le {F : Type*} [Field F] {n : Nat} {cnf : CNF n}
    (π : NCFormulaExtIPSProof F cnf) (hext : π.extCount = 0) :
    (ncFormulaExtIPSZeroExtToIPS π hext).size ≤ π.size := by
  dsimp only [NCFormulaIPSProof.size, NCFormulaExtIPSProof.size, ncFormulaExtIPSZeroExtToIPS]
  have hmap : ∀ {k₁ k₂ : Nat} (G : NCFormula F k₁) (f : Fin k₁ → Fin k₂),
      (G.mapVars f).size = G.size := by
    intro k₁ k₂ G f
    induction G <;> simp [NCFormula.mapVars, NCFormula.size, *]
  rw [hmap, List.length_map]
  omega

/-- **`NCFormula-ExtIPS_F` `p`-simulates Extended Frege (`EF`, symbol size):** for every field
`F`, `ncFormulaExtIPSSystem F` polynomially simulates `PNP.ExtendedResEquivEF.efSymbolSystem`. -/
theorem ncFormulaExtIPS_p_simulates_ef (F : Type) [Field F] :
    PSimulates (ncFormulaExtIPSSystem F) PNP.ExtendedResAndPR.efSymbolSystem := by
  refine ⟨8000000000, 6, fun {n cnf} π => ⟨compileEFDerivToNCExtIPS F π, ?_⟩⟩
  simpa [ncFormulaExtIPSSystem, PNP.ExtendedResAndPR.efSymbolSystem, EFProof.symbolSize] using
    compileEFDerivToNCExtIPS_size_bound F π

private lemma fregeFormSize_eq_formSize {N : Nat} :
    ∀ φ : FregeFormula N, PNP.IdealProofSystem.fregeFormSize φ = φ.formSize
  | .var _ | .falsum => rfl
  | .imp φ ψ => by
    simp only [PNP.IdealProofSystem.fregeFormSize, FregeFormula.formSize,
      fregeFormSize_eq_formSize φ, fregeFormSize_eq_formSize ψ]

private lemma idealEFSize_eq {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
    (π : EFDeriv hyps goal) :
    EFDeriv.symbolSize π ≤ PNP.IdealProofSystem.efDerivSymbolSize π := by
  dsimp only [EFDeriv.symbolSize, PNP.IdealProofSystem.efDerivSymbolSize]
  have h1 : (π.extDefs.map PNP.IdealProofSystem.fregeFormSize).sum =
      fregeListFormSize π.extDefs := by
    rw [← sum_formSize_eq_fregeListFormSize]
    congr 1; apply List.map_congr_left; intro φ _; exact fregeFormSize_eq_formSize φ
  have h2 : ((efRun π.extDefs [] π.steps).map PNP.IdealProofSystem.fregeFormSize).sum =
      fregeListFormSize (efRun π.extDefs [] π.steps) := by
    rw [← sum_formSize_eq_fregeListFormSize]
    congr 1; apply List.map_congr_left; intro φ _; exact fregeFormSize_eq_formSize φ
  rw [h1, h2]
  omega

/-- **`NCFormula-ExtIPS_F` `p`-simulates `IdealProofSystem.efSymbolSystem`.** -/
theorem ncFormulaExtIPS_p_simulates_idealEF (F : Type) [Field F] :
    PSimulates (ncFormulaExtIPSSystem F) PNP.IdealProofSystem.efSymbolSystem := by
  refine ⟨8000000000, 6, fun {n cnf} π => ⟨compileEFDerivToNCExtIPS F π, ?_⟩⟩
  have h := compileEFDerivToNCExtIPS_size_bound F π
  have heq := idealEFSize_eq π
  have hpow : (EFDeriv.symbolSize π + cnfSize cnf + n + 2) ^ 6 ≤
      (PNP.IdealProofSystem.efDerivSymbolSize π + cnfSize cnf + n + 2) ^ 6 :=
    Nat.pow_le_pow_left (by omega) 6
  exact le_trans h (Nat.mul_le_mul_left _ hpow)

private theorem psimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c2, k2, h2⟩ := hST
  obtain ⟨c1, k1, h1⟩ := hTU
  let k := (k1 + 1) * k2
  refine ⟨c2 * (c1 + 2) ^ k2, k, fun {n cnf} π => ?_⟩
  obtain ⟨π_mid, hmid⟩ := h1 π
  obtain ⟨π_fin, hfin⟩ := h2 π_mid
  refine ⟨π_fin, ?_⟩
  let Z := U.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hk1 : Z ≤ Z ^ (k1 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) Z
  have hk1_le : Z ^ k1 ≤ Z ^ (k1 + 1) := Nat.pow_le_pow_right hZ1 (Nat.le_succ _)
  have hA : T.size π_mid + cnfSize cnf + n + 2 ≤ (c1 + 2) * Z ^ (k1 + 1) := by
    have hrest : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    calc T.size π_mid + cnfSize cnf + n + 2
        = T.size π_mid + (cnfSize cnf + n + 2) := by omega
      _ ≤ c1 * Z ^ k1 + Z := Nat.add_le_add hmid hrest
      _ ≤ c1 * Z ^ (k1 + 1) + Z ^ (k1 + 1) := Nat.add_le_add (Nat.mul_le_mul_left c1 hk1_le) hk1
      _ ≤ c1 * Z ^ (k1 + 1) + 2 * Z ^ (k1 + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _
      _ = (c1 + 2) * Z ^ (k1 + 1) := by ring
  have hAk2 : (T.size π_mid + cnfSize cnf + n + 2) ^ k2 ≤ ((c1 + 2) * Z ^ (k1 + 1)) ^ k2 :=
    Nat.pow_le_pow_left hA k2
  have hmul_pow : ((c1 + 2) * Z ^ (k1 + 1)) ^ k2 = (c1 + 2) ^ k2 * Z ^ k := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  calc S.size π_fin
      ≤ c2 * (T.size π_mid + cnfSize cnf + n + 2) ^ k2 := hfin
    _ ≤ c2 * ((c1 + 2) ^ k2 * Z ^ k) := Nat.mul_le_mul_left c2 (hmul_pow ▸ hAk2)
    _ = (c2 * (c1 + 2) ^ k2) * Z ^ k := (Nat.mul_assoc _ _ _).symm

/-- **`NCFormula-ExtIPS_F` `p`-simulates Extended Resolution (`ER`):** for every field `F`,
`ncFormulaExtIPSSystem F` polynomially simulates `erSystem`. -/
theorem ncFormulaExtIPS_p_simulates_er (F : Type) [Field F] :
    PSimulates (ncFormulaExtIPSSystem F) erSystem :=
  psimulates_trans (ncFormulaExtIPS_p_simulates_ef F) ef_p_simulates_er

/-- **Pure `NCFormula-IPS_F` `p`-simulates `fregeSymbolSystem`:** over every field `F`, any
symbol-size Hilbert `FregeProof` compiles to a pure (extension-free) `NCFormulaIPSProof F`
of size `O((|π|_sym + |cnf| + n + 2)^6)`. -/
theorem ncFormulaIPS_p_simulates_fregeSymbol (F : Type) [Field F] :
    PSimulates (ncFormulaIPSSystem F) PNP.IdealProofSystem.fregeSymbolSystem := by
  refine ⟨8000000000, 6, fun {n cnf} π => ?_⟩
  let πef := fregeToEF π
  have hext : πef.extCount = 0 := rfl
  let πext := compileEFDerivToNCExtIPS F πef
  refine ⟨ncFormulaExtIPSZeroExtToIPS πext hext, ?_⟩
  have h0 := size_ncFormulaExtIPSZeroExtToIPS_le πext hext
  have h1 := compileEFDerivToNCExtIPS_size_bound F πef
  have heq := idealEFSize_eq πef
  have hpow : (EFDeriv.symbolSize πef + cnfSize cnf + n + 2) ^ 6 ≤
      (PNP.IdealProofSystem.fregeProofSymbolSize π + cnfSize cnf + n + 2) ^ 6 :=
    Nat.pow_le_pow_left (by
      have : PNP.IdealProofSystem.fregeProofSymbolSize π =
          PNP.IdealProofSystem.efDerivSymbolSize πef := rfl
      omega) 6
  exact le_trans h0 (le_trans h1 (Nat.mul_le_mul_left _ hpow))

private theorem fregeSymbol_p_simulates_pkFrege :
    PSimulates PNP.IdealProofSystem.fregeSymbolSystem pkFregeSystem := by
  obtain ⟨c_s, c_f, hpk⟩ := pkFregeToFrege_bounds
  refine ⟨2 * (c_s * c_f) + c_s + 2, 4, fun {n cnf} π => ⟨pkFregeToFrege π, ?_⟩⟩
  have hsteps := (hpk π).1
  have hforms := (hpk π).2
  have hsym : EFDeriv.symbolSize (fregeToEF (pkFregeToFrege π)) ≤
      (pkFregeToFrege π).size * (c_f * π.symbolSize) := by
    dsimp only [EFDeriv.symbolSize, fregeToEF]
    have hext : fregeListFormSize ([] : List (FregeFormula (n + 0))) = 0 := rfl
    rw [hext, Nat.zero_add]
    have hrun_eq : efRun ([] : List (FregeFormula (n + 0))) [] (fregeToEF (pkFregeToFrege π)).steps =
        fregeRun [] (pkFregeToFrege π).steps := by
      have haux : ∀ (prev : List (FregeFormula (n + 0))) (ss : List (FregeStep n)),
          efRun ([] : List (FregeFormula (n + 0))) prev
            (ss.map fun s : FregeStep n => match s with
              | .hyp c => EFStep.hyp (clauseToFrege c)
              | .axK a b => EFStep.axK a b
              | .axS a b c => EFStep.axS a b c
              | .axDN a => EFStep.axDN a
              | .mp i j => EFStep.mp i j) = fregeRun prev ss := by
        intro prev ss
        induction ss generalizing prev with
        | nil => rfl
        | cons s ss ih =>
          simp only [List.map_cons, efRun, fregeRun]
          have hfm : EFStep.formula ([] : List (FregeFormula (n + 0))) prev
              (match s with
              | .hyp c => EFStep.hyp (clauseToFrege c)
              | .axK a b => EFStep.axK a b
              | .axS a b c => EFStep.axS a b c
              | .axDN a => EFStep.axDN a
              | .mp i j => EFStep.mp i j) = s.formula prev := by
            cases s with
            | hyp c => simp [EFStep.formula, FregeStep.formula, liftFormula_zero]
            | axK _ _ | axS _ _ _ | axDN _ => rfl
            | mp i j => simp only [EFStep.formula, FregeStep.formula]; cases prev.getD j .falsum <;> rfl
          rw [hfm, ih]
      exact haux [] (pkFregeToFrege π).steps
    change fregeListFormSize (efRun ([] : List (FregeFormula (n + 0))) []
      (fregeToEF (pkFregeToFrege π)).steps) ≤ _
    rw [hrun_eq]
    have hle : fregeListFormSize (fregeRun [] (pkFregeToFrege π).steps) ≤
        (fregeRun [] (pkFregeToFrege π).steps).length * (c_f * π.symbolSize) := by
      rw [← sum_formSize_eq_fregeListFormSize]
      have hgen : ∀ fs : List (FregeFormula n), (∀ φ ∈ fs, φ.formSize ≤ c_f * π.symbolSize) →
          (fs.map FregeFormula.formSize).sum ≤ fs.length * (c_f * π.symbolSize) := by
        intro fs hmem
        induction fs with
        | nil => simp
        | cons φ rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := hmem φ List.mem_cons_self
          have h2 := ih (fun ψ hψ => hmem ψ (List.mem_cons_of_mem _ hψ))
          omega
      exact hgen _ hforms
    have hlen : (fregeRun [] (pkFregeToFrege π).steps).length = (pkFregeToFrege π).size := by
      dsimp only [FregeProof.size]; rw [fregeRun_length, List.length_nil, Nat.zero_add]
    rwa [hlen] at hle
  have heq : PNP.IdealProofSystem.fregeProofSymbolSize (pkFregeToFrege π) ≤
      EFDeriv.symbolSize (fregeToEF (pkFregeToFrege π)) + (pkFregeToFrege π).size + 1 := by
    dsimp only [PNP.IdealProofSystem.fregeProofSymbolSize,
      PNP.IdealProofSystem.efDerivSymbolSize, EFDeriv.symbolSize, EFDeriv.size]
    have h1 : ((fregeToEF (pkFregeToFrege π)).extDefs.map
        PNP.IdealProofSystem.fregeFormSize).sum = 0 := rfl
    have h2 : ((efRun (fregeToEF (pkFregeToFrege π)).extDefs []
          (fregeToEF (pkFregeToFrege π)).steps).map
          PNP.IdealProofSystem.fregeFormSize).sum =
        fregeListFormSize (efRun (fregeToEF (pkFregeToFrege π)).extDefs []
          (fregeToEF (pkFregeToFrege π)).steps) := by
      rw [← sum_formSize_eq_fregeListFormSize]
      congr 1; apply List.map_congr_left; intro φ _; exact fregeFormSize_eq_formSize φ
    have h0' : fregeListFormSize (fregeToEF (pkFregeToFrege π)).extDefs = 0 := rfl
    have h5 : (fregeToEF (pkFregeToFrege π)).size = (pkFregeToFrege π).size :=
      ef_p_simulates_frege (pkFregeToFrege π)
    change ((fregeToEF (pkFregeToFrege π)).extDefs.map PNP.IdealProofSystem.fregeFormSize).sum +
        ((efRun (fregeToEF (pkFregeToFrege π)).extDefs []
          (fregeToEF (pkFregeToFrege π)).steps).map PNP.IdealProofSystem.fregeFormSize).sum +
        (fregeToEF (pkFregeToFrege π)).size + 1 ≤
      fregeListFormSize (fregeToEF (pkFregeToFrege π)).extDefs +
        fregeListFormSize (efRun (fregeToEF (pkFregeToFrege π)).extDefs []
          (fregeToEF (pkFregeToFrege π)).steps) +
        (pkFregeToFrege π).size + 1
    rw [h1, h2, h5, h0']
  let Z := π.symbolSize + cnfSize cnf + n + 2
  have hZ : π.symbolSize ≤ Z := by dsimp [Z]; omega
  have hZpos : 1 ≤ Z := by dsimp [Z]; omega
  have hZ4 : π.symbolSize ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left hZ 4
  have hZ3_4 : π.symbolSize ^ 3 ≤ Z ^ 4 := by
    calc π.symbolSize ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hZ 3
      _ ≤ Z ^ 4 := Nat.pow_le_pow_right hZpos (by decide)
  have h1_4 : 1 ≤ Z ^ 4 := Nat.one_le_pow 4 Z hZpos
  calc PNP.IdealProofSystem.fregeProofSymbolSize (pkFregeToFrege π)
      ≤ (pkFregeToFrege π).size * (c_f * π.symbolSize) + (pkFregeToFrege π).size + 1 := by omega
    _ ≤ (c_s * π.symbolSize ^ 3) * (c_f * π.symbolSize) + c_s * π.symbolSize ^ 3 + 1 := by
        gcongr
    _ = (c_s * c_f) * π.symbolSize ^ 4 + c_s * π.symbolSize ^ 3 + 1 := by ring
    _ ≤ (c_s * c_f) * Z ^ 4 + c_s * Z ^ 4 + Z ^ 4 := by gcongr
    _ = (c_s * c_f + c_s + 1) * Z ^ 4 := by ring
    _ ≤ (2 * (c_s * c_f) + c_s + 2) * Z ^ 4 := Nat.mul_le_mul_right _ (by omega)

/-- **Pure `NCFormula-IPS_F` `p`-simulates `PK`-Frege (`pkFregeSystem`) over every field `F`.** -/
theorem ncFormulaIPS_p_simulates_pkFrege (F : Type) [Field F] :
    PSimulates (ncFormulaIPSSystem F) pkFregeSystem :=
  psimulates_trans (ncFormulaIPS_p_simulates_fregeSymbol F) fregeSymbol_p_simulates_pkFrege

/-- **Pure `NCFormula-IPS_F` `p`-simulates DAG Resolution (`dagResSystem`) over every field `F`.** -/
theorem ncFormulaIPS_p_simulates_dagRes (F : Type) [Field F] :
    PSimulates (ncFormulaIPSSystem F) dagResSystem :=
  psimulates_trans (ncFormulaIPS_p_simulates_pkFrege F) frege_p_simulates_dagRes

/-- **Pure `NCFormula-IPS_F` `p`-simulates Tree Resolution (`treeResSystem`) over every field `F`.** -/
theorem ncFormulaIPS_p_simulates_treeRes (F : Type) [Field F] :
    PSimulates (ncFormulaIPSSystem F) treeResSystem :=
  psimulates_trans (ncFormulaIPS_p_simulates_pkFrege F) frege_p_simulates_treeRes

end PNP.NonCommutativeFormulaIPSAndEFSim
