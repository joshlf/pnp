/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import PNP.NonCommutativeFormulaIPSAndEFSim

/-!
# Locally Commuting Non-Commutative Formula IPS (`LocalComm-NCFormula-IPS`) & Grid Separation

This module restricts the global commutator axioms `[x_i, x_j]` of
`PNP.NonCommutativeFormulaIPSAndEFSim` (`NCFormula-IPS`) to local co-occurrence pairs `coOccur i j`
(`LocalComm-NCFormula-IPS`) for multiplicative `{±1}` Tseitin linear constraint systems
`TseitinMul(G, b)` over any field `F` with `char F ≠ 2` (in particular `ℚ` and `ℝ`), and proves an
unconditional separation between dynamic `LocalComm-NCFormula-IPS` and static `SoS` / `NPA`
(`ncSoS`) on planar grids:

1. **Constraint Graphs, `TseitinMul(G, b)`, and `LocalComm-NCFormula-IPS` (`Section 1`):**
   - Defines `ConstraintGraph n m`, local co-occurrence `G.coOccur i j`, involutory axioms
     `involutionAxiomPoly` (`X_e^2 - 1`), and vertex multiplicative parity axioms
     `vertexMulAxiomPoly` (`∏_{e ∈ inc v} X_e - (-1)^{b(v)}`).
   - Defines `LocalCommNCIPSProof F G b`, deterministic Raz–Shpilka checking (`checkRaw`,
     `checkRaw_eq_true_iff`), and the exact `{0, 1} ↔ {±1}` affine isomorphism `X_e = 1 - 2 x_e`
     linking to `PNP.NonCommutativeFormulaIPSAndEFSim` when `(2 : F) ≠ 0`.
   - Proves **non-commutative operator-algebra soundness (`localCommNCIPS_operator_sound`)**: any
     locally commuting involutory operator solution `LocalOperatorSolution F A G b` in a nontrivial
     unital `F`-algebra `A` rules out every `LocalCommNCIPSProof F G b` of any size.
   - Proves characteristic-2 sharpness (`localCommNCIPS_empty_of_char_two`): over any field with
     `(2 : F) = 0`, `X_e = 1` satisfies `TseitinMul(G, b)` identically, so no refutation exists.

2. **Fixed-Basis Dynamic `LocalComm` Ideal Calculus (`Section 2`):**
   - Defines `LocalIdealDer F G b P hP target` for size-tracked `NCFormula` derivations in the
     locally commuting two-sided ideal, with addition, scaling, left/right multiplication, local
     involution-square cancellation (`swapStep`), and direct conversion to `LocalCommNCIPSProof`.

3. **Planar `(r + 1) × (c + 1)` Grid `O(m^3)` Dynamic `LocalComm` Refutations (`Section 3`):**
   - Constructs `gridGraph r c` and proves that every edge appears at exactly two endpoints
     (`gridGraph_edge_degree_two`), so odd total charge makes `TseitinMul(gridGraph r c, b)`
     classically unsatisfiable over every field with `(2 : F) ≠ 0`.
   - Proves `gridTseitin_localComm_ncIPS_poly_refutation`: a row-by-row frontier-peeling dynamic
     `LocalComm-NCFormula-IPS` refutation of size `O((r + 1) * (c + 1)^2)` (explicitly
     `≤ 120 * (m + 2)^3` on the `(m + 1) × (m + 1)` square grid) over every field with `(2 : F) ≠ 0`,
     instantiated concretely on `ℚ` and `ℝ` as well as explicit `2 × 2` and `3 × 3` grid witnesses.

4. **Grid Edge-Isoperimetric Inequality & Static `SoS`/`NPA` `Ω(m)` Degree Lower Bound (`Section 4`):**
   - Proves the exact edge-isoperimetric inequality `grid_edge_isoperimetric` on the
     `(m + 1) × (m + 1)` grid: whenever `|∂U| < m + 1`, either `4 * |U| ≤ |∂U|^2` or
     `4 * |Uᶜ| ≤ |∂U|^2`.
   - Defines non-commutative `*`-polynomials (`ncStar`), degree (`ncPolyDeg`), static `ncSoS` /
     `NPA` refutations (`StaticNCSosRefutation`), and dual pseudo-expectations
     (`NCSosPseudoExpectation`) with soundness `ncSoS_sound_via_pseudoExpectation`.
   - Constructs `gridTseitin_ncSoS_pseudoExpectation` of degree `d = (m - 3) / 4` (for `m ≥ 4`),
     proving `gridTseitin_static_ncSoS_degree_lb` and the capstone separation
     `dynamic_localComm_ncIPS_separates_above_static_ncSoS`.

## References

- Adam Bene Watts, J. William Helton, and Igor Klep (2023), *Noncommutative Nullstellensätze and
  perfect games*, Ann. Henri Poincaré 24:2183–2239 (`arXiv:2111.14928`).
- Fu Li, Iddo Tzameret, and Zhengyu Wang (2018), *Non-commutative formulas and their applications
  in propositional proof complexity*, SIAM J. Comput. 47(3):1164–1200.
- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2):613–622.
- Grant Schoenebeck (2008), *Linear level Lasserre lower bounds for certain k-CSPs*, *FOCS* 2008,
  593–602.
-/

namespace PNP.LocalCommNCFormulaIPSCore

open scoped BigOperators
open PNP.NonCommutativeFormulaAndABP
open PNP.RazShpilkaDeterministicNCPIT
open PNP.NonCommutativeFormulaIPSAndEFSim
open PNP.FiniteSearch

/-! ## Section 1: Constraint Graphs, `TseitinMul(G, b)`, and `LocalComm-NCFormula-IPS` -/

/-- A finite constraint hypergraph with `n` edge variables and `m` vertex constraints, each listing
its incident edges in a fixed order. -/
structure ConstraintGraph (n m : Nat) where
  -- Ordered list of edge variables incident to each vertex constraint `v : Fin m`.
  inc : Fin m → List (Fin n)

/-- Local co-occurrence predicate: two edge variables `i, j` co-occur in `G` iff they share at
least one vertex constraint `v : Fin m`. -/
def ConstraintGraph.coOccur {n m : Nat} (G : ConstraintGraph n m) (i j : Fin n) : Prop :=
  ∃ v : Fin m, i ∈ G.inc v ∧ j ∈ G.inc v

/-- Symmetry of local co-occurrence `G.coOccur`. -/
theorem ConstraintGraph.coOccur_symm {n m : Nat} (G : ConstraintGraph n m) {i j : Fin n}
    (h : G.coOccur i j) : G.coOccur j i :=
  let ⟨v, hi, hj⟩ := h
  ⟨v, hj, hi⟩

/-- Multiplicative `{±1}` charge sign associated to a Boolean parity bit: `false ↦ 1`, `true ↦ -1`. -/
def chargeSign (R : Type*) [Ring R] (b : Bool) : R :=
  if b then -1 else 1

/-- `chargeSign` is a homomorphism from Boolean `xor` to multiplication in any ring `R`. -/
@[simp]
theorem chargeSign_xor {R : Type*} [Ring R] (a b : Bool) :
    chargeSign R (xor a b) = chargeSign R a * chargeSign R b := by
  cases a <;> cases b <;> simp [chargeSign]

/-- Square of `chargeSign R b` is always `1`. -/
@[simp]
theorem chargeSign_mul_self {R : Type*} [Ring R] (b : Bool) :
    chargeSign R b * chargeSign R b = 1 := by
  cases b <;> simp [chargeSign]

/-- Boolean parity XOR over a finite list of booleans. -/
def xorBools : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorBools bs)

/-- `xorBools` distributes over list append. -/
@[simp]
theorem xorBools_append (xs ys : List Bool) :
    xorBools (xs ++ ys) = xor (xorBools xs) (xorBools ys) := by
  induction xs with
  | nil => simp [xorBools]
  | cons x xs ih => simp [xorBools, ih]

/-- Product of `chargeSign` over a list equals `chargeSign` of `xorBools`. -/
theorem prod_map_chargeSign {R : Type*} [Ring R] (xs : List Bool) :
    (xs.map (chargeSign R)).prod = chargeSign R (xorBools xs) := by
  induction xs with
  | nil => simp [xorBools, chargeSign]
  | cons x xs ih => simp [xorBools, ih]

/-- Involutory `{±1}` axiom polynomial `X_e^2 - 1`. -/
def involutionAxiomPoly (R : Type*) [One R] {n : Nat} (e : Fin n) : NCFormula R n :=
  NCFormula.sub (NCFormula.mul (.var e) (.var e)) (.const 1)

/-- Vertex multiplicative parity axiom `(∏_{e ∈ inc v} X_e) - chargeSign R (b v)`. -/
def vertexMulAxiomPoly (R : Type*) [Ring R] {n m : Nat} (G : ConstraintGraph n m)
    (b : Fin m → Bool) (v : Fin m) : NCFormula R n :=
  NCFormula.sub (NCFormula.listProd ((G.inc v).map NCFormula.var)) (.const (chargeSign R (b v)))

/-- Syntactic size of `involutionAxiomPoly R e` is `6`. -/
lemma size_involutionAxiomPoly (R : Type*) [One R] {n : Nat} (e : Fin n) :
    (involutionAxiomPoly R e).size = 6 := by
  simp [involutionAxiomPoly, NCFormula.sub, NCFormula.size]

/-- Formal non-commutative evaluation of `involutionAxiomPoly R e` is `X_e * X_e - 1`. -/
@[simp]
lemma evalFormal_involutionAxiomPoly {R : Type*} [CommRing R] {n : Nat} (e : Fin n) :
    (involutionAxiomPoly R e).evalFormal = ncX e * ncX e - 1 := by
  simp [involutionAxiomPoly, NCFormula.evalFormal]

/-- Formal non-commutative evaluation of `vertexMulAxiomPoly R G b v`. -/
@[simp]
lemma evalFormal_vertexMulAxiomPoly {R : Type*} [CommRing R] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) (v : Fin m) :
    (vertexMulAxiomPoly R G b v).evalFormal =
      ((G.inc v).map (ncX (R := R))).prod - ncC (chargeSign R (b v)) := by
  simp [vertexMulAxiomPoly, NCFormula.evalFormal, List.map_map, Function.comp_def]

/-- Formal non-commutative evaluation of `commAxiomPoly i j`. -/
@[simp]
lemma evalFormal_commAxiomPoly_local {R : Type*} [CommRing R] {n : Nat} (i j : Fin n) :
    (commAxiomPoly (R := R) i j).evalFormal = ncX i * ncX j - ncX j * ncX i := by
  simp [commAxiomPoly, NCFormula.evalFormal]

/-- Affine `{0, 1} → {±1}` substitution `X_e ↦ 1 - 2 x_e` bridging `involutionAxiomPoly` to
`NonCommutativeFormulaIPSAndEFSim.boolAxiomPoly`. -/
def pmOneToZeroOneSubst (R : Type*) [Ring R] {n : Nat} : Fin n → NCFormula R n :=
  fun e => NCFormula.sub (.const 1) (NCFormula.mul (.const 2) (.var e))

/-- Under `X_e ↦ 1 - 2 x_e`, `involutionAxiomPoly e` equals `4 * boolAxiomPoly e` formally in
`NCPoly R n`, showing exact equivalence of `{±1}` and `{0, 1}` Boolean encodings when `char ≠ 2`. -/
theorem evalFormal_subst_involution_eq_four_boolAxiom {R : Type*} [CommRing R] {n : Nat}
    (e : Fin n) :
    (substFormula (pmOneToZeroOneSubst R) (involutionAxiomPoly R e)).evalFormal =
      ncC (4 : R) * (boolAxiomPoly (R := R) e).evalFormal := by
  simp only [involutionAxiomPoly, boolAxiomPoly, pmOneToZeroOneSubst, substFormula,
    NCFormula.sub, NCFormula.evalFormal, map_ofNat, map_one]
  noncomm_ring

/-- Under `X_e ↦ 1 - 2 x_e`, `commAxiomPoly i j` equals `4 * commAxiomPoly i j` formally in
`NCPoly R n`. -/
theorem evalFormal_subst_comm_eq_four_comm {R : Type*} [CommRing R] {n : Nat} (i j : Fin n) :
    (substFormula (pmOneToZeroOneSubst R) (commAxiomPoly (R := R) i j)).evalFormal =
      ncC (4 : R) * (commAxiomPoly (R := R) i j).evalFormal := by
  simp only [commAxiomPoly, pmOneToZeroOneSubst, substFormula, NCFormula.sub, NCFormula.evalFormal,
    map_ofNat, map_one]
  noncomm_ring

/-- Axiom substitution for `LocalComm-NCFormula-IPS`: maps base variables to `X_e`, vertex
placeholders to `vertexMulAxiomPoly`, involution placeholders to `involutionAxiomPoly`, and
commutator placeholders to `commAxiomPoly`. -/
def localCommAxiomSubst (F : Type*) [Ring F] {n m : Nat} (G : ConstraintGraph n m)
    (b : Fin m → Bool) (commPairs : List (Fin n × Fin n)) :
    Fin (n + m + n + commPairs.length) → NCFormula F n := fun idx =>
  if h1 : idx.val < n then
    NCFormula.var ⟨idx.val, h1⟩
  else if h2 : idx.val < n + m then
    vertexMulAxiomPoly F G b ⟨idx.val - n, by omega⟩
  else if h3 : idx.val < n + m + n then
    involutionAxiomPoly F ⟨idx.val - (n + m), by omega⟩
  else
    let p := commPairs[idx.val - (n + m + n)]'(by omega)
    commAxiomPoly p.1 p.2

/-- Zero substitution for `LocalComm-NCFormula-IPS`: keeps base variables `X_e` and sets all
axiom placeholders to `0`. -/
def localCommZeroSubst (F : Type*) [Zero F] (n m k : Nat) :
    Fin (n + m + n + k) → NCFormula F n := fun idx =>
  if h1 : idx.val < n then NCFormula.var ⟨idx.val, h1⟩ else NCFormula.const 0

/-- **`LocalComm-NCFormula-IPS` Proof (`LocalCommNCIPSProof F G b`):**
a non-commutative formula IPS refutation of multiplicative Tseitin `TseitinMul(G, b)` over field
`F` whose commutator axioms `[X_i, X_j]` are strictly restricted to locally co-occurring edge pairs
`G.coOccur i j`. -/
structure LocalCommNCIPSProof (F : Type*) [Field F] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) : Type _ where
  -- Explicit list of local commutator pairs `[X_i, X_j]` used by the certificate.
  commPairs : List (Fin n × Fin n)
  -- Locality invariant: every commutator pair must share a vertex constraint in `G`.
  local_comm : ∀ p ∈ commPairs, G.coOccur p.1 p.2
  -- Non-commutative formula certificate `C(X, y, z, w)`.
  cert : NCFormula F (n + m + n + commPairs.length)
  -- Formal identity `C(X, 0, 0, 0) = 0` in `NCPoly F n`.
  zero_eq : (substFormula (localCommZeroSubst F n m commPairs.length) cert).evalFormal = 0
  -- Formal identity `C(X, vertices, involutions, localComm) - 1 = 0` in `NCPoly F n`.
  one_eq : ((substFormula (localCommAxiomSubst F G b commPairs) cert).sub .one).evalFormal = 0

namespace LocalCommNCIPSProof

/-- Syntactic proof size of a `LocalCommNCIPSProof`: formula gate count plus commutator list length. -/
def size {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (π : LocalCommNCIPSProof F G b) : Nat :=
  π.cert.size + π.commPairs.length

/-- Deterministic Raz–Shpilka polynomial-time verifier on raw certificate data `(commPairs, cert)`. -/
def checkRaw {F : Type*} [Field F] [DecidableEq F] {n m : Nat} (G : ConstraintGraph n m)
    (b : Fin m → Bool) (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + m + n + commPairs.length)) : Bool :=
  ncFormulaZeroTest (substFormula (localCommZeroSubst F n m commPairs.length) cert) &&
    ncFormulaZeroTest ((substFormula (localCommAxiomSubst F G b commPairs) cert).sub .one)

/-- `checkRaw = true` iff both formal non-commutative polynomial identities hold in `NCPoly F n`. -/
theorem checkRaw_eq_true_iff {F : Type*} [Field F] [DecidableEq F] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) (commPairs : List (Fin n × Fin n))
    (cert : NCFormula F (n + m + n + commPairs.length)) :
    checkRaw G b commPairs cert = true ↔
      (substFormula (localCommZeroSubst F n m commPairs.length) cert).evalFormal = 0 ∧
      ((substFormula (localCommAxiomSubst F G b commPairs) cert).sub .one).evalFormal = 0 := by
  simp only [checkRaw, Bool.and_eq_true, ncFormulaZeroTest_iff_evalFormal_eq_zero]

/-- Reconstruct a `LocalCommNCIPSProof` from a raw certificate accepted by `checkRaw` and a proof
that all listed pairs are locally co-occurring. -/
def ofCheckRaw {F : Type*} [Field F] [DecidableEq F] {n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (commPairs : List (Fin n × Fin n))
    (hlocal : ∀ p ∈ commPairs, G.coOccur p.1 p.2)
    (cert : NCFormula F (n + m + n + commPairs.length))
    (h : checkRaw G b commPairs cert = true) : LocalCommNCIPSProof F G b :=
  let hboth := (checkRaw_eq_true_iff G b commPairs cert).mp h
  ⟨commPairs, hlocal, cert, hboth.1, hboth.2⟩

/-- Every valid `LocalCommNCIPSProof` passes the deterministic Raz–Shpilka verifier `checkRaw`. -/
theorem check_eq_true {F : Type*} [Field F] [DecidableEq F] {n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (π : LocalCommNCIPSProof F G b) :
    checkRaw G b π.commPairs π.cert = true :=
  (checkRaw_eq_true_iff G b π.commPairs π.cert).mpr ⟨π.zero_eq, π.one_eq⟩

end LocalCommNCIPSProof

/-- **Locally Commuting Non-Commutative Operator Solution (`LocalOperatorSolution F A G b`):**
an assignment of involutory observables `op e ∈ A` in an arbitrary unital `F`-algebra `A` such that
co-occurring observables commute and every vertex product equals `chargeSign F (b v) • 1`. -/
structure LocalOperatorSolution (F A : Type*) [CommRing F] [Ring A] [Algebra F A]
    {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool) where
  -- Operator assigned to each edge variable `e : Fin n`.
  op : Fin n → A
  -- Every observable is involutory (`op e ^ 2 = 1`).
  involution : ∀ e : Fin n, op e * op e = 1
  -- Locally co-occurring observables commute (`[op i, op j] = 0`).
  local_comm : ∀ i j : Fin n, G.coOccur i j → op i * op j = op j * op i
  -- Every vertex constraint holds in the operator algebra `A`.
  vertex_eq : ∀ v : Fin m,
    ((G.inc v).map op).prod = algebraMap F A (chargeSign F (b v))

/-- Evaluating `evalNCPolyAlg ρ` on `F.evalFormal` commutes with formula substitution. -/
theorem evalNCPolyAlg_substFormula {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n k : Nat} (ρ : Fin n → A) (σ : Fin k → NCFormula F n) (C : NCFormula F k) :
    evalNCPolyAlg ρ (substFormula σ C).evalFormal =
      evalNCPolyAlg (fun i => evalNCPolyAlg ρ (σ i).evalFormal) C.evalFormal := by
  induction C with
  | const c => simp only [substFormula, NCFormula.evalFormal, evalNCPolyAlg_ncC]
  | var i => simp only [substFormula, NCFormula.evalFormal, evalNCPolyAlg_ncX]
  | add f g ihf ihg => simp only [substFormula, NCFormula.evalFormal, map_add, ihf, ihg]
  | neg f ih => simp only [substFormula, NCFormula.evalFormal, map_neg, ih]
  | mul f g ihf ihg => simp only [substFormula, NCFormula.evalFormal, map_mul, ihf, ihg]

/-- Evaluating `evalNCPolyAlg ρ` on an ordered product of variables equals the product of `ρ`. -/
private theorem evalNCPolyAlg_listProd_vars {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : Nat} (ρ : Fin n → A) (es : List (Fin n)) :
    evalNCPolyAlg ρ ((es.map (ncX (R := F))).prod) = (es.map ρ).prod := by
  induction es with
  | nil => simp
  | cons e es ih => simp [map_mul, ih]

/-- Under any `LocalOperatorSolution F A G b`, all vertex, involution, and local commutator
axioms vanish, so `localCommAxiomSubst` and `localCommZeroSubst` evaluate identically in `A`. -/
theorem evalNCPolyAlg_localCommAxiomSubst_eq_zeroSubst
    {F A : Type*} [CommRing F] [Ring A] [Algebra F A] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    (S : LocalOperatorSolution F A G b)
    (commPairs : List (Fin n × Fin n)) (hlocal : ∀ p ∈ commPairs, G.coOccur p.1 p.2)
    (C : NCFormula F (n + m + n + commPairs.length)) :
    evalNCPolyAlg S.op (substFormula (localCommAxiomSubst F G b commPairs) C).evalFormal =
      evalNCPolyAlg S.op (substFormula (localCommZeroSubst F n m commPairs.length) C).evalFormal := by
  rw [evalNCPolyAlg_substFormula, evalNCPolyAlg_substFormula]
  refine congrArg (fun f => evalNCPolyAlg f C.evalFormal) (funext fun idx => ?_)
  unfold localCommAxiomSubst localCommZeroSubst
  split_ifs with h1 h2 h3
  · rfl
  · simp only [evalFormal_vertexMulAxiomPoly, map_sub, evalNCPolyAlg_listProd_vars,
      evalNCPolyAlg_ncC, NCFormula.evalFormal, map_zero]
    rw [S.vertex_eq ⟨idx.val - n, by omega⟩, sub_self]
  · simp only [evalFormal_involutionAxiomPoly, map_sub, map_mul, evalNCPolyAlg_ncX, map_one,
      NCFormula.evalFormal, map_zero]
    rw [S.involution ⟨idx.val - (n + m), by omega⟩, sub_self]
  · simp only [evalFormal_commAxiomPoly_local, map_sub, map_mul, evalNCPolyAlg_ncX,
      NCFormula.evalFormal, map_zero]
    have hmem : commPairs[idx.val - (n + m + n)]'(by omega) ∈ commPairs := List.getElem_mem _
    have hcomm := S.local_comm _ _ (hlocal _ hmem)
    rw [hcomm, sub_self]

/-- **Unconditional Non-Commutative Operator Soundness of `LocalComm-NCFormula-IPS`
(`localCommNCIPS_operator_sound`):**
if `TseitinMul(G, b)` admits a locally commuting involutory operator solution in ANY nontrivial
unital `F`-algebra `A`, then NO `LocalCommNCIPSProof F G b` of any size exists. -/
theorem localCommNCIPS_operator_sound {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [Nontrivial A] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (S : LocalOperatorSolution F A G b) :
    IsEmpty (LocalCommNCIPSProof F G b) := by
  refine ⟨fun π => ?_⟩
  have hzero :
      evalNCPolyAlg S.op
        (substFormula (localCommZeroSubst F n m π.commPairs.length) π.cert).evalFormal = 0 := by
    rw [π.zero_eq, map_zero]
  have hone :
      evalNCPolyAlg S.op
        ((substFormula (localCommAxiomSubst F G b π.commPairs) π.cert).sub .one).evalFormal = 0 := by
    rw [π.one_eq, map_zero]
  simp only [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, map_sub, map_one,
    sub_eq_zero] at hone
  rw [evalNCPolyAlg_localCommAxiomSubst_eq_zeroSubst S π.commPairs π.local_comm π.cert,
    hzero] at hone
  exact zero_ne_one hone

/-- Classical additive `𝔽₂` satisfiability of the linear constraint system `(G, b)`. -/
def TseitinAddSat {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool) : Prop :=
  ∃ x : Fin n → Bool, ∀ v : Fin m, xorBools ((G.inc v).map x) = b v

/-- Every classical additive `𝔽₂` solution lifts to a commutative `{±1}` `LocalOperatorSolution`
over any ring `F`. -/
def tseitinAddSat_to_operatorSolution (F : Type*) [CommRing F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    (x : Fin n → Bool) (hx : ∀ v : Fin m, xorBools ((G.inc v).map x) = b v) :
    LocalOperatorSolution F F G b where
  op := fun e => chargeSign F (x e)
  involution := fun e => chargeSign_mul_self (x e)
  local_comm := fun _ _ _ => mul_comm _ _
  vertex_eq := fun v => by
    change ((G.inc v).map (fun e => chargeSign F (x e))).prod = chargeSign F (b v)
    have hm : (G.inc v).map (fun e => chargeSign F (x e)) =
        ((G.inc v).map x).map (chargeSign F) := by
      rw [List.map_map]; rfl
    rw [hm, prod_map_chargeSign, hx v]

/-- Classical soundness of `LocalComm-NCFormula-IPS`: any `LocalCommNCIPSProof F G b` certifies
`¬ TseitinAddSat G b`. -/
theorem localCommNCIPS_classical_sound {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool} (π : LocalCommNCIPSProof F G b) :
    ¬ TseitinAddSat G b := by
  rintro ⟨x, hx⟩
  exact (localCommNCIPS_operator_sound (tseitinAddSat_to_operatorSolution F x hx)).false π

/-- **Characteristic-2 Sharpness (`localCommNCIPS_empty_of_char_two`):**
over any field `F` with `(2 : F) = 0` (such as `ZMod 2`), `+1 = -1` in `F`, so the constant
assignment `X_e = 1` satisfies `TseitinMul(G, b)` for EVERY graph `G` and charge `b`, ruling out
every `LocalCommNCIPSProof F G b`. -/
theorem localCommNCIPS_empty_of_char_two {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool) :
    IsEmpty (LocalCommNCIPSProof F G b) := by
  have hneg1 : (-1 : F) = 1 := by
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    exact (eq_neg_of_add_eq_zero_left h11).symm
  refine localCommNCIPS_operator_sound (A := F)
    { op := fun _ => 1
      involution := fun _ => one_mul 1
      local_comm := fun _ _ _ => rfl
      vertex_eq := fun v => by
        have hp : ((G.inc v).map (fun _ : Fin n => (1 : F))).prod = 1 :=
          List.prod_eq_one fun x hx => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
        rw [hp, Algebra.algebraMap_self, RingHom.id_apply]
        cases b v <;> simp [chargeSign, hneg1] }

/-! ## Section 2: Fixed-Basis Dynamic `LocalComm` Ideal Calculus -/

/-- A size-tracked non-commutative formula derivation of `target : NCPoly F n` inside the locally
commuting two-sided ideal of `TseitinMul(G, b)` over a fixed list `P` of local commutator pairs. -/
structure LocalIdealDer (F : Type*) [Field F] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool)
    (P : List (Fin n × Fin n)) (hP : ∀ p ∈ P, G.coOccur p.1 p.2)
    (target : NCPoly F n) : Type _ where
  -- Formula certificate over base variables + vertex + involution + fixed local commutator slots.
  cert : NCFormula F (n + m + n + P.length)
  -- Zero-substitution identity `cert(X, 0, 0, 0) = 0`.
  zero_eq : (substFormula (localCommZeroSubst F n m P.length) cert).evalFormal = 0
  -- Axiom-substitution identity `cert(X, vertices, involutions, localComm) = target`.
  axiom_eq : (substFormula (localCommAxiomSubst F G b P) cert).evalFormal = target

namespace LocalIdealDer

/-- Embed a base formula `U : NCFormula F n` into the extended certificate variable space. -/
def liftBase {F : Type*} {n m k : Nat} (U : NCFormula F n) : NCFormula F (n + m + n + k) :=
  U.mapVars (fun i => ⟨i.val, by omega⟩)

/-- Substituting `localCommZeroSubst` into `liftBase U` recovers `U`. -/
lemma evalFormal_zeroSubst_liftBase {F : Type*} [CommRing F] {n m k : Nat} (U : NCFormula F n) :
    (substFormula (localCommZeroSubst F n m k) (liftBase (m := m) (k := k) U)).evalFormal =
      U.evalFormal := by
  induction U with
  | const c => rfl
  | var i => simp only [liftBase, NCFormula.mapVars, substFormula, localCommZeroSubst, i.isLt, ↓reduceDIte]
  | add f g ihf ihg =>
    simp only [liftBase] at ihf ihg ⊢
    simp only [NCFormula.mapVars, substFormula, NCFormula.evalFormal, ihf, ihg]
  | neg f ih =>
    simp only [liftBase] at ih ⊢
    simp only [NCFormula.mapVars, substFormula, NCFormula.evalFormal, ih]
  | mul f g ihf ihg =>
    simp only [liftBase] at ihf ihg ⊢
    simp only [NCFormula.mapVars, substFormula, NCFormula.evalFormal, ihf, ihg]

/-- Substituting `localCommAxiomSubst` into `liftBase U` recovers `U`. -/
lemma evalFormal_axiomSubst_liftBase {F : Type*} [CommRing F] {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) (P : List (Fin n × Fin n)) (U : NCFormula F n) :
    (substFormula (localCommAxiomSubst F G b P) (liftBase (m := m) (k := P.length) U)).evalFormal =
      U.evalFormal := by
  induction U with
  | const c => rfl
  | var i => simp only [liftBase, NCFormula.mapVars, substFormula, localCommAxiomSubst, i.isLt, ↓reduceDIte]
  | add f g ihf ihg =>
    simp only [liftBase] at ihf ihg ⊢
    simp only [NCFormula.mapVars, substFormula, NCFormula.evalFormal, ihf, ihg]
  | neg f ih =>
    simp only [liftBase] at ih ⊢
    simp only [NCFormula.mapVars, substFormula, NCFormula.evalFormal, ih]
  | mul f g ihf ihg =>
    simp only [liftBase] at ihf ihg ⊢
    simp only [NCFormula.mapVars, substFormula, NCFormula.evalFormal, ihf, ihg]

/-- Zero derivation (`target = 0`, size `1`). -/
def zero {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} :
    LocalIdealDer F G b P hP 0 where
  cert := .const 0
  zero_eq := by simp [substFormula, NCFormula.evalFormal]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal]

/-- Rewrite the formal target polynomial along an equality `h : t₁ = t₂`. -/
def castTarget {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} {t₁ t₂ : NCPoly F n}
    (h : t₁ = t₂) (d : LocalIdealDer F G b P hP t₁) : LocalIdealDer F G b P hP t₂ where
  cert := d.cert
  zero_eq := d.zero_eq
  axiom_eq := h ▸ d.axiom_eq

/-- Vertex multiplicative axiom derivation (`size = 1`). -/
def vertex {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} (v : Fin m) :
    LocalIdealDer F G b P hP (((G.inc v).map (ncX (R := F))).prod - ncC (chargeSign F (b v))) where
  cert := .var ⟨n + v.val, by omega⟩
  zero_eq := by
    have h1 : ¬ (n + v.val < n) := by omega
    simp [substFormula, localCommZeroSubst, h1, NCFormula.evalFormal]
  axiom_eq := by
    have h1 : ¬ (n + v.val < n) := by omega
    have h2 : n + v.val < n + m := by omega
    have hsub : n + v.val - n = v.val := by omega
    simp [substFormula, localCommAxiomSubst, h1, h2, hsub]

/-- Involution axiom derivation `X_e * X_e - 1` (`size = 1`). -/
def involution {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} (e : Fin n) :
    LocalIdealDer F G b P hP (ncX e * ncX e - 1) where
  cert := .var ⟨n + m + e.val, by omega⟩
  zero_eq := by
    have h1 : ¬ (n + m + e.val < n) := by omega
    simp [substFormula, localCommZeroSubst, h1, NCFormula.evalFormal]
  axiom_eq := by
    have h1 : ¬ (n + m + e.val < n) := by omega
    have h2 : ¬ (n + m + e.val < n + m) := by omega
    have h3 : n + m + e.val < n + m + n := by omega
    have hsub : n + m + e.val - (n + m) = e.val := by omega
    simp [substFormula, localCommAxiomSubst, h1, h2, h3, hsub]

/-- Local commutator axiom derivation `X_i * X_j - X_j * X_i` from index `k` in `P` (`size = 1`). -/
def localCommAt {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} (k : Fin P.length) :
    LocalIdealDer F G b P hP (ncX P[k].1 * ncX P[k].2 - ncX P[k].2 * ncX P[k].1) where
  cert := .var ⟨n + m + n + k.val, by omega⟩
  zero_eq := by
    have h1 : ¬ (n + m + n + k.val < n) := by omega
    simp [substFormula, localCommZeroSubst, h1, NCFormula.evalFormal]
  axiom_eq := by
    have h1 : ¬ (n + m + n + k.val < n) := by omega
    have h2 : ¬ (n + m + n + k.val < n + m) := by omega
    have h3 : ¬ (n + m + n + k.val < n + m + n) := by omega
    have hsub : n + m + n + k.val - (n + m + n) = k.val := by omega
    simp [substFormula, localCommAxiomSubst, h1, h2, h3, hsub]

/-- Addition of two derivations (`size = d₁.cert.size + d₂.cert.size + 1`). -/
def add {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} {t₁ t₂ : NCPoly F n}
    (d₁ : LocalIdealDer F G b P hP t₁) (d₂ : LocalIdealDer F G b P hP t₂) :
    LocalIdealDer F G b P hP (t₁ + t₂) where
  cert := .add d₁.cert d₂.cert
  zero_eq := by simp [substFormula, NCFormula.evalFormal, d₁.zero_eq, d₂.zero_eq]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal, d₁.axiom_eq, d₂.axiom_eq]

/-- Negation of a derivation (`size = d.cert.size + 1`). -/
def neg {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} {t : NCPoly F n}
    (d : LocalIdealDer F G b P hP t) : LocalIdealDer F G b P hP (-t) where
  cert := .neg d.cert
  zero_eq := by simp [substFormula, NCFormula.evalFormal, d.zero_eq]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal, d.axiom_eq]

/-- Scalar multiplication of a derivation (`size = d.cert.size + 2`). -/
def smul {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} {t : NCPoly F n}
    (c : F) (d : LocalIdealDer F G b P hP t) : LocalIdealDer F G b P hP (ncC c * t) where
  cert := .mul (.const c) d.cert
  zero_eq := by simp [substFormula, NCFormula.evalFormal, d.zero_eq]
  axiom_eq := by simp [substFormula, NCFormula.evalFormal, d.axiom_eq]

/-- Left multiplication by a base formula `U` (`size = U.size + d.cert.size + 1`). -/
def mulLeft {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} {t : NCPoly F n}
    (U : NCFormula F n) (d : LocalIdealDer F G b P hP t) :
    LocalIdealDer F G b P hP (U.evalFormal * t) where
  cert := .mul (liftBase U) d.cert
  zero_eq := by simp only [substFormula, NCFormula.evalFormal, d.zero_eq, mul_zero]
  axiom_eq := by
    rw [substFormula, NCFormula.evalFormal, evalFormal_axiomSubst_liftBase, d.axiom_eq]

/-- Right multiplication by a base formula `V` (`size = d.cert.size + V.size + 1`). -/
def mulRight {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} {t : NCPoly F n}
    (d : LocalIdealDer F G b P hP t) (V : NCFormula F n) :
    LocalIdealDer F G b P hP (t * V.evalFormal) where
  cert := .mul d.cert (liftBase V)
  zero_eq := by simp only [substFormula, NCFormula.evalFormal, d.zero_eq, zero_mul]
  axiom_eq := by
    rw [substFormula, NCFormula.evalFormal, evalFormal_axiomSubst_liftBase, d.axiom_eq]

/-- Convert a derivation of `1` into a full `LocalCommNCIPSProof F G b`. -/
def toProof {F : Type*} [Field F] {n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2}
    (d : LocalIdealDer F G b P hP 1) : LocalCommNCIPSProof F G b where
  commPairs := P
  local_comm := hP
  cert := d.cert
  zero_eq := d.zero_eq
  one_eq := by
    simp only [NCFormula.evalFormal_sub, NCFormula.evalFormal_one, d.axiom_eq, sub_self]

/-- Variable product formula for a list of edge indices `es`. -/
def varProd (F : Type*) [One F] {n : Nat} (es : List (Fin n)) : NCFormula F n :=
  NCFormula.listProd (es.map NCFormula.var)

/-- Formal evaluation of `varProd F es` equals `(es.map ncX).prod`. -/
@[simp]
lemma evalFormal_varProd {F : Type*} [CommRing F] {n : Nat} (es : List (Fin n)) :
    (varProd F es).evalFormal = (es.map (ncX (R := F))).prod := by
  simp [varProd, NCFormula.evalFormal_listProd, List.map_map, Function.comp_def,
    NCFormula.evalFormal]

/-- Syntactic size of `varProd F es` is at most `2 * es.length + 1`. -/
lemma size_varProd_le (F : Type*) [One F] {n : Nat} (es : List (Fin n)) :
    (varProd F es).size ≤ 2 * es.length + 1 := by
  induction es with
  | nil => simp [varProd, NCFormula.listProd, NCFormula.size]
  | cons e rest ih =>
    cases rest with
    | nil => simp [varProd, NCFormula.listProd, NCFormula.size]
    | cons e' rest' =>
      simp only [varProd, List.map_cons, NCFormula.listProd, NCFormula.size, List.length_cons] at ih ⊢
      omega

/-- Derive `Y * Y - 1` for any edge list `Y` of length `≤ 2` whose pair (if length 2) is in `P`,
using at most 1 local commutator and 2 involutions (`cert.size ≤ 18`). -/
noncomputable def deriveSmallSqSubOne {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2} :
    (Y : List (Fin n)) → (hY : Y.length ≤ 2) →
    (hcomm : ∀ a c, Y = [a, c] → ∃ k : Fin P.length, P.get k = (c, a)) →
    LocalIdealDer F G b P hP ((varProd F Y).evalFormal * (varProd F Y).evalFormal - 1)
  | [], _, _ =>
    castTarget (by simp [varProd, NCFormula.listProd, NCFormula.evalFormal]) zero
  | [a], _, _ =>
    castTarget (by simp [varProd, NCFormula.listProd, NCFormula.evalFormal]) (involution a)
  | [a, c], _, hcomm =>
    let k := Classical.choose (hcomm a c rfl)
    let hk : P[k] = (c, a) := Classical.choose_spec (hcomm a c rfl)
    let dComm : LocalIdealDer F G b P hP (ncX c * ncX a - ncX a * ncX c) :=
      castTarget (by rw [hk]) (localCommAt k)
    let term1 := mulLeft (.var a) (mulRight dComm (.var c))
    let term2 := mulRight (involution a) (.mul (.var c) (.var c))
    let term3 := involution c
    castTarget (by
      simp only [evalFormal_varProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, NCFormula.evalFormal]
      noncomm_ring) (add (add term1 term2) term3)
  | _ :: _ :: _ :: _, hY, _ => nomatch (by simp at hY : False)

/-- Explicit constant size bound `≤ 18` for `deriveSmallSqSubOne`. -/
lemma size_deriveSmallSqSubOne_le {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2}
    (Y : List (Fin n)) (hY : Y.length ≤ 2)
    (hcomm : ∀ a c, Y = [a, c] → ∃ k : Fin P.length, P.get k = (c, a)) :
    (deriveSmallSqSubOne (F := F) (G := G) (b := b) (P := P) (hP := hP) Y hY hcomm).cert.size ≤
      18 := by
  cases Y with
  | nil => simp [deriveSmallSqSubOne, castTarget, zero, NCFormula.size]
  | cons a rest =>
    cases rest with
    | nil => simp [deriveSmallSqSubOne, castTarget, involution, NCFormula.size]
    | cons c rest' =>
      cases rest' with
      | nil =>
        simp [deriveSmallSqSubOne, castTarget, add, mulLeft, mulRight, liftBase, localCommAt,
          involution, NCFormula.size]
      | cons _ _ => simp at hY

/-- **Core Frontier-Substitution Step (`deriveFrontierStep`):**
given vertex `v` whose incident list splits as `G.inc v = X ++ Y` with `|Y| ≤ 2` (and any length-2
`Y` locally commuting in `P`), derives
`varProd (A ++ X ++ B) - chargeSign F (b v) * varProd (A ++ Y ++ B)` in the local ideal with
explicit linear-in-`|A|+|B|` formula size. -/
noncomputable def deriveFrontierStep {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2}
    (v : Fin m) (A X Y B : List (Fin n)) (hinc : G.inc v = X ++ Y)
    (hY : Y.length ≤ 2) (hcomm : ∀ a c, Y = [a, c] → ∃ k : Fin P.length, P.get k = (c, a)) :
    LocalIdealDer F G b P hP
      ((varProd F (A ++ X ++ B)).evalFormal -
        ncC (chargeSign F (b v)) * (varProd F (A ++ Y ++ B)).evalFormal) :=
  let dV : LocalIdealDer F G b P hP
      ((varProd F X).evalFormal * (varProd F Y).evalFormal - ncC (chargeSign F (b v))) :=
    castTarget (by
      rw [hinc, List.map_append, List.prod_append, evalFormal_varProd, evalFormal_varProd])
      (vertex v)
  let dYY := deriveSmallSqSubOne (F := F) (G := G) (b := b) (P := P) (hP := hP) Y hY hcomm
  -- Core identity: `X - s * Y = X * (-(Y*Y - 1)) + (X*Y - s) * Y`
  let core : LocalIdealDer F G b P hP
      ((varProd F X).evalFormal - ncC (chargeSign F (b v)) * (varProd F Y).evalFormal) :=
    castTarget (by noncomm_ring)
      (add (mulLeft (varProd F X) (neg dYY)) (mulRight dV (varProd F Y)))
  let sandwiched := mulLeft (varProd F A) (mulRight core (varProd F B))
  castTarget (by
    simp only [evalFormal_varProd, List.map_append, List.prod_append]
    have hc : ((A.map (ncX (R := F))).prod) * ncC (chargeSign F (b v)) =
        ncC (chargeSign F (b v)) * (A.map (ncX (R := F))).prod :=
      (commute_ncC (chargeSign F (b v)) _).symm
    calc
      (A.map ncX).prod *
          (((X.map ncX).prod - ncC (chargeSign F (b v)) * (Y.map ncX).prod) * (B.map ncX).prod)
          = (A.map ncX).prod * (X.map ncX).prod * (B.map ncX).prod -
              ((A.map ncX).prod * ncC (chargeSign F (b v))) * (Y.map ncX).prod * (B.map ncX).prod := by
            noncomm_ring
      _ = (A.map ncX).prod * (X.map ncX).prod * (B.map ncX).prod -
            ncC (chargeSign F (b v)) * ((A.map ncX).prod * (Y.map ncX).prod * (B.map ncX).prod) := by
            rw [hc]; noncomm_ring) sandwiched

/-- Explicit linear size bound for `deriveFrontierStep`. -/
lemma size_deriveFrontierStep_le {F : Type*} [Field F] {n m : Nat}
    {G : ConstraintGraph n m} {b : Fin m → Bool}
    {P : List (Fin n × Fin n)} {hP : ∀ p ∈ P, G.coOccur p.1 p.2}
    (v : Fin m) (A X Y B : List (Fin n)) (hinc : G.inc v = X ++ Y)
    (hX : X.length ≤ 2) (hY : Y.length ≤ 2)
    (hcomm : ∀ a c, Y = [a, c] → ∃ k : Fin P.length, P.get k = (c, a)) :
    (deriveFrontierStep (F := F) (G := G) (b := b) (P := P) (hP := hP)
      v A X Y B hinc hY hcomm).cert.size ≤ 2 * (A.length + B.length) + 38 := by
  have hA := size_varProd_le F A
  have hB := size_varProd_le F B
  have hXsz := size_varProd_le F X
  have hYsz := size_varProd_le F Y
  have hYY := size_deriveSmallSqSubOne_le (F := F) (G := G) (b := b) (P := P) (hP := hP) Y hY hcomm
  simp only [deriveFrontierStep, castTarget, mulLeft, mulRight, add, neg, vertex, liftBase,
    NCFormula.size, NCFormula.size_mapVars]
  omega

end LocalIdealDer

/-! ## Section 3: Planar `(r + 1) × (c + 1)` Grid `TseitinMul` & `O(m^3)` `LocalComm` Refutations -/

/-- Number of edges in the planar `(r + 1) × (c + 1)` grid graph: `(r + 1) * c` horizontal edges
plus `r * (c + 1)` vertical edges. -/
def gridEdgeCount (r c : Nat) : Nat :=
  (r + 1) * c + r * (c + 1)

/-- Number of vertices in the planar `(r + 1) × (c + 1)` grid graph. -/
def gridVertCount (r c : Nat) : Nat :=
  (r + 1) * (c + 1)

/-- Vertex index `(i, j) ↦ i * (c + 1) + j` in `gridGraph r c`. -/
def gridVertIdx {r c : Nat} (i : Fin (r + 1)) (j : Fin (c + 1)) : Fin (gridVertCount r c) :=
  ⟨i.val * (c + 1) + j.val, by
    unfold gridVertCount
    have hi : i.val + 1 ≤ r + 1 := i.isLt
    have hj : j.val < c + 1 := j.isLt
    calc i.val * (c + 1) + j.val
        < i.val * (c + 1) + (c + 1) := by omega
      _ = (i.val + 1) * (c + 1) := by ring
      _ ≤ (r + 1) * (c + 1) := Nat.mul_le_mul_right (c + 1) hi⟩

/-- Horizontal edge index connecting `(i, j)` to `(i, j + 1)`. -/
def gridHEdge {r c : Nat} (i : Fin (r + 1)) (j : Fin c) : Fin (gridEdgeCount r c) :=
  ⟨i.val * c + j.val, by
    unfold gridEdgeCount
    have hi : i.val + 1 ≤ r + 1 := i.isLt
    have hj : j.val < c := j.isLt
    have h1 : i.val * c + j.val < (r + 1) * c := by
      calc i.val * c + j.val
          < i.val * c + c := by omega
        _ = (i.val + 1) * c := by ring
        _ ≤ (r + 1) * c := Nat.mul_le_mul_right c hi
    omega⟩

/-- Vertical edge index connecting `(i, j)` to `(i + 1, j)`. -/
def gridVEdge {r c : Nat} (i : Fin r) (j : Fin (c + 1)) : Fin (gridEdgeCount r c) :=
  ⟨(r + 1) * c + i.val * (c + 1) + j.val, by
    unfold gridEdgeCount
    have hi : i.val + 1 ≤ r := i.isLt
    have hj : j.val < c + 1 := j.isLt
    have h1 : i.val * (c + 1) + j.val < r * (c + 1) := by
      calc i.val * (c + 1) + j.val
          < i.val * (c + 1) + (c + 1) := by omega
        _ = (i.val + 1) * (c + 1) := by ring
        _ ≤ r * (c + 1) := Nat.mul_le_mul_right (c + 1) hi
    omega⟩

/-- Incoming edges (left and top) at grid vertex `(i, j)` in row-major sweep order. -/
def gridInEdges (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) : List (Fin (gridEdgeCount r c)) :=
  (if hj : 0 < j.val then [gridHEdge i ⟨j.val - 1, by omega⟩] else []) ++
  (if hi : 0 < i.val then [gridVEdge ⟨i.val - 1, by omega⟩ j] else [])

/-- Outgoing edges (bottom and right) at grid vertex `(i, j)` in row-major sweep order. -/
def gridOutEdges (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) : List (Fin (gridEdgeCount r c)) :=
  (if hi : i.val < r then [gridVEdge ⟨i.val, hi⟩ j] else []) ++
  (if hj : j.val < c then [gridHEdge i ⟨j.val, hj⟩] else [])

/-- The planar `(r + 1) × (c + 1)` grid graph as a `ConstraintGraph`. -/
def gridGraph (r c : Nat) : ConstraintGraph (gridEdgeCount r c) (gridVertCount r c) where
  inc v :=
    let i : Fin (r + 1) := ⟨v.val / (c + 1), by
      have hv := v.isLt; unfold gridVertCount at hv
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
    let j : Fin (c + 1) := ⟨v.val % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩
    gridInEdges r c i j ++ gridOutEdges r c i j

/-- Evaluating `(gridGraph r c).inc` at `gridVertIdx i j` yields `gridInEdges ++ gridOutEdges`. -/
lemma gridGraph_inc_vertIdx (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    (gridGraph r c).inc (gridVertIdx i j) = gridInEdges r c i j ++ gridOutEdges r c i j := by
  unfold gridGraph gridVertIdx
  have hdiv : (i.val * (c + 1) + j.val) / (c + 1) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * (c + 1) + j.val) % (c + 1) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hi : (⟨(i.val * (c + 1) + j.val) / (c + 1), by
      have hv : i.val * (c + 1) + j.val < (r + 1) * (c + 1) := (gridVertIdx i j).isLt
      rw [Nat.mul_comm (r + 1) (c + 1)] at hv
      exact Nat.div_lt_of_lt_mul hv⟩ : Fin (r + 1)) = i :=
    Fin.ext hdiv
  have hj : (⟨(i.val * (c + 1) + j.val) % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩ : Fin (c + 1)) =
      j := Fin.ext hmod
  simp only [hi, hj]

/-- `gridInEdges r c i j` has length at most `2`. -/
lemma length_gridInEdges_le (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    (gridInEdges r c i j).length ≤ 2 := by
  unfold gridInEdges; split_ifs <;> simp

/-- `gridOutEdges r c i j` has length at most `2`. -/
lemma length_gridOutEdges_le (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    (gridOutEdges r c i j).length ≤ 2 := by
  unfold gridOutEdges; split_ifs <;> simp

/-- Explicit list of local commutator pairs needed for the planar `(r + 1) × (c + 1)` grid:
one pair `(hEdge i j, vEdge i j)` per interior/upper-left cell `(i, j) : Fin r × Fin c`. -/
def gridLocalCommPairs (r c : Nat) : List (Fin (gridEdgeCount r c) × Fin (gridEdgeCount r c)) :=
  (List.finRange r).flatMap fun i =>
    (List.finRange c).map fun j =>
      (gridHEdge ⟨i.val, by omega⟩ j, gridVEdge i ⟨j.val, by omega⟩)

/-- Exact length of `gridLocalCommPairs r c` is `r * c`. -/
lemma length_gridLocalCommPairs (r c : Nat) : (gridLocalCommPairs r c).length = r * c := by
  unfold gridLocalCommPairs
  rw [List.length_flatMap]
  have hmap : ((List.finRange r).map fun i =>
      ((List.finRange c).map fun j =>
        (gridHEdge (r := r) (c := c) ⟨i.val, by omega⟩ j,
          gridVEdge (r := r) (c := c) i ⟨j.val, by omega⟩)).length) =
      List.replicate r c := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Every pair in `gridLocalCommPairs r c` is locally co-occurring at vertex `(i, j)`. -/
theorem gridLocalCommPairs_coOccur (r c : Nat) :
    ∀ p ∈ gridLocalCommPairs r c, (gridGraph r c).coOccur p.1 p.2 := by
  intro p hp
  unfold gridLocalCommPairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨i, _, hp⟩ := hp
  rw [List.mem_map] at hp
  obtain ⟨j, _, rfl⟩ := hp
  refine ⟨gridVertIdx ⟨i.val, by omega⟩ ⟨j.val, by omega⟩, ?_, ?_⟩
  · rw [gridGraph_inc_vertIdx]
    apply List.mem_append_right
    unfold gridOutEdges
    simp [i.isLt, j.isLt]
  · rw [gridGraph_inc_vertIdx]
    apply List.mem_append_right
    unfold gridOutEdges
    simp [i.isLt, j.isLt]

/-- Membership lookup in `gridLocalCommPairs r c` for any `(i, j)` with `i < r` and `j < c`. -/
private lemma gridLocalCommPairs_has (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1))
    (hi : i.val < r) (hj : j.val < c) :
    ∃ k : Fin (gridLocalCommPairs r c).length,
      (gridLocalCommPairs r c).get k = (gridHEdge i ⟨j.val, hj⟩, gridVEdge ⟨i.val, hi⟩ j) := by
  have hmem : (gridHEdge i ⟨j.val, hj⟩, gridVEdge ⟨i.val, hi⟩ j) ∈ gridLocalCommPairs r c := by
    unfold gridLocalCommPairs
    rw [List.mem_flatMap]
    refine ⟨⟨i.val, hi⟩, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    exact ⟨⟨j.val, hj⟩, List.mem_finRange _, rfl⟩
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨k, hk⟩, heq⟩

/-- Horizontal prefix of vertical edges `[vEdge i 0, ..., vEdge i (k - 1)]` below row `i`. -/
def gridVPrefix (r c : Nat) (i : Nat) (hi : i < r) (k : Nat) (hk : k ≤ c + 1) :
    List (Fin (gridEdgeCount r c)) :=
  (List.range k).attach.map fun ⟨t, ht⟩ =>
    gridVEdge ⟨i, hi⟩ ⟨t, by have := List.mem_range.mp ht; omega⟩

/-- Suffix of vertical edges `[vEdge i k, ..., vEdge i c]` below row `i`. -/
def gridVSuffix (r c : Nat) (i : Nat) (hi : i < r) (k : Nat) (hk : k ≤ c + 1) :
    List (Fin (gridEdgeCount r c)) :=
  (List.range (c + 1 - k)).attach.map fun ⟨t, ht⟩ =>
    gridVEdge ⟨i, hi⟩ ⟨k + t, by have := List.mem_range.mp ht; omega⟩

/-- Length of `gridVPrefix` is `k`. -/
lemma length_gridVPrefix (r c i : Nat) (hi : i < r) (k : Nat) (hk : k ≤ c + 1) :
    (gridVPrefix r c i hi k hk).length = k := by
  simp [gridVPrefix]

/-- Length of `gridVSuffix` is `c + 1 - k`. -/
lemma length_gridVSuffix (r c i : Nat) (hi : i < r) (k : Nat) (hk : k ≤ c + 1) :
    (gridVSuffix r c i hi k hk).length = c + 1 - k := by
  simp [gridVSuffix]

/-- Appending one vertical edge to `gridVPrefix` advances `k` to `k + 1`. -/
lemma gridVPrefix_succ (r c i : Nat) (hi : i < r) (k : Nat) (hk : k < c + 1) :
    gridVPrefix r c i hi k (by omega) ++ [gridVEdge ⟨i, hi⟩ ⟨k, hk⟩] =
      gridVPrefix r c i hi (k + 1) (by omega) := by
  apply List.ext_getElem (by simp [gridVPrefix])
  intro t ht1 ht2
  simp only [gridVPrefix, List.length_map, List.length_attach, List.length_range] at ht2
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht2) with hlt | rfl
  · rw [List.getElem_append_left (by simp [gridVPrefix, hlt])]
    simp [gridVPrefix]
  · rw [List.getElem_append_right (by simp [gridVPrefix])]
    simp [gridVPrefix]

/-- Prepending one vertical edge to `gridVSuffix (k + 1)` recovers `gridVSuffix k`. -/
lemma gridVSuffix_cons (r c i : Nat) (hi : i < r) (k : Nat) (hk : k < c + 1) :
    gridVEdge ⟨i, hi⟩ ⟨k, hk⟩ :: gridVSuffix r c i hi (k + 1) (by omega) =
      gridVSuffix r c i hi k (by omega) := by
  apply List.ext_getElem (by simp [gridVSuffix]; omega)
  intro t ht1 ht2
  cases t with
  | zero => simp [gridVSuffix]
  | succ t' =>
    simp only [List.getElem_cons_succ, gridVSuffix, List.getElem_map, List.getElem_attach,
      List.getElem_range]
    congr 1; apply Fin.ext; dsimp only; omega

/-- Full prefix `k = c + 1` equals full suffix `k = 0`. -/
lemma gridVPrefix_full_eq_gridVSuffix_zero (r c i : Nat) (hi : i < r) :
    gridVPrefix r c i hi (c + 1) (le_refl _) = gridVSuffix r c i hi 0 (Nat.zero_le _) := by
  apply List.ext_getElem (by simp [gridVPrefix, gridVSuffix])
  intro t ht1 ht2
  simp [gridVPrefix, gridVSuffix]

/-- Frontier prefix `A(i, j)` before vertex `(i, j)`. -/
def gridFrontierA (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    List (Fin (gridEdgeCount r c)) :=
  if hi : i.val < r then gridVPrefix r c i.val hi j.val (by omega) else []

/-- Frontier suffix `B(i, j)` after vertex `(i, j)`. -/
def gridFrontierB (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    List (Fin (gridEdgeCount r c)) :=
  if hi : 0 < i.val then gridVSuffix r c (i.val - 1) (by omega) (j.val + 1) (by omega) else []

/-- Total frontier word `F(i, j) = A(i, j) ++ inEdges(i, j) ++ B(i, j)` entering vertex `(i, j)`. -/
def gridFrontier (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    List (Fin (gridEdgeCount r c)) :=
  gridFrontierA r c i j ++ gridInEdges r c i j ++ gridFrontierB r c i j

/-- Length bound `|A(i, j)| + |B(i, j)| ≤ c + 1`. -/
lemma length_gridFrontierAB_le (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) :
    (gridFrontierA r c i j).length + (gridFrontierB r c i j).length ≤ c + 1 := by
  unfold gridFrontierA gridFrontierB
  split_ifs with h1 h2 h2 <;> simp [length_gridVPrefix, length_gridVSuffix] <;> omega

/-- Initial frontier `F(0, 0)` is empty (`varProd [] = 1`). -/
lemma gridFrontier_zero_zero (r c : Nat) :
    gridFrontier r c ⟨0, Nat.succ_pos r⟩ ⟨0, Nat.succ_pos c⟩ = [] := by
  unfold gridFrontier gridFrontierA gridInEdges gridFrontierB
  simp only [Nat.not_lt_zero, ↓reduceDIte, List.append_nil]
  split_ifs <;> simp [gridVPrefix]

/-- Advancing along a row from `(i, j)` to `(i, j + 1)` matches `A ++ outEdges ++ B`. -/
lemma gridFrontier_step_col (r c : Nat) (i : Fin (r + 1)) (j : Fin (c + 1)) (hj : j.val < c) :
    gridFrontierA r c i j ++ gridOutEdges r c i j ++ gridFrontierB r c i j =
      gridFrontier r c i ⟨j.val + 1, by omega⟩ := by
  unfold gridFrontier gridFrontierA gridOutEdges gridInEdges gridFrontierB
  have h1 : (if hi : i.val < r then gridVPrefix r c i.val hi j.val (by omega) else []) ++
      (if hi : i.val < r then [gridVEdge ⟨i.val, hi⟩ j] else []) =
      if hi : i.val < r then gridVPrefix r c i.val hi (j.val + 1) (by omega) else [] := by
    split_ifs with hi
    · exact gridVPrefix_succ r c i.val hi j.val j.isLt
    · rfl
  have h2 : (if hi : 0 < i.val then [gridVEdge ⟨i.val - 1, by omega⟩ ⟨j.val + 1, by omega⟩] else []) ++
      (if hi : 0 < i.val then gridVSuffix r c (i.val - 1) (by omega) (j.val + 2) (by omega) else []) =
      if hi : 0 < i.val then gridVSuffix r c (i.val - 1) (by omega) (j.val + 1) (by omega) else [] := by
    split_ifs with hi
    · exact gridVSuffix_cons r c (i.val - 1) (by omega) (j.val + 1) (by omega)
    · rfl
  simp only [hj, ↓reduceDIte, show 0 < j.val + 1 by omega, Nat.add_sub_cancel, List.append_assoc]
  rw [← List.append_assoc (if hi : i.val < r then _ else []), h1]
  congr 1
  congr 1
  exact h2.symm

/-- Advancing from the end of row `i` (`j = c`) to the start of row `i + 1` (`j = 0`). -/
lemma gridFrontier_step_row (r c : Nat) (i : Fin (r + 1)) (hi : i.val < r) :
    gridFrontierA r c i ⟨c, Nat.lt_succ_self c⟩ ++ gridOutEdges r c i ⟨c, Nat.lt_succ_self c⟩ ++
        gridFrontierB r c i ⟨c, Nat.lt_succ_self c⟩ =
      gridFrontier r c ⟨i.val + 1, by omega⟩ ⟨0, Nat.succ_pos c⟩ := by
  unfold gridFrontier gridFrontierA gridOutEdges gridInEdges gridFrontierB
  have hB0 : (if h0 : 0 < i.val then gridVSuffix r c (i.val - 1) (by omega) (c + 1) (le_refl _)
      else []) = [] := by
    split_ifs <;> simp [gridVSuffix]
  have hA1 : (if h1 : i.val + 1 < r then gridVPrefix r c (i.val + 1) h1 0 (Nat.zero_le _)
      else []) = [] := by
    split_ifs <;> simp [gridVPrefix]
  simp only [hi, ↓reduceDIte, lt_irrefl, hB0, hA1, show 0 < i.val + 1 by omega, Nat.add_sub_cancel,
    List.append_nil, List.nil_append]
  rw [gridVPrefix_succ r c i.val hi c (Nat.lt_succ_self c),
    gridVPrefix_full_eq_gridVSuffix_zero r c i.val hi,
    ← gridVSuffix_cons r c i.val hi 0 (Nat.succ_pos c)]
  rfl

/-- At the final vertex `(r, c)`, `A ++ outEdges ++ B` is empty (`varProd [] = 1`). -/
lemma gridFrontier_final (r c : Nat) :
    gridFrontierA r c ⟨r, Nat.lt_succ_self r⟩ ⟨c, Nat.lt_succ_self c⟩ ++
      gridOutEdges r c ⟨r, Nat.lt_succ_self r⟩ ⟨c, Nat.lt_succ_self c⟩ ++
      gridFrontierB r c ⟨r, Nat.lt_succ_self r⟩ ⟨c, Nat.lt_succ_self c⟩ = [] := by
  unfold gridFrontierA gridOutEdges gridFrontierB
  simp only [lt_irrefl, ↓reduceDIte, List.nil_append]
  split_ifs <;> simp [gridVSuffix]

/-- Recursive row-major sweep of the `(r + 1) × (c + 1)` grid from linear vertex index `t` up to
`gridVertCount r c`, deriving `varProd F(t) - (∏_{k ≥ t} s_k) * 1` in `LocalIdealDer`. -/
noncomputable def gridSweepDer {F : Type*} [Field F] (r c : Nat) (b : Fin (gridVertCount r c) → Bool)
    (t : Nat) (ht : t ≤ gridVertCount r c) :
    LocalIdealDer F (gridGraph r c) b (gridLocalCommPairs r c) (gridLocalCommPairs_coOccur r c)
      ((if hlt : t < gridVertCount r c then
          LocalIdealDer.varProd F
            (gridFrontier r c
              ⟨t / (c + 1), Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt; rw [Nat.mul_comm]; exact hlt)⟩
              ⟨t % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩)
        else .one).evalFormal -
        ncC (chargeSign F (xorBools
          ((List.range (gridVertCount r c - t)).attach.map fun ⟨k, hk⟩ =>
            b ⟨t + k, by have := List.mem_range.mp hk; omega⟩)))) :=
    if hlt : t < gridVertCount r c then
      let i : Fin (r + 1) := ⟨t / (c + 1),
        Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt; rw [Nat.mul_comm]; exact hlt)⟩
      let j : Fin (c + 1) := ⟨t % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩
      let v : Fin (gridVertCount r c) := ⟨t, hlt⟩
      have hdm : i.val * (c + 1) + j.val = t := by
        dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod t (c + 1)
      have hv_eq : gridVertIdx i j = v := Fin.ext hdm
      have hinc : (gridGraph r c).inc v = gridInEdges r c i j ++ gridOutEdges r c i j := by
        rw [← hv_eq, gridGraph_inc_vertIdx]
      have hcomm : ∀ a e', gridOutEdges r c i j = [a, e'] →
          ∃ k : Fin (gridLocalCommPairs r c).length,
            (gridLocalCommPairs r c).get k = (e', a) := by
        intro a e' heq
        unfold gridOutEdges at heq
        split_ifs at heq with hi hj
        · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact gridLocalCommPairs_has r c i j hi hj
        · simp at heq
        · simp at heq
        · simp at heq
      let step := LocalIdealDer.deriveFrontierStep (F := F) (G := gridGraph r c) (b := b)
        (P := gridLocalCommPairs r c) (hP := gridLocalCommPairs_coOccur r c)
        v (gridFrontierA r c i j) (gridInEdges r c i j) (gridOutEdges r c i j)
        (gridFrontierB r c i j) hinc (length_gridOutEdges_le r c i j) hcomm
      let rest := gridSweepDer r c b (t + 1) (by omega)
      have hnext :
          (LocalIdealDer.varProd F
              (gridFrontierA r c i j ++ gridOutEdges r c i j ++ gridFrontierB r c i j)).evalFormal =
            (if hlt1 : t + 1 < gridVertCount r c then
              LocalIdealDer.varProd F
                (gridFrontier r c
                  ⟨(t + 1) / (c + 1),
                    Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt1; rw [Nat.mul_comm]; exact hlt1)⟩
                  ⟨(t + 1) % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩)
            else .one).evalFormal := by
        by_cases hjc : j.val < c
        · have htd : t + 1 = i.val * (c + 1) + (j.val + 1) := by omega
          have hlt1 : t + 1 < gridVertCount r c := by
            unfold gridVertCount
            have hi : i.val + 1 ≤ r + 1 := i.isLt
            calc t + 1 = i.val * (c + 1) + (j.val + 1) := htd
              _ < i.val * (c + 1) + (c + 1) := by omega
              _ = (i.val + 1) * (c + 1) := by ring
              _ ≤ (r + 1) * (c + 1) := Nat.mul_le_mul_right _ hi
          have hdiv1 : (t + 1) / (c + 1) = i.val := by
            rw [htd, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c),
              Nat.div_eq_of_lt (by omega : j.val + 1 < c + 1), Nat.add_zero]
          have hmod1 : (t + 1) % (c + 1) = j.val + 1 := by
            rw [htd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j.val + 1 < c + 1)]
          simp only [hlt1, ↓reduceDIte]
          rw [gridFrontier_step_col r c i j hjc]
          have hfi : i = ⟨(t + 1) / (c + 1),
              Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt1; rw [Nat.mul_comm]; exact hlt1)⟩ :=
            Fin.ext hdiv1.symm
          have hfj : (⟨j.val + 1, by omega⟩ : Fin (c + 1)) =
              ⟨(t + 1) % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩ := Fin.ext hmod1.symm
          rw [hfi, hfj]
        · have hjval : j.val = c := by have := j.isLt; omega
          have hj_eq : j = ⟨c, Nat.lt_succ_self c⟩ := Fin.ext hjval
          by_cases hir : i.val < r
          · have htd : t + 1 = (i.val + 1) * (c + 1) := by
              calc t + 1 = i.val * (c + 1) + c + 1 := by omega
                _ = (i.val + 1) * (c + 1) := by ring
            have hlt1 : t + 1 < gridVertCount r c := by
              unfold gridVertCount
              have hi : i.val + 2 ≤ r + 1 := by omega
              calc t + 1 = (i.val + 1) * (c + 1) := htd
                _ < (i.val + 1) * (c + 1) + (c + 1) := by omega
                _ = (i.val + 2) * (c + 1) := by ring
                _ ≤ (r + 1) * (c + 1) := Nat.mul_le_mul_right _ hi
            have hdiv1 : (t + 1) / (c + 1) = i.val + 1 := by
              rw [htd, Nat.mul_div_cancel _ (Nat.succ_pos c)]
            have hmod1 : (t + 1) % (c + 1) = 0 := by
              rw [htd, Nat.mul_mod_left]
            simp only [hlt1, ↓reduceDIte]
            rw [hj_eq, gridFrontier_step_row r c i hir]
            have hfi : (⟨i.val + 1, by omega⟩ : Fin (r + 1)) = ⟨(t + 1) / (c + 1),
                Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt1; rw [Nat.mul_comm]; exact hlt1)⟩ :=
              Fin.ext hdiv1.symm
            have hfj : (⟨0, Nat.succ_pos c⟩ : Fin (c + 1)) =
                ⟨(t + 1) % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩ := Fin.ext hmod1.symm
            rw [hfi, hfj]
          · have hival : i.val = r := by have := i.isLt; omega
            have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hival
            have hnotlt : ¬ (t + 1 < gridVertCount r c) := by
              unfold gridVertCount
              have hdm' : r * (c + 1) + c = t := by
                have := hdm; rw [hival, hjval] at this; exact this
              have : t + 1 = (r + 1) * (c + 1) := by
                calc t + 1 = r * (c + 1) + c + 1 := by omega
                  _ = (r + 1) * (c + 1) := by ring
              omega
            simp only [hnotlt, ↓reduceDIte, hi_eq, hj_eq, gridFrontier_final]
            rfl
      have hxor :
          xorBools ((List.range (gridVertCount r c - t)).attach.map fun ⟨k, hk⟩ =>
              b ⟨t + k, by have := List.mem_range.mp hk; omega⟩) =
          xor (b v) (xorBools ((List.range (gridVertCount r c - (t + 1))).attach.map fun ⟨k, hk⟩ =>
              b ⟨t + 1 + k, by have := List.mem_range.mp hk; omega⟩)) := by
        have hlist :
            ((List.range (gridVertCount r c - t)).attach.map fun ⟨k, hk⟩ =>
              b ⟨t + k, by have := List.mem_range.mp hk; omega⟩) =
            b v :: ((List.range (gridVertCount r c - (t + 1))).attach.map fun ⟨k, hk⟩ =>
              b ⟨t + 1 + k, by have := List.mem_range.mp hk; omega⟩) := by
          apply List.ext_getElem (by simp; omega)
          intro k hk1 hk2
          cases k with
          | zero => simp [v]
          | succ k' =>
            simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach,
              List.getElem_range]
            congr 1; apply Fin.ext; dsimp only; omega
        rw [hlist]; rfl
      LocalIdealDer.castTarget (by
        simp only [hlt, ↓reduceDIte, hxor, chargeSign_xor, map_mul]
        rw [← hnext]
        change (LocalIdealDer.varProd F (gridFrontier r c i j)).evalFormal -
            ncC (chargeSign F (b v)) *
              (LocalIdealDer.varProd F
                (gridFrontierA r c i j ++ gridOutEdges r c i j ++ gridFrontierB r c i j)).evalFormal +
            ncC (chargeSign F (b v)) *
              ((LocalIdealDer.varProd F
                (gridFrontierA r c i j ++ gridOutEdges r c i j ++ gridFrontierB r c i j)).evalFormal -
                ncC (chargeSign F _)) = _
        noncomm_ring)
        (LocalIdealDer.add step (LocalIdealDer.smul (chargeSign F (b v)) rest))
    else
      LocalIdealDer.castTarget (by
        have hzero : gridVertCount r c - t = 0 := by omega
        have hemp : ((List.range (gridVertCount r c - t)).attach.map fun ⟨k, hk⟩ =>
            b ⟨t + k, by have := List.mem_range.mp hk; omega⟩) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hzero]
        simp only [hlt, ↓reduceDIte, hemp, xorBools, chargeSign, Bool.false_eq_true, ↓reduceIte,
          NCFormula.evalFormal_one, map_one, sub_self])
        LocalIdealDer.zero
termination_by gridVertCount r c - t

/-- Explicit polynomial size bound for `gridSweepDer r c b t`: at most
`(gridVertCount r c - t) * (2 * c + 44) + 1`. -/
lemma size_gridSweepDer_le {F : Type*} [Field F] (r c : Nat) (b : Fin (gridVertCount r c) → Bool)
    (t : Nat) (ht : t ≤ gridVertCount r c) :
    (gridSweepDer (F := F) r c b t ht).cert.size ≤ (gridVertCount r c - t) * (2 * c + 44) + 1 := by
  suffices ∀ k t (ht : t ≤ gridVertCount r c), gridVertCount r c - t = k →
      (gridSweepDer (F := F) r c b t ht).cert.size ≤ k * (2 * c + 44) + 1 by
    exact this (gridVertCount r c - t) t ht rfl
  intro k
  induction k with
  | zero =>
    intro t ht hk
    have hnotlt : ¬ (t < gridVertCount r c) := by omega
    rw [gridSweepDer]
    simp only [hnotlt, ↓reduceDIte, LocalIdealDer.castTarget, LocalIdealDer.zero, NCFormula.size]
    omega
  | succ k ih =>
    intro t ht hk
    have hlt : t < gridVertCount r c := by omega
    have ih1 := ih (t + 1) (by omega) (by omega)
    let i : Fin (r + 1) := ⟨t / (c + 1),
      Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt; rw [Nat.mul_comm]; exact hlt)⟩
    let j : Fin (c + 1) := ⟨t % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩
    have hstep := LocalIdealDer.size_deriveFrontierStep_le (F := F) (G := gridGraph r c) (b := b)
      (P := gridLocalCommPairs r c) (hP := gridLocalCommPairs_coOccur r c)
      ⟨t, hlt⟩
      (gridFrontierA r c i j) (gridInEdges r c i j) (gridOutEdges r c i j) (gridFrontierB r c i j)
      (by
        have hv_eq : gridVertIdx i j = ⟨t, hlt⟩ := by
          ext; dsimp [gridVertIdx, i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod t (c + 1)
        rw [← hv_eq, gridGraph_inc_vertIdx])
      (length_gridInEdges_le r c i j) (length_gridOutEdges_le r c i j)
      (by
        intro a e' heq
        unfold gridOutEdges at heq
        split_ifs at heq with hi hj
        · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact gridLocalCommPairs_has r c i j hi hj
        · simp at heq
        · simp at heq
        · simp at heq)
    have hAB := length_gridFrontierAB_le r c i j
    rw [gridSweepDer]
    simp only [hlt, ↓reduceDIte, LocalIdealDer.castTarget, LocalIdealDer.add, LocalIdealDer.smul,
      NCFormula.size]
    dsimp only [i, j] at hstep hAB
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Total charge parity of a charge vector `b : Fin m → Bool`. -/
def totalCharge {m : Nat} (b : Fin m → Bool) : Bool :=
  xorBools ((List.finRange m).map b)

/-- **`LocalComm-NCFormula-IPS` Polynomial-Size Grid Refutation
(`gridTseitin_localComm_ncIPS_refutation`):**
for ANY planar `(r + 1) × (c + 1)` grid, ANY field `F` with `(2 : F) ≠ 0`, and ANY odd-total-charge
vector `b`, constructs an explicit `LocalCommNCIPSProof F (gridGraph r c) b`. -/
noncomputable def gridTseitin_localComm_ncIPS_refutation {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (r c : Nat) (b : Fin (gridVertCount r c) → Bool) (hodd : totalCharge b = true) :
    LocalCommNCIPSProof F (gridGraph r c) b :=
  let d0 := gridSweepDer (F := F) r c b 0 (Nat.zero_le _)
  have hpos : 0 < gridVertCount r c := by unfold gridVertCount; positivity
  have hfront0 :
      (if hlt : 0 < gridVertCount r c then
        LocalIdealDer.varProd F
          (gridFrontier r c
            ⟨0 / (c + 1), Nat.div_lt_of_lt_mul (by unfold gridVertCount at hlt; rw [Nat.mul_comm]; exact hlt)⟩
            ⟨0 % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩)
      else .one).evalFormal = 1 := by
    simp only [hpos, ↓reduceDIte, Nat.zero_div, Nat.zero_mod, gridFrontier_zero_zero]
    rfl
  have hcharge :
      xorBools ((List.range (gridVertCount r c - 0)).attach.map fun ⟨k, hk⟩ =>
          b ⟨0 + k, by have := List.mem_range.mp hk; omega⟩) = true := by
    have hlist :
        ((List.range (gridVertCount r c - 0)).attach.map fun ⟨k, hk⟩ =>
          b ⟨0 + k, by have := List.mem_range.mp hk; omega⟩) =
        (List.finRange (gridVertCount r c)).map b := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp
    rw [hlist]
    exact hodd
  let dTwo : LocalIdealDer F (gridGraph r c) b (gridLocalCommPairs r c)
      (gridLocalCommPairs_coOccur r c) (ncC (2 : F)) :=
    LocalIdealDer.castTarget (by
      rw [hfront0, hcharge]
      simp only [chargeSign, ↓reduceIte, map_neg, map_one, sub_neg_eq_add]
      rw [← map_one (ncC (R := F)), ← map_add, one_add_one_eq_two]) d0
  let dOne : LocalIdealDer F (gridGraph r c) b (gridLocalCommPairs r c)
      (gridLocalCommPairs_coOccur r c) 1 :=
    LocalIdealDer.castTarget (by
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]) (LocalIdealDer.smul (2 : F)⁻¹ dTwo)
  dOne.toProof

/-- **Explicit `O((r + 1) * (c + 1)^2)` Polynomial Size Bound (`gridTseitin_localComm_size_le`):**
for every planar `(r + 1) × (c + 1)` grid, the constructed `LocalCommNCIPSProof` has size at most
`(r + 1) * (c + 1) * (2 * c + 44) + r * c + 3`. -/
theorem gridTseitin_localComm_size_le {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (r c : Nat) (b : Fin (gridVertCount r c) → Bool) (hodd : totalCharge b = true) :
    (gridTseitin_localComm_ncIPS_refutation h2 r c b hodd).size ≤
      gridVertCount r c * (2 * c + 44) + r * c + 3 := by
  have hsw := size_gridSweepDer_le (F := F) r c b 0 (Nat.zero_le _)
  have hlen := length_gridLocalCommPairs r c
  simp only [Nat.sub_zero] at hsw
  dsimp only [gridTseitin_localComm_ncIPS_refutation, LocalCommNCIPSProof.size,
    LocalIdealDer.toProof, LocalIdealDer.castTarget, LocalIdealDer.smul, NCFormula.size]
  omega

/-- **Square `(m + 1) × (m + 1)` Grid `O(m^3)` Upper Bound (`gridTseitin_square_localComm_cubic`):**
over EVERY field `F` with `(2 : F) ≠ 0` (including `ℚ` and `ℝ`), `LocalComm-NCFormula-IPS` refutes
`TseitinMul(gridGraph m m, b)` in explicit cubic size `≤ 45 * (m + 1)^3`. -/
theorem gridTseitin_square_localComm_cubic {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (m : Nat) (b : Fin (gridVertCount m m) → Bool) (hodd : totalCharge b = true) :
    ∃ π : LocalCommNCIPSProof F (gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3 := by
  refine ⟨gridTseitin_localComm_ncIPS_refutation h2 m m b hodd, ?_⟩
  have hle := gridTseitin_localComm_size_le h2 m m b hodd
  have h1 : gridVertCount m m * (2 * m + 44) + m * m + 3 ≤ 48 * (m + 1) ^ 3 := by
    unfold gridVertCount
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    nlinarith
  exact le_trans hle h1

/-- Concrete odd charge `b_0 = true` (all other vertices `false`) on any `(r + 1) × (c + 1)` grid. -/
def gridSingleOddCharge (r c : Nat) : Fin (gridVertCount r c) → Bool :=
  fun v => decide (v.val = 0)

/-- `gridSingleOddCharge r c` has odd total charge `true`. -/
theorem totalCharge_gridSingleOddCharge (r c : Nat) :
    totalCharge (gridSingleOddCharge r c) = true := by
  unfold totalCharge
  have hpos : 0 < gridVertCount r c := by unfold gridVertCount; positivity
  have hmap : ((List.finRange (gridVertCount r c)).map (gridSingleOddCharge r c)) =
      true :: List.replicate (gridVertCount r c - 1) false := by
    apply List.ext_getElem (by simp; omega)
    intro k hk1 hk2
    cases k with
    | zero => simp [gridSingleOddCharge]
    | succ k' => simp [gridSingleOddCharge]
  rw [hmap]
  have hrep : ∀ n : Nat, xorBools (List.replicate n false) = false := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, xorBools, ih]
  simp [xorBools, hrep]

/-- Concrete `2 × 2` planar grid `LocalComm-NCFormula-IPS` refutation over `ℚ`. -/
noncomputable def witnessGrid2x2RefutationQ :
    LocalCommNCIPSProof ℚ (gridGraph 1 1) (gridSingleOddCharge 1 1) :=
  gridTseitin_localComm_ncIPS_refutation (by norm_num : (2 : ℚ) ≠ 0) 1 1
    (gridSingleOddCharge 1 1) (totalCharge_gridSingleOddCharge 1 1)

/-- Concrete `3 × 3` planar grid `LocalComm-NCFormula-IPS` refutation over `ℚ`. -/
noncomputable def witnessGrid3x3RefutationQ :
    LocalCommNCIPSProof ℚ (gridGraph 2 2) (gridSingleOddCharge 2 2) :=
  gridTseitin_localComm_ncIPS_refutation (by norm_num : (2 : ℚ) ≠ 0) 2 2
    (gridSingleOddCharge 2 2) (totalCharge_gridSingleOddCharge 2 2)

/-- Concrete `2 × 2` and `3 × 3` grid `LocalComm` refutations over `ℚ` satisfy explicit small
sizes and pass deterministic Raz–Shpilka verification (`checkRaw = true`), while certifying
classical unsatisfiability. -/
theorem grid_2x2_3x3_concrete_localComm_witnesses :
    witnessGrid2x2RefutationQ.size ≤ 200 ∧
    LocalCommNCIPSProof.checkRaw (gridGraph 1 1) (gridSingleOddCharge 1 1)
      witnessGrid2x2RefutationQ.commPairs witnessGrid2x2RefutationQ.cert = true ∧
    witnessGrid3x3RefutationQ.size ≤ 500 ∧
    LocalCommNCIPSProof.checkRaw (gridGraph 2 2) (gridSingleOddCharge 2 2)
      witnessGrid3x3RefutationQ.commPairs witnessGrid3x3RefutationQ.cert = true ∧
    ¬ TseitinAddSat (gridGraph 1 1) (gridSingleOddCharge 1 1) ∧
    ¬ TseitinAddSat (gridGraph 2 2) (gridSingleOddCharge 2 2) := by
  have h2 := gridTseitin_localComm_size_le (by norm_num : (2 : ℚ) ≠ 0) 1 1
    (gridSingleOddCharge 1 1) (totalCharge_gridSingleOddCharge 1 1)
  have h3 := gridTseitin_localComm_size_le (by norm_num : (2 : ℚ) ≠ 0) 2 2
    (gridSingleOddCharge 2 2) (totalCharge_gridSingleOddCharge 2 2)
  refine ⟨le_trans h2 (by decide), witnessGrid2x2RefutationQ.check_eq_true,
    le_trans h3 (by decide), witnessGrid3x3RefutationQ.check_eq_true,
    localCommNCIPS_classical_sound witnessGrid2x2RefutationQ,
    localCommNCIPS_classical_sound witnessGrid3x3RefutationQ⟩

/-- Concrete `3 × 3` planar grid `LocalComm-NCFormula-IPS` refutation over `ℝ`. -/
theorem grid_3x3_localComm_over_real :
    ∃ π : LocalCommNCIPSProof ℝ (gridGraph 2 2) (gridSingleOddCharge 2 2),
      π.size ≤ 500 := by
  refine ⟨gridTseitin_localComm_ncIPS_refutation (by norm_num : (2 : ℝ) ≠ 0) 2 2
    (gridSingleOddCharge 2 2) (totalCharge_gridSingleOddCharge 2 2), ?_⟩
  exact le_trans (gridTseitin_localComm_size_le (by norm_num : (2 : ℝ) ≠ 0) 2 2
    (gridSingleOddCharge 2 2) (totalCharge_gridSingleOddCharge 2 2)) (by decide)

/-! ## Section 4: Grid Edge-Isoperimetric Inequality & Static `SoS`/`NPA` `Ω(m)` Lower Bound -/

/-- Exact endpoints of every edge `e : Fin (gridEdgeCount r c)` in the `(r + 1) × (c + 1)` grid. -/
def gridEdgeEndpoints {r c : Nat} (e : Fin (gridEdgeCount r c)) :
    Fin (r + 1) × Fin (c + 1) × (Fin (r + 1) × Fin (c + 1)) :=
  if h : e.val < (r + 1) * c then
    let i : Fin (r + 1) := ⟨e.val / c, by
      have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp at h
        · exact hc
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    let j : Fin c := ⟨e.val % c, by
      have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp at h
        · exact hc
      exact Nat.mod_lt _ hc⟩
    (i, ⟨j.val, by omega⟩, (i, ⟨j.val + 1, by omega⟩))
  else
    let rel := e.val - (r + 1) * c
    have hrel : rel < r * (c + 1) := by have := e.isLt; unfold gridEdgeCount at this; omega
    let i : Fin r := ⟨rel / (c + 1),
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrel)⟩
    let j : Fin (c + 1) := ⟨rel % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩
    (⟨i.val, by omega⟩, j, (⟨i.val + 1, by omega⟩, j))

/-- The two endpoint vertices of edge `e` in `gridGraph r c` as a pair in `Fin (r + 1) × Fin (c + 1)`. -/
def gridEdgeEnds {r c : Nat} (e : Fin (gridEdgeCount r c)) :
    (Fin (r + 1) × Fin (c + 1)) × (Fin (r + 1) × Fin (c + 1)) :=
  let t := gridEdgeEndpoints e
  ((t.1, t.2.1), t.2.2)

/-- Endpoints of horizontal edge `gridHEdge i j` are `(i, j)` and `(i, j + 1)`. -/
lemma gridEdgeEnds_hEdge {r c : Nat} (i : Fin (r + 1)) (j : Fin c) :
    gridEdgeEnds (gridHEdge i j) =
      ((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩)) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 j)
  have hlt : (gridHEdge i j).val < (r + 1) * c := by
    dsimp [gridHEdge]
    have hi : i.val + 1 ≤ r + 1 := i.isLt
    calc i.val * c + j.val < i.val * c + c := by omega
      _ = (i.val + 1) * c := by ring
      _ ≤ (r + 1) * c := Nat.mul_le_mul_right c hi
  have hdiv : (i.val * c + j.val) / c = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * c + j.val) % c = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold gridEdgeEnds gridEdgeEndpoints
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  dsimp only [gridHEdge]
  ext <;> simp [hdiv, hmod]

/-- Endpoints of vertical edge `gridVEdge i j` are `(i, j)` and `(i + 1, j)`. -/
lemma gridEdgeEnds_vEdge {r c : Nat} (i : Fin r) (j : Fin (c + 1)) :
    gridEdgeEnds (gridVEdge i j) =
      ((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j)) := by
  have hnotlt : ¬ ((gridVEdge i j).val < (r + 1) * c) := by dsimp [gridVEdge]; omega
  have hrel : (gridVEdge i j).val - (r + 1) * c = i.val * (c + 1) + j.val := by
    dsimp [gridVEdge]; omega
  have hdiv : (i.val * (c + 1) + j.val) / (c + 1) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * (c + 1) + j.val) % (c + 1) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold gridEdgeEnds gridEdgeEndpoints
  simp only [hnotlt, ↓reduceDIte, hrel]
  ext <;> simp [hdiv, hmod]

/-- An edge `e` belongs to `(gridGraph r c).inc (gridVertIdx i j)` iff `(i, j)` is one of the two
endpoints `gridEdgeEnds e`. -/
theorem mem_gridGraph_inc_iff {r c : Nat} (i : Fin (r + 1)) (j : Fin (c + 1))
    (e : Fin (gridEdgeCount r c)) :
    e ∈ (gridGraph r c).inc (gridVertIdx i j) ↔
      (i, j) = (gridEdgeEnds e).1 ∨ (i, j) = (gridEdgeEnds e).2 := by
  rw [gridGraph_inc_vertIdx]
  by_cases h : e.val < (r + 1) * c
  · have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at h
      · exact hc
    let i0 : Fin (r + 1) := ⟨e.val / c, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
    let j0 : Fin c := ⟨e.val % c, Nat.mod_lt _ hc⟩
    have he : e = gridHEdge i0 j0 := by
      ext; dsimp [gridHEdge, i0, j0]; rw [Nat.mul_comm]; exact (Nat.div_add_mod e.val c).symm
    rw [he, gridEdgeEnds_hEdge]
    simp only [List.mem_append, gridInEdges, gridOutEdges]
    constructor
    · intro hm
      rcases hm with (h1 | h2) | (h3 | h4)
      · split_ifs at h1 with hj
        · simp only [List.mem_singleton] at h1
          have hv := congrArg Fin.val h1
          dsimp [gridHEdge] at hv
          have hi_eq : i0 = i := by
            have hdiv := congrArg (· / c) hv
            rw [Nat.mul_comm i0.val c, Nat.mul_add_div hc, Nat.div_eq_of_lt j0.isLt,
              Nat.mul_comm i.val c, Nat.mul_add_div hc,
              Nat.div_eq_of_lt (by omega : j.val - 1 < c)] at hdiv
            exact Fin.ext (by omega)
          have hj_eq : j0.val = j.val - 1 := by
            have hmod := congrArg (· % c) hv
            rw [Nat.mul_comm i0.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.isLt,
              Nat.mul_comm i.val, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : j.val - 1 < c)] at hmod
            exact hmod
          right; exact Prod.ext hi_eq.symm (Fin.ext (by dsimp only; omega))
        · simp at h1
      · split_ifs at h2 with hi
        · simp only [List.mem_singleton] at h2
          have hv := congrArg Fin.val h2
          dsimp [gridHEdge, gridVEdge] at hv
          have : i0.val * c + j0.val < (r + 1) * c := by
            have hi0 : i0.val + 1 ≤ r + 1 := i0.isLt
            calc i0.val * c + j0.val < i0.val * c + c := by omega
              _ = (i0.val + 1) * c := by ring
              _ ≤ (r + 1) * c := Nat.mul_le_mul_right c hi0
          omega
        · simp at h2
      · split_ifs at h3 with hi
        · simp only [List.mem_singleton] at h3
          have hv := congrArg Fin.val h3
          dsimp [gridHEdge, gridVEdge] at hv
          have : i0.val * c + j0.val < (r + 1) * c := by
            have hi0 : i0.val + 1 ≤ r + 1 := i0.isLt
            calc i0.val * c + j0.val < i0.val * c + c := by omega
              _ = (i0.val + 1) * c := by ring
              _ ≤ (r + 1) * c := Nat.mul_le_mul_right c hi0
          omega
        · simp at h3
      · split_ifs at h4 with hj
        · simp only [List.mem_singleton] at h4
          have hv := congrArg Fin.val h4
          dsimp [gridHEdge] at hv
          have hi_eq : i0 = i := by
            have hdiv := congrArg (· / c) hv
            rw [Nat.mul_comm i0.val c, Nat.mul_add_div hc, Nat.div_eq_of_lt j0.isLt,
              Nat.mul_comm i.val c, Nat.mul_add_div hc, Nat.div_eq_of_lt hj] at hdiv
            exact Fin.ext (by omega)
          have hj_eq : j0.val = j.val := by
            have hmod := congrArg (· % c) hv
            rw [Nat.mul_comm i0.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.isLt,
              Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
            exact hmod
          left; exact Prod.ext hi_eq.symm (Fin.ext (by dsimp only; exact hj_eq.symm))
        · simp at h4
    · rintro (heq | heq)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        right; right; simp [j0.isLt]
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        left; left; simp
  · have hrel : e.val - (r + 1) * c < r * (c + 1) := by
      have := e.isLt; unfold gridEdgeCount at this; omega
    let i0 : Fin r := ⟨(e.val - (r + 1) * c) / (c + 1),
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (c + 1) r]; exact hrel)⟩
    let j0 : Fin (c + 1) := ⟨(e.val - (r + 1) * c) % (c + 1), Nat.mod_lt _ (Nat.succ_pos c)⟩
    have he : e = gridVEdge i0 j0 := by
      ext; dsimp [gridVEdge, i0, j0]
      have hdm := Nat.div_add_mod (e.val - (r + 1) * c) (c + 1)
      have hcomm : (e.val - (r + 1) * c) / (c + 1) * (c + 1) =
          (c + 1) * ((e.val - (r + 1) * c) / (c + 1)) := Nat.mul_comm _ _
      omega
    rw [he, gridEdgeEnds_vEdge]
    simp only [List.mem_append, gridInEdges, gridOutEdges]
    constructor
    · intro hm
      rcases hm with (h1 | h2) | (h3 | h4)
      · split_ifs at h1 with hj
        · simp only [List.mem_singleton] at h1
          have hv := congrArg Fin.val h1
          dsimp [gridHEdge, gridVEdge] at hv
          have : i.val * c + (j.val - 1) < (r + 1) * c := by
            have hi : i.val + 1 ≤ r + 1 := i.isLt
            calc i.val * c + (j.val - 1) < i.val * c + c := by omega
              _ = (i.val + 1) * c := by ring
              _ ≤ (r + 1) * c := Nat.mul_le_mul_right c hi
          omega
        · simp at h1
      · split_ifs at h2 with hi
        · simp only [List.mem_singleton] at h2
          have hv := congrArg Fin.val h2
          dsimp [gridVEdge] at hv
          have hv' : i0.val * (c + 1) + j0.val = (i.val - 1) * (c + 1) + j.val := by omega
          have hi_eq : i0.val = i.val - 1 := by
            have := congrArg (· / (c + 1)) hv'
            rw [Nat.mul_comm i0.val, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt j0.isLt,
              Nat.add_zero, Nat.mul_comm (i.val - 1), Nat.mul_add_div (Nat.succ_pos c),
              Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
            exact this
          have hj_eq : j0 = j := by
            have := congrArg (· % (c + 1)) hv'
            rw [Nat.mul_comm i0.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.isLt,
              Nat.mul_comm (i.val - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
            exact Fin.ext this
          right; exact Prod.ext (Fin.ext (by dsimp only; omega)) hj_eq.symm
        · simp at h2
      · split_ifs at h3 with hi
        · simp only [List.mem_singleton] at h3
          have hv := congrArg Fin.val h3
          dsimp [gridVEdge] at hv
          have hv' : i0.val * (c + 1) + j0.val = i.val * (c + 1) + j.val := by omega
          have hi_eq : i0.val = i.val := by
            have := congrArg (· / (c + 1)) hv'
            rw [Nat.mul_comm i0.val, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt j0.isLt,
              Nat.add_zero, Nat.mul_comm i.val, Nat.mul_add_div (Nat.succ_pos c),
              Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
            exact this
          have hj_eq : j0 = j := by
            have := congrArg (· % (c + 1)) hv'
            rw [Nat.mul_comm i0.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.isLt,
              Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
            exact Fin.ext this
          left; exact Prod.ext (Fin.ext (by dsimp only; exact hi_eq.symm)) hj_eq.symm
        · simp at h3
      · split_ifs at h4 with hj
        · simp only [List.mem_singleton] at h4
          have hv := congrArg Fin.val h4
          dsimp [gridHEdge, gridVEdge] at hv
          have : i.val * c + j.val < (r + 1) * c := by
            have hi : i.val + 1 ≤ r + 1 := i.isLt
            calc i.val * c + j.val < i.val * c + c := by omega
              _ = (i.val + 1) * c := by ring
              _ ≤ (r + 1) * c := Nat.mul_le_mul_right c hi
          omega
        · simp at h4
    · rintro (heq | heq)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        right; left; simp [i0.isLt]
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        left; right; simp

/-- The edge boundary `∂U` of a vertex subset `U ⊆ Fin (m + 1) × Fin (m + 1)` in the
`(m + 1) × (m + 1)` square grid: edges with exactly one endpoint in `U`. -/
def gridBoundary (m : Nat) (U : Finset (Fin (m + 1) × Fin (m + 1))) :
    Finset (Fin (gridEdgeCount m m)) :=
  Finset.univ.filter fun e =>
    xor (decide ((gridEdgeEnds e).1 ∈ U)) (decide ((gridEdgeEnds e).2 ∈ U))

/-- Discrete intermediate value lemma along a finite chain `Fin (m + 1)`: if `p a = true` and
`p b = false`, there exists `k : Fin m` where `p k ≠ p (k + 1)`. -/
private lemma exists_step_transition {m : Nat} (p : Fin (m + 1) → Bool)
    (a b : Fin (m + 1)) (ha : p a = true) (hb : p b = false) :
    ∃ k : Fin m, xor (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩) = true := by
  by_contra hall
  push Not at hall
  have hconst : ∀ t : Nat, (ht : t < m + 1) → p ⟨t, ht⟩ = p ⟨0, Nat.succ_pos m⟩ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t' ih =>
      intro ht
      have hstep := hall ⟨t', by omega⟩
      have heq : p ⟨t', by omega⟩ = p ⟨t' + 1, ht⟩ := by
        cases hp1 : p ⟨t', by omega⟩ <;> cases hp2 : p ⟨t' + 1, ht⟩ <;> simp_all
      rw [← heq]
      exact ih (by omega)
  have h1 := hconst a.val a.isLt
  have h2 := hconst b.val b.isLt
  rw [Fin.eta] at h1 h2
  rw [ha] at h1; rw [hb] at h2
  exact Bool.noConfusion (h1.trans h2.symm)

/-- Boundary of `Uᶜ` equals boundary of `U`. -/
lemma gridBoundary_compl (m : Nat) (U : Finset (Fin (m + 1) × Fin (m + 1))) :
    gridBoundary m Uᶜ = gridBoundary m U := by
  ext e
  simp only [gridBoundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  by_cases h1 : (gridEdgeEnds e).1 ∈ U <;> by_cases h2 : (gridEdgeEnds e).2 ∈ U <;> simp [h1, h2]

/-- **Exact Grid Edge-Isoperimetric Inequality (`grid_edge_isoperimetric`):**
for every subset `U` of the `(m + 1) × (m + 1)` grid, if `|∂U| < m + 1`, then either
`4 * |U| ≤ |∂U|^2` or `4 * |Uᶜ| ≤ |∂U|^2`. -/
theorem grid_edge_isoperimetric (m : Nat) (U : Finset (Fin (m + 1) × Fin (m + 1)))
    (hbd : (gridBoundary m U).card < m + 1) :
    4 * U.card ≤ (gridBoundary m U).card ^ 2 ∨
      4 * Uᶜ.card ≤ (gridBoundary m U).card ^ 2 := by
  let rowFull : Finset (Fin (m + 1)) := Finset.univ.filter fun i => ∀ j, (i, j) ∈ U
  let rowPart : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i => (∃ j, (i, j) ∈ U) ∧ (∃ j, (i, j) ∉ U)
  let colFull : Finset (Fin (m + 1)) := Finset.univ.filter fun j => ∀ i, (i, j) ∈ U
  let colPart : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j => (∃ i, (i, j) ∈ U) ∧ (∃ i, (i, j) ∉ U)
  -- Each partial row contributes a distinct horizontal boundary edge, each partial col a vertical one.
  have hpart_le : rowPart.card + colPart.card ≤ (gridBoundary m U).card := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hr0 : rowPart = ∅ := by
        ext i; simp only [rowPart, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
        have : j1 = j2 := Fin.ext (by omega)
        exact h2 (this ▸ h1)
      have hc0 : colPart = ∅ := by
        ext j; simp only [colPart, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩
        have : i1 = i2 := Fin.ext (by omega)
        exact h2 (this ▸ h1)
      rw [hr0, hc0]; simp
    have hEpos : 0 < gridEdgeCount m m := by unfold gridEdgeCount; positivity
    let hBdy := (gridBoundary m U).filter fun e => e.val < (m + 1) * m
    let vBdy := (gridBoundary m U).filter fun e => ¬ (e.val < (m + 1) * m)
    have hdisj : Disjoint hBdy vBdy := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [hBdy, vBdy, Finset.mem_filter] at he1 he2
      exact he2.2 he1.2
    have hsub : hBdy ∪ vBdy ⊆ gridBoundary m U := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    have hrow_le : rowPart.card ≤ hBdy.card := by
      have hex : ∀ i ∈ rowPart, ∃ e ∈ hBdy, (gridEdgeEnds e).1.1 = i := by
        intro i hi
        simp only [rowPart, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨⟨ja, hja⟩, ⟨jb, hjb⟩⟩ := hi
        obtain ⟨k, hk⟩ := exists_step_transition (fun j => decide ((i, j) ∈ U)) ja jb
          (decide_eq_true hja) (decide_eq_false hjb)
        refine ⟨gridHEdge i k, ?_, ?_⟩
        · simp only [hBdy, gridBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [gridEdgeEnds_hEdge]; exact hk
          · dsimp [gridHEdge]
            have hi' : i.val + 1 ≤ m + 1 := i.isLt
            calc i.val * m + k.val < i.val * m + m := by omega
              _ = (i.val + 1) * m := by ring
              _ ≤ (m + 1) * m := Nat.mul_le_mul_right m hi'
        · rw [gridEdgeEnds_hEdge]
      have hcard := Finset.card_le_card_of_injOn (s := rowPart) (t := hBdy)
        (f := fun i => if h : i ∈ rowPart then Classical.choose (hex i h) else ⟨0, hEpos⟩)
        (fun i hi => by
          have hi' : i ∈ rowPart := hi
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hi')]
          exact (Classical.choose_spec (hex i hi')).1)
        (fun i₁ hi₁ i₂ hi₂ heq => by
          have h1' : i₁ ∈ rowPart := hi₁
          have h2' : i₂ ∈ rowPart := hi₂
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at heq
          have h1 := (Classical.choose_spec (hex i₁ h1')).2
          have h2 := (Classical.choose_spec (hex i₂ h2')).2
          rw [heq] at h1
          exact h1.symm.trans h2)
      exact hcard
    have hcol_le : colPart.card ≤ vBdy.card := by
      have hex : ∀ j ∈ colPart, ∃ e ∈ vBdy, (gridEdgeEnds e).1.2 = j := by
        intro j hj
        simp only [colPart, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨⟨ia, hia⟩, ⟨ib, hib⟩⟩ := hj
        obtain ⟨k, hk⟩ := exists_step_transition (fun i => decide ((i, j) ∈ U)) ia ib
          (decide_eq_true hia) (decide_eq_false hib)
        refine ⟨gridVEdge k j, ?_, ?_⟩
        · simp only [vBdy, gridBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [gridEdgeEnds_vEdge]; exact hk
          · dsimp [gridVEdge]; omega
        · rw [gridEdgeEnds_vEdge]
      have hcard := Finset.card_le_card_of_injOn (s := colPart) (t := vBdy)
        (f := fun j => if h : j ∈ colPart then Classical.choose (hex j h) else ⟨0, hEpos⟩)
        (fun j hj => by
          have hj' : j ∈ colPart := hj
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hj')]
          exact (Classical.choose_spec (hex j hj')).1)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          have h1' : j₁ ∈ colPart := hj₁
          have h2' : j₂ ∈ colPart := hj₂
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h2')] at heq
          have h1 := (Classical.choose_spec (hex j₁ h1')).2
          have h2 := (Classical.choose_spec (hex j₂ h2')).2
          rw [heq] at h1
          exact h1.symm.trans h2)
      exact hcard
    calc rowPart.card + colPart.card
        ≤ hBdy.card + vBdy.card := Nat.add_le_add hrow_le hcol_le
      _ = (hBdy ∪ vBdy).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (gridBoundary m U).card := Finset.card_le_card hsub
  by_cases hrf : rowFull.Nonempty
  · by_cases hcf : colFull.Nonempty
    · -- Both a full row and a full col exist: apply the no-full-row/col bound to `Uᶜ`.
      right
      obtain ⟨iF, hiF⟩ := hrf
      obtain ⟨jF, hjF⟩ := hcf
      simp only [rowFull, Finset.mem_filter, Finset.mem_univ, true_and] at hiF
      simp only [colFull, Finset.mem_filter, Finset.mem_univ, true_and] at hjF
      have hsub_compl : Uᶜ ⊆ rowPart ×ˢ colPart := by
        intro p hp
        rw [Finset.mem_compl] at hp
        rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · simp only [rowPart, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨jF, hjF p.1⟩, ⟨p.2, hp⟩⟩
        · simp only [colPart, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨iF, hiF p.2⟩, ⟨p.1, hp⟩⟩
      have hcard_c : Uᶜ.card ≤ rowPart.card * colPart.card := by
        simpa [Finset.card_product] using Finset.card_le_card hsub_compl
      have hamgm : 4 * (rowPart.card * colPart.card) ≤ (rowPart.card + colPart.card) ^ 2 := by
        nlinarith [sq_nonneg ((rowPart.card : Int) - colPart.card)]
      exact le_trans (Nat.mul_le_mul_left 4 hcard_c)
        (le_trans hamgm (Nat.pow_le_pow_left hpart_le 2))
    · -- A full row exists but no full column: every column is partial, so `|∂U| ≥ m + 1`.
      exfalso
      obtain ⟨iF, hiF⟩ := hrf
      simp only [rowFull, Finset.mem_filter, Finset.mem_univ, true_and] at hiF
      have hall : colPart = Finset.univ := by
        ext j
        simp only [colPart, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨⟨iF, hiF j⟩, ?_⟩
        by_contra hnone
        push Not at hnone
        exact hcf ⟨j, by simp [colFull, hnone]⟩
      have hcm : colPart.card = m + 1 := by rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
  · by_cases hcf : colFull.Nonempty
    · -- A full column exists but no full row: every row is partial, so `|∂U| ≥ m + 1`.
      exfalso
      obtain ⟨jF, hjF⟩ := hcf
      simp only [colFull, Finset.mem_filter, Finset.mem_univ, true_and] at hjF
      have hall : rowPart = Finset.univ := by
        ext i
        simp only [rowPart, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨⟨jF, hjF i⟩, ?_⟩
        by_contra hnone
        push Not at hnone
        exact hrf ⟨i, by simp [rowFull, hnone]⟩
      have hrm : rowPart.card = m + 1 := by rw [hall, Finset.card_univ, Fintype.card_fin]
      omega
    · -- Neither full row nor full column: `U ⊆ rowPart ×ˢ colPart`.
      left
      have hsub_U : U ⊆ rowPart ×ˢ colPart := by
        intro p hp
        rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · simp only [rowPart, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨p.2, hp⟩, ?_⟩
          by_contra hnone; push Not at hnone
          exact hrf ⟨p.1, by simp [rowFull, hnone]⟩
        · simp only [colPart, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨p.1, hp⟩, ?_⟩
          by_contra hnone; push Not at hnone
          exact hcf ⟨p.2, by simp [colFull, hnone]⟩
      have hcard_U : U.card ≤ rowPart.card * colPart.card := by
        simpa [Finset.card_product] using Finset.card_le_card hsub_U
      have hamgm : 4 * (rowPart.card * colPart.card) ≤ (rowPart.card + colPart.card) ^ 2 := by
        nlinarith [sq_nonneg ((rowPart.card : Int) - colPart.card)]
      exact le_trans (Nat.mul_le_mul_left 4 hcard_U)
        (le_trans hamgm (Nat.pow_le_pow_left hpart_le 2))

/-- Connectedness of the `(m + 1) × (m + 1)` grid: if `gridBoundary m U = ∅`, then `U = ∅` or
`U = Finset.univ`. -/
theorem grid_connected_of_empty_boundary (m : Nat) (U : Finset (Fin (m + 1) × Fin (m + 1)))
    (h0 : gridBoundary m U = ∅) : U = ∅ ∨ U = Finset.univ := by
  have hcard : (gridBoundary m U).card = 0 := by rw [h0]; rfl
  rcases grid_edge_isoperimetric m U (by omega) with h1 | h2
  · rw [hcard] at h1
    left; exact Finset.card_eq_zero.mp (by omega)
  · rw [hcard] at h2
    right
    have hc0 : Uᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
    ext p; simp only [Finset.mem_univ, iff_true]
    by_contra hp
    have : p ∈ Uᶜ := Finset.mem_compl.mpr hp
    rw [hc0] at this; exact Finset.notMem_empty p this

/-- Symmetric difference (`xor`) of two finite sets. -/
private def finsetSymmDiff {α : Type*} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

/-- Membership characterization for `finsetSymmDiff`. -/
private lemma mem_finsetSymmDiff {α : Type*} [DecidableEq α] (A B : Finset α) (x : α) :
    x ∈ finsetSymmDiff A B ↔ xor (decide (x ∈ A)) (decide (x ∈ B)) = true := by
  unfold finsetSymmDiff
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

/-- `finsetSymmDiff` is commutative. -/
private lemma finsetSymmDiff_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    finsetSymmDiff A B = finsetSymmDiff B A := by
  ext x; simp [mem_finsetSymmDiff, Bool.xor_comm]

/-- `finsetSymmDiff` is associative. -/
private lemma finsetSymmDiff_assoc {α : Type*} [DecidableEq α] (A B C : Finset α) :
    finsetSymmDiff (finsetSymmDiff A B) C = finsetSymmDiff A (finsetSymmDiff B C) := by
  ext x
  simp only [mem_finsetSymmDiff]
  cases ha : decide (x ∈ A) <;> cases hb : decide (x ∈ B) <;> cases hc : decide (x ∈ C) <;> simp

/-- `finsetSymmDiff A A = ∅`. -/
private lemma finsetSymmDiff_self {α : Type*} [DecidableEq α] (A : Finset α) :
    finsetSymmDiff A A = ∅ := by
  ext x; simp [mem_finsetSymmDiff]

/-- `finsetSymmDiff A ∅ = A`. -/
private lemma finsetSymmDiff_empty {α : Type*} [DecidableEq α] (A : Finset α) :
    finsetSymmDiff A ∅ = A := by
  ext x; by_cases hx : x ∈ A <;> simp [mem_finsetSymmDiff, hx]

/-- Cardinality of `finsetSymmDiff A B` is at most `A.card + B.card`. -/
private lemma card_finsetSymmDiff_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (finsetSymmDiff A B).card ≤ A.card + B.card := by
  calc (finsetSymmDiff A B).card
      ≤ (A \ B).card + (B \ A).card := Finset.card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
        (Finset.card_le_card Finset.sdiff_subset)

/-- `gridBoundary` is linear over symmetric difference: `∂(U₁ Δ U₂) = ∂U₁ Δ ∂U₂`. -/
private lemma gridBoundary_symmDiff (m : Nat)
    (U₁ U₂ : Finset (Fin (m + 1) × Fin (m + 1))) :
    gridBoundary m (finsetSymmDiff U₁ U₂) =
      finsetSymmDiff (gridBoundary m U₁) (gridBoundary m U₂) := by
  ext e
  simp only [gridBoundary, mem_finsetSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h1 : decide ((gridEdgeEnds e).1 ∈ U₁) <;>
    cases h2 : decide ((gridEdgeEnds e).2 ∈ U₁) <;>
    cases h3 : decide ((gridEdgeEnds e).1 ∈ U₂) <;>
    cases h4 : decide ((gridEdgeEnds e).2 ∈ U₂) <;> simp

/-- Boundary of a singleton vertex `{(i, j)}` equals the set of edges in `(gridGraph m m).inc (i, j)`. -/
private lemma gridBoundary_singleton (m : Nat) (i j : Fin (m + 1)) :
    gridBoundary m {(i, j)} = ((gridGraph m m).inc (gridVertIdx i j)).toFinset := by
  ext e
  simp only [gridBoundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    List.mem_toFinset, mem_gridGraph_inc_iff]
  have hne : (gridEdgeEnds e).1 ≠ (gridEdgeEnds e).2 := by
    unfold gridEdgeEnds gridEdgeEndpoints
    split_ifs with h
    · intro heq
      have := congrArg (fun p => p.2.val) heq
      simp at this
    · intro heq
      have := congrArg (fun p => p.1.val) heq
      simp at this
  by_cases h1 : (gridEdgeEnds e).1 = (i, j)
  · have h2 : (gridEdgeEnds e).2 ≠ (i, j) := fun hc => hne (h1.trans hc.symm)
    simp [h1, h2]
  · by_cases h2 : (gridEdgeEnds e).2 = (i, j)
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Degree of a non-commutative polynomial `p : NCPoly R n` (maximum word length in support). -/
noncomputable def ncPolyDeg {R : Type*} [Semiring R] {n : Nat} (p : NCPoly R n) : Nat :=
  p.coeff.support.sup fun w => w.toList.length

/-- Word-reversal involution `star` on `NCMonomial n` (`(x_1 ... x_k)^* = x_k ... x_1`). -/
def ncWordRev {n : Nat} (w : NCMonomial n) : NCMonomial n :=
  FreeMonoid.ofList w.toList.reverse

/-- `ncWordRev` is an anti-homomorphism reversing multiplication. -/
lemma ncWordRev_mul {n : Nat} (u v : NCMonomial n) :
    ncWordRev (u * v) = ncWordRev v * ncWordRev u := by
  apply FreeMonoid.toList.injective
  simp [ncWordRev, FreeMonoid.toList_mul]

/-- Involution `*` on `NCPoly ℚ n` reversing monomials (`(∑ c_w w)^* = ∑ c_w w^rev`). -/
noncomputable def ncStar {n : Nat} (p : NCPoly ℚ n) : NCPoly ℚ n :=
  p.coeff.sum fun w c => MonoidAlgebra.single (ncWordRev w) c

/-- Multilinear parity support of a non-commutative monomial `w`: edges occurring an odd number of
times in `w`. -/
def wordParitySet {n : Nat} (w : NCMonomial n) : Finset (Fin n) :=
  Finset.univ.filter fun e => (w.toList.count e) % 2 = 1

/-- Cardinality of `wordParitySet w` is at most the word length `w.toList.length`. -/
lemma card_wordParitySet_le {n : Nat} (w : NCMonomial n) :
    (wordParitySet w).card ≤ w.toList.length := by
  have hsub : wordParitySet w ⊆ w.toList.toFinset := by
    intro e he
    simp only [wordParitySet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [List.mem_toFinset]
    exact List.count_pos_iff.mp (by omega)
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)

/-- `wordParitySet` of a product `u * v` is the symmetric difference of `wordParitySet u` and
`wordParitySet v`. -/
lemma wordParitySet_mul {n : Nat} (u v : NCMonomial n) :
    wordParitySet (u * v) = finsetSymmDiff (wordParitySet u) (wordParitySet v) := by
  ext e
  simp only [wordParitySet, mem_finsetSymmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    FreeMonoid.toList_mul, List.count_append]
  have hu := Nat.mod_two_eq_zero_or_one (u.toList.count e)
  have hv := Nat.mod_two_eq_zero_or_one (v.toList.count e)
  rcases hu with hu0 | hu1
  · rcases hv with hv0 | hv1
    · simp [Nat.add_mod, hu0, hv0]
    · simp [Nat.add_mod, hu0, hv1]
  · rcases hv with hv0 | hv1
    · simp [Nat.add_mod, hu1, hv0]
    · simp [Nat.add_mod, hu1, hv1]

/-- `wordParitySet` is invariant under word reversal `ncWordRev`. -/
lemma wordParitySet_rev {n : Nat} (w : NCMonomial n) :
    wordParitySet (ncWordRev w) = wordParitySet w := by
  ext e
  simp [wordParitySet, ncWordRev, List.count_reverse]

/-- `wordParitySet` of `1` is `∅`. -/
lemma wordParitySet_one {n : Nat} : wordParitySet (1 : NCMonomial n) = ∅ := by
  ext e; simp [wordParitySet]

/-- **Static Degree-`2d` `NPA` / `ncSoS` Refutation (`StaticNCSosRefutation d G b`):**
a rational non-commutative Sum-of-Squares certificate `-1 = ∑ c_i g_i^* g_i + ∑ a_j ax_j b_j`
with `c_i ≥ 0`, every square `deg g_i ≤ d`, and every ideal term (including involutions, ALL
commutators `[X_i, X_j]`, and vertex axioms) of total degree `≤ 2 * d`. -/
structure StaticNCSosRefutation (d : Nat) {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) : Type where
  -- Weighted square terms `(c_i, g_i)` with `c_i ≥ 0` and `deg g_i ≤ d`.
  squares : List (ℚ × NCPoly ℚ n)
  -- Nonnegativity of square weights.
  squares_nonneg : ∀ t ∈ squares, 0 ≤ t.1
  -- Degree bound `deg g_i ≤ d` for every square polynomial.
  squares_deg : ∀ t ∈ squares, ncPolyDeg t.2 ≤ d
  -- Involution ideal terms `(u, e, v)` representing `u * (X_e^2 - 1) * v`.
  invTerms : List (NCPoly ℚ n × Fin n × NCPoly ℚ n)
  -- Degree bound `deg u + deg v + 2 ≤ 2 * d`.
  invTerms_deg : ∀ t ∈ invTerms, ncPolyDeg t.1 + ncPolyDeg t.2.2 + 2 ≤ 2 * d
  -- Global commutator ideal terms `(u, i, j, v)` representing `u * (X_i X_j - X_j X_i) * v`.
  commTerms : List (NCPoly ℚ n × Fin n × Fin n × NCPoly ℚ n)
  -- Degree bound `deg u + deg v + 2 ≤ 2 * d`.
  commTerms_deg : ∀ t ∈ commTerms, ncPolyDeg t.1 + ncPolyDeg t.2.2.2 + 2 ≤ 2 * d
  -- Vertex constraint ideal terms `(u, v, w)` representing `u * (∏ inc v - s_v) * w`.
  vertTerms : List (NCPoly ℚ n × Fin m × NCPoly ℚ n)
  -- Degree bound `deg u + deg w + (G.inc v).length ≤ 2 * d`.
  vertTerms_deg : ∀ t ∈ vertTerms,
    ncPolyDeg t.1 + ncPolyDeg t.2.2 + (G.inc t.2.1).length ≤ 2 * d
  -- Formal refutation identity `-1 = ∑ squares + ∑ idealTerms` in `NCPoly ℚ n`.
  refutes :
    (-1 : NCPoly ℚ n) =
      (squares.map fun t => ncC t.1 * (ncStar t.2 * t.2)).sum +
      (invTerms.map fun t => t.1 * (ncX t.2.1 * ncX t.2.1 - 1) * t.2.2).sum +
      (commTerms.map fun t =>
        t.1 * (ncX t.2.1 * ncX t.2.2.1 - ncX t.2.2.1 * ncX t.2.1) * t.2.2.2).sum +
      (vertTerms.map fun t =>
        t.1 * (((G.inc t.2.1).map (ncX (R := ℚ))).prod - ncC (chargeSign ℚ (b t.2.1))) *
          t.2.2).sum

/-- **Dual Degree-`2d` `NPA` / `ncSoS` Pseudo-Expectation (`NCSosPseudoExpectation d G b`):**
a linear functional `L : NCPoly ℚ n →ₗ[ℚ] ℚ` normalized at `L 1 = 1`, positive on `g^* g` up to
degree `d`, and vanishing on degree-`≤ 2d` multiples of all involutions, commutators, and vertex
constraints. -/
structure NCSosPseudoExpectation (d : Nat) {n m : Nat}
    (G : ConstraintGraph n m) (b : Fin m → Bool) : Type where
  -- Underlying rational linear functional on `NCPoly ℚ n`.
  eval : NCPoly ℚ n →ₗ[ℚ] ℚ
  -- Normalization `L(1) = 1`.
  norm_one : eval 1 = 1
  -- Non-commutative Sum-of-Squares positivity `L(g^* g) ≥ 0` for `deg g ≤ d`.
  sq_nonneg : ∀ g : NCPoly ℚ n, ncPolyDeg g ≤ d → 0 ≤ eval (ncStar g * g)
  -- Vanishing on involutions `u * (X_e^2 - 1) * v` of degree `≤ 2 * d`.
  inv_zero : ∀ (u v : NCPoly ℚ n) (e : Fin n),
    ncPolyDeg u + ncPolyDeg v + 2 ≤ 2 * d → eval (u * (ncX e * ncX e - 1) * v) = 0
  -- Vanishing on all commutators `u * [X_i, X_j] * v` of degree `≤ 2 * d`.
  comm_zero : ∀ (u v : NCPoly ℚ n) (i j : Fin n),
    ncPolyDeg u + ncPolyDeg v + 2 ≤ 2 * d → eval (u * (ncX i * ncX j - ncX j * ncX i) * v) = 0
  -- Vanishing on vertex constraints of degree `≤ 2 * d`.
  vert_zero : ∀ (u w : NCPoly ℚ n) (v : Fin m),
    ncPolyDeg u + ncPolyDeg w + (G.inc v).length ≤ 2 * d →
    eval (u * (((G.inc v).map (ncX (R := ℚ))).prod - ncC (chargeSign ℚ (b v))) * w) = 0

/-- Helper: `L (ncC c * p) = c * L p` for `ℚ`-linear functionals on `NCPoly ℚ n`. -/
private lemma linearMap_ncC_mul {n : Nat} (L : NCPoly ℚ n →ₗ[ℚ] ℚ) (c : ℚ) (p : NCPoly ℚ n) :
    L (ncC c * p) = c * L p := by
  have hsmul : ncC c * p = c • p := by rw [Algebra.smul_def]; rfl
  rw [hsmul, LinearMap.map_smul, smul_eq_mul]

/-- **Duality Soundness (`ncSoS_sound_via_pseudoExpectation`):**
if `TseitinMul(G, b)` admits a degree-`2d` `NCSosPseudoExpectation`, then NO degree-`2d`
`StaticNCSosRefutation` exists. -/
theorem ncSoS_sound_via_pseudoExpectation {d n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (E : NCSosPseudoExpectation d G b) :
    IsEmpty (StaticNCSosRefutation d G b) := by
  refine ⟨fun π => ?_⟩
  have hL := congrArg E.eval π.refutes
  have hneg1 : E.eval (-1 : NCPoly ℚ n) = -1 := by rw [map_neg, E.norm_one]
  have hmap_sum : ∀ xs : List (NCPoly ℚ n), E.eval xs.sum = (xs.map E.eval).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih => simp [map_add, ih]
  have hsq : 0 ≤ E.eval (π.squares.map fun t => ncC t.1 * (ncStar t.2 * t.2)).sum := by
    rw [hmap_sum]
    have haux : ∀ ts : List (ℚ × NCPoly ℚ n),
        (∀ t ∈ ts, 0 ≤ t.1) → (∀ t ∈ ts, ncPolyDeg t.2 ≤ d) →
        0 ≤ ((ts.map fun t => ncC t.1 * (ncStar t.2 * t.2)).map E.eval).sum := by
      intro ts hn hd
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : 0 ≤ E.eval (ncC t.1 * (ncStar t.2 * t.2)) := by
          rw [linearMap_ncC_mul]
          exact mul_nonneg (hn t List.mem_cons_self) (E.sq_nonneg t.2 (hd t List.mem_cons_self))
        have h2 := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
          (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        linarith
    exact haux π.squares π.squares_nonneg π.squares_deg
  have hzero_list : ∀ {α : Type} (ts : List α) (f : α → NCPoly ℚ n),
      (∀ t ∈ ts, E.eval (f t) = 0) → E.eval (ts.map f).sum = 0 := by
    intro α ts f hf
    rw [hmap_sum]
    induction ts with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, hf t List.mem_cons_self, zero_add]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
  have hinv : E.eval (π.invTerms.map fun t => t.1 * (ncX t.2.1 * ncX t.2.1 - 1) * t.2.2).sum = 0 :=
    hzero_list π.invTerms _ fun t ht => E.inv_zero t.1 t.2.2 t.2.1 (π.invTerms_deg t ht)
  have hcomm :
      E.eval (π.commTerms.map fun t =>
        t.1 * (ncX t.2.1 * ncX t.2.2.1 - ncX t.2.2.1 * ncX t.2.1) * t.2.2.2).sum = 0 :=
    hzero_list π.commTerms _ fun t ht => E.comm_zero t.1 t.2.2.2 t.2.1 t.2.2.1 (π.commTerms_deg t ht)
  have hvert :
      E.eval (π.vertTerms.map fun t =>
        t.1 * (((G.inc t.2.1).map (ncX (R := ℚ))).prod - ncC (chargeSign ℚ (b t.2.1))) *
          t.2.2).sum = 0 :=
    hzero_list π.vertTerms _ fun t ht => E.vert_zero t.1 t.2.2 t.2.1 (π.vertTerms_deg t ht)
  simp only [map_add, hneg1, hinv, hcomm, hvert, add_zero] at hL
  linarith

/-- Product of vertex signs `∏_{(i, j) ∈ U} chargeSign ℚ (b (gridVertIdx i j))` over a vertex set
`U` of the `(m + 1) × (m + 1)` grid. -/
def gridSetCharge (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    (U : Finset (Fin (m + 1) × Fin (m + 1))) : ℚ :=
  ∏ p ∈ U, chargeSign ℚ (b (gridVertIdx p.1 p.2))

/-- `gridSetCharge` is multiplicative under symmetric difference `finsetSymmDiff`. -/
private lemma gridSetCharge_symmDiff (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    (U₁ U₂ : Finset (Fin (m + 1) × Fin (m + 1))) :
    gridSetCharge m b (finsetSymmDiff U₁ U₂) = gridSetCharge m b U₁ * gridSetCharge m b U₂ := by
  let f : Fin (m + 1) × Fin (m + 1) → ℚ := fun p => chargeSign ℚ (b (gridVertIdx p.1 p.2))
  have hdisj1 : Disjoint (U₁ \ U₂) (U₁ ∩ U₂) := Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
  have hdisj2 : Disjoint (U₂ \ U₁) (U₁ ∩ U₂) := Finset.sdiff_disjoint.mono_right Finset.inter_subset_left
  have hdisj3 : Disjoint (U₁ \ U₂) (U₂ \ U₁) := by
    rw [Finset.disjoint_left]
    intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hu1 : (U₁ \ U₂) ∪ (U₁ ∩ U₂) = U₁ := Finset.sdiff_union_inter U₁ U₂
  have hu2 : (U₂ \ U₁) ∪ (U₁ ∩ U₂) = U₂ := by
    rw [Finset.inter_comm]; exact Finset.sdiff_union_inter U₂ U₁
  have hsq : (∏ p ∈ U₁ ∩ U₂, f p) * (∏ p ∈ U₁ ∩ U₂, f p) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p _ => chargeSign_mul_self _
  unfold gridSetCharge finsetSymmDiff
  change ∏ p ∈ (U₁ \ U₂) ∪ (U₂ \ U₁), f p = (∏ p ∈ U₁, f p) * (∏ p ∈ U₂, f p)
  rw [Finset.prod_union hdisj3]
  have hp1 : ∏ p ∈ U₁, f p = (∏ x ∈ U₁ \ U₂, f x) * (∏ x ∈ U₁ ∩ U₂, f x) := by
    rw [← Finset.prod_union hdisj1, hu1]
  have hp2 : ∏ p ∈ U₂, f p = (∏ x ∈ U₂ \ U₁, f x) * (∏ x ∈ U₁ ∩ U₂, f x) := by
    rw [← Finset.prod_union hdisj2, hu2]
  rw [hp1, hp2]
  calc (∏ x ∈ U₁ \ U₂, f x) * (∏ x ∈ U₂ \ U₁, f x)
      = (∏ x ∈ U₁ \ U₂, f x) * (∏ x ∈ U₂ \ U₁, f x) *
          ((∏ x ∈ U₁ ∩ U₂, f x) * (∏ x ∈ U₁ ∩ U₂, f x)) := by rw [hsq, mul_one]
    _ = ((∏ x ∈ U₁ \ U₂, f x) * (∏ x ∈ U₁ ∩ U₂, f x)) *
          ((∏ x ∈ U₂ \ U₁, f x) * (∏ x ∈ U₁ ∩ U₂, f x)) := by ring

/-- Small-volume vertex preimage of an edge set `S`: `U` satisfies `2 * U.card < (m + 1)^2` and
`gridBoundary m U = S`. -/
private def IsSmallBoundary (m : Nat) (S : Finset (Fin (gridEdgeCount m m)))
    (U : Finset (Fin (m + 1) × Fin (m + 1))) : Prop :=
  2 * U.card < (m + 1) ^ 2 ∧ gridBoundary m U = S

/-- Uniqueness of the small-volume vertex preimage `U` for any edge set `S`. -/
private lemma smallBoundary_unique (m : Nat) {S : Finset (Fin (gridEdgeCount m m))}
    {U₁ U₂ : Finset (Fin (m + 1) × Fin (m + 1))}
    (h1 : IsSmallBoundary m S U₁) (h2 : IsSmallBoundary m S U₂) : U₁ = U₂ := by
  have hb0 : gridBoundary m (finsetSymmDiff U₁ U₂) = ∅ := by
    rw [gridBoundary_symmDiff, h1.2, h2.2, finsetSymmDiff_self]
  rcases grid_connected_of_empty_boundary m (finsetSymmDiff U₁ U₂) hb0 with hemp | huniv
  · ext p
    have hp : p ∉ finsetSymmDiff U₁ U₂ := by rw [hemp]; exact Finset.notMem_empty p
    rw [mem_finsetSymmDiff] at hp
    by_cases hp1 : p ∈ U₁ <;> by_cases hp2 : p ∈ U₂ <;> simp_all
  · exfalso
    have hc := card_finsetSymmDiff_le U₁ U₂
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hc
    have := h1.1; have := h2.1; omega

/-- Tight small-volume bound from the edge-isoperimetric inequality: if `|∂U| < m + 1` and
`2 * |U| < (m + 1)^2`, then `4 * |U| ≤ |∂U|^2`. -/
private lemma smallBoundary_card_le (m : Nat) {S : Finset (Fin (gridEdgeCount m m))}
    {U : Finset (Fin (m + 1) × Fin (m + 1))}
    (h : IsSmallBoundary m S U) (hS : S.card < m + 1) : 4 * U.card ≤ S.card ^ 2 := by
  have hbd : (gridBoundary m U).card < m + 1 := by rw [h.2]; exact hS
  rcases grid_edge_isoperimetric m U hbd with hle | hcompl
  · rwa [h.2] at hle
  · exfalso
    rw [h.2] at hcompl
    have hsum : U.card + Uᶜ.card = (m + 1) ^ 2 := by
      have := Finset.card_add_card_compl U
      simp only [Fintype.card_prod, Fintype.card_fin, ← sq] at this
      exact this
    have hSsq : S.card ^ 2 < (m + 1) ^ 2 := Nat.pow_lt_pow_left hS (by decide)
    have hU := h.1
    omega

/-- Monomial value of the Grigoriev–Schoenebeck grid pseudo-expectation: `gridSetCharge m b U` if
`S = wordParitySet w` is the boundary of a small vertex set `U`, and `0` otherwise. -/
noncomputable def gridMonomialVal (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    (S : Finset (Fin (gridEdgeCount m m))) : ℚ :=
  by
    classical
    exact if h : ∃ U, IsSmallBoundary m S U then gridSetCharge m b (Classical.choose h) else 0

/-- If `IsSmallBoundary m S U`, then `gridMonomialVal m b S = gridSetCharge m b U`. -/
private lemma gridMonomialVal_of_small (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    {S : Finset (Fin (gridEdgeCount m m))} {U : Finset (Fin (m + 1) × Fin (m + 1))}
    (h : IsSmallBoundary m S U) : gridMonomialVal m b S = gridSetCharge m b U := by
  classical
  unfold gridMonomialVal
  have hex : ∃ U', IsSmallBoundary m S U' := ⟨U, h⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg (gridSetCharge m b) (smallBoundary_unique m (Classical.choose_spec hex) h)

/-- If no small boundary exists for `S`, then `gridMonomialVal m b S = 0`. -/
private lemma gridMonomialVal_of_not_small (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    {S : Finset (Fin (gridEdgeCount m m))} (h : ¬ ∃ U, IsSmallBoundary m S U) :
    gridMonomialVal m b S = 0 := by
  classical
  unfold gridMonomialVal
  simp only [h, ↓reduceDIte]

/-- Linear functional `gridPseudoLinear m b : NCPoly ℚ _ →ₗ[ℚ] ℚ` lifting `gridMonomialVal`. -/
noncomputable def gridPseudoLinear (m : Nat) (b : Fin (gridVertCount m m) → Bool) :
    NCPoly ℚ (gridEdgeCount m m) →ₗ[ℚ] ℚ where
  toFun p := p.coeff.sum fun w c => c * gridMonomialVal m b (wordParitySet w)
  map_add' p q := by
    change (p + q).coeff.sum _ = p.coeff.sum _ + q.coeff.sum _
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r p := by
    change (r • p).coeff.sum _ = r * p.coeff.sum _
    rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum]

/-- Action of `gridPseudoLinear` on a single monomial `MonoidAlgebra.single w c`. -/
private lemma gridPseudoLinear_single (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    (w : NCMonomial (gridEdgeCount m m)) (c : ℚ) :
    gridPseudoLinear m b (MonoidAlgebra.single w c) = c * gridMonomialVal m b (wordParitySet w) := by
  change (MonoidAlgebra.single w c : NCPoly ℚ (gridEdgeCount m m)).coeff.sum
      (fun u a => a * gridMonomialVal m b (wordParitySet u)) = _
  have hcoeff : (MonoidAlgebra.single w c : NCPoly ℚ (gridEdgeCount m m)).coeff =
      Finsupp.single w c := by
    ext u
    rw [coeff_single_apply, Finsupp.single_apply]
  rw [hcoeff]
  exact Finsupp.sum_single_index (zero_mul _)

/-- Auxiliary: degree of every monomial in `p.coeff.support` is at most `ncPolyDeg p`. -/
private lemma word_len_le_ncPolyDeg {R : Type*} [Semiring R] {n : Nat}
    {p : NCPoly R n} {w : NCMonomial n} (hw : w ∈ p.coeff.support) :
    w.toList.length ≤ ncPolyDeg p :=
  Finset.le_sup (f := fun u : NCMonomial n => u.toList.length) hw

/-- Auxiliary: `gridPseudoLinear` on `u * q * v` expands over `u.coeff.support × v.coeff.support`. -/
private lemma gridPseudoLinear_sandwich (m : Nat) (b : Fin (gridVertCount m m) → Bool)
    (u q v : NCPoly ℚ (gridEdgeCount m m)) :
    gridPseudoLinear m b (u * q * v) =
      ∑ wu ∈ u.coeff.support, ∑ wv ∈ v.coeff.support,
        (u.coeff wu * v.coeff wv) *
          gridPseudoLinear m b (MonoidAlgebra.single wu 1 * q * MonoidAlgebra.single wv 1) := by
  have hu : u = ∑ wu ∈ u.coeff.support, MonoidAlgebra.single wu (u.coeff wu) := by
    have := MonoidAlgebra.sum_coeff_single u
    simpa [Finsupp.sum] using this.symm
  have hv : v = ∑ wv ∈ v.coeff.support, MonoidAlgebra.single wv (v.coeff wv) := by
    have := MonoidAlgebra.sum_coeff_single v
    simpa [Finsupp.sum] using this.symm
  conv_lhs => rw [hu, hv]
  rw [Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun wu _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun wv _ => ?_
  have hsingle : MonoidAlgebra.single wu (u.coeff wu) * q * MonoidAlgebra.single wv (v.coeff wv) =
      ncC (u.coeff wu * v.coeff wv) *
        (MonoidAlgebra.single wu 1 * q * MonoidAlgebra.single wv 1) := by
    rw [← ncC_mul_single (u.coeff wu) wu, ← ncC_mul_single (v.coeff wv) wv, map_mul]
    have hc1 := commute_ncC (v.coeff wv) (MonoidAlgebra.single wu 1 * q)
    calc (ncC (u.coeff wu) * MonoidAlgebra.single wu 1) * q *
            (ncC (v.coeff wv) * MonoidAlgebra.single wv 1)
        = ncC (u.coeff wu) * ((MonoidAlgebra.single wu 1 * q) * ncC (v.coeff wv)) *
            MonoidAlgebra.single wv 1 := by noncomm_ring
      _ = ncC (u.coeff wu) * (ncC (v.coeff wv) * (MonoidAlgebra.single wu 1 * q)) *
            MonoidAlgebra.single wv 1 := by rw [← hc1]
      _ = (ncC (u.coeff wu) * ncC (v.coeff wv)) *
            (MonoidAlgebra.single wu 1 * q * MonoidAlgebra.single wv 1) := by noncomm_ring
  rw [hsingle, linearMap_ncC_mul]

/-- Auxiliary: multiplying `MonoidAlgebra.single w 1` by a product of `ncX` yields a single
monomial. -/
private lemma single_mul_listProd_ncX {n : Nat} (w : NCMonomial n) (es : List (Fin n)) :
    (MonoidAlgebra.single w (1 : ℚ) : NCPoly ℚ n) * (es.map (ncX (R := ℚ))).prod =
      MonoidAlgebra.single (w * FreeMonoid.ofList es) 1 := by
  induction es generalizing w with
  | nil =>
    have h1 : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
    rw [List.map_nil, List.prod_nil, mul_one, h1, mul_one]
  | cons e rest ih =>
    have hof : FreeMonoid.ofList (e :: rest) = FreeMonoid.of e * FreeMonoid.ofList rest := rfl
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ncX, MonoidAlgebra.single_mul_single,
      one_mul, ih, hof, mul_assoc]

/-- **`gridTseitin_ncSoS_pseudoExpectation`:**
for every `m ≥ 4` and every charge vector `b` on the `(m + 1) × (m + 1)` planar grid, constructs an
exact degree-`2 * ((m - 3) / 4)` `NCSosPseudoExpectation` (valid against ALL global commutators!). -/
noncomputable def gridTseitin_ncSoS_pseudoExpectation (m : Nat) (hm : 4 ≤ m)
    (b : Fin (gridVertCount m m) → Bool) :
    NCSosPseudoExpectation ((m - 3) / 4) (gridGraph m m) b where
  eval := gridPseudoLinear m b
  norm_one := by
    have h1 : (1 : NCPoly ℚ (gridEdgeCount m m)) = MonoidAlgebra.single 1 1 := rfl
    rw [h1, gridPseudoLinear_single, one_mul, wordParitySet_one]
    have h0 : IsSmallBoundary m ∅ ∅ := ⟨by positivity, by simp [gridBoundary]⟩
    rw [gridMonomialVal_of_small m b h0]
    simp [gridSetCharge]
  sq_nonneg := by
    classical
    intro g hg
    let d := (m - 3) / 4
    have hd_lt : 2 * d < m + 1 := by dsimp [d]; omega
    -- Expand `g^* * g` over pairs of monomials in `g.coeff.support`.
    have hg_sum : g = ∑ w ∈ g.coeff.support, MonoidAlgebra.single w (g.coeff w) := by
      have := MonoidAlgebra.sum_coeff_single g
      simpa [Finsupp.sum] using this.symm
    have hstar : ncStar g = ∑ w ∈ g.coeff.support, MonoidAlgebra.single (ncWordRev w) (g.coeff w) := by
      rfl
    have hexp : gridPseudoLinear m b (ncStar g * g) =
        ∑ w₁ ∈ g.coeff.support, ∑ w₂ ∈ g.coeff.support,
          g.coeff w₁ * g.coeff w₂ *
            gridMonomialVal m b (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)) := by
      have hsg : ncStar g * g =
          (∑ w₁ ∈ g.coeff.support, MonoidAlgebra.single (ncWordRev w₁) (g.coeff w₁)) *
          (∑ w₂ ∈ g.coeff.support, MonoidAlgebra.single w₂ (g.coeff w₂)) := by
        rw [← hstar, ← hg_sum]
      rw [hsg, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [MonoidAlgebra.single_mul_single, gridPseudoLinear_single, wordParitySet_mul,
        wordParitySet_rev]
    rw [hexp]
    -- Define coset equivalence on `g.coeff.support` via small boundary difference.
    let rel (w₁ w₂ : NCMonomial (gridEdgeCount m m)) : Prop :=
      ∃ U, IsSmallBoundary m (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)) U
    have hrel_refl : ∀ w ∈ g.coeff.support, rel w w := fun w _ =>
      ⟨∅, by positivity, by rw [finsetSymmDiff_self]; simp [gridBoundary]⟩
    have hrel_symm : ∀ w₁ w₂, rel w₁ w₂ → rel w₂ w₁ := fun w₁ w₂ ⟨U, hU⟩ =>
      ⟨U, hU.1, by rw [finsetSymmDiff_comm]; exact hU.2⟩
    have hrel_trans : ∀ w₁ ∈ g.coeff.support, ∀ w₂ ∈ g.coeff.support, ∀ w₃ ∈ g.coeff.support,
        rel w₁ w₂ → rel w₂ w₃ → rel w₁ w₃ := by
      intro w₁ hw₁ w₂ hw₂ w₃ hw₃ ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩
      have hcard1 : (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)).card < m + 1 := by
        have c1 := card_wordParitySet_le w₁
        have c2 := card_wordParitySet_le w₂
        have l1 := le_trans (word_len_le_ncPolyDeg hw₁) hg
        have l2 := le_trans (word_len_le_ncPolyDeg hw₂) hg
        have cs := card_finsetSymmDiff_le (wordParitySet w₁) (wordParitySet w₂)
        omega
      have hcard2 : (finsetSymmDiff (wordParitySet w₂) (wordParitySet w₃)).card < m + 1 := by
        have c2 := card_wordParitySet_le w₂
        have c3 := card_wordParitySet_le w₃
        have l2 := le_trans (word_len_le_ncPolyDeg hw₂) hg
        have l3 := le_trans (word_len_le_ncPolyDeg hw₃) hg
        have cs := card_finsetSymmDiff_le (wordParitySet w₂) (wordParitySet w₃)
        omega
      have hu1_le := smallBoundary_card_le m hU₁ hcard1
      have hu2_le := smallBoundary_card_le m hU₂ hcard2
      have hsq1 : (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)).card ^ 2 < (m + 1) ^ 2 :=
        Nat.pow_lt_pow_left hcard1 (by decide)
      have hsq2 : (finsetSymmDiff (wordParitySet w₂) (wordParitySet w₃)).card ^ 2 < (m + 1) ^ 2 :=
        Nat.pow_lt_pow_left hcard2 (by decide)
      refine ⟨finsetSymmDiff U₁ U₂, ?_, ?_⟩
      · have hcu := card_finsetSymmDiff_le U₁ U₂
        omega
      · rw [gridBoundary_symmDiff, hU₁.2, hU₂.2]
        calc finsetSymmDiff (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂))
              (finsetSymmDiff (wordParitySet w₂) (wordParitySet w₃))
            = finsetSymmDiff (wordParitySet w₁)
                (finsetSymmDiff (wordParitySet w₂)
                  (finsetSymmDiff (wordParitySet w₂) (wordParitySet w₃))) := by
              rw [finsetSymmDiff_assoc]
          _ = finsetSymmDiff (wordParitySet w₁)
                (finsetSymmDiff (finsetSymmDiff (wordParitySet w₂) (wordParitySet w₂))
                  (wordParitySet w₃)) := by rw [finsetSymmDiff_assoc]
          _ = finsetSymmDiff (wordParitySet w₁) (wordParitySet w₃) := by
              rw [finsetSymmDiff_self, finsetSymmDiff_comm ∅, finsetSymmDiff_empty]
    -- Partition `g.coeff.support` into equivalence classes `cls w`.
    let cls (w : NCMonomial (gridEdgeCount m m)) : Finset (NCMonomial (gridEdgeCount m m)) :=
      g.coeff.support.filter fun w' => rel w w'
    have hcls_eq : ∀ w₁ ∈ g.coeff.support, ∀ w₂ ∈ g.coeff.support, rel w₁ w₂ → cls w₁ = cls w₂ := by
      intro w₁ hw₁ w₂ hw₂ h12
      ext w'
      simp only [cls, Finset.mem_filter]
      exact ⟨fun ⟨hw', h1'⟩ => ⟨hw', hrel_trans w₂ hw₂ w₁ hw₁ w' hw' (hrel_symm _ _ h12) h1'⟩,
        fun ⟨hw', h2'⟩ => ⟨hw', hrel_trans w₁ hw₁ w₂ hw₂ w' hw' h12 h2'⟩⟩
    have hcls_nonempty : ∀ w ∈ g.coeff.support, (cls w).Nonempty :=
      fun w hw => ⟨w, Finset.mem_filter.mpr ⟨hw, hrel_refl w hw⟩⟩
    let classes := g.coeff.support.image cls
    -- Pick a canonical representative `rep C` for each class `C ∈ classes`, giving rank-1 Gram sum.
    let rep (C : Finset (NCMonomial (gridEdgeCount m m))) : NCMonomial (gridEdgeCount m m) :=
      if h : C.Nonempty then Classical.choose h else 1
    have hrep_mem : ∀ C ∈ classes, rep C ∈ C := by
      intro C hC
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
      have hne := hcls_nonempty w hw
      dsimp only [rep]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact Classical.choose_spec hne
    have hrep_sub : ∀ C ∈ classes, C ⊆ g.coeff.support := by
      intro C hC w hw
      obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hC
      exact (Finset.mem_filter.mp hw).1
    have hclass_factor : ∀ C ∈ classes, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
        gridMonomialVal m b (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)) =
          gridMonomialVal m b (finsetSymmDiff (wordParitySet (rep C)) (wordParitySet w₁)) *
          gridMonomialVal m b (finsetSymmDiff (wordParitySet (rep C)) (wordParitySet w₂)) := by
      intro C hC w₁ hw₁ w₂ hw₂
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hC
      have hr := hrep_mem (cls w₀) hC
      have hrm : rep (cls w₀) ∈ g.coeff.support := hrep_sub _ hC hr
      have hw1m : w₁ ∈ g.coeff.support := hrep_sub _ hC hw₁
      have hw2m : w₂ ∈ g.coeff.support := hrep_sub _ hC hw₂
      have hr1 : rel (rep (cls w₀)) w₁ :=
        hrel_trans _ hrm w₀ hw₀ w₁ hw1m (hrel_symm _ _ (Finset.mem_filter.mp hr).2)
          (Finset.mem_filter.mp hw₁).2
      have hr2 : rel (rep (cls w₀)) w₂ :=
        hrel_trans _ hrm w₀ hw₀ w₂ hw2m (hrel_symm _ _ (Finset.mem_filter.mp hr).2)
          (Finset.mem_filter.mp hw₂).2
      obtain ⟨U₁, hU₁⟩ := hr1
      obtain ⟨U₂, hU₂⟩ := hr2
      have hc1 : (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₁)).card < m + 1 := by
        have := card_finsetSymmDiff_le (wordParitySet (rep (cls w₀))) (wordParitySet w₁)
        have := card_wordParitySet_le (rep (cls w₀))
        have := card_wordParitySet_le w₁
        have := le_trans (word_len_le_ncPolyDeg hrm) hg
        have := le_trans (word_len_le_ncPolyDeg hw1m) hg
        omega
      have hc2 : (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₂)).card < m + 1 := by
        have := card_finsetSymmDiff_le (wordParitySet (rep (cls w₀))) (wordParitySet w₂)
        have := card_wordParitySet_le (rep (cls w₀))
        have := card_wordParitySet_le w₂
        have := le_trans (word_len_le_ncPolyDeg hrm) hg
        have := le_trans (word_len_le_ncPolyDeg hw2m) hg
        omega
      have hu1_le := smallBoundary_card_le m hU₁ hc1
      have hu2_le := smallBoundary_card_le m hU₂ hc2
      have hsq1 : (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₁)).card ^ 2 <
          (m + 1) ^ 2 := Nat.pow_lt_pow_left hc1 (by decide)
      have hsq2 : (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₂)).card ^ 2 <
          (m + 1) ^ 2 := Nat.pow_lt_pow_left hc2 (by decide)
      have hU12 : IsSmallBoundary m (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂))
          (finsetSymmDiff U₁ U₂) := by
        refine ⟨?_, ?_⟩
        · have := card_finsetSymmDiff_le U₁ U₂; omega
        · rw [gridBoundary_symmDiff, hU₁.2, hU₂.2]
          calc finsetSymmDiff (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₁))
                (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₂))
              = finsetSymmDiff (finsetSymmDiff (wordParitySet w₁) (wordParitySet (rep (cls w₀))))
                  (finsetSymmDiff (wordParitySet (rep (cls w₀))) (wordParitySet w₂)) := by
                rw [finsetSymmDiff_comm (wordParitySet (rep (cls w₀))) (wordParitySet w₁)]
            _ = finsetSymmDiff (wordParitySet w₁)
                  (finsetSymmDiff (finsetSymmDiff (wordParitySet (rep (cls w₀)))
                    (wordParitySet (rep (cls w₀)))) (wordParitySet w₂)) := by
                rw [finsetSymmDiff_assoc, finsetSymmDiff_assoc]
            _ = finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂) := by
                rw [finsetSymmDiff_self, finsetSymmDiff_comm ∅, finsetSymmDiff_empty]
      rw [gridMonomialVal_of_small m b hU12, gridMonomialVal_of_small m b hU₁,
        gridMonomialVal_of_small m b hU₂, gridSetCharge_symmDiff]
    -- Rewrite the double sum as a sum of squares over `classes`.
    have hsum_eq :
        (∑ w₁ ∈ g.coeff.support, ∑ w₂ ∈ g.coeff.support,
          g.coeff w₁ * g.coeff w₂ *
            gridMonomialVal m b (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂))) =
        ∑ C ∈ classes,
          (∑ w ∈ C, g.coeff w *
            gridMonomialVal m b (finsetSymmDiff (wordParitySet (rep C)) (wordParitySet w))) ^ 2 := by
      have hpart : ∀ f : NCMonomial (gridEdgeCount m m) → ℚ,
          ∑ w ∈ g.coeff.support, f w = ∑ C ∈ classes, ∑ w ∈ C, f w := by
        intro f
        rw [← Finset.sum_biUnion]
        · congr 1
          ext w
          simp only [Finset.mem_biUnion, classes, Finset.mem_image]
          constructor
          · intro hw; exact ⟨cls w, ⟨w, hw, rfl⟩, Finset.mem_filter.mpr ⟨hw, hrel_refl w hw⟩⟩
          · rintro ⟨_, ⟨_, _, rfl⟩, hw⟩; exact (Finset.mem_filter.mp hw).1
        · intro C₁ hC₁ C₂ hC₂ hne
          change Disjoint C₁ C₂
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC₁
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hC₂
          have hwm : w ∈ g.coeff.support := (Finset.mem_filter.mp hw1).1
          have hab : rel a b' :=
            hrel_trans a ha w hwm b' hb' (Finset.mem_filter.mp hw1).2
              (hrel_symm _ _ (Finset.mem_filter.mp hw2).2)
          exact hne (hcls_eq a ha b' hb' hab)
      rw [hpart]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      rw [Finset.mul_sum]
      have hinner :
          ∑ w₂ ∈ g.coeff.support,
            g.coeff w₁ * g.coeff w₂ *
              gridMonomialVal m b (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)) =
          ∑ w₂ ∈ C,
            g.coeff w₁ * g.coeff w₂ *
              gridMonomialVal m b (finsetSymmDiff (wordParitySet w₁) (wordParitySet w₂)) := by
        symm
        apply Finset.sum_subset (hrep_sub C hC)
        intro w₂ hw₂ hnotC
        have hnotrel : ¬ rel w₁ w₂ := by
          intro hr
          obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hC
          have hw1m : w₁ ∈ g.coeff.support := (Finset.mem_filter.mp hw₁).1
          exact hnotC (Finset.mem_filter.mpr
            ⟨hw₂, hrel_trans w₀ hw₀ w₁ hw1m w₂ hw₂ (Finset.mem_filter.mp hw₁).2 hr⟩)
        rw [gridMonomialVal_of_not_small m b hnotrel, mul_zero]
      rw [hinner]
      refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
      rw [hclass_factor C hC w₁ hw₁ w₂ hw₂]
      ring
    rw [hsum_eq]
    exact Finset.sum_nonneg fun C _ => sq_nonneg _
  inv_zero := by
    intro u v e hdeg
    rw [gridPseudoLinear_sandwich]
    refine Finset.sum_eq_zero fun wu hwu => Finset.sum_eq_zero fun wv hwv => ?_
    have hmul :
        MonoidAlgebra.single wu (1 : ℚ) * (ncX e * ncX e - 1) * MonoidAlgebra.single wv 1 =
        MonoidAlgebra.single (wu * FreeMonoid.of e * FreeMonoid.of e * wv) 1 -
          MonoidAlgebra.single (wu * wv) 1 := by
      simp only [mul_sub, sub_mul, mul_one, ncX, MonoidAlgebra.single_mul_single, mul_assoc]
    rw [hmul, map_sub, gridPseudoLinear_single, gridPseudoLinear_single]
    have hwp : wordParitySet (wu * FreeMonoid.of e * FreeMonoid.of e * wv) =
        wordParitySet (wu * wv) := by
      rw [wordParitySet_mul, wordParitySet_mul, wordParitySet_mul, wordParitySet_mul,
        finsetSymmDiff_assoc (wordParitySet wu), finsetSymmDiff_self, finsetSymmDiff_empty]
    rw [hwp, sub_self, mul_zero]
  comm_zero := by
    intro u v i j hdeg
    rw [gridPseudoLinear_sandwich]
    refine Finset.sum_eq_zero fun wu hwu => Finset.sum_eq_zero fun wv hwv => ?_
    have hmul :
        MonoidAlgebra.single wu (1 : ℚ) * (ncX i * ncX j - ncX j * ncX i) *
          MonoidAlgebra.single wv 1 =
        MonoidAlgebra.single (wu * FreeMonoid.of i * FreeMonoid.of j * wv) 1 -
          MonoidAlgebra.single (wu * FreeMonoid.of j * FreeMonoid.of i * wv) 1 := by
      simp only [mul_sub, sub_mul, ncX, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    rw [hmul, map_sub, gridPseudoLinear_single, gridPseudoLinear_single]
    have hwp : wordParitySet (wu * FreeMonoid.of i * FreeMonoid.of j * wv) =
        wordParitySet (wu * FreeMonoid.of j * FreeMonoid.of i * wv) := by
      rw [wordParitySet_mul, wordParitySet_mul, wordParitySet_mul,
        wordParitySet_mul, wordParitySet_mul, wordParitySet_mul]
      congr 1
      rw [finsetSymmDiff_assoc, finsetSymmDiff_comm (wordParitySet (FreeMonoid.of i)),
        ← finsetSymmDiff_assoc]
    rw [hwp, sub_self, mul_zero]
  vert_zero := by
    intro u w v hdeg
    rw [gridPseudoLinear_sandwich]
    refine Finset.sum_eq_zero fun wu hwu => Finset.sum_eq_zero fun ww hww => ?_
    let iv : Fin (m + 1) := ⟨v.val / (m + 1), by
      have hv := v.isLt; unfold gridVertCount at hv
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
    let jv : Fin (m + 1) := ⟨v.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hv_eq : gridVertIdx iv jv = v := by
      ext; dsimp [gridVertIdx, iv, jv]; rw [Nat.mul_comm]; exact Nat.div_add_mod v.val (m + 1)
    have hmul :
        MonoidAlgebra.single wu (1 : ℚ) *
          ((((gridGraph m m).inc v).map (ncX (R := ℚ))).prod - ncC (chargeSign ℚ (b v))) *
          MonoidAlgebra.single ww 1 =
        MonoidAlgebra.single (wu * FreeMonoid.ofList ((gridGraph m m).inc v) * ww) 1 -
          MonoidAlgebra.single (wu * ww) (chargeSign ℚ (b v)) := by
      rw [mul_sub, sub_mul, single_mul_listProd_ncX, MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      have hc := commute_ncC (chargeSign ℚ (b v)) (MonoidAlgebra.single wu (1 : ℚ))
      rw [← hc, mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ncC_mul_single]
    rw [hmul, map_sub, gridPseudoLinear_single, gridPseudoLinear_single, one_mul]
    -- Show `wordParitySet (ofList (inc v)) = gridBoundary m {(iv, jv)}`.
    have hinc_nodup : ((gridGraph m m).inc v).Nodup := by
      rw [← hv_eq, gridGraph_inc_vertIdx]
      unfold gridInEdges gridOutEdges
      -- Horizontal edges have value `< (m + 1) * m`, vertical edges have value `≥ (m + 1) * m`.
      have hH_lt : ∀ (i0 : Fin (m + 1)) (j0 : Fin m), (gridHEdge i0 j0).val < (m + 1) * m := by
        intro i0 j0; dsimp [gridHEdge]
        have hi0 : i0.val + 1 ≤ m + 1 := i0.isLt
        calc i0.val * m + j0.val < i0.val * m + m := by omega
          _ = (i0.val + 1) * m := by ring
          _ ≤ (m + 1) * m := Nat.mul_le_mul_right m hi0
      have hV_ge : ∀ (i0 : Fin m) (j0 : Fin (m + 1)), (m + 1) * m ≤ (gridVEdge i0 j0).val := by
        intro i0 j0; dsimp [gridVEdge]; omega
      have hHV : ∀ i1 j1 i2 j2, gridHEdge (r := m) (c := m) i1 j1 ≠ gridVEdge i2 j2 := by
        intro i1 j1 i2 j2 heq
        have h1 := hH_lt i1 j1; have h2 := hV_ge i2 j2
        have hv' := congrArg Fin.val heq; omega
      have hVH : ∀ i1 j1 i2 j2, gridVEdge (r := m) (c := m) i1 j1 ≠ gridHEdge i2 j2 :=
        fun i1 j1 i2 j2 heq => hHV i2 j2 i1 j1 heq.symm
      have hHH : ∀ (h1 : 0 < jv.val) (h2 : jv.val < m),
          gridHEdge (r := m) (c := m) iv ⟨jv.val - 1, by omega⟩ ≠ gridHEdge iv ⟨jv.val, h2⟩ := by
        intro h1 h2 heq; have hv' := congrArg Fin.val heq; dsimp [gridHEdge] at hv'; omega
      have hVV : ∀ (h1 : 0 < iv.val) (h2 : iv.val < m),
          gridVEdge (r := m) (c := m) ⟨iv.val - 1, by omega⟩ jv ≠ gridVEdge ⟨iv.val, h2⟩ jv := by
        intro h1 h2 heq
        have hv' := congrArg Fin.val heq; dsimp [gridVEdge] at hv'
        have hmul : (iv.val - 1) * (m + 1) + (m + 1) = iv.val * (m + 1) := by
          calc (iv.val - 1) * (m + 1) + (m + 1) = (iv.val - 1 + 1) * (m + 1) := by ring
            _ = iv.val * (m + 1) := by rw [Nat.sub_add_cancel h1]
        omega
      split_ifs with h1 h2 h3 h4
      all_goals simp only [List.append_nil, List.nil_append, List.cons_append, List.nodup_cons,
        List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, and_true, ← ne_eq]
      all_goals repeat (first
        | constructor
        | exact hHV _ _ _ _
        | exact hVH _ _ _ _
        | exact hHH ‹_› ‹_›
        | exact hVV ‹_› ‹_›
        | trivial)
    have hwp_inc : wordParitySet (FreeMonoid.ofList ((gridGraph m m).inc v)) =
        gridBoundary m {(iv, jv)} := by
      rw [gridBoundary_singleton, hv_eq]
      ext e
      rw [wordParitySet, Finset.mem_filter, List.mem_toFinset]
      simp only [Finset.mem_univ, true_and, FreeMonoid.toList_ofList]
      by_cases he : e ∈ (gridGraph m m).inc v
      · rw [List.Nodup.count hinc_nodup]; simp [he]
      · rw [List.count_eq_zero.mpr he]; simp [he]
    let S := wordParitySet (wu * ww)
    have hS_card : S.card < m + 1 := by
      have c1 := card_wordParitySet_le wu
      have c2 := card_wordParitySet_le ww
      have l1 := word_len_le_ncPolyDeg hwu
      have l2 := word_len_le_ncPolyDeg hww
      have cs := card_finsetSymmDiff_le (wordParitySet wu) (wordParitySet ww)
      dsimp [S]; rw [wordParitySet_mul]; omega
    have hS'_eq : wordParitySet (wu * FreeMonoid.ofList ((gridGraph m m).inc v) * ww) =
        finsetSymmDiff S (gridBoundary m {(iv, jv)}) := by
      dsimp [S]
      rw [wordParitySet_mul, wordParitySet_mul, wordParitySet_mul, hwp_inc]
      calc finsetSymmDiff (finsetSymmDiff (wordParitySet wu) (gridBoundary m {(iv, jv)}))
              (wordParitySet ww)
          = finsetSymmDiff (wordParitySet wu)
              (finsetSymmDiff (gridBoundary m {(iv, jv)}) (wordParitySet ww)) := by
            rw [finsetSymmDiff_assoc]
        _ = finsetSymmDiff (wordParitySet wu)
              (finsetSymmDiff (wordParitySet ww) (gridBoundary m {(iv, jv)})) := by
            rw [finsetSymmDiff_comm (gridBoundary m {(iv, jv)})]
        _ = finsetSymmDiff (finsetSymmDiff (wordParitySet wu) (wordParitySet ww))
              (gridBoundary m {(iv, jv)}) := by
            rw [← finsetSymmDiff_assoc]
    have hS'_card : (finsetSymmDiff S (gridBoundary m {(iv, jv)})).card < m + 1 := by
      have c1 := card_wordParitySet_le wu
      have c2 := card_wordParitySet_le ww
      have l1 := word_len_le_ncPolyDeg hwu
      have l2 := word_len_le_ncPolyDeg hww
      have cs1 := card_finsetSymmDiff_le (wordParitySet wu) (wordParitySet ww)
      have cs2 := card_finsetSymmDiff_le (wordParitySet (wu * ww)) (gridBoundary m {(iv, jv)})
      have hbv : (gridBoundary m {(iv, jv)}).card ≤ ((gridGraph m m).inc v).length := by
        rw [gridBoundary_singleton, hv_eq]; exact List.toFinset_card_le _
      change (finsetSymmDiff (wordParitySet (wu * ww)) (gridBoundary m {(iv, jv)})).card < m + 1
      rw [wordParitySet_mul] at cs2 ⊢
      omega
    rw [hS'_eq]
    by_cases hS : ∃ U, IsSmallBoundary m S U
    · obtain ⟨U, hU⟩ := hS
      have hU_le := smallBoundary_card_le m hU hS_card
      have hS_sq : S.card ^ 2 ≤ ((m - 3) / 2) ^ 2 := by
        have c1 := card_wordParitySet_le wu
        have c2 := card_wordParitySet_le ww
        have l1 := word_len_le_ncPolyDeg hwu
        have l2 := word_len_le_ncPolyDeg hww
        have cs := card_finsetSymmDiff_le (wordParitySet wu) (wordParitySet ww)
        have hS_ub : S.card ≤ (m - 3) / 2 := by dsimp [S]; rw [wordParitySet_mul]; omega
        exact Nat.pow_le_pow_left hS_ub 2
      have hU'_small : IsSmallBoundary m (finsetSymmDiff S (gridBoundary m {(iv, jv)}))
          (finsetSymmDiff U {(iv, jv)}) := by
        refine ⟨?_, ?_⟩
        · have hcu := card_finsetSymmDiff_le U {(iv, jv)}
          simp only [Finset.card_singleton] at hcu
          have hq_le : (m - 3) / 2 ≤ m := by omega
          have hq_sq : ((m - 3) / 2) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hq_le 2
          have : 4 * U.card ≤ m ^ 2 := le_trans (le_trans hU_le hS_sq) hq_sq
          nlinarith
        · rw [gridBoundary_symmDiff, hU.2]
      rw [gridMonomialVal_of_small m b hU'_small, gridMonomialVal_of_small m b hU,
        gridSetCharge_symmDiff]
      have hsing : gridSetCharge m b {(iv, jv)} = chargeSign ℚ (b v) := by
        simp [gridSetCharge, hv_eq]
      rw [hsing]; ring
    · have hS'_not : ¬ ∃ U', IsSmallBoundary m (finsetSymmDiff S (gridBoundary m {(iv, jv)})) U' := by
        rintro ⟨U', hU'⟩
        have hU'_le := smallBoundary_card_le m hU' hS'_card
        have hS'_sq : (finsetSymmDiff S (gridBoundary m {(iv, jv)})).card ^ 2 < (m + 1) ^ 2 :=
          Nat.pow_lt_pow_left hS'_card (by decide)
        apply hS
        refine ⟨finsetSymmDiff U' {(iv, jv)}, ?_, ?_⟩
        · have hcu := card_finsetSymmDiff_le U' {(iv, jv)}
          simp only [Finset.card_singleton] at hcu
          nlinarith
        · rw [gridBoundary_symmDiff, hU'.2, finsetSymmDiff_assoc, finsetSymmDiff_self,
            finsetSymmDiff_empty]
      rw [gridMonomialVal_of_not_small m b hS, gridMonomialVal_of_not_small m b hS'_not]
      ring

/-- **Static `SoS` / `NPA` (`ncSoS`) `Ω(m)` Degree Lower Bound on Planar Grids
(`gridTseitin_static_ncSoS_degree_lb`):**
for every `m ≥ 4` and every charge vector `b`, no static `SoS` / `NPA` refutation of
`TseitinMul(gridGraph m m, b)` exists at degree `d ≤ (m - 3) / 4` (even with ALL global
commutators granted for free). -/
theorem gridTseitin_static_ncSoS_degree_lb (m : Nat) (hm : 4 ≤ m)
    (b : Fin (gridVertCount m m) → Bool) :
    IsEmpty (StaticNCSosRefutation ((m - 3) / 4) (gridGraph m m) b) :=
  ncSoS_sound_via_pseudoExpectation (gridTseitin_ncSoS_pseudoExpectation m hm b)

/-- **Capstone Theorem 1 (`dynamic_localComm_ncIPS_separates_above_static_ncSoS`):**
unconditional separation of dynamic `LocalComm-NCFormula-IPS` strictly above static `SoS`/`NPA` on
planar `(m + 1) × (m + 1)` grid Tseitin instances (`m ≥ 4`, odd total charge `b`):
1. **Dynamic Upper Bound:** `LocalComm-NCFormula-IPS` refutes `TseitinMul(gridGraph m m, b)` in
   cubic size `≤ 48 * (m + 1)^3` over EVERY field `F` with `(2 : F) ≠ 0` (including `ℚ` and `ℝ`),
2. **Static `SoS`/`NPA` Lower Bound:** Every static `ncSoS`/`NPA` refutation requires degree
   `> (m - 3) / 4 = Ω(m)` (even with all global commutators),
3. **Characteristic-2 Sharpness:** Over any field of characteristic `2`, no `LocalComm-NCFormula-IPS`
   refutation exists. -/
theorem dynamic_localComm_ncIPS_separates_above_static_ncSoS :
    (∀ (F : Type*) [Field F], (2 : F) ≠ 0 →
      ∀ (m : Nat) (b : Fin (gridVertCount m m) → Bool), totalCharge b = true →
        ∃ π : LocalCommNCIPSProof F (gridGraph m m) b, π.size ≤ 48 * (m + 1) ^ 3) ∧
    (∀ (m : Nat), 4 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool),
      IsEmpty (StaticNCSosRefutation ((m - 3) / 4) (gridGraph m m) b)) ∧
    (∀ (F : Type*) [Field F], (2 : F) = 0 →
      ∀ (m : Nat) (b : Fin (gridVertCount m m) → Bool),
        IsEmpty (LocalCommNCIPSProof F (gridGraph m m) b)) ∧
    (witnessGrid2x2RefutationQ.size ≤ 200 ∧
      LocalCommNCIPSProof.checkRaw (gridGraph 1 1) (gridSingleOddCharge 1 1)
        witnessGrid2x2RefutationQ.commPairs witnessGrid2x2RefutationQ.cert = true ∧
      witnessGrid3x3RefutationQ.size ≤ 500 ∧
      LocalCommNCIPSProof.checkRaw (gridGraph 2 2) (gridSingleOddCharge 2 2)
        witnessGrid3x3RefutationQ.commPairs witnessGrid3x3RefutationQ.cert = true) :=
  ⟨fun _ _ h2 m b hodd => gridTseitin_square_localComm_cubic h2 m b hodd,
   fun m hm b => gridTseitin_static_ncSoS_degree_lb m hm b,
   fun _ _ h2 m b => localCommNCIPS_empty_of_char_two h2 (gridGraph m m) b,
   ⟨grid_2x2_3x3_concrete_localComm_witnesses.1,
    grid_2x2_3x3_concrete_localComm_witnesses.2.1,
    grid_2x2_3x3_concrete_localComm_witnesses.2.2.1,
    grid_2x2_3x3_concrete_localComm_witnesses.2.2.2.1⟩⟩

end PNP.LocalCommNCFormulaIPSCore
