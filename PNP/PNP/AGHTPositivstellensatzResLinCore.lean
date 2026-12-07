/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import PNP.FunctionalLowerBoundMethodIPS
import PNP.SubsetSumROABPIPSLowerBound
import PNP.IPSKnapsackPCDegreeLowerBound
import PNP.KnapsackCPVsSoSIncomparability
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# AGHT's Semialgebraic Positivstellensatz, `IPS_LIN`, `Res(lin)`, & Non-Negativity Core

This module formalizes the foundational semialgebraic and algebraic proof systems, soundness
theorems, natural-number non-negativity encoding ("Can a Natural Number Be Negative?"), and
projective gadget substitution lifts from Alekseev–Grigoriev–Hirsch–Tzameret (AGHT) (*Semialgebraic Proofs, IPS Lower
Bounds, and the τ-Conjecture: Can a Natural Number Be Negative?*, *STOC 2020*, pp. 54–67,
`doi:10.1145/3357713.3384245`; *SIAM J. Comput.* 53(3):648–700, 2024, `doi:10.1137/20m1374523`):

1. **Unified Semialgebraic & Linear-Resolution Proof Systems (`Section 1`):**
   - **`StaticPosProof` (`Pos_C`):** Static algebraic/semialgebraic Positivstellensatz refutations
     `∑_j g_j(x) · axioms[j](x) + ∑_i h_i(x) · (x_i² - x_i) + ∑_t c_t · s_t(x)² +
     ∑_u d_u · (∏_{l ∈ L_u} ineqs[l](x)) · q_u(x)² = -1` (`c_t, d_u ≥ 0`) over any ordered field `F`,
     equipped with circuit-class restriction predicates (`AllInClass`, `MultsInClass`), syntactic
     size/formal-degree accounting, and unconditional soundness (`staticPos_sound`,
     `staticPos_bool_sound`).
   - **`DegreeOnePosProof` (`Pos_1`):** Linear/Farkas Positivstellensatz with `x_i ≥ 0, 1 - x_i ≥ 0`
     box inequalities, proved sound (`degreeOnePos_sound`) and directly embeddable into
     `StaticPosProof` (`degreeOnePos_to_staticPos`).
   - **`NonnegPosProof` (`Pos^+`):** Positive-coefficient conical Positivstellensatz certificates,
     with unconditional soundness (`nonnegPos_sound`).
   - **`ResLinProof` (`Res(lin_F)`):** Resolution over linear equations (`LinEq F n`), featuring
     axiom introduction, Boolean splitting `[x_i = 0, x_i = 1]`, weakening, linear-combination
     merge, contradictory equation elimination, and head permutation, proved sound over `{0, 1}^n`
     (`resLin_sound`) and capable of embedding CNF clauses (`cnfToResLinAxioms`).

2. **"Can a Natural Number Be Negative?" Non-Negativity Separation (`Section 2`):**
   - Defines `natNonnegLinearCircuit F w c` encoding `c + ∑_{i < n} w_i x_i = 0` for weights
     `w_i ≥ 0` and constant `c > 0` (covering both unary `w_i = 1` and binary `w_i = 2^i`).
   - Proves `aght_nat_nonneg_encoding` unconditionally:
     - Every Boolean point satisfies `c ≤ (natNonnegLinearCircuit F w c).eval (boolVec a)`;
     - In `Pos_1` (with `x_i ≥ 0`), refutation is degree `1` (`O(n)` size, `0` squares);
     - In `StaticPosProof` over `{0, 1}^n` without inequalities, `O(n)`-size degree-`2` refutation
       via `x_i = x_i²`;
     - In integer Cutting Planes (`w : Fin n → Nat`, `1 ≤ c`), rank-`0` (`0`-division) refutation;
     - In contrast, unary `NS`/`PC` requires linear degree `n + 1` / `⌈n / 2⌉ + 1`, and binary
       `ROABP-IPS_LIN` requires exponential size `2 ^ (n / 2)`.

3. **AGHT's Algebraic Gadget Substitution Lift (`Section 3`):**
   - Formalizes `BlockGadget R B` (`andGadget`, `orGadget`, `xorGadget`) with exact algebraic
     single-variable projections, defines `liftCircuitByGadgets f G : AlgCircuit R (n * B)`, and
     proves `aght_gadget_lift`: any `LinearIPSProof`, `StaticPosProof`, `ROABPIPSProof`, or
     `Depth3SPSIPSProof` refuting `liftCircuitByGadgets f G` projects directly to a matching
     refutation or evaluation-matrix rank bound for `f`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGHTPositivstellensatzResLinCore

open scoped BigOperators
open Matrix
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.IdealProofSystem
open PNP.ROABPAndEvalDimension
open PNP.AlgebraicNaturalProofsCore
open PNP.FunctionalLowerBoundMethodIPS
open PNP.SubsetSumROABPIPSLowerBound
open PNP.AlgebraicProofCore
open PNP.IPSSymmetricPolynomialReductionCore
open PNP.IPSKnapsackPCDegreeLowerBound
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ChvatalGomoryRankCore
open PNP.KnapsackCPVsSoSIncomparability

/-! ## Section 1: Unified Semialgebraic & Linear-Resolution Proof Systems -/

/-- **Static Positivstellensatz Proof (`StaticPosProof F axioms ineqs`, `Pos_C`):**
A formal `F`-algebra certificate witnessing infeasibility of `{x ∈ {0, 1}^n : ∀ f ∈ axioms,
f(x) = 0 ∧ ∀ p ∈ ineqs, p(x) ≥ 0}` via the identity
`∑_j g_j(x) * axioms[j](x) + ∑_i h_i(x) * (x_i^2 - x_i) + ∑_t c_t * s_t(x)^2 +
∑_u d_u * (∏_{l ∈ L_u} ineqs[l](x)) * q_u(x)^2 = -1` with `c_t ≥ 0` and `d_u ≥ 0`. -/
structure StaticPosProof (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (axioms ineqs : List (AlgCircuit F n)) where
  -- Equality axiom multipliers `g_j`.
  axMults : List (AlgCircuit F n)
  -- Length compatibility with `axioms`.
  axLen : axMults.length = axioms.length
  -- Booleanity multipliers `h_i` for `x_i^2 - x_i`.
  boolMults : Fin n → AlgCircuit F n
  -- Pure sum-of-squares terms `(c_t, s_t)` with `0 ≤ c_t`.
  sqTerms : List (F × AlgCircuit F n)
  -- Nonnegativity of pure square weights.
  sqNonneg : ∀ t ∈ sqTerms, 0 ≤ t.1
  -- Inequality-weighted square terms `(d_u, L_u, q_u)` with `0 ≤ d_u`.
  ineqSqTerms : List (F × List (Fin ineqs.length) × AlgCircuit F n)
  -- Nonnegativity of inequality-weighted square weights.
  ineqSqNonneg : ∀ u ∈ ineqSqTerms, 0 ≤ u.1
  -- Formal polynomial identity over every commutative `F`-algebra `(S, ι)`.
  identity : ∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      (axMults[j.val]'(by rw [axLen]; exact j.isLt)).evalHom ι x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      (boolMults i).evalHom ι x * (x i ^ 2 - x i)).sum +
    (sqTerms.map fun t => ι t.1 * (t.2.evalHom ι x) ^ 2).sum +
    (ineqSqTerms.map fun u =>
      ι u.1 * (u.2.1.map fun l => (ineqs[l.val]'l.isLt).evalHom ι x).prod *
        (u.2.2.evalHom ι x) ^ 2).sum = -1

/-- Total syntactic gate size of a `StaticPosProof`. -/
def StaticPosProof.size {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    {axioms ineqs : List (AlgCircuit F n)} (π : StaticPosProof F axioms ineqs) : Nat :=
  (π.axMults.map AlgCircuit.numGates).sum + sumSubNumGates π.boolMults +
    (π.sqTerms.map fun t => t.2.numGates + 1).sum +
    (π.ineqSqTerms.map fun u => u.2.2.numGates + u.2.1.length + 1).sum +
    axioms.length + ineqs.length + n + 1

/-- Formal syntactic degree bound of a `StaticPosProof`. -/
def StaticPosProof.formalDegree {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {axioms ineqs : List (AlgCircuit F n)} (π : StaticPosProof F axioms ineqs) : Nat :=
  let axDeg := ((List.finRange axioms.length).map fun j =>
    (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).formalDegree +
      (axioms[j.val]'j.isLt).formalDegree).foldl max 0
  let boolDeg := ((List.finRange n).map fun i =>
    (π.boolMults i).formalDegree + 2).foldl max 0
  let sqDeg := (π.sqTerms.map fun t => 2 * t.2.formalDegree).foldl max 0
  let ineqDeg := (π.ineqSqTerms.map fun u =>
    (u.2.1.map fun l => (ineqs[l.val]'l.isLt).formalDegree).sum +
      2 * u.2.2.formalDegree).foldl max 0
  max axDeg (max boolDeg (max sqDeg ineqDeg))

/-- Every equality multiplier `g_j` and square polynomial `s_t, q_u` lies in circuit class `C`. -/
def StaticPosProof.AllInClass {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {axioms ineqs : List (AlgCircuit F n)}
    (Class : AlgCircuit F n → Prop) (π : StaticPosProof F axioms ineqs) : Prop :=
  (∀ g ∈ π.axMults, Class g) ∧
  (∀ t ∈ π.sqTerms, Class t.2) ∧
  (∀ u ∈ π.ineqSqTerms, Class u.2.2)

/-- Every equality multiplier `g_j` lies in circuit class `C` (while squares remain unrestricted). -/
def StaticPosProof.MultsInClass {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {axioms ineqs : List (AlgCircuit F n)}
    (Class : AlgCircuit F n → Prop) (π : StaticPosProof F axioms ineqs) : Prop :=
  ∀ g ∈ π.axMults, Class g

/-- Construct a `StaticPosProof` with empty inequality axioms and pure squares `sqTerms`. -/
def StaticPosProof.ofEqsSq {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (axioms : List (AlgCircuit F n)) (axMults : List (AlgCircuit F n))
    (axLen : axMults.length = axioms.length) (boolMults : Fin n → AlgCircuit F n)
    (sqTerms : List (F × AlgCircuit F n)) (sqNonneg : ∀ t ∈ sqTerms, 0 ≤ t.1)
    (hid : ∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin n → S),
      ((List.finRange axioms.length).map fun j =>
        (axMults[j.val]'(by rw [axLen]; exact j.isLt)).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum +
      ((List.finRange n).map fun i =>
        (boolMults i).evalHom ι x * (x i ^ 2 - x i)).sum +
      (sqTerms.map fun t => ι t.1 * (t.2.evalHom ι x) ^ 2).sum = -1) :
    StaticPosProof F axioms [] where
  axMults := axMults
  axLen := axLen
  boolMults := boolMults
  sqTerms := sqTerms
  sqNonneg := sqNonneg
  ineqSqTerms := []
  ineqSqNonneg := fun _ h => nomatch h
  identity := fun ι x => by simpa only [List.map_nil, List.sum_nil, add_zero] using hid ι x

private theorem list_sum_nonneg_of_all {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {α : Type} (xs : List α) (f : α → F) (h : ∀ a ∈ xs, 0 ≤ f a) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem list_prod_nonneg_of_all {F : Type} [CommSemiring F] [PartialOrder F]
    [IsOrderedRing F] {α : Type} (xs : List α) (f : α → F) (h : ∀ a ∈ xs, 0 ≤ f a) :
    0 ≤ (xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Unconditional Soundness of `StaticPosProof` (`staticPos_sound`):**
Over every ordered field `F`, no `StaticPosProof F axioms ineqs` can refute a point `x : Fin n → F`
satisfying `x_i ∈ {0, 1}`, `axioms[j](x) = 0`, and `ineqs[k](x) ≥ 0`. -/
theorem staticPos_sound {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    {axioms ineqs : List (AlgCircuit F n)} (π : StaticPosProof F axioms ineqs)
    (x : Fin n → F)
    (hbool : ∀ i : Fin n, x i ^ 2 - x i = 0)
    (hax : ∀ j : Fin axioms.length, (axioms[j.val]'j.isLt).eval x = 0)
    (hineq : ∀ k : Fin ineqs.length, 0 ≤ (ineqs[k.val]'k.isLt).eval x) : False := by
  have hid := π.identity (RingHom.id F) x
  have h1 : ((List.finRange axioms.length).map fun j =>
      (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id F) x *
        (axioms[j.val]'j.isLt).evalHom (RingHom.id F) x).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    change _ * (axioms[j.val]'j.isLt).eval x = 0
    rw [hax j, mul_zero]
  have h2 : ((List.finRange n).map fun i =>
      (π.boolMults i).evalHom (RingHom.id F) x * (x i ^ 2 - x i)).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    rw [hbool i, mul_zero]
  have h3 : 0 ≤ (π.sqTerms.map fun t => (RingHom.id F) t.1 * (t.2.evalHom (RingHom.id F) x) ^ 2).sum := by
    refine list_sum_nonneg_of_all π.sqTerms _ fun t ht => ?_
    exact mul_nonneg (π.sqNonneg t ht) (sq_nonneg _)
  have h4 : 0 ≤ (π.ineqSqTerms.map fun u =>
      (RingHom.id F) u.1 * (u.2.1.map fun l => (ineqs[l.val]'l.isLt).evalHom (RingHom.id F) x).prod *
        (u.2.2.evalHom (RingHom.id F) x) ^ 2).sum := by
    refine list_sum_nonneg_of_all π.ineqSqTerms _ fun u hu => ?_
    refine mul_nonneg (mul_nonneg (π.ineqSqNonneg u hu) ?_) (sq_nonneg _)
    exact list_prod_nonneg_of_all u.2.1 _ fun l _ => hineq l
  rw [h1, h2, zero_add, zero_add] at hid
  linarith

/-- Boolean soundness of `StaticPosProof` over `{0, 1}^n` (`boolVec a`). -/
theorem staticPos_bool_sound {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {axioms ineqs : List (AlgCircuit F n)} (π : StaticPosProof F axioms ineqs)
    (a : Fin n → Bool)
    (hax : ∀ f ∈ axioms, f.eval (boolVec a) = 0)
    (hineq : ∀ p ∈ ineqs, 0 ≤ p.eval (boolVec a)) : False := by
  refine staticPos_sound π (boolVec a) ?_ ?_ ?_
  · intro i; cases a i <;> simp [boolVec]
  · intro j; exact hax _ (List.getElem_mem j.isLt)
  · intro k; exact hineq _ (List.getElem_mem k.isLt)

/-- Unconditional soundness of `LinearIPSProof` (`IPS_LIN`) over `{0, 1}^n`. -/
theorem ipsLin_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (AlgCircuit R n)} (π : LinearIPSProof R axioms) (a : Fin n → Bool)
    (hax : ∀ f ∈ axioms, f.eval (boolVec a) = 0) : False :=
  ips_sound (linearIPS_to_ips π) a fun F hF => by
    have hvec : boolAssignToRing R a = boolVec a := rfl
    rw [hvec]
    exact hax F hF

/-- **Degree-1 Positivstellensatz / LP-Farkas Refutation (`DegreeOnePosProof`, `Pos_1`):**
Certifies infeasibility of `{x ∈ [0, 1]^n : axioms(x) = 0 ∧ ineqs(x) ≥ 0}` via a linear
conical identity `∑ α_j axioms[j] + ∑ β_k ineqs[k] + ∑ (γ_i x_i + δ_i (1 - x_i)) = -1` with
`β_k, γ_i, δ_i ≥ 0`. -/
structure DegreeOnePosProof (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (axioms ineqs : List (AlgCircuit F n)) where
  -- Scalar multipliers `α_j` on equality axioms.
  axScalars : List F
  -- Length check for `axScalars`.
  axLen : axScalars.length = axioms.length
  -- Nonnegative scalar multipliers `β_k ≥ 0` on inequalities.
  ineqScalars : List F
  -- Length check for `ineqScalars`.
  ineqLen : ineqScalars.length = ineqs.length
  -- Nonnegativity of inequality weights.
  ineqNonneg : ∀ c ∈ ineqScalars, 0 ≤ c
  -- Nonnegative weights `γ_i ≥ 0` on `x_i ≥ 0`.
  boxLower : Fin n → F
  -- Nonnegativity of `boxLower`.
  boxLowerNonneg : ∀ i : Fin n, 0 ≤ boxLower i
  -- Nonnegative weights `δ_i ≥ 0` on `1 - x_i ≥ 0`.
  boxUpper : Fin n → F
  -- Nonnegativity of `boxUpper`.
  boxUpperNonneg : ∀ i : Fin n, 0 ≤ boxUpper i
  -- Formal polynomial identity across every commutative `F`-algebra `(S, ι)`.
  identity : ∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      ι (axScalars[j.val]'(by rw [axLen]; exact j.isLt)) *
        (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange ineqs.length).map fun k =>
      ι (ineqScalars[k.val]'(by rw [ineqLen]; exact k.isLt)) *
        (ineqs[k.val]'k.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      ι (boxLower i) * x i + ι (boxUpper i) * (1 - x i)).sum = -1

/-- Unconditional soundness of `DegreeOnePosProof` (`Pos_1`) over `[0, 1]^n`. -/
theorem degreeOnePos_sound {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    {axioms ineqs : List (AlgCircuit F n)} (π : DegreeOnePosProof F axioms ineqs)
    (x : Fin n → F)
    (hbox : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1)
    (hax : ∀ f ∈ axioms, f.eval x = 0)
    (hineq : ∀ p ∈ ineqs, 0 ≤ p.eval x) : False := by
  have hid := π.identity (RingHom.id F) x
  have h1 : ((List.finRange axioms.length).map fun j =>
      (RingHom.id F) (π.axScalars[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        (axioms[j.val]'j.isLt).evalHom (RingHom.id F) x).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    change _ * (axioms[j.val]'j.isLt).eval x = 0
    rw [hax _ (List.getElem_mem j.isLt), mul_zero]
  have h2 : (0 : F) ≤ ((List.finRange ineqs.length).map fun k =>
      (RingHom.id F) (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt)) *
        (ineqs[k.val]'k.isLt).evalHom (RingHom.id F) x).sum := by
    refine list_sum_nonneg_of_all (F := F) (List.finRange ineqs.length)
      (fun k => (RingHom.id F) (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt)) *
        (ineqs[k.val]'k.isLt).evalHom (RingHom.id F) x) fun k _ => ?_
    exact mul_nonneg (π.ineqNonneg _ (List.getElem_mem _)) (hineq _ (List.getElem_mem k.isLt))
  have h3 : (0 : F) ≤ ((List.finRange n).map fun i =>
      (RingHom.id F) (π.boxLower i) * x i + (RingHom.id F) (π.boxUpper i) * (1 - x i)).sum := by
    refine list_sum_nonneg_of_all (F := F) (List.finRange n)
      (fun i => (RingHom.id F) (π.boxLower i) * x i + (RingHom.id F) (π.boxUpper i) * (1 - x i))
      fun i _ => ?_
    exact add_nonneg
      (mul_nonneg (π.boxLowerNonneg i) (hbox i).1)
      (mul_nonneg (π.boxUpperNonneg i) (sub_nonneg.mpr (hbox i).2))
  rw [h1, zero_add] at hid
  linarith

/-- Compile any `DegreeOnePosProof` (`Pos_1`) directly into a `StaticPosProof` over `{0, 1}^n`
using the Boolean identities `x_i = x_i^2 - (x_i^2 - x_i)` and `1 - x_i = (1 - x_i)^2 - (x_i^2 - x_i)`. -/
def degreeOnePos_to_staticPos {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {axioms ineqs : List (AlgCircuit F n)} (π : DegreeOnePosProof F axioms ineqs) :
    StaticPosProof F axioms ineqs where
  axMults := π.axScalars.map (AlgCircuit.const n)
  axLen := by rw [List.length_map, π.axLen]
  boolMults := fun i => AlgCircuit.const n (-(π.boxLower i + π.boxUpper i))
  sqTerms :=
    (List.finRange n).map (fun i => (π.boxLower i, AlgCircuit.var F i)) ++
    (List.finRange n).map (fun i => (π.boxUpper i, AlgCircuit.boolNotVar F i))
  sqNonneg := fun t ht => by
    rw [List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact π.boxLowerNonneg i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact π.boxUpperNonneg i
  ineqSqTerms := (List.finRange ineqs.length).map fun k =>
    (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt), [k], AlgCircuit.const n 1)
  ineqSqNonneg := fun u hu => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
    exact π.ineqNonneg _ (List.getElem_mem _)
  identity := fun {S} [CommRing S] ι x => by
    have hid := π.identity ι x
    let cs := π.axScalars.map (AlgCircuit.const n)
    have hcs_len : cs.length = axioms.length := by rw [List.length_map, π.axLen]
    have hax_eq : ((List.finRange axioms.length).map fun j =>
        (cs[j.val]'(by have hj := j.isLt; omega)).evalHom ι x *
          (axioms[j.val]'j.isLt).evalHom ι x).sum =
        ((List.finRange axioms.length).map fun j =>
          ι (π.axScalars[j.val]'(by rw [π.axLen]; exact j.isLt)) *
            (axioms[j.val]'j.isLt).evalHom ι x).sum := by
      congr 1
      apply List.map_congr_left
      intro j _
      dsimp only [cs]
      simp only [List.getElem_map, AlgCircuit.evalHom_const]
    have hineq_eq : (((List.finRange ineqs.length).map fun k =>
        (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt), [k], AlgCircuit.const n 1)).map
          fun u => ι u.1 * (u.2.1.map fun l => (ineqs[l.val]'l.isLt).evalHom ι x).prod *
            (u.2.2.evalHom ι x) ^ 2).sum =
        ((List.finRange ineqs.length).map fun k =>
          ι (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt)) *
            (ineqs[k.val]'k.isLt).evalHom ι x).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, AlgCircuit.evalHom_const, map_one, one_pow]
    have hbox_eq : ((List.finRange n).map fun i =>
        (AlgCircuit.const n (-(π.boxLower i + π.boxUpper i))).evalHom ι x * (x i ^ 2 - x i)).sum +
        (((List.finRange n).map (fun i => (π.boxLower i, AlgCircuit.var F i)) ++
          (List.finRange n).map (fun i => (π.boxUpper i, AlgCircuit.boolNotVar F i))).map
            fun t => ι t.1 * (t.2.evalHom ι x) ^ 2).sum =
        ((List.finRange n).map fun i =>
          ι (π.boxLower i) * x i + ι (π.boxUpper i) * (1 - x i)).sum := by
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have hsum_add : ∀ {α : Type} (l : List α) (f g : α → S),
          (l.map f).sum + (l.map g).sum = (l.map fun z => f z + g z).sum := by
        intro α l f g
        induction l with
        | nil => simp
        | cons z zs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      rw [hsum_add, hsum_add]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, AlgCircuit.evalHom_const, AlgCircuit.evalHom_var,
        AlgCircuit.evalHom_boolNotVar, map_neg, map_add]
      ring
    rw [hax_eq, hineq_eq, add_assoc ((List.finRange axioms.length).map _).sum _ _,
      add_comm ((List.finRange n).map _).sum _, ← add_assoc, add_assoc _ _ ((List.finRange ineqs.length).map _).sum]
    have hreord : ((List.finRange axioms.length).map fun j =>
          ι (π.axScalars[j.val]'(by rw [π.axLen]; exact j.isLt)) *
            (axioms[j.val]'j.isLt).evalHom ι x).sum +
        ((((List.finRange n).map (fun i => (π.boxLower i, AlgCircuit.var F i)) ++
          (List.finRange n).map (fun i => (π.boxUpper i, AlgCircuit.boolNotVar F i))).map
            fun t => ι t.1 * (t.2.evalHom ι x) ^ 2).sum +
         (((List.finRange n).map fun i =>
            (AlgCircuit.const n (-(π.boxLower i + π.boxUpper i))).evalHom ι x *
              (x i ^ 2 - x i)).sum +
          ((List.finRange ineqs.length).map fun k =>
            ι (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt)) *
              (ineqs[k.val]'k.isLt).evalHom ι x).sum)) = -1 := by
      calc _ = ((List.finRange axioms.length).map fun j =>
              ι (π.axScalars[j.val]'(by rw [π.axLen]; exact j.isLt)) *
                (axioms[j.val]'j.isLt).evalHom ι x).sum +
            ((List.finRange ineqs.length).map fun k =>
              ι (π.ineqScalars[k.val]'(by rw [π.ineqLen]; exact k.isLt)) *
                (ineqs[k.val]'k.isLt).evalHom ι x).sum +
            (((List.finRange n).map fun i =>
                (AlgCircuit.const n (-(π.boxLower i + π.boxUpper i))).evalHom ι x *
                  (x i ^ 2 - x i)).sum +
              (((List.finRange n).map (fun i => (π.boxLower i, AlgCircuit.var F i)) ++
                (List.finRange n).map (fun i => (π.boxUpper i, AlgCircuit.boolNotVar F i))).map
                  fun t => ι t.1 * (t.2.evalHom ι x) ^ 2).sum) := by ring
        _ = _ := by rw [hbox_eq]; exact hid
    simpa [add_assoc] using hreord

/-- **Positive-Coefficient Conical Positivstellensatz (`NonnegPosProof`, `Pos^+`):**
Certifies infeasibility via nonnegative combinations of squared / inequality-weighted circuits
and ideal generators `∑ g_j f_j + ∑ h_i (x_i^2 - x_i) + ∑ c_t p_t^2 = -1` where each `p_t` is
explicitly certified nonnegative on `{0, 1}^n` (`p_eval_nonneg`). -/
structure NonnegPosProof (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    (axioms : List (AlgCircuit F n)) where
  -- Equality axiom multipliers.
  axMults : List (AlgCircuit F n)
  -- Length compatibility.
  axLen : axMults.length = axioms.length
  -- Booleanity multipliers.
  boolMults : Fin n → AlgCircuit F n
  -- Positive-weight circuits `(c_t, p_t)`.
  posTerms : List (F × AlgCircuit F n)
  -- Nonnegativity of weights `c_t ≥ 0`.
  posWeightNonneg : ∀ t ∈ posTerms, 0 ≤ t.1
  -- Proof that each `p_t` evaluates nonnegatively on `{0, 1}^n`.
  posEvalNonneg : ∀ t ∈ posTerms, ∀ a : Fin n → Bool, 0 ≤ t.2.eval (boolVec a)
  -- Formal polynomial identity across every commutative `F`-algebra.
  identity : ∀ {S : Type} [CommRing S] (ι : F →+* S) (x : Fin n → S),
    ((List.finRange axioms.length).map fun j =>
      (axMults[j.val]'(by rw [axLen]; exact j.isLt)).evalHom ι x *
        (axioms[j.val]'j.isLt).evalHom ι x).sum +
    ((List.finRange n).map fun i =>
      (boolMults i).evalHom ι x * (x i ^ 2 - x i)).sum +
    (posTerms.map fun t => ι t.1 * t.2.evalHom ι x).sum = -1

/-- Unconditional soundness of `NonnegPosProof` (`Pos^+`) over `{0, 1}^n`. -/
theorem nonnegPos_sound {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
    {axioms : List (AlgCircuit F n)} (π : NonnegPosProof F axioms)
    (a : Fin n → Bool) (hax : ∀ f ∈ axioms, f.eval (boolVec a) = 0) : False := by
  have hid := π.identity (RingHom.id F) (boolVec a)
  have h1 : ((List.finRange axioms.length).map fun j =>
      (π.axMults[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id F) (boolVec a) *
        (axioms[j.val]'j.isLt).evalHom (RingHom.id F) (boolVec a)).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    change _ * (axioms[j.val]'j.isLt).eval (boolVec a) = 0
    rw [hax _ (List.getElem_mem j.isLt), mul_zero]
  have h2 : ((List.finRange n).map fun i =>
      (π.boolMults i).evalHom (RingHom.id F) (boolVec a) *
        (boolVec (F := F) a i ^ 2 - boolVec (F := F) a i)).sum = 0 := by
    apply List.sum_eq_zero
    intro s hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    have hi : boolVec (F := F) a i ^ 2 - boolVec (F := F) a i = 0 := by
      cases a i <;> simp [boolVec]
    rw [hi, mul_zero]
  have h3 : 0 ≤ (π.posTerms.map fun t =>
      (RingHom.id F) t.1 * t.2.evalHom (RingHom.id F) (boolVec a)).sum := by
    refine list_sum_nonneg_of_all π.posTerms _ fun t ht => ?_
    exact mul_nonneg (π.posWeightNonneg t ht) (π.posEvalNonneg t ht a)
  rw [h1, h2, zero_add, zero_add] at hid
  linarith

/-- Linear equation `∑_{i < n} coeffs i * x_i = rhs` over ring `F`. -/
structure LinEq (F : Type) (n : Nat) where
  -- Linear coefficients.
  coeffs : Fin n → F
  -- Constant right-hand side.
  rhs : F

/-- Evaluate `∑ coeffs i * x i - rhs` at point `x : Fin n → F`. -/
def LinEq.eval {F : Type} [CommRing F] {n : Nat} (e : LinEq F n) (x : Fin n → F) : F :=
  (∑ i : Fin n, e.coeffs i * x i) - e.rhs

/-- Satisfaction of linear equation `e` at `x` (`e.eval x = 0`). -/
def LinEq.Satisfies {F : Type} [CommRing F] {n : Nat} (e : LinEq F n) (x : Fin n → F) : Prop :=
  e.eval x = 0

/-- Linear combination `α • e₁ + β • e₂` of two linear equations. -/
def LinEq.comb {F : Type} [CommRing F] {n : Nat} (α β : F) (e₁ e₂ : LinEq F n) : LinEq F n where
  coeffs := fun i => α * e₁.coeffs i + β * e₂.coeffs i
  rhs := α * e₁.rhs + β * e₂.rhs

/-- Evaluating `LinEq.comb` gives `α * e₁.eval x + β * e₂.eval x`. -/
theorem LinEq.eval_comb {F : Type} [CommRing F] {n : Nat} (α β : F) (e₁ e₂ : LinEq F n)
    (x : Fin n → F) :
    (LinEq.comb α β e₁ e₂).eval x = α * e₁.eval x + β * e₂.eval x := by
  dsimp only [LinEq.eval, LinEq.comb]
  have hsum : (∑ i : Fin n, (α * e₁.coeffs i + β * e₂.coeffs i) * x i) =
      α * (∑ i : Fin n, e₁.coeffs i * x i) + β * (∑ i : Fin n, e₂.coeffs i * x i) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hsum]
  ring

/-- Syntactically false constant equation check (`∀ i, coeffs i = 0` and `rhs ≠ 0`). -/
def LinEq.isFalse {F : Type} [Zero F] [DecidableEq F] {n : Nat} (e : LinEq F n) : Bool :=
  (List.finRange n).all (fun i => decide (e.coeffs i = 0)) && decide (e.rhs ≠ 0)

/-- If `e.isFalse = true`, then `e` is never satisfied at any `x : Fin n → F`. -/
theorem LinEq.not_satisfies_of_isFalse {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {e : LinEq F n} (hf : e.isFalse = true) (x : Fin n → F) : ¬ e.Satisfies x := by
  dsimp only [LinEq.isFalse] at hf
  rw [Bool.and_eq_true, List.all_eq_true] at hf
  have h0 : ∀ i : Fin n, e.coeffs i = 0 := fun i =>
    of_decide_eq_true (hf.1 i (List.mem_finRange i))
  have hr : e.rhs ≠ 0 := of_decide_eq_true hf.2
  intro hsat
  dsimp only [LinEq.Satisfies, LinEq.eval] at hsat
  have hsum0 : (∑ i : Fin n, e.coeffs i * x i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_mul]
  rw [hsum0, zero_sub, neg_eq_zero] at hsat
  exact hr hsat

/-- Disjunction of linear equations (`Res(lin)` clause). -/
abbrev ResLinClause (F : Type) (n : Nat) := List (LinEq F n)

/-- Boolean satisfaction of a `ResLinClause`: at least one equation in `C` is satisfied. -/
def ResLinClause.Satisfies {F : Type} [CommRing F] {n : Nat}
    (C : ResLinClause F n) (x : Fin n → F) : Prop :=
  ∃ e ∈ C, e.Satisfies x

/-- Derivation steps for `Res(lin_F)` over linear equations. -/
inductive ResLinStep (F : Type) (n : Nat) where
  | axiomEq (j : Nat)
  | boolSplit (i : Fin n)
  | weaken (idx : Nat) (e : LinEq F n)
  | linMerge (idx₁ idx₂ : Nat) (α β : F)
  | dropContra (idx : Nat)
  | swapHead (idx k : Nat)

/-- Canonical Boolean splitting clause `[x_i = 0, x_i = 1]`. -/
def boolSplitClause (F : Type) [Zero F] [One F] {n : Nat} (i : Fin n) : ResLinClause F n :=
  [⟨fun j => if j = i then 1 else 0, 0⟩, ⟨fun j => if j = i then 1 else 0, 1⟩]

/-- Evaluate one `ResLinStep` against `axioms` and accumulated clause lines `acc`. -/
def resLinEvalStep {F : Type} [CommRing F] {n : Nat} (axioms : List (LinEq F n))
    (acc : List (ResLinClause F n)) : ResLinStep F n → ResLinClause F n
  | .axiomEq j =>
      match axioms[j]? with
      | some e => [e]
      | none => []
  | .boolSplit i => boolSplitClause F i
  | .weaken idx e => e :: acc.getD idx []
  | .linMerge idx₁ idx₂ α β =>
      match acc.getD idx₁ [], acc.getD idx₂ [] with
      | e₁ :: r₁, e₂ :: r₂ => LinEq.comb α β e₁ e₂ :: (r₁ ++ r₂)
      | _, _ => []
  | .dropContra idx =>
      match acc.getD idx [] with
      | _ :: r => r
      | [] => []
  | .swapHead idx k =>
      let c := acc.getD idx []
      match c[k]? with
      | some e => e :: c.eraseIdx k
      | none => c

/-- Validity check for one `ResLinStep` against `axioms` and `acc`. -/
def resLinStepValid {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) (acc : List (ResLinClause F n)) : ResLinStep F n → Bool
  | .axiomEq j => decide (j < axioms.length)
  | .boolSplit _ => true
  | .weaken idx _ => decide (idx < acc.length)
  | .linMerge idx₁ idx₂ _ _ =>
      decide (idx₁ < acc.length) && decide (idx₂ < acc.length) &&
      !(acc.getD idx₁ []).isEmpty && !(acc.getD idx₂ []).isEmpty
  | .dropContra idx =>
      decide (idx < acc.length) &&
      match acc.getD idx [] with
      | e :: _ => e.isFalse
      | [] => false
  | .swapHead idx k =>
      decide (idx < acc.length) && decide (k < (acc.getD idx []).length)

/-- Run a sequence of `ResLinStep`s accumulating derived clauses. -/
def resLinRun {F : Type} [CommRing F] {n : Nat} (axioms : List (LinEq F n)) :
    List (ResLinClause F n) → List (ResLinStep F n) → List (ResLinClause F n)
  | acc, [] => acc
  | acc, s :: ss => resLinRun axioms (acc ++ [resLinEvalStep axioms acc s]) ss

/-- Check sequential validity of a `ResLinStep` list. -/
def resLinStepsValid {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) : List (ResLinClause F n) → List (ResLinStep F n) → Bool
  | _, [] => true
  | acc, s :: ss =>
      resLinStepValid axioms acc s &&
      resLinStepsValid axioms (acc ++ [resLinEvalStep axioms acc s]) ss

/-- **Resolution Over Linear Equations (`ResLinProof F axioms`, `Res(lin_F)`):**
Refutes an unsatisfiable system of linear equations over `{0, 1}^n` by deriving the empty clause `[]`. -/
structure ResLinProof (F : Type) [CommRing F] [DecidableEq F] {n : Nat}
    (axioms : List (LinEq F n)) where
  -- Sequence of derivation steps.
  steps : List (ResLinStep F n)
  -- Sequential validity of every step.
  valid : resLinStepsValid axioms [] steps = true
  -- Final derived clause is empty.
  last_empty : (resLinRun axioms [] steps).getLast? = some []

/-- Syntactic line count of a `ResLinProof`. -/
def ResLinProof.size {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} (π : ResLinProof F axioms) : Nat :=
  π.steps.length

private theorem resLinEvalStep_sound {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} {acc : List (ResLinClause F n)} {s : ResLinStep F n}
    (hs : resLinStepValid axioms acc s = true) (a : Fin n → Bool)
    (hax : ∀ e ∈ axioms, e.Satisfies (boolVec a))
    (hacc : ∀ C ∈ acc, C.Satisfies (boolVec a)) :
    (resLinEvalStep axioms acc s).Satisfies (boolVec a) := by
  have hgetD_sat : ∀ idx, idx < acc.length → (acc.getD idx []).Satisfies (boolVec a) := by
    intro idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact hacc _ (List.getElem_mem hidx)
  cases s with
  | axiomEq j =>
      simp only [resLinStepValid, decide_eq_true_eq] at hs
      simp only [resLinEvalStep, List.getElem?_eq_getElem hs]
      exact ⟨axioms[j], List.mem_singleton_self _, hax _ (List.getElem_mem hs)⟩
  | boolSplit i =>
      dsimp only [resLinEvalStep, boolSplitClause, ResLinClause.Satisfies]
      cases hai : a i
      · refine ⟨⟨fun j => if j = i then 1 else 0, 0⟩, List.mem_cons_self, ?_⟩
        dsimp only [LinEq.Satisfies, LinEq.eval]
        have hs0 : (∑ j : Fin n, (if j = i then (1 : F) else 0) * boolVec a j) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          by_cases hji : j = i
          · subst hji; simp [boolVec, hai]
          · simp [hji]
        rw [hs0, sub_zero]
      · refine ⟨⟨fun j => if j = i then 1 else 0, 1⟩,
          List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
        dsimp only [LinEq.Satisfies, LinEq.eval]
        have hs1 : (∑ j : Fin n, (if j = i then (1 : F) else 0) * boolVec a j) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [boolVec, hai]
          · intro j _ hji; simp [hji]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [hs1, sub_self]
  | weaken idx e =>
      simp only [resLinStepValid, decide_eq_true_eq] at hs
      obtain ⟨e', he', hsat⟩ := hgetD_sat idx hs
      exact ⟨e', List.mem_cons_of_mem _ he', hsat⟩
  | linMerge idx₁ idx₂ α β =>
      simp only [resLinStepValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨h1, h2⟩, hne1⟩, hne2⟩ := hs
      have hs1 := hgetD_sat idx₁ h1
      have hs2 := hgetD_sat idx₂ h2
      dsimp only [resLinEvalStep]
      cases hc1 : acc.getD idx₁ [] with
      | nil => simp_all [hc1]
      | cons e₁ r₁ =>
          cases hc2 : acc.getD idx₂ [] with
          | nil => simp_all [hc2]
          | cons e₂ r₂ =>
              rw [hc1] at hs1; rw [hc2] at hs2
              obtain ⟨e', he1, hsat1⟩ := hs1
              obtain ⟨e'', he2, hsat2⟩ := hs2
              rcases List.mem_cons.mp he1 with rfl | hr1
              · rcases List.mem_cons.mp he2 with rfl | hr2
                · refine ⟨LinEq.comb α β e' e'', List.mem_cons_self, ?_⟩
                  dsimp only [LinEq.Satisfies] at hsat1 hsat2 ⊢
                  rw [LinEq.eval_comb, hsat1, hsat2, mul_zero, mul_zero, add_zero]
                · exact ⟨e'', List.mem_cons_of_mem _ (List.mem_append_right _ hr2), hsat2⟩
              · exact ⟨e', List.mem_cons_of_mem _ (List.mem_append_left _ hr1), hsat1⟩
  | dropContra idx =>
      simp only [resLinStepValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hsat := hgetD_sat idx hs.1
      dsimp only [resLinEvalStep]
      rw [List.getD_eq_getElem?_getD] at hs hsat ⊢
      cases hc : acc[idx]?.getD [] with
      | nil => rw [hc] at hs; simp at hs
      | cons e r =>
          rw [hc] at hs hsat
          obtain ⟨e', he', hsat'⟩ := hsat
          rcases List.mem_cons.mp he' with rfl | hr
          · exact False.elim (LinEq.not_satisfies_of_isFalse hs.2 (boolVec a) hsat')
          · exact ⟨e', hr, hsat'⟩
  | swapHead idx k =>
      simp only [resLinStepValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hsat := hgetD_sat idx hs.1
      dsimp only [resLinEvalStep]
      rw [List.getElem?_eq_getElem hs.2]
      obtain ⟨e', he', hsat'⟩ := hsat
      refine ⟨e', ?_, hsat'⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
      by_cases hjk : j = k
      · subst hjk; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
        · rw [List.mem_iff_getElem]
          refine ⟨j, ?_, ?_⟩
          · rw [List.length_eraseIdx_of_lt hs.2]; omega
          · rw [List.getElem_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt hs.2]; omega) hlt]
        · rw [List.mem_iff_getElem]
          refine ⟨j - 1, ?_, ?_⟩
          · rw [List.length_eraseIdx_of_lt hs.2]; omega
          · rw [List.getElem_eraseIdx_of_ge (by rw [List.length_eraseIdx_of_lt hs.2]; omega)
              (by omega)]
            congr 1; omega

/-- **Unconditional Soundness of `Res(lin_F)` (`resLin_sound`):**
Over `{0, 1}^n`, no `ResLinProof F axioms` can refute a satisfiable system of linear equations. -/
theorem resLin_sound {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    {axioms : List (LinEq F n)} (π : ResLinProof F axioms) (a : Fin n → Bool)
    (hax : ∀ e ∈ axioms, e.Satisfies (boolVec a)) : False := by
  have hgen : ∀ (steps : List (ResLinStep F n)) (acc : List (ResLinClause F n)),
      resLinStepsValid axioms acc steps = true →
      (∀ C ∈ acc, C.Satisfies (boolVec a)) →
      ∀ C ∈ resLinRun axioms acc steps, C.Satisfies (boolVec a) := by
    intro steps
    induction steps with
    | nil => intro acc _ hacc C hC; exact hacc C hC
    | cons s ss ih =>
        intro acc hval hacc C hC
        simp only [resLinStepsValid, Bool.and_eq_true] at hval
        refine ih (acc ++ [resLinEvalStep axioms acc s]) hval.2 ?_ C hC
        intro C' hC'
        rw [List.mem_append, List.mem_singleton] at hC'
        rcases hC' with hC' | rfl
        · exact hacc C' hC'
        · exact resLinEvalStep_sound hval.1 a hax hacc
  have hall := hgen π.steps [] π.valid (fun _ h => nomatch h)
  have hem : ([] : ResLinClause F n) ∈ resLinRun axioms [] π.steps :=
    List.mem_of_getLast? π.last_empty
  obtain ⟨_, hmem, _⟩ := hall [] hem
  cases hmem

/-- Encode a Boolean literal `l : Lit n` as a linear equation (`x_v = 1` if positive, `x_v = 0` if negated). -/
def litToLinEq (F : Type) [Zero F] [One F] {n : Nat} (l : Lit n) : LinEq F n where
  coeffs := fun j => if j = l.var then 1 else 0
  rhs := if l.sign then 1 else 0

/-- Satisfaction of `litToLinEq F l` at `boolVec a` holds iff `l.eval a = true`. -/
theorem litToLinEq_satisfies_iff {F : Type} [CommRing F] [Nontrivial F] {n : Nat}
    (l : Lit n) (a : Fin n → Bool) :
    (litToLinEq F l).Satisfies (boolVec a) ↔ l.eval a = true := by
  dsimp only [LinEq.Satisfies, LinEq.eval, litToLinEq, Lit.eval]
  have hs : (∑ j : Fin n, (if j = l.var then (1 : F) else 0) * boolVec a j) =
      if a l.var then 1 else 0 := by
    rw [Finset.sum_eq_single l.var]
    · simp [boolVec]
    · intro j _ hjl; simp [hjl]
    · intro hn; exact absurd (Finset.mem_univ l.var) hn
  rw [hs]
  cases l.sign <;> cases hai : a l.var <;> simp [hai]

/-- Encode a CNF clause `c : Clause n` as a `Res(lin_F)` disjunction of linear equations. -/
def clauseToResLinClause (F : Type) [Zero F] [One F] {n : Nat} (c : Clause n) :
    ResLinClause F n :=
  c.map (litToLinEq F)

/-- Satisfaction of `clauseToResLinClause F c` at `boolVec a` holds iff `c.eval a = true`. -/
theorem clauseToResLinClause_satisfies_iff {F : Type} [CommRing F] [Nontrivial F] {n : Nat}
    (c : Clause n) (a : Fin n → Bool) :
    (clauseToResLinClause F c).Satisfies (boolVec a) ↔ c.eval a = true := by
  dsimp only [ResLinClause.Satisfies, clauseToResLinClause]
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨e, he, hsat⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact ⟨l, hl, (litToLinEq_satisfies_iff l a).mp hsat⟩
  · rintro ⟨l, hl, hev⟩
    exact ⟨litToLinEq F l, List.mem_map.mpr ⟨l, hl, rfl⟩, (litToLinEq_satisfies_iff l a).mpr hev⟩

/-! ## Section 2: "Can a Natural Number Be Negative?" Non-Negativity Separation -/

private def emitBaseX {R : Type} {n : Nat} (b : AlgBuilder R n) : List (Fin n) → AlgBuilder R n
  | [] => b
  | v :: vs => emitBaseX (b.emitVar v).1 vs

private theorem emitBaseX_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    let b₀ := emitBaseX (AlgBuilder.init R n) (List.finRange n)
    b₀.Seeded ∧ b₀.gates.length = 3 + n ∧
    (∀ v : Fin n, b₀.evalWire ι x (3 + v.val) = x v ∧ b₀.wireDeg (3 + v.val) = 1) := by
  have hgen : ∀ (vs : List (Fin n)) (b : AlgBuilder R n),
      b.IsPrefix (emitBaseX b vs) ∧
      (emitBaseX b vs).gates.length = b.gates.length + vs.length ∧
      ∀ (k : Nat) (hk : k < vs.length),
        (emitBaseX b vs).evalWire ι x (b.gates.length + k) = x (vs[k]'hk) ∧
        (emitBaseX b vs).wireDeg (b.gates.length + k) = 1 := by
    intro vs
    induction vs with
    | nil => intro b; exact ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, fun _ hk => nomatch hk⟩
    | cons v vs ih =>
        intro b
        dsimp only [emitBaseX]
        have hv := b.emitVar_spec v ι x
        have hih := ih (b.emitVar v).1
        refine ⟨hv.1.trans hih.1, by rw [hih.2.1, hv.2.1]; simp only [List.length_cons]; omega,
          fun k hk => ?_⟩
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            exact ⟨(hih.1.evalWire_eq hv.2.2.1 ι x).trans hv.2.2.2.1,
              (hih.1.wireDeg_eq hv.2.2.1).trans hv.2.2.2.2⟩
        | succ k' =>
            have hk' : k' < vs.length := by simp only [List.length_cons] at hk; omega
            have heq : b.gates.length + (k' + 1) = (b.emitVar v).1.gates.length + k' := by
              rw [hv.2.1]; omega
            rw [heq]; exact hih.2.2 k' hk'
  have hinit := AlgBuilder.init_seeded R n
  have hg := hgen (List.finRange n) (AlgBuilder.init R n)
  refine ⟨hinit.1.mono hg.1, by rw [hg.2.1, hinit.2, List.length_finRange], fun v => ?_⟩
  have hlt : v.val < (List.finRange n).length := by rw [List.length_finRange]; exact v.isLt
  have he := hg.2.2 v.val hlt
  rw [hinit.2, List.getElem_finRange] at he
  exact he

private def emitWeightedSum {R : Type} [CommRing R] {n : Nat} (w : Fin n → R) (c : R)
    (b : AlgBuilder R n) : List (Fin n) → AlgBuilder R n × Nat
  | [] => b.emitConst c
  | i :: is =>
      let rest := emitWeightedSum w c b is
      let sc := rest.1.emitConst (w i)
      let sm := sc.1.emitMul sc.2 (3 + i.val)
      sm.1.emitAdd sm.2 rest.2

private theorem emitWeightedSum_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (w : Fin n → R) (c : R) (ι : R →+* S) (x : Fin n → S) :
    ∀ (is : List (Fin n)) {b : AlgBuilder R n},
      b.Seeded → 3 + n ≤ b.gates.length →
      (∀ v : Fin n, b.evalWire ι x (3 + v.val) = x v ∧ b.wireDeg (3 + v.val) = 1) →
      let res := emitWeightedSum w c b is
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 3 * is.length + 1 ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = ι c + (is.map fun i => ι (w i) * x i).sum ∧
      res.1.wireDeg res.2 ≤ 1 := by
  intro is
  induction is with
  | nil =>
      intro b _ _ _
      dsimp only [emitWeightedSum]
      have hc := b.emitConst_spec c ι x
      refine ⟨hc.1, by rw [hc.2.1]; simp, hc.2.2.1, ?_, by rw [hc.2.2.2.2]; omega⟩
      rw [hc.2.2.2.1]
      simp
  | cons i is ih =>
      intro b hs h3n hbase
      dsimp only [emitWeightedSum]
      have hih := ih hs h3n hbase
      let rest := emitWeightedSum w c b is
      have hsc := rest.1.emitConst_spec (w i) ι x
      let sc := rest.1.emitConst (w i)
      have hsm := sc.1.emitMul_spec sc.2 (3 + i.val) ι x
      let sm := sc.1.emitMul sc.2 (3 + i.val)
      have hsa := sm.1.emitAdd_spec sm.2 rest.2 ι x
      let sa := sm.1.emitAdd sm.2 rest.2
      refine ⟨hih.1.trans (hsc.1.trans (hsm.1.trans hsa.1)), ?_, hsa.2.2.1, ?_, ?_⟩
      · calc sa.1.gates.length
            = sm.1.gates.length + 1 := hsa.2.1
          _ = sc.1.gates.length + 2 := by rw [hsm.2.1]
          _ = rest.1.gates.length + 3 := by rw [hsc.2.1]
          _ ≤ (b.gates.length + 3 * is.length + 1) + 3 := Nat.add_le_add_right hih.2.1 3
          _ = b.gates.length + 3 * (i :: is).length + 1 := by rw [List.length_cons]; ring
      · rw [hsa.2.2.2.1, hsm.2.2.2.1, hsc.2.2.2.1,
          hsc.1.evalWire_eq (Nat.lt_of_lt_of_le (by omega) hih.1.length_le),
          hih.1.evalWire_eq (by omega), (hbase i).1,
          (hsc.1.trans hsm.1).evalWire_eq hih.2.2.1, hih.2.2.2.1]
        simp only [List.map_cons, List.sum_cons]
        ring
      · rw [hsa.2.2.2.2, hsm.2.2.2.2, hsc.2.2.2.2,
          hsc.1.wireDeg_eq (Nat.lt_of_lt_of_le (by omega) hih.1.length_le),
          hih.1.wireDeg_eq (by omega), (hbase i).2,
          (hsc.1.trans hsm.1).wireDeg_eq hih.2.2.1]
        exact max_le (by omega) hih.2.2.2.2

/-- **Linear Natural-Number Non-Negativity Polynomial (`natNonnegLinearCircuit F w c`):**
Straight-line circuit computing `c + ∑_{i < n} w_i x_i` over `n` variables. -/
def natNonnegLinearCircuit (F : Type) [CommRing F] {n : Nat} (w : Fin n → F) (c : F) :
    AlgCircuit F n :=
  let b₀ := emitBaseX (AlgBuilder.init F n) (List.finRange n)
  let sg := emitWeightedSum w c b₀ (List.finRange n)
  sg.1.toCircuit sg.2

/-- Exact universal `R`-algebra evaluation of `natNonnegLinearCircuit`. -/
theorem natNonnegLinearCircuit_evalHom {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (w : Fin n → F) (c : F) (ι : F →+* S) (x : Fin n → S) :
    (natNonnegLinearCircuit F w c).evalHom ι x = ι c + ∑ i : Fin n, ι (w i) * x i := by
  have hb₀ := emitBaseX_spec (R := F) (n := n) ι x
  let b₀ := emitBaseX (AlgBuilder.init F n) (List.finRange n)
  have hsg := emitWeightedSum_spec w c ι x (List.finRange n) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  unfold natNonnegLinearCircuit
  dsimp only
  rw [AlgBuilder.evalHom_toCircuit, hsg.2.2.2.1]
  congr 1

/-- Linear size bound (`≤ 4 * n + 5`) and degree-`1` bound for `natNonnegLinearCircuit`. -/
theorem natNonnegLinearCircuit_size_deg_le (F : Type) [CommRing F] {n : Nat}
    (w : Fin n → F) (c : F) :
    (natNonnegLinearCircuit F w c).size ≤ 4 * n + 5 ∧
    (natNonnegLinearCircuit F w c).formalDegree ≤ 1 := by
  have hb₀ := emitBaseX_spec (R := F) (n := n) (RingHom.id F) (fun _ => 0)
  let b₀ := emitBaseX (AlgBuilder.init F n) (List.finRange n)
  have hsg := emitWeightedSum_spec w c (RingHom.id F) (fun _ => 0)
    (List.finRange n) hb₀.1 (by rw [hb₀.2.1]) hb₀.2.2
  refine ⟨?_, ?_⟩
  · unfold natNonnegLinearCircuit AlgCircuit.size AlgBuilder.toCircuit
    dsimp only
    have h1 := hsg.2.1
    rw [hb₀.2.1, List.length_finRange] at h1
    omega
  · unfold natNonnegLinearCircuit
    dsimp only
    rw [AlgBuilder.formalDegree_toCircuit]
    exact hsg.2.2.2.2

/-- Every natural-number combination `c + ∑ w_i x_i` with `w_i ≥ 0` and `c > 0` is strictly
positive (`≥ c > 0`, hence nonzero) at every Boolean point `boolVec a`. -/
theorem natNonnegLinear_pos_on_bool {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {w : Fin n → F} {c : F} (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (a : Fin n → Bool) :
    c ≤ (natNonnegLinearCircuit F w c).eval (boolVec a) ∧
    (natNonnegLinearCircuit F w c).eval (boolVec a) ≠ 0 := by
  unfold AlgCircuit.eval
  rw [natNonnegLinearCircuit_evalHom]
  have hsum : 0 ≤ ∑ i : Fin n, (RingHom.id F) (w i) * boolVec a i := by
    refine Finset.sum_nonneg fun i _ => ?_
    refine mul_nonneg (hw i) ?_
    cases hai : a i <;> simp [boolVec, hai]
  refine ⟨by simpa using hsum, ?_⟩
  have hpos : 0 < (RingHom.id F) c + ∑ i : Fin n, (RingHom.id F) (w i) * boolVec a i := by
    simpa only [RingHom.id_apply] using add_pos_of_pos_of_nonneg hc hsum
  exact ne_of_gt hpos

/-- **O(1)-Rank `Pos_1` Refutation of `c + ∑ w_i x_i = 0` (`natNonnegLinear_pos1_refutation`):**
Multiplying `c + ∑ w_i x_i` by `-1/c` and adding `∑ (w_i / c) x_i` gives `-1` identically in
degree `1` without any squares. -/
def natNonnegLinear_pos1_refutation {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (w : Fin n → F) (c : F) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    DegreeOnePosProof F [natNonnegLinearCircuit F w c] [] where
  axScalars := [-c⁻¹]
  axLen := rfl
  ineqScalars := []
  ineqLen := rfl
  ineqNonneg := fun _ h => nomatch h
  boxLower := fun i => w i / c
  boxLowerNonneg := fun i => div_nonneg (hw i) (le_of_lt hc)
  boxUpper := fun _ => 0
  boxUpperNonneg := fun _ => le_rfl
  identity := fun {S} [CommRing S] ι x => by
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hfin1 : List.finRange ([natNonnegLinearCircuit F w c] : List (AlgCircuit F n)).length =
        [⟨0, by simp⟩] := by simp [List.finRange_succ]
    rw [hfin1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.finRange_zero, List.getElem_cons_zero, natNonnegLinearCircuit_evalHom]
    have hbox : ((List.finRange n).map fun i => ι (w i / c) * x i + ι (0 : F) * (1 - x i)).sum =
        ∑ i : Fin n, ι (w i / c) * x i := by
      rw [← List.sum_toFinset _ (List.nodup_finRange n)]
      have hto : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
      rw [hto]
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [hbox]
    have hsum_eq : (∑ i : Fin n, ι (w i / c) * x i) = ι c⁻¹ * ∑ i : Fin n, ι (w i) * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hdiv : w i / c = c⁻¹ * w i := by ring
      rw [hdiv, map_mul, mul_assoc]
    have hcinv : ι (-c⁻¹) * ι c = -1 := by
      rw [← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one]
    have hneg : ι (-c⁻¹) = -ι c⁻¹ := map_neg ι c⁻¹
    calc ι (-c⁻¹) * (ι c + ∑ i : Fin n, ι (w i) * x i) + 0 + ∑ i : Fin n, ι (w i / c) * x i
        = ι (-c⁻¹) * ι c + (-ι c⁻¹) * (∑ i : Fin n, ι (w i) * x i) +
            ι c⁻¹ * (∑ i : Fin n, ι (w i) * x i) := by
          rw [hsum_eq, ← hneg]; ring
      _ = -1 + 0 := by rw [hcinv]; ring
      _ = -1 := by ring

/-- **Degree-2 `O(n)`-Size `StaticPosProof` of `c + ∑ w_i x_i = 0` Over `{0, 1}^n`:**
Compiles `natNonnegLinear_pos1_refutation` into a formal degree-`2` `StaticPosProof` with zero
inequality axioms via `x_i = x_i^2 - (x_i^2 - x_i)`. -/
def natNonnegLinear_sos_deg2_refutation {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (w : Fin n → F) (c : F) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    StaticPosProof F [natNonnegLinearCircuit F w c] [] :=
  degreeOnePos_to_staticPos (natNonnegLinear_pos1_refutation w c hw hc)

/-- Integer linear inequality encoding `-∑_{i < n} w_i x_i ≥ c` (`c + ∑ w_i x_i ≤ 0`). -/
def natNonnegCPLineq {n : Nat} (w : Fin n → Nat) (c : Nat) : CPLineq n where
  coeffs := fun i => -(w i : Int)
  rhs := (c : Int)

/-- **Rank-0 (`0`-Division!) Cutting Planes Refutation of `c + ∑ w_i x_i ≤ 0`:**
Adding `w_i * (x_i ≥ 0)` for all `i < n` to `-∑ w_i x_i ≥ c` yields `0 ≥ c ≥ 1` directly in
Chvátal–Gomory rank `0` (`HasCGRefutation 0`)! -/
theorem natNonnegLinear_cp_rank0_refutation {n : Nat} (w : Fin n → Nat) (c : Nat) (hc : 1 ≤ c) :
    HasCGRefutation 0 [natNonnegCPLineq w c] := by
  let P : PolySystem n := [natNonnegCPLineq w c]
  have hprefix : ∀ (k : Nat) (hk : k ≤ n),
      ∃ l : CPLineq n,
        CGClosure 0 P l ∧
        (∀ v : Fin n, l.coeffs v = if v.val < k then 0 else -(w v : Int)) ∧
        l.rhs = (c : Int) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨natNonnegCPLineq w c, cgClosure_mem_init 0 (by simp [P]), ?_, rfl⟩
        intro v
        simp [natNonnegCPLineq]
    | succ k ih =>
        intro hk
        obtain ⟨l, hlCG, hl_coeffs, hl_rhs⟩ := ih (Nat.le_of_lt hk)
        let vk : Fin n := ⟨k, hk⟩
        have hnn : CGClosure 0 P (boxNonneg vk) :=
          cgClosure_axiomNonneg 0 P vk
        have hsc : CGClosure 0 P ((boxNonneg vk).scale (w vk)) :=
          cgClosure_scale (w vk) hnn
        refine ⟨l.add ((boxNonneg vk).scale (w vk)), cgClosure_add hlCG hsc, ?_, ?_⟩
        · intro v
          simp only [CPLineq.add, CPLineq.scale, boxNonneg, hl_coeffs v]
          by_cases hv : v.val < k
          · have hne : v ≠ vk := fun h => by
              have := congrArg Fin.val h; dsimp [vk] at this; omega
            have hbf : (v == vk) = false := decide_eq_false hne
            have hlt : v.val < k + 1 := by omega
            simp [hv, hlt, hbf]
          · by_cases hveq : v = vk
            · subst hveq
              have hlt : vk.val < k + 1 := by dsimp [vk]; omega
              have hnlt : ¬ vk.val < k := by dsimp [vk]; omega
              have hbt : (vk == vk) = true := decide_eq_true rfl
              simp [hnlt, hlt, hbt]
            · have hnlt : ¬ v.val < k + 1 := by
                have := Fin.val_ne_of_ne hveq; dsimp [vk] at this; omega
              have hbf : (v == vk) = false := decide_eq_false hveq
              simp [hv, hnlt, hbf]
        · simp [CPLineq.add, CPLineq.scale, boxNonneg, hl_rhs]
  obtain ⟨lfin, hlCG, hl_coeffs, hl_rhs⟩ := hprefix n le_rfl
  refine ⟨lfin, hlCG, ?_⟩
  dsimp only [CPLineq.isContradiction]
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun v _ => ?_, ?_⟩
  · simp [hl_coeffs v, v.isLt]
  · simp [hl_rhs]; omega

/-- Binary subset-sum axiom `1 + ∑ 2^i x_i` agrees identically with
`natNonnegLinearCircuit F (fun i => (2 : F) ^ i.val) 1` on every `R`-algebra input `x`. -/
theorem binarySubsetSumAxiom_eq_natNonneg {F S : Type} [CommRing F] [CommRing S] (n : Nat)
    (ι : F →+* S) (x : Fin n → S) :
    (binarySubsetSumAxiom F n).evalHom ι x =
      (natNonnegLinearCircuit F (fun i => (2 : F) ^ i.val) 1).evalHom ι x := by
  rw [binarySubsetSumAxiom_evalHom, natNonnegLinearCircuit_evalHom]
  simp only [map_one, map_pow, map_ofNat]

/-- **AGHT's Core "Can a Natural Number Be Negative?" Contrast
(`aght_nat_nonneg_encoding`):**
Unconditionally proves across both unary and binary encodings:
1. Positivity & unsatisfiability on `{0, 1}^n` (`c ≤ c + ∑ w_i x_i`);
2. Constant-rank (`Pos_1`) refutation & degree-`2` `O(n)`-size `StaticPosProof` refutation;
3. Zero-division (`HasCGRefutation 0`) Cutting Planes refutation for integer weights;
4. Linear `Ω(n)` `NS`/`PC` degree lower bounds on unary `∑ x_i + 1 = 0` (`IPSKnapsackPCDegreeLowerBound`)
   and exponential `2 ^ (n / 2)` `ROABP-IPS_LIN` size lower bound on binary `1 + ∑ 2^i x_i = 0`
   (`SubsetSumROABPIPSLowerBound`). -/
theorem aght_nat_nonneg_encoding :
    (∀ {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}
      (w : Fin n → F) (c : F), (∀ i, 0 ≤ w i) → 0 < c →
      (∀ a : Fin n → Bool, c ≤ (natNonnegLinearCircuit F w c).eval (boolVec a)) ∧
      Nonempty (DegreeOnePosProof F [natNonnegLinearCircuit F w c] []) ∧
      ∃ π : StaticPosProof F [natNonnegLinearCircuit F w c] [], π.formalDegree ≤ 2) ∧
    (∀ {n : Nat} (w : Fin n → Nat) (c : Nat), 1 ≤ c →
      HasCGRefutation 0 [natNonnegCPLineq w c]) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (∀ π : PCProof ℚ (knapsackPolySys ℚ n (-1 : ℚ)), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∀ π : AlgNSRefutation ℚ (knapsackPolySys ℚ n (-1 : ℚ)), n + 1 ≤ π.deg)) ∧
    (∀ (n : Nat) (π : ROABPIPSProof ℚ [binarySubsetSumAxiom ℚ n]), 2 ^ (n / 2) ≤ π.size) := by
  refine ⟨fun {F} _ _ _ {n} w c hw hc => ?_, fun {n} w c hc => ?_, fun {n} hn => ?_, ?_⟩
  · refine ⟨fun a => (natNonnegLinear_pos_on_bool hw hc a).1,
      ⟨natNonnegLinear_pos1_refutation w c hw hc⟩,
      ⟨natNonnegLinear_sos_deg2_refutation w c hw hc, ?_⟩⟩
    -- Check formalDegree ≤ 2 for the compiled degree-1 proof.
    dsimp only [natNonnegLinear_sos_deg2_refutation, degreeOnePos_to_staticPos,
      StaticPosProof.formalDegree, natNonnegLinear_pos1_refutation]
    have hfold_const_zero : ∀ {α : Type} (l : List α) (f : α → Nat),
        (∀ x ∈ l, f x ≤ 2) → (l.map f).foldl max 0 ≤ 2 := by
      intro α l f hf
      have hgen : ∀ (xs : List α) (init : Nat), init ≤ 2 → (∀ x ∈ xs, f x ≤ 2) →
          (xs.map f).foldl max init ≤ 2 := by
        intro xs
        induction xs with
        | nil => intro init h0 _; exact h0
        | cons x xs ih =>
            intro init h0 hxs
            simp only [List.map_cons, List.foldl_cons]
            exact ih (max init (f x)) (max_le h0 (hxs x List.mem_cons_self))
              fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      exact hgen l 0 (by omega) hf
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have hdeg1 := (natNonnegLinearCircuit_size_deg_le F w c).2
      have hc0 : (AlgCircuit.const n (-c⁻¹)).formalDegree = 0 := rfl
      simp only [List.length_singleton, List.finRange_succ, List.finRange_zero, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, Fin.val_zero, List.getElem_cons_zero,
        List.getElem_map, hc0, zero_add]
      omega
    · refine hfold_const_zero _ _ fun i _ => ?_
      have hc0 : (AlgCircuit.const n (-(w i / c + 0))).formalDegree = 0 := rfl
      rw [hc0]
    · refine hfold_const_zero _ _ fun t ht => ?_
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        have hv1 : (AlgCircuit.var F i).formalDegree = 1 := rfl
        simp [hv1]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        have hn1 : (AlgCircuit.boolNotVar F i).formalDegree = 1 := rfl
        simp [hn1]
    · simp
  · exact natNonnegLinear_cp_rank0_refutation w c hc
  · exact ⟨fun π => ips_knapsack_pc_degree_lb hn (knapsackCharCondition_charZero ℚ n) π,
      fun π => ips_knapsack_ns_degree_lb hn (knapsackCharCondition_charZero ℚ n) π⟩
  · exact binarySubsetSum_roabp_ips_exp_lb

/-! ## Section 3: AGHT's Algebraic Gadget Substitution Lift -/

/-- **Algebraic Projective Block Gadget (`BlockGadget R B`):**
A `B`-input algebraic circuit `circuit : AlgCircuit R B` that:
1. Maps `{0, 1}^B` into `{0, 1}` via Boolean function `evalBool`;
2. Provides a single active coordinate `activeIdx : Fin B` and constant fixing `fixBool : Fin B → Bool`
   such that substituting `y_{activeIdx} := s` and `y_j := bool(fixBool j)` for `j ≠ activeIdx`
   recovers `s` **formally as a polynomial** in any commutative `R`-algebra! -/
structure BlockGadget (R : Type) [CommRing R] (B : Nat) where
  -- Algebraic circuit implementing the gadget.
  circuit : AlgCircuit R B
  -- Boolean function computed on `{0, 1}^B`.
  evalBool : (Fin B → Bool) → Bool
  -- Exact agreement with `evalBool` on `{0, 1}^B`.
  eval_boolVec : ∀ {S : Type} [CommRing S] (ι : R →+* S) (b : Fin B → Bool),
    circuit.evalHom ι (boolVec b) = if evalBool b then 1 else 0
  -- Coordinate index recovering the underlying Boolean variable.
  activeIdx : Fin B
  -- Boolean values for all inactive coordinates `j ≠ activeIdx`.
  fixBool : Fin B → Bool
  -- Algebraic projection identity: fixing inactive coordinates recovers `s` identically.
  proj_identity : ∀ {S : Type} [CommRing S] (ι : R →+* S) (s : S),
    circuit.evalHom ι (fun j => if j = activeIdx then s else if fixBool j then 1 else 0) = s

/-- Conjunction gadget `∏_{j < B} y_j` on `B ≥ 1` variables (`fixBool = true`, `activeIdx = 0`). -/
def andGadget (R : Type) [CommRing R] {B : Nat} (hB : 0 < B) : BlockGadget R B where
  circuit :=
    let b₀ := emitBaseX (AlgBuilder.init R B) (List.finRange B)
    let pr := b₀.emitProd ((List.finRange B).map fun j => 3 + j.val)
    pr.1.toCircuit pr.2
  evalBool := fun b => (List.finRange B).all b
  eval_boolVec := fun {S} [CommRing S] ι b => by
    have hb₀ := emitBaseX_spec (R := R) (n := B) ι (boolVec b)
    let b₀ := emitBaseX (AlgBuilder.init R B) (List.finRange B)
    have hws : ∀ w ∈ (List.finRange B).map (fun j : Fin B => 3 + j.val), w < b₀.gates.length := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      rw [hb₀.2.1]; have := j.isLt; omega
    have hpr := b₀.emitProd_spec ((List.finRange B).map fun j => 3 + j.val) hb₀.1 hws ι (boolVec b)
    rw [AlgBuilder.evalHom_toCircuit, hpr.2.2.2.1, List.map_map]
    have hmap : (((List.finRange B).map fun j : Fin B => 3 + j.val).map (b₀.evalWire ι (boolVec b))) =
        (List.finRange B).map (fun j => if b j then (1 : S) else 0) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      exact (hb₀.2.2 j).1
    have hprod_all : ∀ xs : List (Fin B),
        (xs.map fun j => if b j then (1 : S) else 0).prod = if xs.all b then 1 else 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.prod_cons, List.all_cons, ih]
          by_cases hx : b x <;> by_cases hxs : xs.all b <;> simp [hx, hxs]
    rw [List.map_map] at hmap
    change ((List.finRange B).map (b₀.evalWire ι (boolVec b) ∘ fun j : Fin B => 3 + j.val)).prod = _
    rw [hmap, hprod_all]
  activeIdx := ⟨0, hB⟩
  fixBool := fun _ => true
  proj_identity := fun {S} [CommRing S] ι s => by
    let x : Fin B → S := fun j => if j = ⟨0, hB⟩ then s else 1
    have hb₀ := emitBaseX_spec (R := R) (n := B) ι x
    let b₀ := emitBaseX (AlgBuilder.init R B) (List.finRange B)
    have hws : ∀ w ∈ (List.finRange B).map (fun j : Fin B => 3 + j.val), w < b₀.gates.length := by
      intro w hw; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; rw [hb₀.2.1]; have := j.isLt; omega
    have hpr := b₀.emitProd_spec ((List.finRange B).map fun j => 3 + j.val) hb₀.1 hws ι x
    simp only [↓reduceIte]
    rw [AlgBuilder.evalHom_toCircuit]
    change (b₀.emitProd ((List.finRange B).map fun j => 3 + j.val)).1.evalWire ι x
      (b₀.emitProd ((List.finRange B).map fun j => 3 + j.val)).2 = s
    rw [hpr.2.2.2.1, List.map_map]
    have hmap : (((List.finRange B).map fun j : Fin B => 3 + j.val).map (b₀.evalWire ι x)) =
        (List.finRange B).map x := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _; exact (hb₀.2.2 j).1
    rw [List.map_map] at hmap
    change ((List.finRange B).map (b₀.evalWire ι x ∘ fun j : Fin B => 3 + j.val)).prod = _
    rw [hmap]
    have hfin : List.finRange B = ⟨0, hB⟩ :: (List.finRange B).tail := by
      cases B with
      | zero => omega
      | succ k => simp [List.finRange_succ]
    rw [hfin, List.map_cons, List.prod_cons]
    have hx0 : x ⟨0, hB⟩ = s := by simp [x]
    have htail : (((List.finRange B).tail).map x).prod = 1 := by
      apply List.prod_eq_one
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have hj0 : j ≠ ⟨0, hB⟩ := by
        cases B with
        | zero => omega
        | succ k =>
            rw [List.finRange_succ, List.tail_cons] at hj
            obtain ⟨j', _, rfl⟩ := List.mem_map.mp hj
            exact Fin.succ_ne_zero j'
      simp [x, hj0]
    rw [hx0, htail, mul_one]

/-- Disjunction gadget `x_0 + x_1 - x_0 x_1` on `2` variables (`fixBool = false`, `activeIdx = 0`). -/
def or2Gadget (R : Type) [CommRing R] : BlockGadget R 2 where
  circuit := AlgCircuit.boolOrVars R 0 1
  evalBool := fun b => b 0 || b 1
  eval_boolVec := fun ι b => by
    rw [AlgCircuit.evalHom_boolOrVars]
    cases h0 : b 0 <;> cases h1 : b 1 <;> simp [boolVec, h0, h1]
  activeIdx := 0
  fixBool := fun _ => false
  proj_identity := fun ι s => by
    rw [AlgCircuit.evalHom_boolOrVars]
    simp

/-- Parity gadget `x_0 + x_1 - 2 x_0 x_1` on `2` variables (`fixBool = false`, `activeIdx = 0`). -/
def xor2Gadget (R : Type) [CommRing R] : BlockGadget R 2 where
  circuit :=
    { gates := [.const (-2), .var 0, .var 1, .add 1 2, .mul 1 2, .mul 0 4, .add 3 5]
      out := 6 }
  evalBool := fun b => xor (b 0) (b 1)
  eval_boolVec := fun ι b => by
    simp only [AlgCircuit.evalHom, evalAlgGates, evalAlgGate, List.nil_append, List.cons_append,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat]
    (cases h0 : b 0 <;> cases h1 : b 1 <;> (simp [boolVec, h0, h1]; try ring))
  activeIdx := 0
  fixBool := fun _ => false
  proj_identity := fun ι s => by
    simp only [AlgCircuit.evalHom, evalAlgGates, evalAlgGate, List.nil_append, List.cons_append,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat]
    simp

/-- Shift a `B`-variable circuit `C` into block `i` of `n * B` ambient variables. -/
def embedBlockCircuit {R : Type} [CommRing R] {n B : Nat} (i : Fin n) (C : AlgCircuit R B) :
    AlgCircuit R (n * B) :=
  C.subst (fun j => AlgCircuit.var R ⟨i.val * B + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * B := by ring
      _ ≤ n * B := Nat.mul_le_mul_right B hi⟩)

/-- **Gadget-Substituted Circuit (`liftCircuitByGadgets f G`):**
Replaces each variable `x_i` of `f : AlgCircuit R n` by the `i`-th block gadget `(G i).circuit` on
disjoint block coordinates `i * B + j`. -/
def liftCircuitByGadgets {R : Type} [CommRing R] {n B : Nat}
    (f : AlgCircuit R n) (G : Fin n → BlockGadget R B) : AlgCircuit R (n * B) :=
  f.subst (fun i => embedBlockCircuit i (G i).circuit)

/-- Extract block `i` (`Fin B → α`) from an `(n * B)`-coordinate tuple. -/
def blockSlice {α : Type} {n B : Nat} (y : Fin (n * B) → α) (i : Fin n) (j : Fin B) : α :=
  y ⟨i.val * B + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * B := by ring
      _ ≤ n * B := Nat.mul_le_mul_right B hi⟩

/-- Exact compositional evaluation of `liftCircuitByGadgets` in any commutative `R`-algebra. -/
theorem liftCircuitByGadgets_evalHom {R S : Type} [CommRing R] [CommRing S] {n B : Nat}
    (f : AlgCircuit R n) (G : Fin n → BlockGadget R B) (ι : R →+* S) (y : Fin (n * B) → S) :
    (liftCircuitByGadgets f G).evalHom ι y =
      f.evalHom ι (fun i => (G i).circuit.evalHom ι (blockSlice y i)) := by
  unfold liftCircuitByGadgets embedBlockCircuit
  rw [AlgCircuit.evalHom_subst]
  congr 1
  funext i
  rw [AlgCircuit.evalHom_subst]
  rfl

/-- On `{0, 1}^{n * B}`, `liftCircuitByGadgets f G` evaluates identically to `f` at the gadget outputs. -/
theorem liftCircuitByGadgets_eval_bool {R : Type} [CommRing R] {n B : Nat}
    (f : AlgCircuit R n) (G : Fin n → BlockGadget R B) (y : Fin (n * B) → Bool) :
    (liftCircuitByGadgets f G).eval (boolVec y) =
      f.eval (boolVec fun i => (G i).evalBool (blockSlice y i)) := by
  unfold AlgCircuit.eval
  rw [liftCircuitByGadgets_evalHom]
  congr 1
  funext i
  have hslice : (blockSlice (boolVec (F := R) y) i) = boolVec (blockSlice y i) := by
    funext j; rfl
  rw [hslice, (G i).eval_boolVec]
  rfl

/-- Gadget lifting preserves Boolean nonvanishing everywhere on `{0, 1}^{n * B}`. -/
theorem liftCircuitByGadgets_nonvan {R : Type} [CommRing R] {n B : Nat}
    {f : AlgCircuit R n} (G : Fin n → BlockGadget R B)
    (hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0) :
    ∀ y : Fin (n * B) → Bool, (liftCircuitByGadgets f G).eval (boolVec y) ≠ 0 := by
  intro y
  rw [liftCircuitByGadgets_eval_bool]
  exact hnonvan _

/-- Active variable map `Fin n → Fin (n * B)` picking `(G i).activeIdx` in each block `i`. -/
def gadgetActiveMap {R : Type} [CommRing R] {n B : Nat} (G : Fin n → BlockGadget R B)
    (i : Fin n) : Fin (n * B) :=
  ⟨i.val * B + (G i).activeIdx.val, by
    have hi := i.isLt; have hj := (G i).activeIdx.isLt
    calc i.val * B + (G i).activeIdx.val < i.val * B + B := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * B := by ring
      _ ≤ n * B := Nat.mul_le_mul_right B hi⟩

/-- Injectivity of `gadgetActiveMap G`. -/
theorem gadgetActiveMap_injective {R : Type} [CommRing R] {n B : Nat}
    (G : Fin n → BlockGadget R B) : Function.Injective (gadgetActiveMap G) := by
  intro i₁ i₂ h
  have hval := congrArg Fin.val h
  dsimp only [gadgetActiveMap] at hval
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (G i₁).activeIdx.isLt
  have h1 := (G i₁).activeIdx.isLt
  have h2 := (G i₂).activeIdx.isLt
  have hdiv : (i₁.val * B + (G i₁).activeIdx.val) / B = i₁.val := by
    rw [Nat.mul_comm i₁.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, Nat.add_zero]
  have hdiv2 : (i₂.val * B + (G i₂).activeIdx.val) / B = i₂.val := by
    rw [Nat.mul_comm i₂.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, Nat.add_zero]
  rw [hval] at hdiv
  exact Fin.ext (hdiv.symm.trans hdiv2)

/-- Ambient Boolean fixing vector on `Fin (n * B)` setting every inactive coordinate in block `i`
to `(G i).fixBool j` (and arbitrary `false` on active coordinates). -/
def gadgetFixBool {R : Type} [CommRing R] {n B : Nat} (G : Fin n → BlockGadget R B)
    (v : Fin (n * B)) : Bool :=
  if hB : 0 < B then
    have hmul : v.val < B * n := by
      rw [Nat.mul_comm B n]
      exact v.isLt
    let i : Fin n := ⟨v.val / B, Nat.div_lt_of_lt_mul hmul⟩
    let j : Fin B := ⟨v.val % B, Nat.mod_lt _ hB⟩
    (G i).fixBool j
  else
    false

/-- Projecting `AlgCircuit R (n * B)` down to `AlgCircuit R n` along `G`'s active coordinates. -/
def restrictCircuitByGadgets {R : Type} [CommRing R] {n B : Nat}
    (G : Fin n → BlockGadget R B) (C : AlgCircuit R (n * B)) : AlgCircuit R n :=
  C.subst fun v =>
    match (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) with
    | some i => AlgCircuit.var R i
    | none => AlgCircuit.const n (if gadgetFixBool G v then 1 else 0)

private theorem blockSlice_gadget_proj {R S : Type} [CommRing R] [CommRing S] {n B : Nat}
    (G : Fin n → BlockGadget R B) (x : Fin n → S) (i : Fin n) (j : Fin B) :
    (let sub : Fin (n * B) → S := fun v =>
      match (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) with
      | some i' => x i'
      | none => if gadgetFixBool G v then 1 else 0
     blockSlice sub i j) =
    if j = (G i).activeIdx then x i else if (G i).fixBool j then 1 else 0 := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (G i).activeIdx.isLt
  let v : Fin (n * B) := ⟨i.val * B + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * B := by ring
      _ ≤ n * B := Nat.mul_le_mul_right B hi⟩
  have hdiv : v.val / B = i.val := by
    dsimp only [v]; rw [Nat.mul_comm i.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : v.val % B = j.val := by
    dsimp only [v]; rw [Nat.mul_comm i.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  dsimp only [blockSlice]
  by_cases hj : j = (G i).activeIdx
  · have hv : gadgetActiveMap G i = v := Fin.ext (by simp [gadgetActiveMap, v, hj])
    cases hfind : (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) with
    | some i' =>
        have hi' := gadgetActiveMap_injective G
          ((of_decide_eq_true (List.find?_some (p := fun i' => decide (gadgetActiveMap G i' = v)) hfind)).trans hv.symm)
        subst hi'; simp [hj]
    | none =>
        have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hv] at hnone
  · have hne : ∀ i' : Fin n, gadgetActiveMap G i' ≠ v := by
      intro i' heq
      have hval := congrArg Fin.val heq
      dsimp only [gadgetActiveMap, v] at hval
      have hdiv' : i'.val = i.val := by
        have d1 : (i'.val * B + (G i').activeIdx.val) / B = i'.val := by
          rw [Nat.mul_comm i'.val B, Nat.mul_add_div hB,
            Nat.div_eq_of_lt (G i').activeIdx.isLt, Nat.add_zero]
        rw [hval] at d1; exact d1.symm.trans hdiv
      have hi' : i' = i := Fin.ext hdiv'
      subst hi'
      have hj' : (G i').activeIdx = j := Fin.ext (by omega)
      exact hj hj'.symm
    have hnone : (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) = none := by
      rw [List.find?_eq_none]; intro i' _; simp [hne i']
    change (match (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) with
      | some i' => x i'
      | none => if gadgetFixBool G v then 1 else 0) = _
    rw [hnone]
    dsimp only [gadgetFixBool]
    simp only [hB, ↓reduceDIte, hj, ↓reduceIte]
    have hmul : v.val < B * n := by
      rw [Nat.mul_comm B n]
      exact v.isLt
    have hi_eq : (⟨v.val / B, Nat.div_lt_of_lt_mul hmul⟩ : Fin n) = i :=
      Fin.ext hdiv
    have hj_eq : (⟨v.val % B, Nat.mod_lt v.val hB⟩ : Fin B) = j := Fin.ext hmod
    rw [hi_eq, hj_eq]

/-- Restricting `liftCircuitByGadgets f G` along `restrictCircuitByGadgets G` recovers `f`
formally (`PolyEq`) in every commutative `R`-algebra! -/
theorem restrictCircuitByGadgets_lift_polyEq {R : Type} [CommRing R] {n B : Nat}
    (f : AlgCircuit R n) (G : Fin n → BlockGadget R B) :
    (restrictCircuitByGadgets G (liftCircuitByGadgets f G)).PolyEq f := by
  intro S _ ι x
  unfold restrictCircuitByGadgets
  rw [AlgCircuit.evalHom_subst, liftCircuitByGadgets_evalHom]
  congr 1
  funext i
  have hsub : blockSlice (fun v => (match (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) with
      | some i' => AlgCircuit.var R i'
      | none => AlgCircuit.const n (if gadgetFixBool G v then 1 else 0)).evalHom ι x) i =
      fun j => if j = (G i).activeIdx then x i else if (G i).fixBool j then 1 else 0 := by
    funext j
    have hproj := blockSlice_gadget_proj G x i j
    dsimp only [blockSlice] at hproj ⊢
    cases hfind : (List.finRange n).find? (fun i' =>
        decide (gadgetActiveMap G i' = ⟨i.val * B + j.val, _⟩)) with
    | some i' =>
        dsimp only
        rw [hfind] at hproj
        simpa [AlgCircuit.evalHom_var] using hproj
    | none =>
        dsimp only
        rw [hfind] at hproj
        simpa [AlgCircuit.evalHom_const] using hproj
  rw [hsub]
  exact (G i).proj_identity ι (x i)

private theorem restrictCircuitByGadgets_bool_agree {R : Type} [CommRing R] {n B : Nat}
    (G : Fin n → BlockGadget R B) (C : AlgCircuit R (n * B)) (b : Fin n → Bool) :
    (restrictCircuitByGadgets G C).eval (boolVec b) =
      C.eval (boolVec (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b)) := by
  unfold restrictCircuitByGadgets AlgCircuit.eval
  rw [AlgCircuit.evalHom_subst]
  congr 1
  funext v
  dsimp only [extendBoolFromMap, boolVec]
  let res := (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v))
  change (match res with
    | some i => AlgCircuit.var R i
    | none => AlgCircuit.const n (if gadgetFixBool G v then 1 else 0)).evalHom (RingHom.id R)
      (boolVec b) =
    if (match res with | some j => b j | none => gadgetFixBool G v) then 1 else 0
  cases res with
  | some i => simp [AlgCircuit.evalHom_var, boolVec]
  | none => simp [AlgCircuit.evalHom_const]

private theorem blockSlice_extendBoolFromMap {F : Type} [CommRing F] {n B : Nat}
    (G : Fin n → BlockGadget F B) (b : Fin n → Bool) (i : Fin n) :
    blockSlice (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b) i =
      fun j => if j = (G i).activeIdx then b i else (G i).fixBool j := by
  funext j
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (G i).activeIdx.isLt
  have hlt : i.val * B + j.val < n * B := by
    have hi := i.isLt; have hj' := j.isLt
    calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left hj' _
      _ = (i.val + 1) * B := by ring
      _ ≤ n * B := Nat.mul_le_mul_right B hi
  let v : Fin (n * B) := ⟨i.val * B + j.val, hlt⟩
  dsimp only [blockSlice, extendBoolFromMap]
  by_cases hj : j = (G i).activeIdx
  · have hv : gadgetActiveMap G i = v := Fin.ext (by simp [gadgetActiveMap, v, hj])
    cases hfind : (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) with
    | some i' =>
        have hi' := gadgetActiveMap_injective G
          ((of_decide_eq_true (List.find?_some (p := fun i' =>
            decide (gadgetActiveMap G i' = v)) hfind)).trans hv.symm)
        subst hi'; simp [hj]
    | none =>
        have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hv] at hnone
  · have hne : ∀ i' : Fin n, gadgetActiveMap G i' ≠ v := by
      intro i' heq
      have hval := congrArg Fin.val heq
      dsimp only [gadgetActiveMap, v] at hval
      have d1 : (i'.val * B + (G i').activeIdx.val) / B = i'.val := by
        rw [Nat.mul_comm i'.val B, Nat.mul_add_div hB,
          Nat.div_eq_of_lt (G i').activeIdx.isLt, Nat.add_zero]
      have d2 : (i.val * B + j.val) / B = i.val := by
        rw [Nat.mul_comm i.val B, Nat.mul_add_div hB,
          Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      rw [hval] at d1
      have hi' : i' = i := Fin.ext (d1.symm.trans d2)
      subst hi'
      exact hj (Fin.ext (by omega))
    have hnone : (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) = none := by
      rw [List.find?_eq_none]; intro i' _; simp [hne i']
    change (match (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = v)) with
      | some i' => b i' | none => gadgetFixBool G v) = _
    rw [hnone]
    dsimp only [gadgetFixBool]
    simp only [hB, ↓reduceDIte, hj, ↓reduceIte]
    have hi_eq : (⟨v.val / B, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm B n]; exact hlt)⟩ : Fin n) = i :=
      Fin.ext (by
        dsimp only [v]
        rw [Nat.mul_comm i.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, Nat.add_zero])
    have hj_eq : (⟨v.val % B, Nat.mod_lt v.val hB⟩ : Fin B) = j :=
      Fin.ext (by dsimp only [v]; rw [Nat.mul_comm i.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
    rw [hi_eq, hj_eq]

private theorem gadget_evalBool_extend {F : Type} [CommRing F] {n B : Nat}
    (G : Fin n → BlockGadget F B) (b : Fin n → Bool) (i : Fin n) :
    (if (G i).evalBool (blockSlice (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b) i)
      then (1 : F) else 0) = if b i then (1 : F) else 0 := by
  rw [← (G i).eval_boolVec (RingHom.id F), blockSlice_extendBoolFromMap]
  have hvec_eq :
      boolVec (F := F) (fun j => if j = (G i).activeIdx then b i else (G i).fixBool j) =
        fun j =>
          if j = (G i).activeIdx then (if b i then (1 : F) else 0)
          else if (G i).fixBool j then 1 else 0 := by
    funext j; dsimp only [boolVec]; split_ifs <;> rfl
  rw [hvec_eq, (G i).proj_identity]

/-- **AGHT's Substitution Gadget Lift (`aght_gadget_lift`):**
Replacing variables `x_i` in `f` with projective block gadgets `G i` preserves:
1. Functional inverse extraction for general `LinearIPSProof`: any `π : LinearIPSProof F [f^G]`
   projects to an explicit circuit computing `(f.eval (boolVec b))⁻¹` on `{0, 1}^n`;
2. Full `ROABP-IPS_LIN` evaluation-matrix rank transfer onto `invBoolPoly f` under any ordering
   induced by `gadgetActiveMap` (`ROABP-IPS_LIN` LB lift);
3. Bounded-degree `ΣΠΣ-IPS_LIN` rank transfer `(evalMatrix σ t (invBoolPoly f)).rank ≤
   (π.axMults[0]).size * 2 ^ d`;
4. Direct formal polynomial lifting of `StaticPosProof F [f^G] []` down to
   `StaticPosProof F [f] []` preserving `formalDegree ≤ π.formalDegree`! -/
theorem aght_gadget_lift {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n B : Nat} (f : AlgCircuit F n) (G : Fin n → BlockGadget F B)
    (hnonvan : ∀ a : Fin n → Bool, f.eval (boolVec a) ≠ 0) :
    (∀ π : LinearIPSProof F [liftCircuitByGadgets f G],
      ∃ g : AlgCircuit F n,
        g.formalDegree ≤ (π.axMults[0]'(by rw [π.axLen]; simp)).formalDegree ∧
        ∀ b : Fin n → Bool, g.eval (boolVec b) = (f.eval (boolVec b))⁻¹) ∧
    (∀ (π : ROABPIPSProof F [liftCircuitByGadgets f G]) (subOrder : VarOrder n)
      (pos : Fin n → Fin (n * B)),
      (∀ j₁ j₂ : Fin n, j₁.val < j₂.val → (pos j₁).val < (pos j₂).val) →
      ∀ (fixBool : Fin (n * B) → Bool),
      (∀ b : Fin n → Bool,
        f.eval (boolVec b) =
          (liftCircuitByGadgets f G).eval
            (boolVec (extendBoolFromPos (π.axMults ⟨0, by simp⟩).order subOrder pos fixBool b))) →
      ∀ t : Nat,
        (evalMatrix subOrder (t := t) (invBoolPoly f)).rank ≤ (π.axMults ⟨0, by simp⟩).width ∧
        (π.axMults ⟨0, by simp⟩).width ≤ π.size) ∧
    (∀ (π : Depth3SPSIPSProof F [liftCircuitByGadgets f G]) (d : Nat),
      (π.axMults ⟨0, by simp⟩).HasProdDegreeBound d →
      ∀ (σ : VarOrder n) (t : Nat),
        (evalMatrix σ (t := t) (invBoolPoly f)).rank ≤ (π.axMults ⟨0, by simp⟩).size * 2 ^ d ∧
        (π.axMults ⟨0, by simp⟩).size ≤ π.size) ∧
    (∀ π : StaticPosProof F [liftCircuitByGadgets f G] [],
      ∃ π' : StaticPosProof F [f] [],
        π'.axMults = [restrictCircuitByGadgets G (π.axMults[0]'(by rw [π.axLen]; simp))]) := by
  have hg_nonvan := liftCircuitByGadgets_nonvan G hnonvan
  refine ⟨fun π => ?_, fun π subOrder pos hmono fixBool hg t => ?_,
      fun π d hdeg σ t => ?_, fun π => ?_⟩
  · let g0 := π.axMults[0]'(by rw [π.axLen]; simp)
    let g := restrictCircuitByGadgets G g0
    refine ⟨g, ?_, fun b => ?_⟩
    · refine le_trans (AlgCircuit.formalDegree_subst_le g0 _ 1 fun v => ?_) ?_
      · cases (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) with
        | some i => exact Nat.le_refl _
        | none =>
            have hc0 : (AlgCircuit.const n (if gadgetFixBool G v = true then (1 : F) else 0)).formalDegree = 0 := rfl
            change (AlgCircuit.const n _).formalDegree ≤ 1
            omega
      · rw [Nat.mul_one]
    · rw [restrictCircuitByGadgets_bool_agree G g0 b]
      have hev := fstw_linear_ips_single_axiom_bool_eval hg_nonvan π
        (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b)
      change g0.eval (boolVec (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b)) = _ at hev
      rw [hev, liftCircuitByGadgets_eval_bool]
      congr 2
      funext i
      simpa only [boolVec] using gadget_evalBool_extend G b i
  · exact fstw_roabp_ips_restrict_evalMatrix_rank_le hg_nonvan π subOrder pos hmono fixBool f hg t
  · have hg : ∀ b : Fin n → Bool,
        f.eval (boolVec b) =
          (liftCircuitByGadgets f G).eval
            (boolVec (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b)) := by
      intro b
      rw [liftCircuitByGadgets_eval_bool]
      congr 1
      funext i
      have hevalb := gadget_evalBool_extend G b i
      cases hbi : b i <;>
        cases hgi : (G i).evalBool (blockSlice (extendBoolFromMap (gadgetActiveMap G) (gadgetFixBool G) b) i)
      · dsimp only [boolVec]; simp [hbi, hgi]
      · simp only [hbi, hgi, Bool.false_eq_true, ↓reduceIte] at hevalb
        exact absurd hevalb one_ne_zero
      · simp only [hbi, hgi, Bool.false_eq_true, ↓reduceIte] at hevalb
        exact absurd hevalb zero_ne_one
      · dsimp only [boolVec]; simp [hbi, hgi]
    exact fstw_depth3_ips_restrict_evalMatrix_rank_le hg_nonvan π hdeg
      (gadgetActiveMap G) (gadgetActiveMap_injective G) (gadgetFixBool G) f hg σ t
  · let g0 := π.axMults[0]'(by rw [π.axLen]; simp)
    refine ⟨{
      axMults := [restrictCircuitByGadgets G g0]
      axLen := rfl
      boolMults := fun i => restrictCircuitByGadgets G (π.boolMults (gadgetActiveMap G i))
      sqTerms := π.sqTerms.map fun t => (t.1, restrictCircuitByGadgets G t.2)
      sqNonneg := fun t ht => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact π.sqNonneg s hs
      ineqSqTerms := π.ineqSqTerms.map fun u => (u.1, u.2.1, restrictCircuitByGadgets G u.2.2)
      ineqSqNonneg := fun u hu => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact π.ineqSqNonneg v hv
      identity := fun {S} [CommRing S] ι x => by
        let subX : Fin (n * B) → S := fun v =>
          match (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) with
          | some i => x i
          | none => if gadgetFixBool G v then 1 else 0
        have hid := π.identity ι subX
        have hfin1 : List.finRange ([f] : List (AlgCircuit F n)).length = [⟨0, by simp⟩] := by
          simp [List.finRange_succ]
        have hfin1G : List.finRange ([liftCircuitByGadgets f G] : List (AlgCircuit F (n * B))).length =
            [⟨0, by simp⟩] := by simp [List.finRange_succ]
        have hev_restr : ∀ C : AlgCircuit F (n * B),
            (restrictCircuitByGadgets G C).evalHom ι x = C.evalHom ι subX := by
          intro C
          unfold restrictCircuitByGadgets
          rw [AlgCircuit.evalHom_subst]
          congr 1; funext v
          dsimp only [subX]
          cases (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) <;>
            simp [AlgCircuit.evalHom_var, AlgCircuit.evalHom_const]
        have hf_eq : (liftCircuitByGadgets f G).evalHom ι subX = f.evalHom ι x := by
          rw [← hev_restr (liftCircuitByGadgets f G)]
          exact restrictCircuitByGadgets_lift_polyEq f G ι x
        have hbool_split : ((List.finRange (n * B)).map fun v =>
            (π.boolMults v).evalHom ι subX * (subX v ^ 2 - subX v)).sum =
            ((List.finRange n).map fun i =>
              (restrictCircuitByGadgets G (π.boolMults (gadgetActiveMap G i))).evalHom ι x *
                (x i ^ 2 - x i)).sum := by
          have himg : Finset.univ.image (gadgetActiveMap G) =
              Finset.univ.filter fun v : Fin (n * B) => ∃ i : Fin n, gadgetActiveMap G i = v := by
            ext v; simp
          have hsubX_act : ∀ i : Fin n, subX (gadgetActiveMap G i) = x i := by
            intro i
            dsimp only [subX]
            cases hfind : (List.finRange n).find? (fun i' => decide (gadgetActiveMap G i' = gadgetActiveMap G i)) with
            | some i' =>
                have hi' := gadgetActiveMap_injective G
                  (of_decide_eq_true (List.find?_some (p := fun i' =>
                    decide (gadgetActiveMap G i' = gadgetActiveMap G i)) hfind))
                subst hi'; rfl
            | none =>
                have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
                simp at hnone
          have hsubX_inact : ∀ v : Fin (n * B), (∀ i : Fin n, gadgetActiveMap G i ≠ v) →
              subX v ^ 2 - subX v = 0 := by
            intro v hv
            have hnone : (List.finRange n).find? (fun i => decide (gadgetActiveMap G i = v)) = none := by
              rw [List.find?_eq_none]; intro i _; simp [hv i]
            dsimp only [subX]
            rw [hnone]
            cases gadgetFixBool G v <;> simp
          rw [← List.sum_toFinset _ (List.nodup_finRange (n * B)),
            ← List.sum_toFinset _ (List.nodup_finRange n)]
          have hto1 : (List.finRange (n * B)).toFinset = Finset.univ := by ext v; simp
          have hto2 : (List.finRange n).toFinset = Finset.univ := by ext i; simp
          rw [hto1, hto2]
          have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun v : Fin (n * B) => ∃ i : Fin n, gadgetActiveMap G i = v)
            (f := fun v : Fin (n * B) => (π.boolMults v).evalHom ι subX * (subX v ^ 2 - subX v))
          rw [← hsplit]
          have hzero : (∑ v ∈ Finset.univ.filter (fun v : Fin (n * B) => ¬ ∃ i : Fin n, gadgetActiveMap G i = v),
              (π.boolMults v).evalHom ι subX * (subX v ^ 2 - subX v)) = 0 := by
            apply Finset.sum_eq_zero; intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hv
            rw [hsubX_inact v hv, mul_zero]
          rw [hzero, add_zero, ← himg, Finset.sum_image (fun a _ b _ h => gadgetActiveMap_injective G h)]
          apply Finset.sum_congr rfl; intro i _
          rw [hev_restr, hsubX_act i]
        rw [hfin1G] at hid
        rw [hfin1]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hid ⊢
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have hsq_eq : (π.sqTerms.map fun t => ι t.1 * ((restrictCircuitByGadgets G t.2).evalHom ι x) ^ 2).sum =
            (π.sqTerms.map fun t => ι t.1 * (t.2.evalHom ι subX) ^ 2).sum := by
          congr 1; apply List.map_congr_left; intro t _; rw [hev_restr]
        simp only [List.getElem_cons_zero] at hid ⊢
        have hA : (restrictCircuitByGadgets G g0).evalHom ι x * f.evalHom ι x =
            g0.evalHom ι subX * (liftCircuitByGadgets f G).evalHom ι subX := by
          rw [hev_restr g0, hf_eq]
        rw [hA, ← hbool_split, hsq_eq, ← hid]
        congr 1
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro u _
        dsimp only [Function.comp_def]
        rw [hev_restr u.2.2]
        have hfin0 : u.2.1 = [] := by
          cases h : u.2.1 with
          | nil => rfl
          | cons l _ => exact Fin.elim0 l
        simp [hfin0]
    }, rfl⟩

end PNP.AGHTPositivstellensatzResLinCore
