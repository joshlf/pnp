/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PudlakSgallSpanProgramCore
import PNP.AlgebraicProofCore

/-!
# Pudlák–Sgall Nullstellensatz (`NS_F`) General & Monotone Feasible Interpolation

This module mechanizes the Nullstellensatz feasible interpolation theorems of Pudlák and Sgall
(1997) over arbitrary fields `F`, extracting explicit span programs (`SpanProgram F nP`) and
monotone span programs (`MonotoneSpanProgram F nP`) directly from `AlgNSRefutation F` proofs:

1. **Split Polynomial Systems (`SplitPolySystem F nP nQ nR`):**
   - Partitions `Fin (nP + nQ + nR)` into shared variables `p : Fin nP`, `A`-private variables
     `q : Fin nQ`, and `B`-private variables `r : Fin nR`, with disjoint-support predicates
     `UsesOnlyPQ`, `UsesOnlyPR`, `UsesOnlyQ`, and `UsesOnlyR`, Boolean satisfiability predicates
     `SatA` and `SatB`, and exact partial-evaluation algebra homomorphisms `evalPartialPQ` and
     `evalPartialPR`.
   - Proves disjointness of `SatA` and `SatB` from any `AlgNSRefutation F S.toAxioms`
     (`splitPoly_unsat_of_algNS`) and compiles `SplitCNF` into `SplitPolySystem` preserving
     satisfiability (`splitCNFToPolySystem`).

2. **General `NS_F` Feasible Interpolation (`ns_feasible_interpolation_spanProgram`):**
   - For ANY split polynomial system `S : SplitPolySystem F nP nQ nR` (with completely arbitrary
     polynomials in `S.axiomsA` and `S.axiomsB`) and ANY Nullstellensatz refutation
     `π : AlgNSRefutation F S.toAxioms` over any `[Field F]`, constructively extracts a general
     span program `SP : SpanProgram F nP` separating `SatA S` from `SatB S` with exact size bound
     `SP.size ≤ 2 * π.size * π.deg` (and sharper variable-occurrence bound
     `SP.size ≤ 2 * pVarOccurrences (nsPartA S π)`).
   - Uses a canonical single-variable peeling chain on `(p, q)`-monomials of `P_A` paired with
     quotient elimination (`spQuotientAlwaysActive`) of the `R`-coefficient rows and exact
     size-preserving complementation (`spComplement`).

3. **Monotone `NS_F` Feasible Interpolation (`ns_monotone_feasible_interpolation_mSP`):**
   - Formalizes both symmetric monotone split polarity regimes:
     - `IsMonotoneNegB S`: every `B`-axiom is either `P`-free (`UsesOnlyR`) or single-variable
       positively multiplied `X (varP i) * e'` with `UsesOnlyR e'` (covering negative shared
       variables in `B`, such as `(k - 1)`-Coloring in Clique–Coloring);
     - `IsMonotonePosA S`: every `A`-axiom is either `P`-free (`UsesOnlyQ`) or
       `(1 - X (varP i)) * f'` with `UsesOnlyQ f'` (covering positive shared variables in `A`,
       such as `k`-Clique in Clique–Coloring).
   - Proves that under EITHER `IsMonotoneNegB S` OR `IsMonotonePosA S`, ANY
     `π : AlgNSRefutation F S.toAxioms` over ANY `[Field F]` yields an explicit
     `P : MonotoneSpanProgram F nP` of exact linear size **`P.size ≤ π.size`** accepting every
     `p` with `SatA S p` and rejecting every `p` with `SatB S p` (using `mspQuotientAlwaysActive`
     for `IsMonotoneNegB`, and `P`-complement symmetry + `mspDual` for `IsMonotonePosA`).
   - Extends to multi-variable monotone `B`-axioms (`IsMonotoneMultiNegB S dB`), extracting a
     `MonotoneSpanProgram F nP` of size `≤ dB * π.size` via positive variable-chain telescoping.

## Main References

- Pavel Pudlák and Jiří Sgall (1997), *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, in *Proof Complexity and Feasible Arithmetics*, DIMACS Series in
  Discrete Mathematics and Theoretical Computer Science **39**:279–295, `doi:10.1090/dimacs/039/15`.
- Mauricio Karchmer and Avi Wigderson (1993), *"On span programs"*, Proc. 8th Structure in
  Complexity Theory Conference, pp. 102–111.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakSgallNSInterpolationTheorem

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.AlgebraicProofCore
open PNP.PudlakSgallSpanProgramCore

/-! ## Section 1: Split Polynomial Systems & Partial Evaluation Homomorphisms -/

/-- Shared variable index `p_i` inside `Fin (nP + nQ + nR)`. -/
def varP (nP nQ nR : Nat) (i : Fin nP) : Fin (nP + nQ + nR) :=
  ⟨i.val, by omega⟩

/-- Private `A`-variable index `q_j` inside `Fin (nP + nQ + nR)`. -/
def varQ (nP nQ nR : Nat) (j : Fin nQ) : Fin (nP + nQ + nR) :=
  ⟨nP + j.val, by omega⟩

/-- Private `B`-variable index `r_k` inside `Fin (nP + nQ + nR)`. -/
def varR (nP nQ nR : Nat) (k : Fin nR) : Fin (nP + nQ + nR) :=
  ⟨nP + nQ + k.val, by omega⟩

/-- Combined Boolean assignment `(p, q, r)` on `Fin (nP + nQ + nR)`. -/
def splitAssignPQR {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR) :
    Assignment (nP + nQ + nR) := fun v =>
  if hP : v.val < nP then p ⟨v.val, hP⟩
  else if hQ : v.val < nP + nQ then q ⟨v.val - nP, by omega⟩
  else r ⟨v.val - (nP + nQ), by omega⟩

/-- Evaluating `splitAssignPQR p q r` on `varP i` returns `p i`. -/
@[simp] theorem splitAssignPQR_varP {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR) (i : Fin nP) :
    splitAssignPQR p q r (varP nP nQ nR i) = p i := by
  simp [splitAssignPQR, varP, i.isLt]

/-- Evaluating `splitAssignPQR p q r` on `varQ j` returns `q j`. -/
@[simp] theorem splitAssignPQR_varQ {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR) (j : Fin nQ) :
    splitAssignPQR p q r (varQ nP nQ nR j) = q j := by
  have h1 : ¬ (nP + j.val < nP) := by omega
  have h2 : nP + j.val < nP + nQ := by omega
  simp [splitAssignPQR, varQ, h1, h2]

/-- Evaluating `splitAssignPQR p q r` on `varR k` returns `r k`. -/
@[simp] theorem splitAssignPQR_varR {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR) (k : Fin nR) :
    splitAssignPQR p q r (varR nP nQ nR k) = r k := by
  have h1 : ¬ (nP + nQ + k.val < nP) := by omega
  have h2 : ¬ (nP + nQ + k.val < nP + nQ) := by omega
  simp [splitAssignPQR, varR, h1, h2]

/-- Boolean value in a commutative ring `R`: `1` for `true`, `0` for `false`. -/
def boolVal (R : Type) [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

/-- Polynomial uses only shared `p`-variables and `A`-private `q`-variables (no `r`-variables). -/
def UsesOnlyPQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) : Prop :=
  ∀ m ∈ f.support, ∀ k : Fin nR, m (varR nP nQ nR k) = 0

/-- Polynomial uses only shared `p`-variables and `B`-private `r`-variables (no `q`-variables). -/
def UsesOnlyPR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) : Prop :=
  ∀ m ∈ f.support, ∀ j : Fin nQ, m (varQ nP nQ nR j) = 0

/-- Polynomial uses only `A`-private `q`-variables (neither `p` nor `r`). -/
def UsesOnlyQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) : Prop :=
  ∀ m ∈ f.support, (∀ i : Fin nP, m (varP nP nQ nR i) = 0) ∧
    (∀ k : Fin nR, m (varR nP nQ nR k) = 0)

/-- Polynomial uses only `B`-private `r`-variables (neither `p` nor `q`). -/
def UsesOnlyR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) : Prop :=
  ∀ m ∈ f.support, (∀ i : Fin nP, m (varP nP nQ nR i) = 0) ∧
    (∀ j : Fin nQ, m (varQ nP nQ nR j) = 0)

/-- Every `UsesOnlyQ` polynomial also satisfies `UsesOnlyPQ`. -/
theorem UsesOnlyQ.toPQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyQ f) : UsesOnlyPQ f :=
  fun m hm k => (h m hm).2 k

/-- Every `UsesOnlyR` polynomial also satisfies `UsesOnlyPR`. -/
theorem UsesOnlyR.toPR {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyR f) : UsesOnlyPR f :=
  fun m hm j => (h m hm).2 j

/-- Evaluating a `UsesOnlyPQ` polynomial is independent of the `r`-block. -/
theorem eval_usesOnlyPQ_indep {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyPQ f)
    (α β : Fin (nP + nQ + nR) → R)
    (hP : ∀ i : Fin nP, α (varP nP nQ nR i) = β (varP nP nQ nR i))
    (hQ : ∀ j : Fin nQ, α (varQ nP nQ nR j) = β (varQ nP nQ nR j)) :
    MvPolynomial.eval α f = MvPolynomial.eval β f := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hvP : v.val < nP
  · have hv : v = varP nP nQ nR ⟨v.val, hvP⟩ := Fin.ext rfl
    rw [hv, hP]
  · by_cases hvQ : v.val < nP + nQ
    · have hv : v = varQ nP nQ nR ⟨v.val - nP, by omega⟩ := Fin.ext (by dsimp [varQ]; omega)
      rw [hv, hQ]
    · have hv : v = varR nP nQ nR ⟨v.val - (nP + nQ), by omega⟩ :=
        Fin.ext (by dsimp [varR]; omega)
      rw [hv, h m hm]
      simp

/-- Evaluating a `UsesOnlyPR` polynomial is independent of the `q`-block. -/
theorem eval_usesOnlyPR_indep {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyPR f)
    (α β : Fin (nP + nQ + nR) → R)
    (hP : ∀ i : Fin nP, α (varP nP nQ nR i) = β (varP nP nQ nR i))
    (hR : ∀ k : Fin nR, α (varR nP nQ nR k) = β (varR nP nQ nR k)) :
    MvPolynomial.eval α f = MvPolynomial.eval β f := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hvP : v.val < nP
  · have hv : v = varP nP nQ nR ⟨v.val, hvP⟩ := Fin.ext rfl
    rw [hv, hP]
  · by_cases hvQ : v.val < nP + nQ
    · have hv : v = varQ nP nQ nR ⟨v.val - nP, by omega⟩ := Fin.ext (by dsimp [varQ]; omega)
      rw [hv, h m hm]
      simp
    · have hv : v = varR nP nQ nR ⟨v.val - (nP + nQ), by omega⟩ :=
        Fin.ext (by dsimp [varR]; omega)
      rw [hv, hR]

/-- **Split Polynomial System (`SplitPolySystem R nP nQ nR`):**
Two lists of polynomial equations `A(p, q)` and `B(p, r)` sharing only the `p`-variables. -/
structure SplitPolySystem (R : Type) [CommRing R] (nP nQ nR : Nat) where
  -- `A`-side axioms depending only on `p` and `q`.
  axiomsA : List (MvPolynomial (Fin (nP + nQ + nR)) R)
  -- `B`-side axioms depending only on `p` and `r`.
  axiomsB : List (MvPolynomial (Fin (nP + nQ + nR)) R)
  -- Variable-disjointness guarantee for `axiomsA`.
  onlyPQ : ∀ f ∈ axiomsA, UsesOnlyPQ f
  -- Variable-disjointness guarantee for `axiomsB`.
  onlyPR : ∀ e ∈ axiomsB, UsesOnlyPR e

/-- Combined axiom list `A(p, q) ++ B(p, r)`. -/
def SplitPolySystem.toAxioms {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) : List (MvPolynomial (Fin (nP + nQ + nR)) R) :=
  S.axiomsA ++ S.axiomsB

/-- `A`-side satisfiability on shared assignment `p`: `∃ q, A(p, q) = 0`. -/
def SplitPolySystem.SatA {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (p : Assignment nP) : Prop :=
  ∃ q : Assignment nQ, ∀ f ∈ S.axiomsA,
    MvPolynomial.eval (boolAssign R (splitAssignPQR p q (fun _ => false))) f = 0

/-- `B`-side satisfiability on shared assignment `p`: `∃ r, B(p, r) = 0`. -/
def SplitPolySystem.SatB {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (p : Assignment nP) : Prop :=
  ∃ r : Assignment nR, ∀ e ∈ S.axiomsB,
    MvPolynomial.eval (boolAssign R (splitAssignPQR p (fun _ => false) r)) e = 0

/-- Any `AlgNSRefutation R S.toAxioms` over a nontrivial ring `R` certifies that `SatA S` and
`SatB S` are disjoint on every shared Boolean input `p`. -/
theorem splitPoly_unsat_of_algNS {R : Type} [CommRing R] [Nontrivial R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) (p : Assignment nP) :
    ¬ (S.SatA p ∧ S.SatB p) := by
  rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
  refine algNS_sound π (boolAssign R (splitAssignPQR p q r)) ?_ ?_
  · intro f hf
    rcases List.mem_append.mp hf with hA | hB
    · have hEq := eval_usesOnlyPQ_indep (S.onlyPQ f hA)
        (boolAssign R (splitAssignPQR p q r))
        (boolAssign R (splitAssignPQR p q (fun _ => false)))
        (fun i => by simp [boolAssign]) (fun j => by simp [boolAssign])
      rw [hEq]
      exact hq f hA
    · have hEq := eval_usesOnlyPR_indep (S.onlyPR f hB)
        (boolAssign R (splitAssignPQR p q r))
        (boolAssign R (splitAssignPQR p (fun _ => false) r))
        (fun i => by simp [boolAssign]) (fun k => by simp [boolAssign])
      rw [hEq]
      exact hr f hB
  · intro i
    dsimp only [boolAssign]
    cases splitAssignPQR p q r i <;> simp

/-- Partial evaluation algebra homomorphism substituting Boolean values `p, q` into `p, q`-variables
while leaving `r`-variables as formal indeterminates in `MvPolynomial (Fin nR) R`. -/
noncomputable def evalPartialPQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) :
    MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] MvPolynomial (Fin nR) R :=
  MvPolynomial.aeval fun v =>
    if hP : v.val < nP then MvPolynomial.C (boolVal R (p ⟨v.val, hP⟩))
    else if hQ : v.val < nP + nQ then MvPolynomial.C (boolVal R (q ⟨v.val - nP, by omega⟩))
    else MvPolynomial.X ⟨v.val - (nP + nQ), by omega⟩

/-- Partial evaluation algebra homomorphism substituting Boolean values `p, r` into `p, r`-variables
while leaving `q`-variables as formal indeterminates in `MvPolynomial (Fin nQ) R`. -/
noncomputable def evalPartialPR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (r : Assignment nR) :
    MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] MvPolynomial (Fin nQ) R :=
  MvPolynomial.aeval fun v =>
    if hP : v.val < nP then MvPolynomial.C (boolVal R (p ⟨v.val, hP⟩))
    else if hQ : v.val < nP + nQ then MvPolynomial.X ⟨v.val - nP, by omega⟩
    else MvPolynomial.C (boolVal R (r ⟨v.val - (nP + nQ), by omega⟩))

/-- Evaluating `evalPartialPQ p q f` at `boolAssign R r` equals full evaluation at `(p, q, r)`. -/
theorem eval_evalPartialPQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR)
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) :
    MvPolynomial.eval (boolAssign R r) (evalPartialPQ p q f) =
      MvPolynomial.eval (boolAssign R (splitAssignPQR p q r)) f := by
  let lhs : MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] R :=
    (MvPolynomial.aeval (boolAssign R r)).comp (evalPartialPQ p q)
  let rhs : MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] R :=
    MvPolynomial.aeval (boolAssign R (splitAssignPQR p q r))
  change lhs f = rhs f
  have hEq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [lhs, rhs, AlgHom.comp_apply, evalPartialPQ, MvPolynomial.aeval_X]
    by_cases hP : v.val < nP
    · simp [hP, splitAssignPQR, boolAssign, boolVal]
    · by_cases hQ : v.val < nP + nQ
      · simp [hP, hQ, splitAssignPQR, boolAssign, boolVal]
      · simp [hP, hQ, splitAssignPQR, boolAssign, boolVal]
  rw [hEq]

/-- Evaluating `evalPartialPR p r f` at `boolAssign R q` equals full evaluation at `(p, q, r)`. -/
theorem eval_evalPartialPR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR)
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) :
    MvPolynomial.eval (boolAssign R q) (evalPartialPR p r f) =
      MvPolynomial.eval (boolAssign R (splitAssignPQR p q r)) f := by
  let lhs : MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] R :=
    (MvPolynomial.aeval (boolAssign R q)).comp (evalPartialPR p r)
  let rhs : MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] R :=
    MvPolynomial.aeval (boolAssign R (splitAssignPQR p q r))
  change lhs f = rhs f
  have hEq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [lhs, rhs, AlgHom.comp_apply, evalPartialPR, MvPolynomial.aeval_X]
    by_cases hP : v.val < nP
    · simp [hP, splitAssignPQR, boolAssign, boolVal]
    · by_cases hQ : v.val < nP + nQ
      · simp [hP, hQ, splitAssignPQR, boolAssign, boolVal]
      · simp [hP, hQ, splitAssignPQR, boolAssign, boolVal]
  rw [hEq]

/-- On any `UsesOnlyPQ` polynomial, `evalPartialPQ p q f` is a constant polynomial. -/
theorem evalPartialPQ_usesOnlyPQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ)
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyPQ f) :
    evalPartialPQ p q f =
      MvPolynomial.C (MvPolynomial.eval (boolAssign R (splitAssignPQR p q (fun _ => false))) f) := by
  rw [MvPolynomial.as_sum f, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  dsimp only [evalPartialPQ]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  simp only [MvPolynomial.algebraMap_eq, map_mul, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hvP : v.val < nP
  · simp only [hvP, ↓reduceDIte, splitAssignPQR, boolAssign, boolVal, map_pow]
  · by_cases hvQ : v.val < nP + nQ
    · simp only [hvP, hvQ, ↓reduceDIte, splitAssignPQR, boolAssign, boolVal, map_pow]
    · have hv : v = varR nP nQ nR ⟨v.val - (nP + nQ), by omega⟩ :=
        Fin.ext (by dsimp [varR]; omega)
      rw [hv, h m hm]
      simp

/-- On any `UsesOnlyPR` polynomial, `evalPartialPR p r e` is a constant polynomial. -/
theorem evalPartialPR_usesOnlyPR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (r : Assignment nR)
    {e : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyPR e) :
    evalPartialPR p r e =
      MvPolynomial.C (MvPolynomial.eval (boolAssign R (splitAssignPQR p (fun _ => false) r)) e) := by
  rw [MvPolynomial.as_sum e, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  dsimp only [evalPartialPR]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  simp only [MvPolynomial.algebraMap_eq, map_mul, Finsupp.prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hvP : v.val < nP
  · simp only [hvP, ↓reduceDIte, splitAssignPQR, boolAssign, boolVal, map_pow]
  · by_cases hvQ : v.val < nP + nQ
    · have hv : v = varQ nP nQ nR ⟨v.val - nP, by omega⟩ := Fin.ext (by dsimp [varQ]; omega)
      rw [hv, h m hm]
      simp
    · simp only [hvP, hvQ, ↓reduceDIte, splitAssignPQR, boolAssign, boolVal, map_pow]

/-- On any `UsesOnlyR` polynomial, `evalPartialPQ p q e` is independent of `p` and `q`. -/
theorem evalPartialPQ_usesOnlyR_indep {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p₁ p₂ : Assignment nP) (q₁ q₂ : Assignment nQ)
    {e : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyR e) :
    evalPartialPQ p₁ q₁ e = evalPartialPQ p₂ q₂ e := by
  rw [MvPolynomial.as_sum e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  dsimp only [evalPartialPQ]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hvP : v.val < nP
  · have hv : v = varP nP nQ nR ⟨v.val, hvP⟩ := Fin.ext rfl
    rw [hv, (h m hm).1]
    simp
  · by_cases hvQ : v.val < nP + nQ
    · have hv : v = varQ nP nQ nR ⟨v.val - nP, by omega⟩ := Fin.ext (by dsimp [varQ]; omega)
      rw [hv, (h m hm).2]
      simp
    · simp [hvP, hvQ]

/-- Canonical projection of a `UsesOnlyR` polynomial into `MvPolynomial (Fin nR) R`. -/
noncomputable def restrictToR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (e : MvPolynomial (Fin (nP + nQ + nR)) R) : MvPolynomial (Fin nR) R :=
  evalPartialPQ (fun _ => false) (fun _ => false) e

/-- For any `UsesOnlyR` polynomial `e`, `evalPartialPQ p q e = restrictToR e`. -/
theorem evalPartialPQ_eq_restrictToR {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ)
    {e : MvPolynomial (Fin (nP + nQ + nR)) R} (h : UsesOnlyR e) :
    evalPartialPQ p q e = restrictToR e :=
  evalPartialPQ_usesOnlyR_indep p (fun _ => false) q (fun _ => false) h

/-- Map variable indices from `SplitCNF nQ nR nP` ordering `(x=q, y=r, z=p)` to `(p, q, r)`. -/
def reorderSplitCNFVar (nP nQ nR : Nat) (v : Fin (nQ + nR + nP)) : Fin (nP + nQ + nR) :=
  if hQ : v.val < nQ then varQ nP nQ nR ⟨v.val, hQ⟩
  else if hR : v.val < nQ + nR then varR nP nQ nR ⟨v.val - nQ, by omega⟩
  else varP nP nQ nR ⟨v.val - (nQ + nR), by omega⟩

/-- Translate a `SplitCNF nQ nR nP` into an equivalent `SplitPolySystem R nP nQ nR` via
`clausePoly R` after variable reordering. -/
noncomputable def splitCNFToPolySystem (R : Type) [CommRing R] {nQ nR nP : Nat}
    (S : SplitCNF nQ nR nP) : SplitPolySystem R nP nQ nR where
  axiomsA := S.clausesA.map fun c =>
    clausePoly R (c.map fun l => ⟨reorderSplitCNFVar nP nQ nR l.var, l.sign⟩)
  axiomsB := S.clausesB.map fun c =>
    clausePoly R (c.map fun l => ⟨reorderSplitCNFVar nP nQ nR l.var, l.sign⟩)
  onlyPQ := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
    have hcA : isAClause nQ nR nP c = true := S.onlyXZ c hc
    have hsub : ∀ (d : Clause (nQ + nR + nP)), isAClause nQ nR nP d = true →
        UsesOnlyPQ (R := R) (nP := nP) (nQ := nQ) (nR := nR)
          (clausePoly R (d.map fun l => ⟨reorderSplitCNFVar nP nQ nR l.var, l.sign⟩)) := by
      intro d
      induction d with
      | nil =>
          intro _ m hm k
          have hm0 : m = 0 := mem_support_one_eq_zero (by simpa [clausePoly] using hm)
          subst hm0; simp
      | cons l ls ih =>
          intro hd m hm k
          simp only [isAClause, List.all_cons, Bool.and_eq_true] at hd
          simp only [clausePoly, List.map_cons, List.prod_cons] at hm
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          simp only [Finsupp.coe_add, Pi.add_apply]
          have hm2 : m₂ (varR nP nQ nR k) = 0 := ih hd.2 m₂ hm₂ k
          have hv_ne : reorderSplitCNFVar nP nQ nR l.var ≠ varR nP nQ nR k := by
            intro heq
            have hny : isVarY nQ nR nP l.var = false := by
              have := hd.1; cases h : isVarY nQ nR nP l.var <;> simp_all
            dsimp only [reorderSplitCNFVar, varP, varQ, varR] at heq
            split_ifs at heq with h1 h2
            · have hv := congrArg Fin.val heq
              dsimp only at hv
              omega
            · dsimp only [isVarY] at hny
              have hle : nQ ≤ l.var.val := by omega
              simp [hle, h2] at hny
            · have hv := congrArg Fin.val heq
              dsimp only at hv
              have hlt := l.var.isLt
              omega
          have hm1 : m₁ (varR nP nQ nR k) = 0 := by
            dsimp only [litPoly] at hm₁
            split_ifs at hm₁
            · rw [sub_eq_add_neg] at hm₁
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm₁) with h1 | hX
              · rw [mem_support_one_eq_zero h1]; simp
              · have hsupp : (-MvPolynomial.X (reorderSplitCNFVar nP nQ nR l.var) :
                    MvPolynomial (Fin (nP + nQ + nR)) R).support =
                    (MvPolynomial.X (reorderSplitCNFVar nP nQ nR l.var) :
                    MvPolynomial (Fin (nP + nQ + nR)) R).support := by
                  ext u; simp [MvPolynomial.mem_support_iff]
                rw [hsupp] at hX
                rw [mem_support_X_eq_single hX, Finsupp.single_eq_of_ne hv_ne.symm]
            · rw [mem_support_X_eq_single hm₁, Finsupp.single_eq_of_ne hv_ne.symm]
          omega
    exact hsub c hcA
  onlyPR := by
    intro e he
    rcases List.mem_map.mp he with ⟨c, hc, rfl⟩
    have hcB : isBClause nQ nR nP c = true := S.onlyYZ c hc
    have hsub : ∀ (d : Clause (nQ + nR + nP)), isBClause nQ nR nP d = true →
        UsesOnlyPR (R := R) (nP := nP) (nQ := nQ) (nR := nR)
          (clausePoly R (d.map fun l => ⟨reorderSplitCNFVar nP nQ nR l.var, l.sign⟩)) := by
      intro d
      induction d with
      | nil =>
          intro _ m hm j
          have hm0 : m = 0 := mem_support_one_eq_zero (by simpa [clausePoly] using hm)
          subst hm0; simp
      | cons l ls ih =>
          intro hd m hm j
          simp only [isBClause, List.all_cons, Bool.and_eq_true] at hd
          simp only [clausePoly, List.map_cons, List.prod_cons] at hm
          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          simp only [Finsupp.coe_add, Pi.add_apply]
          have hm2 : m₂ (varQ nP nQ nR j) = 0 := ih hd.2 m₂ hm₂ j
          have hv_ne : reorderSplitCNFVar nP nQ nR l.var ≠ varQ nP nQ nR j := by
            intro heq
            have hnx : isVarX nQ nR nP l.var = false := by
              have := hd.1; cases h : isVarX nQ nR nP l.var <;> simp_all
            dsimp only [reorderSplitCNFVar, varP, varQ, varR] at heq
            split_ifs at heq with h1 h2
            · simp [isVarX, h1] at hnx
            · have hv := congrArg Fin.val heq
              dsimp only at hv
              have hjlt := j.isLt
              omega
            · have hv := congrArg Fin.val heq
              dsimp only at hv
              have hlt := l.var.isLt
              omega
          have hm1 : m₁ (varQ nP nQ nR j) = 0 := by
            dsimp only [litPoly] at hm₁
            split_ifs at hm₁
            · rw [sub_eq_add_neg] at hm₁
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm₁) with h1 | hX
              · rw [mem_support_one_eq_zero h1]; simp
              · have hsupp : (-MvPolynomial.X (reorderSplitCNFVar nP nQ nR l.var) :
                    MvPolynomial (Fin (nP + nQ + nR)) R).support =
                    (MvPolynomial.X (reorderSplitCNFVar nP nQ nR l.var) :
                    MvPolynomial (Fin (nP + nQ + nR)) R).support := by
                  ext u; simp [MvPolynomial.mem_support_iff]
                rw [hsupp] at hX
                rw [mem_support_X_eq_single hX, Finsupp.single_eq_of_ne hv_ne.symm]
            · rw [mem_support_X_eq_single hm₁, Finsupp.single_eq_of_ne hv_ne.symm]
          omega
    exact hsub c hcB

/-! ## Section 2: Monomial Projections & `AlgNSRefutation` Split Decomposition -/

/-- Project a `(p, q, r)` exponent vector onto its `p`-block (`Fin nP →₀ Nat`). -/
noncomputable def projP {nP nQ nR : Nat} (m : Fin (nP + nQ + nR) →₀ Nat) : Fin nP →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i => m (varP nP nQ nR i)

/-- Project a `(p, q, r)` exponent vector onto its `q`-block (`Fin nQ →₀ Nat`). -/
noncomputable def projQ {nP nQ nR : Nat} (m : Fin (nP + nQ + nR) →₀ Nat) : Fin nQ →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun j => m (varQ nP nQ nR j)

/-- Project a `(p, q, r)` exponent vector onto its `r`-block (`Fin nR →₀ Nat`). -/
noncomputable def projR {nP nQ nR : Nat} (m : Fin (nP + nQ + nR) →₀ Nat) : Fin nR →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun k => m (varR nP nQ nR k)

/-- Combine `p`-exponents `γ`, `q`-exponents `α`, and `r`-exponents `β` into a single exponent
vector on `Fin (nP + nQ + nR)`. -/
noncomputable def combinePQR {nP nQ nR : Nat}
    (γ : Fin nP →₀ Nat) (α : Fin nQ →₀ Nat) (β : Fin nR →₀ Nat) :
    Fin (nP + nQ + nR) →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if hP : v.val < nP then γ ⟨v.val, hP⟩
    else if hQ : v.val < nP + nQ then α ⟨v.val - nP, by omega⟩
    else β ⟨v.val - (nP + nQ), by omega⟩

/-- Combining the three projections recovers `m` identically. -/
theorem combinePQR_proj {nP nQ nR : Nat} (m : Fin (nP + nQ + nR) →₀ Nat) :
    combinePQR (projP m) (projQ m) (projR m) = m := by
  ext v
  simp only [combinePQR, projP, projQ, projR, Finsupp.equivFunOnFinite_symm_apply_apply]
  by_cases hP : v.val < nP
  · simp [hP, varP]
  · by_cases hQ : v.val < nP + nQ
    · simp only [hP, ↓reduceDIte, hQ, varQ]
      congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [hP, ↓reduceDIte, hQ, varR]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- Evaluate a monomial exponent vector `γ : Fin n →₀ Nat` at a Boolean assignment `x`. -/
noncomputable def evalMonoBool (R : Type) [CommRing R] {n : Nat}
    (x : Assignment n) (γ : Fin n →₀ Nat) : R :=
  ∏ i : Fin n, (boolVal R (x i)) ^ (γ i)

/-- Evaluation of `0` monomial is `1`. -/
@[simp] theorem evalMonoBool_zero (R : Type) [CommRing R] {n : Nat} (x : Assignment n) :
    evalMonoBool R x 0 = 1 := by
  simp [evalMonoBool]

/-- `evalMonoBool` is multiplicative on monomial addition. -/
theorem evalMonoBool_add (R : Type) [CommRing R] {n : Nat}
    (x : Assignment n) (γ₁ γ₂ : Fin n →₀ Nat) :
    evalMonoBool R x (γ₁ + γ₂) = evalMonoBool R x γ₁ * evalMonoBool R x γ₂ := by
  simp only [evalMonoBool, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- `evalMonoBool` matches the support product of `boolAssign` powers. -/
theorem evalMonoBool_eq_prod_support (R : Type) [CommRing R] {n : Nat}
    (x : Assignment n) (γ : Fin n →₀ Nat) :
    evalMonoBool R x γ = ∏ i ∈ γ.support, boolAssign R x i ^ γ i := by
  dsimp only [evalMonoBool]
  rw [← Finset.prod_subset (Finset.subset_univ γ.support)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [boolAssign, boolVal]
  · intro i _ hni
    have h0 : γ i = 0 := Finsupp.notMem_support_iff.mp hni
    simp [h0]

/-- Evaluating `MvPolynomial.monomial m c` under `evalPartialPQ p q` yields
`C (c * evalMonoBool p (projP m) * evalMonoBool q (projQ m)) * monomial (projR m) 1`. -/
theorem evalPartialPQ_monomial {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (m : Fin (nP + nQ + nR) →₀ Nat) (c : R) :
    evalPartialPQ p q (MvPolynomial.monomial m c) =
      MvPolynomial.C (c * evalMonoBool R p (projP m) * evalMonoBool R q (projQ m)) *
        MvPolynomial.monomial (projR m) (1 : R) := by
  dsimp only [evalPartialPQ]
  rw [MvPolynomial.aeval_monomial]
  have hprod : (m.prod fun v e =>
      (if hP : v.val < nP then MvPolynomial.C (boolVal R (p ⟨v.val, hP⟩))
       else if hQ : v.val < nP + nQ then MvPolynomial.C (boolVal R (q ⟨v.val - nP, by omega⟩))
       else MvPolynomial.X ⟨v.val - (nP + nQ), by omega⟩) ^ e) =
      MvPolynomial.C (evalMonoBool R p (projP m) * evalMonoBool R q (projQ m)) *
        MvPolynomial.monomial (projR m) (1 : R) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    have hP : (∏ i : Fin nP,
        (if hP' : (Fin.castAdd nR (Fin.castAdd nQ i)).val < nP then
          MvPolynomial.C (boolVal R (p ⟨_, hP'⟩))
         else if hQ' : (Fin.castAdd nR (Fin.castAdd nQ i)).val < nP + nQ then
          MvPolynomial.C (boolVal R (q ⟨(Fin.castAdd nR (Fin.castAdd nQ i)).val - nP, by omega⟩))
         else MvPolynomial.X (⟨(Fin.castAdd nR (Fin.castAdd nQ i)).val - (nP + nQ), by omega⟩ :
            Fin nR)) ^ m (Fin.castAdd nR (Fin.castAdd nQ i))) =
        MvPolynomial.C (evalMonoBool R p (projP m)) := by
      rw [evalMonoBool, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta, projP,
        Finsupp.equivFunOnFinite_symm_apply_apply, map_pow]
      have hidx : Fin.castAdd nR (Fin.castAdd nQ i) = varP nP nQ nR i := Fin.ext rfl
      rw [hidx]
    have hQ : (∏ j : Fin nQ,
        (if hP' : (Fin.castAdd nR (Fin.natAdd nP j)).val < nP then
          MvPolynomial.C (boolVal R (p ⟨_, hP'⟩))
         else if hQ' : (Fin.castAdd nR (Fin.natAdd nP j)).val < nP + nQ then
          MvPolynomial.C (boolVal R (q ⟨(Fin.castAdd nR (Fin.natAdd nP j)).val - nP, by omega⟩))
         else MvPolynomial.X (⟨(Fin.castAdd nR (Fin.natAdd nP j)).val - (nP + nQ), by omega⟩ :
            Fin nR)) ^ m (Fin.castAdd nR (Fin.natAdd nP j))) =
        MvPolynomial.C (evalMonoBool R q (projQ m)) := by
      rw [evalMonoBool, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : ¬ (nP + j.val < nP) := by omega
      have h2 : nP + j.val < nP + nQ := by omega
      simp only [Fin.val_castAdd, Fin.val_natAdd, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left,
        Fin.eta, projQ, Finsupp.equivFunOnFinite_symm_apply_apply, map_pow]
      have hidx : Fin.castAdd nR (Fin.natAdd nP j) = varQ nP nQ nR j := Fin.ext rfl
      rw [hidx]
    have hR : (∏ k : Fin nR,
        (if hP' : (Fin.natAdd (nP + nQ) k).val < nP then
          MvPolynomial.C (boolVal R (p ⟨_, hP'⟩))
         else if hQ' : (Fin.natAdd (nP + nQ) k).val < nP + nQ then
          MvPolynomial.C (boolVal R (q ⟨(Fin.natAdd (nP + nQ) k).val - nP, by omega⟩))
         else MvPolynomial.X (⟨(Fin.natAdd (nP + nQ) k).val - (nP + nQ), by omega⟩ : Fin nR)) ^
          m (Fin.natAdd (nP + nQ) k)) =
        MvPolynomial.monomial (projR m) (1 : R) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have h1 : ¬ (nP + nQ + k.val < nP) := by omega
      have h2 : ¬ (nP + nQ + k.val < nP + nQ) := by omega
      simp only [Fin.val_natAdd, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, projR,
        Finsupp.equivFunOnFinite_symm_apply_apply]
      have hidx : Fin.natAdd (nP + nQ) k = varR nP nQ nR k := Fin.ext rfl
      rw [hidx]
    rw [hP, hQ, hR, map_mul]
  rw [hprod]
  simp only [MvPolynomial.algebraMap_eq, map_mul, mul_assoc]

/-- Evaluating `MvPolynomial.monomial m c` under `evalPartialPR p r` yields
`C (c * evalMonoBool p (projP m) * evalMonoBool r (projR m)) * monomial (projQ m) 1`. -/
theorem evalPartialPR_monomial {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (r : Assignment nR) (m : Fin (nP + nQ + nR) →₀ Nat) (c : R) :
    evalPartialPR p r (MvPolynomial.monomial m c) =
      MvPolynomial.C (c * evalMonoBool R p (projP m) * evalMonoBool R r (projR m)) *
        MvPolynomial.monomial (projQ m) (1 : R) := by
  dsimp only [evalPartialPR]
  rw [MvPolynomial.aeval_monomial]
  have hprod : (m.prod fun v e =>
      (if hP : v.val < nP then MvPolynomial.C (boolVal R (p ⟨v.val, hP⟩))
       else if hQ : v.val < nP + nQ then MvPolynomial.X ⟨v.val - nP, by omega⟩
       else MvPolynomial.C (boolVal R (r ⟨v.val - (nP + nQ), by omega⟩))) ^ e) =
      MvPolynomial.C (evalMonoBool R p (projP m) * evalMonoBool R r (projR m)) *
        MvPolynomial.monomial (projQ m) (1 : R) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    have hP : (∏ i : Fin nP,
        (if hP' : (Fin.castAdd nR (Fin.castAdd nQ i)).val < nP then
          MvPolynomial.C (boolVal R (p ⟨_, hP'⟩))
         else if hQ' : (Fin.castAdd nR (Fin.castAdd nQ i)).val < nP + nQ then
          MvPolynomial.X (⟨(Fin.castAdd nR (Fin.castAdd nQ i)).val - nP, by omega⟩ : Fin nQ)
         else MvPolynomial.C (boolVal R (r ⟨(Fin.castAdd nR (Fin.castAdd nQ i)).val - (nP + nQ),
            by omega⟩))) ^ m (Fin.castAdd nR (Fin.castAdd nQ i))) =
        MvPolynomial.C (evalMonoBool R p (projP m)) := by
      rw [evalMonoBool, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta, projP,
        Finsupp.equivFunOnFinite_symm_apply_apply, map_pow]
      have hidx : Fin.castAdd nR (Fin.castAdd nQ i) = varP nP nQ nR i := Fin.ext rfl
      rw [hidx]
    have hQ : (∏ j : Fin nQ,
        (if hP' : (Fin.castAdd nR (Fin.natAdd nP j)).val < nP then
          MvPolynomial.C (boolVal R (p ⟨_, hP'⟩))
         else if hQ' : (Fin.castAdd nR (Fin.natAdd nP j)).val < nP + nQ then
          MvPolynomial.X (⟨(Fin.castAdd nR (Fin.natAdd nP j)).val - nP, by omega⟩ : Fin nQ)
         else MvPolynomial.C (boolVal R (r ⟨(Fin.castAdd nR (Fin.natAdd nP j)).val - (nP + nQ),
            by omega⟩))) ^ m (Fin.castAdd nR (Fin.natAdd nP j))) =
        MvPolynomial.monomial (projQ m) (1 : R) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : ¬ (nP + j.val < nP) := by omega
      have h2 : nP + j.val < nP + nQ := by omega
      simp only [Fin.val_castAdd, Fin.val_natAdd, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left,
        Fin.eta, projQ, Finsupp.equivFunOnFinite_symm_apply_apply]
      have hidx : Fin.castAdd nR (Fin.natAdd nP j) = varQ nP nQ nR j := Fin.ext rfl
      rw [hidx]
    have hR : (∏ k : Fin nR,
        (if hP' : (Fin.natAdd (nP + nQ) k).val < nP then
          MvPolynomial.C (boolVal R (p ⟨_, hP'⟩))
         else if hQ' : (Fin.natAdd (nP + nQ) k).val < nP + nQ then
          MvPolynomial.X (⟨(Fin.natAdd (nP + nQ) k).val - nP, by omega⟩ : Fin nQ)
         else MvPolynomial.C (boolVal R (r ⟨(Fin.natAdd (nP + nQ) k).val - (nP + nQ),
            by omega⟩))) ^ m (Fin.natAdd (nP + nQ) k)) =
        MvPolynomial.C (evalMonoBool R r (projR m)) := by
      rw [evalMonoBool, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      have h1 : ¬ (nP + nQ + k.val < nP) := by omega
      have h2 : ¬ (nP + nQ + k.val < nP + nQ) := by omega
      simp only [Fin.val_natAdd, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, projR,
        Finsupp.equivFunOnFinite_symm_apply_apply, map_pow]
      have hidx : Fin.natAdd (nP + nQ) k = varR nP nQ nR k := Fin.ext rfl
      rw [hidx]
    rw [hP, hQ, hR, map_mul]
    ring
  rw [hprod]
  simp only [MvPolynomial.algebraMap_eq, map_mul, mul_assoc]

/-- The `A`-part of an `AlgNSRefutation R S.toAxioms`: sum of `A`-axiom multiples and `q`-Boolean
axiom multiples. -/
noncomputable def nsPartA {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) :
    MvPolynomial (Fin (nP + nQ + nR)) R :=
  (∑ j : Fin S.axiomsA.length,
    (π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
      S.axiomsA[j.val]) +
  (∑ j : Fin nQ,
    π.boolPolys (varQ nP nQ nR j) *
      (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j)))

/-- The `B`-part of an `AlgNSRefutation R S.toAxioms`: sum of `B`-axiom multiples and `r`-Boolean
axiom multiples. -/
noncomputable def nsPartB {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) :
    MvPolynomial (Fin (nP + nQ + nR)) R :=
  (∑ k : Fin S.axiomsB.length,
    (π.axPolys[S.axiomsA.length + k.val]'(by
      rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
      S.axiomsB[k.val]) +
  (∑ k : Fin nR,
    π.boolPolys (varR nP nQ nR k) *
      (MvPolynomial.X (varR nP nQ nR k) ^ 2 - MvPolynomial.X (varR nP nQ nR k)))

/-- The shared `p`-Boolean part of an `AlgNSRefutation R S.toAxioms`. -/
noncomputable def nsPartP {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) :
    MvPolynomial (Fin (nP + nQ + nR)) R :=
  ∑ i : Fin nP,
    π.boolPolys (varP nP nQ nR i) *
      (MvPolynomial.X (varP nP nQ nR i) ^ 2 - MvPolynomial.X (varP nP nQ nR i))

private theorem split_toAxioms_sum {R α : Type} [CommRing R] [AddCommMonoid α] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms)
    (g : MvPolynomial (Fin (nP + nQ + nR)) R → MvPolynomial (Fin (nP + nQ + nR)) R → α) :
    (∑ j : Fin S.toAxioms.length,
      g (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) S.toAxioms[j.val]) =
    (∑ j : Fin S.axiomsA.length,
      g (π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega))
        S.axiomsA[j.val]) +
    (∑ k : Fin S.axiomsB.length,
      g (π.axPolys[S.axiomsA.length + k.val]'(by
          rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega))
        S.axiomsB[k.val]) := by
  have hlen : S.toAxioms.length = S.axiomsA.length + S.axiomsB.length := List.length_append
  let eAx : Fin (S.axiomsA.length + S.axiomsB.length) ≃ Fin S.toAxioms.length := finCongr hlen.symm
  rw [← Equiv.sum_comp eAx, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : π.axPolys[(eAx (Fin.castAdd S.axiomsB.length j)).val]'(by
        rw [π.axLen]; exact (eAx _).isLt) =
        π.axPolys[j.val]'(by
          rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega) := rfl
    have h2 : S.toAxioms[(eAx (Fin.castAdd S.axiomsB.length j)).val]'(eAx _).isLt =
        S.axiomsA[j.val]'j.isLt := by
      exact List.getElem_append_left (bs := S.axiomsB) j.isLt
    rw [h1, h2]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hge : S.axiomsA.length ≤ S.axiomsA.length + k.val := Nat.le_add_right _ _
    have h1 : π.axPolys[(eAx (Fin.natAdd S.axiomsA.length k)).val]'(by
        rw [π.axLen]; exact (eAx _).isLt) =
        π.axPolys[S.axiomsA.length + k.val]'(by
          rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega) := rfl
    have h2 : S.toAxioms[(eAx (Fin.natAdd S.axiomsA.length k)).val]'(eAx _).isLt =
        S.axiomsB[k.val]'k.isLt := by
      let ab := S.axiomsA ++ S.axiomsB
      change ab[S.axiomsA.length + k.val]'(by rw [List.length_append]; omega) = S.axiomsB[k.val]'k.isLt
      dsimp only [ab]
      rw [List.getElem_append_right hge]
      have hsub : S.axiomsA.length + k.val - S.axiomsA.length = k.val :=
        Nat.add_sub_cancel_left S.axiomsA.length k.val
      simp only [hsub]
    rw [h1, h2]

/-- Exact decomposition `nsPartA + nsPartB + nsPartP = 1`. -/
theorem nsPartA_add_nsPartB_add_nsPartP {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) :
    nsPartA S π + nsPartB S π + nsPartP S π = 1 := by
  have h1 := π.sum_eq_one
  have hAx := split_toAxioms_sum S π (fun a b => a * b)
  have hBool : (∑ v : Fin (nP + nQ + nR),
      π.boolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) =
      (∑ i : Fin nP, π.boolPolys (varP nP nQ nR i) *
        (MvPolynomial.X (varP nP nQ nR i) ^ 2 - MvPolynomial.X (varP nP nQ nR i))) +
      (∑ j : Fin nQ, π.boolPolys (varQ nP nQ nR j) *
        (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j))) +
      (∑ k : Fin nR, π.boolPolys (varR nP nQ nR k) *
        (MvPolynomial.X (varR nP nQ nR k) ^ 2 - MvPolynomial.X (varR nP nQ nR k))) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    rfl
  rw [hAx, hBool] at h1
  dsimp only [nsPartA, nsPartB, nsPartP]
  rw [← h1]
  ring

/-- `nsPartP S π` vanishes identically under `evalPartialPQ p q` and `evalPartialPR p r`. -/
theorem evalPartialPQ_nsPartP {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms)
    (p : Assignment nP) (q : Assignment nQ) :
    evalPartialPQ p q (nsPartP S π) = 0 := by
  dsimp only [nsPartP]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, map_sub, map_pow]
  simp only [evalPartialPQ, MvPolynomial.aeval_X, varP, i.isLt, ↓reduceDIte, Fin.eta]
  cases p i <;> simp [boolVal]

/-- `nsPartP S π` vanishes identically under `evalPartialPR p r`. -/
theorem evalPartialPR_nsPartP {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms)
    (p : Assignment nP) (r : Assignment nR) :
    evalPartialPR p r (nsPartP S π) = 0 := by
  dsimp only [nsPartP]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, map_sub, map_pow]
  simp only [evalPartialPR, MvPolynomial.aeval_X, varP, i.isLt, ↓reduceDIte, Fin.eta]
  cases p i <;> simp [boolVal]

/-- If `q` satisfies `S.axiomsA` at `p`, then `evalPartialPQ p q (nsPartA S π) = 0` and
`evalPartialPQ p q (nsPartB S π) = 1`. -/
theorem evalPartialPQ_of_satA {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms)
    (p : Assignment nP) (q : Assignment nQ)
    (hq : ∀ f ∈ S.axiomsA,
      MvPolynomial.eval (boolAssign R (splitAssignPQR p q (fun _ => false))) f = 0) :
    evalPartialPQ p q (nsPartA S π) = 0 ∧ evalPartialPQ p q (nsPartB S π) = 1 := by
  have hA : evalPartialPQ p q (nsPartA S π) = 0 := by
    dsimp only [nsPartA]
    rw [map_add, map_sum, map_sum]
    have h1 : (∑ j : Fin S.axiomsA.length,
        evalPartialPQ p q
          ((π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
            S.axiomsA[j.val])) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_mul, evalPartialPQ_usesOnlyPQ p q (S.onlyPQ _ (List.getElem_mem j.isLt)),
        hq _ (List.getElem_mem j.isLt), map_zero, mul_zero]
    have h2 : (∑ j : Fin nQ,
        evalPartialPQ p q (π.boolPolys (varQ nP nQ nR j) *
          (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_mul, map_sub, map_pow]
      have h1' : ¬ (nP + j.val < nP) := by omega
      have h2' : nP + j.val < nP + nQ := by omega
      simp only [evalPartialPQ, MvPolynomial.aeval_X, varQ, h1', ↓reduceDIte, h2',
        Nat.add_sub_cancel_left, Fin.eta]
      cases q j <;> simp [boolVal]
    rw [h1, h2, add_zero]
  have hsum := congrArg (evalPartialPQ p q) (nsPartA_add_nsPartB_add_nsPartP S π)
  rw [map_add, map_add, map_one, hA, evalPartialPQ_nsPartP, zero_add, add_zero] at hsum
  exact ⟨hA, hsum⟩

/-- If `r` satisfies `S.axiomsB` at `p`, then `evalPartialPR p r (nsPartB S π) = 0` and
`evalPartialPR p r (nsPartA S π) = 1`. -/
theorem evalPartialPR_of_satB {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms)
    (p : Assignment nP) (r : Assignment nR)
    (hr : ∀ e ∈ S.axiomsB,
      MvPolynomial.eval (boolAssign R (splitAssignPQR p (fun _ => false) r)) e = 0) :
    evalPartialPR p r (nsPartB S π) = 0 ∧ evalPartialPR p r (nsPartA S π) = 1 := by
  have hB : evalPartialPR p r (nsPartB S π) = 0 := by
    dsimp only [nsPartB]
    rw [map_add, map_sum, map_sum]
    have h1 : (∑ k : Fin S.axiomsB.length,
        evalPartialPR p r
          ((π.axPolys[S.axiomsA.length + k.val]'(by
            rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
            S.axiomsB[k.val])) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, evalPartialPR_usesOnlyPR p r (S.onlyPR _ (List.getElem_mem k.isLt)),
        hr _ (List.getElem_mem k.isLt), map_zero, mul_zero]
    have h2 : (∑ k : Fin nR,
        evalPartialPR p r (π.boolPolys (varR nP nQ nR k) *
          (MvPolynomial.X (varR nP nQ nR k) ^ 2 - MvPolynomial.X (varR nP nQ nR k)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, map_sub, map_pow]
      have h1' : ¬ (nP + nQ + k.val < nP) := by omega
      have h2' : ¬ (nP + nQ + k.val < nP + nQ) := by omega
      simp only [evalPartialPR, MvPolynomial.aeval_X, varR, h1', h2', ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
      cases r k <;> simp [boolVal]
    rw [h1, h2, add_zero]
  have hsum := congrArg (evalPartialPR p r) (nsPartA_add_nsPartB_add_nsPartP S π)
  rw [map_add, map_add, map_one, hB, evalPartialPR_nsPartP, add_zero, add_zero] at hsum
  exact ⟨hB, hsum⟩

/-- Monomial size of `nsPartA S π` is bounded by `π.size`. -/
theorem polySize_nsPartA_le {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) :
    polySize (nsPartA S π) ≤ π.size := by
  dsimp only [nsPartA, AlgNSRefutation.size]
  have h1 : polySize (∑ j : Fin S.axiomsA.length,
      (π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
        S.axiomsA[j.val]) ≤
      ∑ j : Fin S.toAxioms.length,
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize S.toAxioms[j.val] := by
    rw [split_toAxioms_sum S π (fun a b => polySize a * polySize b)]
    refine le_trans (polySize_sum_le _ _) (le_trans ?_ (Nat.le_add_right _ _))
    exact Finset.sum_le_sum fun j _ => polySize_mul_le _ _
  have h2 : polySize (∑ j : Fin nQ,
      π.boolPolys (varQ nP nQ nR j) *
        (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j))) ≤
      ∑ i : Fin (nP + nQ + nR), polySize (π.boolPolys i) * 2 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    refine le_trans (polySize_sum_le _ _) ?_
    have hsub : (∑ j : Fin nQ,
        polySize (π.boolPolys (varQ nP nQ nR j) *
          (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j)))) ≤
        ∑ j : Fin nQ, polySize (π.boolPolys (Fin.castAdd nR (Fin.natAdd nP j))) * 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hbool2 : polySize (MvPolynomial.X (varQ nP nQ nR j) ^ 2 -
          MvPolynomial.X (varQ nP nQ nR j) : MvPolynomial (Fin (nP + nQ + nR)) R) ≤ 2 := by
        rw [sub_eq_add_neg]
        refine le_trans (polySize_add_le _ _) ?_
        have hsq : polySize (MvPolynomial.X (varQ nP nQ nR j) ^ 2 :
            MvPolynomial (Fin (nP + nQ + nR)) R) ≤ 1 := by
          rw [sq]
          exact le_trans (polySize_mul_le _ _) (by
            have := polySize_X_le (R := R) (varQ nP nQ nR j); nlinarith)
        have hneg : polySize (-MvPolynomial.X (varQ nP nQ nR j) :
            MvPolynomial (Fin (nP + nQ + nR)) R) ≤ 1 := by
          rw [polySize_neg]; exact polySize_X_le _
        omega
      exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul_left _ hbool2)
    omega
  have hadd := polySize_add_le
    (∑ j : Fin S.axiomsA.length,
      (π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
        S.axiomsA[j.val])
    (∑ j : Fin nQ,
      π.boolPolys (varQ nP nQ nR j) *
        (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j)))
  omega

/-- Degree of `nsPartA S π` is bounded by `π.deg`. -/
theorem polyDeg_nsPartA_le {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (π : AlgNSRefutation R S.toAxioms) :
    polyDeg (nsPartA S π) ≤ π.deg := by
  dsimp only [nsPartA, AlgNSRefutation.deg]
  have h1 : polyDeg (∑ j : Fin S.axiomsA.length,
      (π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)) *
        S.axiomsA[j.val]) ≤
      (Finset.univ : Finset (Fin S.toAxioms.length)).sup fun j =>
        let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
        if p = 0 ∨ S.toAxioms[j.val] = 0 then 0 else polyDeg p + polyDeg S.toAxioms[j.val] := by
    refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    let j' : Fin S.toAxioms.length := ⟨j.val, by
      rw [SplitPolySystem.toAxioms, List.length_append]; omega⟩
    have hj_eq : S.toAxioms[j'.val] = S.axiomsA[j.val] := by
      simp [j', SplitPolySystem.toAxioms, List.getElem_append_left j.isLt]
    refine le_trans ?_ (Finset.le_sup (f := fun k : Fin S.toAxioms.length =>
      let p := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
      if p = 0 ∨ S.toAxioms[k.val] = 0 then 0 else polyDeg p + polyDeg S.toAxioms[k.val])
      (Finset.mem_univ j'))
    dsimp only [j'] at hj_eq ⊢
    rw [hj_eq]
    by_cases hp : π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega) = 0
    · simp [hp, polyDeg]
    · by_cases hf : S.axiomsA[j.val] = 0
      · simp [hf, polyDeg]
      · simp only [hp, hf, or_self, ↓reduceIte]
        exact MvPolynomial.totalDegree_mul _ _
  have h2 : polyDeg (∑ j : Fin nQ,
      π.boolPolys (varQ nP nQ nR j) *
        (MvPolynomial.X (varQ nP nQ nR j) ^ 2 - MvPolynomial.X (varQ nP nQ nR j))) ≤
      (Finset.univ : Finset (Fin (nP + nQ + nR))).sup fun i =>
        if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2 := by
    refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    let v := varQ nP nQ nR j
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin (nP + nQ + nR) =>
      if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2) (Finset.mem_univ v))
    by_cases hp : π.boolPolys v = 0
    · simp [v, hp, polyDeg]
    · simp only [v, hp, ↓reduceIte]
      have hbx : polyDeg (MvPolynomial.X v ^ 2 - MvPolynomial.X v :
          MvPolynomial (Fin (nP + nQ + nR)) R) ≤ 2 := by
        dsimp only [polyDeg]
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          have := polyDeg_X_le (R := R) v; dsimp only [polyDeg] at this; omega
        · rw [← polyDeg, polyDeg_neg]
          have := polyDeg_X_le (R := R) v; omega
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left hbx _)
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _)))

/-! ## Section 3: General `NS_F` Feasible Interpolation (`ns_feasible_interpolation_spanProgram`) -/

/-- Total `p`-degree of a `p`-exponent vector `γ : Fin nP →₀ Nat`. -/
noncomputable def monoDeg {n : Nat} (γ : Fin n →₀ Nat) : Nat :=
  γ.sum fun _ e => e

/-- Canonical smallest variable in the support of a nonzero exponent vector `γ`. -/
noncomputable def headVar {n : Nat} (γ : Fin n →₀ Nat) (h : γ ≠ 0) : Fin n :=
  γ.support.min' (Finsupp.support_nonempty_iff.mpr h)

/-- Peel one unit from `headVar γ h`. -/
noncomputable def peelMono {n : Nat} (γ : Fin n →₀ Nat) (h : γ ≠ 0) : Fin n →₀ Nat :=
  γ - Finsupp.single (headVar γ h) 1

/-- Peeling a nonzero monomial decreases `monoDeg` by exactly `1`. -/
theorem monoDeg_peelMono {n : Nat} (γ : Fin n →₀ Nat) (h : γ ≠ 0) :
    monoDeg (peelMono γ h) + 1 = monoDeg γ := by
  let i := headVar γ h
  have hi_mem : i ∈ γ.support := Finset.min'_mem _ _
  have hi_pos : 0 < γ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
  have hadd : peelMono γ h + Finsupp.single i 1 = γ := by
    ext v
    simp only [peelMono, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    dsimp only [i] at hi_pos ⊢
    by_cases hv : headVar γ h = v
    · subst hv; simp; omega
    · simp [hv]
  have hsum : ∀ (a b : Fin n →₀ Nat), monoDeg (a + b) = monoDeg a + monoDeg b := by
    intro a b
    dsimp only [monoDeg]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => rfl
  have h1 := hsum (peelMono γ h) (Finsupp.single i 1)
  rw [hadd] at h1
  have hsing : monoDeg (Finsupp.single i 1) = 1 := by
    simp [monoDeg]
  rw [hsing] at h1
  exact h1.symm

/-- `γ = peelMono γ h + single (headVar γ h) 1`. -/
theorem peelMono_add_single {n : Nat} (γ : Fin n →₀ Nat) (h : γ ≠ 0) :
    peelMono γ h + Finsupp.single (headVar γ h) 1 = γ := by
  have hi_mem : headVar γ h ∈ γ.support := Finset.min'_mem _ _
  have hi_pos : 0 < γ (headVar γ h) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
  ext v
  simp only [peelMono, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
    Finsupp.single_apply]
  by_cases hv : headVar γ h = v
  · subst hv; simp; omega
  · simp [hv]

/-- List of nonzero prefix pairs `(γ', α)` peeled from `(γ, α)` down to `(0, α)`. -/
noncomputable def peelPrefixes {nP nQ : Nat} (γ : Fin nP →₀ Nat) (α : Fin nQ →₀ Nat) :
    Finset ((Fin nP →₀ Nat) × (Fin nQ →₀ Nat)) :=
  if h : γ = 0 then ∅
  else
    have _ : monoDeg (peelMono γ h) < monoDeg γ := by
      have := monoDeg_peelMono γ h; omega
    insert (γ, α) (peelPrefixes (peelMono γ h) α)
termination_by monoDeg γ

/-- Cardinality of `peelPrefixes γ α` is at most `monoDeg γ`. -/
theorem card_peelPrefixes_le {nP nQ : Nat} (γ : Fin nP →₀ Nat) (α : Fin nQ →₀ Nat) :
    (peelPrefixes γ α).card ≤ monoDeg γ := by
  unfold peelPrefixes
  split_ifs with h
  · simp
  · dsimp only
    have hlt : monoDeg (peelMono γ h) < monoDeg γ := by
      have := monoDeg_peelMono γ h; omega
    have ih := card_peelPrefixes_le (peelMono γ h) α
    have h1 := Finset.card_insert_le (γ, α) (peelPrefixes (peelMono γ h) α)
    have h2 := monoDeg_peelMono γ h
    omega
termination_by monoDeg γ

/-- Every element of `peelPrefixes γ α` has nonzero `p`-component, and `peelPrefixes` is closed
under peeling (when `peelMono` is nonzero). -/
theorem peelPrefixes_props {nP nQ : Nat} (γ : Fin nP →₀ Nat) (α : Fin nQ →₀ Nat) :
    (∀ x ∈ peelPrefixes γ α, x.1 ≠ 0) ∧
    (γ ≠ 0 → (γ, α) ∈ peelPrefixes γ α) ∧
    (∀ x ∈ peelPrefixes γ α, ∀ (hx : x.1 ≠ 0),
      peelMono x.1 hx = 0 ∨ (peelMono x.1 hx, x.2) ∈ peelPrefixes γ α) ∧
    (∀ x ∈ peelPrefixes γ α, x.2 = α) := by
  unfold peelPrefixes
  split_ifs with h
  · simp [h]
  · dsimp only
    have hlt : monoDeg (peelMono γ h) < monoDeg γ := by
      have := monoDeg_peelMono γ h; omega
    have ih := peelPrefixes_props (peelMono γ h) α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h
      · exact ih.1 x hx'
    · intro _
      exact Finset.mem_insert_self _ _
    · intro x hx hxne
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · by_cases hp0 : peelMono γ h = 0
        · exact Or.inl hp0
        · exact Or.inr (Finset.mem_insert_of_mem (ih.2.1 hp0))
      · rcases ih.2.2.1 x hx' hxne with h0 | hmem
        · exact Or.inl h0
        · exact Or.inr (Finset.mem_insert_of_mem hmem)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rfl
      · exact ih.2.2.2 x hx'
termination_by monoDeg γ

/-- Total `p`-variable occurrence count `∑_{m ∈ P.support} monoDeg (projP m)` of a polynomial. -/
noncomputable def pVarOccurrences {R : Type} [CommRing R] {nP nQ nR : Nat}
    (P : MvPolynomial (Fin (nP + nQ + nR)) R) : Nat :=
  ∑ m ∈ P.support, monoDeg (projP m)

/-- `pVarOccurrences P ≤ polySize P * polyDeg P`. -/
theorem pVarOccurrences_le_size_mul_deg {R : Type} [CommRing R] {nP nQ nR : Nat}
    (P : MvPolynomial (Fin (nP + nQ + nR)) R) :
    pVarOccurrences P ≤ polySize P * polyDeg P := by
  dsimp only [pVarOccurrences, polySize, polyDeg, MvPolynomial.totalDegree]
  calc
    ∑ m ∈ P.support, monoDeg (projP m)
        ≤ ∑ _ ∈ P.support, P.support.sup (fun s => s.sum fun _ e => e) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have h1 : monoDeg (projP m) ≤ m.sum (fun _ e => e) := by
            dsimp only [monoDeg]
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Fin.sum_univ_add, Fin.sum_univ_add]
            have hle : (∑ i : Fin nP, (projP m) i) =
                ∑ i : Fin nP, m (Fin.castAdd nR (Fin.castAdd nQ i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [projP, Finsupp.equivFunOnFinite_symm_apply_apply]
              exact congrArg m (Fin.ext rfl)
            rw [hle]
            omega
          exact le_trans h1 (Finset.le_sup (f := fun s => s.sum fun _ e => e) hm)
    _ = P.support.card * P.support.sup (fun s => s.sum fun _ e => e) := by simp

/-- **Pudlák–Sgall (1997) General `NS_F` Feasible Interpolation Theorem
(`ns_feasible_interpolation_spanProgram`):**
Given ANY split polynomial system `S : SplitPolySystem F nP nQ nR` and ANY Nullstellensatz
refutation `π : AlgNSRefutation F S.toAxioms` over any `[Field F]`, there exists a general span
program `SP : SpanProgram F nP` separating `SatA S` from `SatB S` with exact size bound
`SP.size ≤ 2 * pVarOccurrences (nsPartA S π)` (and hence `SP.size ≤ 2 * π.size * π.deg`). -/
theorem ns_feasible_interpolation_spanProgram {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (π : AlgNSRefutation F S.toAxioms) :
    ∃ SP : SpanProgram F nP,
      SP.size ≤ 2 * pVarOccurrences (nsPartA S π) ∧
      SP.size ≤ 2 * π.size * π.deg ∧
      (∀ p : Assignment nP, S.SatA p → spAccepts SP p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ spAccepts SP p) := by
  classical
  let PA := nsPartA S π
  -- Nonzero `(p, q)` prefix nodes: every `(γ, α)` with `γ ≠ 0` peeled from `PA.support`.
  let nzNodes : Finset ((Fin nP →₀ Nat) × (Fin nQ →₀ Nat)) :=
    PA.support.biUnion fun m => peelPrefixes (projP m) (projQ m)
  -- Zero-`p` nodes: `(0, 0)` plus `(0, projQ m)` for all `m ∈ PA.support`.
  let zNodes : Finset ((Fin nP →₀ Nat) × (Fin nQ →₀ Nat)) :=
    insert ((0 : Fin nP →₀ Nat), (0 : Fin nQ →₀ Nat))
      (PA.support.image fun m => ((0 : Fin nP →₀ Nat), projQ m))
  -- Ambient `(p, q)` basis nodes `allNodes = nzNodes ∪ zNodes`.
  let allNodes : Finset ((Fin nP →₀ Nat) × (Fin nQ →₀ Nat)) := nzNodes ∪ zNodes
  -- `R`-monomials appearing in `PA`.
  let rMonos : Finset (Fin nR →₀ Nat) := PA.support.image projR
  -- Cardinality bound on `nzNodes`.
  have hcard_nz : nzNodes.card ≤ pVarOccurrences PA := by
    calc
      nzNodes.card ≤ ∑ m ∈ PA.support, (peelPrefixes (projP m) (projQ m)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ m ∈ PA.support, monoDeg (projP m) :=
        Finset.sum_le_sum fun m _ => card_peelPrefixes_le (projP m) (projQ m)
  -- Every node in `nzNodes` has nonzero `p`-part.
  have hnz_ne : ∀ x ∈ nzNodes, x.1 ≠ 0 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, _, hxm⟩
    exact (peelPrefixes_props (projP m) (projQ m)).1 x hxm
  -- Every node in `nzNodes` has its peeled predecessor in `allNodes`.
  have hpeel_mem : ∀ x (hx : x ∈ nzNodes),
      (peelMono x.1 (hnz_ne x hx), x.2) ∈ allNodes := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨m, hm, hxm⟩
    have hprops := peelPrefixes_props (projP m) (projQ m)
    rcases hprops.2.2.1 x hxm (hnz_ne x hx) with h0 | hmem
    · rw [h0, hprops.2.2.2 x hxm]
      exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
  -- Every `m ∈ PA.support` has `(projP m, projQ m) ∈ allNodes`.
  have hsupp_mem : ∀ m ∈ PA.support, (projP m, projQ m) ∈ allNodes := by
    intro m hm
    by_cases h0 : projP m = 0
    · rw [h0]
      exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm))
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨m, hm, (peelPrefixes_props (projP m) (projQ m)).2.1 h0⟩)
  have h00_mem : ((0 : Fin nP →₀ Nat), (0 : Fin nQ →₀ Nat)) ∈ allNodes :=
    Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  -- Enumerate `nzNodes`, `allNodes`, and `rMonos`.
  let eNz : Fin nzNodes.card ≃ nzNodes := (Fintype.equivFinOfCardEq (Fintype.card_coe nzNodes)).symm
  let eAll : Fin allNodes.card ≃ allNodes :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allNodes)).symm
  let eR : Fin rMonos.card ≃ rMonos := (Fintype.equivFinOfCardEq (Fintype.card_coe rMonos)).symm
  let unitVec (x : (Fin nP →₀ Nat) × (Fin nQ →₀ Nat)) : Fin allNodes.card → F :=
    fun col => if (eAll col).1 = x then 1 else 0
  -- Helper: `2 * nzNodes.card` literal rows:
  -- For `idx < nzNodes.card`: negative literal `¬p_{headVar}` with vector `unitVec x`.
  -- For `idx ≥ nzNodes.card`: positive literal `p_{headVar}` with vector `unitVec x - unitVec (peel x)`.
  let baseSP : SpanProgram F nP :=
    { rows := nzNodes.card + nzNodes.card
      cols := allNodes.card
      label := fun r =>
        if h : r.val < nzNodes.card then
          let x := eNz ⟨r.val, h⟩
          ⟨headVar x.1.1 (hnz_ne x.1 x.2), false⟩
        else
          let x := eNz ⟨r.val - nzNodes.card, by omega⟩
          ⟨headVar x.1.1 (hnz_ne x.1 x.2), true⟩
      mat := fun r col =>
        if h : r.val < nzNodes.card then
          unitVec (eNz ⟨r.val, h⟩).1 col
        else
          let x := eNz ⟨r.val - nzNodes.card, by omega⟩
          unitVec x.1 col - unitVec (peelMono x.1.1 (hnz_ne x.1 x.2), x.1.2) col
      target := unitVec (0, 0) }
  -- Always-active rows: for each `β ∈ rMonos`, the `(p, q)`-slice vector `A_β`.
  let alwaysRows : Fin rMonos.card → (Fin allNodes.card → F) := fun b col =>
    let x := (eAll col).1
    PA.coeff (combinePQR x.1 x.2 (eR b).1)
  -- Quotient out `alwaysRows` (gives interpolant accepting `SatB` and rejecting `SatA`), then
  -- take `spComplement` to obtain exact size `2 * nzNodes.card` accepting `SatA` and rejecting `SatB`.
  let S_B := spQuotientAlwaysActive baseSP alwaysRows
  let SP := spComplement S_B
  have hq := spQuotientAlwaysActive_spec baseSP alwaysRows
  have hc := spComplement_spec S_B
  have hsz_eq : SP.size = 2 * nzNodes.card := by
    rw [hc.1, hq.1]
    dsimp only [baseSP, SpanProgram.size]
    omega
  have hsz1 : SP.size ≤ 2 * pVarOccurrences PA := by rw [hsz_eq]; omega
  have hsz2 : SP.size ≤ 2 * π.size * π.deg := by
    calc
      SP.size ≤ 2 * pVarOccurrences PA := hsz1
      _ ≤ 2 * (polySize PA * polyDeg PA) := Nat.mul_le_mul_left 2 (pVarOccurrences_le_size_mul_deg PA)
      _ ≤ 2 * (π.size * π.deg) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (polySize_nsPartA_le S π) (polyDeg_nsPartA_le S π))
      _ = 2 * π.size * π.deg := (Nat.mul_assoc 2 π.size π.deg).symm
  -- First prove `S_B` accepts every `p` with `SatB S p`, and rejects every `p` with `SatA S p`.
  have hSB_acc : ∀ p : Assignment nP, S.SatB p → spAccepts S_B p := by
    rintro p ⟨r, hr⟩
    rw [hq.2.2 p]
    -- Helper: for any `x ∈ allNodes`, `unitVec x - evalMonoBool F p x.1 • unitVec (0, x.2)`
    -- lies in the span of active literal rows of `baseSP`.
    have hpeel_span : ∀ (d : Nat) (x : (Fin nP →₀ Nat) × (Fin nQ →₀ Nat)),
        x ∈ allNodes → monoDeg x.1 ≤ d →
        ∃ c : Fin baseSP.rows → F,
          (∀ i : Fin baseSP.rows, (baseSP.label i).eval p = false → c i = 0) ∧
          ∀ col : Fin allNodes.card,
            (∑ i : Fin baseSP.rows, c i * baseSP.mat i col) =
              unitVec x col - evalMonoBool F p x.1 * unitVec (0, x.2) col := by
      intro d
      induction d with
      | zero =>
          intro x _ hd
          have hx0 : x.1 = 0 := by
            ext i
            have hle : monoDeg x.1 = 0 := Nat.le_zero.mp hd
            dsimp only [monoDeg] at hle
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
            exact Finset.sum_eq_zero_iff.mp hle i (Finset.mem_univ i)
          refine ⟨fun _ => 0, fun _ _ => rfl, fun col => ?_⟩
          have hx_eq : x = (0, x.2) := Prod.ext hx0 rfl
          rw [hx0, evalMonoBool_zero, one_mul, ← hx_eq, sub_self]
          simp
      | succ d ih =>
          intro x hx hd
          by_cases hx0 : x.1 = 0
          · refine ⟨fun _ => 0, fun _ _ => rfl, fun col => ?_⟩
            have hx_eq : x = (0, x.2) := Prod.ext hx0 rfl
            rw [hx0, evalMonoBool_zero, one_mul, ← hx_eq, sub_self]
            simp
          · have hx_nz : x ∈ nzNodes := by
              rcases Finset.mem_union.mp hx with h1 | h2
              · exact h1
              · exfalso
                rcases Finset.mem_insert.mp h2 with h00 | himg
                · exact hx0 (congrArg Prod.fst h00)
                · rcases Finset.mem_image.mp himg with ⟨_, _, hEq⟩
                  exact hx0 (congrArg Prod.fst hEq).symm
            let idx : Fin nzNodes.card := eNz.symm ⟨x, hx_nz⟩
            have hidx_eq : (eNz idx).1 = x := congrArg Subtype.val (eNz.apply_symm_apply ⟨x, hx_nz⟩)
            let vHead : Fin nP := headVar x.1 hx0
            have hv_pos : 0 < x.1 vHead :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
            cases hpv : p vHead with
            | false =>
                -- `p vHead = false` → `evalMonoBool F p x.1 = 0`, and negative row `idx` is active!
                have hev0 : evalMonoBool F p x.1 = 0 := by
                  unfold evalMonoBool
                  refine Finset.prod_eq_zero (Finset.mem_univ vHead) ?_
                  simp [hpv, boolVal, zero_pow (Nat.ne_of_gt hv_pos)]
                let rIdx : Fin baseSP.rows := Fin.castAdd nzNodes.card idx
                refine ⟨fun i => if i = rIdx then 1 else 0, ?_, ?_⟩
                · intro i hf
                  by_cases hi : i = rIdx
                  · subst hi
                    exfalso
                    have hact : (baseSP.label rIdx).eval p = true := by
                      dsimp only [baseSP, rIdx]
                      simp only [Fin.val_castAdd, idx.isLt, ↓reduceDIte, Fin.eta]
                      have hvEq : headVar (eNz idx).1.1 (hnz_ne (eNz idx).1 (eNz idx).2) = vHead := by
                        simp only [vHead, hidx_eq]
                      rw [hvEq, Lit.eval, hpv]; rfl
                    rw [hact] at hf; cases hf
                  · simp [hi]
                · intro col
                  rw [hev0, zero_mul, sub_zero, Finset.sum_eq_single rIdx]
                  · dsimp only [baseSP, rIdx]
                    simp [Fin.val_castAdd, idx.isLt, hidx_eq]
                  · intro i _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ rIdx) h
            | true =>
                -- `p vHead = true` → positive row `nzNodes.card + idx` is active, combine with IH!
                let x' : (Fin nP →₀ Nat) × (Fin nQ →₀ Nat) := (peelMono x.1 hx0, x.2)
                have hx'_mem : x' ∈ allNodes := hpeel_mem x hx_nz
                have hx'_deg : monoDeg x'.1 ≤ d := by
                  have := monoDeg_peelMono x.1 hx0; dsimp only [x']; omega
                obtain ⟨c', hc'_supp, hc'_span⟩ := ih x' hx'_mem hx'_deg
                have hev_eq : evalMonoBool F p x.1 = evalMonoBool F p x'.1 := by
                  have hadd := peelMono_add_single x.1 hx0
                  rw [← hadd, evalMonoBool_add]
                  have hsing : evalMonoBool F p (Finsupp.single vHead 1) = 1 := by
                    unfold evalMonoBool
                    refine Finset.prod_eq_one fun j _ => ?_
                    by_cases hj : vHead = j
                    · subst hj; simp [hpv, boolVal]
                    · simp [Finsupp.single_eq_of_ne (Ne.symm hj)]
                  rw [hsing, mul_one]
                let rIdx : Fin baseSP.rows := Fin.natAdd nzNodes.card idx
                refine ⟨fun i => c' i + (if i = rIdx then 1 else 0), ?_, ?_⟩
                · intro i hf
                  have h1 := hc'_supp i hf
                  by_cases hi : i = rIdx
                  · subst hi
                    exfalso
                    have hact : (baseSP.label rIdx).eval p = true := by
                      dsimp only [baseSP, rIdx]
                      have hnot : ¬ (nzNodes.card + idx.val < nzNodes.card) := by omega
                      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
                      have hvEq : headVar (eNz idx).1.1 (hnz_ne (eNz idx).1 (eNz idx).2) = vHead := by
                        simp only [vHead, hidx_eq]
                      rw [hvEq, Lit.eval, hpv]; rfl
                    rw [hact] at hf; cases hf
                  · simp [h1, hi]
                · intro col
                  simp_rw [add_mul, Finset.sum_add_distrib]
                  rw [hc'_span col, Finset.sum_eq_single rIdx]
                  · have hmat : baseSP.mat rIdx col = unitVec x col - unitVec x' col := by
                      dsimp only [baseSP, rIdx]
                      have hnot : ¬ (nzNodes.card + idx.val < nzNodes.card) := by omega
                      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left,
                        Fin.eta, hidx_eq, x']
                    simp only [↓reduceIte, one_mul, hmat, hev_eq, x']
                    ring
                  · intro i _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ rIdx) h
    -- Combine `hpeel_span` over all `x ∈ allNodes` weighted by `coeff_x` from `H = ∑_b r^b A_b`.
    let bCoeff : Fin rMonos.card → F := fun b => evalMonoBool F r (eR b).1
    let wNode : Fin allNodes.card → F := fun col => ∑ b : Fin rMonos.card, bCoeff b * alwaysRows b col
    -- For each `col : Fin allNodes.card`, choose an active combination `cCol col` producing
    -- `unitVec (eAll col).1 - evalMonoBool F p (eAll col).1.1 • unitVec (0, (eAll col).1.2)`.
    have hchoose : ∀ col : Fin allNodes.card,
        ∃ c : Fin baseSP.rows → F,
          (∀ i : Fin baseSP.rows, (baseSP.label i).eval p = false → c i = 0) ∧
          ∀ k : Fin allNodes.card,
            (∑ i : Fin baseSP.rows, c i * baseSP.mat i k) =
              unitVec (eAll col).1 k -
                evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k := fun col =>
      hpeel_span (monoDeg (eAll col).1.1) (eAll col).1 (eAll col).2 (le_refl _)
    let cCol : Fin allNodes.card → Fin baseSP.rows → F := fun col => Classical.choose (hchoose col)
    have hcCol_spec : ∀ col,
        (∀ i : Fin baseSP.rows, (baseSP.label i).eval p = false → cCol col i = 0) ∧
        ∀ k : Fin allNodes.card,
          (∑ i : Fin baseSP.rows, cCol col i * baseSP.mat i k) =
            unitVec (eAll col).1 k -
              evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k :=
      fun col => Classical.choose_spec (hchoose col)
    -- Total literal-row coefficients `cTot i = - ∑ col, wNode col * cCol col i`.
    let cTot : Fin baseSP.rows → F := fun i => - ∑ col : Fin allNodes.card, wNode col * cCol col i
    refine ⟨cTot, bCoeff, ?_, ?_⟩
    · intro i hf
      dsimp only [cTot]
      rw [Finset.sum_eq_zero fun col _ => by rw [(hcCol_spec col).1 i hf, mul_zero], neg_zero]
    · intro k
      -- First compute the literal-row sum:
      have hlit : (∑ i : Fin baseSP.rows, cTot i * baseSP.mat i k) =
          (∑ col : Fin allNodes.card,
            wNode col * evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k) -
          wNode k := by
        have hswap : (∑ i : Fin baseSP.rows, cTot i * baseSP.mat i k) =
            - ∑ col : Fin allNodes.card, wNode col * (∑ i : Fin baseSP.rows, cCol col i * baseSP.mat i k) := by
          dsimp only [cTot]
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun col _ => by rw [Finset.mul_sum]
        rw [hswap]
        simp_rw [(hcCol_spec _).2 k, mul_sub, Finset.sum_sub_distrib, neg_sub]
        have hself : (∑ col : Fin allNodes.card, wNode col * unitVec (eAll col).1 k) = wNode k := by
          rw [Finset.sum_eq_single k]
          · simp [unitVec]
          · intro col _ hne
            have hne' : (eAll k).1 ≠ (eAll col).1 := fun h =>
              hne (eAll.injective (Subtype.ext h.symm))
            simp [unitVec, hne']
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hself]
        congr 1
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [hlit]
      change ((∑ col : Fin allNodes.card,
          wNode col * evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k) - wNode k) +
        wNode k = unitVec (0, 0) k
      rw [sub_add_cancel]
      -- Now evaluate the `Q`-polynomial `evalPartialPR p r PA = 1` at `(eAll k).1`!
      have hPA1 : evalPartialPR p r PA = 1 := (evalPartialPR_of_satB S π p r hr).2
      by_cases hk0 : (eAll k).1.1 = 0
      · -- Coordinate `k` is `(0, α)` for `α = (eAll k).1.2`.
        let α := (eAll k).1.2
        have hcoeff_eq : (evalPartialPR p r PA).coeff α =
            ∑ col : Fin allNodes.card,
              wNode col * evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k := by
          -- Expand `evalPartialPR p r PA` over `m ∈ PA.support`.
          have hexp : evalPartialPR p r PA =
              ∑ m ∈ PA.support,
                MvPolynomial.C (PA.coeff m * evalMonoBool F p (projP m) * evalMonoBool F r (projR m)) *
                  MvPolynomial.monomial (projQ m) (1 : F) := by
            conv_lhs => rw [MvPolynomial.as_sum PA, map_sum]
            refine Finset.sum_congr rfl fun m _ => evalPartialPR_monomial p r m (PA.coeff m)
          rw [hexp, MvPolynomial.coeff_sum]
          have hterm : ∀ m ∈ PA.support,
              (MvPolynomial.C (PA.coeff m * evalMonoBool F p (projP m) * evalMonoBool F r (projR m)) *
                MvPolynomial.monomial (projQ m) (1 : F)).coeff α =
              if α = projQ m then PA.coeff m * evalMonoBool F p (projP m) * evalMonoBool F r (projR m)
              else 0 := by
            intro m _
            rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            by_cases h : projQ m = α
            · simp [h]
            · have h' : α ≠ projQ m := Ne.symm h
              simp [h, h']
          rw [Finset.sum_congr rfl hterm]
          -- Rewrite RHS by expanding `wNode col` as sum over `b : Fin rMonos.card`.
          have hrhs : (∑ col : Fin allNodes.card,
                wNode col * evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k) =
              ∑ col : Fin allNodes.card, ∑ b : Fin rMonos.card,
                if α = (eAll col).1.2 then
                  PA.coeff (combinePQR (eAll col).1.1 (eAll col).1.2 (eR b).1) *
                    evalMonoBool F p (eAll col).1.1 * evalMonoBool F r (eR b).1
                else 0 := by
            refine Finset.sum_congr rfl fun col _ => ?_
            have huv : unitVec (0, (eAll col).1.2) k = if α = (eAll col).1.2 then 1 else 0 := by
              dsimp only [unitVec, α]
              have hiff : (eAll k).1 = (0, (eAll col).1.2) ↔ (eAll k).1.2 = (eAll col).1.2 := by
                constructor
                · intro h; exact (Prod.mk.inj h).2
                · intro h; exact Prod.ext hk0 h
              by_cases h : (eAll k).1.2 = (eAll col).1.2
              · simp [hiff.mpr h, h]
              · have hne : (eAll k).1 ≠ (0, (eAll col).1.2) := fun heq => h (hiff.mp heq)
                simp [hne, h]
            rw [huv]
            by_cases h : α = (eAll col).1.2
            · simp only [h, ↓reduceIte, mul_one, wNode, bCoeff, alwaysRows, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            · simp [h]
          rw [hrhs]
          -- Biject `(col, b)` with `combinePQR (eAll col).1.1 (eAll col).1.2 (eR b).1 ∈ PA.support`.
          rw [← Fintype.sum_prod_type']
          let fMap : Fin allNodes.card × Fin rMonos.card → Fin (nP + nQ + nR) →₀ Nat :=
            fun cb => combinePQR (eAll cb.1).1.1 (eAll cb.1).1.2 (eR cb.2).1
          have hfMap_inj : Function.Injective fMap := by
            intro cb₁ cb₂ hEq
            have hP : (eAll cb₁.1).1.1 = (eAll cb₂.1).1.1 := by
              ext i
              have := congrArg (fun m => m (varP nP nQ nR i)) hEq
              simpa [fMap, combinePQR, varP, i.isLt] using this
            have hQ : (eAll cb₁.1).1.2 = (eAll cb₂.1).1.2 := by
              ext j
              have := congrArg (fun m => m (varQ nP nQ nR j)) hEq
              have h1 : ¬ (nP + j.val < nP) := by omega
              have h2 : nP + j.val < nP + nQ := by omega
              simpa [fMap, combinePQR, varQ, h1, h2] using this
            have hR : (eR cb₁.2).1 = (eR cb₂.2).1 := by
              ext k'
              have := congrArg (fun m => m (varR nP nQ nR k')) hEq
              have h1 : ¬ (nP + nQ + k'.val < nP) := by omega
              have h2 : ¬ (nP + nQ + k'.val < nP + nQ) := by omega
              simpa [fMap, combinePQR, varR, h1, h2] using this
            exact Prod.ext (eAll.injective (Subtype.ext (Prod.ext hP hQ)))
              (eR.injective (Subtype.ext hR))
          have hsub_img : PA.support ⊆ Finset.univ.image fMap := by
            intro m hm
            have h1 : (projP m, projQ m) ∈ allNodes := hsupp_mem m hm
            have h2 : projR m ∈ rMonos := Finset.mem_image_of_mem projR hm
            refine Finset.mem_image.mpr ⟨(eAll.symm ⟨_, h1⟩, eR.symm ⟨_, h2⟩), Finset.mem_univ _, ?_⟩
            dsimp only [fMap]
            rw [eAll.apply_symm_apply, eR.apply_symm_apply]
            exact combinePQR_proj m
          rw [Finset.sum_subset hsub_img, Finset.sum_image (fun _ _ _ _ h => hfMap_inj h)]
          · refine Finset.sum_congr rfl fun cb _ => ?_
            have hP : projP (fMap cb) = (eAll cb.1).1.1 := by
              ext i; simp [fMap, projP, combinePQR, varP, i.isLt]
            have hQ : projQ (fMap cb) = (eAll cb.1).1.2 := by
              ext j
              have h1 : ¬ (nP + j.val < nP) := by omega
              have h2 : nP + j.val < nP + nQ := by omega
              simp [fMap, projQ, combinePQR, varQ, h1, h2]
            have hR : projR (fMap cb) = (eR cb.2).1 := by
              ext k'
              have h1 : ¬ (nP + nQ + k'.val < nP) := by omega
              have h2 : ¬ (nP + nQ + k'.val < nP + nQ) := by omega
              simp [fMap, projR, combinePQR, varR, h1, h2]
            rw [hP, hQ, hR]
          · intro m _ hnm
            have hc0 : PA.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnm
            simp [hc0]
        rw [← hcoeff_eq, hPA1, MvPolynomial.coeff_one]
        dsimp only [unitVec, α]
        have hiff : (eAll k).1 = (0, 0) ↔ 0 = (eAll k).1.2 := by
          constructor
          · intro h; exact (congrArg Prod.snd h).symm
          · intro h; exact Prod.ext hk0 h.symm
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hiff.mpr h1) h2
        · exact absurd (hiff.mp h3) h1
        · rfl
      · -- Coordinate `k` has `(eAll k).1.1 ≠ 0`, so both `unitVec (0, _)` and `unitVec (0, 0)` are `0`.
        have hzeroL : (∑ col : Fin allNodes.card,
            wNode col * evalMonoBool F p (eAll col).1.1 * unitVec (0, (eAll col).1.2) k) = 0 := by
          refine Finset.sum_eq_zero fun col _ => ?_
          have hne : (eAll k).1 ≠ (0, (eAll col).1.2) := fun h => hk0 (congrArg Prod.fst h)
          simp [unitVec, hne]
        have hzeroR : unitVec (0, 0) k = 0 := by
          have hne : (eAll k).1 ≠ (0, 0) := fun h => hk0 (congrArg Prod.fst h)
          simp [unitVec, hne]
        rw [hzeroL, hzeroR]
  -- Next prove `S_B` rejects every `p` with `SatA S p` via the dual functional `(γ, α) ↦ p^γ (q*)^α`.
  have hSB_rej : ∀ p : Assignment nP, S.SatA p → ¬ spAccepts S_B p := by
    rintro p ⟨q, hq_sat⟩ hacc
    rw [hq.2.2 p] at hacc
    obtain ⟨c, b, hsupp, hspan⟩ := hacc
    let w : Fin allNodes.card → F := fun col =>
      evalMonoBool F p (eAll col).1.1 * evalMonoBool F q (eAll col).1.2
    have hdot_tgt : vecDot baseSP.target w = 1 := by
      unfold vecDot
      let col0 : Fin allNodes.card := eAll.symm ⟨(0, 0), h00_mem⟩
      rw [Finset.sum_eq_single col0]
      · have h0eq : (eAll col0).1 = (0, 0) := congrArg Subtype.val (eAll.apply_symm_apply _)
        simp [baseSP, unitVec, w, h0eq]
      · intro col _ hne
        have hne' : (eAll col).1 ≠ (0, 0) := fun h =>
          hne (eAll.injective (Subtype.ext (by
            rw [h]; exact (congrArg Subtype.val (eAll.apply_symm_apply ⟨(0, 0), h00_mem⟩)).symm)))
        simp [baseSP, unitVec, hne']
      · intro h; exact absurd (Finset.mem_univ col0) h
    have hdot_lit : ∀ i : Fin baseSP.rows, (baseSP.label i).eval p = true →
        vecDot (baseSP.mat i) w = 0 := by
      intro i hact
      unfold vecDot
      have hdot_u : ∀ x ∈ allNodes,
          (∑ col : Fin allNodes.card, unitVec x col * w col) =
            evalMonoBool F p x.1 * evalMonoBool F q x.2 := by
        intro x hx
        let colx : Fin allNodes.card := eAll.symm ⟨x, hx⟩
        rw [Finset.sum_eq_single colx]
        · have hxeq : (eAll colx).1 = x := congrArg Subtype.val (eAll.apply_symm_apply _)
          simp [unitVec, w, hxeq]
        · intro col _ hne
          have hne' : (eAll col).1 ≠ x := fun h =>
            hne (eAll.injective (Subtype.ext (by
              rw [h]; exact (congrArg Subtype.val (eAll.apply_symm_apply ⟨x, hx⟩)).symm)))
          simp [unitVec, hne']
        · intro h; exact absurd (Finset.mem_univ colx) h
      by_cases hi : i.val < nzNodes.card
      · let x := eNz ⟨i.val, hi⟩
        have hdot : (∑ col : Fin allNodes.card, baseSP.mat i col * w col) =
            evalMonoBool F p x.1.1 * evalMonoBool F q x.1.2 := by
          simpa [baseSP, hi, x] using hdot_u x.1 (Finset.mem_union_left _ x.2)
        rw [hdot]
        have hpf : p (headVar x.1.1 (hnz_ne x.1 x.2)) = false := by
          dsimp only [baseSP] at hact
          simp only [hi, ↓reduceDIte, Lit.eval] at hact
          cases hp : p (headVar x.1.1 (hnz_ne x.1 x.2)) <;> simp_all [x]
        have hv_pos : 0 < x.1.1 (headVar x.1.1 (hnz_ne x.1 x.2)) :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ _))
        have hev0 : evalMonoBool F p x.1.1 = 0 := by
          unfold evalMonoBool
          refine Finset.prod_eq_zero (Finset.mem_univ (headVar x.1.1 (hnz_ne x.1 x.2))) ?_
          simp [hpf, boolVal, zero_pow (Nat.ne_of_gt hv_pos)]
        rw [hev0, zero_mul]
      · let x := eNz ⟨i.val - nzNodes.card, by have := i.isLt; dsimp [baseSP] at this; omega⟩
        let x' := (peelMono x.1.1 (hnz_ne x.1 x.2), x.1.2)
        have hdot : (∑ col : Fin allNodes.card, baseSP.mat i col * w col) =
            evalMonoBool F p x.1.1 * evalMonoBool F q x.1.2 -
            evalMonoBool F p x'.1 * evalMonoBool F q x'.2 := by
          have hsplit : (∑ col : Fin allNodes.card, baseSP.mat i col * w col) =
              (∑ col : Fin allNodes.card, unitVec x.1 col * w col) -
              (∑ col : Fin allNodes.card, unitVec x' col * w col) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun col _ => by simp [baseSP, hi, x, x', sub_mul]
          rw [hsplit, hdot_u x.1 (Finset.mem_union_left _ x.2), hdot_u x' (hpeel_mem x.1 x.2)]
        rw [hdot]
        have hpt : p (headVar x.1.1 (hnz_ne x.1 x.2)) = true := by
          dsimp only [baseSP] at hact
          simp only [hi, ↓reduceDIte, Lit.eval] at hact
          cases hp : p (headVar x.1.1 (hnz_ne x.1 x.2)) <;> simp_all [x]
        have hev_eq : evalMonoBool F p x.1.1 = evalMonoBool F p x'.1 := by
          have hadd := peelMono_add_single x.1.1 (hnz_ne x.1 x.2)
          rw [← hadd, evalMonoBool_add]
          have hsing : evalMonoBool F p (Finsupp.single (headVar x.1.1 (hnz_ne x.1 x.2)) 1) = 1 := by
            unfold evalMonoBool
            refine Finset.prod_eq_one fun j _ => ?_
            by_cases hj : headVar x.1.1 (hnz_ne x.1 x.2) = j
            · subst hj; simp [hpt, boolVal]
            · simp [Finsupp.single_eq_of_ne (Ne.symm hj)]
          rw [hsing, mul_one]
        simp [hev_eq, x']
    have hdot_always : ∀ j : Fin rMonos.card, vecDot (alwaysRows j) w = 0 := by
      intro j
      have hPA0 : evalPartialPQ p q PA = 0 := (evalPartialPQ_of_satA S π p q hq_sat).1
      have hcoeff0 : (evalPartialPQ p q PA).coeff (eR j).1 = 0 := by rw [hPA0]; simp
      have hexp : evalPartialPQ p q PA =
          ∑ m ∈ PA.support,
            MvPolynomial.C (PA.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)) *
              MvPolynomial.monomial (projR m) (1 : F) := by
        conv_lhs => rw [MvPolynomial.as_sum PA, map_sum]
        refine Finset.sum_congr rfl fun m _ => evalPartialPQ_monomial p q m (PA.coeff m)
      rw [hexp, MvPolynomial.coeff_sum] at hcoeff0
      have hterm : ∀ m ∈ PA.support,
          (MvPolynomial.C (PA.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)) *
            MvPolynomial.monomial (projR m) (1 : F)).coeff (eR j).1 =
          if projR m = (eR j).1 then
            PA.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)
          else 0 := by
        intro m _
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      rw [Finset.sum_congr rfl hterm] at hcoeff0
      rw [← hcoeff0]
      unfold vecDot alwaysRows w
      -- Biject `col : Fin allNodes.card` with `combinePQR (eAll col).1.1 (eAll col).1.2 (eR j).1`.
      let gMap : Fin allNodes.card → Fin (nP + nQ + nR) →₀ Nat :=
        fun col => combinePQR (eAll col).1.1 (eAll col).1.2 (eR j).1
      have hg_inj : Function.Injective gMap := by
        intro c₁ c₂ hEq
        have hP : (eAll c₁).1.1 = (eAll c₂).1.1 := by
          ext i; have := congrArg (fun m => m (varP nP nQ nR i)) hEq
          simpa [gMap, combinePQR, varP, i.isLt] using this
        have hQ : (eAll c₁).1.2 = (eAll c₂).1.2 := by
          ext j'; have := congrArg (fun m => m (varQ nP nQ nR j')) hEq
          have h1 : ¬ (nP + j'.val < nP) := by omega
          have h2 : nP + j'.val < nP + nQ := by omega
          simpa [gMap, combinePQR, varQ, h1, h2] using this
        exact eAll.injective (Subtype.ext (Prod.ext hP hQ))
      have hfilter_sub : PA.support.filter (fun m => projR m = (eR j).1) ⊆ Finset.univ.image gMap := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmS, hmR⟩
        refine Finset.mem_image.mpr ⟨eAll.symm ⟨(projP m, projQ m), hsupp_mem m hmS⟩,
          Finset.mem_univ _, ?_⟩
        dsimp only [gMap]
        rw [eAll.apply_symm_apply, ← hmR]
        exact combinePQR_proj m
      rw [← Finset.sum_filter, Finset.sum_subset hfilter_sub,
        Finset.sum_image (fun _ _ _ _ h => hg_inj h)]
      · refine Finset.sum_congr rfl fun col _ => ?_
        have hP : projP (gMap col) = (eAll col).1.1 := by
          ext i; simp [gMap, projP, combinePQR, varP, i.isLt]
        have hQ : projQ (gMap col) = (eAll col).1.2 := by
          ext j'
          have h1 : ¬ (nP + j'.val < nP) := by omega
          have h2 : nP + j'.val < nP + nQ := by omega
          simp [gMap, projQ, combinePQR, varQ, h1, h2]
        rw [hP, hQ, mul_assoc]
      · intro m hm hnf
        rcases Finset.mem_image.mp hm with ⟨col, _, rfl⟩
        have hR : projR (gMap col) = (eR j).1 := by
          ext k'
          have h1 : ¬ (nP + nQ + k'.val < nP) := by omega
          have h2 : ¬ (nP + nQ + k'.val < nP + nQ) := by omega
          simp [gMap, projR, combinePQR, varR, h1, h2]
        have hns : gMap col ∉ PA.support := fun hs => hnf (Finset.mem_filter.mpr ⟨hs, hR⟩)
        have hc0 : PA.coeff (gMap col) = 0 := MvPolynomial.notMem_support_iff.mp hns
        simp [hc0]
    -- Contradict `hdot_tgt = 1` using `hspan`!
    have hcontra : (1 : F) = 0 := by
      rw [← hdot_tgt]
      unfold vecDot
      have h1 : (∑ col : Fin allNodes.card, baseSP.target col * w col) =
          ∑ col : Fin allNodes.card,
            ((∑ i : Fin baseSP.rows, c i * baseSP.mat i col) +
             (∑ j : Fin rMonos.card, b j * alwaysRows j col)) * w col :=
        Finset.sum_congr rfl fun col _ => by rw [hspan col]
      rw [h1]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      have hswapA : (∑ col : Fin allNodes.card, ∑ i : Fin baseSP.rows,
          c i * (baseSP.mat i col * w col)) =
          ∑ i : Fin baseSP.rows, ∑ col : Fin allNodes.card, c i * (baseSP.mat i col * w col) :=
        Finset.sum_comm
      have hswapB : (∑ col : Fin allNodes.card, ∑ j : Fin rMonos.card,
          b j * (alwaysRows j col * w col)) =
          ∑ j : Fin rMonos.card, ∑ col : Fin allNodes.card, b j * (alwaysRows j col * w col) :=
        Finset.sum_comm
      rw [hswapA, hswapB]
      have hA0 : (∑ i : Fin baseSP.rows, ∑ col : Fin allNodes.card, c i * (baseSP.mat i col * w col)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum]
        cases hact : (baseSP.label i).eval p with
        | false => rw [hsupp i hact, zero_mul]
        | true =>
            have h0 := hdot_lit i hact
            unfold vecDot at h0
            rw [h0, mul_zero]
      have hB0 : (∑ j : Fin rMonos.card, ∑ col : Fin allNodes.card, b j * (alwaysRows j col * w col)) =
          0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum]
        have h0 := hdot_always j
        unfold vecDot at h0
        rw [h0, mul_zero]
      rw [hA0, hB0, add_zero]
    exact one_ne_zero hcontra
  -- Package `SP = spComplement S_B`!
  refine ⟨SP, hsz1, hsz2, fun p hA => (hc.2 p).mpr (hSB_rej p hA),
    fun p hB hacc => ((hc.2 p).mp hacc) (hSB_acc p hB)⟩

/-! ## Section 4: Monotone `NS_F` Feasible Interpolation (`ns_monotone_feasible_interpolation_mSP`) -/

/-- **Single-Variable Negative-`p` Monotone Split Regime (`IsMonotoneNegB S`):**
Every `B`-axiom `e ∈ S.axiomsB` is either `P`-free (`UsesOnlyR e`) or single-`p`-gated of the form
`MvPolynomial.X (varP i) * e'` with `UsesOnlyR e'` (as in `(k - 1)`-Coloring of Clique–Coloring). -/
def IsMonotoneNegB {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) : Prop :=
  ∀ e ∈ S.axiomsB,
    UsesOnlyR e ∨
    ∃ (i : Fin nP) (e' : MvPolynomial (Fin (nP + nQ + nR)) R),
      UsesOnlyR e' ∧ e = MvPolynomial.X (varP nP nQ nR i) * e'

/-- **Single-Variable Positive-`p` Monotone Split Regime (`IsMonotonePosA S`):**
Every `A`-axiom `f ∈ S.axiomsA` is either `P`-free (`UsesOnlyQ f`) or `(1 - P_i)`-gated of the form
`(1 - MvPolynomial.X (varP i)) * f'` with `UsesOnlyQ f'` (as in `k`-Clique of Clique–Coloring). -/
def IsMonotonePosA {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) : Prop :=
  ∀ f ∈ S.axiomsA,
    UsesOnlyQ f ∨
    ∃ (i : Fin nP) (f' : MvPolynomial (Fin (nP + nQ + nR)) R),
      UsesOnlyQ f' ∧ f = (1 - MvPolynomial.X (varP nP nQ nR i)) * f'

/-- **Multi-Variable Negative-`p` Monotone Split Regime (`IsMonotoneMultiNegB S dB`):**
Every `B`-axiom `e ∈ S.axiomsB` has the form `(∏ i ∈ s, X (varP i)) * e'` where `UsesOnlyR e'`
and `s.card ≤ dB` (covering arbitrary monotone split CNFs with up to `dB` negative shared literals
per `B`-clause). -/
def IsMonotoneMultiNegB {R : Type} [CommRing R] {nP nQ nR : Nat}
    (S : SplitPolySystem R nP nQ nR) (dB : Nat) : Prop :=
  ∀ e ∈ S.axiomsB,
    ∃ (s : List (Fin nP)) (e' : MvPolynomial (Fin (nP + nQ + nR)) R),
      s.length ≤ dB ∧ UsesOnlyR e' ∧
      e = (s.map fun i => MvPolynomial.X (varP nP nQ nR i)).prod * e'

/-- Every `IsMonotoneNegB` system satisfies `IsMonotoneMultiNegB S 1`. -/
theorem IsMonotoneNegB.toMulti {R : Type} [CommRing R] {nP nQ nR : Nat}
    {S : SplitPolySystem R nP nQ nR} (h : IsMonotoneNegB S) : IsMonotoneMultiNegB S 1 := by
  intro e he
  rcases h e he with hR | ⟨i, e', hR, rfl⟩
  · exact ⟨[], e, by simp, hR, by simp⟩
  · exact ⟨[i], e', by simp, hR, by simp⟩

/-- **Pudlák–Sgall (1997) Monotone `NS_F` → `mSP_F` Interpolation (`IsMonotoneNegB` Regime):**
Under `IsMonotoneNegB S`, ANY `AlgNSRefutation F S.toAxioms` over ANY `[Field F]` yields an
explicit `MonotoneSpanProgram F nP` of exact linear size `P.size ≤ π.size` accepting `SatA S` and
rejecting `SatB S`. -/
theorem ns_monotone_feasible_interpolation_negB {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneNegB S)
    (π : AlgNSRefutation F S.toAxioms) :
    ∃ P : MonotoneSpanProgram F nP,
      P.size ≤ π.size ∧
      (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p) := by
  classical
  -- Classify each `B`-axiom `k : Fin S.axiomsB.length` as either `P`-free or `p_i`-gated.
  let hPolys : Fin S.axiomsB.length → MvPolynomial (Fin (nP + nQ + nR)) F := fun k =>
    π.axPolys[S.axiomsA.length + k.val]'(by
      rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)
  let rSuppH : Fin S.axiomsB.length → Finset (Fin nR →₀ Nat) := fun k =>
    (hPolys k).support.image projR
  let rSuppW : Fin nR → Finset (Fin nR →₀ Nat) := fun l =>
    (π.boolPolys (varR nP nQ nR l)).support.image projR
  -- Indices of nonzero `p`-gated `B`-axioms.
  let isGated (k : Fin S.axiomsB.length) : Prop :=
    ¬ UsesOnlyR S.axiomsB[k.val] ∧ S.axiomsB[k.val] ≠ 0
  -- Extract `(i_k, e'_k)` for each `isGated k`.
  have hgated_ex : ∀ k : Fin S.axiomsB.length, isGated k →
      ∃ (i : Fin nP) (e' : MvPolynomial (Fin (nP + nQ + nR)) F),
        UsesOnlyR e' ∧ S.axiomsB[k.val] = MvPolynomial.X (varP nP nQ nR i) * e' := by
    intro k hk
    rcases hmono S.axiomsB[k.val] (List.getElem_mem k.isLt) with hR | hG
    · exact False.elim (hk.1 hR)
    · exact hG
  let gateVar (k : Fin S.axiomsB.length) (hk : isGated k) : Fin nP :=
    Classical.choose (hgated_ex k hk)
  let gatePoly (k : Fin S.axiomsB.length) (hk : isGated k) : MvPolynomial (Fin (nP + nQ + nR)) F :=
    Classical.choose (Classical.choose_spec (hgated_ex k hk))
  have hgate_spec : ∀ (k : Fin S.axiomsB.length) (hk : isGated k),
      UsesOnlyR (gatePoly k hk) ∧
      S.axiomsB[k.val] = MvPolynomial.X (varP nP nQ nR (gateVar k hk)) * gatePoly k hk :=
    fun k hk => Classical.choose_spec (Classical.choose_spec (hgated_ex k hk))
  -- Indexed pairs `(k, β)` for literal rows (strictly positive labels `gateVar k hk`!).
  let LitRowIdx := Σ k : {k : Fin S.axiomsB.length // isGated k}, {β : Fin nR →₀ Nat // β ∈ rSuppH k.1}
  -- Indexed pairs for always-active rows: `P`-free `B`-axioms + `R`-Boolean axioms.
  let FreeRowIdx :=
    Σ k : {k : Fin S.axiomsB.length // UsesOnlyR S.axiomsB[k.val]},
      {β : Fin nR →₀ Nat // β ∈ rSuppH k.1}
  let BoolRowIdx := Σ l : Fin nR, {β : Fin nR →₀ Nat // β ∈ rSuppW l}
  let AlwaysRowIdx := Sum FreeRowIdx BoolRowIdx
  -- Polynomial in `MvPolynomial (Fin nR) F` associated to each literal row and each always-active row.
  let litPolyR : LitRowIdx → MvPolynomial (Fin nR) F := fun idx =>
    MvPolynomial.monomial idx.2.1 (1 : F) * restrictToR (gatePoly idx.1.1 idx.1.2)
  let alwaysPolyR : AlwaysRowIdx → MvPolynomial (Fin nR) F := fun idx =>
    match idx with
    | .inl fidx =>
        MvPolynomial.monomial fidx.2.1 (1 : F) * restrictToR S.axiomsB[fidx.1.1.val]
    | .inr bidx =>
        MvPolynomial.monomial bidx.2.1 (1 : F) * (MvPolynomial.X bidx.1 ^ 2 - MvPolynomial.X bidx.1)
  -- Finite set of all `R`-monomials appearing in `1`, any `litPolyR`, or any `alwaysPolyR`.
  let allRMonos : Finset (Fin nR →₀ Nat) :=
    insert (0 : Fin nR →₀ Nat)
      ((Finset.univ.biUnion fun idx : LitRowIdx => (litPolyR idx).support) ∪
       (Finset.univ.biUnion fun idx : AlwaysRowIdx => (alwaysPolyR idx).support))
  let eLit : Fin (Fintype.card LitRowIdx) ≃ LitRowIdx := (Fintype.equivFin LitRowIdx).symm
  let eAlw : Fin (Fintype.card AlwaysRowIdx) ≃ AlwaysRowIdx := (Fintype.equivFin AlwaysRowIdx).symm
  let eMon : Fin allRMonos.card ≃ allRMonos :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allRMonos)).symm
  let polyToVec (g : MvPolynomial (Fin nR) F) : Fin allRMonos.card → F :=
    fun col => g.coeff (eMon col).1
  -- Build the base monotone span program (with strictly positive labels `gateVar`) and quotient
  -- out all always-active rows via `mspQuotientAlwaysActive`!
  let baseP : MonotoneSpanProgram F nP :=
    { rows := Fintype.card LitRowIdx
      cols := allRMonos.card
      label := fun r => gateVar (eLit r).1.1 (eLit r).1.2
      mat := fun r => polyToVec (litPolyR (eLit r))
      target := polyToVec (1 : MvPolynomial (Fin nR) F) }
  let alwaysMat : Fin (Fintype.card AlwaysRowIdx) → (Fin allRMonos.card → F) :=
    fun j => polyToVec (alwaysPolyR (eAlw j))
  let P := mspQuotientAlwaysActive baseP alwaysMat
  have hq := mspQuotientAlwaysActive_spec baseP alwaysMat
  -- Exact size bound: `P.size = Fintype.card LitRowIdx ≤ π.size`!
  have hsz : P.size ≤ π.size := by
    rw [hq.1]
    dsimp only [baseP, MonotoneSpanProgram.size, LitRowIdx]
    rw [Fintype.card_sigma]
    have h1 : (∑ k : {k : Fin S.axiomsB.length // isGated k},
        Fintype.card {β : Fin nR →₀ Nat // β ∈ rSuppH k.1}) ≤
        ∑ k : Fin S.axiomsB.length, polySize (hPolys k) * polySize S.axiomsB[k.val] := by
      have hcard_eq : ∀ k : {k : Fin S.axiomsB.length // isGated k},
          Fintype.card {β : Fin nR →₀ Nat // β ∈ rSuppH k.1} = (rSuppH k.1).card :=
        fun k => Fintype.card_coe (rSuppH k.1)
      simp_rw [hcard_eq]
      let sG : Finset (Fin S.axiomsB.length) := Finset.univ.filter fun k => isGated k
      rw [← Finset.sum_subtype sG (fun k => by simp [sG]) (f := fun k => (rSuppH k).card)]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      have hgk : isGated k := (Finset.mem_filter.mp hk).2
      have himg : (rSuppH k).card ≤ polySize (hPolys k) := Finset.card_image_le
      have hpos : 1 ≤ polySize S.axiomsB[k.val] := by
        dsimp only [polySize]
        exact Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hgk.2)
      calc
        (rSuppH k).card ≤ polySize (hPolys k) := himg
        _ = polySize (hPolys k) * 1 := (Nat.mul_one _).symm
        _ ≤ polySize (hPolys k) * polySize S.axiomsB[k.val] := Nat.mul_le_mul_left _ hpos
    have h2 : (∑ k : Fin S.axiomsB.length, polySize (hPolys k) * polySize S.axiomsB[k.val]) ≤
        π.size := by
      dsimp only [AlgNSRefutation.size]
      have hsplit := split_toAxioms_sum S π (fun a b => polySize a * polySize b)
      dsimp only [hPolys]
      omega
    exact le_trans h1 h2
  -- Helper: expanding `evalPartialPQ p q h` over `β ∈ h.support.image projR`.
  have hExpandPQ : ∀ (p : Assignment nP) (q : Assignment nQ)
      (h : MvPolynomial (Fin (nP + nQ + nR)) F),
      ∃ coeff : {β : Fin nR →₀ Nat // β ∈ h.support.image projR} → F,
        evalPartialPQ p q h =
          ∑ β : {β : Fin nR →₀ Nat // β ∈ h.support.image projR},
            MvPolynomial.C (coeff β) * MvPolynomial.monomial β.1 (1 : F) := by
    intro p q h
    let cFun : (Fin nR →₀ Nat) → F := fun β =>
      ∑ m ∈ h.support.filter (fun m => projR m = β),
        h.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)
    refine ⟨fun β => cFun β.1, ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum h, map_sum]
    have h1 : (∑ m ∈ h.support, evalPartialPQ p q (MvPolynomial.monomial m (h.coeff m))) =
        ∑ m ∈ h.support,
          MvPolynomial.C (h.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)) *
            MvPolynomial.monomial (projR m) (1 : F) :=
      Finset.sum_congr rfl fun m _ => evalPartialPQ_monomial p q m (h.coeff m)
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (t := h.support.image projR) (g := projR)
      (fun m hm => Finset.mem_image_of_mem projR hm)]
    rw [← Finset.sum_coe_sort (h.support.image projR)]
    refine Finset.sum_congr rfl fun β _ => ?_
    dsimp only [cFun]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  -- Proof of Acceptance on `SatA S p`:
  have hAcc : ∀ p : Assignment nP, S.SatA p → mspAccepts P p := by
    rintro p ⟨q, hq_sat⟩
    rw [hq.2.2 p]
    have hB1 : evalPartialPQ p q (nsPartB S π) = 1 := (evalPartialPQ_of_satA S π p q hq_sat).2
    -- Extract coefficients for each `hPolys k` and each `π.boolPolys (varR l)`.
    let cH : (k : Fin S.axiomsB.length) → {β : Fin nR →₀ Nat // β ∈ rSuppH k} → F :=
      fun k => Classical.choose (hExpandPQ p q (hPolys k))
    have hcH : ∀ k, evalPartialPQ p q (hPolys k) =
        ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppH k},
          MvPolynomial.C (cH k β) * MvPolynomial.monomial β.1 (1 : F) :=
      fun k => Classical.choose_spec (hExpandPQ p q (hPolys k))
    let cW : (l : Fin nR) → {β : Fin nR →₀ Nat // β ∈ rSuppW l} → F :=
      fun l => Classical.choose (hExpandPQ p q (π.boolPolys (varR nP nQ nR l)))
    have hcW : ∀ l, evalPartialPQ p q (π.boolPolys (varR nP nQ nR l)) =
        ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppW l},
          MvPolynomial.C (cW l β) * MvPolynomial.monomial β.1 (1 : F) :=
      fun l => Classical.choose_spec (hExpandPQ p q (π.boolPolys (varR nP nQ nR l)))
    -- Define the literal-row and always-active-row coefficients.
    let coeffLit : Fin (Fintype.card LitRowIdx) → F := fun r =>
      let idx := eLit r
      boolVal F (p (gateVar idx.1.1 idx.1.2)) * cH idx.1.1 idx.2
    let coeffAlw : Fin (Fintype.card AlwaysRowIdx) → F := fun j =>
      match eAlw j with
      | .inl fidx => cH fidx.1.1 fidx.2
      | .inr bidx => cW bidx.1 bidx.2
    -- Show polynomial identity `(∑ r, C (coeffLit r) * litPolyR (eLit r)) +
    --   (∑ j, C (coeffAlw j) * alwaysPolyR (eAlw j)) = 1`.
    have hPolyEq :
        (∑ r : Fin (Fintype.card LitRowIdx), MvPolynomial.C (coeffLit r) * litPolyR (eLit r)) +
        (∑ j : Fin (Fintype.card AlwaysRowIdx), MvPolynomial.C (coeffAlw j) * alwaysPolyR (eAlw j)) =
        1 := by
      let fAlw : AlwaysRowIdx → MvPolynomial (Fin nR) F := fun idx =>
        MvPolynomial.C
          (match idx with | .inl fidx => cH fidx.1.1 fidx.2 | .inr bidx => cW bidx.1 bidx.2) *
          alwaysPolyR idx
      have hAlwComp : (∑ j : Fin (Fintype.card AlwaysRowIdx),
          MvPolynomial.C (coeffAlw j) * alwaysPolyR (eAlw j)) =
          ∑ idx : AlwaysRowIdx, fAlw idx := by
        rw [← Equiv.sum_comp eAlw fAlw]
      rw [hAlwComp]
      dsimp only [coeffLit, fAlw]
      rw [Equiv.sum_comp eLit (fun idx => MvPolynomial.C
          (boolVal F (p (gateVar idx.1.1 idx.1.2)) * cH idx.1.1 idx.2) * litPolyR idx)]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
      -- Simplify each of the three sums back to `evalPartialPQ p q (nsPartB S π)`.
      have hLitSum : (∑ k : {k : Fin S.axiomsB.length // isGated k},
          ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppH k.1},
            MvPolynomial.C (boolVal F (p (gateVar k.1 k.2)) * cH k.1 β) *
              litPolyR ⟨k, β⟩) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => isGated k),
            evalPartialPQ p q (hPolys k * S.axiomsB[k.val]) := by
        rw [Finset.sum_subtype (p := isGated)
          (Finset.univ.filter fun k : Fin S.axiomsB.length => isGated k)
          (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (f := fun k => evalPartialPQ p q (hPolys k * S.axiomsB[k.val]))]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hgs := hgate_spec k.1 k.2
        rw [hgs.2, map_mul, map_mul, evalPartialPQ_eq_restrictToR p q hgs.1, hcH k.1]
        have hX : evalPartialPQ p q (MvPolynomial.X (varP nP nQ nR (gateVar k.1 k.2))) =
            MvPolynomial.C (boolVal F (p (gateVar k.1 k.2))) := by
          simp [evalPartialPQ, varP, (gateVar k.1 k.2).isLt]
        rw [hX, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [litPolyR]
        rw [map_mul]
        ring
      have hFreeSum : (∑ k : {k : Fin S.axiomsB.length // UsesOnlyR S.axiomsB[k.val]},
          ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppH k.1},
            MvPolynomial.C (cH k.1 β) * alwaysPolyR (.inl ⟨k, β⟩)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => UsesOnlyR S.axiomsB[k.val]),
            evalPartialPQ p q (hPolys k * S.axiomsB[k.val]) := by
        rw [Finset.sum_subtype (p := fun k : Fin S.axiomsB.length => UsesOnlyR S.axiomsB[k.val])
          (Finset.univ.filter fun k : Fin S.axiomsB.length => UsesOnlyR S.axiomsB[k.val])
          (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (f := fun k => evalPartialPQ p q (hPolys k * S.axiomsB[k.val]))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, evalPartialPQ_eq_restrictToR p q k.2, hcH k.1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [alwaysPolyR]
        ring
      have hBoolSum : (∑ l : Fin nR,
          ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppW l},
            MvPolynomial.C (cW l β) * alwaysPolyR (.inr ⟨l, β⟩)) =
          ∑ l : Fin nR,
            evalPartialPQ p q (π.boolPolys (varR nP nQ nR l) *
              (MvPolynomial.X (varR nP nQ nR l) ^ 2 - MvPolynomial.X (varR nP nQ nR l))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, hcW l, Finset.sum_mul]
        have hXR : evalPartialPQ p q (MvPolynomial.X (varR nP nQ nR l) ^ 2 -
            MvPolynomial.X (varR nP nQ nR l)) =
            (MvPolynomial.X l : MvPolynomial (Fin nR) F) ^ 2 - MvPolynomial.X l := by
          have h1 : ¬ (nP + nQ + l.val < nP) := by omega
          have h2 : ¬ (nP + nQ + l.val < nP + nQ) := by omega
          simp [evalPartialPQ, varR, h1, h2]
        rw [hXR]
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only [alwaysPolyR]
        ring
      -- Combine `hLitSum + hFreeSum` into the full sum over `Fin S.axiomsB.length`!
      have hAxAll :
          (∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => isGated k),
            evalPartialPQ p q (hPolys k * S.axiomsB[k.val])) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => UsesOnlyR S.axiomsB[k.val]),
            evalPartialPQ p q (hPolys k * S.axiomsB[k.val])) =
          ∑ k : Fin S.axiomsB.length, evalPartialPQ p q (hPolys k * S.axiomsB[k.val]) := by
        have hdisj : Disjoint
            (Finset.univ.filter fun k : Fin S.axiomsB.length => isGated k)
            (Finset.univ.filter fun k : Fin S.axiomsB.length => UsesOnlyR S.axiomsB[k.val]) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          exact (Finset.mem_filter.mp hk1).2.1 (Finset.mem_filter.mp hk2).2
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
        have hnot1 : ¬ isGated k := fun hg =>
          hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hg⟩))
        have hnot2 : ¬ UsesOnlyR S.axiomsB[k.val] := fun hr =>
          hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr⟩))
        have hzero : S.axiomsB[k.val] = 0 := by
          by_contra hne
          exact hnot1 ⟨hnot2, hne⟩
        rw [hzero, mul_zero, map_zero]
      rw [hLitSum, hFreeSum, hBoolSum, ← add_assoc, hAxAll]
      rw [← hB1]
      dsimp only [nsPartB, hPolys]
      rw [map_add, map_sum, map_sum]
    refine ⟨coeffLit, coeffAlw, ?_, ?_⟩
    · intro r hf
      dsimp only [coeffLit, baseP] at hf ⊢
      simp [hf, boolVal]
    · intro col
      have hcol := congrArg (fun g : MvPolynomial (Fin nR) F => g.coeff (eMon col).1) hPolyEq
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul] at hcol
      exact hcol
  -- Proof of Rejection on `SatB S p`:
  have hRej : ∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p := by
    rintro p ⟨r, hr⟩ hacc
    rw [hq.2.2 p] at hacc
    obtain ⟨c, b, hsupp, hspan⟩ := hacc
    -- Dual vector `w col := evalMonoBool F r (eMon col).1` (evaluation at `R = r`)!
    let w : Fin allRMonos.card → F := fun col => evalMonoBool F r (eMon col).1
    have hdot_poly : ∀ g : MvPolynomial (Fin nR) F, g.support ⊆ allRMonos →
        vecDot (polyToVec g) w = MvPolynomial.eval (boolAssign F r) g := by
      intro g hg
      unfold vecDot polyToVec w
      rw [MvPolynomial.eval_eq]
      rw [Equiv.sum_comp eMon (fun μ => g.coeff μ.1 * evalMonoBool F r μ.1)]
      rw [Finset.sum_coe_sort allRMonos (fun μ => g.coeff μ * evalMonoBool F r μ)]
      rw [← Finset.sum_subset hg (fun μ _ hns => by
        rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul])]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [evalMonoBool_eq_prod_support]
    have hdot_tgt : vecDot baseP.target w = 1 := by
      have hsub : (1 : MvPolynomial (Fin nR) F).support ⊆ allRMonos := fun μ hμ =>
        Finset.mem_insert.mpr (Or.inl (mem_support_one_eq_zero hμ))
      have h1 := hdot_poly 1 hsub
      simpa [baseP] using h1
    have hdot_lit : ∀ i : Fin baseP.rows, p (baseP.label i) = true → vecDot (baseP.mat i) w = 0 := by
      intro i hp_true
      let idx := eLit i
      have hsub : (litPolyR idx).support ⊆ allRMonos := fun μ hμ =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hμ⟩))
      have h1 := hdot_poly (litPolyR idx) hsub
      change vecDot (polyToVec (litPolyR idx)) w = 0
      rw [h1]
      dsimp only [litPolyR]
      rw [map_mul]
      have hgs := hgate_spec idx.1.1 idx.1.2
      have hev0 : MvPolynomial.eval (boolAssign F r) (restrictToR (gatePoly idx.1.1 idx.1.2)) = 0 := by
        rw [← evalPartialPQ_eq_restrictToR p (fun _ => false) hgs.1, eval_evalPartialPQ]
        have hax0 := hr S.axiomsB[idx.1.1.val] (List.getElem_mem idx.1.1.isLt)
        rw [hgs.2, map_mul, MvPolynomial.eval_X] at hax0
        have hp1 : boolAssign F (splitAssignPQR p (fun _ => false) r)
            (varP nP nQ nR (gateVar idx.1.1 idx.1.2)) = 1 := by
          dsimp only [baseP] at hp_true
          simp [boolAssign, hp_true, idx]
        rw [hp1, one_mul] at hax0
        exact hax0
      rw [hev0, mul_zero]
    have hdot_alw : ∀ j : Fin (Fintype.card AlwaysRowIdx), vecDot (alwaysMat j) w = 0 := by
      intro j
      let idx := eAlw j
      have hsub : (alwaysPolyR idx).support ⊆ allRMonos := fun μ hμ =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hμ⟩))
      have h1 := hdot_poly (alwaysPolyR idx) hsub
      change vecDot (polyToVec (alwaysPolyR idx)) w = 0
      rw [h1]
      cases hidx : idx with
      | inl fidx =>
          dsimp only [alwaysPolyR]
          rw [map_mul, ← evalPartialPQ_eq_restrictToR p (fun _ => false) fidx.1.2,
            eval_evalPartialPQ, hr _ (List.getElem_mem fidx.1.1.isLt), mul_zero]
      | inr bidx =>
          dsimp only [alwaysPolyR]
          rw [map_mul, eval_boolAxiom, mul_zero]
    have hcontra : (1 : F) = 0 := by
      rw [← hdot_tgt]
      unfold vecDot
      have h1 : (∑ col : Fin allRMonos.card, baseP.target col * w col) =
          ∑ col : Fin allRMonos.card,
            ((∑ i : Fin baseP.rows, c i * baseP.mat i col) +
             (∑ j : Fin (Fintype.card AlwaysRowIdx), b j * alwaysMat j col)) * w col :=
        Finset.sum_congr rfl fun col _ => by rw [hspan col]
      rw [h1]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      have hswapA : (∑ col : Fin allRMonos.card, ∑ i : Fin baseP.rows,
          c i * (baseP.mat i col * w col)) =
          ∑ i : Fin baseP.rows, ∑ col : Fin allRMonos.card, c i * (baseP.mat i col * w col) :=
        Finset.sum_comm
      have hswapB : (∑ col : Fin allRMonos.card, ∑ j : Fin (Fintype.card AlwaysRowIdx),
          b j * (alwaysMat j col * w col)) =
          ∑ j : Fin (Fintype.card AlwaysRowIdx),
            ∑ col : Fin allRMonos.card, b j * (alwaysMat j col * w col) :=
        Finset.sum_comm
      rw [hswapA, hswapB]
      have hA0 : (∑ i : Fin baseP.rows, ∑ col : Fin allRMonos.card, c i * (baseP.mat i col * w col)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum]
        cases hact : p (baseP.label i) with
        | false => rw [hsupp i hact, zero_mul]
        | true =>
            have h0 := hdot_lit i hact
            unfold vecDot at h0
            rw [h0, mul_zero]
      have hB0 : (∑ j : Fin (Fintype.card AlwaysRowIdx),
          ∑ col : Fin allRMonos.card, b j * (alwaysMat j col * w col)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum]
        have h0 := hdot_alw j
        unfold vecDot at h0
        rw [h0, mul_zero]
      rw [hA0, hB0, add_zero]
    exact one_ne_zero hcontra
  exact ⟨P, hsz, hAcc, hRej⟩

/-- Dual-swap automorphism on `MvPolynomial (Fin (nP + nQ + nR)) R`: flips `X (varP i) ↦ 1 - X (varP i)`
and swaps the `Q`-block and `R`-block (`Fin (nP + nR + nQ)`). -/
noncomputable def flipSwapPoly {R : Type} [CommRing R] {nP nQ nR : Nat} :
    MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] MvPolynomial (Fin (nP + nR + nQ)) R :=
  MvPolynomial.aeval fun v =>
    if hP : v.val < nP then 1 - MvPolynomial.X (varP nP nR nQ ⟨v.val, hP⟩)
    else if hQ : v.val < nP + nQ then MvPolynomial.X (varR nP nR nQ ⟨v.val - nP, by omega⟩)
    else MvPolynomial.X (varQ nP nR nQ ⟨v.val - (nP + nQ), by omega⟩)

/-- Helper: `flipSwapPoly` maps `UsesOnlyQ` polynomials to `UsesOnlyR` polynomials. -/
private theorem flipSwapPoly_usesOnlyQ {R : Type} [CommRing R] {nP nQ nR : Nat}
    {f : MvPolynomial (Fin (nP + nQ + nR)) R} (hf : UsesOnlyQ f) :
    UsesOnlyR (flipSwapPoly f) := by
  intro m hm
  rw [MvPolynomial.as_sum f, map_sum] at hm
  obtain ⟨μ, hμ, hm_supp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  dsimp only [flipSwapPoly] at hm_supp
  rw [MvPolynomial.aeval_monomial] at hm_supp
  -- Express `flipSwapPoly (monomial μ (f.coeff μ))` as a single monomial supported only on `varR`.
  let μ' : Fin (nP + nR + nQ) →₀ Nat :=
    Finsupp.equivFunOnFinite.symm fun v =>
      if hP : v.val < nP then 0
      else if hR : v.val < nP + nR then 0
      else μ (varQ nP nQ nR ⟨v.val - (nP + nR), by omega⟩)
  have hmon_eq :
      (algebraMap R (MvPolynomial (Fin (nP + nR + nQ)) R)) (f.coeff μ) *
        (μ.prod fun v e =>
          (if hP : v.val < nP then 1 - MvPolynomial.X (varP nP nR nQ ⟨v.val, hP⟩)
           else if hQ : v.val < nP + nQ then MvPolynomial.X (varR nP nR nQ ⟨v.val - nP, by omega⟩)
           else MvPolynomial.X (varQ nP nR nQ ⟨v.val - (nP + nQ), by omega⟩)) ^ e) =
      MvPolynomial.monomial μ' (f.coeff μ) := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ μ.support) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ μ'.support) _ (fun _ _ => pow_zero _)]
    congr 1
    rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add]
    have hL1 : (∏ i : Fin nP,
        (if hP : (Fin.castAdd nR (Fin.castAdd nQ i)).val < nP then
          (1 : MvPolynomial (Fin (nP + nR + nQ)) R) - MvPolynomial.X (varP nP nR nQ ⟨_, hP⟩)
         else if hQ : (Fin.castAdd nR (Fin.castAdd nQ i)).val < nP + nQ then
          MvPolynomial.X (varR nP nR nQ ⟨(Fin.castAdd nR (Fin.castAdd nQ i)).val - nP, by omega⟩)
         else MvPolynomial.X (varQ nP nR nQ ⟨(Fin.castAdd nR (Fin.castAdd nQ i)).val - (nP + nQ),
            by omega⟩)) ^ μ (Fin.castAdd nR (Fin.castAdd nQ i))) = 1 :=
      Finset.prod_eq_one fun i _ => by
        have h0 : μ (Fin.castAdd nR (Fin.castAdd nQ i)) = 0 := (hf μ hμ).1 i
        rw [h0, pow_zero]
    have hL3 : (∏ k : Fin nR,
        (if hP : (Fin.natAdd (nP + nQ) k).val < nP then
          (1 : MvPolynomial (Fin (nP + nR + nQ)) R) - MvPolynomial.X (varP nP nR nQ ⟨_, hP⟩)
         else if hQ : (Fin.natAdd (nP + nQ) k).val < nP + nQ then
          MvPolynomial.X (varR nP nR nQ ⟨(Fin.natAdd (nP + nQ) k).val - nP, by omega⟩)
         else MvPolynomial.X (varQ nP nR nQ ⟨(Fin.natAdd (nP + nQ) k).val - (nP + nQ),
            by omega⟩)) ^ μ (Fin.natAdd (nP + nQ) k)) = 1 :=
      Finset.prod_eq_one fun k _ => by
        have h0 : μ (Fin.natAdd (nP + nQ) k) = 0 := (hf μ hμ).2 k
        rw [h0, pow_zero]
    have hR1 : (∏ i : Fin nP,
        (MvPolynomial.X (Fin.castAdd nQ (Fin.castAdd nR i)) :
          MvPolynomial (Fin (nP + nR + nQ)) R) ^ μ' (Fin.castAdd nQ (Fin.castAdd nR i))) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [μ', Fin.val_castAdd, i.isLt]
    have hR2 : (∏ k : Fin nR,
        (MvPolynomial.X (Fin.castAdd nQ (Fin.natAdd nP k)) :
          MvPolynomial (Fin (nP + nR + nQ)) R) ^ μ' (Fin.castAdd nQ (Fin.natAdd nP k))) = 1 :=
      Finset.prod_eq_one fun k _ => by
        have h1 : ¬ (nP + k.val < nP) := by omega
        have h2 : nP + k.val < nP + nR := by omega
        simp [μ', Fin.val_castAdd, Fin.val_natAdd, h1, h2]
    rw [hL1, hL3, hR1, hR2, one_mul, mul_one, one_mul, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : ¬ (nP + j.val < nP) := by omega
    have h2 : nP + j.val < nP + nQ := by omega
    have h3 : ¬ (nP + nR + j.val < nP) := by omega
    have h4 : ¬ (nP + nR + j.val < nP + nR) := by omega
    simp only [μ', Fin.val_castAdd, Fin.val_natAdd, h1, h2, h3, h4, ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta, Finsupp.equivFunOnFinite_symm_apply_apply]
    have hX : varR nP nR nQ j = Fin.natAdd (nP + nR) j := Fin.ext rfl
    have hY : Fin.castAdd nR (Fin.natAdd nP j) = varQ nP nQ nR j := Fin.ext rfl
    rw [hX, hY]
  rw [hmon_eq] at hm_supp
  have hm_eq : m = μ' := by
    have h1 := MvPolynomial.support_monomial_subset hm_supp
    exact Finset.mem_singleton.mp h1
  subst hm_eq
  refine ⟨fun i => by simp [μ', varP, i.isLt], fun k => ?_⟩
  have h1 : ¬ (nP + k.val < nP) := by omega
  have h2 : nP + k.val < nP + nR := by omega
  simp [μ', varQ, h1, h2]

/-- Evaluating `flipSwapPoly f` at `(flip p, r, q)` equals evaluating `f` at `(p, q, r)`. -/
theorem eval_flipSwapPoly {R : Type} [CommRing R] {nP nQ nR : Nat}
    (p : Assignment nP) (q : Assignment nQ) (r : Assignment nR)
    (f : MvPolynomial (Fin (nP + nQ + nR)) R) :
    MvPolynomial.eval (boolAssign R (splitAssignPQR (fun i => !p i) r q)) (flipSwapPoly f) =
      MvPolynomial.eval (boolAssign R (splitAssignPQR p q r)) f := by
  let lhs : MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] R :=
    (MvPolynomial.aeval (boolAssign R (splitAssignPQR (fun i => !p i) r q))).comp flipSwapPoly
  let rhs : MvPolynomial (Fin (nP + nQ + nR)) R →ₐ[R] R :=
    MvPolynomial.aeval (boolAssign R (splitAssignPQR p q r))
  change lhs f = rhs f
  have hEq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [lhs, rhs, AlgHom.comp_apply, flipSwapPoly, MvPolynomial.aeval_X]
    by_cases hP : v.val < nP
    · simp only [hP, ↓reduceDIte, map_sub, map_one, MvPolynomial.aeval_X]
      dsimp only [boolAssign]
      rw [splitAssignPQR_varP]
      have hv : splitAssignPQR p q r v = p ⟨v.val, hP⟩ := by
        dsimp only [splitAssignPQR]; simp [hP]
      rw [hv]
      cases p ⟨v.val, hP⟩ <;> simp
    · by_cases hQ : v.val < nP + nQ
      · simp only [hP, hQ, ↓reduceDIte, MvPolynomial.aeval_X]
        dsimp only [boolAssign]
        rw [splitAssignPQR_varR]
        have hv : splitAssignPQR p q r v = q ⟨v.val - nP, by omega⟩ := by
          dsimp only [splitAssignPQR]; simp [hP, hQ]
        rw [hv]
      · simp only [hP, hQ, ↓reduceDIte, MvPolynomial.aeval_X]
        dsimp only [boolAssign]
        rw [splitAssignPQR_varQ]
        have hv : splitAssignPQR p q r v = r ⟨v.val - (nP + nQ), by omega⟩ := by
          dsimp only [splitAssignPQR]; simp [hP, hQ]
        rw [hv]
  rw [hEq]

/-- **Pudlák–Sgall (1997) Monotone `NS_F` → `mSP_F` Interpolation (`IsMonotonePosA` Regime):**
Under `IsMonotonePosA S`, ANY `AlgNSRefutation F S.toAxioms` over ANY `[Field F]` yields an
explicit `MonotoneSpanProgram F nP` of exact linear size `P.size ≤ π.size` accepting `SatA S` and
rejecting `SatB S` (proved via `flipSwapPoly` reduction to `IsMonotoneNegB` + `mspDual`). -/
theorem ns_monotone_feasible_interpolation_posA {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotonePosA S)
    (π : AlgNSRefutation F S.toAxioms) :
    ∃ P : MonotoneSpanProgram F nP,
      P.size ≤ π.size ∧
      (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p) := by
  classical
  -- Construct the dual-swapped split system `S'` with `A' = flipSwapPoly(B)`, `B' = flipSwapPoly(A)`.
  -- Note: `flipSwapPoly` preserves `UsesOnlyPQ`/`UsesOnlyPR` symmetrically and maps `IsMonotonePosA`
  -- into `IsMonotoneNegB`! Even simpler: we run the exact symmetric `ns_monotone_feasible_interpolation_negB`
  -- construction directly on `S.axiomsA` via `evalPartialPR` and dualize with `mspDual`!
  -- Wait: direct symmetric proof on `nsPartA` gives `P_flip` on `fun i => !p i` with `P_flip.size ≤ π.size`
  -- without blowing up `polySize (flipSwapPoly h)` (since `1 - X_i` could double monomial size!).
  let gPolys : Fin S.axiomsA.length → MvPolynomial (Fin (nP + nQ + nR)) F := fun j =>
    π.axPolys[j.val]'(by rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)
  let qSuppG : Fin S.axiomsA.length → Finset (Fin nQ →₀ Nat) := fun j =>
    (gPolys j).support.image projQ
  let qSuppV : Fin nQ → Finset (Fin nQ →₀ Nat) := fun l =>
    (π.boolPolys (varQ nP nQ nR l)).support.image projQ
  let isGated (j : Fin S.axiomsA.length) : Prop :=
    ¬ UsesOnlyQ S.axiomsA[j.val] ∧ S.axiomsA[j.val] ≠ 0
  have hgated_ex : ∀ j : Fin S.axiomsA.length, isGated j →
      ∃ (i : Fin nP) (f' : MvPolynomial (Fin (nP + nQ + nR)) F),
        UsesOnlyQ f' ∧ S.axiomsA[j.val] = (1 - MvPolynomial.X (varP nP nQ nR i)) * f' := by
    intro j hj
    rcases hmono S.axiomsA[j.val] (List.getElem_mem j.isLt) with hQ | hG
    · exact False.elim (hj.1 hQ)
    · exact hG
  let gateVar (j : Fin S.axiomsA.length) (hj : isGated j) : Fin nP :=
    Classical.choose (hgated_ex j hj)
  let gatePoly (j : Fin S.axiomsA.length) (hj : isGated j) : MvPolynomial (Fin (nP + nQ + nR)) F :=
    Classical.choose (Classical.choose_spec (hgated_ex j hj))
  have hgate_spec : ∀ (j : Fin S.axiomsA.length) (hj : isGated j),
      UsesOnlyQ (gatePoly j hj) ∧
      S.axiomsA[j.val] = (1 - MvPolynomial.X (varP nP nQ nR (gateVar j hj))) * gatePoly j hj :=
    fun j hj => Classical.choose_spec (Classical.choose_spec (hgated_ex j hj))
  -- Canonical projection of a `UsesOnlyQ` polynomial into `MvPolynomial (Fin nQ) F`.
  let restrictToQ (f : MvPolynomial (Fin (nP + nQ + nR)) F) : MvPolynomial (Fin nQ) F :=
    evalPartialPR (fun _ => false) (fun _ => false) f
  have hrestrictQ : ∀ (p : Assignment nP) (r : Assignment nR)
      {f : MvPolynomial (Fin (nP + nQ + nR)) F}, UsesOnlyQ f →
      evalPartialPR p r f = restrictToQ f := by
    intro p r f hf
    dsimp only [restrictToQ]
    rw [MvPolynomial.as_sum f, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only [evalPartialPR]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    congr 1
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hvP : v.val < nP
    · have hv : v = varP nP nQ nR ⟨v.val, hvP⟩ := Fin.ext rfl
      rw [hv, (hf m hm).1]; simp
    · by_cases hvQ : v.val < nP + nQ
      · simp [hvP, hvQ]
      · have hv : v = varR nP nQ nR ⟨v.val - (nP + nQ), by omega⟩ :=
          Fin.ext (by dsimp [varR]; omega)
        rw [hv, (hf m hm).2]; simp
  let LitRowIdx := Σ j : {j : Fin S.axiomsA.length // isGated j}, {α : Fin nQ →₀ Nat // α ∈ qSuppG j.1}
  let FreeRowIdx :=
    Σ j : {j : Fin S.axiomsA.length // UsesOnlyQ S.axiomsA[j.val]},
      {α : Fin nQ →₀ Nat // α ∈ qSuppG j.1}
  let BoolRowIdx := Σ l : Fin nQ, {α : Fin nQ →₀ Nat // α ∈ qSuppV l}
  let AlwaysRowIdx := Sum FreeRowIdx BoolRowIdx
  let litPolyQ : LitRowIdx → MvPolynomial (Fin nQ) F := fun idx =>
    MvPolynomial.monomial idx.2.1 (1 : F) * restrictToQ (gatePoly idx.1.1 idx.1.2)
  let alwaysPolyQ : AlwaysRowIdx → MvPolynomial (Fin nQ) F := fun idx =>
    match idx with
    | .inl fidx =>
        MvPolynomial.monomial fidx.2.1 (1 : F) * restrictToQ S.axiomsA[fidx.1.1.val]
    | .inr bidx =>
        MvPolynomial.monomial bidx.2.1 (1 : F) * (MvPolynomial.X bidx.1 ^ 2 - MvPolynomial.X bidx.1)
  let allQMonos : Finset (Fin nQ →₀ Nat) :=
    insert (0 : Fin nQ →₀ Nat)
      ((Finset.univ.biUnion fun idx : LitRowIdx => (litPolyQ idx).support) ∪
       (Finset.univ.biUnion fun idx : AlwaysRowIdx => (alwaysPolyQ idx).support))
  let eLit : Fin (Fintype.card LitRowIdx) ≃ LitRowIdx := (Fintype.equivFin LitRowIdx).symm
  let eAlw : Fin (Fintype.card AlwaysRowIdx) ≃ AlwaysRowIdx := (Fintype.equivFin AlwaysRowIdx).symm
  let eMon : Fin allQMonos.card ≃ allQMonos :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allQMonos)).symm
  let polyToVec (g : MvPolynomial (Fin nQ) F) : Fin allQMonos.card → F :=
    fun col => g.coeff (eMon col).1
  -- Build `Q_flip` accepting `fun i => !p i` whenever `SatB S p`, and rejecting `fun i => !p i`
  -- whenever `SatA S p`. Then `P := mspDual Q_flip` has `P.size = Q_flip.size ≤ π.size` and
  -- accepts `SatA S p` while rejecting `SatB S p`!
  let baseQ : MonotoneSpanProgram F nP :=
    { rows := Fintype.card LitRowIdx
      cols := allQMonos.card
      label := fun r => gateVar (eLit r).1.1 (eLit r).1.2
      mat := fun r => polyToVec (litPolyQ (eLit r))
      target := polyToVec (1 : MvPolynomial (Fin nQ) F) }
  let alwaysMat : Fin (Fintype.card AlwaysRowIdx) → (Fin allQMonos.card → F) :=
    fun j => polyToVec (alwaysPolyQ (eAlw j))
  let Q_flip := mspQuotientAlwaysActive baseQ alwaysMat
  let P := mspDual Q_flip
  have hq := mspQuotientAlwaysActive_spec baseQ alwaysMat
  have hd := mspDual_spec Q_flip
  have hsz : P.size ≤ π.size := by
    rw [hd.1, hq.1]
    dsimp only [baseQ, MonotoneSpanProgram.size, LitRowIdx]
    rw [Fintype.card_sigma]
    have h1 : (∑ j : {j : Fin S.axiomsA.length // isGated j},
        Fintype.card {α : Fin nQ →₀ Nat // α ∈ qSuppG j.1}) ≤
        ∑ j : Fin S.axiomsA.length, polySize (gPolys j) * polySize S.axiomsA[j.val] := by
      have hcard_eq : ∀ j : {j : Fin S.axiomsA.length // isGated j},
          Fintype.card {α : Fin nQ →₀ Nat // α ∈ qSuppG j.1} = (qSuppG j.1).card :=
        fun j => Fintype.card_coe (qSuppG j.1)
      simp_rw [hcard_eq]
      let sG : Finset (Fin S.axiomsA.length) := Finset.univ.filter fun j => isGated j
      rw [← Finset.sum_subtype sG (fun j => by simp [sG]) (f := fun j => (qSuppG j).card)]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      have hgj : isGated j := (Finset.mem_filter.mp hj).2
      have himg : (qSuppG j).card ≤ polySize (gPolys j) := Finset.card_image_le
      have hpos : 1 ≤ polySize S.axiomsA[j.val] := by
        dsimp only [polySize]
        exact Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hgj.2)
      calc
        (qSuppG j).card ≤ polySize (gPolys j) := himg
        _ = polySize (gPolys j) * 1 := (Nat.mul_one _).symm
        _ ≤ polySize (gPolys j) * polySize S.axiomsA[j.val] := Nat.mul_le_mul_left _ hpos
    have h2 : (∑ j : Fin S.axiomsA.length, polySize (gPolys j) * polySize S.axiomsA[j.val]) ≤
        π.size := by
      dsimp only [AlgNSRefutation.size]
      have hsplit := split_toAxioms_sum S π (fun a b => polySize a * polySize b)
      dsimp only [gPolys]
      omega
    exact le_trans h1 h2
  have hExpandPR : ∀ (p : Assignment nP) (r : Assignment nR)
      (h : MvPolynomial (Fin (nP + nQ + nR)) F),
      ∃ coeff : {α : Fin nQ →₀ Nat // α ∈ h.support.image projQ} → F,
        evalPartialPR p r h =
          ∑ α : {α : Fin nQ →₀ Nat // α ∈ h.support.image projQ},
            MvPolynomial.C (coeff α) * MvPolynomial.monomial α.1 (1 : F) := by
    intro p r h
    let cFun : (Fin nQ →₀ Nat) → F := fun α =>
      ∑ m ∈ h.support.filter (fun m => projQ m = α),
        h.coeff m * evalMonoBool F p (projP m) * evalMonoBool F r (projR m)
    refine ⟨fun α => cFun α.1, ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum h, map_sum]
    have h1 : (∑ m ∈ h.support, evalPartialPR p r (MvPolynomial.monomial m (h.coeff m))) =
        ∑ m ∈ h.support,
          MvPolynomial.C (h.coeff m * evalMonoBool F p (projP m) * evalMonoBool F r (projR m)) *
            MvPolynomial.monomial (projQ m) (1 : F) :=
      Finset.sum_congr rfl fun m _ => evalPartialPR_monomial p r m (h.coeff m)
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (t := h.support.image projQ) (g := projQ)
      (fun m hm => Finset.mem_image_of_mem projQ hm)]
    rw [← Finset.sum_coe_sort (h.support.image projQ)]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [cFun]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  -- `Q_flip` accepts `fun i => !p i` whenever `SatB S p`.
  have hQ_acc : ∀ p : Assignment nP, S.SatB p → mspAccepts Q_flip (fun i => !p i) := by
    rintro p ⟨r, hr⟩
    rw [hq.2.2 (fun i => !p i)]
    have hA1 : evalPartialPR p r (nsPartA S π) = 1 := (evalPartialPR_of_satB S π p r hr).2
    let cG : (j : Fin S.axiomsA.length) → {α : Fin nQ →₀ Nat // α ∈ qSuppG j} → F :=
      fun j => Classical.choose (hExpandPR p r (gPolys j))
    have hcG : ∀ j, evalPartialPR p r (gPolys j) =
        ∑ α : {α : Fin nQ →₀ Nat // α ∈ qSuppG j},
          MvPolynomial.C (cG j α) * MvPolynomial.monomial α.1 (1 : F) :=
      fun j => Classical.choose_spec (hExpandPR p r (gPolys j))
    let cV : (l : Fin nQ) → {α : Fin nQ →₀ Nat // α ∈ qSuppV l} → F :=
      fun l => Classical.choose (hExpandPR p r (π.boolPolys (varQ nP nQ nR l)))
    have hcV : ∀ l, evalPartialPR p r (π.boolPolys (varQ nP nQ nR l)) =
        ∑ α : {α : Fin nQ →₀ Nat // α ∈ qSuppV l},
          MvPolynomial.C (cV l α) * MvPolynomial.monomial α.1 (1 : F) :=
      fun l => Classical.choose_spec (hExpandPR p r (π.boolPolys (varQ nP nQ nR l)))
    let coeffLit : Fin (Fintype.card LitRowIdx) → F := fun row =>
      let idx := eLit row
      boolVal F (!(p (gateVar idx.1.1 idx.1.2))) * cG idx.1.1 idx.2
    let coeffAlw : Fin (Fintype.card AlwaysRowIdx) → F := fun j =>
      match eAlw j with
      | .inl fidx => cG fidx.1.1 fidx.2
      | .inr bidx => cV bidx.1 bidx.2
    have hPolyEq :
        (∑ row : Fin (Fintype.card LitRowIdx), MvPolynomial.C (coeffLit row) * litPolyQ (eLit row)) +
        (∑ j : Fin (Fintype.card AlwaysRowIdx), MvPolynomial.C (coeffAlw j) * alwaysPolyQ (eAlw j)) =
        1 := by
      let fAlw : AlwaysRowIdx → MvPolynomial (Fin nQ) F := fun idx =>
        MvPolynomial.C
          (match idx with | .inl fidx => cG fidx.1.1 fidx.2 | .inr bidx => cV bidx.1 bidx.2) *
          alwaysPolyQ idx
      have hAlwComp : (∑ j : Fin (Fintype.card AlwaysRowIdx),
          MvPolynomial.C (coeffAlw j) * alwaysPolyQ (eAlw j)) =
          ∑ idx : AlwaysRowIdx, fAlw idx := by
        rw [← Equiv.sum_comp eAlw fAlw]
      rw [hAlwComp]
      dsimp only [coeffLit, fAlw]
      rw [Equiv.sum_comp eLit (fun idx => MvPolynomial.C
          (boolVal F (!(p (gateVar idx.1.1 idx.1.2))) * cG idx.1.1 idx.2) * litPolyQ idx)]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
      have hLitSum : (∑ j : {j : Fin S.axiomsA.length // isGated j},
          ∑ α : {α : Fin nQ →₀ Nat // α ∈ qSuppG j.1},
            MvPolynomial.C (boolVal F (!(p (gateVar j.1 j.2))) * cG j.1 α) *
              litPolyQ ⟨j, α⟩) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin S.axiomsA.length => isGated j),
            evalPartialPR p r (gPolys j * S.axiomsA[j.val]) := by
        rw [Finset.sum_subtype (p := isGated)
          (Finset.univ.filter fun j : Fin S.axiomsA.length => isGated j)
          (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (f := fun j => evalPartialPR p r (gPolys j * S.axiomsA[j.val]))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgs := hgate_spec j.1 j.2
        rw [hgs.2, map_mul, map_mul, hrestrictQ p r hgs.1, hcG j.1]
        have hX : evalPartialPR p r (1 - MvPolynomial.X (varP nP nQ nR (gateVar j.1 j.2))) =
            MvPolynomial.C (boolVal F (!(p (gateVar j.1 j.2)))) := by
          rw [map_sub, map_one]
          simp only [evalPartialPR, MvPolynomial.aeval_X, varP, (gateVar j.1 j.2).isLt, ↓reduceDIte,
            Fin.eta]
          cases p (gateVar j.1 j.2) <;> simp [boolVal]
        rw [hX, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [litPolyQ]
        rw [map_mul]
        ring
      have hFreeSum : (∑ j : {j : Fin S.axiomsA.length // UsesOnlyQ S.axiomsA[j.val]},
          ∑ α : {α : Fin nQ →₀ Nat // α ∈ qSuppG j.1},
            MvPolynomial.C (cG j.1 α) * alwaysPolyQ (.inl ⟨j, α⟩)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin S.axiomsA.length => UsesOnlyQ S.axiomsA[j.val]),
            evalPartialPR p r (gPolys j * S.axiomsA[j.val]) := by
        rw [Finset.sum_subtype (p := fun j : Fin S.axiomsA.length => UsesOnlyQ S.axiomsA[j.val])
          (Finset.univ.filter fun j : Fin S.axiomsA.length => UsesOnlyQ S.axiomsA[j.val])
          (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (f := fun j => evalPartialPR p r (gPolys j * S.axiomsA[j.val]))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hrestrictQ p r j.2, hcG j.1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [alwaysPolyQ]
        ring
      have hBoolSum : (∑ l : Fin nQ,
          ∑ α : {α : Fin nQ →₀ Nat // α ∈ qSuppV l},
            MvPolynomial.C (cV l α) * alwaysPolyQ (.inr ⟨l, α⟩)) =
          ∑ l : Fin nQ,
            evalPartialPR p r (π.boolPolys (varQ nP nQ nR l) *
              (MvPolynomial.X (varQ nP nQ nR l) ^ 2 - MvPolynomial.X (varQ nP nQ nR l))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, hcV l, Finset.sum_mul]
        have hXQ : evalPartialPR p r (MvPolynomial.X (varQ nP nQ nR l) ^ 2 -
            MvPolynomial.X (varQ nP nQ nR l)) =
            (MvPolynomial.X l : MvPolynomial (Fin nQ) F) ^ 2 - MvPolynomial.X l := by
          have h1 : ¬ (nP + l.val < nP) := by omega
          have h2 : nP + l.val < nP + nQ := by omega
          simp [evalPartialPR, varQ, h1, h2]
        rw [hXQ]
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [alwaysPolyQ]
        ring
      have hAxAll :
          (∑ j ∈ Finset.univ.filter (fun j : Fin S.axiomsA.length => isGated j),
            evalPartialPR p r (gPolys j * S.axiomsA[j.val])) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin S.axiomsA.length => UsesOnlyQ S.axiomsA[j.val]),
            evalPartialPR p r (gPolys j * S.axiomsA[j.val])) =
          ∑ j : Fin S.axiomsA.length, evalPartialPR p r (gPolys j * S.axiomsA[j.val]) := by
        have hdisj : Disjoint
            (Finset.univ.filter fun j : Fin S.axiomsA.length => isGated j)
            (Finset.univ.filter fun j : Fin S.axiomsA.length => UsesOnlyQ S.axiomsA[j.val]) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact (Finset.mem_filter.mp hj1).2.1 (Finset.mem_filter.mp hj2).2
        rw [← Finset.sum_union hdisj]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
        have hnot1 : ¬ isGated j := fun hg =>
          hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hg⟩))
        have hnot2 : ¬ UsesOnlyQ S.axiomsA[j.val] := fun hq' =>
          hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq'⟩))
        have hzero : S.axiomsA[j.val] = 0 := by
          by_contra hne
          exact hnot1 ⟨hnot2, hne⟩
        rw [hzero, mul_zero, map_zero]
      rw [hLitSum, hFreeSum, hBoolSum, ← add_assoc, hAxAll, ← hA1]
      dsimp only [nsPartA, gPolys]
      rw [map_add, map_sum, map_sum]
    refine ⟨coeffLit, coeffAlw, ?_, ?_⟩
    · intro row hf
      dsimp only [coeffLit, baseQ] at hf ⊢
      simp [hf, boolVal]
    · intro col
      have hcol := congrArg (fun g : MvPolynomial (Fin nQ) F => g.coeff (eMon col).1) hPolyEq
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul] at hcol
      exact hcol
  -- `Q_flip` rejects `fun i => !p i` whenever `SatA S p`.
  have hQ_rej : ∀ p : Assignment nP, S.SatA p → ¬ mspAccepts Q_flip (fun i => !p i) := by
    rintro p ⟨q, hq_sat⟩ hacc
    rw [hq.2.2 (fun i => !p i)] at hacc
    obtain ⟨c, b, hsupp, hspan⟩ := hacc
    let w : Fin allQMonos.card → F := fun col => evalMonoBool F q (eMon col).1
    have hdot_poly : ∀ g : MvPolynomial (Fin nQ) F, g.support ⊆ allQMonos →
        vecDot (polyToVec g) w = MvPolynomial.eval (boolAssign F q) g := by
      intro g hg
      unfold vecDot polyToVec w
      rw [MvPolynomial.eval_eq, Equiv.sum_comp eMon (fun μ => g.coeff μ.1 * evalMonoBool F q μ.1),
        Finset.sum_coe_sort allQMonos (fun μ => g.coeff μ * evalMonoBool F q μ),
        ← Finset.sum_subset hg (fun μ _ hns => by
          rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul])]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [evalMonoBool_eq_prod_support]
    have hdot_tgt : vecDot baseQ.target w = 1 := by
      have hsub : (1 : MvPolynomial (Fin nQ) F).support ⊆ allQMonos := fun μ hμ =>
        Finset.mem_insert.mpr (Or.inl (mem_support_one_eq_zero hμ))
      simpa [baseQ] using hdot_poly 1 hsub
    have hdot_lit : ∀ i : Fin baseQ.rows, (!p (baseQ.label i)) = true →
        vecDot (baseQ.mat i) w = 0 := by
      intro i hnp_true
      let idx := eLit i
      have hsub : (litPolyQ idx).support ⊆ allQMonos := fun μ hμ =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hμ⟩))
      change vecDot (polyToVec (litPolyQ idx)) w = 0
      rw [hdot_poly (litPolyQ idx) hsub]
      dsimp only [litPolyQ]
      rw [map_mul]
      have hgs := hgate_spec idx.1.1 idx.1.2
      have hev0 : MvPolynomial.eval (boolAssign F q) (restrictToQ (gatePoly idx.1.1 idx.1.2)) = 0 := by
        rw [← hrestrictQ p (fun _ => false) hgs.1, eval_evalPartialPR]
        have hax0 := hq_sat S.axiomsA[idx.1.1.val] (List.getElem_mem idx.1.1.isLt)
        rw [hgs.2, map_mul, map_sub, map_one, MvPolynomial.eval_X] at hax0
        have hp0 : boolAssign F (splitAssignPQR p q (fun _ => false))
            (varP nP nQ nR (gateVar idx.1.1 idx.1.2)) = 0 := by
          dsimp only [baseQ] at hnp_true
          have hpf : p (gateVar idx.1.1 idx.1.2) = false := by
            cases hp : p (gateVar idx.1.1 idx.1.2) <;> simp_all [idx]
          simp [boolAssign, hpf]
        rw [hp0, sub_zero, one_mul] at hax0
        exact hax0
      rw [hev0, mul_zero]
    have hdot_alw : ∀ j : Fin (Fintype.card AlwaysRowIdx), vecDot (alwaysMat j) w = 0 := by
      intro j
      let idx := eAlw j
      have hsub : (alwaysPolyQ idx).support ⊆ allQMonos := fun μ hμ =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hμ⟩))
      change vecDot (polyToVec (alwaysPolyQ idx)) w = 0
      rw [hdot_poly (alwaysPolyQ idx) hsub]
      cases hidx : idx with
      | inl fidx =>
          dsimp only [alwaysPolyQ]
          rw [map_mul, ← hrestrictQ p (fun _ => false) fidx.1.2,
            eval_evalPartialPR, hq_sat _ (List.getElem_mem fidx.1.1.isLt), mul_zero]
      | inr bidx =>
          dsimp only [alwaysPolyQ]
          rw [map_mul, eval_boolAxiom, mul_zero]
    have hcontra : (1 : F) = 0 := by
      rw [← hdot_tgt]
      unfold vecDot
      have h1 : (∑ col : Fin allQMonos.card, baseQ.target col * w col) =
          ∑ col : Fin allQMonos.card,
            ((∑ i : Fin baseQ.rows, c i * baseQ.mat i col) +
             (∑ j : Fin (Fintype.card AlwaysRowIdx), b j * alwaysMat j col)) * w col :=
        Finset.sum_congr rfl fun col _ => by rw [hspan col]
      rw [h1]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      have hswapA : (∑ col : Fin allQMonos.card, ∑ i : Fin baseQ.rows,
          c i * (baseQ.mat i col * w col)) =
          ∑ i : Fin baseQ.rows, ∑ col : Fin allQMonos.card, c i * (baseQ.mat i col * w col) :=
        Finset.sum_comm
      have hswapB : (∑ col : Fin allQMonos.card, ∑ j : Fin (Fintype.card AlwaysRowIdx),
          b j * (alwaysMat j col * w col)) =
          ∑ j : Fin (Fintype.card AlwaysRowIdx),
            ∑ col : Fin allQMonos.card, b j * (alwaysMat j col * w col) :=
        Finset.sum_comm
      rw [hswapA, hswapB]
      have hA0 : (∑ i : Fin baseQ.rows, ∑ col : Fin allQMonos.card, c i * (baseQ.mat i col * w col)) =
          0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum]
        cases hact : (!p (baseQ.label i)) with
        | false => rw [hsupp i hact, zero_mul]
        | true =>
            have h0 := hdot_lit i hact
            unfold vecDot at h0
            rw [h0, mul_zero]
      have hB0 : (∑ j : Fin (Fintype.card AlwaysRowIdx),
          ∑ col : Fin allQMonos.card, b j * (alwaysMat j col * w col)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum]
        have h0 := hdot_alw j
        unfold vecDot at h0
        rw [h0, mul_zero]
      rw [hA0, hB0, add_zero]
    exact one_ne_zero hcontra
  refine ⟨P, hsz, fun p hA => (hd.2 p).mpr (hQ_rej p hA),
    fun p hB hacc => ((hd.2 p).mp hacc) (hQ_acc p hB)⟩

/-- **Unified Symmetric Pudlák–Sgall (1997) Monotone `NS_F` → `mSP_F` Interpolation Theorem
(`ns_monotone_feasible_interpolation_mSP`):**
Under EITHER `IsMonotoneNegB S` OR `IsMonotonePosA S`, ANY `AlgNSRefutation F S.toAxioms` over ANY
field `F` (of arbitrary characteristic!) yields an explicit `MonotoneSpanProgram F nP` of exact
linear size `P.size ≤ π.size` separating `SatA S` from `SatB S`. -/
theorem ns_monotone_feasible_interpolation_mSP {F : Type} [Field F] {nP nQ nR : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneNegB S ∨ IsMonotonePosA S)
    (π : AlgNSRefutation F S.toAxioms) :
    ∃ P : MonotoneSpanProgram F nP,
      P.size ≤ π.size ∧
      (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p) := by
  rcases hmono with hB | hA
  · exact ns_monotone_feasible_interpolation_negB S hB π
  · exact ns_monotone_feasible_interpolation_posA S hA π

/-- **Multi-Variable Monotone `NS_F` → `mSP_F` Interpolation (`ns_monotone_multi_feasible_interpolation`):**
When each `B`-axiom has the form `(∏ i ∈ s_k, X (varP i)) * e'_k(R)` with `s_k.length ≤ dB`,
positive telescoping chains compile any `AlgNSRefutation F S.toAxioms` into a
`MonotoneSpanProgram F nP` of size `≤ dB * π.size` separating `SatA S` from `SatB S`. -/
theorem ns_monotone_multi_feasible_interpolation {F : Type} [Field F] {nP nQ nR dB : Nat}
    (S : SplitPolySystem F nP nQ nR) (hmono : IsMonotoneMultiNegB S dB)
    (π : AlgNSRefutation F S.toAxioms) :
    ∃ P : MonotoneSpanProgram F nP,
      P.size ≤ dB * π.size ∧
      (∀ p : Assignment nP, S.SatA p → mspAccepts P p) ∧
      (∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p) := by
  classical
  let hPolys : Fin S.axiomsB.length → MvPolynomial (Fin (nP + nQ + nR)) F := fun k =>
    π.axPolys[S.axiomsA.length + k.val]'(by
      rw [π.axLen, SplitPolySystem.toAxioms, List.length_append]; omega)
  let rSuppH : Fin S.axiomsB.length → Finset (Fin nR →₀ Nat) := fun k =>
    (hPolys k).support.image projR
  let rSuppW : Fin nR → Finset (Fin nR →₀ Nat) := fun l =>
    (π.boolPolys (varR nP nQ nR l)).support.image projR
  let gateList (k : Fin S.axiomsB.length) : List (Fin nP) :=
    Classical.choose (hmono S.axiomsB[k.val] (List.getElem_mem k.isLt))
  let gatePoly (k : Fin S.axiomsB.length) : MvPolynomial (Fin (nP + nQ + nR)) F :=
    Classical.choose (Classical.choose_spec (hmono S.axiomsB[k.val] (List.getElem_mem k.isLt)))
  have hgate_spec : ∀ k : Fin S.axiomsB.length,
      (gateList k).length ≤ dB ∧ UsesOnlyR (gatePoly k) ∧
      S.axiomsB[k.val] =
        ((gateList k).map fun i => MvPolynomial.X (varP nP nQ nR i)).prod * gatePoly k :=
    fun k => Classical.choose_spec (Classical.choose_spec
      (hmono S.axiomsB[k.val] (List.getElem_mem k.isLt)))
  let isActiveMulti (k : Fin S.axiomsB.length) : Prop :=
    0 < (gateList k).length ∧ S.axiomsB[k.val] ≠ 0
  -- A gated pair `(k, β)` with `len = (gateList k).length ≥ 1` creates `len` positive literal rows
  -- and `len - 1` private telescoping auxiliary columns!
  let GatedPair :=
    Σ k : {k : Fin S.axiomsB.length // isActiveMulti k}, {β : Fin nR →₀ Nat // β ∈ rSuppH k.1}
  let LitRowIdx := Σ gp : GatedPair, Fin (gateList gp.1.1).length
  let AuxColIdx := Σ gp : GatedPair, Fin ((gateList gp.1.1).length - 1)
  let FreeRowIdx :=
    Σ k : {k : Fin S.axiomsB.length // (gateList k).length = 0},
      {β : Fin nR →₀ Nat // β ∈ rSuppH k.1}
  let BoolRowIdx := Σ l : Fin nR, {β : Fin nR →₀ Nat // β ∈ rSuppW l}
  let AlwaysRowIdx := Sum FreeRowIdx BoolRowIdx
  let gpPolyR : GatedPair → MvPolynomial (Fin nR) F := fun gp =>
    MvPolynomial.monomial gp.2.1 (1 : F) * restrictToR (gatePoly gp.1.1)
  let alwaysPolyR : AlwaysRowIdx → MvPolynomial (Fin nR) F := fun idx =>
    match idx with
    | .inl fidx =>
        MvPolynomial.monomial fidx.2.1 (1 : F) * restrictToR (gatePoly fidx.1.1)
    | .inr bidx =>
        MvPolynomial.monomial bidx.2.1 (1 : F) * (MvPolynomial.X bidx.1 ^ 2 - MvPolynomial.X bidx.1)
  let allRMonos : Finset (Fin nR →₀ Nat) :=
    insert (0 : Fin nR →₀ Nat)
      ((Finset.univ.biUnion fun gp : GatedPair => (gpPolyR gp).support) ∪
       (Finset.univ.biUnion fun idx : AlwaysRowIdx => (alwaysPolyR idx).support))
  let eLit : Fin (Fintype.card LitRowIdx) ≃ LitRowIdx := (Fintype.equivFin LitRowIdx).symm
  let eAlw : Fin (Fintype.card AlwaysRowIdx) ≃ AlwaysRowIdx := (Fintype.equivFin AlwaysRowIdx).symm
  let eMon : Fin allRMonos.card ≃ allRMonos :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allRMonos)).symm
  let eAux : Fin (Fintype.card AuxColIdx) ≃ AuxColIdx := (Fintype.equivFin AuxColIdx).symm
  -- Total columns: `allRMonos.card + Fintype.card AuxColIdx`.
  -- For a gated pair `gp` of length `L ≥ 1`:
  --   * Row `t : Fin L` has label `(gateList gp.1.1)[t]`.
  --   * On main columns (`col < allRMonos.card`): `(gpPolyR gp).coeff` ONLY at `t.val + 1 = L`, else `0`.
  --   * On aux column `(gp', s)` (`s < L - 1`): `+1` if `gp' = gp ∧ t.val = s`,
  --     `-1` if `gp' = gp ∧ t.val = s + 1`, else `0`!
  let baseP : MonotoneSpanProgram F nP :=
    { rows := Fintype.card LitRowIdx
      cols := allRMonos.card + Fintype.card AuxColIdx
      label := fun r =>
        let lr := eLit r
        (gateList lr.1.1.1).get lr.2
      mat := fun r col =>
        let lr := eLit r
        if hcol : col.val < allRMonos.card then
          if lr.2.val + 1 = (gateList lr.1.1.1).length then
            (gpPolyR lr.1).coeff (eMon ⟨col.val, hcol⟩).1
          else 0
        else
          let ac := eAux ⟨col.val - allRMonos.card, by omega⟩
          if ac.1 = lr.1 then
            if lr.2.val = ac.2.val then 1
            else if lr.2.val = ac.2.val + 1 then -1
            else 0
          else 0
      target := fun col =>
        if hcol : col.val < allRMonos.card then
          (1 : MvPolynomial (Fin nR) F).coeff (eMon ⟨col.val, hcol⟩).1
        else 0 }
  let alwaysMat : Fin (Fintype.card AlwaysRowIdx) →
      (Fin (allRMonos.card + Fintype.card AuxColIdx) → F) := fun j col =>
    if hcol : col.val < allRMonos.card then
      (alwaysPolyR (eAlw j)).coeff (eMon ⟨col.val, hcol⟩).1
    else 0
  let P := mspQuotientAlwaysActive baseP alwaysMat
  have hq := mspQuotientAlwaysActive_spec baseP alwaysMat
  -- Exact size bound: `P.size ≤ dB * π.size`!
  have hsz : P.size ≤ dB * π.size := by
    rw [hq.1]
    dsimp only [baseP, MonotoneSpanProgram.size, LitRowIdx, GatedPair]
    rw [Fintype.card_sigma, Fintype.sum_sigma]
    have h1 : (∑ k : {k : Fin S.axiomsB.length // isActiveMulti k},
        ∑ _β : {β : Fin nR →₀ Nat // β ∈ rSuppH k.1},
          Fintype.card (Fin (gateList k.1).length)) ≤
        dB * ∑ k : Fin S.axiomsB.length, polySize (hPolys k) * polySize S.axiomsB[k.val] := by
      simp_rw [Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      let sG : Finset (Fin S.axiomsB.length) := Finset.univ.filter fun k => isActiveMulti k
      rw [← Finset.sum_subtype sG (fun k => by simp [sG])
        (f := fun k => (rSuppH k).card * (gateList k).length)]
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      have hgk : isActiveMulti k := (Finset.mem_filter.mp hk).2
      have hlen : (gateList k).length ≤ dB := (hgate_spec k).1
      have himg : (rSuppH k).card ≤ polySize (hPolys k) := Finset.card_image_le
      have hpos : 1 ≤ polySize S.axiomsB[k.val] :=
        Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hgk.2)
      calc
        (rSuppH k).card * (gateList k).length
            ≤ polySize (hPolys k) * dB := Nat.mul_le_mul himg hlen
        _ = dB * polySize (hPolys k) := Nat.mul_comm _ _
        _ = dB * (polySize (hPolys k) * 1) := by rw [Nat.mul_one]
        _ ≤ dB * (polySize (hPolys k) * polySize S.axiomsB[k.val]) :=
          Nat.mul_le_mul_left dB (Nat.mul_le_mul_left _ hpos)
    have h2 : (∑ k : Fin S.axiomsB.length, polySize (hPolys k) * polySize S.axiomsB[k.val]) ≤
        π.size := by
      dsimp only [AlgNSRefutation.size]
      have hsplit := split_toAxioms_sum S π (fun a b => polySize a * polySize b)
      dsimp only [hPolys]
      omega
    exact le_trans h1 (Nat.mul_le_mul_left dB h2)
  -- Helper: `evalPartialPQ p q` of a list product of `X (varP i)`.
  have hListProdPQ : ∀ (p : Assignment nP) (q : Assignment nQ) (l : List (Fin nP)),
      evalPartialPQ p q (l.map fun i => MvPolynomial.X (varP nP nQ nR i)).prod =
        MvPolynomial.C (if l.all (fun i => p i) then (1 : F) else 0) := by
    intro p q l
    induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, ih, List.all_cons]
        have ha : evalPartialPQ p q (MvPolynomial.X (varP nP nQ nR a)) =
            MvPolynomial.C (boolVal F (p a)) := by
          simp [evalPartialPQ, varP, a.isLt]
        rw [ha, ← map_mul]
        refine congrArg MvPolynomial.C ?_
        by_cases h1 : p a = true <;> by_cases h2 : as.all (fun i => p i) = true <;>
          simp [h1, h2, boolVal]
  have hExpandPQ : ∀ (p : Assignment nP) (q : Assignment nQ)
      (h : MvPolynomial (Fin (nP + nQ + nR)) F),
      ∃ coeff : {β : Fin nR →₀ Nat // β ∈ h.support.image projR} → F,
        evalPartialPQ p q h =
          ∑ β : {β : Fin nR →₀ Nat // β ∈ h.support.image projR},
            MvPolynomial.C (coeff β) * MvPolynomial.monomial β.1 (1 : F) := by
    intro p q h
    let cFun : (Fin nR →₀ Nat) → F := fun β =>
      ∑ m ∈ h.support.filter (fun m => projR m = β),
        h.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)
    refine ⟨fun β => cFun β.1, ?_⟩
    conv_lhs => rw [MvPolynomial.as_sum h, map_sum]
    have h1 : (∑ m ∈ h.support, evalPartialPQ p q (MvPolynomial.monomial m (h.coeff m))) =
        ∑ m ∈ h.support,
          MvPolynomial.C (h.coeff m * evalMonoBool F p (projP m) * evalMonoBool F q (projQ m)) *
            MvPolynomial.monomial (projR m) (1 : F) :=
      Finset.sum_congr rfl fun m _ => evalPartialPQ_monomial p q m (h.coeff m)
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (t := h.support.image projR) (g := projR)
      (fun m hm => Finset.mem_image_of_mem projR hm)]
    rw [← Finset.sum_coe_sort (h.support.image projR)]
    refine Finset.sum_congr rfl fun β _ => ?_
    dsimp only [cFun]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  -- Proof of Acceptance on `SatA S p`:
  have hAcc : ∀ p : Assignment nP, S.SatA p → mspAccepts P p := by
    rintro p ⟨q, hq_sat⟩
    rw [hq.2.2 p]
    have hB1 : evalPartialPQ p q (nsPartB S π) = 1 := (evalPartialPQ_of_satA S π p q hq_sat).2
    let cH : (k : Fin S.axiomsB.length) → {β : Fin nR →₀ Nat // β ∈ rSuppH k} → F :=
      fun k => Classical.choose (hExpandPQ p q (hPolys k))
    have hcH : ∀ k, evalPartialPQ p q (hPolys k) =
        ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppH k},
          MvPolynomial.C (cH k β) * MvPolynomial.monomial β.1 (1 : F) :=
      fun k => Classical.choose_spec (hExpandPQ p q (hPolys k))
    let cW : (l : Fin nR) → {β : Fin nR →₀ Nat // β ∈ rSuppW l} → F :=
      fun l => Classical.choose (hExpandPQ p q (π.boolPolys (varR nP nQ nR l)))
    have hcW : ∀ l, evalPartialPQ p q (π.boolPolys (varR nP nQ nR l)) =
        ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppW l},
          MvPolynomial.C (cW l β) * MvPolynomial.monomial β.1 (1 : F) :=
      fun l => Classical.choose_spec (hExpandPQ p q (π.boolPolys (varR nP nQ nR l)))
    -- Put uniform weight `(if (gateList k).all p then cH k β else 0)` on ALL `L` rows of `gp`:
    -- telescoping cancels every aux column (`c - c = 0`), while the last row contributes `c * gpPolyR`!
    let gpWeight (gp : GatedPair) : F :=
      if (gateList gp.1.1).all (fun i => p i) then cH gp.1.1 gp.2 else 0
    let coeffLit : Fin (Fintype.card LitRowIdx) → F := fun r => gpWeight (eLit r).1
    let coeffAlw : Fin (Fintype.card AlwaysRowIdx) → F := fun j =>
      match eAlw j with
      | .inl fidx => cH fidx.1.1 fidx.2
      | .inr bidx => cW bidx.1 bidx.2
    refine ⟨coeffLit, coeffAlw, ?_, ?_⟩
    · intro r hf
      dsimp only [coeffLit, gpWeight, baseP] at hf ⊢
      have hall : (gateList (eLit r).1.1.1).all (fun i => p i) = false := by
        rw [List.all_eq_false]
        exact ⟨(gateList (eLit r).1.1.1).get (eLit r).2,
          List.get_mem _ _, by rw [hf]; decide⟩
      simp [hall]
    · intro col
      by_cases hcol : col.val < allRMonos.card
      · -- Main `R`-monomial column: sum of literal rows collapses to `∑ gp, gpWeight gp * gpPolyR gp`.
        have hLitMain : (∑ r : Fin (Fintype.card LitRowIdx), coeffLit r * baseP.mat r col) =
            ∑ gp : GatedPair, gpWeight gp * (gpPolyR gp).coeff (eMon ⟨col.val, hcol⟩).1 := by
          have hrew : (∑ r : Fin (Fintype.card LitRowIdx), coeffLit r * baseP.mat r col) =
              ∑ lr : LitRowIdx, gpWeight lr.1 *
                (if lr.2.val + 1 = (gateList lr.1.1.1).length then
                  (gpPolyR lr.1).coeff (eMon ⟨col.val, hcol⟩).1
                 else 0) := by
            rw [← Equiv.sum_comp eLit]
            refine Finset.sum_congr rfl fun r _ => by simp [coeffLit, baseP, hcol]
          rw [hrew, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun gp _ => ?_
          have hLpos : 0 < (gateList gp.1.1).length := gp.1.2.1
          let lastIdx : Fin (gateList gp.1.1).length := ⟨(gateList gp.1.1).length - 1, by omega⟩
          rw [Finset.sum_eq_single lastIdx]
          · have hlast : lastIdx.val + 1 = (gateList gp.1.1).length := by dsimp [lastIdx]; omega
            simp [hlast]
          · intro t _ hne
            have hne' : ¬ (t.val + 1 = (gateList gp.1.1).length) := by
              intro heq; exact hne (Fin.ext (by dsimp [lastIdx]; omega))
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ lastIdx) h
        -- Show polynomial identity `(∑ gp, C (gpWeight gp) * gpPolyR gp) + (∑ j, C (coeffAlw j) * alwaysPolyR) = 1`.
        have hPolyEq :
            (∑ gp : GatedPair, MvPolynomial.C (gpWeight gp) * gpPolyR gp) +
            (∑ j : Fin (Fintype.card AlwaysRowIdx),
              MvPolynomial.C (coeffAlw j) * alwaysPolyR (eAlw j)) = 1 := by
          let fAlw : AlwaysRowIdx → MvPolynomial (Fin nR) F := fun idx =>
            MvPolynomial.C
              (match idx with | .inl fidx => cH fidx.1.1 fidx.2 | .inr bidx => cW bidx.1 bidx.2) *
              alwaysPolyR idx
          have hAlwComp : (∑ j : Fin (Fintype.card AlwaysRowIdx),
              MvPolynomial.C (coeffAlw j) * alwaysPolyR (eAlw j)) =
              ∑ idx : AlwaysRowIdx, fAlw idx := by
            rw [← Equiv.sum_comp eAlw fAlw]
          rw [hAlwComp]
          dsimp only [fAlw]
          rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
          have hGated : (∑ k : {k : Fin S.axiomsB.length // isActiveMulti k},
              ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppH k.1},
                MvPolynomial.C (gpWeight ⟨k, β⟩) * gpPolyR ⟨k, β⟩) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => isActiveMulti k),
                evalPartialPQ p q (hPolys k * S.axiomsB[k.val]) := by
            rw [Finset.sum_subtype (p := isActiveMulti)
              (Finset.univ.filter fun k : Fin S.axiomsB.length => isActiveMulti k)
              (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
              (f := fun k => evalPartialPQ p q (hPolys k * S.axiomsB[k.val]))]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hgs := hgate_spec k.1
            rw [hgs.2.2, map_mul, map_mul, hListProdPQ p q (gateList k.1),
              evalPartialPQ_eq_restrictToR p q hgs.2.1, hcH k.1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => ?_
            dsimp only [gpWeight, gpPolyR]
            by_cases hall : (gateList k.1).all (fun i => p i) = true
            · simp only [hall, ↓reduceIte, map_one, one_mul]
              ring
            · simp only [hall, Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul, mul_zero]
          have hFree : (∑ k : {k : Fin S.axiomsB.length // (gateList k).length = 0},
              ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppH k.1},
                MvPolynomial.C (cH k.1 β) * alwaysPolyR (.inl ⟨k, β⟩)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => (gateList k).length = 0),
                evalPartialPQ p q (hPolys k * S.axiomsB[k.val]) := by
            rw [Finset.sum_subtype (p := fun k : Fin S.axiomsB.length => (gateList k).length = 0)
              (Finset.univ.filter fun k : Fin S.axiomsB.length => (gateList k).length = 0)
              (fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
              (f := fun k => evalPartialPQ p q (hPolys k * S.axiomsB[k.val]))]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hgs := hgate_spec k.1
            have hnil : gateList k.1 = [] := List.eq_nil_of_length_eq_zero k.2
            rw [hgs.2.2, hnil]
            simp only [List.map_nil, List.prod_nil, one_mul, map_mul,
              evalPartialPQ_eq_restrictToR p q hgs.2.1, hcH k.1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ => ?_
            dsimp only [alwaysPolyR]; ring
          have hBool : (∑ l : Fin nR,
              ∑ β : {β : Fin nR →₀ Nat // β ∈ rSuppW l},
                MvPolynomial.C (cW l β) * alwaysPolyR (.inr ⟨l, β⟩)) =
              ∑ l : Fin nR,
                evalPartialPQ p q (π.boolPolys (varR nP nQ nR l) *
                  (MvPolynomial.X (varR nP nQ nR l) ^ 2 - MvPolynomial.X (varR nP nQ nR l))) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_mul, hcW l, Finset.sum_mul]
            have hXR : evalPartialPQ p q (MvPolynomial.X (varR nP nQ nR l) ^ 2 -
                MvPolynomial.X (varR nP nQ nR l)) =
                (MvPolynomial.X l : MvPolynomial (Fin nR) F) ^ 2 - MvPolynomial.X l := by
              have h1 : ¬ (nP + nQ + l.val < nP) := by omega
              have h2 : ¬ (nP + nQ + l.val < nP + nQ) := by omega
              simp [evalPartialPQ, varR, h1, h2]
            rw [hXR]
            refine Finset.sum_congr rfl fun β _ => ?_
            dsimp only [alwaysPolyR]; ring
          have hAxAll :
              (∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => isActiveMulti k),
                evalPartialPQ p q (hPolys k * S.axiomsB[k.val])) +
              (∑ k ∈ Finset.univ.filter (fun k : Fin S.axiomsB.length => (gateList k).length = 0),
                evalPartialPQ p q (hPolys k * S.axiomsB[k.val])) =
              ∑ k : Fin S.axiomsB.length, evalPartialPQ p q (hPolys k * S.axiomsB[k.val]) := by
            have hdisj : Disjoint
                (Finset.univ.filter fun k : Fin S.axiomsB.length => isActiveMulti k)
                (Finset.univ.filter fun k : Fin S.axiomsB.length => (gateList k).length = 0) := by
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              have h1 := (Finset.mem_filter.mp hk1).2.1
              have h2 := (Finset.mem_filter.mp hk2).2
              omega
            rw [← Finset.sum_union hdisj]
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
            have hnot1 : ¬ isActiveMulti k := fun h =>
              hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
            have hnot2 : (gateList k).length ≠ 0 := fun h =>
              hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
            have hzero : S.axiomsB[k.val] = 0 := by
              by_contra hne
              exact hnot1 ⟨Nat.pos_of_ne_zero hnot2, hne⟩
            rw [hzero, mul_zero, map_zero]
          rw [hGated, hFree, hBool, ← add_assoc, hAxAll, ← hB1]
          dsimp only [nsPartB, hPolys]
          rw [map_add, map_sum, map_sum]
        have hcol_eq := congrArg (fun g : MvPolynomial (Fin nR) F => g.coeff (eMon ⟨col.val, hcol⟩).1)
          hPolyEq
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul] at hcol_eq
        rw [hLitMain]
        have hAlwMain : (∑ j : Fin (Fintype.card AlwaysRowIdx), coeffAlw j * alwaysMat j col) =
            ∑ j : Fin (Fintype.card AlwaysRowIdx),
              coeffAlw j * (alwaysPolyR (eAlw j)).coeff (eMon ⟨col.val, hcol⟩).1 :=
          Finset.sum_congr rfl fun j _ => by simp [alwaysMat, hcol]
        rw [hAlwMain]
        simpa [baseP, hcol] using hcol_eq
      · -- Auxiliary telescoping column `ac = (gp0, s)`: cancels to `gpWeight gp0 - gpWeight gp0 = 0`!
        let ac : AuxColIdx := eAux ⟨col.val - allRMonos.card, by
          have := col.isLt; dsimp [baseP] at this; omega⟩
        have hAlw0 : (∑ j : Fin (Fintype.card AlwaysRowIdx), coeffAlw j * alwaysMat j col) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [alwaysMat, hcol]
        rw [hAlw0, add_zero]
        have hLitAux : (∑ r : Fin (Fintype.card LitRowIdx), coeffLit r * baseP.mat r col) = 0 := by
          have hrew : (∑ r : Fin (Fintype.card LitRowIdx), coeffLit r * baseP.mat r col) =
              ∑ lr : LitRowIdx,
                gpWeight lr.1 *
                  (if ac.1 = lr.1 then
                    if lr.2.val = ac.2.val then (1 : F)
                    else if lr.2.val = ac.2.val + 1 then -1
                    else 0
                   else 0) := by
            rw [← Equiv.sum_comp eLit]
            refine Finset.sum_congr rfl fun r _ => by simp [coeffLit, baseP, hcol, ac]
          rw [hrew, Fintype.sum_sigma, Finset.sum_eq_single ac.1]
          · let t0 : Fin (gateList ac.1.1.1).length := ⟨ac.2.val, by have := ac.2.isLt; omega⟩
            let t1 : Fin (gateList ac.1.1.1).length := ⟨ac.2.val + 1, by have := ac.2.isLt; omega⟩
            have hne01 : t0 ≠ t1 := fun h => by
              have := congrArg Fin.val h; dsimp [t0, t1] at this; omega
            have hsub : (∑ t : Fin (gateList ac.1.1.1).length,
                gpWeight ac.1 *
                  (if ac.1 = ac.1 then
                    if t.val = ac.2.val then (1 : F)
                    else if t.val = ac.2.val + 1 then -1
                    else 0
                   else 0)) =
                ∑ t ∈ ({t0, t1} : Finset (Fin (gateList ac.1.1.1).length)),
                  gpWeight ac.1 *
                    (if t.val = ac.2.val then (1 : F)
                     else if t.val = ac.2.val + 1 then -1
                     else 0) := by
              rw [← Finset.sum_subset (Finset.subset_univ {t0, t1})]
              · refine Finset.sum_congr rfl fun t _ => by simp
              · intro t _ hnot
                have hne0 : t.val ≠ ac.2.val := fun heq => by
                  have ht0 : t = t0 := Fin.ext heq
                  rw [ht0] at hnot
                  exact hnot (Finset.mem_insert_self _ _)
                have hne1 : t.val ≠ ac.2.val + 1 := fun heq =>
                  hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext heq)))
                simp [hne0, hne1]
            rw [hsub, Finset.sum_pair hne01]
            have hne_s : ¬ (ac.2.val + 1 = ac.2.val) := by omega
            simp [t0, t1, hne_s]
          · intro gp _ hne
            refine Finset.sum_eq_zero fun t _ => ?_
            simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ ac.1) h
        rw [hLitAux]
        simp [baseP, hcol]
  -- Proof of Rejection on `SatB S p`:
  have hRej : ∀ p : Assignment nP, S.SatB p → ¬ mspAccepts P p := by
    rintro p ⟨r, hr⟩ hacc
    rw [hq.2.2 p] at hacc
    obtain ⟨c, b, hsupp, hspan⟩ := hacc
    -- First show: for any `gp : GatedPair`, if ALL `i ∈ gateList gp.1.1` satisfy `p i = true`,
    -- then `restrictToR (gatePoly gp.1.1)` vanishes at `r`; if SOME `i` has `p i = false`,
    -- the telescoping aux equations force ALL `c (gp, t) = 0`!
    have hkill_chain : ∀ (gp : GatedPair),
        (∃ t0 : Fin (gateList gp.1.1).length, p ((gateList gp.1.1).get t0) = false) →
        ∀ t : Fin (gateList gp.1.1).length, c (eLit.symm ⟨gp, t⟩) = 0 := by
      intro gp ⟨t0, ht0⟩
      -- Adjacent steps have equal coefficients `c(gp, s) = c(gp, s + 1)` from aux column `(gp, s)`!
      have hadj : ∀ (s : Nat) (hs : s < (gateList gp.1.1).length - 1),
          c (eLit.symm ⟨gp, ⟨s, by omega⟩⟩) = c (eLit.symm ⟨gp, ⟨s + 1, by omega⟩⟩) := by
        intro s hs
        let ac : AuxColIdx := ⟨gp, ⟨s, hs⟩⟩
        let col : Fin (allRMonos.card + Fintype.card AuxColIdx) :=
          ⟨allRMonos.card + (eAux.symm ac).val, by omega⟩
        have hcol_eq := hspan col
        have hnotlt : ¬ (col.val < allRMonos.card) := by dsimp [col]; omega
        have hAlw0 : (∑ j : Fin (Fintype.card AlwaysRowIdx), b j * alwaysMat j col) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [alwaysMat, hnotlt]
        have hTgt0 : baseP.target col = 0 := by simp [baseP, hnotlt]
        rw [hAlw0, add_zero, hTgt0] at hcol_eq
        have hrew : (∑ r : Fin (Fintype.card LitRowIdx), c r * baseP.mat r col) =
            ∑ lr : LitRowIdx,
              c (eLit.symm lr) *
                (if gp = lr.1 then
                  if lr.2.val = s then (1 : F)
                  else if lr.2.val = s + 1 then -1
                  else 0
                 else 0) := by
          rw [← Equiv.sum_comp eLit]
          refine Finset.sum_congr rfl fun r _ => ?_
          have heq_ac : ∀ h, eAux ⟨col.val - allRMonos.card, h⟩ = ac := fun h => by
            have hfin : (⟨col.val - allRMonos.card, h⟩ : Fin (Fintype.card AuxColIdx)) =
                eAux.symm ac := Fin.ext (by dsimp [col]; omega)
            rw [hfin, eAux.apply_symm_apply]
          have hfst : ∀ h, (eAux ⟨col.val - allRMonos.card, h⟩).1 = gp := fun h => by
            rw [heq_ac h]
          have hsnd : ∀ h, (eAux ⟨col.val - allRMonos.card, h⟩).2.val = s := fun h => by
            rw [heq_ac h]
          simp only [eLit.symm_apply_apply, baseP, hnotlt, ↓reduceDIte, hfst, hsnd]
        rw [hrew, Fintype.sum_sigma, Finset.sum_eq_single gp] at hcol_eq
        · let u0 : Fin (gateList gp.1.1).length := ⟨s, by omega⟩
          let u1 : Fin (gateList gp.1.1).length := ⟨s + 1, by omega⟩
          have hne01 : u0 ≠ u1 := fun h => by
            have := congrArg Fin.val h; dsimp [u0, u1] at this; omega
          have hsub : (∑ t : Fin (gateList gp.1.1).length,
              c (eLit.symm ⟨gp, t⟩) *
                (if gp = gp then
                  if t.val = s then (1 : F) else if t.val = s + 1 then -1 else 0
                 else 0)) =
              ∑ t ∈ ({u0, u1} : Finset (Fin (gateList gp.1.1).length)),
                c (eLit.symm ⟨gp, t⟩) *
                  (if t.val = s then (1 : F) else if t.val = s + 1 then -1 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ {u0, u1})]
            · refine Finset.sum_congr rfl fun t _ => by simp
            · intro t _ hnot
              have hne0 : t.val ≠ s := fun heq => by
                have ht0 : t = u0 := Fin.ext heq
                rw [ht0] at hnot
                exact hnot (Finset.mem_insert_self _ _)
              have hne1 : t.val ≠ s + 1 := fun heq =>
                hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext heq)))
              simp [hne0, hne1]
          rw [hsub, Finset.sum_pair hne01] at hcol_eq
          have hne_s : ¬ (s + 1 = s) := by omega
          simp only [u0, u1, ↓reduceIte, mul_one, hne_s, mul_neg] at hcol_eq
          exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hcol_eq)
        · intro gp' _ hne
          refine Finset.sum_eq_zero fun t _ => ?_; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ gp) h
      -- Hence all `c(gp, t)` equal `c(gp, 0)`, so they equal `c(gp, t0) = 0`!
      have hall_eq : ∀ (m : Nat) (hm : m < (gateList gp.1.1).length),
          c (eLit.symm ⟨gp, ⟨m, hm⟩⟩) = c (eLit.symm ⟨gp, ⟨0, gp.1.2.1⟩⟩) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            rw [← hadj m (by omega), ih (by omega)]
      have hc0 : c (eLit.symm ⟨gp, t0⟩) = 0 := by
        apply hsupp (eLit.symm ⟨gp, t0⟩)
        dsimp only [baseP]
        rw [eLit.apply_symm_apply]
        exact ht0
      intro t
      have h1 := hall_eq t.val t.isLt
      have h2 := hall_eq t0.val t0.isLt
      rw [h1, ← h2]
      exact hc0
    -- Now dot the main columns `col < allRMonos.card` with `w col := evalMonoBool F r (eMon col).1`!
    let w : Fin allRMonos.card → F := fun col => evalMonoBool F r (eMon col).1
    have hdot_poly : ∀ g : MvPolynomial (Fin nR) F, g.support ⊆ allRMonos →
        (∑ col : Fin allRMonos.card, g.coeff (eMon col).1 * w col) =
          MvPolynomial.eval (boolAssign F r) g := by
      intro g hg
      dsimp only [w]
      rw [MvPolynomial.eval_eq, Equiv.sum_comp eMon (fun μ => g.coeff μ.1 * evalMonoBool F r μ.1),
        Finset.sum_coe_sort allRMonos (fun μ => g.coeff μ * evalMonoBool F r μ),
        ← Finset.sum_subset hg (fun μ _ hns => by
          rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul])]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [evalMonoBool_eq_prod_support]
    let colMain (col : Fin allRMonos.card) : Fin baseP.cols :=
      ⟨col.val, Nat.lt_of_lt_of_le col.isLt (Nat.le_add_right _ _)⟩
    have hTgt1 : (∑ col : Fin allRMonos.card,
        baseP.target (colMain col) * w col) = 1 := by
      have hsub : (1 : MvPolynomial (Fin nR) F).support ⊆ allRMonos := fun μ hμ =>
        Finset.mem_insert.mpr (Or.inl (mem_support_one_eq_zero hμ))
      have h1 := hdot_poly 1 hsub
      have hrew : (∑ col : Fin allRMonos.card, baseP.target (colMain col) * w col) =
          ∑ col : Fin allRMonos.card, (1 : MvPolynomial (Fin nR) F).coeff (eMon col).1 * w col :=
        Finset.sum_congr rfl fun col _ => by simp [baseP, colMain, col.isLt]
      rw [hrew, h1, map_one]
    have hcontra : (1 : F) = 0 := by
      rw [← hTgt1]
      have h1 : (∑ col : Fin allRMonos.card, baseP.target (colMain col) * w col) =
          ∑ col : Fin allRMonos.card,
            ((∑ i : Fin baseP.rows, c i * baseP.mat i (colMain col)) +
             (∑ j : Fin (Fintype.card AlwaysRowIdx), b j * alwaysMat j (colMain col))) *
              w col :=
        Finset.sum_congr rfl fun col _ => by rw [hspan (colMain col)]
      rw [h1]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      have hswapA : (∑ col : Fin allRMonos.card, ∑ i : Fin baseP.rows,
          c i * (baseP.mat i (colMain col) * w col)) =
          ∑ i : Fin baseP.rows,
            ∑ col : Fin allRMonos.card, c i * (baseP.mat i (colMain col) * w col) :=
        Finset.sum_comm
      have hswapB : (∑ col : Fin allRMonos.card, ∑ j : Fin (Fintype.card AlwaysRowIdx),
          b j * (alwaysMat j (colMain col) * w col)) =
          ∑ j : Fin (Fintype.card AlwaysRowIdx),
            ∑ col : Fin allRMonos.card, b j * (alwaysMat j (colMain col) * w col) :=
        Finset.sum_comm
      rw [hswapA, hswapB]
      have hA0 : (∑ i : Fin baseP.rows,
          ∑ col : Fin allRMonos.card, c i * (baseP.mat i (colMain col) * w col)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum]
        let lr := eLit i
        by_cases hlast : lr.2.val + 1 = (gateList lr.1.1.1).length
        · by_cases hall : (gateList lr.1.1.1).all (fun v => p v) = true
          · -- All `p`-variables in `gateList` are `true`, so `gpPolyR lr.1` evaluates to `0` at `r`!
            have hsub : (gpPolyR lr.1).support ⊆ allRMonos := fun μ hμ =>
              Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨lr.1, Finset.mem_univ lr.1, hμ⟩))
            have hsum_eq : (∑ col : Fin allRMonos.card,
                baseP.mat i (colMain col) * w col) =
                MvPolynomial.eval (boolAssign F r) (gpPolyR lr.1) := by
              rw [← hdot_poly (gpPolyR lr.1) hsub]
              refine Finset.sum_congr rfl fun col _ => by
                simp [baseP, colMain, col.isLt, lr, hlast]
            rw [hsum_eq]
            dsimp only [gpPolyR]
            rw [map_mul]
            have hgs := hgate_spec lr.1.1.1
            have hev0 : MvPolynomial.eval (boolAssign F r) (restrictToR (gatePoly lr.1.1.1)) = 0 := by
              rw [← evalPartialPQ_eq_restrictToR p (fun _ => false) hgs.2.1, eval_evalPartialPQ]
              have hax0 := hr S.axiomsB[lr.1.1.1.val] (List.getElem_mem lr.1.1.1.isLt)
              rw [hgs.2.2, map_mul] at hax0
              have hprod1 : MvPolynomial.eval (boolAssign F (splitAssignPQR p (fun _ => false) r))
                  ((gateList lr.1.1.1).map fun v => MvPolynomial.X (varP nP nQ nR v)).prod = 1 := by
                have h1' := congrArg (MvPolynomial.eval (boolAssign F r))
                  (hListProdPQ p (fun _ => false) (gateList lr.1.1.1))
                rw [eval_evalPartialPQ] at h1'
                simpa [hall] using h1'
              rw [hprod1, one_mul] at hax0
              exact hax0
            rw [hev0, mul_zero, mul_zero]
          · -- Some `p`-variable in `gateList` is `false`, so `hkill_chain` forces `c i = 0`!
            have hf : (gateList lr.1.1.1).all (fun v => p v) = false :=
              Bool.eq_false_iff.mpr hall
            rw [List.all_eq_false] at hf
            obtain ⟨v, hv_mem, hvp⟩ := hf
            obtain ⟨t0, ht0_lt, ht0_eq⟩ := List.getElem_of_mem hv_mem
            have hci : c i = 0 := by
              have h0 := hkill_chain lr.1 ⟨⟨t0, ht0_lt⟩, by
                have : p v = false := Bool.eq_false_iff.mpr (by simpa using hvp)
                rw [List.get_eq_getElem]
                rwa [ht0_eq]⟩ lr.2
              simpa [lr, eLit.symm_apply_apply] using h0
            rw [hci, zero_mul]
        · have hzero : (∑ col : Fin allRMonos.card,
              baseP.mat i (colMain col) * w col) = 0 :=
            Finset.sum_eq_zero fun col _ => by simp [baseP, colMain, col.isLt, lr, hlast]
          rw [hzero, mul_zero]
      have hB0 : (∑ j : Fin (Fintype.card AlwaysRowIdx),
          ∑ col : Fin allRMonos.card, b j * (alwaysMat j (colMain col) * w col)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum]
        let idx := eAlw j
        have hsub : (alwaysPolyR idx).support ⊆ allRMonos := fun μ hμ =>
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hμ⟩))
        have hsum_eq : (∑ col : Fin allRMonos.card,
            alwaysMat j (colMain col) * w col) =
            MvPolynomial.eval (boolAssign F r) (alwaysPolyR idx) := by
          rw [← hdot_poly (alwaysPolyR idx) hsub]
          refine Finset.sum_congr rfl fun col _ => by simp [alwaysMat, colMain, col.isLt, idx]
        rw [hsum_eq]
        cases hidx : idx with
        | inl fidx =>
            dsimp only [alwaysPolyR]
            have hgs := hgate_spec fidx.1.1
            have hnil : gateList fidx.1.1 = [] := List.eq_nil_of_length_eq_zero fidx.1.2
            have heq : S.axiomsB[fidx.1.1.val] = gatePoly fidx.1.1 := by
              simpa [hnil] using hgs.2.2
            rw [map_mul, ← evalPartialPQ_eq_restrictToR p (fun _ => false) hgs.2.1,
              eval_evalPartialPQ, ← heq, hr _ (List.getElem_mem fidx.1.1.isLt), mul_zero, mul_zero]
        | inr bidx =>
            dsimp only [alwaysPolyR]
            rw [map_mul, eval_boolAxiom, mul_zero, mul_zero]
      rw [hA0, hB0, add_zero]
    exact one_ne_zero hcontra
  exact ⟨P, hsz, hAcc, hRej⟩

end PNP.PudlakSgallNSInterpolationTheorem
