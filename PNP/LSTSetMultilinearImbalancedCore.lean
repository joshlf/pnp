/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IteratedMatrixMultCore
import PNP.PartialDerivMatrixRankBounds
import Mathlib.Data.Nat.Fib.Basic

/-!
# Unrestricted Constant-Depth & Imbalanced Set-Multilinear Algebraic Circuits (`LST` Core)

This module develops the circuit models and imbalanced partial-derivative rank machinery
underlying Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas, *Superpolynomial Lower
Bounds Against Low-Depth Algebraic Circuits* (*J. ACM* **72**(4), 2025,
`doi:10.1145/3734215`; conf. *FOCS* 2021, `ECCC TR21-081`):

1. **Unrestricted Constant Product-Depth Algebraic DAG Circuits (`Section 1`):**
   - Defines unbounded-fan-in alternating `Σ`/`Π` DAG circuits `ConstDepthAlgCircuit R n` over
     any commutative semiring `R`, with syntactic `size`, acyclic wire evaluation `eval`, and
     product-depth `prodDepth` (maximum number of multiplication gates on any path from input
     to output), without any multilinearity or homogeneity restriction.
   - Proves structural lemmas on wire evaluation, product depth, and polynomial substitution.
2. **Word Signatures, Imbalanced Partial-Derivative Matrix, & Relative Rank (`Section 2`):**
   - For any integer word signature `w : Fin d → ℤ` with nonzero entries, defines the
     variable space `WordVar w := (i : Fin d) × Fin (4 ^ (w i).natAbs)` (encoding variable set
     sizes `|X_i| = 2^{2 |w_i|}` so that `√(|M_w^+(S)| · |M_w^-(S)|) = 2^{∑_{i ∈ S} |w_i|}` is
     an exact power of `2` in `ℚ`), the imbalanced partial-derivative matrix
     `imbalPDMatrix w S f`, and the exact rational relative rank `evalImbalancedRelRank F w S f`.
   - Proves over every field `F`: subadditivity, scalar invariance, exact imbalance decay
     `evalImbalancedRelRank F w S f ≤ (1 / 2) ^ |w(S)|`, and disjoint-subset multiplicativity
     via Kronecker products.
3. **Set-Multilinear DAG Circuits over Word Signatures (`Section 3`):**
   - Defines `SetMultilinAlgCircuit R w` tracking per-wire syntactic variable-set support
     `wireSet`, product-depth `wireProdDepth`, and formal evaluation `eval`.
   - Proves that every wire evaluates to a set-multilinear polynomial on its syntactic subset
     and lies in the `R`-linear span of the non-sum gates of at most the same product depth.
4. **Fibonacci Sturmian Imbalanced Word & Exact `IMM_{n,d}` Projection (`Section 4`):**
   - Proves Cassini's quadratic identity `F_{r+1}² - F_{r+1} F_r - F_r² = (-1)^r`, the absence
     of nonzero integer solutions to `b² - a b - a² = 0`, and the elementary Diophantine bound
     `F_r ≤ 2 (a + b) |a F_{r+1} - b F_r|` for `1 ≤ a + b` and `2 (a + b) ≤ F_r`.
   - Constructs the prefix-bounded Sturmian word `fibSturmianWord r d` with weights in
     `{+F_{r+1}, -F_r}` and embeds its word polynomial `fibWordPoly F r d` literally as a
     variable-or-zero projection of `PNP.IteratedMatrixMultCore.immPoly F (4 ^ F_{r+2}) d`,
     proving exact full column rank `4 ^ negWeight` and relative rank `2 ^ (-fibPrefixSum r d)
     ≥ 2 ^ (-3 F_r)`.
5. **Product-Depth-`Δ` Imbalanced Set-Multilinear Lower Bound (`Section 5`):**
   - Proves the exact `ℚ`-power product-depth-`Δ` relative-rank ceiling
     `lst_setMultilinear_relRank_ub` along the doubly-exponential schedule
     `lstBeta Λ δ = (8 Λ²) ^ (2 ^ (δ - 1) - 1)`, and deduces the all-field super-polynomial
     lower bound `lst_imbalanced_setMultilinear_lower_bound`:
     `2 ^ (F_r * (Λ - 3)) ≤ C.size` and `(4 ^ F_{r+2}) ^ (Λ - 3) ≤ C.size ^ 6` whenever
     `Λ · lstBeta Λ Δ ≤ d` (yielding `n ^ Ω(d ^ (1 / (2 ^ Δ - 1)))`).
-/

namespace PNP.LSTSetMultilinearImbalancedCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.IteratedMatrixMultCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Unrestricted Constant Product-Depth Algebraic DAG Circuits -/

/-- A single gate in an unbounded-fan-in unrestricted algebraic DAG circuit over coefficient
type `R` and `n` variables `Fin n`. Wire indices refer strictly to earlier gates in the DAG. -/
inductive ConstDepthGate (R : Type) (n : Nat) where
  | const (c : R)
  | var (v : Fin n)
  | sum (inputs : List Nat)
  | prod (inputs : List Nat)
  deriving DecidableEq, Repr

/-- Unrestricted unbounded-fan-in algebraic DAG circuit over `R` on `n` input variables.
No multilinearity, set-multilinearity, or homogeneity constraint is imposed. -/
structure ConstDepthAlgCircuit (R : Type) (n : Nat) where
  gates : List (ConstDepthGate R n)
  out : Nat
  deriving DecidableEq, Repr

/-- Syntactic gate count of a `ConstDepthAlgCircuit`. -/
def ConstDepthAlgCircuit.numGates {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) : Nat :=
  C.gates.length

/-- Positive syntactic size `C.gates.length + 1` of a `ConstDepthAlgCircuit`. -/
def ConstDepthAlgCircuit.size {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) : Nat :=
  C.gates.length + 1

/-- Fan-in (number of input wires) of a `ConstDepthGate`. -/
def ConstDepthGate.fanIn {R : Type} {n : Nat} : ConstDepthGate R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .sum inputs => inputs.length
  | .prod inputs => inputs.length

/-- Wire-inclusive syntactic size `C.gates.length + (∑ g ∈ C.gates, g.fanIn) + 1` of a
`ConstDepthAlgCircuit`. -/
def ConstDepthAlgCircuit.wireSize {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) : Nat :=
  C.gates.length + (C.gates.map ConstDepthGate.fanIn).sum + 1

/-- `C.size ≤ C.wireSize`. -/
theorem ConstDepthAlgCircuit.size_le_wireSize {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) :
    C.size ≤ C.wireSize := by
  unfold ConstDepthAlgCircuit.size ConstDepthAlgCircuit.wireSize; omega

/-- Every `ConstDepthAlgCircuit` has positive syntactic size. -/
theorem ConstDepthAlgCircuit.one_le_size {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) :
    1 ≤ C.size :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- Local acyclicity check: every wire index referenced by gate `g` is strictly below `bound`. -/
def ConstDepthGate.WellFormed {R : Type} {n : Nat} (bound : Nat) : ConstDepthGate R n → Prop
  | .const _ => True
  | .var _ => True
  | .sum inputs => ∀ w ∈ inputs, w < bound
  | .prod inputs => ∀ w ∈ inputs, w < bound

/-- Acyclic well-formedness of a `ConstDepthAlgCircuit`: every gate references strictly earlier
wires and the output wire is in bounds when the gate list is nonempty. -/
def ConstDepthAlgCircuit.WellFormed {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) : Prop :=
  (∀ i (hi : i < C.gates.length), (C.gates[i]'hi).WellFormed i) ∧
    (C.gates.length = 0 ∨ C.out < C.gates.length)

/-- Lookup in a list of polynomials, defaulting out-of-bounds indices to `0`. -/
noncomputable def polyAt {α R : Type*} [CommSemiring R] (vals : List (MvPolynomial α R)) (i : Nat) :
    MvPolynomial α R :=
  vals[i]?.getD 0

/-- Lookup in a list of natural numbers, defaulting out-of-bounds indices to `0`. -/
def natAt (vals : List Nat) (i : Nat) : Nat :=
  vals[i]?.getD 0

/-- Evaluate a single `ConstDepthGate` against previously computed wire polynomials `vals`. -/
noncomputable def evalConstDepthGate {R : Type} [CommSemiring R] {n : Nat}
    (vals : List (MvPolynomial (Fin n) R)) : ConstDepthGate R n → MvPolynomial (Fin n) R
  | .const c => MvPolynomial.C c
  | .var v => MvPolynomial.X v
  | .sum inputs => (inputs.map (polyAt vals)).sum
  | .prod inputs => (inputs.map (polyAt vals)).prod

/-- Prefix wire-evaluation table of a gate list in `MvPolynomial (Fin n) R`. -/
noncomputable def evalConstDepthPrefix {R : Type} [CommSemiring R] {n : Nat} :
    List (ConstDepthGate R n) → List (MvPolynomial (Fin n) R)
  | [] => []
  | g :: gs =>
      let prev := evalConstDepthPrefix gs
      prev ++ [evalConstDepthGate prev g]

/-- Wire-evaluation list of a `ConstDepthAlgCircuit` (indexed `0 .. C.gates.length - 1`). -/
noncomputable def ConstDepthAlgCircuit.wireVals {R : Type} [CommSemiring R] {n : Nat}
    (C : ConstDepthAlgCircuit R n) : List (MvPolynomial (Fin n) R) :=
  evalConstDepthPrefix C.gates.reverse

/-- Length of `evalConstDepthPrefix` equals the gate list length. -/
theorem evalConstDepthPrefix_length {R : Type} [CommSemiring R] {n : Nat}
    (gs : List (ConstDepthGate R n)) :
    (evalConstDepthPrefix gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [evalConstDepthPrefix, ih]

/-- Length of `C.wireVals` equals `C.gates.length`. -/
theorem ConstDepthAlgCircuit.wireVals_length {R : Type} [CommSemiring R] {n : Nat}
    (C : ConstDepthAlgCircuit R n) :
    C.wireVals.length = C.gates.length := by
  simp [ConstDepthAlgCircuit.wireVals, evalConstDepthPrefix_length]

/-- Formal polynomial evaluated at wire `i` of `C`. -/
noncomputable def ConstDepthAlgCircuit.evalWire {R : Type} [CommSemiring R] {n : Nat}
    (C : ConstDepthAlgCircuit R n) (i : Nat) : MvPolynomial (Fin n) R :=
  polyAt C.wireVals i

/-- Formal polynomial computed by a `ConstDepthAlgCircuit` at its output wire. -/
noncomputable def ConstDepthAlgCircuit.eval {R : Type} [CommSemiring R] {n : Nat}
    (C : ConstDepthAlgCircuit R n) : MvPolynomial (Fin n) R :=
  C.evalWire C.out

/-- Maximum of a list of natural numbers (`0` on the empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listMax as)

/-- Every element of `xs` is at most `listMax xs`. -/
theorem le_listMax {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
      simp only [listMax]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (ih hmem).trans (Nat.le_max_right _ _)

/-- `listMax xs ≤ b` iff every element of `xs` is at most `b`. -/
theorem listMax_le_iff {xs : List Nat} {b : Nat} :
    listMax xs ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp [listMax]
  | cons a as ih =>
      simp only [listMax, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

/-- Product-depth of a single `ConstDepthGate` given prior wire product-depths `pds`. -/
def gateProdDepth {R : Type} {n : Nat} (pds : List Nat) : ConstDepthGate R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .sum inputs => listMax (inputs.map (natAt pds))
  | .prod inputs => listMax (inputs.map (natAt pds)) + 1

/-- Prefix product-depth table of a reversed gate list. -/
def prodDepthPrefix {R : Type} {n : Nat} : List (ConstDepthGate R n) → List Nat
  | [] => []
  | g :: gs =>
      let prev := prodDepthPrefix gs
      prev ++ [gateProdDepth prev g]

/-- Length of `prodDepthPrefix` equals the gate list length. -/
theorem prodDepthPrefix_length {R : Type} {n : Nat} (gs : List (ConstDepthGate R n)) :
    (prodDepthPrefix gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [prodDepthPrefix, ih]

/-- Wire product-depth table of a `ConstDepthAlgCircuit`. -/
def ConstDepthAlgCircuit.wireProdDepths {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) :
    List Nat :=
  prodDepthPrefix C.gates.reverse

/-- Product-depth of wire `i` in `C`. -/
def ConstDepthAlgCircuit.wireProdDepth {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n)
    (i : Nat) : Nat :=
  natAt C.wireProdDepths i

/-- Output product-depth `Δ` of a `ConstDepthAlgCircuit`. -/
def ConstDepthAlgCircuit.prodDepth {R : Type} {n : Nat} (C : ConstDepthAlgCircuit R n) : Nat :=
  C.wireProdDepth C.out

/-- Helper: appending to the end of a list does not change earlier lookups in `polyAt`. -/
theorem polyAt_append_left {α R : Type*} [CommSemiring R]
    (xs ys : List (MvPolynomial α R)) {i : Nat} (hi : i < xs.length) :
    polyAt (xs ++ ys) i = polyAt xs i := by
  simp [polyAt, List.getElem?_append_left hi]

/-- Helper: appending to the end of a list does not change earlier lookups in `natAt`. -/
theorem natAt_append_left (xs ys : List Nat) {i : Nat} (hi : i < xs.length) :
    natAt (xs ++ ys) i = natAt xs i := by
  simp [natAt, List.getElem?_append_left hi]

/-- Wire evaluation at index `i < C.gates.length` agrees with evaluating `C.gates[i]` against
the full wire table whenever `C.gates[i]` is well-formed (references only indices `< i`). -/
theorem ConstDepthAlgCircuit.evalWire_eq_gate {R : Type} [CommSemiring R] {n : Nat}
    (C : ConstDepthAlgCircuit R n) (hWF : C.WellFormed) {i : Nat} (hi : i < C.gates.length) :
    C.evalWire i = evalConstDepthGate C.wireVals (C.gates[i]'hi) := by
  have haux : ∀ (gs : List (ConstDepthGate R n))
      (_hgs : ∀ j (hj : j < gs.length), (gs.reverse[j]'(by simpa using hj)).WellFormed j)
      (k : Nat) (hk : k < gs.length),
      polyAt (evalConstDepthPrefix gs) k =
        evalConstDepthGate (evalConstDepthPrefix gs)
          (gs.reverse[k]'(by simpa using hk)) := by
    intro gs
    induction gs with
    | nil => intro _ k hk; simp at hk
    | cons g tail ih =>
        intro hgs k hk
        have hlen : (evalConstDepthPrefix tail).length = tail.length :=
          evalConstDepthPrefix_length tail
        by_cases hk_lt : k < tail.length
        · have hsub : ∀ j (hj : j < tail.length),
              (tail.reverse[j]'(by simpa using hj)).WellFormed j := by
            intro j hj
            have h1 := hgs j (Nat.lt_succ_of_lt hj)
            have hrev : (g :: tail).reverse[j]'(by simp; omega) =
                tail.reverse[j]'(by simpa using hj) := by
              simp only [List.reverse_cons]
              rw [List.getElem_append_left (by simpa using hj)]
            rwa [← hrev]
          have hrev_k : (g :: tail).reverse[k]'(by simp; omega) =
              tail.reverse[k]'(by simpa using hk_lt) := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_left (by simpa using hk_lt)]
          rw [evalConstDepthPrefix, polyAt_append_left _ _ (by omega), ih hsub k hk_lt, hrev_k]
          have hwf_k := hsub k hk_lt
          cases hg_k : tail.reverse[k]'(by simpa using hk_lt) with
          | const c => rfl
          | var v => rfl
          | sum ws =>
              simp only [evalConstDepthGate]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              rw [hg_k] at hwf_k
              exact (polyAt_append_left _ _ (by have := hwf_k w hw; omega)).symm
          | prod ws =>
              simp only [evalConstDepthGate]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              rw [hg_k] at hwf_k
              exact (polyAt_append_left _ _ (by have := hwf_k w hw; omega)).symm
        · have hk_eq : k = tail.length := by simp at hk; omega
          subst hk_eq
          have hrev_last : (g :: tail).reverse[tail.length]'(by simp) = g := by
            simp [List.reverse_cons]
          rw [hrev_last, evalConstDepthPrefix]
          have hget : polyAt (evalConstDepthPrefix tail ++ [evalConstDepthGate (evalConstDepthPrefix tail) g])
              tail.length = evalConstDepthGate (evalConstDepthPrefix tail) g := by
            simp [polyAt, hlen]
          rw [hget]
          have hwf_last := hgs tail.length (by simp)
          rw [hrev_last] at hwf_last
          cases g with
          | const c => rfl
          | var v => rfl
          | sum ws =>
              simp only [evalConstDepthGate]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              exact (polyAt_append_left _ _ (by have := hwf_last w hw; omega)).symm
          | prod ws =>
              simp only [evalConstDepthGate]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              exact (polyAt_append_left _ _ (by have := hwf_last w hw; omega)).symm
  have hrev_wf : ∀ j (hj : j < C.gates.reverse.length),
      (C.gates.reverse.reverse[j]'(by simpa using hj)).WellFormed j := by
    intro j hj
    have hj' : j < C.gates.length := by simpa using hj
    simpa [List.reverse_reverse] using hWF.1 j hj'
  have hres := haux C.gates.reverse hrev_wf i (by simpa using hi)
  simpa [ConstDepthAlgCircuit.evalWire, ConstDepthAlgCircuit.wireVals, List.reverse_reverse] using hres

/-- Wire product-depth at index `i < C.gates.length` agrees with `gateProdDepth` applied to
`C.wireProdDepths` whenever `C` is well-formed. -/
theorem ConstDepthAlgCircuit.wireProdDepth_eq_gate {R : Type} {n : Nat}
    (C : ConstDepthAlgCircuit R n) (hWF : C.WellFormed) {i : Nat} (hi : i < C.gates.length) :
    C.wireProdDepth i = gateProdDepth C.wireProdDepths (C.gates[i]'hi) := by
  have haux : ∀ (gs : List (ConstDepthGate R n))
      (_hgs : ∀ j (hj : j < gs.length), (gs.reverse[j]'(by simpa using hj)).WellFormed j)
      (k : Nat) (hk : k < gs.length),
      natAt (prodDepthPrefix gs) k =
        gateProdDepth (prodDepthPrefix gs) (gs.reverse[k]'(by simpa using hk)) := by
    intro gs
    induction gs with
    | nil => intro _ k hk; simp at hk
    | cons g tail ih =>
        intro hgs k hk
        have hlen : (prodDepthPrefix tail).length = tail.length := prodDepthPrefix_length tail
        by_cases hk_lt : k < tail.length
        · have hsub : ∀ j (hj : j < tail.length),
              (tail.reverse[j]'(by simpa using hj)).WellFormed j := by
            intro j hj
            have h1 := hgs j (Nat.lt_succ_of_lt hj)
            have hrev : (g :: tail).reverse[j]'(by simp; omega) =
                tail.reverse[j]'(by simpa using hj) := by
              simp only [List.reverse_cons]
              rw [List.getElem_append_left (by simpa using hj)]
            rwa [← hrev]
          have hrev_k : (g :: tail).reverse[k]'(by simp; omega) =
              tail.reverse[k]'(by simpa using hk_lt) := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_left (by simpa using hk_lt)]
          rw [prodDepthPrefix, natAt_append_left _ _ (by omega), ih hsub k hk_lt, hrev_k]
          have hwf_k := hsub k hk_lt
          cases hg_k : tail.reverse[k]'(by simpa using hk_lt) with
          | const c => rfl
          | var v => rfl
          | sum ws =>
              simp only [gateProdDepth]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              rw [hg_k] at hwf_k
              exact (natAt_append_left _ _ (by have := hwf_k w hw; omega)).symm
          | prod ws =>
              simp only [gateProdDepth]
              congr 1; congr 1
              refine List.map_congr_left fun w hw => ?_
              rw [hg_k] at hwf_k
              exact (natAt_append_left _ _ (by have := hwf_k w hw; omega)).symm
        · have hk_eq : k = tail.length := by simp at hk; omega
          subst hk_eq
          have hrev_last : (g :: tail).reverse[tail.length]'(by simp) = g := by
            simp [List.reverse_cons]
          rw [hrev_last, prodDepthPrefix]
          have hget : natAt (prodDepthPrefix tail ++ [gateProdDepth (prodDepthPrefix tail) g])
              tail.length = gateProdDepth (prodDepthPrefix tail) g := by
            simp [natAt, hlen]
          rw [hget]
          have hwf_last := hgs tail.length (by simp)
          rw [hrev_last] at hwf_last
          cases g with
          | const c => rfl
          | var v => rfl
          | sum ws =>
              simp only [gateProdDepth]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              exact (natAt_append_left _ _ (by have := hwf_last w hw; omega)).symm
          | prod ws =>
              simp only [gateProdDepth]
              congr 1; congr 1
              refine List.map_congr_left fun w hw => ?_
              exact (natAt_append_left _ _ (by have := hwf_last w hw; omega)).symm
  have hrev_wf : ∀ j (hj : j < C.gates.reverse.length),
      (C.gates.reverse.reverse[j]'(by simpa using hj)).WellFormed j := by
    intro j hj
    have hj' : j < C.gates.length := by simpa using hj
    simpa [List.reverse_reverse] using hWF.1 j hj'
  have hres := haux C.gates.reverse hrev_wf i (by simpa using hi)
  simpa [ConstDepthAlgCircuit.wireProdDepth, ConstDepthAlgCircuit.wireProdDepths,
    List.reverse_reverse] using hres

/-! ## Section 2: Imbalanced Word Signatures, Partial-Derivative Matrix, & Relative Rank -/

/-- A word signature of degree `d` assigns an integer weight `w i : ℤ` to each variable block
`i : Fin d`. Positive weights represent row-indexed blocks and negative weights represent
column-indexed blocks in the imbalanced partial-derivative matrix. -/
abbrev WordSig (d : Nat) : Type := Fin d → ℤ

/-- Predicate stating that every position of a word signature carries a nonzero weight. -/
def IsNonzeroWord {d : Nat} (w : WordSig d) : Prop :=
  ∀ i : Fin d, w i ≠ 0

/-- Variable alphabet associated to a word signature `w`: block `i : Fin d` has
`4 ^ (w i).natAbs = 2 ^ (2 * (w i).natAbs)` variables so that the geometric mean of row and
column dimensions is an exact power of `2`. -/
abbrev WordVar {d : Nat} (w : WordSig d) : Type :=
  (i : Fin d) × Fin (4 ^ (w i).natAbs)

/-- Positive-weight indices in `S ⊆ Fin d`. -/
def posIndices {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Finset (Fin d) :=
  S.filter fun i => 0 < w i

/-- Negative-weight indices in `S ⊆ Fin d`. -/
def negIndices {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Finset (Fin d) :=
  S.filter fun i => w i < 0

/-- Positive-weight and negative-weight indices are always disjoint. -/
theorem disjoint_posIndices_negIndices {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    Disjoint (posIndices w S) (negIndices w S) := by
  rw [Finset.disjoint_left]
  intro i hpos hneg
  simp only [posIndices, negIndices, Finset.mem_filter] at hpos hneg
  omega

/-- For a nonzero word `w`, `posIndices w S` and `negIndices w S` partition `S`. -/
theorem posIndices_union_negIndices {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w)
    (S : Finset (Fin d)) :
    posIndices w S ∪ negIndices w S = S := by
  ext i
  simp only [posIndices, negIndices, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hi
    rcases lt_or_gt_of_ne (hw i) with hlt | hgt
    · exact Or.inr ⟨hi, hlt⟩
    · exact Or.inl ⟨hi, hgt⟩

/-- Total positive weight `∑_{i ∈ S, w i > 0} |w i|`. -/
def posWeight {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Nat :=
  ∑ i ∈ posIndices w S, (w i).natAbs

/-- Total negative weight `∑_{i ∈ S, w i < 0} |w i|`. -/
def negWeight {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Nat :=
  ∑ i ∈ negIndices w S, (w i).natAbs

/-- Total absolute weight `∑_{i ∈ S} |w i|`. -/
def totalAbsWeight {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Nat :=
  ∑ i ∈ S, (w i).natAbs

/-- Signed weight `w(S) = ∑_{i ∈ S} w i`. -/
def signedWeight {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : ℤ :=
  ∑ i ∈ S, w i

/-- For a nonzero word, `totalAbsWeight w S = posWeight w S + negWeight w S`. -/
theorem totalAbsWeight_eq_pos_add_neg {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w)
    (S : Finset (Fin d)) :
    totalAbsWeight w S = posWeight w S + negWeight w S := by
  unfold totalAbsWeight posWeight negWeight
  rw [← Finset.sum_union (disjoint_posIndices_negIndices w S), posIndices_union_negIndices hw S]

/-- For a nonzero word, `signedWeight w S = posWeight w S - negWeight w S`. -/
theorem signedWeight_eq_pos_sub_neg {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w)
    (S : Finset (Fin d)) :
    signedWeight w S = (posWeight w S : ℤ) - (negWeight w S : ℤ) := by
  unfold signedWeight posWeight negWeight
  conv_lhs => rw [← posIndices_union_negIndices hw S]
  rw [Finset.sum_union (disjoint_posIndices_negIndices w S)]
  simp only [Nat.cast_sum]
  have hpos : ∑ i ∈ posIndices w S, w i = ∑ i ∈ posIndices w S, ((w i).natAbs : ℤ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hgt : 0 < w i := (Finset.mem_filter.mp hi).2
    omega
  have hneg : ∑ i ∈ negIndices w S, w i = -(∑ i ∈ negIndices w S, ((w i).natAbs : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : w i < 0 := (Finset.mem_filter.mp hi).2
    omega
  rw [hpos, hneg]
  ring

/-- `totalAbsWeight` is additive on disjoint subsets. -/
theorem totalAbsWeight_union {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)}
    (h : Disjoint S₁ S₂) :
    totalAbsWeight w (S₁ ∪ S₂) = totalAbsWeight w S₁ + totalAbsWeight w S₂ :=
  Finset.sum_union h

/-- Set-multilinear positive monomials on `S`: one variable choice in each positive block. -/
abbrev PosMono {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Type :=
  (i : ↥(posIndices w S)) → Fin (4 ^ (w i.1).natAbs)

/-- Set-multilinear negative monomials on `S`: one variable choice in each negative block. -/
abbrev NegMono {d : Nat} (w : WordSig d) (S : Finset (Fin d)) : Type :=
  (i : ↥(negIndices w S)) → Fin (4 ^ (w i.1).natAbs)

/-- Cardinality of `PosMono w S` is exactly `4 ^ posWeight w S = 2 ^ (2 * posWeight w S)`. -/
theorem card_posMono {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    Fintype.card (PosMono w S) = 2 ^ (2 * posWeight w S) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have h4 : ∀ i : ↥(posIndices w S), 4 ^ (w i.1).natAbs = 2 ^ (2 * (w i.1).natAbs) := by
    intro i; rw [pow_mul]; norm_num
  simp_rw [h4]
  rw [Finset.prod_pow_eq_pow_sum, Finset.univ_eq_attach]
  have hsum : (∑ i ∈ (posIndices w S).attach, 2 * (w i.1).natAbs) = 2 * posWeight w S := by
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_attach (posIndices w S) (fun i => (w i).natAbs)
  rw [hsum]

/-- Cardinality of `NegMono w S` is exactly `4 ^ negWeight w S = 2 ^ (2 * negWeight w S)`. -/
theorem card_negMono {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    Fintype.card (NegMono w S) = 2 ^ (2 * negWeight w S) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have h4 : ∀ i : ↥(negIndices w S), 4 ^ (w i.1).natAbs = 2 ^ (2 * (w i.1).natAbs) := by
    intro i; rw [pow_mul]; norm_num
  simp_rw [h4]
  rw [Finset.prod_pow_eq_pow_sum, Finset.univ_eq_attach]
  have hsum : (∑ i ∈ (negIndices w S).attach, 2 * (w i.1).natAbs) = 2 * negWeight w S := by
    rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_attach (negIndices w S) (fun i => (w i).natAbs)
  rw [hsum]

/-- Exponent vector corresponding to a positive monomial `p : PosMono w S`. -/
noncomputable def posMonoExp {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (p : PosMono w S) : WordVar w →₀ Nat :=
  ∑ i : ↥(posIndices w S), Finsupp.single (⟨i.1, p i⟩ : WordVar w) 1

/-- Exponent vector corresponding to a negative monomial `q : NegMono w S`. -/
noncomputable def negMonoExp {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (q : NegMono w S) : WordVar w →₀ Nat :=
  ∑ j : ↥(negIndices w S), Finsupp.single (⟨j.1, q j⟩ : WordVar w) 1

/-- Combined set-multilinear exponent vector `posMonoExp p + negMonoExp q` on `S`. -/
noncomputable def combineWordMono {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (p : PosMono w S) (q : NegMono w S) : WordVar w →₀ Nat :=
  posMonoExp w S p + negMonoExp w S q

/-- Coordinate evaluation of `posMonoExp`. -/
theorem posMonoExp_apply {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (p : PosMono w S) (v : WordVar w) :
    posMonoExp w S p v =
      if h : v.1 ∈ posIndices w S then (if p ⟨v.1, h⟩ = v.2 then 1 else 0) else 0 := by
  classical
  unfold posMonoExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hv : v.1 ∈ posIndices w S
  · simp only [hv, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨v.1, hv⟩ : ↥(posIndices w S))]
    · by_cases hEq : p ⟨v.1, hv⟩ = v.2
      · rcases v with ⟨i, a⟩
        dsimp only at hEq ⊢
        simp [hEq]
      · have hne : (⟨v.1, p ⟨v.1, hv⟩⟩ : WordVar w) ≠ v := by
          intro h
          apply hEq
          rcases v with ⟨i, a⟩
          exact eq_of_heq (Sigma.mk.inj h).2
        simp [hne, hEq]
    · intro x _ hne
      have hne_var : (⟨x.1, p x⟩ : WordVar w) ≠ v := by
        intro h
        apply hne
        apply Subtype.ext
        exact congrArg Sigma.fst h
      simp [hne_var]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hv, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne_var : (⟨x.1, p x⟩ : WordVar w) ≠ v := by
      intro h
      exact hv (congrArg Sigma.fst h ▸ x.2)
    simp [hne_var]

/-- Coordinate evaluation of `negMonoExp`. -/
theorem negMonoExp_apply {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (q : NegMono w S) (v : WordVar w) :
    negMonoExp w S q v =
      if h : v.1 ∈ negIndices w S then (if q ⟨v.1, h⟩ = v.2 then 1 else 0) else 0 := by
  classical
  unfold negMonoExp
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hv : v.1 ∈ negIndices w S
  · simp only [hv, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨v.1, hv⟩ : ↥(negIndices w S))]
    · by_cases hEq : q ⟨v.1, hv⟩ = v.2
      · rcases v with ⟨i, a⟩
        dsimp only at hEq ⊢
        simp [hEq]
      · have hne : (⟨v.1, q ⟨v.1, hv⟩⟩ : WordVar w) ≠ v := by
          intro h
          apply hEq
          rcases v with ⟨i, a⟩
          exact eq_of_heq (Sigma.mk.inj h).2
        simp [hne, hEq]
    · intro x _ hne
      have hne_var : (⟨x.1, q x⟩ : WordVar w) ≠ v := by
        intro h
        apply hne
        apply Subtype.ext
        exact congrArg Sigma.fst h
      simp [hne_var]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hv, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne_var : (⟨x.1, q x⟩ : WordVar w) ≠ v := by
      intro h
      exact hv (congrArg Sigma.fst h ▸ x.2)
    simp [hne_var]

/-- The **Imbalanced Partial-Derivative Matrix** `M_w(f)` of a polynomial `f` on subset `S`:
rows are indexed by `PosMono w S`, columns by `NegMono w S`, and entry `(p, q)` is the
coefficient of `combineWordMono w S p q` in `f`. -/
noncomputable def imbalPDMatrix {F : Type} [CommSemiring F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) F) :
    Matrix (PosMono w S) (NegMono w S) F :=
  Matrix.of fun p q => f.coeff (combineWordMono w S p q)

/-- `imbalPDMatrix` is zero on `0`. -/
@[simp] theorem imbalPDMatrix_zero {F : Type} [CommSemiring F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) :
    imbalPDMatrix (F := F) w S 0 = 0 := by
  ext p q; simp [imbalPDMatrix]

/-- `imbalPDMatrix` is additive. -/
theorem imbalPDMatrix_add {F : Type} [CommSemiring F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f g : MvPolynomial (WordVar w) F) :
    imbalPDMatrix w S (f + g) = imbalPDMatrix w S f + imbalPDMatrix w S g := by
  ext p q; simp [imbalPDMatrix]

/-- `imbalPDMatrix` respects scalar multiplication. -/
theorem imbalPDMatrix_smul {F : Type} [CommSemiring F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (c : F) (f : MvPolynomial (WordVar w) F) :
    imbalPDMatrix w S (c • f) = c • imbalPDMatrix w S f := by
  ext p q; simp [imbalPDMatrix]

/-- **Imbalanced Relative Rank (`evalImbalancedRelRank`):** exact rational normalized rank
`rank(M_w(f)) / 2 ^ (totalAbsWeight w S)` over any field `F`. -/
noncomputable def evalImbalancedRelRank (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) F) : ℚ :=
  ((imbalPDMatrix w S f).rank : ℚ) / ((2 : ℚ) ^ totalAbsWeight w S)

/-- Relative rank is always nonnegative. -/
theorem evalImbalancedRelRank_nonneg (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) F) :
    0 ≤ evalImbalancedRelRank F w S f := by
  unfold evalImbalancedRelRank
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Relative rank of `0` is `0`. -/
@[simp] theorem evalImbalancedRelRank_zero (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) :
    evalImbalancedRelRank F w S (0 : MvPolynomial (WordVar w) F) = 0 := by
  simp [evalImbalancedRelRank]

/-- Subadditivity of `evalImbalancedRelRank`. -/
theorem evalImbalancedRelRank_add_le (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (f g : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S (f + g) ≤
      evalImbalancedRelRank F w S f + evalImbalancedRelRank F w S g := by
  unfold evalImbalancedRelRank
  rw [imbalPDMatrix_add, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast matrix_rank_add_le (imbalPDMatrix w S f) (imbalPDMatrix w S g)

/-- Scalar invariance of `evalImbalancedRelRank`. -/
theorem evalImbalancedRelRank_smul_le (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (c : F) (f : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S (c • f) ≤ evalImbalancedRelRank F w S f := by
  unfold evalImbalancedRelRank
  rw [imbalPDMatrix_smul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast matrix_rank_smul_le c (imbalPDMatrix w S f)

/-- Exact scalar invariance for nonzero scalars: `evalImbalancedRelRank F w S (c • f) =
evalImbalancedRelRank F w S f` when `c ≠ 0`. -/
theorem evalImbalancedRelRank_smul_eq (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) {c : F} (hc : c ≠ 0) (f : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S (c • f) = evalImbalancedRelRank F w S f := by
  refine le_antisymm (evalImbalancedRelRank_smul_le F w S c f) ?_
  have h := evalImbalancedRelRank_smul_le F w S c⁻¹ (c • f)
  rwa [inv_smul_smul₀ hc] at h

/-- Finite-sum subadditivity of `evalImbalancedRelRank`. -/
theorem evalImbalancedRelRank_finset_sum_le (F : Type) [Field F] {d : Nat} {ι : Type*}
    (w : WordSig d) (S : Finset (Fin d)) (T : Finset ι) (f : ι → MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S (∑ i ∈ T, f i) ≤ ∑ i ∈ T, evalImbalancedRelRank F w S (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, evalImbalancedRelRank_zero, le_rfl]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (evalImbalancedRelRank_add_le F w S (f a) (∑ x ∈ s, f x)).trans
        (add_le_add le_rfl ih)

/-- **Imbalance Decay Bound (`evalImbalancedRelRank_le_imbalance`):**
For every nonzero word `w`, subset `S`, and polynomial `f`,
`evalImbalancedRelRank F w S f ≤ (1 / 2) ^ (signedWeight w S).natAbs`. -/
theorem evalImbalancedRelRank_le_imbalance (F : Type) [Field F] {d : Nat}
    {w : WordSig d} (hw : IsNonzeroWord w) (S : Finset (Fin d))
    (f : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S f ≤ (1 / 2 : ℚ) ^ (signedWeight w S).natAbs := by
  unfold evalImbalancedRelRank
  have hrow : (imbalPDMatrix w S f).rank ≤ 2 ^ (2 * posWeight w S) := by
    calc (imbalPDMatrix w S f).rank ≤ Fintype.card (PosMono w S) := matrix_rank_le_card_height _
      _ = 2 ^ (2 * posWeight w S) := card_posMono w S
  have hcol : (imbalPDMatrix w S f).rank ≤ 2 ^ (2 * negWeight w S) := by
    calc (imbalPDMatrix w S f).rank ≤ Fintype.card (NegMono w S) := Matrix.rank_le_card_width _
      _ = 2 ^ (2 * negWeight w S) := card_negMono w S
  have htot := totalAbsWeight_eq_pos_add_neg hw S
  have hsgn := signedWeight_eq_pos_sub_neg hw S
  have hexp : 2 * min (posWeight w S) (negWeight w S) + (signedWeight w S).natAbs =
      totalAbsWeight w S := by
    rw [htot, hsgn]
    omega
  have hmin : (imbalPDMatrix w S f).rank ≤ 2 ^ (2 * min (posWeight w S) (negWeight w S)) := by
    by_cases h : posWeight w S ≤ negWeight w S
    · rwa [min_eq_left h]
    · rwa [min_eq_right (Nat.le_of_not_ge h)]
  have hpos_den : (0 : ℚ) < (2 : ℚ) ^ totalAbsWeight w S := by positivity
  rw [div_le_iff₀ hpos_den]
  have h2pow : (1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ totalAbsWeight w S =
      (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) := by
    rw [← hexp, pow_add]
    have hmul : (1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ (signedWeight w S).natAbs = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℚ) ^ (signedWeight w S).natAbs *
          ((2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) *
            (2 : ℚ) ^ (signedWeight w S).natAbs)
        = (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) *
            ((1 / 2 : ℚ) ^ (signedWeight w S).natAbs * (2 : ℚ) ^ (signedWeight w S).natAbs) := by
          ring
      _ = (2 : ℚ) ^ (2 * min (posWeight w S) (negWeight w S)) := by rw [hmul, mul_one]
  rw [h2pow]
  exact_mod_cast hmin

/-- In particular, `evalImbalancedRelRank F w S f ≤ 1` for every nonzero word `w`. -/
theorem evalImbalancedRelRank_le_one (F : Type) [Field F] {d : Nat}
    {w : WordSig d} (hw : IsNonzeroWord w) (S : Finset (Fin d))
    (f : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F w S f ≤ 1 := by
  refine (evalImbalancedRelRank_le_imbalance F hw S f).trans ?_
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A polynomial `f : MvPolynomial (WordVar w) R` is **set-multilinear on `S`** if every
monomial `μ ∈ f.support` has total degree `1` in block `i` for each `i ∈ S` and degree `0`
in every block outside `S`. -/
def IsSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) (f : MvPolynomial (WordVar w) R) : Prop :=
  ∀ μ ∈ f.support,
    (∀ i ∈ S, (∑ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩) = 1) ∧
    (∀ i ∉ S, ∀ a : Fin (4 ^ (w i).natAbs), μ ⟨i, a⟩ = 0)

/-- `0` is set-multilinear on every subset `S`. -/
theorem isSetMultilinearOn_zero {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (S : Finset (Fin d)) :
    IsSetMultilinearOn w S (0 : MvPolynomial (WordVar w) R) := by
  intro μ hμ; simp at hμ

/-- Constants `C c` are set-multilinear on `∅`. -/
theorem isSetMultilinearOn_C {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d) (c : R) :
    IsSetMultilinearOn w ∅ (MvPolynomial.C c) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    by_contra hne
    have hcoeff : (MvPolynomial.C c : MvPolynomial (WordVar w) R).coeff μ = 0 := by
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)]
    exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff
  subst hμ0
  exact ⟨fun i hi => by simp at hi, fun _ _ _ => rfl⟩

/-- A single variable `X ⟨i, a⟩` is set-multilinear on `{i}`. -/
theorem isSetMultilinearOn_X {R : Type} [CommSemiring R] {d : Nat} (w : WordSig d)
    (i : Fin d) (a : Fin (4 ^ (w i).natAbs)) :
    IsSetMultilinearOn w {i} (MvPolynomial.X (R := R) (⟨i, a⟩ : WordVar w)) := by
  intro μ hμ
  have hμ1 : μ = Finsupp.single (⟨i, a⟩ : WordVar w) 1 := by
    by_contra hne
    have hcoeff : (MvPolynomial.X (R := R) (⟨i, a⟩ : WordVar w)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hne)]
    exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff
  subst hμ1
  constructor
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have hne : (⟨j, a⟩ : WordVar w) ≠ ⟨j, b⟩ := by
        intro h; exact hba (eq_of_heq (Sigma.mk.inj h).2).symm
      rw [Finsupp.single_apply, ite_eq_right hne]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · intro j hj b
    rw [Finset.mem_singleton] at hj
    have hne : (⟨i, a⟩ : WordVar w) ≠ ⟨j, b⟩ := by
      intro h; exact hj (congrArg Sigma.fst h).symm
    rw [Finsupp.single_apply, ite_eq_right hne]

/-- Addition preserves `IsSetMultilinearOn w S`. -/
theorem isSetMultilinearOn_add {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {S : Finset (Fin d)} {f g : MvPolynomial (WordVar w) R}
    (hf : IsSetMultilinearOn w S f) (hg : IsSetMultilinearOn w S g) :
    IsSetMultilinearOn w S (f + g) := by
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
  · exact hf μ h
  · exact hg μ h

/-- Scalar multiplication preserves `IsSetMultilinearOn w S`. -/
theorem isSetMultilinearOn_smul {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {S : Finset (Fin d)} {f : MvPolynomial (WordVar w) R} (c : R)
    (hf : IsSetMultilinearOn w S f) :
    IsSetMultilinearOn w S (c • f) := by
  intro μ hμ
  refine hf μ (MvPolynomial.mem_support_iff.mpr ?_)
  intro h0
  have h1 := MvPolynomial.mem_support_iff.mp hμ
  simp [h0] at h1

/-- Product of set-multilinear polynomials on disjoint subsets `S₁, S₂` is set-multilinear on
`S₁ ∪ S₂`. -/
theorem isSetMultilinearOn_mul {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {S₁ S₂ : Finset (Fin d)} {f g : MvPolynomial (WordVar w) R}
    (hdisj : Disjoint S₁ S₂) (hf : IsSetMultilinearOn w S₁ f) (hg : IsSetMultilinearOn w S₂ g) :
    IsSetMultilinearOn w (S₁ ∪ S₂) (f * g) := by
  intro μ hμ
  have hsupp := MvPolynomial.support_mul f g hμ
  rcases Finset.mem_add.mp hsupp with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
  have ⟨h1in, h1out⟩ := hf μ₁ hμ₁
  have ⟨h2in, h2out⟩ := hg μ₂ hμ₂
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · have hi2' : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1in i hi1]
      have h0 : (∑ a : Fin (4 ^ (w i).natAbs), μ₂ ⟨i, a⟩) = 0 :=
        Finset.sum_eq_zero fun a _ => h2out i hi2' a
      omega
    · have hi1' : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, h2in i hi2]
      have h0 : (∑ a : Fin (4 ^ (w i).natAbs), μ₁ ⟨i, a⟩) = 0 :=
        Finset.sum_eq_zero fun a _ => h1out i hi1' a
      omega
  · intro i hi a
    have hi1 : i ∉ S₁ := fun h => hi (Finset.mem_union_left S₂ h)
    have hi2 : i ∉ S₂ := fun h => hi (Finset.mem_union_right S₁ h)
    simp [Finsupp.add_apply, h1out i hi1 a, h2out i hi2 a]

/-- Equivalence splitting `PosMono w (S₁ ∪ S₂)` into `PosMono w S₁ × PosMono w S₂` for disjoint
`S₁, S₂`. -/
def posMonoUnionEquiv {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)} (h : Disjoint S₁ S₂) :
    PosMono w S₁ × PosMono w S₂ ≃ PosMono w (S₁ ∪ S₂) where
  toFun pq i :=
    if h1 : i.1 ∈ posIndices w S₁ then pq.1 ⟨i.1, h1⟩
    else pq.2 ⟨i.1, by
      have hi := Finset.mem_filter.mp i.2
      refine Finset.mem_filter.mpr ⟨?_, hi.2⟩
      rcases Finset.mem_union.mp hi.1 with hS1 | hS2
      · exact absurd (Finset.mem_filter.mpr ⟨hS1, hi.2⟩) h1
      · exact hS2⟩
  invFun p :=
    (fun i => p ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_union_left S₂ (Finset.mem_filter.mp i.2).1,
        (Finset.mem_filter.mp i.2).2⟩⟩,
     fun j => p ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_union_right S₁ (Finset.mem_filter.mp j.2).1,
        (Finset.mem_filter.mp j.2).2⟩⟩)
  left_inv pq := by
    ext i
    · simp [i.2]
    · have hnot : i.1 ∉ posIndices w S₁ := by
        intro h1
        exact Finset.disjoint_left.mp h (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp i.2).1
      simp [hnot]
  right_inv p := by
    ext i
    by_cases h1 : i.1 ∈ posIndices w S₁ <;> simp [h1]

/-- Equivalence splitting `NegMono w (S₁ ∪ S₂)` into `NegMono w S₁ × NegMono w S₂` for disjoint
`S₁, S₂`. -/
def negMonoUnionEquiv {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)} (h : Disjoint S₁ S₂) :
    NegMono w S₁ × NegMono w S₂ ≃ NegMono w (S₁ ∪ S₂) where
  toFun pq i :=
    if h1 : i.1 ∈ negIndices w S₁ then pq.1 ⟨i.1, h1⟩
    else pq.2 ⟨i.1, by
      have hi := Finset.mem_filter.mp i.2
      refine Finset.mem_filter.mpr ⟨?_, hi.2⟩
      rcases Finset.mem_union.mp hi.1 with hS1 | hS2
      · exact absurd (Finset.mem_filter.mpr ⟨hS1, hi.2⟩) h1
      · exact hS2⟩
  invFun p :=
    (fun i => p ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_union_left S₂ (Finset.mem_filter.mp i.2).1,
        (Finset.mem_filter.mp i.2).2⟩⟩,
     fun j => p ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_union_right S₁ (Finset.mem_filter.mp j.2).1,
        (Finset.mem_filter.mp j.2).2⟩⟩)
  left_inv pq := by
    ext i
    · simp [i.2]
    · have hnot : i.1 ∉ negIndices w S₁ := by
        intro h1
        exact Finset.disjoint_left.mp h (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp i.2).1
      simp [hnot]
  right_inv p := by
    ext i
    by_cases h1 : i.1 ∈ negIndices w S₁ <;> simp [h1]

/-- `combineWordMono` splits additively across disjoint unions `S₁ ∪ S₂`. -/
theorem combineWordMono_union {d : Nat} (w : WordSig d) {S₁ S₂ : Finset (Fin d)}
    (h : Disjoint S₁ S₂) (p₁ : PosMono w S₁) (p₂ : PosMono w S₂)
    (q₁ : NegMono w S₁) (q₂ : NegMono w S₂) :
    combineWordMono w (S₁ ∪ S₂) (posMonoUnionEquiv w h (p₁, p₂)) (negMonoUnionEquiv w h (q₁, q₂)) =
      combineWordMono w S₁ p₁ q₁ + combineWordMono w S₂ p₂ q₂ := by
  ext v
  simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply]
  have hpos_split : posIndices w (S₁ ∪ S₂) = posIndices w S₁ ∪ posIndices w S₂ := by
    ext i; simp only [posIndices, Finset.mem_filter, Finset.mem_union]; tauto
  have hneg_split : negIndices w (S₁ ∪ S₂) = negIndices w S₁ ∪ negIndices w S₂ := by
    ext i; simp only [negIndices, Finset.mem_filter, Finset.mem_union]; tauto
  have hpos_eq :
      (if hv : v.1 ∈ posIndices w (S₁ ∪ S₂) then
        if posMonoUnionEquiv w h (p₁, p₂) ⟨v.1, hv⟩ = v.2 then 1 else 0
      else 0) =
      (if hv1 : v.1 ∈ posIndices w S₁ then if p₁ ⟨v.1, hv1⟩ = v.2 then 1 else 0 else 0) +
      (if hv2 : v.1 ∈ posIndices w S₂ then if p₂ ⟨v.1, hv2⟩ = v.2 then 1 else 0 else 0) := by
    by_cases hv1 : v.1 ∈ posIndices w S₁
    · have hv2 : v.1 ∉ posIndices w S₂ := fun h2 =>
        Finset.disjoint_left.mp h (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp h2).1
      have hv : v.1 ∈ posIndices w (S₁ ∪ S₂) := hpos_split ▸ Finset.mem_union_left _ hv1
      simp [hv, hv1, hv2, posMonoUnionEquiv]
    · by_cases hv2 : v.1 ∈ posIndices w S₂
      · have hv : v.1 ∈ posIndices w (S₁ ∪ S₂) := hpos_split ▸ Finset.mem_union_right _ hv2
        simp [hv, hv1, hv2, posMonoUnionEquiv]
      · have hv : v.1 ∉ posIndices w (S₁ ∪ S₂) := by rw [hpos_split]; simp [hv1, hv2]
        simp [hv, hv1, hv2]
  have hneg_eq :
      (if hv : v.1 ∈ negIndices w (S₁ ∪ S₂) then
        if negMonoUnionEquiv w h (q₁, q₂) ⟨v.1, hv⟩ = v.2 then 1 else 0
      else 0) =
      (if hv1 : v.1 ∈ negIndices w S₁ then if q₁ ⟨v.1, hv1⟩ = v.2 then 1 else 0 else 0) +
      (if hv2 : v.1 ∈ negIndices w S₂ then if q₂ ⟨v.1, hv2⟩ = v.2 then 1 else 0 else 0) := by
    by_cases hv1 : v.1 ∈ negIndices w S₁
    · have hv2 : v.1 ∉ negIndices w S₂ := fun h2 =>
        Finset.disjoint_left.mp h (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp h2).1
      have hv : v.1 ∈ negIndices w (S₁ ∪ S₂) := hneg_split ▸ Finset.mem_union_left _ hv1
      simp [hv, hv1, hv2, negMonoUnionEquiv]
    · by_cases hv2 : v.1 ∈ negIndices w S₂
      · have hv : v.1 ∈ negIndices w (S₁ ∪ S₂) := hneg_split ▸ Finset.mem_union_right _ hv2
        simp [hv, hv1, hv2, negMonoUnionEquiv]
      · have hv : v.1 ∉ negIndices w (S₁ ∪ S₂) := by rw [hneg_split]; simp [hv1, hv2]
        simp [hv, hv1, hv2]
  rw [hpos_eq, hneg_eq]
  omega

/-- Exact coefficient factorization of products of set-multilinear polynomials on disjoint
subsets `S₁, S₂`. -/
theorem coeff_mul_combineWordMono {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {f g : MvPolynomial (WordVar w) R}
    (hf : IsSetMultilinearOn w S₁ f) (hg : IsSetMultilinearOn w S₂ g)
    (p₁ : PosMono w S₁) (p₂ : PosMono w S₂) (q₁ : NegMono w S₁) (q₂ : NegMono w S₂) :
    (f * g).coeff
        (combineWordMono w (S₁ ∪ S₂) (posMonoUnionEquiv w hdisj (p₁, p₂))
          (negMonoUnionEquiv w hdisj (q₁, q₂))) =
      f.coeff (combineWordMono w S₁ p₁ q₁) * g.coeff (combineWordMono w S₂ p₂ q₂) := by
  rw [combineWordMono_union w hdisj p₁ p₂ q₁ q₂, MvPolynomial.coeff_mul]
  generalize hm₁ : combineWordMono w S₁ p₁ q₁ = m₁
  generalize hm₂ : combineWordMono w S₂ p₂ q₂ = m₂
  rw [Finset.sum_eq_single (m₁, m₂)]
  · classical
    rintro ⟨a, b⟩ hab hne
    have hsum : a + b = m₁ + m₂ := Finset.mem_antidiagonal.mp hab
    by_cases hfa : f.coeff a = 0
    · simp [hfa]
    · by_cases hgb : g.coeff b = 0
      · simp [hgb]
      · exfalso
        have ha_mem := MvPolynomial.mem_support_iff.mpr hfa
        have hb_mem := MvPolynomial.mem_support_iff.mpr hgb
        have ha_out := (hf a ha_mem).2
        have hb_out := (hg b hb_mem).2
        have ha_eq : a = m₁ := by
          ext v
          by_cases hv1 : v.1 ∈ S₁
          · have hv2 : v.1 ∉ S₂ := Finset.disjoint_left.mp hdisj hv1
            have hb0 : b v = 0 := hb_out v.1 hv2 v.2
            have hc20 : m₂ v = 0 := by
              have hnp : v.1 ∉ posIndices w S₂ := fun hp => hv2 (Finset.mem_filter.mp hp).1
              have hnn : v.1 ∉ negIndices w S₂ := fun hn => hv2 (Finset.mem_filter.mp hn).1
              rw [← hm₂, combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
                dite_eq_right hnp, dite_eq_right hnn]
            have hpt := congrArg (fun m : WordVar w →₀ Nat => m v) hsum
            simp only [Finsupp.add_apply, hb0, hc20, add_zero] at hpt
            exact hpt
          · have ha0 : a v = 0 := ha_out v.1 hv1 v.2
            have hc10 : m₁ v = 0 := by
              have hnp : v.1 ∉ posIndices w S₁ := fun hp => hv1 (Finset.mem_filter.mp hp).1
              have hnn : v.1 ∉ negIndices w S₁ := fun hn => hv1 (Finset.mem_filter.mp hn).1
              rw [← hm₁, combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
                dite_eq_right hnp, dite_eq_right hnn]
            rw [ha0, hc10]
        have hb_eq : b = m₂ := by
          ext v
          have hpt := congrArg (fun m : WordVar w →₀ Nat => m v) hsum
          simp only [Finsupp.add_apply, ha_eq] at hpt
          omega
        exact hne (Prod.ext ha_eq hb_eq)
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]

/-- **Disjoint-Subset Multiplicativity of `evalImbalancedRelRank`:**
Over every field `F`, for set-multilinear polynomials `f` on `S₁` and `g` on `S₂` with
`Disjoint S₁ S₂`, `evalImbalancedRelRank F w (S₁ ∪ S₂) (f * g) ≤ evalImbalancedRelRank F w S₁ f *
evalImbalancedRelRank F w S₂ g`. -/
theorem evalImbalancedRelRank_mul_le (F : Type) [Field F] {d : Nat} {w : WordSig d}
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {f g : MvPolynomial (WordVar w) F}
    (hf : IsSetMultilinearOn w S₁ f) (hg : IsSetMultilinearOn w S₂ g) :
    evalImbalancedRelRank F w (S₁ ∪ S₂) (f * g) ≤
      evalImbalancedRelRank F w S₁ f * evalImbalancedRelRank F w S₂ g := by
  classical
  have hsub : (imbalPDMatrix w (S₁ ∪ S₂) (f * g)).submatrix
      (posMonoUnionEquiv w hdisj) (negMonoUnionEquiv w hdisj) =
      kroneckerMat (imbalPDMatrix w S₁ f) (imbalPDMatrix w S₂ g) := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.submatrix_apply, imbalPDMatrix, Matrix.of_apply, kroneckerMat]
    exact coeff_mul_combineWordMono hdisj hf hg p₁ p₂ q₁ q₂
  have hrank : (imbalPDMatrix w (S₁ ∪ S₂) (f * g)).rank ≤
      (imbalPDMatrix w S₁ f).rank * (imbalPDMatrix w S₂ g).rank := by
    rw [← matrix_rank_submatrix_equiv (imbalPDMatrix w (S₁ ∪ S₂) (f * g))
      (posMonoUnionEquiv w hdisj) (negMonoUnionEquiv w hdisj), hsub]
    exact kroneckerMat_rank_le _ _
  unfold evalImbalancedRelRank
  rw [totalAbsWeight_union w hdisj, pow_add, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hrank

/-! ## Section 3: Set-Multilinear DAG Circuits over Word Signatures -/

/-- A single gate in a set-multilinear algebraic DAG circuit over word signature `w`. -/
inductive SetMultilinGate (R : Type) {d : Nat} (w : WordSig d) where
  | const (c : R)
  | var (i : Fin d) (a : Fin (4 ^ (w i).natAbs))
  | smul (c : R) (S : Finset (Fin d)) (input : Nat)
  | sum (S : Finset (Fin d)) (inputs : List Nat)
  | prod (S : Finset (Fin d)) (inputs : List Nat)
  deriving DecidableEq

/-- Syntactic variable-block subset `S ⊆ Fin d` computed by a `SetMultilinGate`. -/
def SetMultilinGate.blockSet {R : Type} {d : Nat} {w : WordSig d} :
    SetMultilinGate R w → Finset (Fin d)
  | .const _ => ∅
  | .var i _ => {i}
  | .smul _ S _ => S
  | .sum S _ => S
  | .prod S _ => S

/-- Predicate identifying linear (`sum` or `smul`) gates in a set-multilinear DAG. -/
def SetMultilinGate.isSum {R : Type} {d : Nat} {w : WordSig d} : SetMultilinGate R w → Bool
  | .smul _ _ _ => true
  | .sum _ _ => true
  | _ => false

/-- Set-multilinear unbounded-fan-in algebraic DAG circuit over coefficient ring `R` and word
signature `w : WordSig d`. -/
structure SetMultilinAlgCircuit (R : Type) {d : Nat} (w : WordSig d) where
  gates : List (SetMultilinGate R w)
  out : Nat

/-- Positive syntactic size `C.gates.length + 1` of a `SetMultilinAlgCircuit`. -/
def SetMultilinAlgCircuit.size {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Nat :=
  C.gates.length + 1

/-- Syntactic variable-block subset of wire `i` in `C` (`∅` if out of bounds). -/
def SetMultilinAlgCircuit.wireSet {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (i : Nat) : Finset (Fin d) :=
  match C.gates[i]? with
  | some g => g.blockSet
  | none => ∅

/-- Local set-multilinear well-formedness of gate `g` at index `bound`:
- every referenced wire index is `< bound`;
- a `sum` gate sums wires sharing its exact syntactic subset `S`;
- a `prod` gate multiplies wires whose syntactic subsets are pairwise disjoint and partition `S`,
  with each factor subset nonempty when `S` is nonempty (no trivial empty factors inflating
  fan-in). -/
def SetMultilinGate.WellFormed {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (bound : Nat) : SetMultilinGate R w → Prop
  | .const _ => True
  | .var _ _ => True
  | .smul _ S j => j < bound ∧ C.wireSet j = S
  | .sum S inputs =>
      ∀ j ∈ inputs, j < bound ∧ C.wireSet j = S
  | .prod S inputs =>
      (∀ j ∈ inputs, j < bound ∧ (C.wireSet j).Nonempty) ∧
      inputs.Pairwise (fun a b => Disjoint (C.wireSet a) (C.wireSet b)) ∧
      inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅ = S

/-- Global well-formedness of a `SetMultilinAlgCircuit`. -/
def SetMultilinAlgCircuit.WellFormed {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Prop :=
  (∀ i (hi : i < C.gates.length), (C.gates[i]'hi).WellFormed C i) ∧
    (C.gates.length = 0 ∨ C.out < C.gates.length)

/-- Evaluate a single `SetMultilinGate` against prior wire polynomials `vals`. -/
noncomputable def evalSetMultilinGate {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (vals : List (MvPolynomial (WordVar w) R)) :
    SetMultilinGate R w → MvPolynomial (WordVar w) R
  | .const c => MvPolynomial.C c
  | .var i a => MvPolynomial.X ⟨i, a⟩
  | .smul c _ j => c • polyAt vals j
  | .sum _ inputs => (inputs.map (polyAt vals)).sum
  | .prod _ inputs => (inputs.map (polyAt vals)).prod

/-- Prefix wire-evaluation table of a reversed list of `SetMultilinGate`s. -/
noncomputable def evalSetMultilinPrefix {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d} :
    List (SetMultilinGate R w) → List (MvPolynomial (WordVar w) R)
  | [] => []
  | g :: gs =>
      let prev := evalSetMultilinPrefix gs
      prev ++ [evalSetMultilinGate prev g]

/-- Length of `evalSetMultilinPrefix`. -/
theorem evalSetMultilinPrefix_length {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate R w)) :
    (evalSetMultilinPrefix gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [evalSetMultilinPrefix, ih]

/-- Wire-evaluation table of a `SetMultilinAlgCircuit`. -/
noncomputable def SetMultilinAlgCircuit.wireVals {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) : List (MvPolynomial (WordVar w) R) :=
  evalSetMultilinPrefix C.gates.reverse

/-- Formal polynomial evaluated at wire `i` of a `SetMultilinAlgCircuit`. -/
noncomputable def SetMultilinAlgCircuit.evalWire {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) (i : Nat) : MvPolynomial (WordVar w) R :=
  polyAt C.wireVals i

/-- Output polynomial computed by a `SetMultilinAlgCircuit`. -/
noncomputable def SetMultilinAlgCircuit.eval {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) : MvPolynomial (WordVar w) R :=
  C.evalWire C.out

/-- Product-depth of a single `SetMultilinGate` given prior product-depths `pds`. -/
def setMultilinGateProdDepth {R : Type} {d : Nat} {w : WordSig d} (pds : List Nat) :
    SetMultilinGate R w → Nat
  | .const _ => 0
  | .var _ _ => 0
  | .smul _ _ j => natAt pds j
  | .sum _ inputs => listMax (inputs.map (natAt pds))
  | .prod _ inputs => listMax (inputs.map (natAt pds)) + 1

/-- Prefix product-depth table for `SetMultilinGate`s. -/
def setMultilinProdDepthPrefix {R : Type} {d : Nat} {w : WordSig d} :
    List (SetMultilinGate R w) → List Nat
  | [] => []
  | g :: gs =>
      let prev := setMultilinProdDepthPrefix gs
      prev ++ [setMultilinGateProdDepth prev g]

/-- Length of `setMultilinProdDepthPrefix`. -/
theorem setMultilinProdDepthPrefix_length {R : Type} {d : Nat} {w : WordSig d}
    (gs : List (SetMultilinGate R w)) :
    (setMultilinProdDepthPrefix gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [setMultilinProdDepthPrefix, ih]

/-- Product-depth table of a `SetMultilinAlgCircuit`. -/
def SetMultilinAlgCircuit.wireProdDepths {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : List Nat :=
  setMultilinProdDepthPrefix C.gates.reverse

/-- Product-depth of wire `i` in a `SetMultilinAlgCircuit`. -/
def SetMultilinAlgCircuit.wireProdDepth {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (i : Nat) : Nat :=
  natAt C.wireProdDepths i

/-- Output product-depth of a `SetMultilinAlgCircuit`. -/
def SetMultilinAlgCircuit.prodDepth {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) : Nat :=
  C.wireProdDepth C.out

/-- Gate-level evaluation identity for well-formed `SetMultilinAlgCircuit`s. -/
theorem SetMultilinAlgCircuit.evalWire_eq_gate {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) :
    C.evalWire i = evalSetMultilinGate C.wireVals (C.gates[i]'hi) := by
  have haux : ∀ (gs : List (SetMultilinGate R w))
      (_hgs : ∀ j (hj : j < gs.length),
        match gs.reverse[j]'(by simpa using hj) with
        | .const _ => True
        | .var _ _ => True
        | .smul _ _ u => u < j
        | .sum _ ws => ∀ u ∈ ws, u < j
        | .prod _ ws => ∀ u ∈ ws, u < j)
      (k : Nat) (hk : k < gs.length),
      polyAt (evalSetMultilinPrefix gs) k =
        evalSetMultilinGate (evalSetMultilinPrefix gs)
          (gs.reverse[k]'(by simpa using hk)) := by
    intro gs
    induction gs with
    | nil => intro _ k hk; simp at hk
    | cons g tail ih =>
        intro hgs k hk
        have hlen := evalSetMultilinPrefix_length tail
        by_cases hk_lt : k < tail.length
        · have hsub : ∀ j (hj : j < tail.length),
              match tail.reverse[j]'(by simpa using hj) with
              | .const _ => True
              | .var _ _ => True
              | .smul _ _ u => u < j
              | .sum _ ws => ∀ u ∈ ws, u < j
              | .prod _ ws => ∀ u ∈ ws, u < j := by
            intro j hj
            have h1 := hgs j (Nat.lt_succ_of_lt hj)
            have hrev : (g :: tail).reverse[j]'(by simp; omega) =
                tail.reverse[j]'(by simpa using hj) := by
              simp only [List.reverse_cons]
              rw [List.getElem_append_left (by simpa using hj)]
            rwa [← hrev]
          have hrev_k : (g :: tail).reverse[k]'(by simp; omega) =
              tail.reverse[k]'(by simpa using hk_lt) := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_left (by simpa using hk_lt)]
          rw [evalSetMultilinPrefix, polyAt_append_left _ _ (by omega), ih hsub k hk_lt, hrev_k]
          have hwf_k := hsub k hk_lt
          cases hg_k : tail.reverse[k]'(by simpa using hk_lt) with
          | const _ => rfl
          | var _ _ => rfl
          | smul c _ u =>
              simp only [evalSetMultilinGate]
              rw [hg_k] at hwf_k
              rw [polyAt_append_left _ _ (by omega)]
          | sum _ ws =>
              simp only [evalSetMultilinGate]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              rw [hg_k] at hwf_k
              exact (polyAt_append_left _ _ (by have := hwf_k u hu; omega)).symm
          | prod _ ws =>
              simp only [evalSetMultilinGate]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              rw [hg_k] at hwf_k
              exact (polyAt_append_left _ _ (by have := hwf_k u hu; omega)).symm
        · have hk_eq : k = tail.length := by simp at hk; omega
          subst hk_eq
          have hrev_last : (g :: tail).reverse[tail.length]'(by simp) = g := by
            simp [List.reverse_cons]
          rw [hrev_last, evalSetMultilinPrefix]
          have hget : polyAt (evalSetMultilinPrefix tail ++
              [evalSetMultilinGate (evalSetMultilinPrefix tail) g]) tail.length =
              evalSetMultilinGate (evalSetMultilinPrefix tail) g := by
            simp [polyAt, hlen]
          rw [hget]
          have hwf_last := hgs tail.length (by simp)
          rw [hrev_last] at hwf_last
          cases g with
          | const _ => rfl
          | var _ _ => rfl
          | smul c _ u =>
              simp only [evalSetMultilinGate]
              rw [polyAt_append_left _ _ (by omega)]
          | sum _ ws =>
              simp only [evalSetMultilinGate]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              exact (polyAt_append_left _ _ (by have := hwf_last u hu; omega)).symm
          | prod _ ws =>
              simp only [evalSetMultilinGate]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              exact (polyAt_append_left _ _ (by have := hwf_last u hu; omega)).symm
  have hrev_wf : ∀ j (hj : j < C.gates.reverse.length),
      match C.gates.reverse.reverse[j]'(by simpa using hj) with
      | .const _ => True
      | .var _ _ => True
      | .smul _ _ u => u < j
      | .sum _ ws => ∀ u ∈ ws, u < j
      | .prod _ ws => ∀ u ∈ ws, u < j := by
    intro j hj
    have hj' : j < C.gates.length := by simpa using hj
    have hw := hWF.1 j hj'
    simp only [List.reverse_reverse]
    cases hg : C.gates[j]'hj' with
    | const _ => trivial
    | var _ _ => trivial
    | smul _ _ u => rw [hg] at hw; exact hw.1
    | sum _ ws => rw [hg] at hw; exact fun u hu => (hw u hu).1
    | prod _ ws => rw [hg] at hw; exact fun u hu => (hw.1 u hu).1
  have hres := haux C.gates.reverse hrev_wf i (by simpa using hi)
  simpa [SetMultilinAlgCircuit.evalWire, SetMultilinAlgCircuit.wireVals,
    List.reverse_reverse] using hres

/-- Gate-level product-depth identity for well-formed `SetMultilinAlgCircuit`s. -/
theorem SetMultilinAlgCircuit.wireProdDepth_eq_gate {R : Type} {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) {i : Nat} (hi : i < C.gates.length) :
    C.wireProdDepth i = setMultilinGateProdDepth C.wireProdDepths (C.gates[i]'hi) := by
  have haux : ∀ (gs : List (SetMultilinGate R w))
      (_hgs : ∀ j (hj : j < gs.length),
        match gs.reverse[j]'(by simpa using hj) with
        | .const _ => True
        | .var _ _ => True
        | .smul _ _ u => u < j
        | .sum _ ws => ∀ u ∈ ws, u < j
        | .prod _ ws => ∀ u ∈ ws, u < j)
      (k : Nat) (hk : k < gs.length),
      natAt (setMultilinProdDepthPrefix gs) k =
        setMultilinGateProdDepth (setMultilinProdDepthPrefix gs)
          (gs.reverse[k]'(by simpa using hk)) := by
    intro gs
    induction gs with
    | nil => intro _ k hk; simp at hk
    | cons g tail ih =>
        intro hgs k hk
        have hlen := setMultilinProdDepthPrefix_length tail
        by_cases hk_lt : k < tail.length
        · have hsub : ∀ j (hj : j < tail.length),
              match tail.reverse[j]'(by simpa using hj) with
              | .const _ => True
              | .var _ _ => True
              | .smul _ _ u => u < j
              | .sum _ ws => ∀ u ∈ ws, u < j
              | .prod _ ws => ∀ u ∈ ws, u < j := by
            intro j hj
            have h1 := hgs j (Nat.lt_succ_of_lt hj)
            have hrev : (g :: tail).reverse[j]'(by simp; omega) =
                tail.reverse[j]'(by simpa using hj) := by
              simp only [List.reverse_cons]
              rw [List.getElem_append_left (by simpa using hj)]
            rwa [← hrev]
          have hrev_k : (g :: tail).reverse[k]'(by simp; omega) =
              tail.reverse[k]'(by simpa using hk_lt) := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_left (by simpa using hk_lt)]
          rw [setMultilinProdDepthPrefix, natAt_append_left _ _ (by omega), ih hsub k hk_lt, hrev_k]
          have hwf_k := hsub k hk_lt
          cases hg_k : tail.reverse[k]'(by simpa using hk_lt) with
          | const _ => rfl
          | var _ _ => rfl
          | smul _ _ u =>
              simp only [setMultilinGateProdDepth]
              rw [hg_k] at hwf_k
              rw [natAt_append_left _ _ (by omega)]
          | sum _ ws =>
              simp only [setMultilinGateProdDepth]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              rw [hg_k] at hwf_k
              exact (natAt_append_left _ _ (by have := hwf_k u hu; omega)).symm
          | prod _ ws =>
              simp only [setMultilinGateProdDepth]
              congr 1; congr 1
              refine List.map_congr_left fun u hu => ?_
              rw [hg_k] at hwf_k
              exact (natAt_append_left _ _ (by have := hwf_k u hu; omega)).symm
        · have hk_eq : k = tail.length := by simp at hk; omega
          subst hk_eq
          have hrev_last : (g :: tail).reverse[tail.length]'(by simp) = g := by
            simp [List.reverse_cons]
          rw [hrev_last, setMultilinProdDepthPrefix]
          have hget : natAt (setMultilinProdDepthPrefix tail ++
              [setMultilinGateProdDepth (setMultilinProdDepthPrefix tail) g]) tail.length =
              setMultilinGateProdDepth (setMultilinProdDepthPrefix tail) g := by
            simp [natAt, hlen]
          rw [hget]
          have hwf_last := hgs tail.length (by simp)
          rw [hrev_last] at hwf_last
          cases g with
          | const _ => rfl
          | var _ _ => rfl
          | smul _ _ u =>
              simp only [setMultilinGateProdDepth]
              rw [natAt_append_left _ _ (by omega)]
          | sum _ ws =>
              simp only [setMultilinGateProdDepth]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              exact (natAt_append_left _ _ (by have := hwf_last u hu; omega)).symm
          | prod _ ws =>
              simp only [setMultilinGateProdDepth]
              congr 1; congr 1
              refine List.map_congr_left fun u hu => ?_
              exact (natAt_append_left _ _ (by have := hwf_last u hu; omega)).symm
  have hrev_wf : ∀ j (hj : j < C.gates.reverse.length),
      match C.gates.reverse.reverse[j]'(by simpa using hj) with
      | .const _ => True
      | .var _ _ => True
      | .smul _ _ u => u < j
      | .sum _ ws => ∀ u ∈ ws, u < j
      | .prod _ ws => ∀ u ∈ ws, u < j := by
    intro j hj
    have hj' : j < C.gates.length := by simpa using hj
    have hw := hWF.1 j hj'
    simp only [List.reverse_reverse]
    cases hg : C.gates[j]'hj' with
    | const _ => trivial
    | var _ _ => trivial
    | smul _ _ u => rw [hg] at hw; exact hw.1
    | sum _ ws => rw [hg] at hw; exact fun u hu => (hw u hu).1
    | prod _ ws => rw [hg] at hw; exact fun u hu => (hw.1 u hu).1
  have hres := haux C.gates.reverse hrev_wf i (by simpa using hi)
  simpa [SetMultilinAlgCircuit.wireProdDepth, SetMultilinAlgCircuit.wireProdDepths,
    List.reverse_reverse] using hres

/-- Helper: product of a list of set-multilinear polynomials on pairwise disjoint subsets is
set-multilinear on the fold-union of their subsets. -/
theorem isSetMultilinearOn_list_prod {R : Type} [CommSemiring R] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit R w) (inputs : List Nat)
    (hsm : ∀ j ∈ inputs, IsSetMultilinearOn w (C.wireSet j) (C.evalWire j))
    (hpw : inputs.Pairwise (fun a b => Disjoint (C.wireSet a) (C.wireSet b))) :
    IsSetMultilinearOn w (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
      (inputs.map C.evalWire).prod := by
  induction inputs with
  | nil =>
      simp only [List.foldr_nil, List.map_nil, List.prod_nil]
      simpa [MvPolynomial.C_1] using isSetMultilinearOn_C (R := R) w (1 : R)
  | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_a, hpw_tl⟩
      have hdisj_union : Disjoint (C.wireSet a) (tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅) := by
        clear ih hsm hpw_tl hpw
        induction tl with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hdisj_a b (by simp), ihb (fun x hx => hdisj_a x (by simp [hx]))⟩
      exact isSetMultilinearOn_mul hdisj_union
        (hsm a (by simp))
        (ih (fun j hj => hsm j (by simp [hj])) hpw_tl)

/-- Every wire `i` of a well-formed `SetMultilinAlgCircuit` evaluates to a polynomial that is
set-multilinear on `C.wireSet i`. -/
theorem SetMultilinAlgCircuit.evalWire_isSetMultilinearOn {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ i : Nat, IsSetMultilinearOn w (C.wireSet i) (C.evalWire i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      by_cases hi : i < C.gates.length
      · have heq := C.evalWire_eq_gate hWF hi
        have hws : C.wireSet i = (C.gates[i]'hi).blockSet := by
          simp [SetMultilinAlgCircuit.wireSet, hi]
        have hgw := hWF.1 i hi
        rw [heq, hws]
        cases hg : C.gates[i]'hi with
        | const c =>
            simpa [evalSetMultilinGate, SetMultilinGate.blockSet] using isSetMultilinearOn_C w c
        | var idx a =>
            simpa [evalSetMultilinGate, SetMultilinGate.blockSet] using
              isSetMultilinearOn_X (R := R) w idx a
        | smul c S j =>
            rw [hg] at hgw
            simp only [evalSetMultilinGate, SetMultilinGate.blockSet]
            have hj_sm : IsSetMultilinearOn w S (polyAt C.wireVals j) := by
              rw [← hgw.2]; exact ih j hgw.1
            exact isSetMultilinearOn_smul c hj_sm
        | sum S inputs =>
            rw [hg] at hgw
            simp only [evalSetMultilinGate, SetMultilinGate.blockSet]
            have hsum_sm : ∀ (ls : List Nat),
                (∀ j ∈ ls, j < i ∧ C.wireSet j = S) →
                IsSetMultilinearOn w S (ls.map (polyAt C.wireVals)).sum := by
              intro ls hls
              induction ls with
              | nil => exact isSetMultilinearOn_zero w S
              | cons a tl iht =>
                  simp only [List.map_cons, List.sum_cons]
                  have ha := hls a (by simp)
                  have ha_sm : IsSetMultilinearOn w S (polyAt C.wireVals a) := by
                    rw [← ha.2]; exact ih a ha.1
                  exact isSetMultilinearOn_add ha_sm (iht fun j hj => hls j (by simp [hj]))
            exact hsum_sm inputs hgw
        | prod S inputs =>
            rw [hg] at hgw
            simp only [evalSetMultilinGate, SetMultilinGate.blockSet]
            rw [← hgw.2.2]
            exact isSetMultilinearOn_list_prod C inputs
              (fun j hj => ih j (hgw.1 j hj).1) hgw.2.1
      · have hzero : C.evalWire i = 0 := by
          simp only [SetMultilinAlgCircuit.evalWire, polyAt]
          have hlen : C.wireVals.length = C.gates.length := by
            simp [SetMultilinAlgCircuit.wireVals, evalSetMultilinPrefix_length]
          have : C.wireVals[i]? = none := List.getElem?_eq_none (by omega)
          simp [this]
        rw [hzero]
        exact isSetMultilinearOn_zero w (C.wireSet i)

/-- **DAG Non-Sum Span Lemma:** Every wire `i < C.gates.length` of a well-formed
`SetMultilinAlgCircuit` has its polynomial in the `R`-span of the non-sum gates at indices
`j ≤ i` sharing `C.wireSet i` and having `C.wireProdDepth j ≤ C.wireProdDepth i`. Hence its
`evalImbalancedRelRank` is bounded by the sum of the ranks of those `≤ C.gates.length` non-sum
gates, avoiding any tree-unwinding blowup. -/
theorem SetMultilinAlgCircuit.evalWire_in_nonSum_span {R : Type} [CommRing R] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit R w) (hWF : C.WellFormed) :
    ∀ i (_hi : i < C.gates.length),
      ∃ coeffs : Fin C.gates.length → R,
        (∀ k : Fin C.gates.length,
          coeffs k ≠ 0 →
            (C.gates[k.val]'k.isLt).isSum = false ∧
            C.wireSet k.val = C.wireSet i ∧
            C.wireProdDepth k.val ≤ C.wireProdDepth i) ∧
        C.evalWire i = ∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro hi
      have hge := C.evalWire_eq_gate hWF hi
      have hpd := C.wireProdDepth_eq_gate hWF hi
      have hgw := hWF.1 i hi
      cases hg : C.gates[i]'hi with
      | const c =>
          refine ⟨fun k => if k.val = i then 1 else 0, ?_, ?_⟩
          · intro k hk
            have hki : k.val = i := by by_contra hne; simp [hne] at hk
            refine ⟨?_, by rw [hki], by rw [hki]⟩
            have : C.gates[k.val]'k.isLt = C.gates[i]'hi := by congr 1
            rw [this, hg]; rfl
          · rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro k _ hne
              have : k.val ≠ i := fun h => hne (Fin.ext h)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      | var idx a =>
          refine ⟨fun k => if k.val = i then 1 else 0, ?_, ?_⟩
          · intro k hk
            have hki : k.val = i := by by_contra hne; simp [hne] at hk
            refine ⟨?_, by rw [hki], by rw [hki]⟩
            have : C.gates[k.val]'k.isLt = C.gates[i]'hi := by congr 1
            rw [this, hg]; rfl
          · rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro k _ hne
              have : k.val ≠ i := fun h => hne (Fin.ext h)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      | prod S inputs =>
          refine ⟨fun k => if k.val = i then 1 else 0, ?_, ?_⟩
          · intro k hk
            have hki : k.val = i := by by_contra hne; simp [hne] at hk
            refine ⟨?_, by rw [hki], by rw [hki]⟩
            have : C.gates[k.val]'k.isLt = C.gates[i]'hi := by congr 1
            rw [this, hg]; rfl
          · rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro k _ hne
              have : k.val ≠ i := fun h => hne (Fin.ext h)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      | smul c S j =>
          rw [hg] at hge hpd hgw
          have hws_i : C.wireSet i = S := by
            simp [SetMultilinAlgCircuit.wireSet, hi, hg, SetMultilinGate.blockSet]
          obtain ⟨cj, hcj_supp, hcj_eq⟩ := ih j hgw.1 (Nat.lt_trans hgw.1 hi)
          refine ⟨fun k => c * cj k, ?_, ?_⟩
          · intro k hk
            have hkj : cj k ≠ 0 := fun h0 => hk (by simp [h0])
            have hs := hcj_supp k hkj
            refine ⟨hs.1, hs.2.1.trans (hgw.2.trans hws_i.symm), ?_⟩
            have hpd_eq : C.wireProdDepth i = C.wireProdDepth j := hpd
            rw [hpd_eq]; exact hs.2.2
          · rw [hge]
            change c • C.evalWire j = _
            rw [hcj_eq, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => (mul_smul c (cj k) _).symm
      | sum S inputs =>
          rw [hg] at hge hpd hgw
          have hws_i : C.wireSet i = S := by simp [SetMultilinAlgCircuit.wireSet, hi, hg,
            SetMultilinGate.blockSet]
          have hlist_span : ∀ (ls : List Nat),
              (∀ j ∈ ls, j < i ∧ C.wireSet j = S ∧ C.wireProdDepth j ≤ C.wireProdDepth i) →
              ∃ coeffs : Fin C.gates.length → R,
                (∀ k : Fin C.gates.length, coeffs k ≠ 0 →
                  (C.gates[k.val]'k.isLt).isSum = false ∧
                  C.wireSet k.val = S ∧
                  C.wireProdDepth k.val ≤ C.wireProdDepth i) ∧
                (ls.map (polyAt C.wireVals)).sum =
                  ∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val := by
            intro ls hls
            induction ls with
            | nil =>
                refine ⟨fun _ => 0, fun _ hk => absurd rfl hk, by simp⟩
            | cons a tl iht =>
                have ha := hls a (by simp)
                obtain ⟨ca, hca_supp, hca_eq⟩ := ih a ha.1 (Nat.lt_trans ha.1 hi)
                obtain ⟨ct, hct_supp, hct_eq⟩ := iht (fun j hj => hls j (by simp [hj]))
                refine ⟨fun k => ca k + ct k, ?_, ?_⟩
                · intro k hk
                  by_cases h1 : ca k ≠ 0
                  · have h := hca_supp k h1
                    exact ⟨h.1, h.2.1.trans ha.2.1, h.2.2.trans ha.2.2⟩
                  · push Not at h1
                    have h2 : ct k ≠ 0 := by intro h2; exact hk (by simp [h1, h2])
                    exact hct_supp k h2
                · simp only [List.map_cons, List.sum_cons]
                  change C.evalWire a + (tl.map (polyAt C.wireVals)).sum = _
                  rw [hca_eq, hct_eq, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm
          have hls_ok : ∀ j ∈ inputs, j < i ∧ C.wireSet j = S ∧
              C.wireProdDepth j ≤ C.wireProdDepth i := by
            intro j hj
            refine ⟨(hgw j hj).1, (hgw j hj).2, ?_⟩
            rw [hpd]
            exact le_listMax (List.mem_map.mpr ⟨j, hj, rfl⟩)
          obtain ⟨coeffs, hsupp, hsum⟩ := hlist_span inputs hls_ok
          refine ⟨coeffs, ?_, ?_⟩
          · intro k hk
            have h := hsupp k hk
            exact ⟨h.1, h.2.1.trans hws_i.symm, h.2.2⟩
          · rw [hge]
            exact hsum

/-- Direct rank consequence of `evalWire_in_nonSum_span`: if every non-sum gate `k` sharing
`C.wireSet i` with `C.wireProdDepth k ≤ C.wireProdDepth i` satisfies
`evalImbalancedRelRank F w (C.wireSet i) (C.evalWire k) ≤ B`, then
`evalImbalancedRelRank F w (C.wireSet i) (C.evalWire i) ≤ C.size * B`. -/
theorem SetMultilinAlgCircuit.evalWire_relRank_le_of_nonSum {F : Type} [Field F] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {B : ℚ} (hB : 0 ≤ B)
    (hnonSum : ∀ k : Fin C.gates.length,
      (C.gates[k.val]'k.isLt).isSum = false →
      C.wireSet k.val = C.wireSet i →
      C.wireProdDepth k.val ≤ C.wireProdDepth i →
      evalImbalancedRelRank F w (C.wireSet i) (C.evalWire k.val) ≤ B) :
    evalImbalancedRelRank F w (C.wireSet i) (C.evalWire i) ≤ (C.size : ℚ) * B := by
  obtain ⟨coeffs, hsupp, heq⟩ := C.evalWire_in_nonSum_span hWF i hi
  rw [heq]
  calc evalImbalancedRelRank F w (C.wireSet i)
        (∑ k : Fin C.gates.length, coeffs k • C.evalWire k.val)
      ≤ ∑ k : Fin C.gates.length,
          evalImbalancedRelRank F w (C.wireSet i) (coeffs k • C.evalWire k.val) :=
        evalImbalancedRelRank_finset_sum_le F w (C.wireSet i) Finset.univ _
    _ ≤ ∑ _k : Fin C.gates.length, B := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hc : coeffs k = 0
        · simp [hc, hB]
        · have hs := hsupp k hc
          exact (evalImbalancedRelRank_smul_le F w (C.wireSet i) (coeffs k) _).trans
            (hnonSum k hs.1 hs.2.1 hs.2.2)
    _ = (C.gates.length : ℚ) * B := by simp
    _ ≤ (C.size : ℚ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        unfold SetMultilinAlgCircuit.size
        exact_mod_cast Nat.le_succ C.gates.length

/-! ## Section 4: Fibonacci Sturmian Imbalanced Word & Exact `IMM_{n,d}` Projection -/

/-- Cassini's quadratic identity: for every `r ≥ 1`,
`(F_{r+1})² - F_{r+1} · F_r - (F_r)² = (-1)^r`. -/
theorem fib_cassini_quadratic : ∀ r : Nat, 1 ≤ r →
    ((Nat.fib (r + 1) : ℤ) ^ 2 - (Nat.fib (r + 1) : ℤ) * (Nat.fib r : ℤ) -
      (Nat.fib r : ℤ) ^ 2) = (-1 : ℤ) ^ r
  | 0, h => by omega
  | 1, _ => by norm_num [Nat.fib]
  | r + 1, _ => by
      by_cases hr : r = 0
      · subst hr; norm_num [Nat.fib]
      · have ih := fib_cassini_quadratic r (by omega)
        have hstep : (Nat.fib (r + 2) : ℤ) = (Nat.fib (r + 1) : ℤ) + (Nat.fib r : ℤ) := by
          have hnat : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := by
            rw [Nat.fib_add_two]; omega
          exact_mod_cast hnat
        have hring :
            ((Nat.fib (r + 1) : ℤ) + (Nat.fib r : ℤ)) ^ 2 -
              ((Nat.fib (r + 1) : ℤ) + (Nat.fib r : ℤ)) * (Nat.fib (r + 1) : ℤ) -
              (Nat.fib (r + 1) : ℤ) ^ 2 =
            -(((Nat.fib (r + 1) : ℤ) ^ 2 - (Nat.fib (r + 1) : ℤ) * (Nat.fib r : ℤ) -
              (Nat.fib r : ℤ) ^ 2)) := by ring
        rw [hstep, hring, ih, pow_succ]
        ring

/-- Helper: if `5 ∣ x ^ 2` for an integer `x`, then `5 ∣ x`. -/
private theorem five_dvd_of_five_dvd_sq {x : ℤ} (h : (5 : ℤ) ∣ x ^ 2) : (5 : ℤ) ∣ x := by
  have hm : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h with ⟨k, hk⟩
  have hsq : x ^ 2 % 5 = 0 := by omega
  rcases hm with h0 | h1 | h2 | h3 | h4
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso; have : (x % 5) ^ 2 % 5 = x ^ 2 % 5 := by simp [pow_two, Int.mul_emod]
    rw [h1, hsq] at this; norm_num at this
  · exfalso; have : (x % 5) ^ 2 % 5 = x ^ 2 % 5 := by simp [pow_two, Int.mul_emod]
    rw [h2, hsq] at this; norm_num at this
  · exfalso; have : (x % 5) ^ 2 % 5 = x ^ 2 % 5 := by simp [pow_two, Int.mul_emod]
    rw [h3, hsq] at this; norm_num at this
  · exfalso; have : (x % 5) ^ 2 % 5 = x ^ 2 % 5 := by simp [pow_two, Int.mul_emod]
    rw [h4, hsq] at this; norm_num at this

/-- No nonzero natural numbers `(a, b)` satisfy the golden-ratio norm equation
`b² - a b - a² = 0`. -/
theorem no_nonzero_golden_norm : ∀ (n a b : Nat), a + b ≤ n →
    (b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2 = 0 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero => intro a b h _; omega
  | succ n ih =>
      intro a b hle heq
      by_cases hab : a + b = 0
      · omega
      · have hsq : (2 * (b : ℤ) - (a : ℤ)) ^ 2 = 5 * (a : ℤ) ^ 2 := by
          have : (2 * (b : ℤ) - (a : ℤ)) ^ 2 - 5 * (a : ℤ) ^ 2 =
              4 * ((b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2) := by ring
          linarith
        have h5_sq : (5 : ℤ) ∣ (2 * (b : ℤ) - (a : ℤ)) ^ 2 := ⟨(a : ℤ) ^ 2, hsq⟩
        obtain ⟨k, hk⟩ := five_dvd_of_five_dvd_sq h5_sq
        have h5_a2 : (5 : ℤ) ∣ (a : ℤ) ^ 2 := ⟨k ^ 2, by nlinarith⟩
        obtain ⟨a', ha'⟩ := five_dvd_of_five_dvd_sq h5_a2
        have h5_b2 : (5 : ℤ) ∣ (b : ℤ) ^ 2 := by
          have : (b : ℤ) ^ 2 = (a : ℤ) * (b : ℤ) + (a : ℤ) ^ 2 := by linarith
          rw [this, ha']
          exact ⟨a' * (b : ℤ) + 5 * a' ^ 2, by ring⟩
        obtain ⟨b', hb'⟩ := five_dvd_of_five_dvd_sq h5_b2
        have ha_nat : 5 ∣ a := ⟨a'.toNat, by omega⟩
        have hb_nat : 5 ∣ b := ⟨b'.toNat, by omega⟩
        obtain ⟨a0, rfl⟩ := ha_nat
        obtain ⟨b0, rfl⟩ := hb_nat
        have heq0 : (b0 : ℤ) ^ 2 - (a0 : ℤ) * (b0 : ℤ) - (a0 : ℤ) ^ 2 = 0 := by
          have : ((5 * b0 : Nat) : ℤ) ^ 2 - ((5 * a0 : Nat) : ℤ) * ((5 * b0 : Nat) : ℤ) -
              ((5 * a0 : Nat) : ℤ) ^ 2 =
              25 * ((b0 : ℤ) ^ 2 - (a0 : ℤ) * (b0 : ℤ) - (a0 : ℤ) ^ 2) := by push_cast; ring
          linarith
        have hlt : a0 + b0 ≤ n := by omega
        obtain ⟨ha0, hb0⟩ := ih a0 b0 hlt heq0
        omega

/-- **Elementary Fibonacci Diophantine Separation (`fib_diophantine_separation`):**
For `r ≥ 2` and any natural numbers `a, b` with `1 ≤ a + b` and `2 * (a + b) ≤ Nat.fib r`,
`Nat.fib r ≤ 2 * (a + b) * |a * F_{r+1} - b * F_r|`. -/
theorem fib_diophantine_separation {r a b : Nat} (hr : 2 ≤ r)
    (hpos : 1 ≤ a + b) (hsmall : 2 * (a + b) ≤ Nat.fib r) :
    Nat.fib r ≤ 2 * (a + b) * ((a : ℤ) * (Nat.fib (r + 1) : ℤ) - (b : ℤ) * (Nat.fib r : ℤ)).natAbs := by
  set Fr : ℤ := (Nat.fib r : ℤ)
  set Fr1 : ℤ := (Nat.fib (r + 1) : ℤ)
  set x : ℤ := (a : ℤ) * Fr1 - (b : ℤ) * Fr
  have hcas := fib_cassini_quadratic r (by omega)
  have hid : x * ((a : ℤ) * (Fr1 - Fr) + (b : ℤ) * Fr) =
      (-1 : ℤ) ^ r * (a : ℤ) ^ 2 - Fr ^ 2 * ((b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2) := by
    have h1 : x * ((a : ℤ) * (Fr1 - Fr) + (b : ℤ) * Fr) =
        (a : ℤ) ^ 2 * (Fr1 ^ 2 - Fr1 * Fr - Fr ^ 2) -
          Fr ^ 2 * ((b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2) := by
      dsimp only [x]; ring
    rw [h1, hcas]; ring
  have hnorm_ne : (b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨ha0, hb0⟩ := no_nonzero_golden_norm (a + b) a b le_rfl h0
    omega
  have hnorm_ge : (1 : ℤ) ≤ |(b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2| := by
    have : 0 < |(b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2| := abs_pos.mpr hnorm_ne
    omega
  have hFr_nonneg : 0 ≤ Fr := Nat.cast_nonneg _
  have hFr_pos : 0 < Fr := by
    have h1 : 1 ≤ Nat.fib r := by
      have h2 : Nat.fib 2 ≤ Nat.fib r := Nat.fib_mono hr
      simpa [Nat.fib] using h2
    have h1z : (1 : ℤ) ≤ Fr := Int.ofNat_le.mpr h1
    omega
  have hFr_diff : 0 ≤ Fr1 - Fr ∧ Fr1 - Fr ≤ Fr := by
    have hprev : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.fib_add_two]
      omega
    have hle : Nat.fib (r - 1) ≤ Nat.fib r := Nat.fib_mono (by omega)
    constructor <;> omega
  have hfac_nonneg : 0 ≤ (a : ℤ) * (Fr1 - Fr) + (b : ℤ) * Fr := by
    nlinarith
  have hfac_le : (a : ℤ) * (Fr1 - Fr) + (b : ℤ) * Fr ≤ ((a + b : Nat) : ℤ) * Fr := by
    push_cast
    nlinarith
  have hpow_abs : |(-1 : ℤ) ^ r * (a : ℤ) ^ 2| = (a : ℤ) ^ 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (sq_nonneg _)]
  have hterm_ge : Fr ^ 2 ≤ |Fr ^ 2 * ((b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2)| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have ha_sq_le : 4 * (a : ℤ) ^ 2 ≤ Fr ^ 2 := by
    have ha_le : 2 * (a : ℤ) ≤ Fr := by omega
    nlinarith
  have htri : Fr ^ 2 - (a : ℤ) ^ 2 ≤ |x * ((a : ℤ) * (Fr1 - Fr) + (b : ℤ) * Fr)| := by
    rw [hid]
    have hsub := abs_sub_abs_le_abs_sub
      (Fr ^ 2 * ((b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) - (a : ℤ) ^ 2))
      ((-1 : ℤ) ^ r * (a : ℤ) ^ 2)
    rw [abs_sub_comm, hpow_abs] at hsub
    linarith
  have hprod_ge : Fr ^ 2 ≤ 2 * |x| * (((a + b : Nat) : ℤ) * Fr) := by
    have hlhs : |x * ((a : ℤ) * (Fr1 - Fr) + (b : ℤ) * Fr)| ≤ |x| * (((a + b : Nat) : ℤ) * Fr) := by
      rw [abs_mul, abs_of_nonneg hfac_nonneg]
      exact mul_le_mul_of_nonneg_left hfac_le (abs_nonneg _)
    nlinarith
  have hcancel : Fr ≤ 2 * ((a + b : Nat) : ℤ) * |x| := by
    have : Fr * Fr ≤ (2 * ((a + b : Nat) : ℤ) * |x|) * Fr := by nlinarith
    exact le_of_mul_le_mul_right this hFr_pos
  have habs_nat : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
  rw [habs_nat] at hcancel
  have hcast : ((Nat.fib r : Nat) : ℤ) ≤ ((2 * (a + b) * x.natAbs : Nat) : ℤ) := by
    dsimp only [Fr] at hcancel
    push_cast at hcancel ⊢
    linarith
  exact Nat.cast_le.mp hcast

/-- Greedy Sturmian prefix-sum schedule maintaining `0 ≤ fibPrefixSum r k < Nat.fib (r + 2)`. -/
def fibPrefixSum (r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let s := fibPrefixSum r k
      if s < Nat.fib r then s + Nat.fib (r + 1) else s - Nat.fib r

/-- The Sturmian imbalanced Fibonacci word `fibSturmianWord r d : WordSig d` with weights in
`{+F_{r+1}, -F_r}`. -/
def fibSturmianWord (r d : Nat) : WordSig d :=
  fun i => if fibPrefixSum r i.val < Nat.fib r then (Nat.fib (r + 1) : ℤ) else -((Nat.fib r : ℤ))

/-- For `r ≥ 1`, every entry of `fibSturmianWord r d` is nonzero. -/
theorem fibSturmianWord_isNonzero {r d : Nat} (hr : 1 ≤ r) :
    IsNonzeroWord (fibSturmianWord r d) := by
  intro i
  unfold fibSturmianWord
  have hfr : 1 ≤ Nat.fib r := by
    have := Nat.fib_mono hr; simpa [Nat.fib] using this
  have hfr1 : 1 ≤ Nat.fib (r + 1) := by
    have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
  split_ifs <;> omega

/-- Every prefix sum stays strictly below `Nat.fib (r + 2)` (for `r ≥ 1`). -/
theorem fibPrefixSum_lt {r : Nat} (hr : 1 ≤ r) : ∀ k : Nat, fibPrefixSum r k < Nat.fib (r + 2)
  | 0 => by
      have h : 1 ≤ Nat.fib (r + 2) := by
        have := Nat.fib_mono (show 1 ≤ r + 2 by omega); simpa [Nat.fib] using this
      simp only [fibPrefixSum]; omega
  | k + 1 => by
      have ih := fibPrefixSum_lt hr k
      have hfib : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := by
        rw [Nat.fib_add_two]; omega
      simp only [fibPrefixSum]
      split_ifs with hlt <;> omega

/-- Upper bound `Nat.fib (r + 2) ≤ 3 * Nat.fib r` for `r ≥ 1`. -/
theorem fib_add_two_le_three_mul {r : Nat} (hr : 1 ≤ r) :
    Nat.fib (r + 2) ≤ 3 * Nat.fib r := by
  have h1 : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := by rw [Nat.fib_add_two]; omega
  have h2 : Nat.fib (r + 1) ≤ 2 * Nat.fib r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hstep : Nat.fib (k + 1 + 1) = Nat.fib (k + 1) + Nat.fib k := by
      change Nat.fib (k + 2) = _; rw [Nat.fib_add_two]; omega
    have hmono : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
    omega
  omega

/-- Exact agreement between `fibPrefixSum r d` and `signedWeight (fibSturmianWord r d) Finset.univ`. -/
theorem fibPrefixSum_eq_signedWeight {r d : Nat} :
    (fibPrefixSum r d : ℤ) = signedWeight (fibSturmianWord r d) Finset.univ := by
  induction d with
  | zero => simp [fibPrefixSum, signedWeight]
  | succ d ih =>
      unfold signedWeight
      rw [Fin.sum_univ_castSucc]
      have hprev : (∑ i : Fin d, fibSturmianWord r (d + 1) i.castSucc) =
          signedWeight (fibSturmianWord r d) Finset.univ := by
        unfold signedWeight
        refine Finset.sum_congr rfl fun i _ => rfl
      rw [hprev, ← ih]
      simp only [fibPrefixSum, fibSturmianWord, Fin.val_last]
      split_ifs with hlt
      · push_cast; ring
      · have hge : Nat.fib r ≤ fibPrefixSum r d := Nat.le_of_not_gt hlt
        rw [Nat.cast_sub hge]
        ring

/-- Every nonempty subset `S ⊆ Fin d` with `2 * S.card ≤ Nat.fib r` has large imbalanced weight
under `fibSturmianWord r d`: `Nat.fib r ≤ 2 * S.card * |signedWeight (fibSturmianWord r d) S|`. -/
theorem fibSturmianWord_subset_imbalance {r d : Nat} (hr : 2 ≤ r) {S : Finset (Fin d)}
    (hne : S.Nonempty) (hsmall : 2 * S.card ≤ Nat.fib r) :
    Nat.fib r ≤ 2 * S.card * (signedWeight (fibSturmianWord r d) S).natAbs := by
  have hw := fibSturmianWord_isNonzero (d := d) (by omega : 1 ≤ r)
  set P := posIndices (fibSturmianWord r d) S
  set N := negIndices (fibSturmianWord r d) S
  have hcard : P.card + N.card = S.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_posIndices_negIndices _ S),
      posIndices_union_negIndices hw S]
  have hsgn : signedWeight (fibSturmianWord r d) S =
      (P.card : ℤ) * (Nat.fib (r + 1) : ℤ) - (N.card : ℤ) * (Nat.fib r : ℤ) := by
    unfold signedWeight
    rw [← posIndices_union_negIndices hw S, Finset.sum_union (disjoint_posIndices_negIndices _ S)]
    have hP : ∑ i ∈ P, fibSturmianWord r d i = (P.card : ℤ) * (Nat.fib (r + 1) : ℤ) := by
      have hconst : ∀ i ∈ P, fibSturmianWord r d i = (Nat.fib (r + 1) : ℤ) := by
        intro i hi
        have hgt : 0 < fibSturmianWord r d i := (Finset.mem_filter.mp hi).2
        unfold fibSturmianWord at hgt ⊢
        split_ifs with hlt
        · rfl
        · exfalso
          have hfr : 1 ≤ Nat.fib r := by
            have := Nat.fib_mono (show 1 ≤ r by omega); simpa [Nat.fib] using this
          omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hN : ∑ i ∈ N, fibSturmianWord r d i = -((N.card : ℤ) * (Nat.fib r : ℤ)) := by
      have hconst : ∀ i ∈ N, fibSturmianWord r d i = -(Nat.fib r : ℤ) := by
        intro i hi
        have hlt : fibSturmianWord r d i < 0 := (Finset.mem_filter.mp hi).2
        unfold fibSturmianWord at hlt ⊢
        split_ifs with hc
        · exfalso; omega
        · rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hP, hN]; ring
  rw [hsgn, ← hcard]
  exact fib_diophantine_separation hr (by rw [hcard]; exact Finset.card_pos.mpr hne)
    (by rw [hcard]; exact hsmall)

/-- Every single-layer weight of `fibSturmianWord r d` has absolute value at least `Nat.fib r`. -/
theorem fibSturmianWord_abs_ge {r d : Nat} (_hr : 1 ≤ r) (i : Fin d) :
    Nat.fib r ≤ (fibSturmianWord r d i).natAbs := by
  unfold fibSturmianWord
  have hmono : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
  split_ifs <;> simp [hmono]

/-! ### Exact Projection from `IMM_{4 ^ F_{r+2}, d}` to `fibWordPoly` -/

/-- Auxiliary stack transition on `Fin (4 ^ F_{r+2})` for layer `p : Fin d` of the Sturmian
Fibonacci word:
- at a positive layer (`u p = +F_{r+1}`), state `a < 4^{s(p)}` pushes `b < 4^{F_{r+1}}` to
  state `a * 4^{F_{r+1}} + b < 4^{s(p+1)}`;
- at a negative layer (`u p = -F_r`), state `a * 4^{F_r} + b < 4^{s(p)}` pops `b < 4^{F_r}` to
  state `a < 4^{s(p+1)}`. -/
noncomputable def immToWordVar (F : Type) [CommSemiring F] (r d : Nat) (_hr : 1 ≤ r) :
    Fin (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))) →
      MvPolynomial (WordVar (fibSturmianWord r d)) F := fun v =>
  let p : Fin d := (finProdFinEquiv.symm v).1
  let ij := finProdFinEquiv.symm (finProdFinEquiv.symm v).2
  let i : Nat := ij.1.val
  let j : Nat := ij.2.val
  if hlt : fibPrefixSum r p.val < Nat.fib r then
    if i < 4 ^ fibPrefixSum r p.val then
      if j / 4 ^ Nat.fib (r + 1) = i then
        let b : Fin (4 ^ (fibSturmianWord r d p).natAbs) :=
          ⟨j % 4 ^ Nat.fib (r + 1), by
            have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
              simp [fibSturmianWord, hlt]
            rw [hw]
            exact Nat.mod_lt j (by positivity)⟩
        MvPolynomial.X ⟨p, b⟩
      else 0
    else 0
  else
    if j < 4 ^ (fibPrefixSum r p.val - Nat.fib r) then
      if i / 4 ^ Nat.fib r = j then
        let b : Fin (4 ^ (fibSturmianWord r d p).natAbs) :=
          ⟨i % 4 ^ Nat.fib r, by
            have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
              simp [fibSturmianWord, hlt]
            rw [hw]
            exact Nat.mod_lt i (by positivity)⟩
        MvPolynomial.X ⟨p, b⟩
      else 0
    else 0

/-- **Fibonacci Sturmian Word Polynomial (`fibWordPoly`):** literally the image of
`PNP.IteratedMatrixMultCore.immPoly F (4 ^ Nat.fib (r + 2)) d` under the variable-or-zero
projection `immToWordVar F r d hr`. -/
noncomputable def fibWordPoly (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r) :
    MvPolynomial (WordVar (fibSturmianWord r d)) F :=
  MvPolynomial.aeval (immToWordVar F r d hr) (immPoly F (4 ^ Nat.fib (r + 2)) d)

/-- Evaluation of `immToWordVar` at `immVar p i j` simplifies directly to the layer-`p`
stack-transition formula. -/
private theorem immToWordVar_immVar (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r)
    (p : Fin d) (i j : Fin (4 ^ Nat.fib (r + 2))) :
    immToWordVar F r d hr (immVar p i j) =
      if hlt : fibPrefixSum r p.val < Nat.fib r then
        if i.val < 4 ^ fibPrefixSum r p.val then
          if j.val / 4 ^ Nat.fib (r + 1) = i.val then
            MvPolynomial.X ⟨p, ⟨j.val % 4 ^ Nat.fib (r + 1), by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩
          else 0
        else 0
      else
        if j.val < 4 ^ (fibPrefixSum r p.val - Nat.fib r) then
          if i.val / 4 ^ Nat.fib r = j.val then
            MvPolynomial.X ⟨p, ⟨i.val % 4 ^ Nat.fib r, by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩
          else 0
        else 0 := by
  unfold immToWordVar immVar
  simp only [Equiv.symm_apply_apply]
  split_ifs <;> try rfl
  · congr 1
    exact Sigma.ext (by simp) (by refine (Fin.heq_ext_iff (by simp)).mpr rfl)
  · congr 1
    exact Sigma.ext (by simp) (by refine (Fin.heq_ext_iff (by simp)).mpr rfl)

/-- Backward state-encoding map constructing the unique positive monomial `matchedPosMono q`
whose stack evolution pops exactly `q : NegMono (fibSturmianWord r d) Finset.univ` and ends at
stack state `0`. -/
private def backwardState (r d : Nat) (hr : 1 ≤ r)
    (q : NegMono (fibSturmianWord r d) Finset.univ) : ∀ k ≤ d, Nat
  | k, hk =>
      if h : k = d then 0
      else
        let next := backwardState r d hr q (k + 1) (by omega)
        if hlt : fibPrefixSum r k < Nat.fib r then
          next / 4 ^ Nat.fib (r + 1)
        else
          have hneg : (⟨k, by omega⟩ : Fin d) ∈ negIndices (fibSturmianWord r d) Finset.univ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [fibSturmianWord, hlt, ↓reduceIte]
            have : 1 ≤ Nat.fib r := by
              have := Nat.fib_mono hr; simpa [Nat.fib] using this
            omega
          next * 4 ^ Nat.fib r + (q ⟨⟨k, by omega⟩, hneg⟩).val
  termination_by k => d - k

/-- `backwardState` stays strictly below `4 ^ fibPrefixSum r k`. -/
private theorem backwardState_lt (r d : Nat) (hr : 1 ≤ r)
    (q : NegMono (fibSturmianWord r d) Finset.univ) :
    ∀ k (hk : k ≤ d), backwardState r d hr q k hk < 4 ^ fibPrefixSum r k := by
  intro k hk
  induction hrem : d - k generalizing k with
  | zero =>
      have hkd : k = d := by omega
      rw [backwardState, dite_eq_left hkd]
      positivity
  | succ m ih =>
      have hne : k ≠ d := by omega
      rw [backwardState, dite_eq_right hne]
      have hnext := ih (k + 1) (by omega) (by omega)
      split_ifs with hlt
      · have hstep : fibPrefixSum r (k + 1) = fibPrefixSum r k + Nat.fib (r + 1) := by
          simp [fibPrefixSum, hlt]
        rw [hstep, pow_add] at hnext
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hnext
      · have hge : Nat.fib r ≤ fibPrefixSum r k := Nat.le_of_not_gt hlt
        have hstep : fibPrefixSum r (k + 1) = fibPrefixSum r k - Nat.fib r := by
          simp [fibPrefixSum, hlt]
        rw [hstep] at hnext
        let qidx : ↥(negIndices (fibSturmianWord r d) Finset.univ) :=
          ⟨⟨k, by omega⟩, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [fibSturmianWord, hlt, ↓reduceIte]
            have : 1 ≤ Nat.fib r := by
              have := Nat.fib_mono hr; simpa [Nat.fib] using this
            omega⟩
        have hqlt : (q qidx).val < 4 ^ Nat.fib r := by
          have hw : (fibSturmianWord r d ⟨k, by omega⟩).natAbs = Nat.fib r := by
            simp [fibSturmianWord, hlt]
          rw [← hw]
          exact (q qidx).isLt
        have hpow : 4 ^ fibPrefixSum r k = 4 ^ (fibPrefixSum r k - Nat.fib r) * 4 ^ Nat.fib r := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        rw [hpow]
        have hmul : (backwardState r d hr q (k + 1) (by omega) + 1) * 4 ^ Nat.fib r ≤
            4 ^ (fibPrefixSum r k - Nat.fib r) * 4 ^ Nat.fib r :=
          Nat.mul_le_mul_right _ hnext
        linarith

/-- The unique positive monomial matched to `q : NegMono (fibSturmianWord r d) Finset.univ`
under the `IMM` stack-transition projection. -/
private def matchedPosMono (r d : Nat) (hr : 1 ≤ r)
    (q : NegMono (fibSturmianWord r d) Finset.univ) :
    PosMono (fibSturmianWord r d) Finset.univ := fun idx =>
  let next := backwardState r d hr q (idx.1.val + 1) idx.1.isLt
  have hlt : fibPrefixSum r idx.1.val < Nat.fib r := by
    have hgt : 0 < fibSturmianWord r d idx.1 := (Finset.mem_filter.mp idx.2).2
    unfold fibSturmianWord at hgt
    split_ifs at hgt with h
    · exact h
    · have : 1 ≤ Nat.fib r := by
        have := Nat.fib_mono hr; simpa [Nat.fib] using this
      omega
  ⟨next % 4 ^ Nat.fib (r + 1), by
    have hw : (fibSturmianWord r d idx.1).natAbs = Nat.fib (r + 1) := by
      simp [fibSturmianWord, hlt]
    rw [hw]
    exact Nat.mod_lt _ (by positivity)⟩

/-- Helper: every `IMM` path product under `immToWordVar` is either `0` or a single monomial
`MvPolynomial.monomial μ 1` where `μ` selects one variable per layer `p : Fin d`. -/
private theorem immToWordVar_path_eval (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r)
    (π : Fin (d + 1) → Fin (4 ^ Nat.fib (r + 2))) :
    (∏ p : Fin d, immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ))) =
      if ∀ p : Fin d,
          if fibPrefixSum r p.val < Nat.fib r then
            (π p.castSucc).val < 4 ^ fibPrefixSum r p.val ∧
            (π p.succ).val / 4 ^ Nat.fib (r + 1) = (π p.castSucc).val
          else
            (π p.succ).val < 4 ^ (fibPrefixSum r p.val - Nat.fib r) ∧
            (π p.castSucc).val / 4 ^ Nat.fib r = (π p.succ).val
      then
        ∏ p : Fin d,
          if hlt : fibPrefixSum r p.val < Nat.fib r then
            MvPolynomial.X ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩
          else
            MvPolynomial.X ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩
      else 0 := by
  classical
  by_cases hvalid : ∀ p : Fin d,
      if fibPrefixSum r p.val < Nat.fib r then
        (π p.castSucc).val < 4 ^ fibPrefixSum r p.val ∧
        (π p.succ).val / 4 ^ Nat.fib (r + 1) = (π p.castSucc).val
      else
        (π p.succ).val < 4 ^ (fibPrefixSum r p.val - Nat.fib r) ∧
        (π p.castSucc).val / 4 ^ Nat.fib r = (π p.succ).val
  · rw [ite_eq_left hvalid]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [immToWordVar_immVar]
    have hp := hvalid p
    by_cases hlt : fibPrefixSum r p.val < Nat.fib r
    · rw [ite_eq_left hlt] at hp
      rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_left hp.1, ite_eq_left hp.2]
    · rw [ite_eq_right hlt] at hp
      rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left hp.1, ite_eq_left hp.2]
  · rw [ite_eq_right hvalid]
    push Not at hvalid
    obtain ⟨p, hp⟩ := hvalid
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    rw [immToWordVar_immVar]
    by_cases hlt : fibPrefixSum r p.val < Nat.fib r
    · rw [ite_eq_left hlt] at hp
      rw [dite_eq_left hlt]
      by_cases h1 : (π p.castSucc).val < 4 ^ fibPrefixSum r p.val
      · have h2 : (π p.succ).val / 4 ^ Nat.fib (r + 1) ≠ (π p.castSucc).val := fun h => hp ⟨h1, h⟩
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
    · rw [ite_eq_right hlt] at hp
      rw [dite_eq_right hlt]
      by_cases h1 : (π p.succ).val < 4 ^ (fibPrefixSum r p.val - Nat.fib r)
      · have h2 : (π p.castSucc).val / 4 ^ Nat.fib r ≠ (π p.succ).val := fun h => hp ⟨h1, h⟩
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]

/-- Key submatrix identity: the `NegMono × NegMono` submatrix of `imbalPDMatrix (fibWordPoly)`
on rows `matchedPosMono r d hr q` is the **identity matrix** `1` over every commutative semiring
`F`! -/
theorem fibWordPoly_matched_submatrix_eq_one (F : Type) [CommSemiring F] (r d : Nat) (hr : 1 ≤ r) :
    (imbalPDMatrix (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr)).submatrix
      (matchedPosMono r d hr) id = (1 : Matrix (NegMono (fibSturmianWord r d) Finset.univ)
        (NegMono (fibSturmianWord r d) Finset.univ) F) := by
  classical
  ext q₁ q₂
  simp only [Matrix.submatrix_apply, id_eq, imbalPDMatrix, Matrix.of_apply, Matrix.one_apply]
  unfold fibWordPoly
  rw [immPoly_eq_sum_paths, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ π : Fin (d + 1) → Fin (4 ^ Nat.fib (r + 2)),
      (MvPolynomial.aeval (immToWordVar F r d hr)
        (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)).coeff
          (combineWordMono (fibSturmianWord r d) Finset.univ (matchedPosMono r d hr q₁) q₂) =
      if (π 0).val = 0 ∧ (π (Fin.last d)).val = 0 ∧
          (∀ p : Fin d,
            if hlt : fibPrefixSum r p.val < Nat.fib r then
              (π p.castSucc).val < 4 ^ fibPrefixSum r p.val ∧
              (π p.succ).val / 4 ^ Nat.fib (r + 1) = (π p.castSucc).val ∧
              (π p.succ).val % 4 ^ Nat.fib (r + 1) =
                (matchedPosMono r d hr q₁ ⟨p, by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  simp only [fibSturmianWord, hlt, ↓reduceIte]
                  have : 1 ≤ Nat.fib (r + 1) := by
                    have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
                  omega⟩).val
            else
              (π p.succ).val < 4 ^ (fibPrefixSum r p.val - Nat.fib r) ∧
              (π p.castSucc).val / 4 ^ Nat.fib r = (π p.succ).val ∧
              (π p.castSucc).val % 4 ^ Nat.fib r =
                (q₂ ⟨p, by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  simp only [fibSturmianWord, hlt, ↓reduceIte]
                  have : 1 ≤ Nat.fib r := by
                    have := Nat.fib_mono hr; simpa [Nat.fib] using this
                  omega⟩).val)
      then (1 : F) else 0 := by
    intro π
    by_cases hpath : IsIMMPath π
    · rw [ite_eq_left hpath]
      have haev : MvPolynomial.aeval (immToWordVar F r d hr)
          (MvPolynomial.monomial (pathExp π) (1 : F)) =
          ∏ p : Fin d, immToWordVar F r d hr (immVar p (π p.castSucc) (π p.succ)) := by
        rw [← prod_genMat_eq_monomial F π, map_prod]
        refine Finset.prod_congr rfl fun p _ => by simp [genMat]
      rw [haev, immToWordVar_path_eval]
      split_ifs with hval hcond
      · -- Both `hval` and `hcond` hold: monomial matches `combineWordMono`!
        have hprod_mono :
            (∏ p : Fin d,
              if hlt : fibPrefixSum r p.val < Nat.fib r then
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)
              else
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)) =
            MvPolynomial.monomial
              (combineWordMono (fibSturmianWord r d) Finset.univ (matchedPosMono r d hr q₁) q₂) 1 := by
          have hX : ∀ p : Fin d,
              (if hlt : fibPrefixSum r p.val < Nat.fib r then
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)
              else
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)) =
              MvPolynomial.monomial
                (if hlt : fibPrefixSum r p.val < Nat.fib r then
                  Finsupp.single (⟨p, matchedPosMono r d hr q₁ ⟨p, by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    simp only [fibSturmianWord, hlt, ↓reduceIte]
                    have : 1 ≤ Nat.fib (r + 1) := by
                      have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
                    omega⟩⟩ : WordVar (fibSturmianWord r d)) 1
                else
                  Finsupp.single (⟨p, q₂ ⟨p, by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    simp only [fibSturmianWord, hlt, ↓reduceIte]
                    have : 1 ≤ Nat.fib r := by
                      have := Nat.fib_mono hr; simpa [Nat.fib] using this
                    omega⟩⟩ : WordVar (fibSturmianWord r d)) 1) 1 := by
            intro p
            have hp := hcond.2.2 p
            by_cases hlt : fibPrefixSum r p.val < Nat.fib r
            · rw [dite_eq_left hlt] at hp
              rw [dite_eq_left hlt, dite_eq_left hlt, MvPolynomial.X]
              apply congrArg (fun v : WordVar (fibSturmianWord r d) =>
                MvPolynomial.monomial (Finsupp.single v 1) (1 : F))
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hp.2.2))
            · rw [dite_eq_right hlt] at hp
              rw [dite_eq_right hlt, dite_eq_right hlt, MvPolynomial.X]
              apply congrArg (fun v : WordVar (fibSturmianWord r d) =>
                MvPolynomial.monomial (Finsupp.single v 1) (1 : F))
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hp.2.2))
          simp_rw [hX]
          rw [← MvPolynomial.monomial_sum_one]
          apply congrArg (fun m : WordVar (fibSturmianWord r d) →₀ Nat =>
            MvPolynomial.monomial m (1 : F))
          ext v
          rw [Finsupp.finsetSum_apply]
          simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply]
          rw [Finset.sum_eq_single v.1]
          · by_cases hlt : fibPrefixSum r v.1.val < Nat.fib r
            · have hp : v.1 ∈ posIndices (fibSturmianWord r d) Finset.univ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib (r + 1) := by
                  have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
                omega
              have hn : v.1 ∉ negIndices (fibSturmianWord r d) Finset.univ :=
                Finset.disjoint_left.mp (disjoint_posIndices_negIndices _ _) hp
              simp only [hlt, ↓reduceDIte, hp, hn, add_zero, Finsupp.single_apply]
              rcases v with ⟨i, a⟩
              by_cases hEq : matchedPosMono r d hr q₁ ⟨i, hp⟩ = a
              · simp [hEq]
              · have hne : (⟨i, matchedPosMono r d hr q₁ ⟨i, hp⟩⟩ : WordVar (fibSturmianWord r d)) ≠ ⟨i, a⟩ := by
                  intro h; exact hEq (eq_of_heq (Sigma.mk.inj h).2)
                simp [hne, hEq]
            · have hn : v.1 ∈ negIndices (fibSturmianWord r d) Finset.univ := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib r := by
                  have := Nat.fib_mono hr; simpa [Nat.fib] using this
                omega
              have hp : v.1 ∉ posIndices (fibSturmianWord r d) Finset.univ :=
                Finset.disjoint_right.mp (disjoint_posIndices_negIndices _ _) hn
              simp only [hlt, ↓reduceDIte, hp, hn, zero_add, Finsupp.single_apply]
              rcases v with ⟨i, a⟩
              by_cases hEq : q₂ ⟨i, hn⟩ = a
              · simp [hEq]
              · have hne : (⟨i, q₂ ⟨i, hn⟩⟩ : WordVar (fibSturmianWord r d)) ≠ ⟨i, a⟩ := by
                  intro h; exact hEq (eq_of_heq (Sigma.mk.inj h).2)
                simp [hne, hEq]
          · intro p _ hpne
            split_ifs
            · rw [Finsupp.single_apply, ite_eq_right (fun h => hpne (congrArg Sigma.fst h))]
            · rw [Finsupp.single_apply, ite_eq_right (fun h => hpne (congrArg Sigma.fst h))]
          · intro hnot; exact absurd (Finset.mem_univ v.1) hnot
        rw [hprod_mono, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · -- `hval` holds, `hcond` fails: monomials differ!
        let fVar : Fin d → WordVar (fibSturmianWord r d) := fun p =>
          if hlt : fibPrefixSum r p.val < Nat.fib r then
            ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩
          else
            ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
              have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                simp [fibSturmianWord, hlt]
              rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩
        have hprod_eq :
            (∏ p : Fin d,
              if hlt : fibPrefixSum r p.val < Nat.fib r then
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)
              else
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)) =
            MvPolynomial.monomial (∑ p : Fin d, Finsupp.single (fVar p) 1) 1 := by
          have hX : ∀ p : Fin d,
              (if hlt : fibPrefixSum r p.val < Nat.fib r then
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)
              else
                (MvPolynomial.X (R := F) ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩)) =
              MvPolynomial.monomial (Finsupp.single (fVar p) 1) 1 := by
            intro p; dsimp only [fVar]; split_ifs <;> rfl
          simp_rw [hX]
          rw [← MvPolynomial.monomial_sum_one]
        rw [hprod_eq, MvPolynomial.coeff_monomial]
        have hne_exp : (∑ p : Fin d, Finsupp.single (fVar p) 1) ≠
            combineWordMono (fibSturmianWord r d) Finset.univ (matchedPosMono r d hr q₁) q₂ := by
          intro heq_exp
          apply hcond
          refine ⟨by rw [hpath.1]; rfl, by rw [hpath.2]; rfl, fun p => ?_⟩
          have hp := hval p
          have hpt := congrArg (fun m : WordVar (fibSturmianWord r d) →₀ Nat => m (fVar p)) heq_exp
          have hlhs : (∑ p' : Fin d, Finsupp.single (fVar p') 1) (fVar p) = 1 := by
            rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
            · simp
            · intro p' _ hp'
              have hfne : fVar p' ≠ fVar p := by
                intro h
                have hfst := congrArg Sigma.fst h
                have h1 : (fVar p').1 = p' := by dsimp only [fVar]; split_ifs <;> rfl
                have h2 : (fVar p).1 = p := by dsimp only [fVar]; split_ifs <;> rfl
                rw [h1, h2] at hfst
                exact hp' hfst
              rw [Finsupp.single_apply, ite_eq_right hfne]
            · intro hnot; exact absurd (Finset.mem_univ p) hnot
          rw [hlhs] at hpt
          simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply] at hpt
          by_cases hlt : fibPrefixSum r p.val < Nat.fib r
          · rw [ite_eq_left hlt] at hp
            rw [dite_eq_left hlt]
            refine ⟨hp.1, hp.2, ?_⟩
            have hfv : fVar p = ⟨p, ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                  simp [fibSturmianWord, hlt]
                rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩ := by
              dsimp only [fVar]; rw [dite_eq_left hlt]
            rw [hfv] at hpt
            have hpmem : p ∈ posIndices (fibSturmianWord r d) Finset.univ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [fibSturmianWord, hlt, ↓reduceIte]
              have : 1 ≤ Nat.fib (r + 1) := by
                have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
              omega
            have hnmem : p ∉ negIndices (fibSturmianWord r d) Finset.univ :=
              Finset.disjoint_left.mp (disjoint_posIndices_negIndices _ _) hpmem
            simp only [hpmem, hnmem, ↓reduceDIte, add_zero] at hpt
            have hEq : matchedPosMono r d hr q₁ ⟨p, hpmem⟩ =
                ⟨(π p.succ).val % 4 ^ Nat.fib (r + 1), by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib (r + 1) := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩ := by
              by_contra hneq; simp [hneq] at hpt
            exact (congrArg Fin.val hEq).symm
          · rw [ite_eq_right hlt] at hp
            rw [dite_eq_right hlt]
            refine ⟨hp.1, hp.2, ?_⟩
            have hfv : fVar p = ⟨p, ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
                have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                  simp [fibSturmianWord, hlt]
                rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩ := by
              dsimp only [fVar]; rw [dite_eq_right hlt]
            rw [hfv] at hpt
            have hnmem : p ∈ negIndices (fibSturmianWord r d) Finset.univ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [fibSturmianWord, hlt, ↓reduceIte]
              have : 1 ≤ Nat.fib r := by
                have := Nat.fib_mono hr; simpa [Nat.fib] using this
              omega
            have hpmem : p ∉ posIndices (fibSturmianWord r d) Finset.univ :=
              Finset.disjoint_right.mp (disjoint_posIndices_negIndices _ _) hnmem
            simp only [hpmem, hnmem, ↓reduceDIte, zero_add] at hpt
            have hEq : q₂ ⟨p, hnmem⟩ =
                ⟨(π p.castSucc).val % 4 ^ Nat.fib r, by
                  have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
                    simp [fibSturmianWord, hlt]
                  rw [hw]; exact Nat.mod_lt _ (by positivity)⟩ := by
              by_contra hneq; simp [hneq] at hpt
            exact (congrArg Fin.val hEq).symm
        rw [ite_eq_right hne_exp]
      · exfalso
        apply hval
        intro p
        rename_i hcond'
        have hp := hcond'.2.2 p
        by_cases hlt : fibPrefixSum r p.val < Nat.fib r
        · rw [dite_eq_left hlt] at hp
          rw [ite_eq_left hlt]
          exact ⟨hp.1, hp.2.1⟩
        · rw [dite_eq_right hlt] at hp
          rw [ite_eq_right hlt]
          exact ⟨hp.1, hp.2.1⟩
      · simp
    · simp only [hpath, ↓reduceIte, map_zero, AddMonoidAlgebra.coeff_zero]
      split_ifs with hcond
      · exfalso; exact hpath ⟨Fin.ext hcond.1, Fin.ext hcond.2.1⟩
      · rfl
  simp_rw [hterm]
  -- Now prove: a path `π` satisfies the condition iff `q₁ = q₂` and `π k = backwardState q₁ k`!
  have hunique : ∀ π : Fin (d + 1) → Fin (4 ^ Nat.fib (r + 2)),
      ((π 0).val = 0 ∧ (π (Fin.last d)).val = 0 ∧
        ∀ p : Fin d,
          if hlt : fibPrefixSum r p.val < Nat.fib r then
            (π p.castSucc).val < 4 ^ fibPrefixSum r p.val ∧
            (π p.succ).val / 4 ^ Nat.fib (r + 1) = (π p.castSucc).val ∧
            (π p.succ).val % 4 ^ Nat.fib (r + 1) =
              (matchedPosMono r d hr q₁ ⟨p, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib (r + 1) := by
                  have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
                omega⟩).val
          else
            (π p.succ).val < 4 ^ (fibPrefixSum r p.val - Nat.fib r) ∧
            (π p.castSucc).val / 4 ^ Nat.fib r = (π p.succ).val ∧
            (π p.castSucc).val % 4 ^ Nat.fib r =
              (q₂ ⟨p, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib r := by
                  have := Nat.fib_mono hr; simpa [Nat.fib] using this
                omega⟩).val) →
      (q₁ = q₂ ∧ ∀ k : Fin (d + 1), (π k).val = backwardState r d hr q₁ k.val (Nat.le_of_lt_succ k.isLt)) := by
    intro π ⟨h0, hlast, hstep⟩
    -- Prove by downward induction on `k` from `d` to `0` that `π k = backwardState q₂ k`
    -- AND simultaneously match `q₁` against `q₂`!
    -- Actually prove first that `π k = backwardState q₂ k`? No, forward matches `q₁` at `+`
    -- and backward matches `q₂` at `-`! Even cleaner: prove `π k = backwardState q₁ k` by
    -- **forward** induction? Wait: `backwardState q₁` starts at `0` at `k = 0` too because
    -- `fibPrefixSum r 0 = 0`, so `backwardState q₁ 0 < 4 ^ 0 = 1`, hence `backwardState q₁ 0 = 0`!!
    have hbw0 : backwardState r d hr q₁ 0 (Nat.zero_le d) = 0 := by
      have h := backwardState_lt r d hr q₁ 0 (Nat.zero_le d)
      simp only [fibPrefixSum, pow_zero] at h
      omega
    -- Wait: at a positive step, `π(k+1)` is UNIQUELY determined by `π(k)` and `matchedPosMono q₁`!
    -- At a negative step, `π(k)` determines BOTH `π(k+1) = π(k) / 4^{F_r}` AND `q₂(k) = π(k) % 4^{F_r}`!
    -- So BY FORWARD INDUCTION on `k = 0, ..., d`:
    -- `π k = backwardState q₁ k`, and at every negative step `q₂ k = q₁ k`!
    have hfwd : ∀ k (hk : k ≤ d),
        (π ⟨k, Nat.lt_succ_of_le hk⟩).val = backwardState r d hr q₁ k hk := by
      intro k
      induction k with
      | zero =>
          intro _; rw [hbw0]; exact h0
      | succ k ih =>
          intro hk
          have hk0 : k < d := hk
          have hprev := ih (Nat.le_of_succ_le hk)
          have hp := hstep ⟨k, hk0⟩
          have hbw_step : backwardState r d hr q₁ k (Nat.le_of_succ_le hk) =
              if hlt : fibPrefixSum r k < Nat.fib r then
                backwardState r d hr q₁ (k + 1) hk / 4 ^ Nat.fib (r + 1)
              else
                backwardState r d hr q₁ (k + 1) hk * 4 ^ Nat.fib r +
                  (q₁ ⟨⟨k, hk0⟩, by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    simp only [fibSturmianWord, hlt, ↓reduceIte]
                    have : 1 ≤ Nat.fib r := by
                      have := Nat.fib_mono hr; simpa [Nat.fib] using this
                    omega⟩).val := by
            rw [backwardState, dite_eq_right (by omega : k ≠ d)]
          by_cases hlt : fibPrefixSum r k < Nat.fib r
          · rw [dite_eq_left hlt] at hp hbw_step
            have hsucc : (⟨k, hk0⟩ : Fin d).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
            have hcast : (⟨k, hk0⟩ : Fin d).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
            rw [hsucc, hcast] at hp
            have hdiv_eq : (π ⟨k + 1, Nat.lt_succ_of_le hk⟩).val / 4 ^ Nat.fib (r + 1) =
                backwardState r d hr q₁ (k + 1) hk / 4 ^ Nat.fib (r + 1) := by
              rw [hp.2.1, hprev, hbw_step]
            have hmod_eq : (π ⟨k + 1, Nat.lt_succ_of_le hk⟩).val % 4 ^ Nat.fib (r + 1) =
                backwardState r d hr q₁ (k + 1) hk % 4 ^ Nat.fib (r + 1) := by
              rw [hp.2.2]; rfl
            have h1 := Nat.div_add_mod (π ⟨k + 1, Nat.lt_succ_of_le hk⟩).val (4 ^ Nat.fib (r + 1))
            have h2 := Nat.div_add_mod (backwardState r d hr q₁ (k + 1) hk) (4 ^ Nat.fib (r + 1))
            rw [hdiv_eq, hmod_eq] at h1
            omega
          · rw [dite_eq_right hlt] at hp hbw_step
            let qidx : ↥(negIndices (fibSturmianWord r d) Finset.univ) :=
              ⟨⟨k, hk0⟩, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib r := by
                  have := Nat.fib_mono hr; simpa [Nat.fib] using this
                omega⟩
            have hq1_lt : (q₁ qidx).val < 4 ^ Nat.fib r := by
              have hw : (fibSturmianWord r d ⟨k, hk0⟩).natAbs = Nat.fib r := by
                simp [fibSturmianWord, hlt]
              rw [← hw]; exact (q₁ qidx).isLt
            have hdiv_bw : backwardState r d hr q₁ k (Nat.le_of_succ_le hk) / 4 ^ Nat.fib r =
                backwardState r d hr q₁ (k + 1) hk := by
              rw [hbw_step, Nat.mul_comm _ (4 ^ Nat.fib r), Nat.mul_add_div (by positivity)]
              change backwardState r d hr q₁ (k + 1) hk + (q₁ qidx).val / 4 ^ Nat.fib r = _
              rw [Nat.div_eq_of_lt hq1_lt, add_zero]
            have hdiv_pi : (π ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).val / 4 ^ Nat.fib r =
                (π ⟨k + 1, Nat.lt_succ_of_le hk⟩).val := hp.2.1
            rw [← hdiv_pi, hprev, hdiv_bw]
    refine ⟨?_, fun k => hfwd k.val (Nat.le_of_lt_succ k.isLt)⟩
    ext idx
    have hk0 : idx.1.val < d := idx.1.isLt
    have hnotlt : ¬ fibPrefixSum r idx.1.val < Nat.fib r := by
      have hneg : fibSturmianWord r d idx.1 < 0 := (Finset.mem_filter.mp idx.2).2
      unfold fibSturmianWord at hneg
      split_ifs at hneg with h
      · omega
      · exact h
    have hp := hstep idx.1
    rw [dite_eq_right hnotlt] at hp
    have hprev := hfwd idx.1.val (Nat.le_of_lt hk0)
    have hbw_step : backwardState r d hr q₁ idx.1.val (Nat.le_of_lt hk0) =
        backwardState r d hr q₁ (idx.1.val + 1) hk0 * 4 ^ Nat.fib r + (q₁ idx).val := by
      rw [backwardState, dite_eq_right (by omega : idx.1.val ≠ d), dite_eq_right hnotlt]
    have hq1_lt : (q₁ idx).val < 4 ^ Nat.fib r := by
      have hw : (fibSturmianWord r d idx.1).natAbs = Nat.fib r := by
        simp [fibSturmianWord, hnotlt]
      rw [← hw]; exact (q₁ idx).isLt
    have hmod_bw : backwardState r d hr q₁ idx.1.val (Nat.le_of_lt hk0) % 4 ^ Nat.fib r =
        (q₁ idx).val := by
      rw [hbw_step, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1_lt]
    have hpi_mod : (π idx.1.castSucc).val % 4 ^ Nat.fib r = (q₂ idx).val := hp.2.2
    rw [← hmod_bw, ← hprev]
    exact hpi_mod
  by_cases hq : q₁ = q₂
  · subst hq
    -- Construct the unique witness path `π₀ k := backwardState r d hr q₁ k`!
    let π₀ : Fin (d + 1) → Fin (4 ^ Nat.fib (r + 2)) := fun k =>
      ⟨backwardState r d hr q₁ k.val (Nat.le_of_lt_succ k.isLt), by
        have hlt1 := backwardState_lt r d hr q₁ k.val (Nat.le_of_lt_succ k.isLt)
        have hlt2 := fibPrefixSum_lt hr k.val
        have hpow : 4 ^ fibPrefixSum r k.val ≤ 4 ^ Nat.fib (r + 2) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt hlt2)
        exact lt_of_lt_of_le hlt1 hpow⟩
    have hπ₀_cond :
        (π₀ 0).val = 0 ∧ (π₀ (Fin.last d)).val = 0 ∧
        ∀ p : Fin d,
          if hlt : fibPrefixSum r p.val < Nat.fib r then
            (π₀ p.castSucc).val < 4 ^ fibPrefixSum r p.val ∧
            (π₀ p.succ).val / 4 ^ Nat.fib (r + 1) = (π₀ p.castSucc).val ∧
            (π₀ p.succ).val % 4 ^ Nat.fib (r + 1) =
              (matchedPosMono r d hr q₁ ⟨p, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib (r + 1) := by
                  have := Nat.fib_mono (show 1 ≤ r + 1 by omega); simpa [Nat.fib] using this
                omega⟩).val
          else
            (π₀ p.succ).val < 4 ^ (fibPrefixSum r p.val - Nat.fib r) ∧
            (π₀ p.castSucc).val / 4 ^ Nat.fib r = (π₀ p.succ).val ∧
            (π₀ p.castSucc).val % 4 ^ Nat.fib r =
              (q₁ ⟨p, by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [fibSturmianWord, hlt, ↓reduceIte]
                have : 1 ≤ Nat.fib r := by
                  have := Nat.fib_mono hr; simpa [Nat.fib] using this
                omega⟩).val := by
      refine ⟨?_, ?_, ?_⟩
      · have h := backwardState_lt r d hr q₁ 0 (Nat.zero_le d)
        simp only [fibPrefixSum, pow_zero] at h
        change backwardState r d hr q₁ 0 (Nat.zero_le d) = 0; omega
      · change backwardState r d hr q₁ d (le_refl d) = 0
        rw [backwardState, dite_eq_left rfl]
      · intro p
        by_cases hlt : fibPrefixSum r p.val < Nat.fib r
        · rw [dite_eq_left hlt]
          have hbw : backwardState r d hr q₁ p.val (Nat.le_of_lt p.isLt) =
              backwardState r d hr q₁ (p.val + 1) p.isLt / 4 ^ Nat.fib (r + 1) := by
            rw [backwardState, dite_eq_right (by omega : p.val ≠ d), dite_eq_left hlt]
          refine ⟨backwardState_lt r d hr q₁ p.val (Nat.le_of_lt p.isLt), hbw.symm, rfl⟩
        · rw [dite_eq_right hlt]
          let qidx : ↥(negIndices (fibSturmianWord r d) Finset.univ) :=
            ⟨p, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simp only [fibSturmianWord, hlt, ↓reduceIte]
              have : 1 ≤ Nat.fib r := by
                have := Nat.fib_mono hr; simpa [Nat.fib] using this
              omega⟩
          have hbw : backwardState r d hr q₁ p.val (Nat.le_of_lt p.isLt) =
              backwardState r d hr q₁ (p.val + 1) p.isLt * 4 ^ Nat.fib r + (q₁ qidx).val := by
            rw [backwardState, dite_eq_right (by omega : p.val ≠ d), dite_eq_right hlt]
          have hstep_fib : fibPrefixSum r (p.val + 1) = fibPrefixSum r p.val - Nat.fib r := by
            simp [fibPrefixSum, hlt]
          have hnext_lt : backwardState r d hr q₁ (p.val + 1) p.isLt <
              4 ^ (fibPrefixSum r p.val - Nat.fib r) := by
            rw [← hstep_fib]; exact backwardState_lt r d hr q₁ (p.val + 1) p.isLt
          have hq1_lt : (q₁ qidx).val < 4 ^ Nat.fib r := by
            have hw : (fibSturmianWord r d p).natAbs = Nat.fib r := by
              simp [fibSturmianWord, hlt]
            rw [← hw]; exact (q₁ qidx).isLt
          refine ⟨hnext_lt, ?_, ?_⟩
          · change backwardState r d hr q₁ p.val (Nat.le_of_lt p.isLt) / 4 ^ Nat.fib r =
              backwardState r d hr q₁ (p.val + 1) p.isLt
            rw [hbw, Nat.mul_comm _ (4 ^ Nat.fib r), Nat.mul_add_div (by positivity),
              Nat.div_eq_of_lt hq1_lt, add_zero]
          · change backwardState r d hr q₁ p.val (Nat.le_of_lt p.isLt) % 4 ^ Nat.fib r =
              (q₁ qidx).val
            rw [hbw, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1_lt]
    rw [Finset.sum_eq_single π₀]
    · rw [ite_eq_left hπ₀_cond, ite_eq_left rfl]
    · intro π _ hne
      refine ite_eq_right fun hc => ?_
      obtain ⟨_, hvals⟩ := hunique π hc
      exact hne (funext fun k => Fin.ext (hvals k))
    · intro hnot; exact absurd (Finset.mem_univ π₀) hnot
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun π _ => ?_
    refine ite_eq_right fun hc => ?_
    exact hq (hunique π hc).1

/-- **Full-Rank Theorem for `fibWordPoly`:** Over every field `F` and every `r ≥ 1`,
`(imbalPDMatrix (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr)).rank =
2 ^ (2 * negWeight (fibSturmianWord r d) Finset.univ)`. -/
theorem fibWordPoly_imbalPDMatrix_rank_eq (F : Type) [Field F] (r d : Nat) (hr : 1 ≤ r) :
    (imbalPDMatrix (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr)).rank =
      2 ^ (2 * negWeight (fibSturmianWord r d) Finset.univ) := by
  refine le_antisymm ?_ ?_
  · calc (imbalPDMatrix (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr)).rank
        ≤ Fintype.card (NegMono (fibSturmianWord r d) Finset.univ) :=
          Matrix.rank_le_card_width _
      _ = 2 ^ (2 * negWeight (fibSturmianWord r d) Finset.univ) := card_negMono _ _
  · have hsub := fibWordPoly_matched_submatrix_eq_one F r d hr
    have hle := Matrix.rank_submatrix_le
      (imbalPDMatrix (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr))
      (matchedPosMono r d hr) id
    rw [hsub, Matrix.rank_one, card_negMono] at hle
    exact hle

/-- **Exact Relative Rank of `fibWordPoly`:** Over every field `F` and `r ≥ 1`,
`evalImbalancedRelRank F (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr) =
(1 / 2) ^ (fibPrefixSum r d) ≥ (1 / 2) ^ (3 * Nat.fib r)`. -/
theorem fibWordPoly_evalImbalancedRelRank_ge (F : Type) [Field F] (r d : Nat) (hr : 1 ≤ r) :
    (1 / 2 : ℚ) ^ (3 * Nat.fib r) ≤
      evalImbalancedRelRank F (fibSturmianWord r d) Finset.univ (fibWordPoly F r d hr) := by
  have hw := fibSturmianWord_isNonzero (d := d) hr
  unfold evalImbalancedRelRank
  rw [fibWordPoly_imbalPDMatrix_rank_eq F r d hr]
  have htot := totalAbsWeight_eq_pos_add_neg hw Finset.univ
  have hsgn := signedWeight_eq_pos_sub_neg hw Finset.univ
  have hpre := fibPrefixSum_eq_signedWeight (r := r) (d := d)
  have hrel : 2 * negWeight (fibSturmianWord r d) Finset.univ + fibPrefixSum r d =
      totalAbsWeight (fibSturmianWord r d) Finset.univ := by
    omega
  have hval : ((2 ^ (2 * negWeight (fibSturmianWord r d) Finset.univ) : Nat) : ℚ) /
      (2 : ℚ) ^ totalAbsWeight (fibSturmianWord r d) Finset.univ =
      (1 / 2 : ℚ) ^ fibPrefixSum r d := by
    rw [← hrel, pow_add]
    push_cast
    have hne : (2 : ℚ) ^ (2 * negWeight (fibSturmianWord r d) Finset.univ) ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self hne, one_div_pow]
  rw [hval]
  have hle : fibPrefixSum r d ≤ 3 * Nat.fib r :=
    (Nat.le_of_lt (fibPrefixSum_lt hr d)).trans (fib_add_two_le_three_mul hr)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle

/-! ## Section 5: Product-Depth-`Δ` Imbalanced Set-Multilinear Lower Bound (`LST`) -/

/-- Doubly-exponential degree-threshold denominator `lstBeta Λ δ` along product-depth `δ`:
`lstBeta Λ 1 = 1` and `lstBeta Λ (δ + 1) = 8 * Λ ^ 2 * (lstBeta Λ δ) ^ 2` for `δ ≥ 1`. -/
def lstBeta (Λ : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | δ + 2 => 8 * Λ ^ 2 * (lstBeta Λ (δ + 1)) ^ 2

/-- `lstBeta Λ δ ≥ 1` whenever `Λ ≥ 1`. -/
theorem lstBeta_pos {Λ : Nat} (hΛ : 1 ≤ Λ) : ∀ δ : Nat, 1 ≤ lstBeta Λ δ
  | 0 => le_rfl
  | 1 => le_rfl
  | δ + 2 => by
      have ih := lstBeta_pos hΛ (δ + 1)
      simp only [lstBeta]
      have h1 : 1 ≤ Λ ^ 2 := Nat.one_le_pow 2 Λ hΛ
      have h2 : 1 ≤ lstBeta Λ (δ + 1) ^ 2 := Nat.one_le_pow 2 _ ih
      nlinarith

/-- Monotonicity of `lstBeta Λ δ` in `δ` (for `Λ ≥ 1`). -/
theorem lstBeta_mono {Λ : Nat} (hΛ : 1 ≤ Λ) : ∀ {δ₁ δ₂ : Nat}, δ₁ ≤ δ₂ →
    lstBeta Λ δ₁ ≤ lstBeta Λ δ₂ := by
  intro δ₁ δ₂ hle
  induction hle with
  | refl => exact le_rfl
  | step h ih =>
      rename_i m
      refine ih.trans ?_
      cases m with
      | zero => simp [lstBeta]
      | succ k =>
          simp only [lstBeta]
          have hpos := lstBeta_pos hΛ (k + 1)
          have hsq : lstBeta Λ (k + 1) ≤ lstBeta Λ (k + 1) ^ 2 := by nlinarith
          have h8 : 1 ≤ 8 * Λ ^ 2 := by
            have := Nat.one_le_pow 2 Λ hΛ; omega
          nlinarith

/-- Exact closed form `lstBeta Λ δ = (8 * Λ ^ 2) ^ (2 ^ (δ - 1) - 1)` for all `δ ≥ 1`. -/
theorem lstBeta_closed_form (Λ : Nat) : ∀ δ : Nat, 1 ≤ δ →
    lstBeta Λ δ = (8 * Λ ^ 2) ^ (2 ^ (δ - 1) - 1)
  | 0, h => by omega
  | 1, _ => by simp [lstBeta]
  | δ + 2, _ => by
      have ih := lstBeta_closed_form Λ (δ + 1) (by omega)
      simp only [lstBeta, Nat.add_sub_cancel] at ih ⊢
      rw [ih, ← pow_mul, ← pow_succ']
      congr 1
      have hpos : 1 ≤ 2 ^ δ := Nat.one_le_pow δ 2 (by norm_num)
      have hpow : 2 ^ (δ + 2 - 1) = 2 ^ δ * 2 := by
        change 2 ^ (δ + 1) = 2 ^ δ * 2; rw [pow_succ]
      rw [hpow]
      set a := 2 ^ δ
      omega

/-- Helper: if `evalImbalancedRelRank` of every wire `j ∈ inputs` satisfies
`(relrk j) ^ β ≤ (1 / 2) ^ (K * |S_j|)` and the `S_j` are pairwise disjoint, then the product
satisfies `(relrk (∏ j, evalWire j)) ^ β ≤ (1 / 2) ^ (K * |⋃ S_j|)`. -/
private theorem list_prod_relRank_pow_le {F : Type} [Field F] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed) (K β : Nat) (inputs : List Nat)
    (hpw : inputs.Pairwise (fun a b => Disjoint (C.wireSet a) (C.wireSet b)))
    (hfac : ∀ j ∈ inputs,
      (evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j)) ^ β ≤
        (1 / 2 : ℚ) ^ (K * (C.wireSet j).card)) :
    (evalImbalancedRelRank F w (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
        (inputs.map C.evalWire).prod) ^ β ≤
      (1 / 2 : ℚ) ^ (K * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) := by
  induction inputs with
  | nil =>
      simp only [List.foldr_nil, List.map_nil, List.prod_nil, Finset.card_empty, mul_zero,
        pow_zero]
      have h1 : evalImbalancedRelRank F w ∅ (1 : MvPolynomial (WordVar w) F) ≤ 1 := by
        unfold evalImbalancedRelRank totalAbsWeight
        simp only [Finset.sum_empty, pow_zero, div_one]
        have hr : (imbalPDMatrix w ∅ (1 : MvPolynomial (WordVar w) F)).rank ≤ 1 := by
          calc (imbalPDMatrix w ∅ (1 : MvPolynomial (WordVar w) F)).rank
              ≤ Fintype.card (PosMono w ∅) := matrix_rank_le_card_height _
            _ = 2 ^ (2 * posWeight w ∅) := card_posMono w ∅
            _ = 1 := by simp [posWeight, posIndices]
        exact_mod_cast hr
      exact pow_le_one₀ (evalImbalancedRelRank_nonneg F w ∅ 1) h1
  | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_a, hpw_tl⟩
      have hdisj_union : Disjoint (C.wireSet a) (tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅) := by
        clear ih hfac hpw_tl hpw
        induction tl with
        | nil => simp
        | cons b bs ihb =>
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hdisj_a b (by simp), ihb (fun x hx => hdisj_a x (by simp [hx]))⟩
      have hsm_a := C.evalWire_isSetMultilinearOn hWF a
      have hsm_tl := isSetMultilinearOn_list_prod C tl
        (fun j _ => C.evalWire_isSetMultilinearOn hWF j) hpw_tl
      have hmul := evalImbalancedRelRank_mul_le F hdisj_union hsm_a hsm_tl
      have ha_bd := hfac a (by simp)
      have htl_bd := ih hpw_tl (fun j hj => hfac j (by simp [hj]))
      rw [Finset.card_union_of_disjoint hdisj_union, mul_add, pow_add]
      calc (evalImbalancedRelRank F w (C.wireSet a ∪ tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
              (C.evalWire a * (tl.map C.evalWire).prod)) ^ β
          ≤ (evalImbalancedRelRank F w (C.wireSet a) (C.evalWire a) *
              evalImbalancedRelRank F w (tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
                (tl.map C.evalWire).prod) ^ β :=
            pow_le_pow_left₀ (evalImbalancedRelRank_nonneg F w _ _) hmul β
        _ = (evalImbalancedRelRank F w (C.wireSet a) (C.evalWire a)) ^ β *
              (evalImbalancedRelRank F w (tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
                (tl.map C.evalWire).prod) ^ β := mul_pow _ _ β
        _ ≤ (1 / 2 : ℚ) ^ (K * (C.wireSet a).card) *
              (1 / 2 : ℚ) ^ (K * (tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) :=
            mul_le_mul ha_bd htl_bd (pow_nonneg (evalImbalancedRelRank_nonneg F w _ _) β)
              (by positivity)

/-- Helper: every wire of product-depth `0` with nonempty syntactic subset has
`evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j) ≤ (1 / 2) ^ (Nat.fib r * (C.wireSet j).card)`
(either it evaluates to `0`, or its non-sum support consists solely of `var` gates of cardinality `1`). -/
private theorem pd_zero_wire_relRank_le {F : Type} [Field F] {r d : Nat} (hr : 1 ≤ r)
    (C : SetMultilinAlgCircuit F (fibSturmianWord r d)) (hWF : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) (hpd0 : C.wireProdDepth j = 0)
    (hne : (C.wireSet j).Nonempty) :
    evalImbalancedRelRank F (fibSturmianWord r d) (C.wireSet j) (C.evalWire j) ≤
      (1 / 2 : ℚ) ^ (Nat.fib r * (C.wireSet j).card) := by
  have hw := fibSturmianWord_isNonzero (d := d) hr
  obtain ⟨coeffs, hsupp, heq⟩ := C.evalWire_in_nonSum_span hWF j hj
  by_cases hzero : ∀ k : Fin C.gates.length, coeffs k = 0
  · have hev0 : C.evalWire j = 0 := by
      rw [heq]; refine Finset.sum_eq_zero fun k _ => by simp [hzero k]
    rw [hev0, evalImbalancedRelRank_zero]
    positivity
  · push Not at hzero
    obtain ⟨k0, hk0⟩ := hzero
    have hs0 := hsupp k0 hk0
    have hpd_k0 := C.wireProdDepth_eq_gate hWF k0.isLt
    have hws_k0 : C.wireSet k0.val = (C.gates[k0.val]'k0.isLt).blockSet := by
      simp [SetMultilinAlgCircuit.wireSet, k0.isLt]
    cases hg0 : C.gates[k0.val]'k0.isLt with
    | const c =>
        rw [← hs0.2.1, hws_k0, hg0] at hne
        simp [SetMultilinGate.blockSet] at hne
    | smul _ _ _ =>
        rw [hg0] at hs0; simp [SetMultilinGate.isSum] at hs0
    | sum _ _ =>
        rw [hg0] at hs0; simp [SetMultilinGate.isSum] at hs0
    | prod _ _ =>
        rw [hg0] at hpd_k0
        simp only [setMultilinGateProdDepth] at hpd_k0
        have := hs0.2.2; omega
    | var idx a =>
        have hws_j : C.wireSet j = {idx} := by
          rw [← hs0.2.1, hws_k0, hg0]; rfl
        rw [hws_j]
        simp only [Finset.card_singleton, mul_one]
        refine (evalImbalancedRelRank_le_imbalance F hw {idx} (C.evalWire j)).trans ?_
        have hsgn : Nat.fib r ≤ (signedWeight (fibSturmianWord r d) {idx}).natAbs := by
          simp only [signedWeight, Finset.sum_singleton]
          exact fibSturmianWord_abs_ge hr idx
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsgn

/-- Helper: if `x ≥ 0`, `y ≥ 0`, `x ^ β ≤ A`, and `y ^ β ≤ A` for `β ≥ 1`, wait — more
directly, if a wire `i` has every non-sum gate `k` in its span satisfying `relrk(k) ^ β ≤ B`
(for `B ≥ 0`), then `relrk(i) ^ β ≤ C.size ^ β * B`! -/
private theorem evalWire_relRank_pow_le_of_nonSum {F : Type} [Field F] {d : Nat}
    {w : WordSig d} (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed)
    {i : Nat} (hi : i < C.gates.length) {β : Nat} (hβ : 1 ≤ β) {B : ℚ} (hB : 0 ≤ B)
    (hnonSum : ∀ k : Fin C.gates.length,
      (C.gates[k.val]'k.isLt).isSum = false →
      C.wireSet k.val = C.wireSet i →
      C.wireProdDepth k.val ≤ C.wireProdDepth i →
      (evalImbalancedRelRank F w (C.wireSet i) (C.evalWire k.val)) ^ β ≤ B) :
    (evalImbalancedRelRank F w (C.wireSet i) (C.evalWire i)) ^ β ≤
      (C.size : ℚ) ^ β * B := by
  classical
  obtain ⟨coeffs, hsupp, heq⟩ := C.evalWire_in_nonSum_span hWF i hi
  set S := C.wireSet i
  set f : Fin C.gates.length → ℚ := fun k =>
    if coeffs k = 0 then 0 else evalImbalancedRelRank F w S (C.evalWire k.val)
  have hf_nonneg : ∀ k, 0 ≤ f k := by
    intro k; dsimp only [f]; split_ifs
    · exact le_rfl
    · exact evalImbalancedRelRank_nonneg F w S _
  have hsum_le : evalImbalancedRelRank F w S (C.evalWire i) ≤ ∑ k : Fin C.gates.length, f k := by
    rw [heq]
    refine (evalImbalancedRelRank_finset_sum_le F w S Finset.univ _).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [f]
    split_ifs with hc
    · simp [hc]
    · exact evalImbalancedRelRank_smul_le F w S (coeffs k) _
  by_cases hEmpty : C.gates.length = 0
  · omega
  · have hne : (Finset.univ : Finset (Fin C.gates.length)).Nonempty := by
      exact ⟨⟨0, Nat.pos_of_ne_zero hEmpty⟩, Finset.mem_univ _⟩
    obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ f hne
    have hsum_max : ∑ k : Fin C.gates.length, f k ≤ (C.size : ℚ) * f kmax := by
      calc ∑ k : Fin C.gates.length, f k
          ≤ ∑ _k : Fin C.gates.length, f kmax := Finset.sum_le_sum fun k _ => hkmax k (Finset.mem_univ k)
        _ = (C.gates.length : ℚ) * f kmax := by simp
        _ ≤ (C.size : ℚ) * f kmax := by
            refine mul_le_mul_of_nonneg_right ?_ (hf_nonneg kmax)
            unfold SetMultilinAlgCircuit.size; exact_mod_cast Nat.le_succ C.gates.length
    have hfkmax_pow : (f kmax) ^ β ≤ B := by
      dsimp only [f]
      split_ifs with hc
      · rw [zero_pow (by omega)]; exact hB
      · have hs := hsupp kmax hc
        exact hnonSum kmax hs.1 hs.2.1 hs.2.2
    calc (evalImbalancedRelRank F w S (C.evalWire i)) ^ β
        ≤ ((C.size : ℚ) * f kmax) ^ β :=
          pow_le_pow_left₀ (evalImbalancedRelRank_nonneg F w S _) (hsum_le.trans hsum_max) β
      _ = (C.size : ℚ) ^ β * (f kmax) ^ β := mul_pow _ _ β
      _ ≤ (C.size : ℚ) ^ β * B := mul_le_mul_of_nonneg_left hfkmax_pow (by positivity)

/-- **Product-Depth-`Δ` Imbalanced Relative Rank Ceiling (`lst_setMultilinear_relRank_ub`):**
Over every field `F`, for any well-formed `SetMultilinAlgCircuit F (fibSturmianWord r d)` `C`
of size `s = C.size` satisfying `s ≤ 2 ^ (F_r * Λ)` and `4 * Λ * lstBeta Λ Δ ≤ F_r`, every wire
`i < C.gates.length` with product-depth `≤ δ` (`1 ≤ δ ≤ Δ`) and nonempty block set `S = C.wireSet i`
obeys `(evalImbalancedRelRank F w S (C.evalWire i)) ^ (lstBeta Λ δ) ≤ s ^ (lstBeta Λ δ) *
(1 / 2) ^ (F_r * S.card)`. -/
theorem lst_setMultilinear_relRank_ub {F : Type} [Field F] {r d Δ Λ : Nat}
    (hr : 2 ≤ r) (hΛ : 1 ≤ Λ) (hK : 4 * Λ * lstBeta Λ Δ ≤ Nat.fib r)
    (C : SetMultilinAlgCircuit F (fibSturmianWord r d)) (hWF : C.WellFormed)
    (hsize : (C.size : ℚ) ≤ (2 : ℚ) ^ (Nat.fib r * Λ)) :
    ∀ δ : Nat, 1 ≤ δ → δ ≤ Δ →
      ∀ i (_hi : i < C.gates.length),
        C.wireProdDepth i ≤ δ → (C.wireSet i).Nonempty →
        (evalImbalancedRelRank F (fibSturmianWord r d) (C.wireSet i) (C.evalWire i)) ^
            (lstBeta Λ δ) ≤
          (C.size : ℚ) ^ (lstBeta Λ δ) *
            (1 / 2 : ℚ) ^ (Nat.fib r * (C.wireSet i).card) := by
  let w := fibSturmianWord r d
  let K := Nat.fib r
  have hw : IsNonzeroWord w := fibSturmianWord_isNonzero (by omega)
  intro δ hδ1 hδΔ
  induction δ with
  | zero => omega
  | succ δ' ih =>
      intro i hi hpd hne
      have hβ_pos := lstBeta_pos hΛ (δ' + 1)
      refine evalWire_relRank_pow_le_of_nonSum C hWF hi hβ_pos (by positivity) ?_
      intro k hk_ns hk_ws hk_pd
      rw [← hk_ws] at hne ⊢
      have hk_pd' : C.wireProdDepth k.val ≤ δ' + 1 := hk_pd.trans hpd
      have hge := C.evalWire_eq_gate hWF k.isLt
      have hgw := hWF.1 k.val k.isLt
      have hpd_k := C.wireProdDepth_eq_gate hWF k.isLt
      have hws_k : C.wireSet k.val = (C.gates[k.val]'k.isLt).blockSet := by
        simp [SetMultilinAlgCircuit.wireSet, k.isLt]
      cases hg : C.gates[k.val]'k.isLt with
      | const c =>
          rw [hws_k, hg] at hne; simp [SetMultilinGate.blockSet] at hne
      | var idx a =>
          have hcard1 : (C.wireSet k.val).card = 1 := by
            rw [hws_k, hg]; simp [SetMultilinGate.blockSet]
          have himb := evalImbalancedRelRank_le_imbalance F hw (C.wireSet k.val) (C.evalWire k.val)
          have hsgn_ge : K ≤ (signedWeight w (C.wireSet k.val)).natAbs := by
            rw [hws_k, hg]
            simp only [SetMultilinGate.blockSet, signedWeight, Finset.sum_singleton]
            exact fibSturmianWord_abs_ge (by omega) idx
          have hle1 : evalImbalancedRelRank F w (C.wireSet k.val) (C.evalWire k.val) ≤
              (1 / 2 : ℚ) ^ K :=
            himb.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hsgn_ge)
          calc (evalImbalancedRelRank F w (C.wireSet k.val) (C.evalWire k.val)) ^
                (lstBeta Λ (δ' + 1))
              ≤ ((1 / 2 : ℚ) ^ K) ^ (lstBeta Λ (δ' + 1)) :=
                pow_le_pow_left₀ (evalImbalancedRelRank_nonneg F w _ _) hle1 _
            _ = (1 / 2 : ℚ) ^ (K * lstBeta Λ (δ' + 1)) := (pow_mul _ _ _).symm
            _ ≤ (1 / 2 : ℚ) ^ (K * (C.wireSet k.val).card) := by
                rw [hcard1, mul_one]
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
                  (Nat.le_mul_of_pos_right K hβ_pos)
      | smul _ _ _ =>
          rw [hg] at hk_ns; simp [SetMultilinGate.isSum] at hk_ns
      | sum S inputs =>
          rw [hg] at hk_ns; simp [SetMultilinGate.isSum] at hk_ns
      | prod S inputs =>
          rw [hg] at hge hgw hpd_k
          have hS_eq : C.wireSet k.val = S := by rw [hws_k, hg]; rfl
          rw [hS_eq, hge, ← hgw.2.2]
          simp only [evalSetMultilinGate]
          refine list_prod_relRank_pow_le C hWF K (lstBeta Λ (δ' + 1)) inputs hgw.2.1 ?_
          intro j hj
          have hj_lt : j < k.val := (hgw.1 j hj).1
          have hj_ne : (C.wireSet j).Nonempty := (hgw.1 j hj).2
          have hj_pd : C.wireProdDepth j ≤ δ' := by
            have hle : C.wireProdDepth j + 1 ≤ C.wireProdDepth k.val := by
              rw [hpd_k]
              exact Nat.add_le_add_right
                (le_listMax (List.mem_map.mpr ⟨j, hj, rfl⟩)) 1
            omega
          cases δ' with
          | zero =>
              have hpd0 : C.wireProdDepth j = 0 := Nat.eq_zero_of_le_zero hj_pd
              have hle0 := pd_zero_wire_relRank_le (by omega) C hWF (Nat.lt_trans hj_lt k.isLt)
                hpd0 hj_ne
              simpa [lstBeta] using hle0
          | succ m =>
              set β_prev := lstBeta Λ (m + 1)
              set t := 2 * Λ * β_prev
              have hβ_next : lstBeta Λ (m + 2) = 2 * t ^ 2 := by
                dsimp only [lstBeta, t, β_prev]; ring
              have hβ_prev_pos : 1 ≤ β_prev := lstBeta_pos hΛ (m + 1)
              by_cases hlarge : t ≤ (C.wireSet j).card
              · -- Large factor: apply IH at product-depth `m + 1` and absorb `C.size`!
                have hIH := ih (by omega) (by omega) j (Nat.lt_trans hj_lt k.isLt) hj_pd hj_ne
                have hs_pow : (C.size : ℚ) ^ (2 * β_prev) ≤ (2 : ℚ) ^ (K * (C.wireSet j).card) := by
                  calc (C.size : ℚ) ^ (2 * β_prev)
                      ≤ ((2 : ℚ) ^ (K * Λ)) ^ (2 * β_prev) :=
                        pow_le_pow_left₀ (Nat.cast_nonneg _) hsize _
                    _ = (2 : ℚ) ^ (K * t) := by
                        rw [← pow_mul]; congr 1; dsimp only [t]; ring
                    _ ≤ (2 : ℚ) ^ (K * (C.wireSet j).card) :=
                        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left K hlarge)
                have hsq : (evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j)) ^ (2 * β_prev) ≤
                    (1 / 2 : ℚ) ^ (K * (C.wireSet j).card) := by
                  calc (evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j)) ^ (2 * β_prev)
                      = ((evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j)) ^ β_prev) ^ 2 := by
                        rw [← pow_mul, mul_comm]
                    _ ≤ ((C.size : ℚ) ^ β_prev * (1 / 2 : ℚ) ^ (K * (C.wireSet j).card)) ^ 2 :=
                        pow_le_pow_left₀ (pow_nonneg (evalImbalancedRelRank_nonneg F w _ _) _) hIH 2
                    _ = (C.size : ℚ) ^ (2 * β_prev) *
                          ((1 / 2 : ℚ) ^ (K * (C.wireSet j).card) *
                            (1 / 2 : ℚ) ^ (K * (C.wireSet j).card)) := by
                        rw [mul_pow, ← pow_mul, mul_comm β_prev 2, pow_two]
                    _ ≤ (2 : ℚ) ^ (K * (C.wireSet j).card) *
                          ((1 / 2 : ℚ) ^ (K * (C.wireSet j).card) *
                            (1 / 2 : ℚ) ^ (K * (C.wireSet j).card)) :=
                        mul_le_mul_of_nonneg_right hs_pow (by positivity)
                    _ = ((2 : ℚ) ^ (K * (C.wireSet j).card) *
                          (1 / 2 : ℚ) ^ (K * (C.wireSet j).card)) *
                          (1 / 2 : ℚ) ^ (K * (C.wireSet j).card) := by ring
                    _ = (1 / 2 : ℚ) ^ (K * (C.wireSet j).card) := by
                        rw [← mul_pow]; norm_num
                have hfac_mult : lstBeta Λ (m + 2) = (2 * β_prev) * (4 * Λ ^ 2 * β_prev) := by
                  dsimp only [lstBeta, β_prev]; ring
                have hmult_pos : 1 ≤ 4 * Λ ^ 2 * β_prev := by
                  have h1 : 1 ≤ Λ ^ 2 := Nat.one_le_pow 2 Λ hΛ
                  nlinarith
                rw [hfac_mult, pow_mul]
                calc ((evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j)) ^ (2 * β_prev)) ^
                      (4 * Λ ^ 2 * β_prev)
                    ≤ ((1 / 2 : ℚ) ^ (K * (C.wireSet j).card)) ^ (4 * Λ ^ 2 * β_prev) :=
                      pow_le_pow_left₀ (pow_nonneg (evalImbalancedRelRank_nonneg F w _ _) _) hsq _
                  _ = (1 / 2 : ℚ) ^ ((K * (C.wireSet j).card) * (4 * Λ ^ 2 * β_prev)) :=
                      (pow_mul _ _ _).symm
                  _ ≤ (1 / 2 : ℚ) ^ (K * (C.wireSet j).card) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num)
                        (Nat.le_mul_of_pos_right _ hmult_pos)
              · -- Small factor (`|S_j| < t`): Fibonacci Diophantine separation!
                have hlt_t : (C.wireSet j).card < t := Nat.lt_of_not_ge hlarge
                have hβ_le : β_prev ≤ lstBeta Λ Δ := lstBeta_mono hΛ (by omega)
                have h2card : 2 * (C.wireSet j).card ≤ K := by
                  have h2t : 2 * t ≤ K := by
                    have hmul : 4 * Λ * β_prev ≤ 4 * Λ * lstBeta Λ Δ :=
                      Nat.mul_le_mul_left (4 * Λ) hβ_le
                    calc 2 * t = 4 * Λ * β_prev := by dsimp only [t]; ring
                      _ ≤ 4 * Λ * lstBeta Λ Δ := hmul
                      _ ≤ K := hK
                  omega
                have hdioph := fibSturmianWord_subset_imbalance hr hj_ne h2card
                have hexp_le : K * (C.wireSet j).card ≤
                    lstBeta Λ (m + 2) * (signedWeight w (C.wireSet j)).natAbs := by
                  rw [hβ_next]
                  have hsq_le : (C.wireSet j).card * (C.wireSet j).card ≤ t ^ 2 := by
                    rw [pow_two]; exact Nat.mul_le_mul (Nat.le_of_lt hlt_t) (Nat.le_of_lt hlt_t)
                  calc K * (C.wireSet j).card
                      ≤ (2 * (C.wireSet j).card * (signedWeight w (C.wireSet j)).natAbs) *
                          (C.wireSet j).card := Nat.mul_le_mul_right _ hdioph
                    _ = 2 * ((C.wireSet j).card * (C.wireSet j).card) *
                          (signedWeight w (C.wireSet j)).natAbs := by ring
                    _ ≤ 2 * t ^ 2 * (signedWeight w (C.wireSet j)).natAbs :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsq_le)
                have himb := evalImbalancedRelRank_le_imbalance F hw (C.wireSet j) (C.evalWire j)
                calc (evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j)) ^ lstBeta Λ (m + 2)
                    ≤ ((1 / 2 : ℚ) ^ (signedWeight w (C.wireSet j)).natAbs) ^ lstBeta Λ (m + 2) :=
                      pow_le_pow_left₀ (evalImbalancedRelRank_nonneg F w _ _) himb _
                  _ = (1 / 2 : ℚ) ^ (lstBeta Λ (m + 2) * (signedWeight w (C.wireSet j)).natAbs) := by
                      rw [← pow_mul, mul_comm]
                  _ ≤ (1 / 2 : ℚ) ^ (K * (C.wireSet j).card) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le

/-- **Flagship Set-Multilinear Lower Bound (`lst_imbalanced_setMultilinear_lower_bound`):**
Over **every** field `F` (characteristic `0` or prime `p`), for any `r ≥ 2`, `d ≥ 1`, `Δ ≥ 1`,
`Λ ≥ 4` satisfying `4 * Λ * lstBeta Λ Δ ≤ Nat.fib r` and `Λ * lstBeta Λ Δ ≤ d`, every
well-formed `SetMultilinAlgCircuit F (fibSturmianWord r d)` `C` of product-depth `≤ Δ` computing
any nonzero scalar multiple `c • fibWordPoly F r d hr` (with output block set `Finset.univ`) obeys:
1. `2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size`; and
2. `(4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ C.size ^ 6` (i.e., `n ^ Ω(d ^ (1 / (2 ^ Δ - 1)))` where
   `n = 4 ^ Nat.fib (r + 2)` is the `IMM_{n, d}` matrix dimension). -/
theorem lst_imbalanced_setMultilinear_lower_bound {F : Type} [Field F] {r d Δ Λ : Nat}
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ Δ ≤ Nat.fib r) (hd_ge : Λ * lstBeta Λ Δ ≤ d)
    (C : SetMultilinAlgCircuit F (fibSturmianWord r d)) (hWF : C.WellFormed)
    (hpd : C.prodDepth ≤ Δ) (hws : C.wireSet C.out = Finset.univ)
    {c : F} (hc : c ≠ 0) (heval : C.eval = c • fibWordPoly F r d (by omega)) :
    2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size ∧
      (4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ C.size ^ 6 := by
  have h1 : 2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size := by
    by_contra hlt
    push Not at hlt
    have hsize_le : (C.size : ℚ) ≤ (2 : ℚ) ^ (Nat.fib r * Λ) := by
      have hnat : C.size ≤ 2 ^ (Nat.fib r * Λ) :=
        (Nat.le_of_lt hlt).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ (by omega)))
      exact_mod_cast hnat
    have hout_lt : C.out < C.gates.length := by
      rcases hWF.2 with h0 | hlt_g
      · exfalso
        have hws0 : C.wireSet C.out = ∅ := by
          unfold SetMultilinAlgCircuit.wireSet
          have : C.gates[C.out]? = none := List.getElem?_eq_none (by omega)
          simp [this]
        rw [hws] at hws0
        have : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        exact this.ne_empty hws0
      · exact hlt_g
    have hne : (C.wireSet C.out).Nonempty := by
      rw [hws]; exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hub := lst_setMultilinear_relRank_ub hr (by omega) hK C hWF hsize_le Δ hΔ le_rfl
      C.out hout_lt hpd hne
    have hlb := fibWordPoly_evalImbalancedRelRank_ge F r d (by omega)
    have hrel_eq : evalImbalancedRelRank F (fibSturmianWord r d) (C.wireSet C.out) (C.evalWire C.out) =
        evalImbalancedRelRank F (fibSturmianWord r d) Finset.univ (fibWordPoly F r d (by omega)) := by
      rw [hws]
      change evalImbalancedRelRank F _ _ C.eval = _
      rw [heval, evalImbalancedRelRank_smul_eq F _ _ hc]
    rw [hrel_eq, hws, Finset.card_univ, Fintype.card_fin] at hub
    have hβ_pos : 1 ≤ lstBeta Λ Δ := lstBeta_pos (by omega) Δ
    have hcomb : ((1 / 2 : ℚ) ^ (3 * Nat.fib r)) ^ lstBeta Λ Δ ≤
        (C.size : ℚ) ^ lstBeta Λ Δ * (1 / 2 : ℚ) ^ (Nat.fib r * d) :=
      (pow_le_pow_left₀ (by positivity) hlb _).trans hub
    rw [← pow_mul] at hcomb
    have hexp_split : 3 * Nat.fib r * lstBeta Λ Δ + Nat.fib r * (Λ - 3) * lstBeta Λ Δ ≤
        Nat.fib r * d := by
      have h1 : 3 * Nat.fib r * lstBeta Λ Δ + Nat.fib r * (Λ - 3) * lstBeta Λ Δ =
          Nat.fib r * (Λ * lstBeta Λ Δ) := by
        have : 3 + (Λ - 3) = Λ := by omega
        calc 3 * Nat.fib r * lstBeta Λ Δ + Nat.fib r * (Λ - 3) * lstBeta Λ Δ
            = Nat.fib r * ((3 + (Λ - 3)) * lstBeta Λ Δ) := by ring
          _ = Nat.fib r * (Λ * lstBeta Λ Δ) := by rw [this]
      rw [h1]
      exact Nat.mul_le_mul_left _ hd_ge
    have hstep2 : (1 / 2 : ℚ) ^ (Nat.fib r * d) ≤
        (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) *
          (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_split
    have hstep3 : (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) ≤
        (C.size : ℚ) ^ lstBeta Λ Δ *
          ((1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) *
            (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ)) :=
      hcomb.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    have hpos_c : (0 : ℚ) < (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) := by positivity
    have hstep4 : (1 : ℚ) ≤ (C.size : ℚ) ^ lstBeta Λ Δ *
        (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) := by
      have : (1 : ℚ) * (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) ≤
          ((C.size : ℚ) ^ lstBeta Λ Δ * (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ)) *
            (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) := by linarith
      exact le_of_mul_le_mul_right this hpos_c
    have hpow_ge : ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ ≤ (C.size : ℚ) ^ lstBeta Λ Δ := by
      have hmul2 : (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) *
          ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ = 1 := by
        rw [← pow_mul, ← mul_pow]; norm_num
      calc ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ
          = 1 * ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ := (one_mul _).symm
        _ ≤ ((C.size : ℚ) ^ lstBeta Λ Δ * (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ)) *
              ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ :=
            mul_le_mul_of_nonneg_right hstep4 (by positivity)
        _ = (C.size : ℚ) ^ lstBeta Λ Δ *
              ((1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) *
                ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ) := by ring
        _ = (C.size : ℚ) ^ lstBeta Λ Δ := by rw [hmul2, mul_one]
    have hpow_lt : (C.size : ℚ) ^ lstBeta Λ Δ < ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ := by
      have hq : (C.size : ℚ) < (2 : ℚ) ^ (Nat.fib r * (Λ - 3)) := by exact_mod_cast hlt
      exact pow_lt_pow_left₀ hq (Nat.cast_nonneg _) (by omega)
    linarith
  refine ⟨h1, ?_⟩
  have hfib3 : Nat.fib (r + 2) ≤ 3 * Nat.fib r := fib_add_two_le_three_mul (by omega)
  have h4_le : 4 ^ Nat.fib (r + 2) ≤ 2 ^ (6 * Nat.fib r) := by
    calc 4 ^ Nat.fib (r + 2)
        = (2 ^ 2) ^ Nat.fib (r + 2) := by norm_num
      _ = 2 ^ (2 * Nat.fib (r + 2)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (6 * Nat.fib r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (4 ^ Nat.fib (r + 2)) ^ (Λ - 3)
      ≤ (2 ^ (6 * Nat.fib r)) ^ (Λ - 3) := Nat.pow_le_pow_left h4_le _
    _ = (2 ^ (Nat.fib r * (Λ - 3))) ^ 6 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ C.size ^ 6 := Nat.pow_le_pow_left h1 6

end PNP.LSTSetMultilinearImbalancedCore
