/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore

/-!
# Hrubeš–Wigderson–Yehudayoff Non-Commutative Circuit Structure and Non-Associative Separations

This module formalizes the structural foundations of Pavel Hrubeš, Avi Wigderson, and Amir
Yehudayoff's theory of non-commutative and non-associative algebraic circuits:

- P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Non-commutative circuits and the sum-of-squares
  problem*, *Journal of the American Mathematical Society* 24(3):871–898, 2011
  (`doi:10.1090/S0894-0347-2011-00694-2`; preliminary version in *STOC '10*,
  `doi:10.1145/1806689.1806781`).
- P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Relationless Completeness and Separations*,
  *25th Annual IEEE Conference on Computational Complexity (CCC '10)*, pp. 280–290, 2010
  (`doi:10.1109/CCC.2010.34`).

## Main Results

1. **Non-Commutative Algebraic Circuits (`NCCircuit`) and Homogenization (`Section 1`):**
   - Formalizes DAG-structured non-commutative algebraic circuits `NCCircuit F n` (supporting
     arbitrary subcircuit sharing, strictly beyond `NCFormula` trees and `NCABP` branching
     programs) and homogeneous non-commutative circuits `HomogNCCircuit F n d`.
   - Proves variable-substitution stability (`NCCircuit.mapVars_evalOut`) and constructive
     Strassen homogenization (`NCCircuit.homogenize`), compiling any size-`s` `NCCircuit` into a
     homogeneous degree-`d` `HomogNCCircuit` of size `≤ (2 * d + 1) * (d + 1) * s` computing
     `homogPart d C.evalOut`.
2. **HWY '11 Balanced Product-Gate Decomposition Theorem (`Section 2`):**
   - Formalizes two-sided context insertion terms `WrapTerm F n d` (`ctx(w_L, w_R) * inner(w_M)`)
     and the balanced-degree predicate `IsBalancedWrapTerm d T` (`d / 3 < T.midDeg ≤ 2 * d / 3`).
   - Proves `hwy11_balanced_structure_decomp`: every `HomogNCCircuit F n d` of size `s` and
     degree `d ≥ 2` decomposes `C.evalOut` as a sum of at most `s * (d + 1)` balanced `WrapTerm`s,
     preserving DAG sharing without exponential blow-up.
3. **Non-Associative Circuits and Exponential Separation (`Section 3`, `HWY '10` *CCC '10*):**
   - Formalizes the free non-associative, non-commutative magma algebra `NAPoly F n` on rooted
     full binary trees `BinTree (Fin n)`, non-associative DAG circuits `NACircuit F n`, and the
     associative flattening map `naToNC : NAPoly F n → NCPoly F n`.
   - Proves the exact root-split rank upper bound `naCircuit_rootMat_rank_le`: every `NACircuit`
     of size `s` has root-split matrix rank at most `s` over every field `F`.
   - Constructs the explicit family `naSepPoly F m` (`3` variables, degree `2 * m + 1`) and
     proves `hwy10_nonassoc_vs_assoc_exp_separation`: over **every** field `F` (including
     characteristic `2`), every `NACircuit` computing `naSepPoly F m` requires size `≥ 2 ^ m`,
     while its associative projection `naToNC (naSepPoly F m) = (x_0 + x_1)^m * x_2^{m+1}` is
     nonzero and computed by an associative `NCCircuit` of size `≤ 2 * m + 6`.

## Prior Art and Credits

This formalization builds directly on `PNP.Nisan91NonCommABPCore` (`NCPoly`, `IsHomogNCPoly`,
`homogPart`, `NCABP`, `NCFormula`) and is cleanly partitioned from the matrix-identity and
non-commutative rank developments in `https://github.com/google-deepmind/formal-papers`
(`AmitsurLevitzki*.lean`, `NoncommRank.lean`) and the non-commutative ABP hitting-set library in
`https://github.com/cslib-community/cslib-frontier` (`HittingSet/NoncommABP.lean`,
`GeneralABP.lean`).
-/

set_option autoImplicit false

namespace PNP.HWYNCStructureAndTensorDecompCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore

/-! ## Section 1: Non-Commutative Algebraic Circuits and Homogenization -/

/-- A single gate in a topologically ordered non-commutative algebraic circuit at index `k`,
referring only to earlier gates `Fin k` so acyclicity holds by construction. -/
inductive NCGate (F : Type*) (n k : Nat) : Type _ where
  -- Constant scalar gate `c · 1`.
  | const (c : F)
  -- Input variable gate `x_i`.
  | var (i : Fin n)
  -- Addition gate summing two earlier gates.
  | add (a b : Fin k)
  -- Non-commutative multiplication gate multiplying `eval a * eval b` in order.
  | mul (a b : Fin k)

/-- A DAG-structured non-commutative algebraic circuit over `F` in `n` variables, with `size`
topologically ordered gates and designated output gate `out`. -/
structure NCCircuit (F : Type*) (n : Nat) : Type _ where
  -- Number of gates in the circuit.
  size : Nat
  -- Gate specification at each topological index `v`.
  gate : (v : Fin size) → NCGate F n v.val
  -- Index of the output gate (ensuring `size ≥ 1`).
  out : Fin size

/-- Helper evaluating gate `k` of an `NCCircuit` by structural recursion on `k : Nat`. -/
noncomputable def NCCircuit.evalGateAux {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) : (k : Nat) → (hk : k < C.size) → NCPoly F n
  | k, hk =>
      match C.gate ⟨k, hk⟩ with
      | .const c => ncConst c
      | .var i => ncVar F i
      | .add a b =>
          C.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
            C.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          C.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
            C.evalGateAux b.val (Nat.lt_trans b.isLt hk)

/-- The non-commutative polynomial computed at gate `v` of `C`. -/
noncomputable def NCCircuit.evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) : NCPoly F n :=
  C.evalGateAux v.val v.isLt

/-- The non-commutative polynomial computed at the output gate of `C`. -/
noncomputable def NCCircuit.evalOut {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) : NCPoly F n :=
  C.evalGate C.out

/-- Unfolding lemma for `NCCircuit.evalGate` at a constant gate. -/
theorem NCCircuit.evalGate_const {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) (c : F) (h : C.gate v = .const c) :
    C.evalGate v = ncConst c := by
  unfold evalGate evalGateAux
  cases v with
  | mk k hk => simp [h]

/-- Unfolding lemma for `NCCircuit.evalGate` at a variable gate. -/
theorem NCCircuit.evalGate_var {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) (i : Fin n) (h : C.gate v = .var i) :
    C.evalGate v = ncVar F i := by
  unfold evalGate evalGateAux
  cases v with
  | mk k hk => simp [h]

/-- Unfolding lemma for `NCCircuit.evalGate` at an addition gate. -/
theorem NCCircuit.evalGate_add {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .add a b) :
    C.evalGate v =
      C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ +
        C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ := by
  unfold evalGate
  cases v with
  | mk k hk =>
      rw [evalGateAux]
      simp [h]

/-- Unfolding lemma for `NCCircuit.evalGate` at a multiplication gate. -/
theorem NCCircuit.evalGate_mul {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) (a b : Fin v.val) (h : C.gate v = .mul a b) :
    C.evalGate v =
      C.evalGate ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ *
        C.evalGate ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ := by
  unfold evalGate
  cases v with
  | mk k hk =>
      rw [evalGateAux]
      simp [h]

/-- Every `NCCircuit` has size at least `1`. -/
theorem NCCircuit.one_le_size {F : Type*} {n : Nat} (C : NCCircuit F n) :
    1 ≤ C.size := by
  have := C.out.isLt
  omega

/-- Algebra homomorphism substituting `0` or a target variable `x_j` for each variable `x_i` in
`NCPoly F n`, specified by `φ : Fin n → Option (Fin m)`. -/
noncomputable def ncSubstOpt {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) : NCPoly F n →ₐ[F] NCPoly F m :=
  MonoidAlgebra.lift F (NCPoly F m) (FreeMonoid (Fin n))
    (FreeMonoid.lift fun i =>
      match φ i with
      | none => (0 : NCPoly F m)
      | some j => ncVar F j)

/-- `ncSubstOpt` fixes scalar constants `ncConst c`. -/
@[simp] theorem ncSubstOpt_ncConst {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) (c : F) :
    ncSubstOpt φ (ncConst c) = ncConst c := by
  unfold ncSubstOpt ncConst ncMonomial
  rw [MonoidAlgebra.lift_single]
  have h1 : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
  rw [h1, map_one]
  change c • (1 : NCPoly F m) = MonoidAlgebra.single (1 : FreeMonoid (Fin m)) c
  rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- `ncSubstOpt` maps `ncVar F i` to `0` or `ncVar F j` according to `φ i`. -/
@[simp] theorem ncSubstOpt_ncVar {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) (i : Fin n) :
    ncSubstOpt φ (ncVar F i) =
      match φ i with
      | none => 0
      | some j => ncVar F j := by
  unfold ncSubstOpt ncVar ncMonomial
  rw [MonoidAlgebra.lift_single, one_smul]
  change FreeMonoid.lift
    (fun a => match φ a with | none => (0 : NCPoly F m) | some j => ncVar F j)
    (FreeMonoid.of i) = _
  rw [FreeMonoid.lift_eval_of]
  rfl

/-- `ncSubstOpt` on a monomial `ncMonomial w c` equals `c • ∏ (subst letters)`. -/
theorem ncSubstOpt_ncMonomial {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) (w : List (Fin n)) (c : F) :
    ncSubstOpt φ (ncMonomial w c) =
      c • (w.map fun i => match φ i with | none => (0 : NCPoly F m) | some j => ncVar F j).prod := by
  induction w generalizing c with
  | nil =>
      change ncSubstOpt φ (ncConst c) = c • (1 : NCPoly F m)
      rw [ncSubstOpt_ncConst]
      change MonoidAlgebra.single (1 : FreeMonoid (Fin m)) c =
        c • MonoidAlgebra.single (1 : FreeMonoid (Fin m)) (1 : F)
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  | cons a t ih =>
      have hmul : ncMonomial (a :: t) c = ncVar F a * ncMonomial t c := by
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
      rw [hmul, map_mul, ncSubstOpt_ncVar, ih, List.map_cons, List.prod_cons, mul_smul_comm]

/-- Applying a variable-to-`{0, var}` substitution `φ` to every gate of an `NCCircuit`,
preserving the exact circuit size. -/
def NCCircuit.mapVars {F : Type*} [Semiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) (C : NCCircuit F n) : NCCircuit F m where
  size := C.size
  gate v :=
    match C.gate v with
    | .const c => .const c
    | .var i =>
        match φ i with
        | none => .const 0
        | some j => .var j
    | .add a b => .add a b
    | .mul a b => .mul a b
  out := C.out

/-- Gatewise evaluation correctness of `NCCircuit.mapVars`. -/
theorem NCCircuit.mapVars_evalGate {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) (C : NCCircuit F n) (v : Fin C.size) :
    (C.mapVars φ).evalGate v = ncSubstOpt φ (C.evalGate v) := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      unfold evalGate
      rw [evalGateAux, evalGateAux]
      cases hgate : C.gate ⟨k, hk⟩ with
      | const c =>
          simp only [mapVars, hgate, ncSubstOpt_ncConst]
      | var i =>
          simp only [mapVars, hgate, ncSubstOpt_ncVar]
          cases hφ : φ i with
          | none =>
              apply ncCoeff_ext; intro w; simp
          | some j => rfl
      | add a b =>
          simp only [mapVars, hgate, map_add]
          exact congrArg₂ (· + ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
          simp only [mapVars, hgate, map_mul]
          exact congrArg₂ (· * ·)
            (ih a.val a.isLt (Nat.lt_trans a.isLt hk))
            (ih b.val b.isLt (Nat.lt_trans b.isLt hk))

/-- Output evaluation correctness of `NCCircuit.mapVars`. -/
theorem NCCircuit.mapVars_evalOut {F : Type*} [CommSemiring F] {n m : Nat}
    (φ : Fin n → Option (Fin m)) (C : NCCircuit F n) :
    (C.mapVars φ).evalOut = ncSubstOpt φ C.evalOut :=
  C.mapVars_evalGate φ C.out

/-- Shared syntactic degree-validity predicate for a single gate `g : NCGate F n k` relative to a
degree assignment `deg : Nat → Nat` at gate index `k`. -/
def ncGateDegOk {F : Type*} {n k : Nat} (deg : Nat → Nat) (g : NCGate F n k) : Prop :=
  match g with
  | .const _ => deg k = 0
  | .var _ => deg k = 1
  | .add a b => deg a.val = deg k ∧ deg b.val = deg k
  | .mul a b => deg a.val + deg b.val = deg k

/-- A syntactically homogeneous non-commutative algebraic circuit of target degree `d`:
each gate `v` carries a formal degree `deg v ≤ d`, additions combine equal-degree gates,
multiplications add degrees, and the output gate has degree `d`. -/
structure HomogNCCircuit (F : Type*) (n d : Nat) : Type _ extends NCCircuit F n where
  -- Formal syntactic degree of each gate.
  deg : Fin size → Nat
  -- Every gate has formal degree at most `d`.
  deg_le : ∀ v : Fin size, deg v ≤ d
  -- The output gate has formal degree `d`.
  deg_out : deg out = d
  -- Syntactic homogeneity at every gate.
  deg_ok : ∀ v : Fin size,
    match gate v with
    | .const _ => deg v = 0
    | .var _ => deg v = 1
    | .add a b =>
        deg ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ = deg v ∧
        deg ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ = deg v
    | .mul a b =>
        deg ⟨a.val, Nat.lt_trans a.isLt v.isLt⟩ +
        deg ⟨b.val, Nat.lt_trans b.isLt v.isLt⟩ = deg v

/-- Product of two homogeneous non-commutative polynomials is homogeneous of the sum degree. -/
theorem isHomogNCPoly_mul {F : Type*} [Semiring F] {n d₁ d₂ : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d₁ f) (hg : IsHomogNCPoly d₂ g) :
    IsHomogNCPoly (d₁ + d₂) (f * g) := by
  intro w hw
  rw [ncCoeff_mul] at hw
  by_contra hne
  apply hw
  apply Finset.sum_eq_zero
  intro k _
  by_cases h1 : ncCoeff (w.take k.val) f = 0
  · simp [h1]
  · by_cases h2 : ncCoeff (w.drop k.val) g = 0
    · simp [h2]
    · exfalso
      have hl1 := hf (w.take k.val) h1
      have hl2 := hg (w.drop k.val) h2
      have hlen : w.length = (w.take k.val).length + (w.drop k.val).length := by
        rw [← List.length_append, List.take_append_drop]
      omega

/-- Exact coefficient of `f * g` when `f` is homogeneous of degree `d₁` and `g` is homogeneous
of degree `d₂`, on a word `w` of length `d₁ + d₂`. -/
theorem ncCoeff_mul_of_isHomog {F : Type*} [Semiring F] {n d₁ d₂ : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d₁ f) (_hg : IsHomogNCPoly d₂ g)
    {w : List (Fin n)} (hw : w.length = d₁ + d₂) :
    ncCoeff w (f * g) = ncCoeff (w.take d₁) f * ncCoeff (w.drop d₁) g := by
  rw [ncCoeff_mul]
  have hd1 : d₁ < w.length + 1 := by omega
  rw [Finset.sum_eq_single ⟨d₁, hd1⟩]
  · intro k _ hk
    by_cases h1 : ncCoeff (w.take k.val) f = 0
    · simp [h1]
    · exfalso
      have hl1 := hf (w.take k.val) h1
      rw [List.length_take] at hl1
      have hkeq : k.val = d₁ := by omega
      exact hk (Fin.ext hkeq)
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Every gate `v` of a `HomogNCCircuit` computes a homogeneous polynomial of degree `C.deg v`. -/
theorem HomogNCCircuit.evalGate_isHomog {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) (v : Fin C.size) :
    IsHomogNCPoly (C.deg v) (C.toNCCircuit.evalGate v) := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hok := C.deg_ok ⟨k, hk⟩
      cases hgate : C.gate ⟨k, hk⟩ with
      | const c =>
          simp only [hgate] at hok
          rw [C.toNCCircuit.evalGate_const _ _ hgate, hok]
          simpa [ncConst] using isHomogNCPoly_ncMonomial ([] : List (Fin n)) c
      | var i =>
          simp only [hgate] at hok
          rw [C.toNCCircuit.evalGate_var _ _ hgate, hok]
          simpa [ncVar] using isHomogNCPoly_ncMonomial ([i] : List (Fin n)) (1 : F)
      | add a b =>
          simp only [hgate] at hok
          rw [C.toNCCircuit.evalGate_add _ _ _ hgate]
          have ha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have hb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          rw [hok.1] at ha
          rw [hok.2] at hb
          exact isHomogNCPoly_add ha hb
      | mul a b =>
          simp only [hgate] at hok
          rw [C.toNCCircuit.evalGate_mul _ _ _ hgate]
          have ha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have hb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          rw [← hok]
          exact isHomogNCPoly_mul ha hb

/-- Homogeneous degree-`k` component of a product `f * g` equals the convolution sum
`∑_{j=0}^k homogPart j f * homogPart (k - j) g`. -/
theorem homogPart_mul {F : Type*} [Semiring F] {n : Nat}
    (k : Nat) (f g : NCPoly F n) :
    homogPart k (f * g) =
      ∑ j : Fin (k + 1), homogPart j.val f * homogPart (k - j.val) g := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_homogPart, ncCoeff_sum]
  by_cases hw : w.length = k
  · simp only [hw, ↓reduceIte]
    rw [ncCoeff_mul]
    subst hw
    congr 1; funext j
    have hlen : w.length = j.val + (w.length - j.val) := by omega
    rw [ncCoeff_mul_of_isHomog (homogPart_isHomog j.val f)
      (homogPart_isHomog (w.length - j.val) g) hlen]
    have ht : (w.take j.val).length = j.val := by rw [List.length_take]; omega
    have hd : (w.drop j.val).length = w.length - j.val := by rw [List.length_drop]
    simp [ht, hd]
  · simp only [hw, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hh := isHomogNCPoly_mul (homogPart_isHomog j.val f) (homogPart_isHomog (k - j.val) g)
    by_contra hne
    have hlen := hh w hne
    omega

/-- Homogeneous degree-`k` component of a sum `f + g`. -/
theorem homogPart_add {F : Type*} [Semiring F] {n : Nat}
    (k : Nat) (f g : NCPoly F n) :
    homogPart k (f + g) = homogPart k f + homogPart k g := by
  apply ncCoeff_ext
  intro w
  by_cases hw : w.length = k <;> simp [hw]

/-- Homogeneous degree-`k` component of `ncConst c`. -/
theorem homogPart_ncConst {F : Type*} [Semiring F] {n : Nat}
    (k : Nat) (c : F) :
    homogPart k (ncConst c : NCPoly F n) = if k = 0 then ncConst c else 0 := by
  apply ncCoeff_ext
  intro w
  by_cases hk : k = 0
  · subst hk
    by_cases hw : w = [] <;> simp [hw]
  · by_cases hw : w.length = k
    · have hne : w ≠ [] := by intro h; subst h; simp at hw; omega
      simp [hk, hw, hne]
    · simp [hk, hw]

/-- Homogeneous degree-`k` component of `ncVar F i`. -/
theorem homogPart_ncVar {F : Type*} [Semiring F] {n : Nat}
    (k : Nat) (i : Fin n) :
    homogPart k (ncVar F i) = if k = 1 then ncVar F i else 0 := by
  apply ncCoeff_ext
  intro w
  by_cases hk : k = 1
  · subst hk
    by_cases hw : w = [i]
    · subst hw; simp
    · by_cases hl : w.length = 1 <;> simp [hw, hl]
  · by_cases hw : w.length = k
    · have hne : w ≠ [i] := by intro h; subst h; simp at hw; omega
      simp [hk, hw, hne]
    · simp [hk, hw]

/-- Block width per `(gate, degree)` slot in Strassen homogenization of degree `d`.
For a multiplication gate at degree `k ≤ d`, slot layout uses:
- positions `0 .. k`: the `k + 1` product gates `a_j * b_{k - j}` (`j ≤ k`),
- positions `k + 1 .. 2k`: the `k` prefix-sum addition gates accumulating the convolution,
- positions `2k + 1 .. 2d`: padded zero-sum copies forwarding the final result to position `2d`.
This uniform block size `2 * d + 1` makes index arithmetic completely elementary. -/
def homogSlotWidth (d : Nat) : Nat := 2 * d + 1

/-- Flat gate index in the Strassen-homogenized circuit for original gate `v`, homogeneous
degree `k ≤ d`, and intra-slot offset `r < 2 * d + 1`. -/
def homogIdx (d : Nat) (v k r : Nat) : Nat :=
  (v * (d + 1) + k) * homogSlotWidth d + r

/-- The final output offset inside each homogenization slot. -/
def homogFinalOff (d : Nat) : Nat := 2 * d

/-- Monotonicity of `homogIdx` with respect to the original gate index `v`. -/
theorem homogIdx_lt_of_v_lt {d v₁ v₂ k₁ k₂ r₁ r₂ : Nat}
    (hv : v₁ < v₂) (hk₁ : k₁ < d + 1) (hr₁ : r₁ < homogSlotWidth d) :
    homogIdx d v₁ k₁ r₁ < homogIdx d v₂ k₂ r₂ := by
  unfold homogIdx homogSlotWidth at *
  have h1 : v₁ * (d + 1) + k₁ + 1 ≤ v₂ * (d + 1) := by
    have hmul : (v₁ + 1) * (d + 1) ≤ v₂ * (d + 1) := Nat.mul_le_mul_right _ hv
    linarith
  have h2 : (v₁ * (d + 1) + k₁ + 1) * (2 * d + 1) ≤ (v₂ * (d + 1) + k₂) * (2 * d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  linarith

/-- Total gate count `(C.size * (d + 1)) * (2 * d + 1)` of the homogenized circuit. -/
def homogTotalSize {F : Type*} {n : Nat} (C : NCCircuit F n) (d : Nat) : Nat :=
  C.size * (d + 1) * homogSlotWidth d

/-- Upper bound `homogIdx d v k r < homogTotalSize C d`. -/
theorem homogIdx_lt_total {F : Type*} {n : Nat} (C : NCCircuit F n) {d v k r : Nat}
    (hv : v < C.size) (hk : k < d + 1) (hr : r < homogSlotWidth d) :
    homogIdx d v k r < homogTotalSize C d := by
  unfold homogIdx homogTotalSize homogSlotWidth at *
  have h1 : v * (d + 1) + k + 1 ≤ C.size * (d + 1) := by
    have hmul : (v + 1) * (d + 1) ≤ C.size * (d + 1) := Nat.mul_le_mul_right _ hv
    linarith
  have h2 : (v * (d + 1) + k + 1) * (2 * d + 1) ≤ C.size * (d + 1) * (2 * d + 1) :=
    Nat.mul_le_mul_right _ h1
  linarith

/-- Clean `(d + 2)`-gate zero-ladder prefix:
- gate `0`: `const 0` (degree `0`, evaluates to `0`),
- gate `1`: `var ⟨0, hn⟩` (degree `1`, evaluates to `x_0`),
- gate `k + 2` (`0 ≤ k < d`): `mul (zeroGateIdx k) (var 0)` (degree `k + 1`, evaluates to `0`).
Thus `zeroGateIdx k` provides a syntactic gate of exact formal degree `k` evaluating to `0` for
every `0 ≤ k ≤ d` whenever `0 < n`. -/
def zeroGateIdx (k : Nat) : Nat :=
  if k = 0 then 0 else k + 1

/-- Bound `zeroGateIdx k < d + 2` whenever `k ≤ d`. -/
theorem zeroGateIdx_lt {d k : Nat} (hk : k ≤ d) : zeroGateIdx k < d + 2 := by
  unfold zeroGateIdx; split_ifs <;> omega

/-- Shifted flat index in the homogenized circuit (offset by the `d + 2` zero-ladder prefix). -/
def homogGateIdx (d v k r : Nat) : Nat :=
  (d + 2) + homogIdx d v k r

/-- Shifted gate bound `< (d + 2) + homogTotalSize C d`. -/
theorem homogGateIdx_lt {F : Type*} {n : Nat} (C : NCCircuit F n) {d v k r : Nat}
    (hv : v < C.size) (hk : k < d + 1) (hr : r < homogSlotWidth d) :
    homogGateIdx d v k r < (d + 2) + homogTotalSize C d := by
  unfold homogGateIdx
  have := homogIdx_lt_total C hv hk hr
  omega

/-- Helper: `zeroGateIdx m < zeroGateIdx (m + 1)`. -/
theorem zeroGateIdx_lt_succ (m : Nat) : zeroGateIdx m < zeroGateIdx (m + 1) := by
  cases m <;> simp [zeroGateIdx]

/-- Helper: `homogIdx d v k r / homogSlotWidth d = v * (d + 1) + k` when `r < homogSlotWidth d`. -/
theorem homogIdx_div_slotWidth {d v k r : Nat} (hr : r < homogSlotWidth d) :
    homogIdx d v k r / homogSlotWidth d = v * (d + 1) + k := by
  unfold homogIdx
  have hsw : 0 < homogSlotWidth d := by unfold homogSlotWidth; omega
  rw [Nat.mul_comm _ (homogSlotWidth d), Nat.mul_add_div hsw, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Helper: `homogIdx d v k r % homogSlotWidth d = r` when `r < homogSlotWidth d`. -/
theorem homogIdx_mod_slotWidth {d v k r : Nat} (hr : r < homogSlotWidth d) :
    homogIdx d v k r % homogSlotWidth d = r := by
  unfold homogIdx
  rw [Nat.mul_comm _ (homogSlotWidth d), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Body gate helper for Strassen homogenization, factored out by `(v, k, r)` so both degree
verification and gate-evaluation unfolding reduce cleanly without dependent quotient rewriting. -/
def homogBodyGate {F : Type*} [Semiring F] {n : Nat} (C : NCCircuit F n) (d : Nat)
    (v : Fin C.size) (k r : Nat) (hk : k < d + 1) (_hr : r < homogSlotWidth d) :
    NCGate F n (homogGateIdx d v.val k r) :=
  let idx := homogGateIdx d v.val k r
  have hfin : homogFinalOff d < homogSlotWidth d := by unfold homogFinalOff homogSlotWidth; omega
  have hz_lt : zeroGateIdx k < idx := by
    dsimp only [idx]; unfold homogGateIdx
    have := zeroGateIdx_lt (d := d) (by omega : k ≤ d); omega
  match C.gate v with
  | .const c =>
      if k = 0 then .const c
      else .add ⟨zeroGateIdx k, hz_lt⟩ ⟨zeroGateIdx k, hz_lt⟩
  | .var i =>
      if k = 1 then .var i
      else .add ⟨zeroGateIdx k, hz_lt⟩ ⟨zeroGateIdx k, hz_lt⟩
  | .add a b =>
      .add ⟨homogGateIdx d a.val k (homogFinalOff d), by
              unfold homogGateIdx
              have := homogIdx_lt_of_v_lt (k₂ := k) (r₂ := r) a.isLt hk hfin; omega⟩
           ⟨homogGateIdx d b.val k (homogFinalOff d), by
              unfold homogGateIdx
              have := homogIdx_lt_of_v_lt (k₂ := k) (r₂ := r) b.isLt hk hfin; omega⟩
  | .mul a b =>
      if hrk : r ≤ k then
        .mul ⟨homogGateIdx d a.val r (homogFinalOff d), by
                unfold homogGateIdx
                have := homogIdx_lt_of_v_lt (k₂ := k) (r₂ := r) a.isLt
                  (by omega : r < d + 1) hfin; omega⟩
             ⟨homogGateIdx d b.val (k - r) (homogFinalOff d), by
                unfold homogGateIdx
                have := homogIdx_lt_of_v_lt (k₂ := k) (r₂ := r) b.isLt
                  (by omega : k - r < d + 1) hfin; omega⟩
      else if hr2 : r ≤ 2 * k then
        .add ⟨if r = k + 1 then homogGateIdx d v.val k 0 else homogGateIdx d v.val k (r - 1), by
                unfold homogGateIdx homogIdx; split_ifs <;> omega⟩
             ⟨homogGateIdx d v.val k (r - k), by
                unfold homogGateIdx homogIdx; omega⟩
      else
        .add ⟨homogGateIdx d v.val k (2 * k), by
                unfold homogGateIdx homogIdx; omega⟩
             ⟨zeroGateIdx k, hz_lt⟩

/-- Transport an `NCGate` across a propositional equality of gate index upper bounds. -/
def NCGate.castIdx {F : Type*} {n k₁ k₂ : Nat} (h : k₁ = k₂) (g : NCGate F n k₁) :
    NCGate F n k₂ :=
  h ▸ g

/-- `NCGate.castIdx rfl g = g`. -/
@[simp] theorem NCGate.castIdx_rfl {F : Type*} {n k : Nat} (g : NCGate F n k) :
    g.castIdx rfl = g := rfl

/-- Formal degree function for gates of the Strassen-homogenized circuit. -/
def homogDeg (d idx : Nat) : Nat :=
  if idx < d + 2 then
    if idx = 0 then 0
    else if idx = 1 then 1
    else idx - 1
  else
    ((idx - (d + 2)) / homogSlotWidth d) % (d + 1)

/-- `homogDeg d (zeroGateIdx k) = k` whenever `k ≤ d`. -/
private theorem homogDeg_zeroGateIdx {d k : Nat} (hk : k ≤ d) :
    homogDeg d (zeroGateIdx k) = k := by
  unfold homogDeg
  have hlt := zeroGateIdx_lt hk
  simp only [hlt, ↓reduceIte]
  cases k with
  | zero => simp [zeroGateIdx]
  | succ m => simp [zeroGateIdx]

/-- `homogDeg d (homogGateIdx d v k r) = k` whenever `k < d + 1` and `r < homogSlotWidth d`. -/
private theorem homogDeg_homogGateIdx {d v k r : Nat} (hk : k < d + 1)
    (hr : r < homogSlotWidth d) :
    homogDeg d (homogGateIdx d v k r) = k := by
  unfold homogDeg
  have hge : ¬ homogGateIdx d v k r < d + 2 := by unfold homogGateIdx; omega
  simp only [hge, ↓reduceIte]
  have hsub : homogGateIdx d v k r - (d + 2) = homogIdx d v k r := by
    unfold homogGateIdx; omega
  rw [hsub, homogIdx_div_slotWidth hr, Nat.mul_comm _ (d + 1), Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk]

/-- Syntactic degree validity for every body gate `(homogBodyGate C d v k r hk hr).castIdx heq`. -/
private theorem homogBodyGate_deg_ok {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (d : Nat) (v : Fin C.size) (k r : Nat)
    (hk : k < d + 1) (hr : r < homogSlotWidth d) (idx : Nat)
    (heq : homogGateIdx d v.val k r = idx) :
    ncGateDegOk (homogDeg d) ((homogBodyGate C d v k r hk hr).castIdx heq) := by
  subst heq
  simp only [NCGate.castIdx_rfl, ncGateDegOk, homogDeg_homogGateIdx hk hr]
  have hfin : homogFinalOff d < homogSlotWidth d := by unfold homogFinalOff homogSlotWidth; omega
  unfold homogBodyGate
  cases C.gate v with
  | const c =>
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        exact ⟨homogDeg_zeroGateIdx (by omega), homogDeg_zeroGateIdx (by omega)⟩
  | var i =>
      by_cases hk1 : k = 1
      · simp [hk1]
      · simp only [hk1, ↓reduceIte]
        exact ⟨homogDeg_zeroGateIdx (by omega), homogDeg_zeroGateIdx (by omega)⟩
  | add a b =>
      exact ⟨homogDeg_homogGateIdx hk hfin, homogDeg_homogGateIdx hk hfin⟩
  | mul a b =>
      by_cases hrk : r ≤ k
      · simp only [hrk, ↓reduceDIte]
        rw [homogDeg_homogGateIdx (by omega) hfin, homogDeg_homogGateIdx (by omega) hfin]
        omega
      · by_cases hr2 : r ≤ 2 * k
        · simp only [hrk, hr2, ↓reduceDIte]
          constructor
          · by_cases hr1 : r = k + 1
            · simp only [hr1, ↓reduceIte]
              exact homogDeg_homogGateIdx hk (by unfold homogSlotWidth; omega)
            · simp only [hr1, ↓reduceIte]
              exact homogDeg_homogGateIdx hk (by omega)
          · exact homogDeg_homogGateIdx hk (by omega)
        · simp only [hrk, hr2, ↓reduceDIte]
          exact ⟨homogDeg_homogGateIdx hk (by unfold homogSlotWidth; omega),
                 homogDeg_zeroGateIdx (by omega)⟩

/-- Constructive Strassen homogenization of an arbitrary `NCCircuit F n` (with `0 < n` and
`1 ≤ d`) into a `HomogNCCircuit F n d` computing `homogPart d C.evalOut` of size
`(d + 2) + C.size * (d + 1) * (2 * d + 1)`. -/
def NCCircuit.homogenize {F : Type*} [Semiring F] {n : Nat} (hn : 0 < n)
    (C : NCCircuit F n) (d : Nat) (hd : 1 ≤ d) : HomogNCCircuit F n d where
  size := (d + 2) + homogTotalSize C d
  gate := fun ⟨idx, hidx⟩ =>
    if hpre : idx < d + 2 then
      if h0 : idx = 0 then
        .const 0
      else if h1 : idx = 1 then
        .var ⟨0, hn⟩
      else
        .mul ⟨zeroGateIdx (idx - 2), by dsimp only; unfold zeroGateIdx; split_ifs <;> omega⟩
             ⟨1, by dsimp only; omega⟩
    else
      let off := idx - (d + 2)
      let sw := homogSlotWidth d
      let slot := off / sw
      let r := off % sw
      let v := slot / (d + 1)
      let k := slot % (d + 1)
      have hsw : 0 < sw := by dsimp only [sw]; unfold homogSlotWidth; omega
      have hslot_lt : slot < C.size * (d + 1) := by
        have htot : off < C.size * (d + 1) * sw := by
          dsimp only [off, sw]; unfold homogTotalSize at hidx; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htot)
      have hv_lt : v < C.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hslot_lt)
      have hk_lt : k < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
      have hr_lt : r < sw := Nat.mod_lt _ hsw
      have hidx_eq : homogGateIdx d v k r = idx := by
        unfold homogGateIdx homogIdx
        have h1 : sw * slot + r = off := Nat.div_add_mod off sw
        have h2 : (d + 1) * v + k = slot := Nat.div_add_mod slot (d + 1)
        have h1' : slot * sw + r = off := by rw [Nat.mul_comm]; exact h1
        have h2' : v * (d + 1) + k = slot := by rw [Nat.mul_comm]; exact h2
        rw [h2']
        change (d + 2) + (slot * sw + r) = idx
        rw [h1']
        dsimp only [off]; omega
      (homogBodyGate C d ⟨v, hv_lt⟩ k r hk_lt hr_lt).castIdx hidx_eq
  out := ⟨homogGateIdx d C.out.val d (homogFinalOff d),
    homogGateIdx_lt C C.out.isLt (Nat.lt_succ_self d) (by unfold homogFinalOff homogSlotWidth; omega)⟩
  deg := fun v => homogDeg d v.val
  deg_le := fun ⟨idx, _⟩ => by
    dsimp only
    unfold homogDeg
    split_ifs <;> try omega
    have : ((idx - (d + 2)) / homogSlotWidth d) % (d + 1) < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
    omega
  deg_out := homogDeg_homogGateIdx (Nat.lt_succ_self d)
    (by unfold homogFinalOff homogSlotWidth; omega)
  deg_ok := fun ⟨idx, hidx⟩ => by
    dsimp only
    by_cases hpre : idx < d + 2
    · simp only [hpre, ↓reduceDIte]
      by_cases h0 : idx = 0
      · simp [h0, homogDeg]
      · by_cases h1 : idx = 1
        · simp [h1, homogDeg]
        · simp only [h0, h1, ↓reduceDIte]
          have h1deg : homogDeg d 1 = 1 := by unfold homogDeg; split_ifs <;> omega
          have hzdeg : homogDeg d (zeroGateIdx (idx - 2)) = idx - 2 :=
            homogDeg_zeroGateIdx (by omega)
          have hcur : homogDeg d idx = idx - 1 := by unfold homogDeg; simp [hpre, h0, h1]
          rw [hzdeg, h1deg, hcur]; omega
    · simp only [hpre, ↓reduceDIte]
      have hsw : 0 < homogSlotWidth d := by unfold homogSlotWidth; omega
      have hslot_lt : (idx - (d + 2)) / homogSlotWidth d < C.size * (d + 1) := by
        have htot : idx - (d + 2) < C.size * (d + 1) * homogSlotWidth d := by
          unfold homogTotalSize at hidx; omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htot)
      have hv_lt : (idx - (d + 2)) / homogSlotWidth d / (d + 1) < C.size :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hslot_lt)
      have hk_lt : (idx - (d + 2)) / homogSlotWidth d % (d + 1) < d + 1 :=
        Nat.mod_lt _ (Nat.succ_pos d)
      have hr_lt : (idx - (d + 2)) % homogSlotWidth d < homogSlotWidth d := Nat.mod_lt _ hsw
      have hidx_eq : homogGateIdx d ((idx - (d + 2)) / homogSlotWidth d / (d + 1))
          ((idx - (d + 2)) / homogSlotWidth d % (d + 1))
          ((idx - (d + 2)) % homogSlotWidth d) = idx := by
        unfold homogGateIdx homogIdx
        have h1 : homogSlotWidth d * ((idx - (d + 2)) / homogSlotWidth d) +
            (idx - (d + 2)) % homogSlotWidth d = idx - (d + 2) :=
          Nat.div_add_mod (idx - (d + 2)) (homogSlotWidth d)
        have h2 : (d + 1) * ((idx - (d + 2)) / homogSlotWidth d / (d + 1)) +
            (idx - (d + 2)) / homogSlotWidth d % (d + 1) =
            (idx - (d + 2)) / homogSlotWidth d :=
          Nat.div_add_mod ((idx - (d + 2)) / homogSlotWidth d) (d + 1)
        rw [Nat.mul_comm _ (d + 1), h2, Nat.mul_comm _ (homogSlotWidth d), h1]
        omega
      have hok_body := homogBodyGate_deg_ok C d
        ⟨(idx - (d + 2)) / homogSlotWidth d / (d + 1), hv_lt⟩
        ((idx - (d + 2)) / homogSlotWidth d % (d + 1))
        ((idx - (d + 2)) % homogSlotWidth d) hk_lt hr_lt idx hidx_eq
      unfold ncGateDegOk at hok_body
      generalize hg_eq : (homogBodyGate C d
        ⟨(idx - (d + 2)) / homogSlotWidth d / (d + 1), hv_lt⟩
        ((idx - (d + 2)) / homogSlotWidth d % (d + 1))
        ((idx - (d + 2)) % homogSlotWidth d) hk_lt hr_lt).castIdx hidx_eq = g at hok_body ⊢
      cases g <;> exact hok_body

/-- Helper lemma: every gate in the zero-ladder `zeroGateIdx k` evaluates to `0`. -/
private theorem homogenize_zeroGate_eval {F : Type*} [Semiring F] {n : Nat} (hn : 0 < n)
    (C : NCCircuit F n) (d : Nat) (hd : 1 ≤ d) :
    ∀ k (hk : k ≤ d),
      (C.homogenize hn d hd).toNCCircuit.evalGate
        ⟨zeroGateIdx k, Nat.lt_of_lt_of_le (zeroGateIdx_lt hk) (Nat.le_add_right _ _)⟩ = 0 := by
  intro k
  induction k with
  | zero =>
      intro hk
      have hgate : (C.homogenize hn d hd).gate
          ⟨zeroGateIdx 0, Nat.lt_of_lt_of_le (zeroGateIdx_lt hk) (Nat.le_add_right _ _)⟩ =
          .const 0 := by
        simp [NCCircuit.homogenize, zeroGateIdx]
      rw [(C.homogenize hn d hd).toNCCircuit.evalGate_const _ _ hgate]
      apply ncCoeff_ext; intro w; simp
  | succ m ih =>
      intro hk
      have hlt_succ : zeroGateIdx m < zeroGateIdx (m + 1) := zeroGateIdx_lt_succ m
      have h1_lt : 1 < zeroGateIdx (m + 1) := by unfold zeroGateIdx; simp
      have hgate : (C.homogenize hn d hd).gate
          ⟨zeroGateIdx (m + 1), Nat.lt_of_lt_of_le (zeroGateIdx_lt hk) (Nat.le_add_right _ _)⟩ =
          .mul ⟨zeroGateIdx m, hlt_succ⟩ ⟨1, h1_lt⟩ := by
        have hlt : zeroGateIdx (m + 1) < d + 2 := zeroGateIdx_lt hk
        have h0 : zeroGateIdx (m + 1) ≠ 0 := by unfold zeroGateIdx; simp
        have h1 : zeroGateIdx (m + 1) ≠ 1 := by unfold zeroGateIdx; simp
        have hsub : zeroGateIdx (m + 1) - 2 = m := by unfold zeroGateIdx; simp
        simp only [NCCircuit.homogenize, hlt, h0, h1, ↓reduceDIte, hsub]
      rw [(C.homogenize hn d hd).toNCCircuit.evalGate_mul _ _ _ hgate]
      have hm := ih (by omega)
      rw [hm, zero_mul]

/-- Transport equality for `homogBodyGate` across equal `(v, k, r)`. -/
private theorem homogBodyGate_castIdx_eq {F : Type*} [Semiring F] {n : Nat}
    (C : NCCircuit F n) (d : Nat) {v₁ v₂ : Fin C.size} {k₁ k₂ r₁ r₂ : Nat}
    {hk₁ : k₁ < d + 1} {hk₂ : k₂ < d + 1} {hr₁ : r₁ < homogSlotWidth d}
    {hr₂ : r₂ < homogSlotWidth d} (hv : v₁ = v₂) (hk : k₁ = k₂) (hr : r₁ = r₂)
    (heq : homogGateIdx d v₁.val k₁ r₁ = homogGateIdx d v₂.val k₂ r₂) :
    (homogBodyGate C d v₁ k₁ r₁ hk₁ hr₁).castIdx heq = homogBodyGate C d v₂ k₂ r₂ hk₂ hr₂ := by
  subst hv; subst hk; subst hr; rfl

/-- Correctness of Strassen homogenization: at every gate `v` and degree `k ≤ d`, the final
offset gate `homogGateIdx d v k (homogFinalOff d)` computes `homogPart k (C.evalGate v)`. -/
theorem NCCircuit.homogenize_evalGate {F : Type*} [Semiring F] {n : Nat} (hn : 0 < n)
    (C : NCCircuit F n) (d : Nat) (hd : 1 ≤ d) (v : Fin C.size) (k : Fin (d + 1)) :
    (C.homogenize hn d hd).toNCCircuit.evalGate
        ⟨homogGateIdx d v.val k.val (homogFinalOff d),
          homogGateIdx_lt C v.isLt k.isLt (by unfold homogFinalOff homogSlotWidth; omega)⟩ =
      homogPart k.val (C.evalGate v) := by
  have hfin : homogFinalOff d < homogSlotWidth d := by unfold homogFinalOff homogSlotWidth; omega
  have hdecode : ∀ (v₀ : Nat) (hv₀ : v₀ < C.size) (k₀ : Nat) (hk₀ : k₀ < d + 1)
      (r₀ : Nat) (hr₀ : r₀ < homogSlotWidth d),
      let idx := homogGateIdx d v₀ k₀ r₀
      ¬ (idx < d + 2) ∧
      (idx - (d + 2)) / homogSlotWidth d / (d + 1) = v₀ ∧
      (idx - (d + 2)) / homogSlotWidth d % (d + 1) = k₀ ∧
      (idx - (d + 2)) % homogSlotWidth d = r₀ := by
    intro v₀ _ k₀ hk₀ r₀ hr₀
    have hsub : homogGateIdx d v₀ k₀ r₀ - (d + 2) = homogIdx d v₀ k₀ r₀ := by
      unfold homogGateIdx; omega
    refine ⟨by unfold homogGateIdx; omega, ?_, ?_, ?_⟩
    · rw [hsub, homogIdx_div_slotWidth hr₀, Nat.mul_comm _ (d + 1),
        Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hk₀, Nat.add_zero]
    · rw [hsub, homogIdx_div_slotWidth hr₀, Nat.mul_comm _ (d + 1),
        Nat.mul_add_mod, Nat.mod_eq_of_lt hk₀]
    · rw [hsub, homogIdx_mod_slotWidth hr₀]
  rcases v with ⟨v, hv⟩
  induction v using Nat.strong_induction_on generalizing k with
  | h v ih =>
      rcases k with ⟨k, hk⟩
      have hgate_at : ∀ r (hr : r < homogSlotWidth d),
          (C.homogenize hn d hd).gate ⟨homogGateIdx d v k r, homogGateIdx_lt C hv hk hr⟩ =
            homogBodyGate C d ⟨v, hv⟩ k r hk hr := by
        intro r hr
        obtain ⟨hge, hdv, hdk, hdr⟩ := hdecode v hv k hk r hr
        unfold NCCircuit.homogenize
        dsimp only
        simp only [hge, ↓reduceDIte]
        exact homogBodyGate_castIdx_eq C d (v₂ := ⟨v, hv⟩) (Fin.ext hdv) hdk hdr _
      cases hcg : C.gate ⟨v, hv⟩ with
      | const c =>
          rw [C.evalGate_const ⟨v, hv⟩ c hcg, homogPart_ncConst]
          have hg := hgate_at (homogFinalOff d) hfin
          unfold homogBodyGate at hg
          simp only [hcg] at hg
          by_cases hk0 : k = 0
          · subst hk0
            simp only [↓reduceIte] at hg ⊢
            rw [(C.homogenize hn d hd).toNCCircuit.evalGate_const _ _ hg]
          · simp only [hk0, ↓reduceIte] at hg ⊢
            rw [(C.homogenize hn d hd).toNCCircuit.evalGate_add _ _ _ hg]
            rw [homogenize_zeroGate_eval hn C d hd k (by omega), add_zero]
      | var i =>
          rw [C.evalGate_var ⟨v, hv⟩ i hcg, homogPart_ncVar]
          have hg := hgate_at (homogFinalOff d) hfin
          unfold homogBodyGate at hg
          simp only [hcg] at hg
          by_cases hk1 : k = 1
          · subst hk1
            simp only [↓reduceIte] at hg ⊢
            rw [(C.homogenize hn d hd).toNCCircuit.evalGate_var _ _ hg]
          · simp only [hk1, ↓reduceIte] at hg ⊢
            rw [(C.homogenize hn d hd).toNCCircuit.evalGate_add _ _ _ hg]
            rw [homogenize_zeroGate_eval hn C d hd k (by omega), add_zero]
      | add a b =>
          rw [C.evalGate_add ⟨v, hv⟩ a b hcg, homogPart_add]
          have hg := hgate_at (homogFinalOff d) hfin
          unfold homogBodyGate at hg
          simp only [hcg] at hg
          rw [(C.homogenize hn d hd).toNCCircuit.evalGate_add _ _ _ hg]
          rw [ih a.val a.isLt ⟨k, hk⟩ (Nat.lt_trans a.isLt hv),
              ih b.val b.isLt ⟨k, hk⟩ (Nat.lt_trans b.isLt hv)]
      | mul a b =>
          rw [C.evalGate_mul ⟨v, hv⟩ a b hcg, homogPart_mul]
          have hprod : ∀ j (hj : j ≤ k),
              (C.homogenize hn d hd).toNCCircuit.evalGate
                ⟨homogGateIdx d v k j, homogGateIdx_lt C hv hk (by unfold homogSlotWidth; omega)⟩ =
              homogPart j (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                homogPart (k - j) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
            intro j hj
            have hgj := hgate_at j (by unfold homogSlotWidth; omega)
            unfold homogBodyGate at hgj
            simp only [hcg, hj, ↓reduceDIte] at hgj
            rw [(C.homogenize hn d hd).toNCCircuit.evalGate_mul _ _ _ hgj]
            rw [ih a.val a.isLt ⟨j, by omega⟩ (Nat.lt_trans a.isLt hv),
                ih b.val b.isLt ⟨k - j, by omega⟩ (Nat.lt_trans b.isLt hv)]
          have hacc : ∀ m (hm : m ≤ k),
              (C.homogenize hn d hd).toNCCircuit.evalGate
                ⟨homogGateIdx d v k (if m = 0 then 0 else k + m),
                  homogGateIdx_lt C hv hk (by unfold homogSlotWidth; split_ifs <;> omega)⟩ =
              ∑ j : Fin (m + 1),
                homogPart j.val (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  homogPart (k - j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
            intro m
            induction m with
            | zero =>
                intro _
                simp only [↓reduceIte]
                rw [Fin.sum_univ_one]
                exact hprod 0 (Nat.zero_le k)
            | succ t iht =>
                intro hm
                have hne : t + 1 ≠ 0 := Nat.succ_ne_zero t
                simp only [hne, ↓reduceIte]
                have hgt := hgate_at (k + (t + 1)) (by unfold homogSlotWidth; omega)
                unfold homogBodyGate at hgt
                have hnotle : ¬ (k + (t + 1) ≤ k) := by omega
                have hle2 : k + (t + 1) ≤ 2 * k := by omega
                simp only [hcg, hnotle, hle2, ↓reduceDIte] at hgt
                rw [(C.homogenize hn d hd).toNCCircuit.evalGate_add _ _ _ hgt]
                have hprev_eq : (if k + (t + 1) = k + 1 then homogGateIdx d v k 0
                    else homogGateIdx d v k (k + (t + 1) - 1)) =
                    homogGateIdx d v k (if t = 0 then 0 else k + t) := by
                  by_cases ht0 : t = 0
                  · subst ht0; simp
                  · have hne1 : k + (t + 1) ≠ k + 1 := by omega
                    simp only [hne1, ht0, ↓reduceIte]
                    exact congrArg (homogGateIdx d v k) (by omega)
                have hsub_eq : k + (t + 1) - k = t + 1 := by omega
                have hprev_lt : (if k + (t + 1) = k + 1 then homogGateIdx d v k 0
                    else homogGateIdx d v k (k + (t + 1) - 1)) < (C.homogenize hn d hd).size := by
                  rw [hprev_eq]
                  exact homogGateIdx_lt C hv hk (by unfold homogSlotWidth; split_ifs <;> omega)
                have hleft : (C.homogenize hn d hd).toNCCircuit.evalGate
                    ⟨if k + (t + 1) = k + 1 then homogGateIdx d v k 0
                      else homogGateIdx d v k (k + (t + 1) - 1), hprev_lt⟩ =
                    ∑ j : Fin (t + 1),
                      homogPart j.val (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                        homogPart (k - j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
                  have := iht (by omega)
                  convert this using 2
                  exact Fin.ext hprev_eq
                have hright : (C.homogenize hn d hd).toNCCircuit.evalGate
                    ⟨homogGateIdx d v k (k + (t + 1) - k),
                      homogGateIdx_lt C hv hk (by unfold homogSlotWidth; omega)⟩ =
                    homogPart (t + 1) (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                      homogPart (k - (t + 1)) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
                  have := hprod (t + 1) hm
                  convert this using 2
                  exact Fin.ext (congrArg (homogGateIdx d v k) hsub_eq)
                rw [hleft, hright]
                symm
                rw [Fin.sum_univ_castSucc]
                rfl
          have h2k := hacc k (le_refl k)
          have h2k_eq : (if k = 0 then 0 else k + k) = 2 * k := by split_ifs <;> omega
          have h2k' : (C.homogenize hn d hd).toNCCircuit.evalGate
              ⟨homogGateIdx d v k (2 * k),
                homogGateIdx_lt C hv hk (by unfold homogSlotWidth; omega)⟩ =
              ∑ j : Fin (k + 1),
                homogPart j.val (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hv⟩) *
                  homogPart (k - j.val) (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hv⟩) := by
            convert h2k using 2
            exact Fin.ext (congrArg (homogGateIdx d v k) h2k_eq.symm)
          by_cases hkd : k = d
          · convert h2k' using 2
            exact Fin.ext (congrArg (homogGateIdx d v k) (by unfold homogFinalOff; omega))
          · have hgf := hgate_at (homogFinalOff d) hfin
            unfold homogBodyGate at hgf
            have h1 : ¬ (homogFinalOff d ≤ k) := by unfold homogFinalOff; omega
            have h2 : ¬ (homogFinalOff d ≤ 2 * k) := by unfold homogFinalOff; omega
            simp only [hcg, h1, h2, ↓reduceDIte] at hgf
            rw [(C.homogenize hn d hd).toNCCircuit.evalGate_add _ _ _ hgf]
            rw [h2k', homogenize_zeroGate_eval hn C d hd k (by omega), add_zero]

/-- **Strassen Homogenization Theorem for Non-Commutative Circuits (`homogenize_spec`):**
Every `NCCircuit F n` (with `0 < n`) of size `s` and every target degree `d ≥ 1` compiles to a
`HomogNCCircuit F n d` computing `homogPart d C.evalOut` of size
`(d + 2) + s * (d + 1) * (2 * d + 1)`. -/
theorem NCCircuit.homogenize_spec {F : Type*} [Semiring F] {n : Nat} (hn : 0 < n)
    (C : NCCircuit F n) (d : Nat) (hd : 1 ≤ d) :
    (C.homogenize hn d hd).toNCCircuit.evalOut = homogPart d C.evalOut ∧
    (C.homogenize hn d hd).size = (d + 2) + C.size * (d + 1) * (2 * d + 1) := by
  constructor
  · exact C.homogenize_evalGate hn d hd C.out ⟨d, Nat.lt_succ_self d⟩
  · rfl

/-! ## Section 2: HWY '11 Balanced Product-Gate Decomposition Theorem -/

/-- Threshold degree `2 * d / 3` separating heavy gates from balanced/light gates in the
Hrubeš–Wigderson–Yehudayoff (2011) structure theorem. -/
def hwyThresh (d : Nat) : Nat := 2 * d / 3

/-- Arithmetic core of HWY '11: for `d ≥ 2`, two children of a degree-`≤ d` multiplication gate
cannot both exceed `2 * d / 3`. -/
theorem hwy_not_both_heavy {d a b : Nat} (_hd : 2 ≤ d) (hsum : a + b ≤ d)
    (ha : hwyThresh d < a) : b ≤ hwyThresh d := by
  unfold hwyThresh at *; omega

/-- Arithmetic core of HWY '11: if a multiplication gate has degree `> 2 * d / 3` while both
children have degree `≤ 2 * d / 3`, then the larger child has degree strictly in
`(d / 3, 2 * d / 3]`. -/
theorem hwy_balanced_child {d a b : Nat} (_hd : 2 ≤ d)
    (hsum : hwyThresh d < a + b) (ha : a ≤ hwyThresh d) (hb : b ≤ hwyThresh d) :
    (b ≤ a → d / 3 < a ∧ a ≤ hwyThresh d) ∧
    (a < b → d / 3 < b ∧ b ≤ hwyThresh d) := by
  unfold hwyThresh at *
  constructor <;> intro h <;> omega

/-- A two-sided context polynomial for inserting a middle factor of degree `midDeg` at position
`offset` inside a length-`d` word: `ctx wL wR` scores the prefix `wL` and suffix `wR`. -/
abbrev ContextPoly (F : Type*) (n : Nat) : Type _ :=
  List (Fin n) → List (Fin n) → F

/-- A single wrapped factor term in the HWY '11 non-commutative circuit decomposition:
an inner homogeneous polynomial `inner` of degree `midDeg` inserted at left offset `offset`
into a two-sided context `ctx` of total word length `d`. -/
structure WrapTerm (F : Type*) [Semiring F] (n d : Nat) : Type _ where
  -- Left prefix length `k` before the inserted factor.
  offset : Nat
  -- Degree `m` of the inserted inner factor.
  midDeg : Nat
  -- Fit condition `offset + midDeg ≤ d`.
  hfit : offset + midDeg ≤ d
  -- Inner non-commutative polynomial factor.
  inner : NCPoly F n
  -- Homogeneity certificate for `inner`.
  inner_homog : IsHomogNCPoly midDeg inner
  -- Two-sided context scoring `(prefix, suffix)` outside `[offset, offset + midDeg)`.
  ctx : ContextPoly F n

/-- Predicate stating that a `WrapTerm` has balanced middle degree `d / 3 < midDeg ≤ 2 * d / 3`. -/
def IsBalancedWrapTerm {F : Type*} [Semiring F] {n d : Nat} (T : WrapTerm F n d) : Prop :=
  d / 3 < T.midDeg ∧ T.midDeg ≤ hwyThresh d

/-- Evaluation of a `WrapTerm` as a homogeneous degree-`d` non-commutative polynomial. -/
noncomputable def WrapTerm.eval {F : Type*} [Semiring F] {n d : Nat}
    (T : WrapTerm F n d) : NCPoly F n :=
  ∑ w : Fin d → Fin n,
    ncMonomial (List.ofFn w)
      (T.ctx ((List.ofFn w).take T.offset) ((List.ofFn w).drop (T.offset + T.midDeg)) *
        ncCoeff (((List.ofFn w).drop T.offset).take T.midDeg) T.inner)

/-- `WrapTerm.eval` is homogeneous of degree `d`. -/
theorem WrapTerm.eval_isHomog {F : Type*} [Semiring F] {n d : Nat}
    (T : WrapTerm F n d) : IsHomogNCPoly d T.eval := by
  apply isHomogNCPoly_sum
  intro w _
  simpa using isHomogNCPoly_ncMonomial (List.ofFn w) _

/-- Exact coefficient of a length-`d` word `w` in `T.eval`. -/
theorem WrapTerm.ncCoeff_eval {F : Type*} [Semiring F] {n d : Nat}
    (T : WrapTerm F n d) {w : List (Fin n)} (hw : w.length = d) :
    ncCoeff w T.eval =
      T.ctx (w.take T.offset) (w.drop (T.offset + T.midDeg)) *
        ncCoeff ((w.drop T.offset).take T.midDeg) T.inner := by
  subst hw
  let wf : Fin w.length → Fin n := fun i => w[i]
  have hwf : List.ofFn wf = w := by simp [wf]
  unfold WrapTerm.eval
  rw [ncCoeff_sum, Finset.sum_eq_single wf]
  · simp [hwf]
  · intro u _ hne
    rw [ncCoeff_ncMonomial]
    have hne' : List.ofFn u ≠ w := by
      intro heq
      apply hne
      funext i
      have hget := congrArg (fun l => l[i.val]?) heq
      simpa [wf] using hget
    simp [hne']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Recursive two-sided context accumulator `hwyCtxAux C v u wL wR` aggregating ALL DAG paths
from balanced gate `u` to heavy gate `v` (`hwyThresh d < C.deg v`) with prefix `wL` and suffix
`wR`. Aggregating by gate `u` keeps the total number of `WrapTerm`s bounded by `C.size * (d + 1)`
regardless of DAG depth. -/
noncomputable def hwyCtxAux {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) :
    (k : Nat) → (hk : k < C.size) → Fin C.size → List (Fin n) → List (Fin n) → F
  | k, hk, u, wL, wR =>
      match C.gate ⟨k, hk⟩ with
      | .const _ => 0
      | .var _ => 0
      | .add a b =>
          hwyCtxAux C a.val (Nat.lt_trans a.isLt hk) u wL wR +
            hwyCtxAux C b.val (Nat.lt_trans b.isLt hk) u wL wR
      | .mul a b =>
          let da := C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩
          let db := C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩
          if hwyThresh d < da then
            if db ≤ wR.length then
              hwyCtxAux C a.val (Nat.lt_trans a.isLt hk) u wL (wR.take (wR.length - db)) *
                ncCoeff (wR.drop (wR.length - db))
                  (C.toNCCircuit.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩)
            else 0
          else if hwyThresh d < db then
            if da ≤ wL.length then
              ncCoeff (wL.take da)
                (C.toNCCircuit.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩) *
                hwyCtxAux C b.val (Nat.lt_trans b.isLt hk) u (wL.drop da) wR
            else 0
          else if db ≤ da then
            if u.val = a.val ∧ wL = [] ∧ wR.length = db then
              ncCoeff wR (C.toNCCircuit.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩)
            else 0
          else
            if u.val = b.val ∧ wR = [] ∧ wL.length = da then
              ncCoeff wL (C.toNCCircuit.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩)
            else 0

/-- Helper: `hwyCtxAux` vanishes unless `d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d`. -/
private theorem hwyCtxAux_eq_zero_of_not_balanced {F : Type*} [Semiring F] {n d : Nat}
    (hd : 2 ≤ d) (C : HomogNCCircuit F n d) (v : Fin C.size)
    (hv : hwyThresh d < C.deg v) (u : Fin C.size)
    (hu : ¬ (d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d)) (wL wR : List (Fin n)) :
    hwyCtxAux C v.val v.isLt u wL wR = 0 := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on generalizing wL wR with
  | h k ih =>
      have hok := C.deg_ok ⟨k, hk⟩
      rw [hwyCtxAux]
      cases hgate : C.gate ⟨k, hk⟩ with
      | const _ => rfl
      | var _ => rfl
      | add a b =>
          simp only [hgate] at hok
          dsimp only
          have ha : hwyThresh d < C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩ := by omega
          have hb : hwyThresh d < C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by omega
          rw [ih a.val a.isLt wL wR (Nat.lt_trans a.isLt hk) ha,
              ih b.val b.isLt wL wR (Nat.lt_trans b.isLt hk) hb, add_zero]
      | mul a b =>
          simp only [hgate] at hok
          dsimp only
          by_cases ha : hwyThresh d < C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩
          · simp only [ha, ↓reduceIte]
            split_ifs
            · rw [ih a.val a.isLt wL _ (Nat.lt_trans a.isLt hk) ha, zero_mul]
            · rfl
          · simp only [ha, ↓reduceIte]
            by_cases hb : hwyThresh d < C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩
            · simp only [hb, ↓reduceIte]
              split_ifs
              · rw [ih b.val b.isLt _ wR (Nat.lt_trans b.isLt hk) hb, mul_zero]
              · rfl
            · simp only [hb, ↓reduceIte]
              have hbal := hwy_balanced_child hd (by omega : hwyThresh d <
                C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩ + C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩)
                (by omega) (by omega)
              by_cases hab : C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩ ≤
                  C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩
              · simp only [hab, ↓reduceIte]
                split_ifs with hcond
                · exfalso; apply hu
                  have hueq : u = ⟨a.val, Nat.lt_trans a.isLt hk⟩ := Fin.ext hcond.1
                  rw [hueq]; exact hbal.1 hab
                · rfl
              · simp only [hab, ↓reduceIte]
                split_ifs with hcond
                · exfalso; apply hu
                  have hueq : u = ⟨b.val, Nat.lt_trans b.isLt hk⟩ := Fin.ext hcond.1
                  rw [hueq]; exact hbal.2 (by omega)
                · rfl

/-- Helper: `hwyCtxAux` vanishes if `wL.length + C.deg u + wR.length ≠ C.deg v`. -/
private theorem hwyCtxAux_eq_zero_of_len_ne {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) (v : Fin C.size) (u : Fin C.size) (wL wR : List (Fin n))
    (hlen : wL.length + C.deg u + wR.length ≠ C.deg v) :
    hwyCtxAux C v.val v.isLt u wL wR = 0 := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on generalizing wL wR with
  | h k ih =>
      have hok := C.deg_ok ⟨k, hk⟩
      rw [hwyCtxAux]
      cases hgate : C.gate ⟨k, hk⟩ with
      | const _ => rfl
      | var _ => rfl
      | add a b =>
          simp only [hgate] at hok
          dsimp only
          rw [ih a.val a.isLt wL wR (Nat.lt_trans a.isLt hk) (by omega),
              ih b.val b.isLt wL wR (Nat.lt_trans b.isLt hk) (by omega), add_zero]
      | mul a b =>
          simp only [hgate] at hok
          dsimp only
          split_ifs with ha hwr hb hwl hab hca hcb
          · have h1 : wL.length + C.deg u +
                (wR.take (wR.length - C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩)).length ≠
                C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩ := by
              rw [List.length_take]; omega
            rw [ih a.val a.isLt wL _ (Nat.lt_trans a.isLt hk) h1, zero_mul]
          · rfl
          · have h1 : (wL.drop (C.deg ⟨a.val, Nat.lt_trans a.isLt hk⟩)).length + C.deg u +
                wR.length ≠ C.deg ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by
              rw [List.length_drop]; omega
            rw [ih b.val b.isLt _ wR (Nat.lt_trans b.isLt hk) h1, mul_zero]
          · rfl
          · exfalso
            have hueq : u = ⟨a.val, Nat.lt_trans a.isLt hk⟩ := Fin.ext hca.1
            rw [hueq, hca.2.1, List.length_nil, hca.2.2] at hlen
            omega
          · rfl
          · exfalso
            have hueq : u = ⟨b.val, Nat.lt_trans b.isLt hk⟩ := Fin.ext hcb.1
            rw [hueq, hcb.2.1, List.length_nil, hcb.2.2] at hlen
            omega
          · rfl

/-- **Main Structural Identity of HWY '11 (`hwyCtxAux_decomp`):**
For every heavy gate `v` (`hwyThresh d < C.deg v`) of a homogeneous circuit `C` of degree `d ≥ 2`,
and every word `w` of length `C.deg v`, `ncCoeff w (C.evalGate v)` equals the exact double sum
over all balanced gates `u` and offsets `k` of `hwyCtxAux C v u (wL) (wR) * ncCoeff wM (eval u)`. -/
theorem hwyCtxAux_decomp {F : Type*} [CommSemiring F] {n d : Nat}
    (hd : 2 ≤ d) (C : HomogNCCircuit F n d) (v : Fin C.size)
    (hv : hwyThresh d < C.deg v) (w : List (Fin n)) (hw : w.length = C.deg v) :
    ncCoeff w (C.toNCCircuit.evalGate v) =
      ∑ u : Fin C.size, ∑ k : Fin (d + 1),
        if k.val + C.deg u ≤ C.deg v then
          hwyCtxAux C v.val v.isLt u (w.take k.val) (w.drop (k.val + C.deg u)) *
            ncCoeff ((w.drop k.val).take (C.deg u)) (C.toNCCircuit.evalGate u)
        else 0 := by
  rcases v with ⟨idx, hidx⟩
  induction idx using Nat.strong_induction_on generalizing w with
  | h idx ih =>
      have hok := C.deg_ok ⟨idx, hidx⟩
      have hdv_le : C.deg ⟨idx, hidx⟩ ≤ d := C.deg_le ⟨idx, hidx⟩
      have ht_pos : 1 ≤ hwyThresh d := by unfold hwyThresh; omega
      cases hgate : C.gate ⟨idx, hidx⟩ with
      | const c =>
          simp only [hgate] at hok; omega
      | var i =>
          simp only [hgate] at hok; omega
      | add a b =>
          simp only [hgate] at hok
          rw [C.toNCCircuit.evalGate_add _ _ _ hgate, ncCoeff_add]
          have ha_heavy : hwyThresh d < C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩ := by omega
          have hb_heavy : hwyThresh d < C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩ := by omega
          rw [ih a.val a.isLt w (Nat.lt_trans a.isLt hidx) ha_heavy (by omega),
              ih b.val b.isLt w (Nat.lt_trans b.isLt hidx) hb_heavy (by omega)]
          rw [← Finset.sum_add_distrib]
          congr 1; funext u
          rw [← Finset.sum_add_distrib]
          congr 1; funext k
          simp only [hok.1, hok.2]
          split_ifs with hfit
          · conv_rhs => rw [hwyCtxAux]
            simp only [hgate, add_mul]
          · simp
      | mul a b =>
          simp only [hgate] at hok
          let af : Fin C.size := ⟨a.val, Nat.lt_trans a.isLt hidx⟩
          let bf : Fin C.size := ⟨b.val, Nat.lt_trans b.isLt hidx⟩
          have hda_eq : C.deg af = C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩ := rfl
          have hdb_eq : C.deg bf = C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩ := rfl
          rw [C.toNCCircuit.evalGate_mul _ _ _ hgate]
          rw [ncCoeff_mul_of_isHomog (C.evalGate_isHomog af) (C.evalGate_isHomog bf)
            (by rw [hok, hw])]
          by_cases ha : hwyThresh d < C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩
          · -- Left child `af` is heavy; right child `bf` is light.
            have hwa : (w.take (C.deg af)).length = C.deg af := by rw [List.length_take]; omega
            rw [ih a.val a.isLt (w.take (C.deg af)) (Nat.lt_trans a.isLt hidx) ha hwa]
            rw [Finset.sum_mul]
            congr 1; funext u
            rw [Finset.sum_mul]
            congr 1; funext k
            by_cases hfitA : k.val + C.deg u ≤ C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩
            · have hfitV : k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩ := by omega
              simp only [hfitA, hfitV, ↓reduceIte]
              conv_rhs => rw [hwyCtxAux]
              have hdb_le : C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩ ≤
                  (w.drop (k.val + C.deg u)).length := by
                rw [List.length_drop]; omega
              simp only [hgate, ha, hdb_le, ↓reduceIte]
              have ht1 : (w.take (C.deg af)).take k.val = w.take k.val := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              have ht2 : ((w.take (C.deg af)).drop k.val).take (C.deg u) =
                  (w.drop k.val).take (C.deg u) := by
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
              have hsub : (w.drop (k.val + C.deg u)).length - C.deg bf =
                  C.deg af - (k.val + C.deg u) := by
                rw [List.length_drop]; omega
              have hr1 : (w.drop (k.val + C.deg u)).take
                  ((w.drop (k.val + C.deg u)).length - C.deg bf) =
                  (w.take (C.deg af)).drop (k.val + C.deg u) := by
                rw [hsub, List.drop_take]
              have hr2 : (w.drop (k.val + C.deg u)).drop
                  ((w.drop (k.val + C.deg u)).length - C.deg bf) =
                  w.drop (C.deg af) := by
                rw [hsub, List.drop_drop]
                congr 1; omega
              dsimp only [af, bf] at ht1 ht2 hr1 hr2 ⊢
              rw [ht1, ht2, hr1, hr2]
              ring
            · simp only [hfitA, ↓reduceIte, zero_mul]
              by_cases hfitV : k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩
              · simp only [hfitV, ↓reduceIte]
                conv_rhs => rw [hwyCtxAux]
                have hdb_not : ¬ (C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩ ≤
                    (w.drop (k.val + C.deg u)).length) := by
                  rw [List.length_drop]; omega
                simp only [hgate, ha, hdb_not, ↓reduceIte, zero_mul]
              · simp only [hfitV, ↓reduceIte]
          · by_cases hb : hwyThresh d < C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩
            · -- Right child `bf` is heavy; left child `af` is light.
              have hwb : (w.drop (C.deg af)).length = C.deg bf := by rw [List.length_drop]; omega
              rw [ih b.val b.isLt (w.drop (C.deg af)) (Nat.lt_trans b.isLt hidx) hb hwb]
              rw [Finset.mul_sum]
              congr 1; funext u
              rw [Finset.mul_sum]
              let s : Finset (Fin (d + 1)) :=
                Finset.univ.filter fun k' => k'.val + C.deg u ≤ C.deg bf
              let t : Finset (Fin (d + 1)) :=
                Finset.univ.filter fun k => C.deg af ≤ k.val ∧ k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩
              have hlhs :
                  (∑ k' : Fin (d + 1),
                    ncCoeff (w.take (C.deg af)) (C.toNCCircuit.evalGate af) *
                      if k'.val + C.deg u ≤ C.deg bf then
                        hwyCtxAux C b.val (Nat.lt_trans b.isLt hidx) u
                          ((w.drop (C.deg af)).take k'.val)
                          ((w.drop (C.deg af)).drop (k'.val + C.deg u)) *
                          ncCoeff (((w.drop (C.deg af)).drop k'.val).take (C.deg u))
                            (C.toNCCircuit.evalGate u)
                      else 0) =
                  ∑ k' ∈ s,
                    ncCoeff (w.take (C.deg af)) (C.toNCCircuit.evalGate af) *
                      (hwyCtxAux C b.val (Nat.lt_trans b.isLt hidx) u
                        ((w.drop (C.deg af)).take k'.val)
                        ((w.drop (C.deg af)).drop (k'.val + C.deg u)) *
                        ncCoeff (((w.drop (C.deg af)).drop k'.val).take (C.deg u))
                          (C.toNCCircuit.evalGate u)) := by
                rw [← Finset.sum_subset (Finset.subset_univ s)]
                · apply Finset.sum_congr rfl
                  intro k' hk'
                  have hf : k'.val + C.deg u ≤ C.deg bf := (Finset.mem_filter.mp hk').2
                  simp [hf]
                · intro k' _ hk'
                  have hf : ¬ (k'.val + C.deg u ≤ C.deg bf) := by
                    simpa [s] using hk'
                  simp [hf]
              have hrhs :
                  (∑ k : Fin (d + 1),
                    if k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩ then
                      hwyCtxAux C idx hidx u (w.take k.val) (w.drop (k.val + C.deg u)) *
                        ncCoeff ((w.drop k.val).take (C.deg u)) (C.toNCCircuit.evalGate u)
                    else 0) =
                  ∑ k ∈ t,
                    hwyCtxAux C idx hidx u (w.take k.val) (w.drop (k.val + C.deg u)) *
                      ncCoeff ((w.drop k.val).take (C.deg u)) (C.toNCCircuit.evalGate u) := by
                rw [← Finset.sum_subset (Finset.subset_univ t)]
                · apply Finset.sum_congr rfl
                  intro k hk
                  have hf : k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩ := (Finset.mem_filter.mp hk).2.2
                  simp [hf]
                · intro k _ hk
                  by_cases hfit : k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩
                  · simp only [hfit, ↓reduceIte]
                    have hlt : k.val < C.deg af := by
                      by_contra hge
                      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hfit⟩)
                    rw [hwyCtxAux]
                    have hda_not : ¬ (C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩ ≤
                        (w.take k.val).length) := by
                      rw [List.length_take]; omega
                    simp only [hgate, ha, hb, hda_not, ↓reduceIte, zero_mul]
                  · simp only [hfit, ↓reduceIte]
              rw [hlhs, hrhs]
              refine Finset.sum_bij
                (fun (k' : Fin (d + 1)) (hk' : k' ∈ s) =>
                  (⟨k'.val + C.deg af, by
                    have hf : k'.val + C.deg u ≤ C.deg bf := (Finset.mem_filter.mp hk').2
                    omega⟩ : Fin (d + 1))) ?_ ?_ ?_ ?_
              · intro k' hk'
                have hf : k'.val + C.deg u ≤ C.deg bf := (Finset.mem_filter.mp hk').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
              · intro k₁ _ k₂ _ heq
                exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
              · intro k hk
                have hf := (Finset.mem_filter.mp hk).2
                refine ⟨⟨k.val - C.deg af, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                  Fin.ext (by dsimp only; omega)⟩
              · intro k' hk'
                have hf : k'.val + C.deg u ≤ C.deg bf := (Finset.mem_filter.mp hk').2
                dsimp only
                conv_rhs => rw [hwyCtxAux]
                have hda_le : C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩ ≤
                    (w.take (k'.val + C.deg af)).length := by
                  rw [List.length_take]; omega
                simp only [hgate, ha, hb, hda_le, ↓reduceIte]
                have ht1 : (w.take (k'.val + C.deg af)).take (C.deg af) = w.take (C.deg af) := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                have ht2 : (w.take (k'.val + C.deg af)).drop (C.deg af) =
                    (w.drop (C.deg af)).take k'.val := by
                  rw [List.drop_take]
                  congr 1; omega
                have hd1 : (w.drop (C.deg af)).drop (k'.val + C.deg u) =
                    w.drop (k'.val + C.deg af + C.deg u) := by
                  rw [List.drop_drop]; congr 1; omega
                have hd2 : ((w.drop (C.deg af)).drop k'.val).take (C.deg u) =
                    (w.drop (k'.val + C.deg af)).take (C.deg u) := by
                  rw [List.drop_drop]; congr 2; omega
                dsimp only [af, bf] at ht1 ht2 hd1 hd2 ⊢
                rw [ht1, ht2, hd1, hd2, mul_assoc]
            · -- Balanced multiplication gate: both children have degree `≤ hwyThresh d`.
              by_cases hab : C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩ ≤
                  C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩
              · -- Larger child is `af`; the unique nonzero term is `(u, k) = (af, 0)`.
                have hfit_af : 0 + C.deg af ≤ C.deg ⟨idx, hidx⟩ := by omega
                symm
                rw [Finset.sum_eq_single af]
                · rw [Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩]
                  · simp only [hfit_af, ↓reduceIte]
                    rw [hwyCtxAux]
                    have hdrop_len : (w.drop (C.deg ⟨a.val, Nat.lt_trans a.isLt hidx⟩)).length =
                        C.deg ⟨b.val, Nat.lt_trans b.isLt hidx⟩ := by
                      rw [List.length_drop]; omega
                    dsimp only [af, bf]
                    simp only [hgate, ha, hb, hab, ↓reduceIte, Nat.zero_add, List.drop_zero,
                      List.take_zero, true_and, hdrop_len]
                    exact mul_comm _ _
                  · intro k _ hk0
                    by_cases hfit : k.val + C.deg af ≤ C.deg ⟨idx, hidx⟩
                    · simp only [hfit, ↓reduceIte]
                      rw [hwyCtxAux]
                      have hne : w.take k.val ≠ [] := by
                        intro hemp
                        have hlen := congrArg List.length hemp
                        rw [List.length_take, List.length_nil] at hlen
                        have : k.val = 0 := by omega
                        exact hk0 (Fin.ext this)
                      simp only [hgate, ha, hb, hab, hne, ↓reduceIte,
                        false_and, and_false, zero_mul]
                    · simp only [hfit, ↓reduceIte]
                  · intro hmem; exact absurd (Finset.mem_univ _) hmem
                · intro u _ hu_ne
                  apply Finset.sum_eq_zero
                  intro k _
                  by_cases hfit : k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩
                  · simp only [hfit, ↓reduceIte]
                    rw [hwyCtxAux]
                    have hne : u.val ≠ a.val := fun h => hu_ne (Fin.ext h)
                    simp only [hgate, ha, hb, hab, hne, ↓reduceIte,
                      false_and, zero_mul]
                  · simp only [hfit, ↓reduceIte]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · -- Larger child is `bf`; the unique nonzero term is `(u, k) = (bf, C.deg af)`.
                have hfit_bf : C.deg af + C.deg bf ≤ C.deg ⟨idx, hidx⟩ := by omega
                have hda_lt : C.deg af < d + 1 := by omega
                symm
                rw [Finset.sum_eq_single bf]
                · rw [Finset.sum_eq_single ⟨C.deg af, hda_lt⟩]
                  · simp only [hfit_bf, ↓reduceIte]
                    rw [hwyCtxAux]
                    have hdrop_nil : w.drop (C.deg af + C.deg bf) = [] := by
                      rw [List.drop_eq_nil_iff]; omega
                    have htake_len : (w.take (C.deg af)).length = C.deg af := by
                      rw [List.length_take]; omega
                    have hcond : bf.val = b.val ∧ w.drop (C.deg af + C.deg bf) = [] ∧
                        (w.take (C.deg af)).length = C.deg af := ⟨rfl, hdrop_nil, htake_len⟩
                    dsimp only [af, bf] at hcond ⊢
                    simp only [hgate, ha, hb, hab, hcond, ↓reduceIte]
                    have hmid : (w.drop (C.deg af)).take (C.deg bf) = w.drop (C.deg af) := by
                      rw [List.take_of_length_le]; rw [List.length_drop]; omega
                    exact congrArg (ncCoeff (w.take (C.deg af)) _ * ncCoeff · _) hmid
                  · intro k _ hka
                    by_cases hfit : k.val + C.deg bf ≤ C.deg ⟨idx, hidx⟩
                    · simp only [hfit, ↓reduceIte]
                      rw [hwyCtxAux]
                      have hne : w.drop (k.val + C.deg bf) ≠ [] := by
                        intro hemp
                        have hlen := congrArg List.length hemp
                        rw [List.length_drop, List.length_nil] at hlen
                        have : k.val = C.deg af := by omega
                        exact hka (Fin.ext this)
                      simp only [hgate, ha, hb, hab, hne, ↓reduceIte,
                        false_and, and_false, zero_mul]
                    · simp only [hfit, ↓reduceIte]
                  · intro hmem; exact absurd (Finset.mem_univ _) hmem
                · intro u _ hu_ne
                  apply Finset.sum_eq_zero
                  intro k _
                  by_cases hfit : k.val + C.deg u ≤ C.deg ⟨idx, hidx⟩
                  · simp only [hfit, ↓reduceIte]
                    rw [hwyCtxAux]
                    have hne : u.val ≠ b.val := fun h => hu_ne (Fin.ext h)
                    simp only [hgate, ha, hb, hab, hne, ↓reduceIte,
                      false_and, zero_mul]
                  · simp only [hfit, ↓reduceIte]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Helper: build the list of balanced `WrapTerm`s contributed by gate `u` of `C`. -/
noncomputable def hwyTermsForGate {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) (u : Fin C.size) : List (WrapTerm F n d) :=
  if d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d then
    (List.finRange (d + 1)).filterMap fun k =>
      if hfit : k.val + C.deg u ≤ d then
        some {
          offset := k.val
          midDeg := C.deg u
          hfit := hfit
          inner := C.toNCCircuit.evalGate u
          inner_homog := C.evalGate_isHomog u
          ctx := fun wL wR => hwyCtxAux C C.out.val C.out.isLt u wL wR
        }
      else none
  else []

/-- Explicit list of all balanced `WrapTerm`s in the HWY '11 decomposition of `C`. -/
noncomputable def hwyBalancedTerms {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) : List (WrapTerm F n d) :=
  (List.finRange C.size).flatMap (hwyTermsForGate C)

/-- Every term in `hwyBalancedTerms C` has balanced middle degree `d / 3 < midDeg ≤ 2 * d / 3`. -/
theorem hwyBalancedTerms_all_balanced {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) :
    ∀ T ∈ hwyBalancedTerms C, IsBalancedWrapTerm T := by
  intro T hT
  unfold hwyBalancedTerms at hT
  rw [List.mem_flatMap] at hT
  rcases hT with ⟨u, _, hTu⟩
  unfold hwyTermsForGate at hTu
  split_ifs at hTu with hbal
  · rw [List.mem_filterMap] at hTu
    rcases hTu with ⟨k, _, hTk⟩
    split_ifs at hTk with hfit
    cases hTk
    exact hbal
  · cases hTu

/-- The number of balanced `WrapTerm`s in `hwyBalancedTerms C` is at most `C.size * (d + 1)`. -/
theorem hwyBalancedTerms_length_le {F : Type*} [Semiring F] {n d : Nat}
    (C : HomogNCCircuit F n d) :
    (hwyBalancedTerms C).length ≤ C.size * (d + 1) := by
  unfold hwyBalancedTerms
  rw [List.length_flatMap]
  have hle : ∀ u ∈ List.finRange C.size, (hwyTermsForGate C u).length ≤ d + 1 := by
    intro u _
    unfold hwyTermsForGate
    split_ifs
    · calc
        ((List.finRange (d + 1)).filterMap _).length ≤ (List.finRange (d + 1)).length :=
          List.length_filterMap_le _ _
        _ = d + 1 := List.length_finRange
    · simp
  have hlist_le : ∀ l : List (Fin C.size),
      (l.map fun u => (hwyTermsForGate C u).length).sum ≤ (l.map fun _ => d + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hle a (List.mem_finRange a)) ih
  calc
    ((List.finRange C.size).map fun u => (hwyTermsForGate C u).length).sum
        ≤ ((List.finRange C.size).map fun _ => d + 1).sum := hlist_le (List.finRange C.size)
    _ = C.size * (d + 1) := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]

/-- Helper: sum of `f` over `List.finRange m` equals `∑ i : Fin m, f i`. -/
private theorem list_sum_map_finRange {M : Type*} [AddCommMonoid M] (m : Nat) (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [← Fin.sum_univ_def]

/-- Helper: word coefficient of a list sum of `NCPoly`s. -/
private theorem ncCoeff_list_sum {F : Type*} [Semiring F] {n : Nat}
    (L : List (NCPoly F n)) (w : List (Fin n)) :
    ncCoeff w L.sum = (L.map (ncCoeff w)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Helper: evaluating `hwyTermsForGate C u` at a length-`d` word `w`. -/
private theorem ncCoeff_hwyTermsForGate {F : Type*} [Semiring F] {n d : Nat}
    (hd : 2 ≤ d) (C : HomogNCCircuit F n d) (u : Fin C.size)
    {w : List (Fin n)} (hw : w.length = d) :
    ncCoeff w ((hwyTermsForGate C u).map WrapTerm.eval).sum =
      ∑ k : Fin (d + 1),
        if k.val + C.deg u ≤ d then
          hwyCtxAux C C.out.val C.out.isLt u (w.take k.val) (w.drop (k.val + C.deg u)) *
            ncCoeff ((w.drop k.val).take (C.deg u)) (C.toNCCircuit.evalGate u)
        else 0 := by
  have hout : hwyThresh d < C.deg C.out := by
    rw [C.deg_out]; unfold hwyThresh; omega
  unfold hwyTermsForGate
  by_cases hbal : d / 3 < C.deg u ∧ C.deg u ≤ hwyThresh d
  · simp only [hbal]
    rw [ncCoeff_list_sum, List.map_map, ← list_sum_map_finRange]
    -- Show `((l.filterMap g).map h).sum = (l.map fun k => ...).sum`
    suffices ∀ (l : List (Fin (d + 1))),
        ((l.filterMap fun k =>
          if hfit : k.val + C.deg u ≤ d then
            some ({
              offset := k.val
              midDeg := C.deg u
              hfit := hfit
              inner := C.toNCCircuit.evalGate u
              inner_homog := C.evalGate_isHomog u
              ctx := fun wL wR => hwyCtxAux C C.out.val C.out.isLt u wL wR
            } : WrapTerm F n d)
          else none).map (ncCoeff w ∘ WrapTerm.eval)).sum =
        (l.map fun k =>
          if k.val + C.deg u ≤ d then
            hwyCtxAux C C.out.val C.out.isLt u (w.take k.val) (w.drop (k.val + C.deg u)) *
              ncCoeff ((w.drop k.val).take (C.deg u)) (C.toNCCircuit.evalGate u)
          else 0).sum from this (List.finRange (d + 1))
    intro l
    induction l with
    | nil => simp
    | cons k t ih =>
        by_cases hfit : k.val + C.deg u ≤ d
        · simp only [List.filterMap_cons, hfit, ↓reduceDIte, ↓reduceIte,
            List.map_cons, List.sum_cons, Function.comp_apply]
          rw [WrapTerm.ncCoeff_eval _ hw, ih]
        · simp only [List.filterMap_cons, hfit, ↓reduceDIte, ↓reduceIte,
            List.map_cons, List.sum_cons, zero_add]
          exact ih
  · simp only [hbal, ↓reduceIte, List.map_nil, List.sum_nil, ncCoeff_zero]
    symm
    apply Finset.sum_eq_zero
    intro k _
    split_ifs
    · rw [hwyCtxAux_eq_zero_of_not_balanced hd C C.out hout u hbal, zero_mul]
    · rfl

/-- **HWY '11 Balanced Structure Decomposition Theorem (`hwy11_balanced_structure_decomp`):**
Every homogeneous non-commutative algebraic circuit `C : HomogNCCircuit F n d` of degree `d ≥ 2`
and size `s` decomposes `C.evalOut` as a sum of at most `s * (d + 1)` balanced two-sided wrapped
factors `WrapTerm F n d`, each having middle factor degree strictly in `(d / 3, 2 * d / 3]`. -/
theorem hwy11_balanced_structure_decomp {F : Type*} [CommSemiring F] {n d : Nat}
    (hd : 2 ≤ d) (C : HomogNCCircuit F n d) :
    ∃ terms : List (WrapTerm F n d),
      terms.length ≤ C.size * (d + 1) ∧
      (∀ T ∈ terms, IsBalancedWrapTerm T) ∧
      (terms.map WrapTerm.eval).sum = C.toNCCircuit.evalOut := by
  refine ⟨hwyBalancedTerms C, hwyBalancedTerms_length_le C, hwyBalancedTerms_all_balanced C, ?_⟩
  have hhom_lhs : IsHomogNCPoly d ((hwyBalancedTerms C).map WrapTerm.eval).sum := by
    intro w hw
    rw [ncCoeff_list_sum, List.map_map] at hw
    by_contra hne
    apply hw
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨T, _, rfl⟩
    by_contra hT
    exact hne (T.eval_isHomog w hT)
  have hhom_rhs : IsHomogNCPoly d C.toNCCircuit.evalOut := by
    have h := C.evalGate_isHomog C.out
    rwa [C.deg_out] at h
  apply eq_of_isHomog_of_ncCoeff_ofFn hhom_lhs hhom_rhs
  intro wf
  set w := List.ofFn wf
  have hw : w.length = d := by simp [w]
  have hout : hwyThresh d < C.deg C.out := by
    rw [C.deg_out]; unfold hwyThresh; omega
  unfold NCCircuit.evalOut
  rw [hwyCtxAux_decomp hd C C.out hout w (by rw [C.deg_out, hw])]
  simp only [C.deg_out]
  unfold hwyBalancedTerms
  have hflat : ∀ (l : List (Fin C.size)),
      ((l.flatMap (hwyTermsForGate C)).map WrapTerm.eval).sum =
        (l.map fun u => ((hwyTermsForGate C u).map WrapTerm.eval).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hflat, ncCoeff_list_sum, List.map_map, ← list_sum_map_finRange]
  congr 1
  apply List.map_congr_left
  intro u _
  exact ncCoeff_hwyTermsForGate hd C u hw

/-! ## Section 3: Non-Associative Circuits and Exponential Separation (HWY '10 *CCC '10*) -/

/-- Rooted full binary trees with leaves labeled by `α`, representing non-associative,
non-commutative monomials in the free magma algebra. -/
inductive BinTree (α : Type*) : Type _ where
  -- Leaf variable `a`.
  | leaf (a : α) : BinTree α
  -- Non-associative binary product `(l · r)`.
  | node (l r : BinTree α) : BinTree α
  deriving DecidableEq

/-- Inorder leaf word obtained by forgetting parenthesization of a `BinTree`. -/
def BinTree.leaves {α : Type*} : BinTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Degree (number of leaves) of a `BinTree`. -/
def BinTree.deg {α : Type*} : BinTree α → Nat
  | .leaf _ => 1
  | .node l r => l.deg + r.deg

/-- The length of `t.leaves` equals `t.deg`. -/
theorem BinTree.leaves_length {α : Type*} (t : BinTree α) : t.leaves.length = t.deg := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [BinTree.leaves, BinTree.deg, ihl, ihr]

/-- The free non-associative, non-commutative unital algebra `NAPoly F n` over `F` in `n`
variables: finitely supported functions from `Option (BinTree (Fin n))` (where `none` is the
multiplicative unit `1` and `some t` is the parenthesized tree monomial `t`) to `F`. -/
abbrev NAPoly (F : Type*) [Semiring F] (n : Nat) : Type _ :=
  Option (BinTree (Fin n)) →₀ F

/-- Single basis monomial `c · m` in `NAPoly F n`. -/
noncomputable def naMonomial {F : Type*} [Semiring F] {n : Nat}
    (m : Option (BinTree (Fin n))) (c : F) : NAPoly F n :=
  Finsupp.single m c

/-- Scalar constant `c · 1` in `NAPoly F n`. -/
noncomputable def naConst {F : Type*} [Semiring F] {n : Nat} (c : F) : NAPoly F n :=
  naMonomial none c

/-- Input variable `x_i` in `NAPoly F n`. -/
noncomputable def naVar (F : Type*) [Semiring F] {n : Nat} (i : Fin n) : NAPoly F n :=
  naMonomial (some (.leaf i)) 1

/-- Magma multiplication on `Option (BinTree α)` with `none` as two-sided identity and
`some l * some r = some (.node l r)`. -/
def optTreeMul {α : Type*} : Option (BinTree α) → Option (BinTree α) → Option (BinTree α)
  | none, y => y
  | x, none => x
  | some l, some r => some (.node l r)

/-- Non-associative polynomial multiplication on `NAPoly F n`, bilinearly extending `optTreeMul`. -/
noncomputable def naMul {F : Type*} [Semiring F] {n : Nat}
    (f g : NAPoly F n) : NAPoly F n :=
  f.sum fun m₁ c₁ => g.sum fun m₂ c₂ => Finsupp.single (optTreeMul m₁ m₂) (c₁ * c₂)

/-- Exact coefficient of a root-split node `some (.node l r)` in `naMul f g`. -/
theorem naMul_apply_node {F : Type*} [Semiring F] {n : Nat}
    (f g : NAPoly F n) (l r : BinTree (Fin n)) :
    naMul f g (some (.node l r)) =
      f none * g (some (.node l r)) +
        f (some (.node l r)) * g none +
        f (some l) * g (some r) := by
  classical
  unfold naMul
  rw [Finsupp.sum_apply]
  simp only [Finsupp.sum_apply, Finsupp.single_apply]
  have hinner : ∀ m₁ : Option (BinTree (Fin n)),
      (∑ m₂ ∈ g.support, if optTreeMul m₁ m₂ = some (.node l r) then f m₁ * g m₂ else 0) =
      match m₁ with
      | none => f none * g (some (.node l r))
      | some t =>
          (if t = .node l r then f (some (.node l r)) * g none else 0) +
          (if t = l then f (some l) * g (some r) else 0) := by
    intro m₁
    cases m₁ with
    | none =>
        have hsum : (∑ m₂ ∈ g.support,
            if m₂ = some (.node l r) then f none * g m₂ else 0) =
            f none * g (some (.node l r)) := by
          by_cases hmem : some (.node l r) ∈ g.support
          · rw [Finset.sum_eq_single (some (.node l r))]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hmem h
          · have h0 : g (some (.node l r)) = 0 := Finsupp.notMem_support_iff.mp hmem
            rw [h0, mul_zero]
            apply Finset.sum_eq_zero
            intro b hb
            have hne : b ≠ some (.node l r) := fun heq => hmem (heq ▸ hb)
            simp [hne]
        exact hsum
    | some t =>
        have hpart : ∀ m₂ : Option (BinTree (Fin n)),
            (if optTreeMul (some t) m₂ = some (.node l r) then f (some t) * g m₂ else 0) =
            (if m₂ = none then if t = .node l r then f (some (.node l r)) * g none else 0 else 0) +
            (if m₂ = some r then if t = l then f (some l) * g (some r) else 0 else 0) := by
          intro m₂
          cases m₂ with
          | none =>
              simp only [optTreeMul, ↓reduceIte]
              by_cases ht : t = .node l r
              · subst ht; simp
              · simp [ht]
          | some t₂ =>
              simp only [optTreeMul, Option.some.injEq, BinTree.node.injEq]
              by_cases hr : t₂ = r
              · subst hr
                by_cases hl : t = l
                · subst hl; simp
                · simp [hl]
              · simp [hr]
        simp_rw [hpart, Finset.sum_add_distrib]
        congr 1
        · by_cases hmem : (none : Option (BinTree (Fin n))) ∈ g.support
          · rw [Finset.sum_eq_single none]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hmem h
          · have h0 : g none = 0 := Finsupp.notMem_support_iff.mp hmem
            rw [h0, mul_zero]
            simp only [ite_self]
            apply Finset.sum_eq_zero
            intro b _
            simp
        · by_cases hmem : some r ∈ g.support
          · rw [Finset.sum_eq_single (some r)]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd hmem h
          · have h0 : g (some r) = 0 := Finsupp.notMem_support_iff.mp hmem
            rw [h0, mul_zero]
            simp only [ite_self]
            apply Finset.sum_eq_zero
            intro b _
            simp
  simp only [Finsupp.sum]
  rw [Finset.sum_congr rfl fun m₁ _ => hinner m₁]
  -- Evaluate outer sum over `f.support`
  have houter : ∀ m₁ : Option (BinTree (Fin n)),
      (match m₁ with
      | none => f none * g (some (.node l r))
      | some t =>
          (if t = .node l r then f (some (.node l r)) * g none else 0) +
          (if t = l then f (some l) * g (some r) else 0)) =
      (if m₁ = none then f none * g (some (.node l r)) else 0) +
      (if m₁ = some (.node l r) then f (some (.node l r)) * g none else 0) +
      (if m₁ = some l then f (some l) * g (some r) else 0) := by
    intro m₁
    cases m₁ with
    | none => simp
    | some t => simp
  simp_rw [houter, Finset.sum_add_distrib]
  have hpick : ∀ (m : Option (BinTree (Fin n))) (c : F),
      (f m = 0 → c = 0) →
      (∑ m₁ ∈ f.support, if m₁ = m then c else 0) = c := by
    intro m c hc
    by_cases hmem : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hmem h
    · have h0 : f m = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hc h0]
      apply Finset.sum_eq_zero
      intro b hb
      simp
  rw [hpick none _ (fun h => by rw [h, zero_mul]),
      hpick (some (.node l r)) _ (fun h => by rw [h, zero_mul]),
      hpick (some l) _ (fun h => by rw [h, zero_mul])]

/-- Associative flattening homomorphism `naToNC : NAPoly F n → NCPoly F n` mapping `none ↦ 1`
and `some t ↦ ncMonomial t.leaves 1`. -/
noncomputable def naToNC {F : Type*} [Semiring F] {n : Nat}
    (f : NAPoly F n) : NCPoly F n :=
  f.sum fun m c =>
    match m with
    | none => ncConst c
    | some t => ncMonomial t.leaves c

/-- `naToNC` preserves addition. -/
theorem naToNC_add {F : Type*} [Semiring F] {n : Nat} (f g : NAPoly F n) :
    naToNC (f + g) = naToNC f + naToNC g := by
  unfold naToNC
  apply Finsupp.sum_add_index'
  · intro m; cases m <;> apply ncCoeff_ext <;> intro w <;> simp
  · intro m c₁ c₂
    cases m <;> apply ncCoeff_ext <;> intro w <;> simp <;> split_ifs <;> simp

/-- `naToNC` on a single monomial `naMonomial m c`. -/
@[simp] theorem naToNC_naMonomial {F : Type*} [Semiring F] {n : Nat}
    (m : Option (BinTree (Fin n))) (c : F) :
    naToNC (naMonomial m c) =
      match m with
      | none => ncConst c
      | some t => ncMonomial t.leaves c := by
  unfold naToNC naMonomial
  rw [Finsupp.sum_single_index]
  cases m <;> apply ncCoeff_ext <;> intro w <;> simp

/-- `naToNC` distributes over finite sums. -/
theorem naToNC_finset_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (s : Finset ι) (g : ι → NAPoly F n) :
    naToNC (∑ i ∈ s, g i) = ∑ i ∈ s, naToNC (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold naToNC; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, naToNC_add, ih]

/-- `naToNC` is multiplicative: flattening `naMul f g` equals `naToNC f * naToNC g`. -/
theorem naToNC_naMul {F : Type*} [Semiring F] {n : Nat} (f g : NAPoly F n) :
    naToNC (naMul f g) = naToNC f * naToNC g := by
  classical
  unfold naMul
  rw [Finsupp.sum, naToNC_finset_sum]
  conv_rhs => unfold naToNC
  rw [Finsupp.sum, Finset.sum_mul]
  congr 1; funext m₁
  rw [Finsupp.sum, naToNC_finset_sum, Finsupp.sum, Finset.mul_sum]
  congr 1; funext m₂
  change naToNC (naMonomial (optTreeMul m₁ m₂) (f m₁ * g m₂)) = _
  rw [naToNC_naMonomial]
  cases m₁ <;> cases m₂ <;>
    simp [optTreeMul, ncConst, ncMonomial_mul_ncMonomial, BinTree.leaves]

/-- A DAG-structured non-associative, non-commutative algebraic circuit over `F` in `n`
variables (reusing the acyclic topological gate structure `NCGate`). -/
abbrev NACircuit (F : Type*) (n : Nat) : Type _ := NCCircuit F n

/-- Helper evaluating gate `k` of an `NACircuit` in `NAPoly F n`. -/
noncomputable def NACircuit.evalGateAux {F : Type*} [Semiring F] {n : Nat}
    (C : NACircuit F n) : (k : Nat) → (hk : k < C.size) → NAPoly F n
  | k, hk =>
      match C.gate ⟨k, hk⟩ with
      | .const c => naConst c
      | .var i => naVar F i
      | .add a b =>
          C.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
            C.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          naMul (C.evalGateAux a.val (Nat.lt_trans a.isLt hk))
            (C.evalGateAux b.val (Nat.lt_trans b.isLt hk))

/-- The non-associative polynomial computed at gate `v` of `C`. -/
noncomputable def NACircuit.evalGate {F : Type*} [Semiring F] {n : Nat}
    (C : NACircuit F n) (v : Fin C.size) : NAPoly F n :=
  C.evalGateAux v.val v.isLt

/-- The non-associative polynomial computed at the output gate of `C`. -/
noncomputable def NACircuit.evalOut {F : Type*} [Semiring F] {n : Nat}
    (C : NACircuit F n) : NAPoly F n :=
  C.evalGate C.out

/-- Root-split coefficient matrix of `f : NAPoly F n` indexed by tree families `L : α → BinTree`
and `R : β → BinTree`, with `(i, j)` entry `f (some (.node (L i) (R j)))`. -/
def naRootMat {F : Type*} [Semiring F] {n : Nat} {α β : Type*}
    (f : NAPoly F n) (L : α → BinTree (Fin n)) (R : β → BinTree (Fin n)) : Matrix α β F :=
  Matrix.of fun i j => f (some (.node (L i) (R j)))

/-- Recursive linear-combination weight `naMulWeightAux C v w` tracking the scalar contribution
of multiplication gate `w` to the root-split matrix of gate `v`. -/
noncomputable def naMulWeightAux {F : Type*} [Semiring F] {n : Nat}
    (C : NACircuit F n) : (k : Nat) → (hk : k < C.size) → Fin C.size → F
  | k, hk, w =>
      match C.gate ⟨k, hk⟩ with
      | .const _ => 0
      | .var _ => 0
      | .add a b =>
          naMulWeightAux C a.val (Nat.lt_trans a.isLt hk) w +
            naMulWeightAux C b.val (Nat.lt_trans b.isLt hk) w
      | .mul a b =>
          (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ none) *
              naMulWeightAux C b.val (Nat.lt_trans b.isLt hk) w +
            (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ none) *
              naMulWeightAux C a.val (Nat.lt_trans a.isLt hk) w +
            if w.val = k then 1 else 0

/-- Left factor vector associated with gate `w` (nonzero only at `mul` gates). -/
noncomputable def naGateLeftVal {F : Type*} [Semiring F] {n : Nat}
    (C : NACircuit F n) (w : Fin C.size) (t : BinTree (Fin n)) : F :=
  match C.gate w with
  | .mul a _ => C.evalGate ⟨a.val, Nat.lt_trans a.isLt w.isLt⟩ (some t)
  | _ => 0

/-- Right factor vector associated with gate `w` (nonzero only at `mul` gates). -/
noncomputable def naGateRightVal {F : Type*} [Semiring F] {n : Nat}
    (C : NACircuit F n) (w : Fin C.size) (t : BinTree (Fin n)) : F :=
  match C.gate w with
  | .mul _ b => C.evalGate ⟨b.val, Nat.lt_trans b.isLt w.isLt⟩ (some t)
  | _ => 0

/-- Exact rank-`C.size` bilinear factorization of `C.evalGate v (some (.node l r))`. -/
theorem naCircuit_node_decomp {F : Type*} [CommSemiring F] {n : Nat}
    (C : NACircuit F n) (v : Fin C.size) (l r : BinTree (Fin n)) :
    C.evalGate v (some (.node l r)) =
      ∑ w : Fin C.size, naMulWeightAux C v.val v.isLt w *
        naGateLeftVal C w l * naGateRightVal C w r := by
  rcases v with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
      unfold NACircuit.evalGate
      rw [NACircuit.evalGateAux]
      cases hgate : C.gate ⟨k, hk⟩ with
      | const c =>
          have h0 : naConst c (some (.node l r)) = (0 : F) := by
            simp [naConst, naMonomial]
          rw [h0]
          symm
          apply Finset.sum_eq_zero
          intro w _
          rw [naMulWeightAux]; simp [hgate]
      | var i =>
          have h0 : naVar F i (some (.node l r)) = (0 : F) := by
            simp [naVar, naMonomial]
          rw [h0]
          symm
          apply Finset.sum_eq_zero
          intro w _
          rw [naMulWeightAux]; simp [hgate]
      | add a b =>
          change C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ (some (.node l r)) +
            C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ (some (.node l r)) = _
          rw [ih a.val a.isLt (Nat.lt_trans a.isLt hk),
              ih b.val b.isLt (Nat.lt_trans b.isLt hk), ← Finset.sum_add_distrib]
          congr 1; funext w
          conv_rhs => rw [naMulWeightAux]
          simp only [hgate]; ring
      | mul a b =>
          change naMul (C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩)
            (C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩) (some (.node l r)) = _
          rw [naMul_apply_node, ih a.val a.isLt (Nat.lt_trans a.isLt hk),
              ih b.val b.isLt (Nat.lt_trans b.isLt hk)]
          rw [Finset.mul_sum, Finset.sum_mul]
          have hsingle :
              C.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ (some l) *
                C.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ (some r) =
              ∑ w : Fin C.size,
                (if w.val = k then (1 : F) else 0) *
                  naGateLeftVal C w l * naGateRightVal C w r := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp [naGateLeftVal, naGateRightVal, hgate]
            · intro w _ hw
              have hne : w.val ≠ k := fun h => hw (Fin.ext h)
              simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hsingle, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 1; funext w
          conv_rhs => rw [naMulWeightAux]
          simp only [hgate]; ring

/-- **Non-Associative Root-Split Rank Theorem (`naCircuit_rootMat_rank_le`):**
Over every field `F`, for any finite index types `α, β` and tree families `L, R`, the root-split
matrix `naRootMat C.evalOut L R` of any non-associative circuit `C : NACircuit F n` has rank at
most `C.size`. -/
theorem naCircuit_rootMat_rank_le {F : Type*} [Field F] {n : Nat}
    {α β : Type} [Fintype α] [Fintype β]
    (C : NACircuit F n) (L : α → BinTree (Fin n)) (R : β → BinTree (Fin n)) :
    (naRootMat C.evalOut L R).rank ≤ C.size := by
  let U : Matrix α (Fin C.size) F :=
    Matrix.of fun i w => naMulWeightAux C C.out.val C.out.isLt w * naGateLeftVal C w (L i)
  let V : Matrix (Fin C.size) β F :=
    Matrix.of fun w j => naGateRightVal C w (R j)
  have hfac : naRootMat C.evalOut L R = U * V := by
    ext i j
    simp only [naRootMat, Matrix.of_apply, Matrix.mul_apply, U, V]
    exact naCircuit_node_decomp C C.out (L i) (R j)
  rw [hfac]
  calc
    (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin C.size) := Matrix.rank_le_card_width U
    _ = C.size := Fintype.card_fin C.size

/-- Bit-to-variable map `false ↦ x_0`, `true ↦ x_1` in `Fin 3`. -/
def bitVar3 (b : Bool) : Fin 3 := if b then 1 else 0

/-- `bitVar3` is injective. -/
theorem bitVar3_injective : Function.Injective bitVar3 := by
  intro a b h
  cases a <;> cases b <;> simp [bitVar3] at h ⊢

/-- Left-side tree family `leftTree m b` encoding `b : Fin m → Bool` with leaf word
`List.ofFn (fun i => bitVar3 (b i)) ++ [2]`. -/
def leftTree : (m : Nat) → (Fin m → Bool) → BinTree (Fin 3)
  | 0, _ => .leaf 2
  | k + 1, b => .node (.leaf (bitVar3 (b 0))) (leftTree k (fun i => b i.succ))

/-- Leaf word of `leftTree m b`. -/
theorem leftTree_leaves (m : Nat) (b : Fin m → Bool) :
    (leftTree m b).leaves = List.ofFn (fun i => bitVar3 (b i)) ++ [2] := by
  induction m with
  | zero => simp [leftTree, BinTree.leaves]
  | succ k ih =>
      simp [leftTree, BinTree.leaves, List.ofFn_succ, ih]

/-- `leftTree m` is injective on `Fin m → Bool`. -/
theorem leftTree_injective (m : Nat) : Function.Injective (leftTree m) := by
  induction m with
  | zero =>
      intro a b _
      ext i; exact Fin.elim0 i
  | succ k ih =>
      intro a b h
      simp only [leftTree, BinTree.node.injEq, BinTree.leaf.injEq] at h
      have h0 : a 0 = b 0 := bitVar3_injective h.1
      have htail : (fun i : Fin k => a i.succ) = (fun i : Fin k => b i.succ) := ih h.2
      ext i
      refine Fin.cases h0 (fun j => congrFun htail j) i

/-- Right-side pure-`x_2` parenthesization tree family `shapeTree m b` of degree `m + 2`,
encoding `b : Fin m → Bool` solely in its binary tree shape while keeping leaf word
`List.replicate (m + 2) 2`. -/
def shapeTree : (m : Nat) → (Fin m → Bool) → BinTree (Fin 3)
  | 0, _ => .node (.leaf 2) (.leaf 2)
  | k + 1, b =>
      if b 0 then .node (shapeTree k (fun i => b i.succ)) (.leaf 2)
      else .node (.leaf 2) (shapeTree k (fun i => b i.succ))

/-- Every `shapeTree m b` is an internal `.node` (never a `.leaf`). -/
theorem shapeTree_ne_leaf (m : Nat) (b : Fin m → Bool) (a : Fin 3) :
    shapeTree m b ≠ .leaf a := by
  cases m with
  | zero => simp [shapeTree]
  | succ k => unfold shapeTree; split_ifs <;> simp

/-- Leaf word of `shapeTree m b` is identically `List.replicate (m + 2) 2`. -/
theorem shapeTree_leaves (m : Nat) (b : Fin m → Bool) :
    (shapeTree m b).leaves = List.replicate (m + 2) (2 : Fin 3) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      unfold shapeTree
      split_ifs
      · simp [BinTree.leaves, ih, List.replicate_succ']
      · simp [BinTree.leaves, ih, List.replicate_succ]

/-- `shapeTree m` is injective on `Fin m → Bool`. -/
theorem shapeTree_injective (m : Nat) : Function.Injective (shapeTree m) := by
  induction m with
  | zero =>
      intro a b _
      ext i; exact Fin.elim0 i
  | succ k ih =>
      intro a b h
      unfold shapeTree at h
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb] at h
      · have htail : (fun i : Fin k => a i.succ) = (fun i : Fin k => b i.succ) := ih h
        ext i; refine Fin.cases (by rw [ha, hb]) (fun j => congrFun htail j) i
      · exact absurd h.1.symm (shapeTree_ne_leaf k _ 2)
      · exact absurd h.1 (shapeTree_ne_leaf k _ 2)
      · have htail : (fun i : Fin k => a i.succ) = (fun i : Fin k => b i.succ) := ih h
        ext i; refine Fin.cases (by rw [ha, hb]) (fun j => congrFun htail j) i

/-- Explicit 3-variable non-associative polynomial `naSepPoly F m` of degree `2 * m + 3`
achieving full `2 ^ m` root-split rank while flattening to `(x_0 + x_1)^m * x_2^{m+3}`. -/
noncomputable def naSepPoly (F : Type*) [Semiring F] (m : Nat) : NAPoly F 3 :=
  ∑ b : Fin m → Bool, naMonomial (some (.node (leftTree m b) (shapeTree m b))) 1

/-- The root-split matrix of `naSepPoly F m` indexed by `(leftTree m, shapeTree m)` is the
exact `2^m × 2^m` identity matrix. -/
theorem naRootMat_naSepPoly_eq_one (F : Type*) [Semiring F] (m : Nat) :
    naRootMat (naSepPoly F m) (leftTree m) (shapeTree m) = 1 := by
  ext b₁ b₂
  simp only [naRootMat, Matrix.of_apply, Matrix.one_apply, naSepPoly, Finsupp.finsetSum_apply,
    naMonomial, Finsupp.single_apply]
  by_cases h : b₁ = b₂
  · subst h
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b _ hb
      have hne : some (BinTree.node (leftTree m b) (shapeTree m b)) ≠
          some (BinTree.node (leftTree m b₁) (shapeTree m b₁)) := by
        intro heq
        simp only [Option.some.injEq, BinTree.node.injEq] at heq
        exact hb (leftTree_injective m heq.1)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    have hne : some (BinTree.node (leftTree m b) (shapeTree m b)) ≠
        some (BinTree.node (leftTree m b₁) (shapeTree m b₂)) := by
      intro heq
      simp only [Option.some.injEq, BinTree.node.injEq] at heq
      exact h ((leftTree_injective m heq.1).symm.trans (shapeTree_injective m heq.2))
    simp [hne]

/-- Helper: `(1 : NCPoly F n) = ncMonomial [] 1`. -/
private theorem ncOne_eq_ncMonomial_nil (F : Type*) [Semiring F] (n : Nat) :
    (1 : NCPoly F n) = ncMonomial [] 1 := by
  rfl

/-- Helper: `(ncVar F 0 + ncVar F 1) ^ m` expands as the sum of all length-`m` `{0, 1}` words. -/
private theorem ncVar01_pow_eq_sum (F : Type*) [Semiring F] (m : Nat) :
    (ncVar F 0 + ncVar F 1 : NCPoly F 3) ^ m =
      ∑ b : Fin m → Bool, ncMonomial (List.ofFn fun i => bitVar3 (b i)) 1 := by
  induction m with
  | zero =>
      rw [pow_zero]
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
      exact ncOne_eq_ncMonomial_nil F 3
  | succ k ih =>
      rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
      let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨a, f⟩ => by ext <;> simp
          right_inv := fun f => by ext i; refine Fin.cases (by simp) (fun j => by simp) i }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [add_comm]
      congr 1
      · congr 1; funext f
        simp [e, bitVar3, ncVar, ncMonomial_mul_ncMonomial, List.ofFn_succ]
      · congr 1; funext f
        simp [e, bitVar3, ncVar, ncMonomial_mul_ncMonomial, List.ofFn_succ]

/-- Helper: `(ncVar F 2) ^ k = ncMonomial (List.replicate k 2) 1`. -/
private theorem ncVar2_pow_eq_replicate (F : Type*) [Semiring F] (k : Nat) :
    (ncVar F 2 : NCPoly F 3) ^ k = ncMonomial (List.replicate k (2 : Fin 3)) 1 := by
  induction k with
  | zero =>
      rw [pow_zero]
      exact ncOne_eq_ncMonomial_nil F 3
  | succ k ih =>
      rw [pow_succ', ih, ncVar, ncMonomial_mul_ncMonomial, one_mul, List.replicate_succ]
      rfl

/-- Associative flattening identity: `naToNC (naSepPoly F m) = (x_0 + x_1)^m * x_2^{m+3}`. -/
theorem naToNC_naSepPoly (F : Type*) [Semiring F] (m : Nat) :
    naToNC (naSepPoly F m) =
      (ncVar F 0 + ncVar F 1 : NCPoly F 3) ^ m * (ncVar F 2 : NCPoly F 3) ^ (m + 3) := by
  rw [naSepPoly, naToNC_finset_sum, ncVar01_pow_eq_sum, ncVar2_pow_eq_replicate, Finset.sum_mul]
  congr 1; funext b
  rw [naToNC_naMonomial]
  dsimp only [BinTree.leaves]
  rw [leftTree_leaves, shapeTree_leaves, ncMonomial_mul_ncMonomial, one_mul]
  congr 1
  rw [List.append_assoc]
  congr 1

/-- Explicit linear-size (`2 * m + 8` gates) associative `NCCircuit F 3` computing
`(x_0 + x_1)^m * x_2^{m+3}`. -/
def assocSepCircuit (F : Type*) [Semiring F] (m : Nat) : NCCircuit F 3 where
  size := 2 * m + 8
  gate := fun ⟨k, hk⟩ =>
    if h0 : k = 0 then .var 0
    else if h1 : k = 1 then .var 1
    else if h2 : k = 2 then .add ⟨0, by dsimp only; omega⟩ ⟨1, by dsimp only; omega⟩
    else if h3 : k = 3 then .var 2
    else if h4 : k = 4 then .const 1
    else if hm : k ≤ 4 + m then .mul ⟨k - 1, by dsimp only; omega⟩ ⟨2, by dsimp only; omega⟩
    else .mul ⟨k - 1, by dsimp only; omega⟩ ⟨3, by dsimp only; omega⟩
  out := ⟨2 * m + 7, by omega⟩

/-- Correctness of `assocSepCircuit`: it computes `(x_0 + x_1)^m * x_2^{m+3}`. -/
theorem assocSepCircuit_evalOut (F : Type*) [Semiring F] (m : Nat) :
    (assocSepCircuit F m).evalOut =
      (ncVar F 0 + ncVar F 1 : NCPoly F 3) ^ m * (ncVar F 2 : NCPoly F 3) ^ (m + 3) := by
  have hg0 : (assocSepCircuit F m).evalGate ⟨0, by simp [assocSepCircuit]⟩ = ncVar F 0 :=
    (assocSepCircuit F m).evalGate_var _ _ (by simp [assocSepCircuit])
  have hg1 : (assocSepCircuit F m).evalGate ⟨1, by simp [assocSepCircuit]⟩ = ncVar F 1 :=
    (assocSepCircuit F m).evalGate_var _ _ (by simp [assocSepCircuit])
  have hg2 : (assocSepCircuit F m).evalGate ⟨2, by simp [assocSepCircuit]⟩ =
      ncVar F 0 + ncVar F 1 := by
    rw [(assocSepCircuit F m).evalGate_add _ ⟨0, by dsimp only; omega⟩ ⟨1, by dsimp only; omega⟩
      (by simp [assocSepCircuit]), hg0, hg1]
  have hg3 : (assocSepCircuit F m).evalGate ⟨3, by simp [assocSepCircuit]⟩ = ncVar F 2 :=
    (assocSepCircuit F m).evalGate_var _ _ (by simp [assocSepCircuit])
  have hg4 : (assocSepCircuit F m).evalGate ⟨4, by simp [assocSepCircuit]⟩ = 1 := by
    rw [(assocSepCircuit F m).evalGate_const _ 1 (by simp [assocSepCircuit])]
    exact (ncOne_eq_ncMonomial_nil F 3).symm
  have hp1 : ∀ j (hj : j ≤ m),
      (assocSepCircuit F m).evalGate ⟨4 + j, by simp [assocSepCircuit]; omega⟩ =
        (ncVar F 0 + ncVar F 1 : NCPoly F 3) ^ j := by
    intro j
    induction j with
    | zero => intro _; simpa using hg4
    | succ k ih =>
        intro hk
        have hgate : (assocSepCircuit F m).gate ⟨4 + (k + 1), by simp [assocSepCircuit]; omega⟩ =
            .mul ⟨4 + k, by dsimp only; omega⟩ ⟨2, by dsimp only; omega⟩ := by
          unfold assocSepCircuit; dsimp only
          have h1 : 4 + (k + 1) ≠ 1 := by omega
          have h2 : 4 + (k + 1) ≠ 2 := by omega
          have h3 : 4 + (k + 1) ≠ 3 := by omega
          have h5 : 4 + (k + 1) ≤ 4 + m := by omega
          simp [h1, h2, h3, h5]
        rw [(assocSepCircuit F m).evalGate_mul _ _ _ hgate, ih (by omega), hg2, pow_succ]
  have hp2 : ∀ j (hj : j ≤ m + 3),
      (assocSepCircuit F m).evalGate ⟨4 + m + j, by simp [assocSepCircuit]; omega⟩ =
        (ncVar F 0 + ncVar F 1 : NCPoly F 3) ^ m * (ncVar F 2 : NCPoly F 3) ^ j := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa [mul_one] using hp1 m (le_refl m)
    | succ k ih =>
        intro hk
        have hgate : (assocSepCircuit F m).gate
            ⟨4 + m + (k + 1), by simp [assocSepCircuit]; omega⟩ =
            .mul ⟨4 + m + k, by dsimp only; omega⟩ ⟨3, by dsimp only; omega⟩ := by
          unfold assocSepCircuit; dsimp only
          have h1 : 4 + m + (k + 1) ≠ 1 := by omega
          have h2 : 4 + m + (k + 1) ≠ 2 := by omega
          have h3 : 4 + m + (k + 1) ≠ 3 := by omega
          have h4 : 4 + m + (k + 1) ≠ 4 := by omega
          have h5 : ¬ (4 + m + (k + 1) ≤ 4 + m) := by omega
          simp [h1, h2, h3, h4, h5]
        rw [(assocSepCircuit F m).evalGate_mul _ _ _ hgate, ih (by omega), hg3, pow_succ, mul_assoc]
  have hfin := hp2 (m + 3) (le_refl _)
  have hout : (assocSepCircuit F m).out =
      ⟨4 + m + (m + 3), by simp [assocSepCircuit]; omega⟩ :=
    Fin.ext (by dsimp [assocSepCircuit]; omega)
  unfold NCCircuit.evalOut
  rw [hout, hfin]

/-- **HWY '10 Exponential Non-Associative vs. Associative Separation
(`hwy10_nonassoc_vs_assoc_exp_separation`):**
Over **every** field `F` (including characteristic `2`) and every `m : Nat`:
1. Every non-associative circuit `C : NACircuit F 3` computing `naSepPoly F m` requires
   exponential size `2 ^ m ≤ C.size`.
2. Its associative flattening `naToNC (naSepPoly F m)` is nonzero and computed by an associative
   `NCCircuit F 3` of linear size `2 * m + 8`. -/
theorem hwy10_nonassoc_vs_assoc_exp_separation (F : Type*) [Field F] (m : Nat) :
    (∀ C : NACircuit F 3, C.evalOut = naSepPoly F m → 2 ^ m ≤ C.size) ∧
    (∃ C : NCCircuit F 3,
      C.evalOut = naToNC (naSepPoly F m) ∧
      C.size = 2 * m + 8 ∧
      C.evalOut ≠ 0) := by
  constructor
  · intro C hC
    have hrank := naCircuit_rootMat_rank_le C (leftTree m) (shapeTree m)
    rw [hC, naRootMat_naSepPoly_eq_one, Matrix.rank_one] at hrank
    simpa [Fintype.card_pi, Fintype.card_bool] using hrank
  · refine ⟨assocSepCircuit F m, ?_, rfl, ?_⟩
    · rw [assocSepCircuit_evalOut, naToNC_naSepPoly]
    · rw [assocSepCircuit_evalOut, ← naToNC_naSepPoly]
      intro hzero
      have hcoef := congrArg (ncCoeff (List.replicate m (0 : Fin 3) ++ List.replicate (m + 3) 2)) hzero
      rw [ncCoeff_zero, naToNC_naSepPoly, ncVar01_pow_eq_sum, ncVar2_pow_eq_replicate,
        Finset.sum_mul, ncCoeff_sum] at hcoef
      have hval :
          (∑ b : Fin m → Bool,
            ncCoeff (List.replicate m (0 : Fin 3) ++ List.replicate (m + 3) 2)
              (ncMonomial (List.ofFn fun i => bitVar3 (b i)) (1 : F) *
                ncMonomial (List.replicate (m + 3) 2) 1)) = 1 := by
        rw [Finset.sum_eq_single (fun _ => false)]
        · rw [ncMonomial_mul_ncMonomial, one_mul, ncCoeff_ncMonomial]
          have hrep : (List.ofFn fun _ : Fin m => bitVar3 false) = List.replicate m (0 : Fin 3) := by
            apply List.ext_getElem <;> simp [bitVar3]
          simp [hrep]
        · intro b _ hb
          rw [ncMonomial_mul_ncMonomial, one_mul, ncCoeff_ncMonomial]
          have hne : (List.ofFn fun i => bitVar3 (b i)) ++ List.replicate (m + 3) 2 ≠
              List.replicate m (0 : Fin 3) ++ List.replicate (m + 3) 2 := by
            intro heq
            have hpre := List.append_inj_left heq (by simp)
            apply hb
            ext i
            have hget := congrArg (fun l => l[i.val]?) hpre
            simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, List.getElem?_replicate,
              ↓reduceIte, Option.some.injEq] at hget
            exact bitVar3_injective hget
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hval] at hcoef
      exact one_ne_zero hcoef

/-- Left-comb parenthesization accumulator preserving exact inorder leaf sequence `acc.leaves ++ t`,
used to lift associative monomials canonically into the relationless magma algebra
(`HWY '10` *CCC '10*). -/
def leftCombAux {α : Type*} (acc : BinTree α) : List α → BinTree α
  | [] => acc
  | b :: t => leftCombAux (.node acc (.leaf b)) t

/-- Inorder leaf word of `leftCombAux acc t` equals `acc.leaves ++ t`. -/
theorem leftCombAux_leaves {α : Type*} (acc : BinTree α) (t : List α) :
    (leftCombAux acc t).leaves = acc.leaves ++ t := by
  induction t generalizing acc with
  | nil => simp [leftCombAux]
  | cons b t ih =>
      simp [leftCombAux, ih, BinTree.leaves, List.append_assoc]

/-- Canonical relationless lift `ncToNALeft` mapping every `NCPoly F n` to `NAPoly F n` by
left-parenthesizing each nonempty word, witnessing surjectivity of `naToNC` (`HWY '10`
relationless completeness projection). -/
noncomputable def ncToNALeft {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) : NAPoly F n :=
  ∑ m ∈ f.coeff.support,
    match FreeMonoid.toList m with
    | [] => naConst (f.coeff m)
    | a :: t => naMonomial (some (leftCombAux (.leaf a) t)) (f.coeff m)

/-- **Relationless Surjectivity (`naToNC_ncToNALeft`):**
Flattening `ncToNALeft f` recovers `f` identically for every `f : NCPoly F n`, so every
associative non-commutative polynomial (in particular `ncPerm` and `ncDet`) lifts into the
relationless non-associative algebra `NAPoly F n`. -/
theorem naToNC_ncToNALeft {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    naToNC (ncToNALeft f) = f := by
  classical
  unfold ncToNALeft
  rw [naToNC_finset_sum]
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_sum]
  have hterm : ∀ m : FreeMonoid (Fin n),
      ncCoeff w (naToNC (match FreeMonoid.toList m with
        | [] => naConst (f.coeff m)
        | a :: t => naMonomial (some (leftCombAux (.leaf a) t)) (f.coeff m))) =
      if FreeMonoid.toList m = w then f.coeff m else 0 := by
    intro m
    cases h : FreeMonoid.toList m with
    | nil =>
        rw [naConst, naToNC_naMonomial, ncCoeff_ncConst]
        by_cases hw : w = [] <;> simp [hw, eq_comm]
    | cons a t =>
        rw [naToNC_naMonomial]
        dsimp only
        rw [leftCombAux_leaves, BinTree.leaves, List.singleton_append, ncCoeff_ncMonomial]
  simp_rw [hterm]
  by_cases hmem : FreeMonoid.ofList w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
    · simp [ncCoeff]
    · intro m _ hm
      have hne : FreeMonoid.toList m ≠ w := by
        intro heq; apply hm
        rw [← heq]; rfl
      simp [hne]
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (FreeMonoid.ofList w) = 0 := by
      have := Finsupp.notMem_support_iff.mp hmem
      exact this
    have hcoeff0 : ncCoeff w f = 0 := h0
    rw [hcoeff0]
    apply Finset.sum_eq_zero
    intro m hm
    have hne : FreeMonoid.toList m ≠ w := by
      intro heq
      apply hmem
      have : m = FreeMonoid.ofList w := by rw [← heq]; rfl
      exact this ▸ hm
    simp [hne]

end PNP.HWYNCStructureAndTensorDecompCore
