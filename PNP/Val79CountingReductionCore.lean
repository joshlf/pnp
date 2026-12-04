/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.ValiantPermanentSelfReduce
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valiant (1979b) Counting Reductions, Vandermonde Interpolation, & Core `#P` Problems

This module establishes the counting-complexity framework, exact Vandermonde polynomial
interpolation theorems, and concrete combinatorial counting problems required for Leslie G.
Valiant's (*SIAM J. Comput.* 8(3):410–421, 1979, `doi:10.1137/0208032`) `#P`-completeness
reductions for easy-decision problems:

1. **Counting Problems, Parsimonious Reductions, & Counting Turing Reductions (`Section 1`):**
   - `CountProblem α := α → ℕ`, exact polynomial-size parsimonious reductions
     (`ParsimoniousRed`) with reflexivity and transitivity, and black-box polynomial-query
     counting Turing reductions (`CountTuringRed`) with explicit local oracle extensionality
     (`local_eval`), polynomial query-count and query-size bounds, preorder laws
     (`countTuringRed_refl`, `countTuringRed_trans`), and `parsimoniousRed_to_countTuringRed`.

2. **Exact Polynomial & Vandermonde Interpolation (`Section 2`):**
   - Field-theoretic degree-`≤ d` polynomial uniqueness (`vandermonde_interp_unique`) and
     nonsingular `Matrix.vandermonde` linear-system recovery (`vandermonde_matrix_coeff_unique`).
   - A 100% computable rational Lagrange/Vandermonde solver (`solveInterpCoeffRat`,
     `recoverNatCoeffRat`) over `ℚ` verified equal to the unique underlying polynomial
     coefficients (`solveInterpCoeffRat_eq`, `recoverNatCoeffRat_eq`), enabling constructive
     oracle evaluators without `noncomputable` bottlenecks or `native_decide`.

3. **Concrete Counting Problems & Structural Identities (`Section 3`):**
   - `#3SAT` (`probThreeSAT`, wrapping `ThreeCNF.satCount3`), `#SAT` (`probSAT`),
     `#2SAT` (`TwoCNF`, `probTwoSAT`), and `#MONOTONE-2SAT` (`Mon2SATFormula`, `probMon2SAT`,
     with `mon2SAT_always_satisfiable`).
   - `#VERTEX-COVER` and `#INDEPENDENT-SET` (`probVertexCover`, `probIndSet`) on
     `SimpleGraphSpec`, with exact complement bijection `countVertexCover_eq_countIndSet`, plus
     bipartite vertex cover (`BipGraph`, `probBipVertexCover`).
   - `#01-PERMANENT` (`Matrix01`, `perm01`, `probPerm01`) proved equal to the integer permanent
     `permMat` (`perm01_eq_permMat`) and `#BIPARTITE-PERFECT-MATCHINGS`, together with general
     `#ALL-MATCHINGS` (`probAllMatchings`, `countMatchings`, `countMatchingsK`) and
     `#PERFECT-MATCHINGS` (`probPerfMatch`).
   - `#ST-CONNECTEDNESS` (`STGraphInst`, `countSTConn`, `probSTConn`): exact spanning-subgraph
     `s-t` reachability counts (`stReliability_denom_cleared`) proved equivalent via computable
     `n`-step BFS (`bfsReach_iff_reflTransGen`) to `Relation.ReflTransGen` and graph `s-t`
     edge cutsets (`not_graphReach_iff_exists_cut`).

## References

- Leslie G. Valiant (1979), *"The Complexity of Enumeration and Reliability Problems"*,
  *SIAM J. Comput.* 8(3):410–421 (`doi:10.1137/0208032`).
- J. Scott Provan and Michael O. Ball (1983), *"The Complexity of Counting Cuts and of Computing
  the Probability that a Graph is Connected"*, *SIAM J. Comput.* 12(4):777–788.
-/

set_option autoImplicit false

namespace PNP.Val79CountingReductionCore

open scoped BigOperators
open PNP.FiniteSearch (Formula Assignment)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore
  (IsIndSet IsVertexCover allIndSets vertexCover_iff_indSet_complement)
open PNP.ValiantPermanentSelfReduce
  (Lit3 Clause3 ThreeCNF evalLit3 evalClause3 evalThreeCNF satCount3
   mem_and_nodup_allAssignments formulaTo3CNF formulaTo3CNF_satCount
   formula3CNFVars permMat permMat_eq_sum_perm)

/-! ## Section 1: Counting Problems, Parsimonious Reductions, & Counting Turing Reductions -/

/-- A combinatorial counting problem assigning a natural-number count to each instance of type `α`. -/
abbrev CountProblem (α : Type) := α → ℕ

/-- Polynomial-size parsimonious reduction `f ≤_pars^p g`: a computable map preserving exact
counts with polynomially bounded instance size. -/
structure ParsimoniousRed {α β : Type} (sizeA : α → ℕ) (sizeB : β → ℕ)
    (f : CountProblem α) (g : CountProblem β) : Type where
  -- Instance translation map.
  map : α → β
  -- Exact count preservation.
  count_eq : ∀ x : α, f x = g (map x)
  -- Polynomial size constant multiplier.
  c : ℕ
  -- Polynomial size degree bound.
  k : ℕ
  -- Output instance size bound `sizeB (map x) ≤ c * (sizeA x + 2) ^ k`.
  size_le : ∀ x : α, sizeB (map x) ≤ c * (sizeA x + 2) ^ k

/-- Reflexivity of polynomial-size parsimonious reductions. -/
def parsimoniousRed_refl {α : Type} (size : α → ℕ) (f : CountProblem α) :
    ParsimoniousRed size size f f where
  map := id
  count_eq _ := rfl
  c := 1
  k := 1
  size_le x := by simp only [id_eq, one_mul, pow_one]; exact Nat.le_add_right _ 2

/-- Transitivity of polynomial-size parsimonious reductions. -/
def parsimoniousRed_trans {α β γ : Type}
    {sizeA : α → ℕ} {sizeB : β → ℕ} {sizeC : γ → ℕ}
    {f : CountProblem α} {g : CountProblem β} {h : CountProblem γ}
    (R : ParsimoniousRed sizeA sizeB f g) (S : ParsimoniousRed sizeB sizeC g h) :
    ParsimoniousRed sizeA sizeC f h where
  map x := S.map (R.map x)
  count_eq x := (R.count_eq x).trans (S.count_eq (R.map x))
  c := S.c * (R.c + 2) ^ S.k
  k := R.k * S.k
  size_le x := by
    have h1 : sizeB (R.map x) + 2 ≤ (R.c + 2) * (sizeA x + 2) ^ R.k := by
      have hpos : 1 ≤ (sizeA x + 2) ^ R.k := Nat.one_le_pow _ _ (by omega)
      have hsr := R.size_le x
      calc sizeB (R.map x) + 2
          ≤ R.c * (sizeA x + 2) ^ R.k + 2 := Nat.add_le_add_right hsr 2
        _ ≤ R.c * (sizeA x + 2) ^ R.k + 2 * (sizeA x + 2) ^ R.k :=
            Nat.add_le_add_left (by omega) _
        _ = (R.c + 2) * (sizeA x + 2) ^ R.k := by ring
    have hpow : (sizeB (R.map x) + 2) ^ S.k ≤
        (R.c + 2) ^ S.k * (sizeA x + 2) ^ (R.k * S.k) := by
      calc (sizeB (R.map x) + 2) ^ S.k
          ≤ ((R.c + 2) * (sizeA x + 2) ^ R.k) ^ S.k := Nat.pow_le_pow_left h1 S.k
        _ = (R.c + 2) ^ S.k * ((sizeA x + 2) ^ R.k) ^ S.k := Nat.mul_pow _ _ _
        _ = (R.c + 2) ^ S.k * (sizeA x + 2) ^ (R.k * S.k) := by rw [← Nat.pow_mul]
    calc sizeC (S.map (R.map x))
        ≤ S.c * (sizeB (R.map x) + 2) ^ S.k := S.size_le (R.map x)
      _ ≤ S.c * ((R.c + 2) ^ S.k * (sizeA x + 2) ^ (R.k * S.k)) :=
          Nat.mul_le_mul_left S.c hpow
      _ = (S.c * (R.c + 2) ^ S.k) * (sizeA x + 2) ^ (R.k * S.k) := by ring

/-- Polynomial-query black-box counting Turing reduction `f ≤_T^p g`: computes `f x` via a
constructive evaluator `eval` making at most polynomially many queries `queries x` of polynomially
bounded size, depending only on the oracle values on `queries x`. -/
structure CountTuringRed {α β : Type} (sizeA : α → ℕ) (sizeB : β → ℕ)
    (f : CountProblem α) (g : CountProblem β) : Type where
  -- Explicit list of oracle queries generated from input `x`.
  queries : α → List β
  -- Constructive oracle-assisted solver computing `f x`.
  eval : α → (β → ℕ) → ℕ
  -- Oracle access is strictly confined to `queries x`.
  local_eval : ∀ (x : α) (o₁ o₂ : β → ℕ),
    (∀ q ∈ queries x, o₁ q = o₂ q) → eval x o₁ = eval x o₂
  -- Exact correctness when supplied with the true `g` oracle.
  correct : ∀ x : α, eval x g = f x
  -- Query-count constant multiplier.
  qC : ℕ
  -- Query-count polynomial degree.
  qK : ℕ
  -- Query count bound `(queries x).length ≤ qC * (sizeA x + 2) ^ qK`.
  queries_len_le : ∀ x : α, (queries x).length ≤ qC * (sizeA x + 2) ^ qK
  -- Query-size constant multiplier.
  sC : ℕ
  -- Query-size polynomial degree.
  sK : ℕ
  -- Every queried instance has polynomially bounded size.
  query_size_le : ∀ (x : α) (q : β), q ∈ queries x → sizeB q ≤ sC * (sizeA x + 2) ^ sK

/-- Every polynomial-size parsimonious reduction induces a 1-query counting Turing reduction. -/
def parsimoniousRed_to_countTuringRed {α β : Type}
    {sizeA : α → ℕ} {sizeB : β → ℕ}
    {f : CountProblem α} {g : CountProblem β}
    (R : ParsimoniousRed sizeA sizeB f g) : CountTuringRed sizeA sizeB f g where
  queries x := [R.map x]
  eval x o := o (R.map x)
  local_eval x _ _ h := h (R.map x) List.mem_cons_self
  correct x := (R.count_eq x).symm
  qC := 1
  qK := 0
  queries_len_le x := by simp
  sC := R.c
  sK := R.k
  query_size_le x q hq := by
    rw [List.mem_singleton] at hq
    subst hq
    exact R.size_le x

/-- Reflexivity of counting Turing reductions. -/
def countTuringRed_refl {α : Type} (size : α → ℕ) (f : CountProblem α) :
    CountTuringRed size size f f :=
  parsimoniousRed_to_countTuringRed (parsimoniousRed_refl size f)

private theorem flatMap_length_le_mul {α β : Type} (f : α → List β) (M : ℕ) :
    ∀ (xs : List α), (∀ a ∈ xs, (f a).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M
  | [], _ => by simp
  | x :: xs, h => by
      have hx : (f x).length ≤ M := h x List.mem_cons_self
      have hxs := flatMap_length_le_mul f M xs fun a ha => h a (List.mem_cons_of_mem x ha)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega

/-- Transitivity of polynomial-query counting Turing reductions (`≤_T^p`). -/
def countTuringRed_trans {α β γ : Type}
    {sizeA : α → ℕ} {sizeB : β → ℕ} {sizeC : γ → ℕ}
    {f : CountProblem α} {g : CountProblem β} {h : CountProblem γ}
    (R : CountTuringRed sizeA sizeB f g) (S : CountTuringRed sizeB sizeC g h) :
    CountTuringRed sizeA sizeC f h where
  queries x := (R.queries x).flatMap S.queries
  eval x o := R.eval x (fun q => S.eval q o)
  local_eval x o₁ o₂ ho := by
    refine R.local_eval x _ _ fun q hq => S.local_eval q o₁ o₂ fun r hr => ?_
    exact ho r (List.mem_flatMap.mpr ⟨q, hq, hr⟩)
  correct x := by
    have hsub : (fun q => S.eval q h) = g := funext S.correct
    rw [hsub]
    exact R.correct x
  qC := R.qC * S.qC * (R.sC + 2) ^ S.qK
  qK := R.qK + R.sK * S.qK
  queries_len_le x := by
    let X := sizeA x + 2
    have hX : 1 ≤ X := by dsimp [X]; omega
    let M := S.qC * (R.sC + 2) ^ S.qK * X ^ (R.sK * S.qK)
    have hflat := flatMap_length_le_mul S.queries M (R.queries x) fun q hq => by
      have hsq : sizeB q + 2 ≤ (R.sC + 2) * X ^ R.sK := by
        have hpos : 1 ≤ X ^ R.sK := Nat.one_le_pow _ _ hX
        have hs := R.query_size_le x q hq
        calc sizeB q + 2
            ≤ R.sC * X ^ R.sK + 2 := Nat.add_le_add_right hs 2
          _ ≤ R.sC * X ^ R.sK + 2 * X ^ R.sK := Nat.add_le_add_left (by omega) _
          _ = (R.sC + 2) * X ^ R.sK := by ring
      have hpow : (sizeB q + 2) ^ S.qK ≤ (R.sC + 2) ^ S.qK * X ^ (R.sK * S.qK) := by
        calc (sizeB q + 2) ^ S.qK
            ≤ ((R.sC + 2) * X ^ R.sK) ^ S.qK := Nat.pow_le_pow_left hsq S.qK
          _ = (R.sC + 2) ^ S.qK * (X ^ R.sK) ^ S.qK := Nat.mul_pow _ _ _
          _ = (R.sC + 2) ^ S.qK * X ^ (R.sK * S.qK) := by rw [← Nat.pow_mul]
      calc (S.queries q).length
          ≤ S.qC * (sizeB q + 2) ^ S.qK := S.queries_len_le q
        _ ≤ S.qC * ((R.sC + 2) ^ S.qK * X ^ (R.sK * S.qK)) := Nat.mul_le_mul_left _ hpow
        _ = M := by dsimp [M]; ring
    calc ((R.queries x).flatMap S.queries).length
        ≤ (R.queries x).length * M := hflat
      _ ≤ (R.qC * X ^ R.qK) * M := Nat.mul_le_mul_right M (R.queries_len_le x)
      _ = (R.qC * S.qC * (R.sC + 2) ^ S.qK) * X ^ (R.qK + R.sK * S.qK) := by
          dsimp [M]; rw [Nat.pow_add]; ring
  sC := S.sC * (R.sC + 2) ^ S.sK
  sK := R.sK * S.sK
  query_size_le x r hr := by
    obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
    let X := sizeA x + 2
    have hX : 1 ≤ X := by dsimp [X]; omega
    have hsq : sizeB q + 2 ≤ (R.sC + 2) * X ^ R.sK := by
      have hpos : 1 ≤ X ^ R.sK := Nat.one_le_pow _ _ hX
      have hs := R.query_size_le x q hq
      calc sizeB q + 2
          ≤ R.sC * X ^ R.sK + 2 := Nat.add_le_add_right hs 2
        _ ≤ R.sC * X ^ R.sK + 2 * X ^ R.sK := Nat.add_le_add_left (by omega) _
        _ = (R.sC + 2) * X ^ R.sK := by ring
    have hpow : (sizeB q + 2) ^ S.sK ≤ (R.sC + 2) ^ S.sK * X ^ (R.sK * S.sK) := by
      calc (sizeB q + 2) ^ S.sK
          ≤ ((R.sC + 2) * X ^ R.sK) ^ S.sK := Nat.pow_le_pow_left hsq S.sK
        _ = (R.sC + 2) ^ S.sK * (X ^ R.sK) ^ S.sK := Nat.mul_pow _ _ _
        _ = (R.sC + 2) ^ S.sK * X ^ (R.sK * S.sK) := by rw [← Nat.pow_mul]
    calc sizeC r
        ≤ S.sC * (sizeB q + 2) ^ S.sK := S.query_size_le q r hrq
      _ ≤ S.sC * ((R.sC + 2) ^ S.sK * X ^ (R.sK * S.sK)) := Nat.mul_le_mul_left _ hpow
      _ = (S.sC * (R.sC + 2) ^ S.sK) * X ^ (R.sK * S.sK) := by ring

/-- Correctness lemma: running `R.eval x` with any correct oracle computes `f x`. -/
theorem CountTuringRed.eval_eq_of_oracle {α β : Type}
    {sizeA : α → ℕ} {sizeB : β → ℕ}
    {f : CountProblem α} {g : CountProblem β}
    (R : CountTuringRed sizeA sizeB f g) (oracle : β → ℕ)
    (x : α) (hor : ∀ q ∈ R.queries x, oracle q = g q) :
    R.eval x oracle = f x :=
  (R.local_eval x oracle g hor).trans (R.correct x)

/-- Bidirectional counting Turing equivalence `f ≡_T^p g`. -/
structure CountTuringEquiv {α β : Type} (sizeA : α → ℕ) (sizeB : β → ℕ)
    (f : CountProblem α) (g : CountProblem β) : Type where
  -- Forward counting Turing reduction `f ≤_T^p g`.
  toFun : CountTuringRed sizeA sizeB f g
  -- Backward counting Turing reduction `g ≤_T^p f`.
  invFun : CountTuringRed sizeB sizeA g f

/-- Bidirectional polynomial-size parsimonious equivalence `f ≡_pars^p g`. -/
structure ParsimoniousEquiv {α β : Type} (sizeA : α → ℕ) (sizeB : β → ℕ)
    (f : CountProblem α) (g : CountProblem β) : Type where
  -- Forward parsimonious reduction `f ≤_pars^p g`.
  toFun : ParsimoniousRed sizeA sizeB f g
  -- Backward parsimonious reduction `g ≤_pars^p f`.
  invFun : ParsimoniousRed sizeB sizeA g f

/-! ## Section 2: Exact Polynomial & Vandermonde Interpolation -/

section VandermondeInterpolation

/-- **Polynomial Evaluation Uniqueness (`vandermonde_interp_unique`):**
Over any field `F`, two polynomials `P, Q : Polynomial F` of degree at most `d` that agree on `d + 1`
distinct evaluation points `pts : Fin (d + 1) → F` are identically equal (and hence share all
coefficients). -/
theorem vandermonde_interp_unique {F : Type} [Field F] [DecidableEq F] {d : ℕ}
    {pts : Fin (d + 1) → F} (hpts : Function.Injective pts)
    {P Q : Polynomial F} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (heval : ∀ i : Fin (d + 1), P.eval (pts i) = Q.eval (pts i)) :
    P = Q := by
  by_contra hne
  let R : Polynomial F := P - Q
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hRdeg : R.natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP hQ)
  have hsub : Finset.univ.image pts ⊆ R.roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0]
    simp [R, heval i]
  have hcard1 : (Finset.univ.image pts).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hpts, Finset.card_fin]
  have hcard2 : R.roots.toFinset.card ≤ d := by
    calc R.roots.toFinset.card
        ≤ Multiset.card R.roots := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ ≤ d := hRdeg
  have hle : (Finset.univ.image pts).card ≤ R.roots.toFinset.card :=
    Finset.card_le_card hsub
  omega

/-- Vandermonde matrix-vector multiplication evaluates the degree-`≤ d` polynomial with
coefficient vector `c` at each node `pts i`. -/
theorem vandermonde_mulVec_eq_sum {F : Type} [CommRing F] {d : ℕ}
    (pts c : Fin (d + 1) → F) (i : Fin (d + 1)) :
    ((Matrix.vandermonde pts).mulVec c) i = ∑ j : Fin (d + 1), c j * (pts i) ^ j.val := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Vandermonde Linear-System Uniqueness (`vandermonde_matrix_coeff_unique`):**
Over any integral domain `F`, for injective evaluation points `pts : Fin (d + 1) → F`,
`Matrix.vandermonde pts` has nonzero determinant and its linear action `mulVec` is injective,
uniquely determining the coefficient vector `c : Fin (d + 1) → F` from `(P(pts 0), …, P(pts d))`. -/
theorem vandermonde_matrix_coeff_unique {F : Type} [CommRing F] [IsDomain F] {d : ℕ}
    {pts : Fin (d + 1) → F} (hpts : Function.Injective pts) :
    (Matrix.vandermonde pts).det ≠ 0 ∧
    Function.Injective (Matrix.vandermonde pts).mulVec := by
  have hdet : (Matrix.vandermonde pts).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hpts
  refine ⟨hdet, fun c₁ c₂ h => ?_⟩
  have hdiff : (Matrix.vandermonde pts).mulVec (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hzero : c₁ - c₂ = 0 := by
    have hadj := congrArg ((Matrix.vandermonde pts).adjugate.mulVec) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
    ext i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    rcases hi with h0 | h0
    · exact False.elim (hdet h0)
    · exact h0
  exact sub_eq_zero.mp hzero

/-- Addition of dense coefficient lists `List ℚ` representing polynomials in `ℚ[X]`. -/
def ratPolyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ratPolyAdd p q

/-- Scalar multiplication of a dense `List ℚ` polynomial. -/
def ratPolyScale (c : ℚ) (p : List ℚ) : List ℚ :=
  p.map (c * ·)

/-- Multiply a dense `List ℚ` polynomial by `(X - c)`. -/
def ratPolyMulXSub (c : ℚ) (p : List ℚ) : List ℚ :=
  ratPolyAdd (0 :: p) (ratPolyScale (-c) p)

/-- Helper computing `∏_{j ∈ js, j ≠ i} (X - pts j)` as a dense `List ℚ` polynomial. -/
def lagrangeNumAux {d : ℕ} (pts : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    List (Fin (d + 1)) → List ℚ
  | [] => [1]
  | j :: js =>
      if j = i then lagrangeNumAux pts i js
      else ratPolyMulXSub (pts j) (lagrangeNumAux pts i js)

/-- Computable Lagrange basis numerator polynomial `∏_{j ≠ i} (X - pts j)` as a `List ℚ`. -/
def lagrangeNum {d : ℕ} (pts : Fin (d + 1) → ℚ) (i : Fin (d + 1)) : List ℚ :=
  lagrangeNumAux pts i (List.finRange (d + 1))

/-- Computable Lagrange basis denominator `∏_{j ≠ i} (pts i - pts j)`. -/
def lagrangeDen {d : ℕ} (pts : Fin (d + 1) → ℚ) (i : Fin (d + 1)) : ℚ :=
  ((List.finRange (d + 1)).map fun j => if j = i then 1 else pts i - pts j).prod

/-- Computable Lagrange interpolating polynomial of degree `≤ d` over `ℚ` given nodes `pts`
and target evaluations `vals`. -/
def lagrangePolyRat {d : ℕ} (pts vals : Fin (d + 1) → ℚ) : List ℚ :=
  (List.finRange (d + 1)).foldr
    (fun i acc => ratPolyAdd (ratPolyScale (vals i / lagrangeDen pts i) (lagrangeNum pts i)) acc)
    []

/-- Computable degree-`≤ d` Vandermonde/Lagrange coefficient solver over `ℚ`: returns `[X^k] P`. -/
def solveInterpCoeffRat {d : ℕ} (pts vals : Fin (d + 1) → ℚ) (k : ℕ) : ℚ :=
  (lagrangePolyRat pts vals).getD k 0

/-- Computable natural-number coefficient extractor from integer-valued polynomial evaluations. -/
def recoverNatCoeffRat (d : ℕ) (pts : Fin (d + 1) → ℚ) (vals : Fin (d + 1) → ℕ)
    (k : Fin (d + 1)) : ℕ :=
  (solveInterpCoeffRat pts (fun i => (vals i : ℚ)) k.val).num.toNat

/-- Congruence for `recoverNatCoeffRat`: depends only on pointwise values of `vals`. -/
theorem recoverNatCoeffRat_congr (d : ℕ) (pts : Fin (d + 1) → ℚ)
    {vals₁ vals₂ : Fin (d + 1) → ℕ} (h : ∀ i : Fin (d + 1), vals₁ i = vals₂ i)
    (k : Fin (d + 1)) :
    recoverNatCoeffRat d pts vals₁ k = recoverNatCoeffRat d pts vals₂ k := by
  have hfun : vals₁ = vals₂ := funext h
  rw [hfun]

/-- Semantic embedding of a dense `List ℚ` coefficient list into `Polynomial ℚ`. -/
noncomputable def toMathPoly : List ℚ → Polynomial ℚ
  | [] => 0
  | a :: p => Polynomial.C a + Polynomial.X * toMathPoly p

private theorem toMathPoly_coeff : ∀ (p : List ℚ) (k : ℕ), (toMathPoly p).coeff k = p.getD k 0
  | [], k => by simp [toMathPoly]
  | a :: p, 0 => by simp [toMathPoly]
  | a :: p, k + 1 => by
      simp [toMathPoly, toMathPoly_coeff p k]

private theorem toMathPoly_natDegree_le {p : List ℚ} {d : ℕ} (hlen : p.length ≤ d + 1) :
    (toMathPoly p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [toMathPoly_coeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega : p.length ≤ N), Option.getD_none]

private theorem ratPolyAdd_length_le :
    ∀ (p q : List ℚ), (ratPolyAdd p q).length ≤ max p.length q.length
  | [], q => by simp [ratPolyAdd]
  | a :: p, [] => by simp [ratPolyAdd]
  | a :: p, b :: q => by
      simp only [ratPolyAdd, List.length_cons]
      have ih := ratPolyAdd_length_le p q
      omega

private theorem toMathPoly_add :
    ∀ (p q : List ℚ), toMathPoly (ratPolyAdd p q) = toMathPoly p + toMathPoly q
  | [], q => by simp [ratPolyAdd, toMathPoly]
  | a :: p, [] => by simp [ratPolyAdd, toMathPoly]
  | a :: p, b :: q => by
      simp only [ratPolyAdd, toMathPoly, toMathPoly_add p q, map_add]
      ring

private theorem toMathPoly_scale (c : ℚ) :
    ∀ (p : List ℚ), toMathPoly (ratPolyScale c p) = Polynomial.C c * toMathPoly p
  | [] => by simp [ratPolyScale, toMathPoly]
  | a :: p => by
      change toMathPoly ((c * a) :: ratPolyScale c p) = Polynomial.C c * toMathPoly (a :: p)
      dsimp only [toMathPoly]
      rw [toMathPoly_scale c p, map_mul]
      ring

private theorem ratPolyMulXSub_length_le (c : ℚ) (p : List ℚ) :
    (ratPolyMulXSub c p).length ≤ p.length + 1 := by
  have h := ratPolyAdd_length_le (0 :: p) (ratPolyScale (-c) p)
  simp only [ratPolyScale, List.length_cons, List.length_map] at h
  exact le_trans h (max_le (le_refl _) (Nat.le_succ _))

private theorem toMathPoly_mulXSub (c : ℚ) (p : List ℚ) :
    toMathPoly (ratPolyMulXSub c p) = (Polynomial.X - Polynomial.C c) * toMathPoly p := by
  unfold ratPolyMulXSub
  rw [toMathPoly_add, toMathPoly_scale]
  dsimp only [toMathPoly]
  rw [map_zero, map_neg, zero_add]
  ring

private theorem lagrangeNumAux_length_le {d : ℕ} (pts : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    ∀ (js : List (Fin (d + 1))),
      (lagrangeNumAux pts i js).length ≤ if i ∈ js then js.length else js.length + 1
  | [] => by simp [lagrangeNumAux]
  | j :: js => by
      dsimp only [lagrangeNumAux]
      have ih := lagrangeNumAux_length_le pts i js
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, List.mem_cons, true_or, List.length_cons]
        split_ifs at ih <;> omega
      · have hmem : i ∈ j :: js ↔ i ∈ js := by simp [List.mem_cons, Ne.symm hji]
        have hm := ratPolyMulXSub_length_le (pts j) (lagrangeNumAux pts i js)
        simp only [hji, ↓reduceIte, hmem, List.length_cons]
        split_ifs at ih ⊢ <;> omega

private theorem lagrangeNum_length_le {d : ℕ} (pts : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    (lagrangeNum pts i).length ≤ d + 1 := by
  have hlen := lagrangeNumAux_length_le pts i (List.finRange (d + 1))
  simp only [List.mem_finRange, ↓reduceIte, List.length_finRange] at hlen
  exact hlen

private theorem toMathPoly_lagrangeNumAux {d : ℕ} (pts : Fin (d + 1) → ℚ) (i : Fin (d + 1)) :
    ∀ (js : List (Fin (d + 1))),
      toMathPoly (lagrangeNumAux pts i js) =
        (js.map fun j => if j = i then 1 else Polynomial.X - Polynomial.C (pts j)).prod
  | [] => by simp [lagrangeNumAux, toMathPoly]
  | j :: js => by
      dsimp only [lagrangeNumAux]
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, List.map_cons, List.prod_cons, one_mul]
        exact toMathPoly_lagrangeNumAux pts i js
      · simp only [hji, ↓reduceIte, List.map_cons, List.prod_cons, toMathPoly_mulXSub,
          toMathPoly_lagrangeNumAux pts i js]

private theorem toMathPoly_lagrangeNum_eval_self {d : ℕ} (pts : Fin (d + 1) → ℚ)
    (i : Fin (d + 1)) :
    (toMathPoly (lagrangeNum pts i)).eval (pts i) = lagrangeDen pts i := by
  unfold lagrangeNum lagrangeDen
  rw [toMathPoly_lagrangeNumAux]
  suffices h : ∀ (js : List (Fin (d + 1))),
      ((js.map fun j => if j = i then 1 else Polynomial.X - Polynomial.C (pts j)).prod).eval
        (pts i) =
      (js.map fun j => if j = i then 1 else pts i - pts j).prod from h (List.finRange (d + 1))
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul]
      rw [ih]
      by_cases hji : j = i
      · simp [hji]
      · simp [hji]

private theorem toMathPoly_lagrangeNum_eval_ne {d : ℕ} (pts : Fin (d + 1) → ℚ)
    {i k : Fin (d + 1)} (hne : k ≠ i) :
    (toMathPoly (lagrangeNum pts i)).eval (pts k) = 0 := by
  unfold lagrangeNum
  rw [toMathPoly_lagrangeNumAux]
  suffices h : ∀ (js : List (Fin (d + 1))), k ∈ js →
      ((js.map fun j => if j = i then 1 else Polynomial.X - Polynomial.C (pts j)).prod).eval
        (pts k) = 0 from
    h (List.finRange (d + 1)) (List.mem_finRange k)
  intro js hmem
  induction js with
  | nil => cases hmem
  | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul]
      rcases List.mem_cons.mp hmem with rfl | hjs
      · simp [hne]
      · rw [ih hjs, mul_zero]

private theorem lagrangeDen_ne_zero {d : ℕ} {pts : Fin (d + 1) → ℚ}
    (hpts : Function.Injective pts) (i : Fin (d + 1)) :
    lagrangeDen pts i ≠ 0 := by
  unfold lagrangeDen
  suffices h : ∀ (js : List (Fin (d + 1))),
      (js.map fun j => if j = i then 1 else pts i - pts j).prod ≠ 0 from
    h (List.finRange (d + 1))
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      refine mul_ne_zero ?_ ih
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte, sub_ne_zero]
        exact fun heq => hji (hpts heq).symm

private theorem lagrangePolyRat_length_le {d : ℕ} (pts vals : Fin (d + 1) → ℚ) :
    (lagrangePolyRat pts vals).length ≤ d + 1 := by
  unfold lagrangePolyRat
  have haux : ∀ (js : List (Fin (d + 1))),
      (js.foldr
        (fun i acc =>
          ratPolyAdd (ratPolyScale (vals i / lagrangeDen pts i) (lagrangeNum pts i)) acc)
        []).length ≤ d + 1 := by
    intro js
    induction js with
    | nil => simp
    | cons i js ih =>
        simp only [List.foldr_cons]
        have hlen1 : (ratPolyScale (vals i / lagrangeDen pts i) (lagrangeNum pts i)).length ≤
            d + 1 := by
          simpa [ratPolyScale] using lagrangeNum_length_le pts i
        exact le_trans (ratPolyAdd_length_le _ _) (max_le hlen1 ih)
  exact haux (List.finRange (d + 1))

private theorem toMathPoly_lagrangePolyRat_eval {d : ℕ} {pts : Fin (d + 1) → ℚ}
    (hpts : Function.Injective pts) (vals : Fin (d + 1) → ℚ) (k : Fin (d + 1)) :
    (toMathPoly (lagrangePolyRat pts vals)).eval (pts k) = vals k := by
  unfold lagrangePolyRat
  have hfold : ∀ (js : List (Fin (d + 1))),
      toMathPoly (js.foldr
        (fun i acc =>
          ratPolyAdd (ratPolyScale (vals i / lagrangeDen pts i) (lagrangeNum pts i)) acc)
        []) =
      (js.map fun i =>
        Polynomial.C (vals i / lagrangeDen pts i) * toMathPoly (lagrangeNum pts i)).sum := by
    intro js
    induction js with
    | nil => simp [toMathPoly]
    | cons i js ih =>
        simp only [List.foldr_cons, toMathPoly_add, toMathPoly_scale, ih, List.map_cons,
          List.sum_cons]
  rw [hfold]
  have heval_sum : ∀ (js : List (Fin (d + 1))), js.Nodup →
      ((js.map fun i =>
        Polynomial.C (vals i / lagrangeDen pts i) * toMathPoly (lagrangeNum pts i)).sum).eval
        (pts k) =
      if k ∈ js then vals k else 0 := by
    intro js hnd
    induction js with
    | nil => simp
    | cons i js ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, List.mem_cons]
        rw [ih hnd.2]
        by_cases hki : k = i
        · subst hki
          simp only [hnd.1, ↓reduceIte, true_or, toMathPoly_lagrangeNum_eval_self, add_zero]
          exact div_mul_cancel₀ (vals k) (lagrangeDen_ne_zero hpts k)
        · have hzero := toMathPoly_lagrangeNum_eval_ne pts hki
          rw [hzero, mul_zero, zero_add]
          simp [hki]
  rw [heval_sum (List.finRange (d + 1)) (List.nodup_finRange (d + 1))]
  simp [List.mem_finRange]

/-- **Computable Lagrange/Vandermonde Coefficient Recovery over `ℚ` (`solveInterpCoeffRat_eq`):**
For injective nodes `pts : Fin (d + 1) → ℚ` and any `c : Fin (d + 1) → ℚ` generating evaluations
`vals i = ∑ j, c j * (pts i) ^ j.val`, `solveInterpCoeffRat pts vals k.val = c k`. -/
theorem solveInterpCoeffRat_eq {d : ℕ} {pts : Fin (d + 1) → ℚ}
    (hpts : Function.Injective pts) {c vals : Fin (d + 1) → ℚ}
    (hvals : ∀ i : Fin (d + 1), vals i = ∑ j : Fin (d + 1), c j * (pts i) ^ j.val)
    (k : Fin (d + 1)) :
    solveInterpCoeffRat pts vals k.val = c k := by
  let L := toMathPoly (lagrangePolyRat pts vals)
  let P : Polynomial ℚ :=
    ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hLdeg : L.natDegree ≤ d := toMathPoly_natDegree_le (lagrangePolyRat_length_le pts vals)
  have hPdeg : P.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun j _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simpa only [Polynomial.natDegree_X_pow] using Nat.le_of_lt_succ j.isLt
  have hev : ∀ i : Fin (d + 1), L.eval (pts i) = P.eval (pts i) := by
    intro i
    rw [toMathPoly_lagrangePolyRat_eval hpts vals i, hvals i]
    dsimp only [P]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hLP : L = P := vandermonde_interp_unique hpts hLdeg hPdeg hev
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff k.val) hLP
  dsimp only [L, P] at hcoeff
  rw [toMathPoly_coeff] at hcoeff
  change solveInterpCoeffRat pts vals k.val = _ at hcoeff
  rw [hcoeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : Fin (d + 1),
      (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff k.val = if j = k then c k else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp [hjk, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Natural-Number Coefficient Recovery via `recoverNatCoeffRat` (`recoverNatCoeffRat_eq`):**
Whenever `vals i = ∑ j, coeffs j * pts i ^ j` over `ℚ` with injective nodes `pts`, the computable
solver `recoverNatCoeffRat d pts vals k` returns `coeffs k` exactly. -/
theorem recoverNatCoeffRat_eq {d : ℕ} {pts : Fin (d + 1) → ℚ}
    (hpts : Function.Injective pts) {coeffs : Fin (d + 1) → ℕ} {vals : Fin (d + 1) → ℕ}
    (hvals : ∀ i : Fin (d + 1),
      (vals i : ℚ) = ∑ j : Fin (d + 1), (coeffs j : ℚ) * (pts i) ^ j.val)
    (k : Fin (d + 1)) :
    recoverNatCoeffRat d pts vals k = coeffs k := by
  unfold recoverNatCoeffRat
  rw [solveInterpCoeffRat_eq hpts hvals k]
  simp

/-- Strict monotonicity yields injectivity for `Fin (d + 1) → ℚ` evaluation nodes. -/
theorem strictMono_fin_inj {d : ℕ} {f : ℕ → ℚ} (hf : StrictMono f) :
    Function.Injective (fun i : Fin (d + 1) => f i.val) := by
  intro i j h
  ext
  exact hf.injective h

/-- The exponential node sequence `k ↦ (2 : ℚ) ^ k` is strictly monotone. -/
theorem two_pow_rat_strictMono : StrictMono (fun k : ℕ => (2 : ℚ) ^ k) := by
  intro a b hab
  exact pow_lt_pow_right₀ (by norm_num) hab

/-- The shifted linear node sequence `k ↦ (k + 1 : ℚ)` is strictly monotone. -/
theorem nat_succ_rat_strictMono : StrictMono (fun k : ℕ => ((k + 1 : ℕ) : ℚ)) := by
  intro a b hab
  exact Nat.cast_lt.mpr (Nat.succ_lt_succ hab)

/-- The reliability node sequence `k ↦ ((4 / 3 : ℚ) ^ k - 1)` is strictly monotone. -/
theorem four_thirds_pow_sub_one_strictMono :
    StrictMono (fun k : ℕ => (4 / 3 : ℚ) ^ k - 1) := by
  intro a b hab
  have hpow : (4 / 3 : ℚ) ^ a < (4 / 3 : ℚ) ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

/-- The bipartite-gadget node sequence `k ↦ (3 / 2 : ℚ) ^ k` is strictly monotone. -/
theorem three_halves_pow_strictMono : StrictMono (fun k : ℕ => (3 / 2 : ℚ) ^ k) := by
  intro a b hab
  exact pow_lt_pow_right₀ (by norm_num) hab

end VandermondeInterpolation

/-! ## Section 3: Concrete `#P` Counting Problems & Structural Identities -/

section ConcreteProblems

/-! ### Part 3A: `#3SAT`, `#SAT`, `#2SAT`, & `#MONOTONE-2SAT` -/

/-- Bundled instance type for `#3SAT`: `(n, Φ)` where `Φ : ThreeCNF n`. -/
abbrev ThreeSATInst := (n : ℕ) × ThreeCNF n

/-- Input size `n + Φ.length` for `#3SAT`. -/
def threeSATSize (x : ThreeSATInst) : ℕ := x.1 + x.2.length

/-- `#3SAT`: number of satisfying assignments of a `3-CNF` formula. -/
def probThreeSAT : CountProblem ThreeSATInst := fun x => satCount3 x.2

/-- Bundled instance type for general Boolean `#SAT`: `(n, f)` where `f : Formula n`. -/
abbrev SATInst := (n : ℕ) × Formula n

/-- Input size `n + f.mass` for `#SAT`. -/
def satSize (x : SATInst) : ℕ := x.1 + x.2.mass

/-- Exact number of satisfying assignments of `f : Formula n`. -/
def satCountFormula {n : ℕ} (f : Formula n) : ℕ :=
  ((PNP.IdealProofSystem.allAssignments n).filter fun a => f.eval a).length

/-- `#SAT`: counting satisfying assignments of an arbitrary `Formula n`. -/
def probSAT : CountProblem SATInst := fun x => satCountFormula x.2

/-- Parsimonious reduction `#SAT ≤_pars^p #3SAT` via `formulaTo3CNF`. -/
def sat_to_threeSAT_pars : ParsimoniousRed satSize threeSATSize probSAT probThreeSAT where
  map x := ⟨formula3CNFVars x.2, formulaTo3CNF x.2⟩
  count_eq x := (formulaTo3CNF_satCount x.2).symm
  c := 4
  k := 1
  size_le x := by
    obtain ⟨_, _, hlen, _⟩ :=
      PNP.ValiantPermanentSelfReduce.compileFormulaDAG_spec x.2 (gs := []) trivial
    have hcl := PNP.ValiantPermanentSelfReduce.dagTo3CNF_length_le x.1
      (PNP.ValiantPermanentSelfReduce.compileFormulaDAG [] x.2).1
      (PNP.ValiantPermanentSelfReduce.compileFormulaDAG [] x.2).2
    dsimp only [threeSATSize, formula3CNFVars, formulaTo3CNF, satSize]
    simp only [List.length_nil, Nat.zero_add, pow_one] at hlen ⊢
    omega

/-- Signed literal for `2-CNF` over `Fin n`. -/
abbrev Lit2 (n : ℕ) := Fin n × Bool

/-- Disjunctive `2-clause` `(l₁ ∨ l₂)`. -/
abbrev Clause2 (n : ℕ) := Lit2 n × Lit2 n

/-- `2-CNF` formula over `Fin n`. -/
abbrev TwoCNF (n : ℕ) := List (Clause2 n)

/-- Evaluate a `Lit2 n` under truth assignment `a : Assignment n`. -/
def evalLit2 {n : ℕ} (l : Lit2 n) (a : Assignment n) : Bool :=
  a l.1 == l.2

/-- Evaluate a `Clause2 n` under truth assignment `a : Assignment n`. -/
def evalClause2 {n : ℕ} (c : Clause2 n) (a : Assignment n) : Bool :=
  evalLit2 c.1 a || evalLit2 c.2 a

/-- Evaluate a `TwoCNF n` formula under truth assignment `a : Assignment n`. -/
def evalTwoCNF {n : ℕ} (Ψ : TwoCNF n) (a : Assignment n) : Bool :=
  Ψ.all fun c => evalClause2 c a

/-- Exact satisfying-assignment count `#2SAT(Ψ)`. -/
def satCount2 {n : ℕ} (Ψ : TwoCNF n) : ℕ :=
  ((PNP.IdealProofSystem.allAssignments n).filter fun a => evalTwoCNF Ψ a).length

/-- Bundled instance type for `#2SAT`. -/
abbrev TwoSATInst := (n : ℕ) × TwoCNF n

/-- Input size `n + Ψ.length` for `#2SAT`. -/
def twoSATSize (x : TwoSATInst) : ℕ := x.1 + x.2.length

/-- `#2SAT`: counting satisfying assignments of a `2-CNF` formula. -/
def probTwoSAT : CountProblem TwoSATInst := fun x => satCount2 x.2

/-- Positive `2-clause` `(x_u ∨ x_v)` in `#MONOTONE-2SAT`. -/
abbrev MonClause2 (n : ℕ) := Fin n × Fin n

/-- Monotone `2-CNF` formula: conjunction of positive `2-clauses`. -/
abbrev Mon2SATFormula (n : ℕ) := List (MonClause2 n)

/-- Evaluate a positive `2-clause` `(x_u ∨ x_v)` under `a : Assignment n`. -/
def evalMonClause2 {n : ℕ} (c : MonClause2 n) (a : Assignment n) : Bool :=
  a c.1 || a c.2

/-- Evaluate a monotone `2-CNF` formula under `a : Assignment n`. -/
def evalMon2SAT {n : ℕ} (F : Mon2SATFormula n) (a : Assignment n) : Bool :=
  F.all fun c => evalMonClause2 c a

/-- Exact satisfying-assignment count `#MONOTONE-2SAT(F)`. -/
def countMon2SAT {n : ℕ} (F : Mon2SATFormula n) : ℕ :=
  ((PNP.IdealProofSystem.allAssignments n).filter fun a => evalMon2SAT F a).length

/-- Bundled instance type for `#MONOTONE-2SAT`. -/
abbrev Mon2SATInst := (n : ℕ) × Mon2SATFormula n

/-- Input size `n + F.length` for `#MONOTONE-2SAT`. -/
def mon2SATSize (x : Mon2SATInst) : ℕ := x.1 + x.2.length

/-- `#MONOTONE-2SAT`: counting satisfying assignments of a monotone `2-CNF` formula. -/
def probMon2SAT : CountProblem Mon2SATInst := fun x => countMon2SAT x.2

/-- Every monotone `2-CNF` formula is satisfied by the all-`true` assignment (`O(1)` trivial
decision witness). -/
theorem mon2SAT_always_satisfiable {n : ℕ} (F : Mon2SATFormula n) :
    evalMon2SAT F (fun _ => true) = true := by
  unfold evalMon2SAT evalMonClause2
  rw [List.all_eq_true]
  intro c _
  rfl

/-- Every monotone `2-CNF` formula has at least `1` satisfying assignment. -/
theorem one_le_countMon2SAT {n : ℕ} (F : Mon2SATFormula n) : 1 ≤ countMon2SAT F := by
  unfold countMon2SAT
  have hmem : (fun _ : Fin n => true) ∈
      (PNP.IdealProofSystem.allAssignments n).filter fun a => evalMon2SAT F a :=
    List.mem_filter.mpr ⟨(mem_and_nodup_allAssignments n).1 _, mon2SAT_always_satisfiable F⟩
  exact List.length_pos_of_mem hmem

/-- Canonical embedding of a `Mon2SATFormula n` as a `TwoCNF n` formula. -/
def mon2SATToTwoCNF {n : ℕ} (F : Mon2SATFormula n) : TwoCNF n :=
  F.map fun c => ((c.1, true), (c.2, true))

/-- `mon2SATToTwoCNF` preserves evaluation identically. -/
theorem evalTwoCNF_mon2SATToTwoCNF {n : ℕ} (F : Mon2SATFormula n) (a : Assignment n) :
    evalTwoCNF (mon2SATToTwoCNF F) a = evalMon2SAT F a := by
  unfold evalTwoCNF mon2SATToTwoCNF evalMon2SAT
  rw [List.all_map]
  congr 1
  funext c
  simp [evalClause2, evalLit2, evalMonClause2]

/-- Parsimonious embedding `#MONOTONE-2SAT ≤_pars^p #2SAT`. -/
def mon2SAT_to_twoSAT_pars :
    ParsimoniousRed mon2SATSize twoSATSize probMon2SAT probTwoSAT where
  map x := ⟨x.1, mon2SATToTwoCNF x.2⟩
  count_eq x := by
    change countMon2SAT x.2 = satCount2 (mon2SATToTwoCNF x.2)
    unfold countMon2SAT satCount2
    congr 1
    exact List.filter_congr fun a _ => (evalTwoCNF_mon2SATToTwoCNF x.2 a).symm
  c := 1
  k := 1
  size_le x := by
    simp only [twoSATSize, mon2SATToTwoCNF, List.length_map, mon2SATSize, one_mul, pow_one]
    omega

/-! ### Part 3B: `#VERTEX-COVER`, `#INDEPENDENT-SET`, & Bipartite Vertex Cover -/

/-- Bundled instance type for simple-graph counting problems (`SimpleGraphSpec n`). -/
abbrev GraphInst := (n : ℕ) × SimpleGraphSpec n

/-- Input vertex-count size `n` for simple graphs (adjacency matrix has `n^2` bits). -/
def graphSize (x : GraphInst) : ℕ := x.1

/-- All vertex covers of `G : SimpleGraphSpec n`. -/
def allVertexCovers {n : ℕ} (G : SimpleGraphSpec n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun C => IsVertexCover G C

/-- Exact count `#VERTEX-COVER(G)`. -/
def countVertexCover {n : ℕ} (G : SimpleGraphSpec n) : ℕ :=
  (allVertexCovers G).card

/-- Exact count `#INDEPENDENT-SET(G)`. -/
def countIndSet {n : ℕ} (G : SimpleGraphSpec n) : ℕ :=
  (allIndSets G).card

/-- `#VERTEX-COVER` problem on simple graphs. -/
def probVertexCover : CountProblem GraphInst := fun x => countVertexCover x.2

/-- `#INDEPENDENT-SET` problem on simple graphs. -/
def probIndSet : CountProblem GraphInst := fun x => countIndSet x.2

/-- **Exact Complement Bijection (`countVertexCover_eq_countIndSet`):**
`C ↦ Finset.univ \ C` establishes `#VERTEX-COVER(G) = #INDEPENDENT-SET(G)` for every graph `G`. -/
theorem countVertexCover_eq_countIndSet {n : ℕ} (G : SimpleGraphSpec n) :
    countVertexCover G = countIndSet G := by
  unfold countVertexCover countIndSet allVertexCovers allIndSets
  refine Finset.card_bij (fun C _ => Finset.univ \ C) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ _, (vertexCover_iff_indSet_complement G C).mp hC.2⟩
  · intro C₁ _ C₂ _ h
    have h' := congrArg (fun S => Finset.univ \ S) h
    have hc1 : Finset.univ \ (Finset.univ \ C₁) = C₁ := by
      ext v; simp
    have hc2 : Finset.univ \ (Finset.univ \ C₂) = C₂ := by
      ext v; simp
    rw [hc1, hc2] at h'
    exact h'
  · intro S hS
    rw [Finset.mem_filter] at hS
    refine ⟨Finset.univ \ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [vertexCover_iff_indSet_complement]
      have hc : Finset.univ \ (Finset.univ \ S) = S := by
        ext v; simp
      rw [hc]
      exact hS.2
    · ext v; simp

/-- Parsimonious equivalence `#VERTEX-COVER ≡_pars^p #INDEPENDENT-SET`. -/
def vertexCover_equiv_indSet_pars :
    ParsimoniousEquiv graphSize graphSize probVertexCover probIndSet where
  toFun := {
    map := id
    count_eq x := countVertexCover_eq_countIndSet x.2
    c := 1
    k := 1
    size_le x := by simp only [id_eq, one_mul, pow_one]; exact Nat.le_add_right _ 2
  }
  invFun := {
    map := id
    count_eq x := (countVertexCover_eq_countIndSet x.2).symm
    c := 1
    k := 1
    size_le x := by simp only [id_eq, one_mul, pow_one]; exact Nat.le_add_right _ 2
  }

/-- Convert a Boolean assignment `a : Assignment n` into a vertex subset `Finset (Fin n)`. -/
def assignToFinset {n : ℕ} (a : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun v => a v

/-- `v ∈ assignToFinset a ↔ a v = true`. -/
@[simp] theorem mem_assignToFinset {n : ℕ} (a : Assignment n) (v : Fin n) :
    v ∈ assignToFinset a ↔ a v = true := by
  simp [assignToFinset]

/-- `assignToFinset : Assignment n → Finset (Fin n)` is a bijection. -/
theorem assignToFinset_bijective (n : ℕ) :
    Function.Bijective (assignToFinset (n := n)) := by
  refine ⟨fun a₁ a₂ h => ?_, fun S => ?_⟩
  · funext v
    have hm := congrArg (fun T => decide (v ∈ T)) h
    simp only [mem_assignToFinset] at hm
    cases h1 : a₁ v <;> cases h2 : a₂ v <;> simp_all
  · refine ⟨fun v => decide (v ∈ S), ?_⟩
    ext v; simp

/-- Compute `countVertexCover G` over `allAssignments n` via `assignToFinset`. -/
theorem countVertexCover_eq_filter_assignments {n : ℕ} (G : SimpleGraphSpec n) :
    countVertexCover G =
      ((PNP.IdealProofSystem.allAssignments n).filter fun a =>
        decide (IsVertexCover G (assignToFinset a))).length := by
  have hbi := assignToFinset_bijective n
  have hmem := (mem_and_nodup_allAssignments n).1
  have hnd := (mem_and_nodup_allAssignments n).2
  unfold countVertexCover allVertexCovers
  have hmap_eq :
      (Finset.univ.filter fun a : Assignment n =>
        IsVertexCover G (assignToFinset a)).map ⟨assignToFinset, hbi.1⟩ =
      Finset.univ.filter fun C : Finset (Fin n) => IsVertexCover G C := by
    ext C
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hC
      obtain ⟨a, ha⟩ := hbi.2 C
      exact ⟨a, by simpa [ha] using hC, ha⟩
  rw [← hmap_eq, Finset.card_map]
  have hperm : List.Perm
      ((PNP.IdealProofSystem.allAssignments n).filter fun a =>
        decide (IsVertexCover G (assignToFinset a)))
      (Finset.univ.filter fun a : Assignment n =>
        IsVertexCover G (assignToFinset a)).toList := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter _) (Finset.nodup_toList _)]
    intro a
    simp [hmem a]
  rw [hperm.length_eq, Finset.length_toList]

/-- Simple undirected bipartite graph on `nL + nR` vertices, represented by an adjacency matrix
`adj : Fin nL → Fin nR → Bool`. -/
structure BipGraph (nL nR : ℕ) : Type where
  -- Edge indicator between left vertex `u : Fin nL` and right vertex `v : Fin nR`.
  adj : Fin nL → Fin nR → Bool

/-- Whether `(aL, aR) : Assignment nL × Assignment nR` is a vertex cover of `B : BipGraph nL nR`. -/
def isBipVC {nL nR : ℕ} (B : BipGraph nL nR) (aL : Assignment nL) (aR : Assignment nR) : Bool :=
  (List.finRange nL).all fun u =>
    (List.finRange nR).all fun v =>
      if B.adj u v then aL u || aR v else true

/-- Characterization of `isBipVC B aL aR = true`. -/
theorem isBipVC_eq_true_iff {nL nR : ℕ} (B : BipGraph nL nR)
    (aL : Assignment nL) (aR : Assignment nR) :
    isBipVC B aL aR = true ↔ ∀ u : Fin nL, ∀ v : Fin nR, B.adj u v = true → aL u = true ∨ aR v = true := by
  unfold isBipVC
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u v huv
    have h1 := h u v
    simp only [huv, ↓reduceIte, Bool.or_eq_true] at h1
    exact h1
  · intro h u v
    cases huv : B.adj u v
    · simp
    · simp [h u v huv]

/-- Exact number of vertex covers `#BIS-VC(B)` of `B : BipGraph nL nR`. -/
def countBipVC {nL nR : ℕ} (B : BipGraph nL nR) : ℕ :=
  ((PNP.IdealProofSystem.allAssignments nL).map fun aL =>
    ((PNP.IdealProofSystem.allAssignments nR).filter fun aR => isBipVC B aL aR).length).sum

/-- Bundled instance type for `#BIPARTITE-VERTEX-COVER`. -/
abbrev BipGraphInst := (nL : ℕ) × (nR : ℕ) × BipGraph nL nR

/-- Input size `nL + nR` for a bipartite graph instance. -/
def bipGraphSize (x : BipGraphInst) : ℕ := x.1 + x.2.1

/-- `#BIPARTITE-VERTEX-COVER` counting problem. -/
def probBipVC : CountProblem BipGraphInst := fun x => countBipVC x.2.2

/-- Embed `B : BipGraph nL nR` as a `SimpleGraphSpec (nL + nR)`. -/
def BipGraph.toSimpleGraph {nL nR : ℕ} (B : BipGraph nL nR) : SimpleGraphSpec (nL + nR) where
  adj x y :=
    if hx : x.val < nL then
      if hy : y.val < nL then false
      else B.adj ⟨x.val, hx⟩ ⟨y.val - nL, by omega⟩
    else
      if hy : y.val < nL then B.adj ⟨y.val, hy⟩ ⟨x.val - nL, by omega⟩
      else false
  symm x y := by
    by_cases hx : x.val < nL <;> by_cases hy : y.val < nL <;> simp [hx, hy]
  irrefl x := by
    by_cases hx : x.val < nL <;> simp [hx]

private theorem sum_filter_product {α β : Type} (xs : List α) (ys : List β) (p : α × β → Bool) :
    ((xs.flatMap fun x => ys.map (x, ·)).filter p).length =
      (xs.map fun x => (ys.filter fun y => p (x, y)).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]
      congr 1
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy =>
          simp only [List.map_cons, List.filter_cons]
          cases p (x, y) <;> simp [ihy]

/-- Parsimonious embedding `#BIPARTITE-VERTEX-COVER ≤_pars^p #VERTEX-COVER`. -/
def bipVC_to_vertexCover_pars :
    ParsimoniousRed bipGraphSize graphSize probBipVC probVertexCover where
  map x := ⟨x.1 + x.2.1, x.2.2.toSimpleGraph⟩
  count_eq x := by
    rcases x with ⟨nL, nR, B⟩
    change countBipVC B = countVertexCover B.toSimpleGraph
    rw [countVertexCover_eq_filter_assignments]
    let split : Assignment (nL + nR) → Assignment nL × Assignment nR := fun a =>
      (fun u => a ⟨u.val, by omega⟩, fun v => a ⟨nL + v.val, by omega⟩)
    let join : Assignment nL × Assignment nR → Assignment (nL + nR) := fun p z =>
      if hz : z.val < nL then p.1 ⟨z.val, hz⟩ else p.2 ⟨z.val - nL, by omega⟩
    have hsplit_join : ∀ p : Assignment nL × Assignment nR, split (join p) = p := by
      rintro ⟨aL, aR⟩
      ext u
      · dsimp [split, join]; simp [u.isLt]
      · dsimp [split, join]; simp
    have hjoin_split : ∀ a : Assignment (nL + nR), join (split a) = a := by
      intro a
      funext z
      by_cases hz : z.val < nL
      · simp [split, join, hz]
      · simp [split, join, hz, Nat.add_sub_of_le (Nat.le_of_not_lt hz)]
    have hjoin_inj : Function.Injective join := fun p₁ p₂ h => by
      have h' := congrArg split h
      rwa [hsplit_join, hsplit_join] at h'
    have hvc_iff : ∀ aL aR,
        IsVertexCover B.toSimpleGraph (assignToFinset (join (aL, aR))) ↔
          isBipVC B aL aR = true := by
      intro aL aR
      rw [isBipVC_eq_true_iff]
      constructor
      · intro hvc u v huv
        have h1 := hvc ⟨u.val, by omega⟩ ⟨nL + v.val, by omega⟩ (by
          dsimp [BipGraph.toSimpleGraph]
          have h1 : u.val < nL := u.isLt
          have h2 : ¬ (nL + v.val < nL) := by omega
          simpa [h1, h2] using huv)
        simp only [mem_assignToFinset, join, u.isLt, ↓reduceDIte,
          show ¬ (nL + v.val < nL) by omega, Nat.add_sub_cancel_left] at h1
        exact h1
      · intro hb z₁ z₂ hadj
        dsimp [BipGraph.toSimpleGraph] at hadj
        by_cases h1 : z₁.val < nL <;> by_cases h2 : z₂.val < nL
        · simp [h1, h2] at hadj
        · simp only [h1, ↓reduceDIte, h2] at hadj
          have hor := hb ⟨z₁.val, h1⟩ ⟨z₂.val - nL, by omega⟩ hadj
          simp only [mem_assignToFinset, join, h1, ↓reduceDIte, h2]
          exact hor
        · simp only [h1, ↓reduceDIte, h2] at hadj
          have hor := hb ⟨z₂.val, h2⟩ ⟨z₁.val - nL, by omega⟩ hadj
          simp only [mem_assignToFinset, join, h1, ↓reduceDIte, h2]
          exact hor.symm
        · simp [h1, h2] at hadj
    let pairs := (PNP.IdealProofSystem.allAssignments nL).flatMap fun aL =>
      (PNP.IdealProofSystem.allAssignments nR).map (aL, ·)
    have hnd_pairs : pairs.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun aL _ => (mem_and_nodup_allAssignments nR).2.map fun _ _ h => ?_, ?_⟩
      · exact congrArg Prod.snd h
      · refine (mem_and_nodup_allAssignments nL).2.pairwise_of_forall_ne ?_
        intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
        exact hne (congrArg Prod.fst heq).symm
    have hmem_pairs : ∀ p : Assignment nL × Assignment nR, p ∈ pairs := by
      rintro ⟨aL, aR⟩
      exact List.mem_flatMap.mpr ⟨aL, (mem_and_nodup_allAssignments nL).1 aL,
        List.mem_map.mpr ⟨aR, (mem_and_nodup_allAssignments nR).1 aR, rfl⟩⟩
    have hperm : List.Perm
        (pairs.filter fun p => isBipVC B p.1 p.2)
        (List.map split
          ((PNP.IdealProofSystem.allAssignments (nL + nR)).filter fun a =>
            decide (IsVertexCover B.toSimpleGraph (assignToFinset a)))) := by
      have hnd_right :
          (List.map split
            ((PNP.IdealProofSystem.allAssignments (nL + nR)).filter fun a =>
              decide (IsVertexCover B.toSimpleGraph (assignToFinset a)))).Nodup :=
        ((mem_and_nodup_allAssignments (nL + nR)).2.filter _).map fun a₁ a₂ h => by
          have := congrArg join h
          rwa [hjoin_split, hjoin_split] at this
      rw [List.perm_ext_iff_of_nodup (hnd_pairs.filter _) hnd_right]
      rintro ⟨aL, aR⟩
      simp only [List.mem_filter, List.mem_map, hmem_pairs, true_and, decide_eq_true_eq]
      constructor
      · intro hb
        refine ⟨join (aL, aR), ⟨(mem_and_nodup_allAssignments (nL + nR)).1 _, ?_⟩,
          hsplit_join (aL, aR)⟩
        exact (hvc_iff aL aR).mpr hb
      · rintro ⟨a, ⟨_, ha⟩, hsp⟩
        have haeq : a = join (aL, aR) := by
          rw [← hjoin_split a, hsp]
        rw [haeq] at ha
        exact (hvc_iff aL aR).mp ha
    unfold countBipVC
    rw [← sum_filter_product (PNP.IdealProofSystem.allAssignments nL)
      (PNP.IdealProofSystem.allAssignments nR) (fun p => isBipVC B p.1 p.2)]
    exact hperm.length_eq.trans (List.length_map _)
  c := 1
  k := 1
  size_le x := by
    simp only [graphSize, bipGraphSize, one_mul, pow_one]
    exact Nat.le_add_right _ 2

/-! ### Part 3C: `#01-PERMANENT`, `#ALL-MATCHINGS`, & `#PERFECT-MATCHINGS` -/

/-- Boolean `n × n` `{0, 1}` matrix. -/
abbrev Matrix01 (n : ℕ) := Fin n → Fin n → Bool

/-- Bundled instance type for `#01-PERMANENT`. -/
abbrev Matrix01Inst := (n : ℕ) × Matrix01 n

/-- Dimension size `n` for `{0, 1}` matrices. -/
def matrix01Size (x : Matrix01Inst) : ℕ := x.1

/-- Number of permutations `σ` with `A i (σ i) = true` for all `i` (`#01-PERMANENT`). -/
def perm01 {n : ℕ} (A : Matrix01 n) : ℕ :=
  ((PNP.IdealProofSystem.allPermFns n).filter fun σ =>
    (List.finRange n).all fun i => A i (σ i)).length

/-- `#01-PERMANENT` counting problem. -/
def probPerm01 : CountProblem Matrix01Inst := fun x => perm01 x.2

/-- Cast a Boolean `{0, 1}` matrix to an integer matrix `Fin n → Fin n → ℤ`. -/
def matrix01ToInt {n : ℕ} (A : Matrix01 n) (i j : Fin n) : ℤ :=
  if A i j then 1 else 0

/-- Exact agreement between `perm01 A` and the integer permanent `permMat n (matrix01ToInt A)`. -/
theorem perm01_eq_permMat {n : ℕ} (A : Matrix01 n) :
    (perm01 A : ℤ) = permMat n (matrix01ToInt A) := by
  rw [permMat_eq_sum_perm]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, matrix01ToInt A i (σ i) : ℤ) =
        if (List.finRange n).all (fun i => A i (σ i)) then 1 else 0 := by
    intro σ
    by_cases hall : (List.finRange n).all (fun i => A i (σ i)) = true
    · simp only [hall, ↓reduceIte]
      rw [List.all_eq_true] at hall
      refine Finset.prod_eq_one fun i _ => ?_
      simp [matrix01ToInt, hall i (List.mem_finRange i)]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      have hfalse : ¬ ∀ i : Fin n, A i (σ i) = true := by
        intro h
        apply hall
        rw [List.all_eq_true]
        intro i _; exact h i
      rw [not_forall] at hfalse
      obtain ⟨i, hi⟩ := hfalse
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [matrix01ToInt, hi]
  simp only [hprod]
  have hmem_perm : ∀ σ : Fin n → Fin n,
      σ ∈ PNP.IdealProofSystem.allPermFns n ↔ Function.Bijective σ := fun σ =>
    (PNP.IdealProofSystem.mem_allPermFns_iff_bijective σ).1
  have hnd_perm : (PNP.IdealProofSystem.allPermFns n).Nodup :=
    (PNP.IdealProofSystem.mem_allPermFns_iff_bijective (fun i => i)).2
  have hbij : ((PNP.IdealProofSystem.allPermFns n).filter fun σ =>
      (List.finRange n).all fun i => A i (σ i)).length =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (List.finRange n).all fun i => A i (σ i)).card := by
    have hperm : List.Perm
        ((PNP.IdealProofSystem.allPermFns n).filter fun σ =>
          (List.finRange n).all fun i => A i (σ i))
        (List.map (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            (List.finRange n).all fun i => A i (σ i)).toList) := by
      have hnd2 :
          (List.map (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
              (List.finRange n).all fun i => A i (σ i)).toList).Nodup :=
        (Finset.nodup_toList _).map fun σ₁ σ₂ h => Equiv.ext (congrFun h)
      rw [List.perm_ext_iff_of_nodup (hnd_perm.filter _) hnd2]
      intro σ
      simp only [List.mem_filter, hmem_perm, List.mem_map, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hbij, hall⟩
        refine ⟨Equiv.ofBijective σ hbij, hall, rfl⟩
      · rintro ⟨π, hall, rfl⟩
        exact ⟨π.bijective, hall⟩
    rw [hperm.length_eq, List.length_map, Finset.length_toList]
  have hsum_eq : (∑ σ : Equiv.Perm (Fin n),
        if (List.finRange n).all (fun i => A i (σ i)) then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (List.finRange n).all fun i => A i (σ i)).card : ℤ) := by
    simp [Finset.sum_boole]
  change (((PNP.IdealProofSystem.allPermFns n).filter fun σ =>
      (List.finRange n).all fun i => A i (σ i)).length : ℤ) =
    ∑ σ : Equiv.Perm (Fin n),
      if (List.finRange n).all (fun i => A i (σ i)) then 1 else 0
  rw [hbij, hsum_eq]

/-- Canonical unordered edge slot `{u, v}` (`u < v`) in a simple graph on `Fin n`. -/
abbrev EdgePair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Decidable check whether `e : EdgePair n` is an edge of `G : SimpleGraphSpec n`. -/
def isGraphEdge {n : ℕ} (G : SimpleGraphSpec n) (e : EdgePair n) : Bool :=
  G.adj e.1.1 e.1.2

/-- Two edge slots `e₁, e₂` are vertex-disjoint. -/
def edgePairsDisjoint {n : ℕ} (e₁ e₂ : EdgePair n) : Bool :=
  decide (e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2)

/-- Decidable predicate: `M : Finset (EdgePair n)` is a matching of `G : SimpleGraphSpec n`. -/
def isMatching {n : ℕ} (G : SimpleGraphSpec n) (M : Finset (EdgePair n)) : Prop :=
  (∀ e : EdgePair n, e ∈ M → G.adj e.1.1 e.1.2 = true) ∧
  (∀ e₁ : EdgePair n, e₁ ∈ M → ∀ e₂ : EdgePair n, e₂ ∈ M → e₁ ≠ e₂ → edgePairsDisjoint e₁ e₂ = true)

/-- Decidability of `isMatching G M`. -/
instance instDecidableIsMatching {n : ℕ} (G : SimpleGraphSpec n) (M : Finset (EdgePair n)) :
    Decidable (isMatching G M) := by
  unfold isMatching
  letI : Decidable (∀ e : EdgePair n, e ∈ M → G.adj e.1.1 e.1.2 = true) :=
    Fintype.decidableForallFintype
  letI : Decidable
      (∀ e₁ : EdgePair n, e₁ ∈ M → ∀ e₂ : EdgePair n, e₂ ∈ M →
        e₁ ≠ e₂ → edgePairsDisjoint e₁ e₂ = true) :=
    Fintype.decidableForallFintype
  exact instDecidableAnd

/-- The empty edge set `∅` is always a matching (`O(1)` trivial decision witness). -/
theorem isMatching_empty {n : ℕ} (G : SimpleGraphSpec n) : isMatching G ∅ :=
  ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
   fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- Number of matchings of all sizes (`#ALL-MATCHINGS`) in `G : SimpleGraphSpec n`. -/
def countMatchings {n : ℕ} (G : SimpleGraphSpec n) : ℕ :=
  (Finset.univ.filter fun M : Finset (EdgePair n) => isMatching G M).card

/-- Number of matchings of exact cardinality `k` in `G : SimpleGraphSpec n`. -/
def countMatchingsK {n : ℕ} (G : SimpleGraphSpec n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun M : Finset (EdgePair n) => isMatching G M ∧ M.card = k).card

/-- `#ALL-MATCHINGS` counting problem on simple graphs. -/
def probAllMatchings : CountProblem GraphInst := fun x => countMatchings x.2

/-- Every graph has at least `1` matching (the empty matching `∅`). -/
theorem one_le_countMatchings {n : ℕ} (G : SimpleGraphSpec n) : 1 ≤ countMatchings G := by
  unfold countMatchings
  exact Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMatching_empty G⟩⟩

/-- Bundled instance type for `#PERFECT-MATCHINGS` on even-vertex graphs (`2 * n` vertices). -/
abbrev EvenGraphInst := (n : ℕ) × SimpleGraphSpec (2 * n)

/-- Half-vertex-count size `n` for even-vertex graphs. -/
def evenGraphSize (x : EvenGraphInst) : ℕ := x.1

/-- Number of perfect matchings (`n`-edge matchings on `2 * n` vertices) of `G`. -/
def countPerfMatch {n : ℕ} (G : SimpleGraphSpec (2 * n)) : ℕ :=
  countMatchingsK G n

/-- `#PERFECT-MATCHINGS` counting problem on `2n`-vertex simple graphs. -/
def probPerfMatch : CountProblem EvenGraphInst := fun x => countPerfMatch x.2

/-- Convert a `{0, 1}` matrix `A : Matrix01 n` into its `2n`-vertex bipartite `SimpleGraphSpec`. -/
def matrix01ToBipSimpleGraph {n : ℕ} (A : Matrix01 n) : SimpleGraphSpec (2 * n) :=
  let B : BipGraph n n := ⟨A⟩
  { adj := fun x y => B.toSimpleGraph.adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
    symm := fun x y => B.toSimpleGraph.symm ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
    irrefl := fun x => B.toSimpleGraph.irrefl ⟨x.val, by omega⟩ }

private theorem two_mul_inj_fin {n : ℕ} {A : Matrix01 n} (M : Finset (EdgePair (2 * n)))
    (hM : isMatching (matrix01ToBipSimpleGraph A) M) :
    ∀ e ∈ M, e.1.1.val < n ∧ n ≤ e.1.2.val := by
  intro e he
  have hadj := hM.1 e he
  have hlt := e.2
  dsimp [matrix01ToBipSimpleGraph, BipGraph.toSimpleGraph] at hadj
  by_cases h1 : e.1.1.val < n <;> by_cases h2 : e.1.2.val < n
  · simp [h1, h2] at hadj
  · exact ⟨h1, Nat.le_of_not_lt h2⟩
  · exfalso
    have : e.1.1.val < e.1.2.val := hlt
    omega
  · simp [h1, h2] at hadj

private theorem matching_card_le_half {n : ℕ} {G : SimpleGraphSpec (2 * n)}
    {M : Finset (EdgePair (2 * n))} (hM : isMatching G M) :
    M.card ≤ n := by
  let leftVert : EdgePair (2 * n) → Fin (2 * n) := fun e => e.1.1
  let rightVert : EdgePair (2 * n) → Fin (2 * n) := fun e => e.1.2
  have hinjL : Set.InjOn leftVert M := by
    intro e₁ he1 e₂ he2 h
    by_contra hne
    have hd := hM.2 e₁ he1 e₂ he2 hne
    simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
    exact hd.1 h
  have hinjR : Set.InjOn rightVert M := by
    intro e₁ he1 e₂ he2 h
    by_contra hne
    have hd := hM.2 e₁ he1 e₂ he2 hne
    simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
    exact hd.2.2.2 h
  have hdisj : Disjoint (M.image leftVert) (M.image rightVert) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨e₂, he2, heq⟩ := Finset.mem_image.mp hv2
    by_cases hne : e₁ = e₂
    · subst hne
      have hlt : e₁.1.1 < e₁.1.2 := e₁.2
      dsimp only [leftVert, rightVert] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · have hd := hM.2 e₁ he1 e₂ he2 hne
      simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
      exact hd.2.1 heq.symm
  have hcard : (M.image leftVert ∪ M.image rightVert).card = 2 * M.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjL,
      Finset.card_image_of_injOn hinjR]
    ring
  have hle : (M.image leftVert ∪ M.image rightVert).card ≤ (Finset.univ : Finset (Fin (2 * n))).card :=
    Finset.card_le_univ _
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Every matching `M` of `matrix01ToBipSimpleGraph A` with `M.card = n` induces a bijection
`σ : Fin n → Fin n` with `∀ i, A i (σ i) = true`, and vice versa (`perm01 A = countPerfMatch ...`). -/
theorem perm01_eq_countPerfMatch {n : ℕ} (A : Matrix01 n) :
    perm01 A = countPerfMatch (matrix01ToBipSimpleGraph A) := by
  let G := matrix01ToBipSimpleGraph A
  let edgeOf : (Fin n → Fin n) → Fin n → EdgePair (2 * n) := fun σ i =>
    ⟨(⟨i.val, by omega⟩, ⟨n + (σ i).val, by omega⟩), by
      change i.val < n + (σ i).val; omega⟩
  let matchOf : (Fin n → Fin n) → Finset (EdgePair (2 * n)) := fun σ =>
    Finset.univ.image (edgeOf σ)
  have hedge_inj : ∀ σ, Function.Injective (edgeOf σ) := fun σ i j h => by
    have hv := congrArg (fun e : EdgePair (2 * n) => e.1.1.val) h
    exact Fin.ext hv
  have hmatchOf_card : ∀ σ, (matchOf σ).card = n := fun σ => by
    dsimp [matchOf]
    rw [Finset.card_image_of_injective _ (hedge_inj σ), Finset.card_fin]
  have hmatchOf_inj : ∀ σ₁ σ₂,
      Function.Bijective σ₁ → Function.Bijective σ₂ →
      matchOf σ₁ = matchOf σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ _ _ h
    funext i
    have hmem : edgeOf σ₁ i ∈ matchOf σ₂ := by
      rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hij : i = j := Fin.ext (congrArg (fun e : EdgePair (2 * n) => e.1.1.val) hj).symm
    subst hij
    have hval := congrArg (fun e : EdgePair (2 * n) => e.1.2.val) hj
    dsimp [edgeOf] at hval
    exact Fin.ext (by omega)
  have hnd_perm : (PNP.IdealProofSystem.allPermFns n).Nodup :=
    (PNP.IdealProofSystem.mem_allPermFns_iff_bijective (fun i => i)).2
  have hperm : List.Perm
      (((PNP.IdealProofSystem.allPermFns n).filter fun σ =>
        (List.finRange n).all fun i => A i (σ i)).map matchOf)
      (Finset.univ.filter fun M : Finset (EdgePair (2 * n)) =>
        isMatching G M ∧ M.card = n).toList := by
    have hnd1 : (((PNP.IdealProofSystem.allPermFns n).filter fun σ =>
        (List.finRange n).all fun i => A i (σ i)).map matchOf).Nodup := by
      refine (hnd_perm.filter _).map_on fun σ₁ h1 σ₂ h2 heq => ?_
      rw [List.mem_filter, (PNP.IdealProofSystem.mem_allPermFns_iff_bijective σ₁).1] at h1
      rw [List.mem_filter, (PNP.IdealProofSystem.mem_allPermFns_iff_bijective σ₂).1] at h2
      exact hmatchOf_inj σ₁ σ₂ h1.1 h2.1 heq
    rw [List.perm_ext_iff_of_nodup hnd1 (Finset.nodup_toList _)]
    intro M
    simp only [List.mem_map, List.mem_filter,
      (PNP.IdealProofSystem.mem_allPermFns_iff_bijective _).1,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, ⟨hbij, hall⟩, rfl⟩
      rw [List.all_eq_true] at hall
      refine ⟨⟨?_, ?_⟩, hmatchOf_card σ⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        dsimp only [G, matrix01ToBipSimpleGraph, BipGraph.toSimpleGraph, edgeOf]
        have h1 : i.val < n := i.isLt
        have h2 : ¬ (n + (σ i).val < n) := by omega
        simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left, Fin.eta]
        exact hall i (List.mem_finRange i)
      · intro e₁ he1 e₂ he2 hne
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp he2
        have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
        have hsi : σ i₁ ≠ σ i₂ := fun h => hi (hbij.1 h)
        simp only [edgePairsDisjoint, edgeOf, decide_eq_true_eq, ne_eq, Fin.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact fun h => hi (Fin.ext h)
        · omega
        · omega
        · intro h
          exact hsi (Fin.ext (by omega))
    · rintro ⟨hM, hcard⟩
      have hleft_inj : Set.InjOn (fun e : EdgePair (2 * n) => e.1.1) M := by
        intro e₁ he1 e₂ he2 h
        by_contra hne
        have hd := hM.2 e₁ he1 e₂ he2 hne
        simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
        exact hd.1 h
      have hleft_sub : M.image (fun e : EdgePair (2 * n) => e.1.1) ⊆
          (Finset.univ : Finset (Fin n)).map ⟨fun i => ⟨i.val, by omega⟩,
            fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        have hlt := (two_mul_inj_fin M hM e he).1
        exact Finset.mem_map.mpr ⟨⟨e.1.1.val, hlt⟩, Finset.mem_univ _, rfl⟩
      have hleft_eq : M.image (fun e : EdgePair (2 * n) => e.1.1) =
          (Finset.univ : Finset (Fin n)).map ⟨fun i => ⟨i.val, by omega⟩,
            fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
        refine Finset.eq_of_subset_of_card_le hleft_sub ?_
        rw [Finset.card_image_of_injOn hleft_inj, hcard, Finset.card_map, Finset.card_fin]
      have hex_i : ∀ i : Fin n, ∃ e ∈ M, e.1.1.val = i.val := by
        intro i
        have hi : (⟨i.val, by omega⟩ : Fin (2 * n)) ∈
            M.image (fun e : EdgePair (2 * n) => e.1.1) := by
          rw [hleft_eq]
          exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hi
        exact ⟨e, he, congrArg Fin.val heq⟩
      let pickE : Fin n → EdgePair (2 * n) := fun i =>
        let opt := M.toList.find? fun e => decide (e.1.1.val = i.val)
        match opt with
        | some e => e
        | none =>
            have h0 : 0 < 2 * n := by have hi := i.isLt; omega
            have h1 : 1 < 2 * n := by have hi := i.isLt; omega
            ⟨(⟨0, h0⟩, ⟨1, h1⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩
      have hpickE_spec : ∀ i : Fin n, pickE i ∈ M ∧ (pickE i).1.1.val = i.val := by
        intro i
        obtain ⟨e₀, he₀, hv₀⟩ := hex_i i
        have hsome : ∃ e, M.toList.find? (fun e => decide (e.1.1.val = i.val)) = some e := by
          cases h : M.toList.find? (fun e => decide (e.1.1.val = i.val)) with
          | some e => exact ⟨e, rfl⟩
          | none =>
              exfalso
              have hf := List.find?_eq_none.mp h e₀ (Finset.mem_toList.mpr he₀)
              simp [hv₀] at hf
        obtain ⟨e, he⟩ := hsome
        have hp := List.find?_some he
        have hm := Finset.mem_toList.mp (List.mem_of_find?_eq_some he)
        simp only [decide_eq_true_eq] at hp
        simpa [pickE, he] using And.intro hm hp
      let σ : Fin n → Fin n := fun i =>
        ⟨(pickE i).1.2.val - n, by
          have hlt2 : (pickE i).1.2.val < 2 * n := (pickE i).1.2.isLt
          have hge2 : n ≤ (pickE i).1.2.val := (two_mul_inj_fin M hM (pickE i) (hpickE_spec i).1).2
          omega⟩
      have hσ_inj : Function.Injective σ := by
        intro i₁ i₂ heq
        by_contra hne
        have hpe_ne : pickE i₁ ≠ pickE i₂ := by
          intro h
          have hv := congrArg (fun e : EdgePair (2 * n) => e.1.1.val) h
          rw [(hpickE_spec i₁).2, (hpickE_spec i₂).2] at hv
          exact hne (Fin.ext hv)
        have hd := hM.2 (pickE i₁) (hpickE_spec i₁).1 (pickE i₂) (hpickE_spec i₂).1 hpe_ne
        simp only [edgePairsDisjoint, decide_eq_true_eq] at hd
        have h1 := (two_mul_inj_fin M hM (pickE i₁) (hpickE_spec i₁).1).2
        have h2 := (two_mul_inj_fin M hM (pickE i₂) (hpickE_spec i₂).1).2
        have hval := congrArg Fin.val heq
        dsimp [σ] at hval
        exact hd.2.2.2 (Fin.ext (by omega))
      have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
      have hσ_all : (List.finRange n).all (fun i => A i (σ i)) = true := by
        rw [List.all_eq_true]
        intro i _
        have hadj := hM.1 (pickE i) (hpickE_spec i).1
        dsimp [G, matrix01ToBipSimpleGraph, BipGraph.toSimpleGraph] at hadj
        have h1 : (pickE i).1.1.val < n := (two_mul_inj_fin M hM _ (hpickE_spec i).1).1
        have h2 : ¬ ((pickE i).1.2.val < n) := by
          have := (two_mul_inj_fin M hM _ (hpickE_spec i).1).2; omega
        simp only [h1, ↓reduceDIte, h2] at hadj
        have hv1 : (⟨(pickE i).1.1.val, h1⟩ : Fin n) = i := Fin.ext (hpickE_spec i).2
        have hv2 : (⟨(pickE i).1.2.val - n, by omega⟩ : Fin n) = σ i := rfl
        rw [hv1, hv2] at hadj
        exact hadj
      refine ⟨σ, ⟨hσ_bij, hσ_all⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        have hpe := (hpickE_spec i).1
        have h2 := (two_mul_inj_fin M hM (pickE i) hpe).2
        have heq_e : edgeOf σ i = pickE i := by
          apply Subtype.ext
          ext
          · dsimp [edgeOf]; exact (hpickE_spec i).2.symm
          · dsimp [edgeOf, σ]; omega
        rwa [heq_e]
      · rw [hcard, hmatchOf_card σ]
  unfold perm01 countPerfMatch countMatchingsK
  rw [← List.length_map matchOf, hperm.length_eq, Finset.length_toList]

/-- Parsimonious reduction `#01-PERMANENT ≤_pars^p #PERFECT-MATCHINGS`. -/
def perm01_to_perfMatch_pars :
    ParsimoniousRed matrix01Size evenGraphSize probPerm01 probPerfMatch where
  map x := ⟨x.1, matrix01ToBipSimpleGraph x.2⟩
  count_eq x := perm01_eq_countPerfMatch x.2
  c := 1
  k := 1
  size_le x := by
    simp only [evenGraphSize, matrix01Size, one_mul, pow_one]
    exact Nat.le_add_right _ 2

/-! ### Part 3D: `#ST-CONNECTEDNESS` (`#STConn`), BFS Reachability, & Cutsets -/

/-- Bundled instance type for `#ST-CONNECTEDNESS`: `(n, G, s, t)`. -/
structure STGraphInst : Type where
  -- Number of vertices.
  n : ℕ
  -- Simple undirected host graph.
  G : SimpleGraphSpec n
  -- Source terminal `s`.
  s : Fin n
  -- Sink terminal `t`.
  t : Fin n

/-- Input vertex-count size for `#ST-CONNECTEDNESS`. -/
def stGraphSize (x : STGraphInst) : ℕ := x.n

/-- Reachability relation in `G` restricted to edge subset `E : Finset (EdgePair n)` via
`Relation.ReflTransGen`. -/
def SubgraphReach {n : ℕ} (E : Finset (EdgePair n)) (s t : Fin n) : Prop :=
  Relation.ReflTransGen
    (fun u v : Fin n =>
      ∃ e ∈ E, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)) s t

/-- One breadth-first reachability expansion step over an arbitrary symmetric/Boolean relation `adj`. -/
def bfsStep {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter fun v => (List.finRange n).any fun u => decide (u ∈ S) && adj u v

/-- Computable `k`-step BFS reachable vertex set from `s`. -/
def bfsReachSet {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Fin n) : ℕ → Finset (Fin n)
  | 0 => {s}
  | k + 1 => bfsStep adj (bfsReachSet adj s k)

/-- Computable `n`-step BFS `s-t` reachability predicate. -/
def bfsReach {n : ℕ} (adj : Fin n → Fin n → Bool) (s t : Fin n) : Bool :=
  decide (t ∈ bfsReachSet adj s n)

private theorem subset_bfsStep {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    S ⊆ bfsStep adj S :=
  Finset.subset_union_left

private theorem bfsReachSet_mono {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Fin n) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → bfsReachSet adj s k₁ ⊆ bfsReachSet adj s k₂ := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (subset_bfsStep adj _)

private theorem bfsReachSet_stable {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Fin n) :
    bfsStep adj (bfsReachSet adj s n) = bfsReachSet adj s n := by
  by_contra hne
  have hstrict : ∀ k ≤ n, bfsReachSet adj s k ⊂ bfsReachSet adj s (k + 1) := by
    intro k hk
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨subset_bfsStep adj _, fun heq => hne ?_⟩
    have hconst : ∀ m, bfsReachSet adj s (k + m) = bfsReachSet adj s k := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
          change bfsStep adj (bfsReachSet adj s (k + m)) = bfsReachSet adj s k
          rw [ihm]
          exact heq.symm
    have hn1 := hconst (n - k)
    have hn2 := hconst (n - k + 1)
    have hadd : k + (n - k) = n := Nat.add_sub_of_le hk
    rw [hadd] at hn1
    change bfsStep adj (bfsReachSet adj s (k + (n - k))) = bfsReachSet adj s k at hn2
    rw [hadd, hn1] at hn2
    rw [hn1, hn2]
  have hcard : ∀ k ≤ n + 1, k + 1 ≤ (bfsReachSet adj s k).card := by
    intro k hk
    induction k with
    | zero => simp [bfsReachSet]
    | succ k ih =>
        have hlt := Finset.card_lt_card (hstrict k (by omega))
        have ihk := ih (by omega)
        omega
  have hle_univ : (bfsReachSet adj s (n + 1)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (bfsReachSet adj s (n + 1))
  have hbig := hcard (n + 1) (le_refl _)
  omega

/-- Exact equivalence between computable `n`-step BFS `bfsReach adj s t = true` and transitive
reachability `Relation.ReflTransGen (fun u v => adj u v = true) s t`. -/
theorem bfsReach_iff_reflTransGen {n : ℕ} (adj : Fin n → Fin n → Bool) (s t : Fin n) :
    bfsReach adj s t = true ↔ Relation.ReflTransGen (fun u v => adj u v = true) s t := by
  constructor
  · intro h
    rw [bfsReach, decide_eq_true_eq] at h
    have hinv : ∀ k, ∀ v ∈ bfsReachSet adj s k,
        Relation.ReflTransGen (fun u v => adj u v = true) s v := by
      intro k
      induction k with
      | zero =>
          intro v hv
          rw [bfsReachSet, Finset.mem_singleton] at hv
          subst hv
          exact Relation.ReflTransGen.refl
      | succ k ih =>
          intro v hv
          rw [bfsReachSet, bfsStep, Finset.mem_union] at hv
          rcases hv with hv | hv
          · exact ih v hv
          · rw [Finset.mem_filter] at hv
            obtain ⟨_, hany⟩ := hv
            rw [List.any_eq_true] at hany
            obtain ⟨u, _, hu⟩ := hany
            rw [Bool.and_eq_true, decide_eq_true_eq] at hu
            exact Relation.ReflTransGen.tail (ih u hu.1) hu.2
    exact hinv n t h
  · intro h
    rw [bfsReach, decide_eq_true_eq]
    have hstab := bfsReachSet_stable adj s
    have hs : s ∈ bfsReachSet adj s n :=
      bfsReachSet_mono adj s (Nat.zero_le n) (Finset.mem_singleton_self s)
    induction h with
    | refl => exact hs
    | @tail b _ _ huv ih =>
        rw [← hstab]
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [List.any_eq_true]
        refine ⟨b, List.mem_finRange b, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨ih, huv⟩

/-- Undirected adjacency function induced by an edge subset `E : Finset (EdgePair n)`. -/
def edgeSetAdj {n : ℕ} (E : Finset (EdgePair n)) (u v : Fin n) : Bool :=
  if h : u < v then decide (⟨(u, v), h⟩ ∈ E)
  else if h' : v < u then decide (⟨(v, u), h'⟩ ∈ E)
  else false

/-- `edgeSetAdj E u v = true` iff an edge connecting `u` and `v` belongs to `E`. -/
theorem edgeSetAdj_eq_true_iff {n : ℕ} (E : Finset (EdgePair n)) (u v : Fin n) :
    edgeSetAdj E u v = true ↔
      ∃ e ∈ E, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) := by
  unfold edgeSetAdj
  by_cases h : u < v
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro hm; exact ⟨⟨(u, v), h⟩, hm, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨h1, h2⟩⟩
      · exact he
      · exfalso; exact lt_asymm h (h1 ▸ h2 ▸ e.2)
  · by_cases h' : v < u
    · simp only [h, ↓reduceDIte, h', decide_eq_true_eq]
      constructor
      · intro hm; exact ⟨⟨(v, u), h'⟩, hm, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨rfl, rfl⟩⟩
        · exfalso; exact lt_asymm h' (h1 ▸ h2 ▸ e.2)
        · exact he
    · have heq : u = v := le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)
      subst heq
      simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨e, _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · exact lt_irrefl _ (h2 ▸ e.2)
      · exact lt_irrefl _ (h2 ▸ e.2)

/-- Decidable reachability check `stReachable E s t` via computable BFS. -/
def stReachable {n : ℕ} (E : Finset (EdgePair n)) (s t : Fin n) : Bool :=
  bfsReach (edgeSetAdj E) s t

/-- `stReachable E s t = true` if and only if `SubgraphReach E s t`. -/
theorem stReachable_iff_subgraphReach {n : ℕ} (E : Finset (EdgePair n)) (s t : Fin n) :
    stReachable E s t = true ↔ SubgraphReach E s t := by
  unfold stReachable SubgraphReach
  rw [bfsReach_iff_reflTransGen]
  have hrel : (fun u v => edgeSetAdj E u v = true) =
      (fun u v : Fin n => ∃ e ∈ E, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)) := by
    funext u v
    exact propext (edgeSetAdj_eq_true_iff E u v)
  rw [hrel]

/-- **Cutset Characterization of Non-Reachability (`not_subgraphReach_iff_exists_cut`):**
`s` cannot reach `t` in edge set `E` iff there exists an `s-t` vertex partition `S` with `s ∈ S`,
`t ∉ S`, and no edge of `E` crossing between `S` and `Sᶜ`. -/
theorem not_subgraphReach_iff_exists_cut {n : ℕ} (E : Finset (EdgePair n)) (s t : Fin n) :
    ¬ SubgraphReach E s t ↔
      ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧
        ∀ e ∈ E, ¬ (e.1.1 ∈ S ∧ e.1.2 ∉ S) ∧ ¬ (e.1.2 ∈ S ∧ e.1.1 ∉ S) := by
  constructor
  · intro hnot
    let S := bfsReachSet (edgeSetAdj E) s n
    have hs : s ∈ S := bfsReachSet_mono (edgeSetAdj E) s (Nat.zero_le n) (Finset.mem_singleton_self s)
    have ht : t ∉ S := by
      intro ht
      apply hnot
      exact (stReachable_iff_subgraphReach E s t).mp (decide_eq_true ht)
    refine ⟨S, hs, ht, fun e he => ?_⟩
    have hstab := bfsReachSet_stable (edgeSetAdj E) s
    constructor
    · rintro ⟨h1, h2⟩
      apply h2
      dsimp only [S]
      rw [← hstab]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [List.any_eq_true]
      refine ⟨e.1.1, List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, (edgeSetAdj_eq_true_iff E e.1.1 e.1.2).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨h1, h2⟩
      apply h2
      dsimp only [S]
      rw [← hstab]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [List.any_eq_true]
      refine ⟨e.1.2, List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, (edgeSetAdj_eq_true_iff E e.1.2 e.1.1).mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨S, hs, ht, hno⟩ hr
    have hreach_mem : ∀ v : Fin n, SubgraphReach E s v → v ∈ S := by
      intro v hv
      induction hv with
      | refl => exact hs
      | tail _ hstep ih =>
          obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
          · by_contra hmem; exact (hno e he).1 ⟨ih, hmem⟩
          · by_contra hmem; exact (hno e he).2 ⟨ih, hmem⟩
    exact ht (hreach_mem t hr)

/-- The active edge set `activeEdges G` of a simple graph `G : SimpleGraphSpec n`. -/
def activeEdges {n : ℕ} (G : SimpleGraphSpec n) : Finset (EdgePair n) :=
  Finset.univ.filter fun e => G.adj e.1.1 e.1.2

/-- Exact count `#ST-CONNECTEDNESS(G, s, t)`: number of spanning subgraphs `E ⊆ activeEdges G` in
which `s` reaches `t`. -/
def countSTConn {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) : ℕ :=
  ((activeEdges G).powerset.filter fun E => stReachable E s t).card

/-- Complement count `#ST-DISCONNECTEDNESS(G, s, t) = 2^{|E(G)|} - #ST-CONNECTEDNESS(G, s, t)`. -/
def countSTDisconn {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) : ℕ :=
  ((activeEdges G).powerset.filter fun E => !stReachable E s t).card

/-- Exact partition identity `countSTConn + countSTDisconn = 2 ^ |E(G)|`. -/
theorem countSTConn_add_countSTDisconn {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) :
    countSTConn G s t + countSTDisconn G s t = 2 ^ (activeEdges G).card := by
  unfold countSTConn countSTDisconn
  have hpart := Finset.card_filter_add_card_filter_not (s := (activeEdges G).powerset)
    (p := fun E => stReachable E s t = true)
  simpa [Finset.card_powerset, Bool.not_eq_true'] using hpart

/-- `#ST-CONNECTEDNESS` counting problem. -/
def probSTConn : CountProblem STGraphInst := fun x => countSTConn x.G x.s x.t

/-- Exact two-terminal network reliability of `(G, s, t)` at independent edge probability `p = 1/2`. -/
def stReliabilityHalf {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) : ℚ :=
  (countSTConn G s t : ℚ) / (2 : ℚ) ^ (activeEdges G).card

/-- Denominator-cleared identity: `2 ^ |E(G)| * stReliabilityHalf G s t = countSTConn G s t`. -/
theorem stReliability_denom_cleared {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) :
    (2 : ℚ) ^ (activeEdges G).card * stReliabilityHalf G s t = (countSTConn G s t : ℚ) := by
  unfold stReliabilityHalf
  have hne : (2 : ℚ) ^ (activeEdges G).card ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_div_cancel₀ _ hne

/-- `O(n^3)` host-graph `s-t` reachability decision procedure (`stReachable (activeEdges G) s t`). -/
def decideSTReachable {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) : Bool :=
  stReachable (activeEdges G) s t

/-- Correctness of `decideSTReachable`: holds iff `s` reaches `t` via edges of `G`. -/
theorem decideSTReachable_iff {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n) :
    decideSTReachable G s t = true ↔
      Relation.ReflTransGen (fun u v : Fin n => G.adj u v = true) s t := by
  unfold decideSTReachable
  rw [stReachable_iff_subgraphReach]
  have hrel :
      (fun u v : Fin n =>
        ∃ e ∈ activeEdges G, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)) =
      (fun u v : Fin n => G.adj u v = true) := by
    funext u v
    apply propext
    constructor
    · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (Finset.mem_filter.mp he).2
      · rw [G.symm]; exact (Finset.mem_filter.mp he).2
    · intro huv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · refine ⟨⟨(u, v), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rw [G.irrefl] at huv; cases huv
      · refine ⟨⟨(v, u), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [G.symm]; exact huv
  dsimp only [SubgraphReach]
  rw [hrel]

end ConcreteProblems

end PNP.Val79CountingReductionCore
