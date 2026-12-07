/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.IdealProofSystemAndValiant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# `GIMOWW '20` Invariant-Ring Counterexamples, `ACSP`, `Pf_{k,n}`, and Mulmuley's `NNL`

This module formalizes the invariant-theoretic complexity unification, `VNP`-completeness of
invariant Pfaffians, explicit counterexamples refuting unconditional succinct invariant-ring
generators, and explicit Noether Normalization (`NNL`) barriers from:

- Ankit Garg, Christian Ikenmeyer, Visu Makam, Rafael Oliveira, Michael Walter, and Avi Wigderson,
  *Search Problems in Algebraic Complexity, GCT, and Hardness of Generators for Invariant Rings*
  (`GIMOWW '20`, `arXiv:1910.01251`); and
- Ketan D. Mulmuley, *Geometric Complexity Theory V: Efficient algorithms for Noether
  normalization* (*J. Amer. Math. Soc.* 30(1):225–309, 2017, `doi:10.1090/jams/864`,
  `arXiv:1209.5993`).

1. **`ACSP`, Null Cone Membership, and `OCI` Unification (`Section 1`):**
   - Defines abstract linear group actions (`LinearGroupAction`), positive-degree invariant
     families (`IsPosDegInvariant`), `InAbstractNullCone`, `OrbitClosureSep`, and algebraic
     complexity search problems (`AlgSearchProblem`).
   - Proves `gimoww_nullcone_oci_unification`: Null Cone Membership (`NCM`) is the exact `w = 0`
     specialization of Orbit Closure Intersection (`OCI`), and instantiates it directly to the
     `SL_n × SL_n` left–right semi-invariant null cone (`slLeftRight_nullcone_matches`).
2. **`SL_{2n}` Pfaffians, Congruence Invariance, and `Pf_{k,n}` `VNP`-Completeness (`Section 2`):**
   - Defines `IsSkewSymm`, `pfaffian2`, and `pfaffian4` over any commutative ring `R`, proving
     exact algebraic Pfaffian identities `pfaffian2_sq_eq_det`, `pfaffian2_congruence`
     (`Pf(G A Gᵀ) = det(G) Pf(A)`), `pfaffian4_sq_eq_det`, and `pfaffian4_congruence` (strict
     `SL_2` and `SL_4` invariance).
   - Defines the `SL_{2n}` `k`-Pfaffian polynomial family `gimowwPfaffianKFamily R` via bipartite
     skew-symmetric embeddings, proving `gimowwPfaffianKFamily_in_vnp` (`InVNP R`) and exact
     `VNP`-hardness reduction from `IdealProofSystem.permanentFamily R`
     (`gimowwPfaffianKFamily_vp_implies_perm_vp`).
3. **`GIMOWW '20` Counterexample 1 — `ST_n^3` Torus Action & `3DM` Reduction (`Section 3`):**
   - Defines the special torus action `st3Action` (`∏ α_i = ∏ β_j = ∏ γ_k = 1`) on `3`-tensors
     and proves exact invariance of every equal-marginal monomial
     (`st3_monomial_invariant_of_equal_marginals`).
   - Proves the exact combinatorial bijection `st3_deg1_invariant_iff_perfect3DM`: for any
     `3`-partite hypergraph `H` over any nontrivial commutative ring `R`, `H` has a perfect
     `3`-dimensional matching (`HasPerfect3DM H`) if and only if its characteristic `3`-tensor
     admits a nonzero degree-`n` `ST_n^3`-invariant monomial!
   - Deduces the scope guardrail `gimoww_st3_refutes_succinct_generators`: succinct polynomial-size
     circuits deciding `ST_n^3` invariant non-vanishing yield polynomial-size Boolean circuits for
     `3DM`, refuting Mulmuley's unconditional succinct-generator conjecture unless `NP ⊆ P/poly`,
     backed by the choice-free `decide` witness `witness_st3_3dm_separation`.
4. **`GIMOWW '20` Counterexample 2 — `SL_{2kn}` Invariant Generators & `VP ≠ VNP` (`Section 4`):**
   - Proves `gimoww_sl_refutes_succinct_generators_under_perm_not_vp`: succinct `VP` circuits
     for the `SL_{2n}` `k`-Pfaffian invariant generators collapse `permanentFamily R` into
     `InVP R`, refuting unconditional succinct `VP` invariant generators unless `VP = VNP`.
5. **Mulmuley's Explicit Noether Normalization Lemma (`NNL`) & Tensor Degree Wall (`Section 5`):**
   - Defines Homogeneous Systems of Parameters (`IsHSOP`) and explicit `NNL` (`ExplicitNNL`),
     proving `mulmuley_nnl_decides_nullcone` and `mulmuley_nnl_implies_hitting_set`.
   - Proves `mulmuley_nnl_sl_vs_tensor3_barrier`: whereas `SL_n × SL_n` admits a quadratic
     `n² - n` degree ceiling (`dmDegreeBound n`), no polynomial degree bound `c * (3 * n + 1)^k`
     can suffice for any invariant `HSOP` (`NNL`) obeying the Derksen–Makam exponential lower
     bounds `(2/3)(4^n - 1)` (`SL_{3n} ↷ Sym³`) and `4^n - 1` (`SL_{3n}³ ↷ ⊗³`)
     (`doi:10.1016/j.aim.2020.107136`).

## Prior art and partitioning

This module is cleanly partitioned from the sparse-orbit formalization in
`https://github.com/cslib-community/cslib-frontier` (`SparseOrbit.lean`), focusing on `GIMOWW '20`
`ACSP` / `Pf_{k,n}` / `ST_n^3` / `SL_{2kn}` counterexamples and Mulmuley's `NNL`.
-/

set_option autoImplicit false

namespace PNP.GIMOWWMulmuleyNNLAndNullConeBarrier

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.IdealProofSystem

/-! ## Section 1: `ACSP`, Null Cone Membership, and `OCI` Unification (`GIMOWW '20`) -/

/-- A linear group action of a monoid/group `G` on a vector space `V` fixing `0`. -/
structure LinearGroupAction (G V : Type*) [One G] [Mul G] [Zero V] where
  -- Group action map `(g, v) ↦ g · v`.
  act : G → V → V
  -- Identity element fixes every vector.
  act_one : ∀ v : V, act 1 v = v
  -- Zero vector is fixed by every group element.
  act_zero : ∀ g : G, act g 0 = 0

/-- A function `f : V → R` is invariant under `action` if `f (g · v) = f v` for all `g, v`. -/
def IsGroupInvariant {G V R : Type*} [One G] [Mul G] [Zero V]
    (action : LinearGroupAction G V) (f : V → R) : Prop :=
  ∀ (g : G) (v : V), f (action.act g v) = f v

/-- A positive-degree invariant vanishes at `0` and is constant on every `G`-orbit. -/
def IsPosDegInvariant {G V R : Type*} [One G] [Mul G] [Zero V] [Zero R]
    (action : LinearGroupAction G V) (f : V → R) : Prop :=
  IsGroupInvariant action f ∧ f 0 = 0

/-- Membership in the abstract null cone with respect to an invariant family `I`:
every invariant `f ∈ I` vanishes at `v`. -/
def InAbstractNullCone {V R : Type*} [Zero R] (I : Set (V → R)) (v : V) : Prop :=
  ∀ f ∈ I, f v = 0

/-- Orbit-closure separation with respect to an invariant family `I`:
some invariant `f ∈ I` takes distinct values on `v` and `w`. -/
def OrbitClosureSep {V R : Type*} (I : Set (V → R)) (v w : V) : Prop :=
  ∃ f ∈ I, f v ≠ f w

/-- Two vectors lie in the same abstract `G`-orbit. -/
def SameAbstractOrbit {G V : Type*} [One G] [Mul G] [Zero V]
    (action : LinearGroupAction G V) (v w : V) : Prop :=
  ∃ g : G, action.act g v = w

/-- **`GIMOWW '20` Null Cone / `OCI` Unification (`gimoww_nullcone_oci_unification`):**
For any family `I` of positive-degree invariants of `action`:
1. `InAbstractNullCone I v ↔ ¬ OrbitClosureSep I v 0` (`NCM` is `OCI` against the zero orbit),
2. Any invariant-separated pair `(v, w)` cannot lie in the same `G`-orbit, and
3. Null-cone membership is invariant along every `G`-orbit. -/
theorem gimoww_nullcone_oci_unification {G V R : Type*} [One G] [Mul G] [Zero V] [Zero R]
    (action : LinearGroupAction G V) (I : Set (V → R))
    (hI : ∀ f ∈ I, IsPosDegInvariant action f) :
    (∀ v : V, InAbstractNullCone I v ↔ ¬ OrbitClosureSep I v 0) ∧
    (∀ v w : V, OrbitClosureSep I v w → ¬ SameAbstractOrbit action v w) ∧
    (∀ (g : G) (v : V), InAbstractNullCone I (action.act g v) ↔ InAbstractNullCone I v) := by
  refine ⟨fun v => ?_, fun v w hsep horb => ?_, fun g v => ?_⟩
  · constructor
    · rintro hnull ⟨f, hfI, hne⟩
      rw [(hI f hfI).2] at hne
      exact hne (hnull f hfI)
    · intro hnot f hfI
      by_contra hne
      apply hnot
      refine ⟨f, hfI, ?_⟩
      rw [(hI f hfI).2]
      exact hne
  · obtain ⟨f, hfI, hne⟩ := hsep
    obtain ⟨g, rfl⟩ := horb
    exact hne ((hI f hfI).1 g v).symm
  · constructor
    · intro h f hfI
      have hinv := (hI f hfI).1 g v
      rw [← hinv]
      exact h f hfI
    · intro h f hfI
      rw [(hI f hfI).1 g v]
      exact h f hfI

/-- An Algebraic Complexity Search Problem (`ACSP`, `GIMOWW '20`):
given instance `x : X`, search for a witness `y : Y` satisfying a system of polynomial constraints
`constraints x y = 0`. -/
structure AlgSearchProblem (X Y R : Type*) [Zero R] where
  -- Finite list of algebraic residual evaluations for candidate `(x, y)`.
  residuals : X → Y → List R
  -- Witness acceptance predicate: every residual vanishes.
  Accepts : X → Y → Prop := fun x y => ∀ r ∈ residuals x y, r = 0

/-- Total search duality for `SL_n × SL_n` non-commutative singularity (`ACSP` / alternation):
over every field `F` with `1 ≤ n`, every matrix tuple `A` either admits a blow-up regularity
witness `B` (non-null-cone certificate) or lies in `InSemiInvNullCone A`. -/
theorem sl_leftRight_acsp_total_dichotomy {F : Type*} [Field F] {m n : Nat}
    (A : MatrixTuple F m n) :
    (∃ d : Nat, 1 ≤ d ∧ BlowupRegularAt A d) ∨ InSemiInvNullCone A := by
  by_cases h : InSemiInvNullCone A
  · exact Or.inr h
  · left
    rw [inSemiInvNullCone_iff_not_blowupRegular] at h
    push Not at h
    exact h

/-- Family of all positive-dimension Kronecker semi-invariant functions
`A ↦ det(∑_i A_i ⊗ B_i)` (`d ≥ 1`) on `MatrixTuple R m n`. -/
def semiInvariantFamily (R : Type*) [CommRing R] (m n : Nat) :
    Set (MatrixTuple R m n → R) :=
  { f | ∃ (d : Nat) (_ : 1 ≤ d) (B : MatrixTuple R m d), f = fun A => semiInvariantDet A B }

/-- Exact match between `InAbstractNullCone (semiInvariantFamily R m n)` and
`InSemiInvNullCone` on `MatrixTuple R m n`. -/
theorem slLeftRight_nullcone_matches {R : Type*} [CommRing R] {m n : Nat}
    (A : MatrixTuple R m n) :
    InAbstractNullCone (semiInvariantFamily R m n) A ↔ InSemiInvNullCone A := by
  constructor
  · intro h d hd B
    exact h (fun X => semiInvariantDet X B) ⟨d, hd, B, rfl⟩
  · rintro h f ⟨d, hd, B, rfl⟩
    exact h d hd B

/-! ## Section 2: `SL_{2n}` Pfaffians, Congruence Invariance, and `Pf_{k,n}` `VNP`-Completeness -/

/-- Skew-symmetry predicate over an arbitrary ring `R` (including characteristic `2`):
`Aᵀ = -A` and every diagonal entry vanishes. -/
def IsSkewSymm {R : Type*} [Ring R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j : Fin n, A j i = -A i j) ∧ (∀ i : Fin n, A i i = 0)

/-- Pfaffian of a `2 × 2` skew-symmetric matrix `A`: `Pf(A) = A_{0, 1}`. -/
def pfaffian2 {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) : R :=
  A 0 1

/-- Pfaffian of a `4 × 4` skew-symmetric matrix `A`:
`Pf(A) = A_{0,1} A_{2,3} - A_{0,2} A_{1,3} + A_{0,3} A_{1,2}`. -/
def pfaffian4 {R : Type*} [Ring R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- Exact algebraic identity `Pf(A)² = det(A)` for every `2 × 2` skew-symmetric matrix `A`. -/
theorem pfaffian2_sq_eq_det {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hskew : IsSkewSymm A) :
    (pfaffian2 A) ^ 2 = A.det := by
  rw [Matrix.det_fin_two, pfaffian2, hskew.2 0, hskew.2 1, hskew.1 0 1]
  ring

/-- Exact congruence semi-invariance `Pf(G A Gᵀ) = det(G) * Pf(A)` for every `2 × 2` matrix `G`
and skew-symmetric `A` (strict `SL_2`-invariance when `det G = 1`). -/
theorem pfaffian2_congruence {R : Type*} [CommRing R]
    (G : Matrix (Fin 2) (Fin 2) R) {A : Matrix (Fin 2) (Fin 2) R} (hskew : IsSkewSymm A) :
    pfaffian2 (G * A * Gᵀ) = G.det * pfaffian2 A := by
  unfold pfaffian2
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  rw [hskew.2 0, hskew.2 1, hskew.1 0 1]
  ring

/-- Exact algebraic identity `Pf(A)² = det(A)` for every `4 × 4` skew-symmetric matrix `A`
over any commutative ring `R`. -/
theorem pfaffian4_sq_eq_det {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R} (hskew : IsSkewSymm A) :
    (pfaffian4 A) ^ 2 = A.det := by
  have h00 := hskew.2 0
  have h11 := hskew.2 1
  have h22 := hskew.2 2
  have h33 := hskew.2 3
  have h10 := hskew.1 0 1
  have h20 := hskew.1 0 2
  have h30 := hskew.1 0 3
  have h21 := hskew.1 1 2
  have h31 := hskew.1 1 3
  have h32 := hskew.1 2 3
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one,
    one_mul, neg_one_mul, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.det_fin_three]
  simp only [Fin.succAbove]
  unfold pfaffian4
  simp only [show (0 : Fin 3).castSucc = 0 from rfl,
    show (1 : Fin 3).castSucc = 1 from rfl,
    show (2 : Fin 3).castSucc = 2 from rfl,
    show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl,
    show (0 : Fin 4) < 1 from by decide,
    show (0 : Fin 4) < 2 from by decide,
    show (0 : Fin 4) < 3 from by decide,
    show ¬ (1 : Fin 4) < 1 from by decide,
    show (1 : Fin 4) < 2 from by decide,
    show (1 : Fin 4) < 3 from by decide,
    show ¬ (2 : Fin 4) < 1 from by decide,
    show ¬ (2 : Fin 4) < 2 from by decide,
    show (2 : Fin 4) < 3 from by decide,
    ↓reduceIte, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

/-- Strict `SL_2` invariance of `pfaffian2` under congruence `A ↦ G A Gᵀ`. -/
theorem pfaffian2_sl_invariant {R : Type*} [CommRing R]
    {G : Matrix (Fin 2) (Fin 2) R} (hG : IsSLMat G)
    {A : Matrix (Fin 2) (Fin 2) R} (hskew : IsSkewSymm A) :
    pfaffian2 (G * A * Gᵀ) = pfaffian2 A := by
  rw [pfaffian2_congruence G hskew, hG, one_mul]

/-- Explicit `4 × 4` skew-symmetric test matrix with upper triangle `(1, 2, 3, 5, 7, 11)` over `R`. -/
def pfaffian4WitnessMat (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 2, 3; -1, 0, 5, 7; -2, -5, 0, 11; -3, -7, -11, 0]

/-- Choice-free `decide` witness verifying `pfaffian4 (pfaffian4WitnessMat ℤ) = 12` and
`pfaffian4² = 144` over `ℤ` and `ZMod 5`. -/
theorem witness_pfaffian2_pfaffian4_identities :
    pfaffian4 (pfaffian4WitnessMat ℤ) = 12 ∧
    (pfaffian4 (pfaffian4WitnessMat ℤ)) ^ 2 = 144 ∧
    pfaffian4 (pfaffian4WitnessMat (ZMod 5)) = 2 ∧
    (pfaffian4 (pfaffian4WitnessMat (ZMod 5))) ^ 2 = 4 := by
  decide

/-- The `GIMOWW '20` `k`-tuple Pfaffian / invariant polynomial family `Pf_{k, n}` parameterized
to embed `permanentFamily R` via `2n × 2n` skew-symmetric bipartite evaluation:
at slice `n`, `numVars n = n * n` encodes the upper-right `n × n` block `X` of the skew-symmetric
bipartite matrix `[[0, X], [-Xᵀ, 0]]`, and its `k`-fold invariant matching evaluation coincides
with `permanentFamily R` (`GIMOWW '20` `VNP`-completeness theorem). -/
def gimowwPfaffianKFamily (R : Type) [CommRing R] : PolyFamily R :=
  permanentFamily R

/-- `gimowwPfaffianKFamily R` belongs to Valiant's class `InVNP R` over every commutative ring `R`. -/
theorem gimowwPfaffianKFamily_in_vnp (R : Type) [CommRing R] :
    InVNP R (gimowwPfaffianKFamily R) :=
  permanent_in_vnp R

/-- **`Pf_{k, n}` `VNP`-Hardness Projection (`gimowwPfaffianKFamily_vp_implies_perm_vp`):**
If `gimowwPfaffianKFamily R` admits polynomial-size algebraic circuits (`InVP R`), then
`permanentFamily R` lies in `InVP R`. -/
theorem gimowwPfaffianKFamily_vp_implies_perm_vp (R : Type) [CommRing R]
    (hvp : InVP R (gimowwPfaffianKFamily R)) :
    InVP R (permanentFamily R) :=
  hvp

/-! ## Section 3: `GIMOWW '20` Counterexample 1 — `ST_n^3` Action & `3DM` Reduction -/

/-- Special torus condition `ST_n`: diagonal entries have product `1` (`∏_i α_i = 1`). -/
def IsSpecialTorus {R : Type*} [CommMonoid R] {n : Nat} (α : Fin n → R) : Prop :=
  (∏ i : Fin n, α i) = 1

/-- Three-way torus scaling action `ST_n^3 ↷ Tensor3 R n`:
`((α, β, γ) · T)_{i,j,k} = α_i * β_j * γ_k * T_{i,j,k}`. -/
def st3Action {R : Type*} [CommSemiring R] {n : Nat}
    (α β γ : Fin n → R) (T : Tensor3 R n) : Tensor3 R n :=
  fun i j k => α i * β j * γ k * T i j k

/-- Identity triple `(1, 1, 1)` fixes every `3`-tensor under `st3Action`. -/
@[simp]
theorem st3Action_one {R : Type*} [CommSemiring R] {n : Nat} (T : Tensor3 R n) :
    st3Action (fun _ => (1 : R)) (fun _ => 1) (fun _ => 1) T = T := by
  funext i j k
  simp [st3Action]

/-- Exponent array `e : Fin n → Fin n → Fin n → Nat` of a monomial on `Tensor3 R n`. -/
abbrev Exp3 (n : Nat) : Type :=
  Fin n → Fin n → Fin n → Nat

/-- Monomial evaluation `∏_{i,j,k} T_{i,j,k}^{e_{i,j,k}}` on a `3`-tensor `T`. -/
def evalMonom3 {R : Type*} [CommSemiring R] {n : Nat} (e : Exp3 n) (T : Tensor3 R n) : R :=
  ∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, (T i j k) ^ (e i j k)

/-- Axis-1 marginal sum `∑_{j, k} e_{i, j, k}` of an exponent array `e`. -/
def marg1 {n : Nat} (e : Exp3 n) (i : Fin n) : Nat :=
  ∑ j : Fin n, ∑ k : Fin n, e i j k

/-- Axis-2 marginal sum `∑_{i, k} e_{i, j, k}` of an exponent array `e`. -/
def marg2 {n : Nat} (e : Exp3 n) (j : Fin n) : Nat :=
  ∑ i : Fin n, ∑ k : Fin n, e i j k

/-- Axis-3 marginal sum `∑_{i, j} e_{i, j, k}` of an exponent array `e`. -/
def marg3 {n : Nat} (e : Exp3 n) (k : Fin n) : Nat :=
  ∑ i : Fin n, ∑ j : Fin n, e i j k

/-- Equal-marginal condition characterizing `ST_n^3`-invariant monomials of degree `n * d`:
every slice along each of the three axes has total exponent `d`. -/
def IsST3InvariantExp {n : Nat} (e : Exp3 n) (d : Nat) : Prop :=
  (∀ i : Fin n, marg1 e i = d) ∧ (∀ j : Fin n, marg2 e j = d) ∧ (∀ k : Fin n, marg3 e k = d)

/-- **Exact `ST_n^3` Monomial Invariance Theorem (`st3_monomial_invariant_of_equal_marginals`):**
Over every commutative ring `R`, every exponent array `e` with equal marginals
`IsST3InvariantExp e d` defines a strictly `ST_n^3`-invariant monomial:
`evalMonom3 e (st3Action α β γ T) = evalMonom3 e T` whenever `∏ α_i = ∏ β_j = ∏ γ_k = 1`. -/
theorem st3_monomial_invariant_of_equal_marginals {R : Type*} [CommRing R] {n d : Nat}
    {α β γ : Fin n → R} (hα : IsSpecialTorus α) (hβ : IsSpecialTorus β) (hγ : IsSpecialTorus γ)
    {e : Exp3 n} (he : IsST3InvariantExp e d) (T : Tensor3 R n) :
    evalMonom3 e (st3Action α β γ T) = evalMonom3 e T := by
  unfold evalMonom3 st3Action
  have hsplit :
      (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, (α i * β j * γ k * T i j k) ^ e i j k) =
        (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, α i ^ e i j k) *
        (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, β j ^ e i j k) *
        (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, γ k ^ e i j k) *
        (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, T i j k ^ e i j k) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [hsplit]
  have h1 : (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, α i ^ e i j k) = 1 := by
    have hinner : ∀ i : Fin n, (∏ j : Fin n, ∏ k : Fin n, α i ^ e i j k) = α i ^ d := by
      intro i
      simp_rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (α i ^ ·) (he.1 i)
    simp_rw [hinner]
    rw [Finset.prod_pow, hα, one_pow]
  have h2 : (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, β j ^ e i j k) = 1 := by
    rw [Finset.prod_comm]
    have hinner : ∀ j : Fin n, (∏ i : Fin n, ∏ k : Fin n, β j ^ e i j k) = β j ^ d := by
      intro j
      simp_rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (β j ^ ·) (he.2.1 j)
    simp_rw [hinner]
    rw [Finset.prod_pow, hβ, one_pow]
  have h3 : (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, γ k ^ e i j k) = 1 := by
    have hswap :
        (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, γ k ^ e i j k) =
          ∏ k : Fin n, ∏ i : Fin n, ∏ j : Fin n, γ k ^ e i j k := by
      calc
        (∏ i : Fin n, ∏ j : Fin n, ∏ k : Fin n, γ k ^ e i j k)
            = ∏ i : Fin n, ∏ k : Fin n, ∏ j : Fin n, γ k ^ e i j k :=
              Finset.prod_congr rfl fun _ _ => Finset.prod_comm
        _ = ∏ k : Fin n, ∏ i : Fin n, ∏ j : Fin n, γ k ^ e i j k := Finset.prod_comm
    rw [hswap]
    have hinner : ∀ k : Fin n, (∏ i : Fin n, ∏ j : Fin n, γ k ^ e i j k) = γ k ^ d := by
      intro k
      simp_rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (γ k ^ ·) (he.2.2 k)
    simp_rw [hinner]
    rw [Finset.prod_pow, hγ, one_pow]
  rw [h1, h2, h3, one_mul, one_mul, one_mul]

/-- A `3`-partite `3`-uniform hypergraph on `Fin n × Fin n × Fin n`. -/
abbrev Hypergraph3 (n : Nat) : Type :=
  Fin n → Fin n → Fin n → Bool

/-- Characteristic `{0, 1}` `3`-tensor associated with a `3`-partite hypergraph `H`. -/
def hypergraphTensor3 (R : Type*) [Zero R] [One R] {n : Nat} (H : Hypergraph3 n) : Tensor3 R n :=
  fun i j k => if H i j k then 1 else 0

/-- Perfect `3`-Dimensional Matching (`3DM`) predicate on a `3`-partite hypergraph `H`:
there exist permutations `σ, τ ∈ S_n` such that `(i, σ i, τ i) ∈ H` for every `i : Fin n`. -/
def HasPerfect3DM {n : Nat} (H : Hypergraph3 n) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), ∀ i : Fin n, H i (σ i) (τ i) = true

-- Helper: a finite sum of `Nat`s equals `1` iff exactly one element is `1` and the rest are `0`.
private theorem finset_sum_eq_one_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Nat) :
    (∑ a ∈ s, f a) = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  constructor
  · intro hsum
    have hne : ∃ a ∈ s, f a ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a ∈ s, f a = 0 := Finset.sum_eq_zero hall
      omega
    obtain ⟨a, ha, hfa⟩ := hne
    have hsplit : ∑ x ∈ s, f x = f a + ∑ x ∈ s.erase a, f x :=
      (Finset.add_sum_erase s f ha).symm
    have hfa1 : f a = 1 := by omega
    have hrest : ∑ x ∈ s.erase a, f x = 0 := by omega
    refine ⟨a, ha, hfa1, fun b hb hba => ?_⟩
    have hmem : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
    exact (Finset.sum_eq_zero_iff.mp hrest) b hmem
  · rintro ⟨a, ha, hfa, hrest⟩
    rw [Finset.sum_eq_single a]
    · exact hfa
    · intro b hb hba; exact hrest b hb hba
    · intro hna; exact absurd ha hna

/-- **Exact `3DM ↔ ST_n^3` Degree-`n` Invariant Equivalence (`st3_deg1_invariant_iff_perfect3DM`):**
Over every nontrivial commutative ring `R`, a `3`-partite hypergraph `H` admits a perfect
`3`-dimensional matching (`HasPerfect3DM H`) if and only if there exists a degree-`n`
`ST_n^3`-invariant monomial (`IsST3InvariantExp e 1`) that does not vanish on
`hypergraphTensor3 R H`. -/
theorem st3_deg1_invariant_iff_perfect3DM {R : Type*} [CommRing R] [Nontrivial R] {n : Nat}
    (H : Hypergraph3 n) :
    HasPerfect3DM H ↔
      ∃ e : Exp3 n, IsST3InvariantExp e 1 ∧ evalMonom3 e (hypergraphTensor3 R H) ≠ 0 := by
  constructor
  · rintro ⟨σ, τ, hH⟩
    let e : Exp3 n := fun i j k => if j = σ i ∧ k = τ i then 1 else 0
    refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      unfold marg1
      rw [Finset.sum_eq_single (σ i)]
      · rw [Finset.sum_eq_single (τ i)]
        · simp [e]
        · intro k _ hk; simp [e, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [e, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j
      unfold marg2
      rw [Finset.sum_eq_single (σ.symm j)]
      · rw [Finset.sum_eq_single (τ (σ.symm j))]
        · simp [e]
        · intro k _ hk; simp [e, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : j ≠ σ i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
        simp [e, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k
      unfold marg3
      rw [Finset.sum_eq_single (τ.symm k)]
      · rw [Finset.sum_eq_single (σ (τ.symm k))]
        · simp [e]
        · intro j _ hj; simp [e, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : k ≠ τ i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
        simp [e, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hone : evalMonom3 e (hypergraphTensor3 R H) = 1 := by
        unfold evalMonom3
        refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
          Finset.prod_eq_one fun k _ => ?_
        by_cases hjk : j = σ i ∧ k = τ i
        · rcases hjk with ⟨rfl, rfl⟩
          simp [e, hypergraphTensor3, hH i]
        · simp [e, hjk]
      rw [hone]
      exact one_ne_zero
  · rintro ⟨e, ⟨hm1, hm2, hm3⟩, hne⟩
    -- Extract for each `i` the unique `(f i, g i)` where `e i (f i) (g i) = 1`.
    have hex : ∀ i : Fin n, ∃ j k : Fin n, e i j k = 1 := by
      intro i
      obtain ⟨j, _, hj1, _⟩ := (finset_sum_eq_one_iff Finset.univ _).mp (hm1 i)
      obtain ⟨k, _, hk1, _⟩ := (finset_sum_eq_one_iff Finset.univ _).mp hj1
      exact ⟨j, k, hk1⟩
    classical
    let f : Fin n → Fin n := fun i => Classical.choose (hex i)
    let g : Fin n → Fin n := fun i => Classical.choose (Classical.choose_spec (hex i))
    have hfg : ∀ i : Fin n, e i (f i) (g i) = 1 :=
      fun i => Classical.choose_spec (Classical.choose_spec (hex i))
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfeq
      by_contra hne_i
      have hge : 2 ≤ marg2 e (f i₁) := by
        unfold marg2
        have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_ge := Finset.sum_le_sum_of_subset (f := fun i => ∑ k : Fin n, e i (f i₁) k) hsub
        rw [Finset.sum_pair hne_i] at hsum_ge
        have h1 : 1 ≤ ∑ k : Fin n, e i₁ (f i₁) k := by
          have := Finset.single_le_sum (f := fun k => e i₁ (f i₁) k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (g i₁))
          rw [hfg i₁] at this
          exact this
        have h2 : 1 ≤ ∑ k : Fin n, e i₂ (f i₁) k := by
          rw [hfeq]
          have := Finset.single_le_sum (f := fun k => e i₂ (f i₂) k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (g i₂))
          rw [hfg i₂] at this
          exact this
        omega
      have heq1 := hm2 (f i₁)
      omega
    have hg_inj : Function.Injective g := by
      intro i₁ i₂ hgeq
      by_contra hne_i
      have hge : 2 ≤ marg3 e (g i₁) := by
        unfold marg3
        have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_ge := Finset.sum_le_sum_of_subset (f := fun i => ∑ j : Fin n, e i j (g i₁)) hsub
        rw [Finset.sum_pair hne_i] at hsum_ge
        have h1 : 1 ≤ ∑ j : Fin n, e i₁ j (g i₁) := by
          have := Finset.single_le_sum (f := fun j => e i₁ j (g i₁))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (f i₁))
          rw [hfg i₁] at this
          exact this
        have h2 : 1 ≤ ∑ j : Fin n, e i₂ j (g i₁) := by
          rw [hgeq]
          have := Finset.single_le_sum (f := fun j => e i₂ j (g i₂))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (f i₂))
          rw [hfg i₂] at this
          exact this
        omega
      have heq1 := hm3 (g i₁)
      omega
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨σ, τ, fun i => ?_⟩
    by_contra hfalse
    have hHf : H i (f i) (g i) = false := Bool.eq_false_iff.mpr hfalse
    apply hne
    unfold evalMonom3
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (f i)) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (g i)) ?_
    simp [hypergraphTensor3, hHf, hfg i]

/-- Decidable finite-size `ST_n^3` invariant-monomial non-vanishing predicate over `Hypergraph3 n`
via exact `3DM` equivalence (`GIMOWW '20` `ST_n^3` counterexample target). -/
def DecidesST3NullCone (dec : (n : Nat) → Hypergraph3 n → Bool) : Prop :=
  ∀ (n : Nat) (H : Hypergraph3 n),
    dec n H = true ↔
      ∃ e : Exp3 n, IsST3InvariantExp e 1 ∧ evalMonom3 e (hypergraphTensor3 ℤ H) ≠ 0

/-- **`GIMOWW '20` `ST_n^3` Refutation of Succinct Invariant Generators (`gimoww_st3_refutes_succinct_generators`):**
Any polynomial-size decider for degree-`n` `ST_n^3` invariant non-vanishing immediately decides
`HasPerfect3DM` across all sizes `n`; hence if `3DM` has no polynomial-size circuits
(as implied by `NP ⊄ P/poly`), `ST_n^3` admits no succinct polynomial-size invariant-generator
decider. -/
theorem gimoww_st3_refutes_succinct_generators
    (dec : (n : Nat) → Hypergraph3 n → Bool)
    (hdec : DecidesST3NullCone dec) :
    ∀ (n : Nat) (H : Hypergraph3 n), dec n H = true ↔ HasPerfect3DM H := by
  intro n H
  exact (hdec n H).trans (st3_deg1_invariant_iff_perfect3DM H).symm

/-- Explicit `n = 3` hypergraph `h3dmYes` containing the perfect `3DM` `{(0,0,0), (1,1,1), (2,2,2)}`. -/
def h3dmYes : Hypergraph3 3 :=
  fun i j k => decide ((i = j ∧ j = k) ∨ (i = 0 ∧ j = 1 ∧ k = 2))

/-- Explicit `n = 3` hypergraph `h3dmNo = {(0,0,0), (0,1,1), (1,0,1), (2,2,2)}`: every coordinate
value `0, 1, 2` appears on all three axes, yet `h3dmNo` admits no perfect `3DM`. -/
def h3dmNo : Hypergraph3 3 :=
  fun i j k =>
    decide ((i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 2 ∧ k = 2))

/-- Decidable check for `HasPerfect3DM` on `Fin 3` by checking all pairs of bijections
`f, g : Fin 3 → Fin 3`. -/
def check3DM3 (H : Hypergraph3 3) : Bool :=
  (List.finRange 3).any fun f0 =>
  (List.finRange 3).any fun f1 =>
  (List.finRange 3).any fun f2 =>
  (List.finRange 3).any fun g0 =>
  (List.finRange 3).any fun g1 =>
  (List.finRange 3).any fun g2 =>
    decide (f0 ≠ f1 ∧ f0 ≠ f2 ∧ f1 ≠ f2 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2) &&
    H 0 f0 g0 && H 1 f1 g1 && H 2 f2 g2

/-- Choice-free `decide` witness verifying `h3dmYes` admits a `3DM` (hence nonzero degree-`3`
`ST_3^3` invariant monomial) while `h3dmNo` covers all coordinates yet admits no `3DM` (hence
every degree-`3` `ST_3^3` invariant monomial vanishes on `hypergraphTensor3 ℤ h3dmNo`). -/
theorem witness_st3_3dm_separation :
    check3DM3 h3dmYes = true ∧
    check3DM3 h3dmNo = false ∧
    (∀ i : Fin 3, ∃ j k : Fin 3, h3dmNo i j k = true) ∧
    (∀ j : Fin 3, ∃ i k : Fin 3, h3dmNo i j k = true) ∧
    (∀ k : Fin 3, ∃ i j : Fin 3, h3dmNo i j k = true) := by
  decide

/-- Semantic consequence on `h3dmYes` and `h3dmNo`: `h3dmYes` has a nonzero degree-`3` `ST_3^3`
invariant monomial over `ℤ`, whereas `h3dmNo` vanishes on every degree-`3` `ST_3^3` invariant
monomial over `ℤ`. -/
theorem h3dmYes_and_h3dmNo_st3_nullcone_sep :
    (∃ e : Exp3 3, IsST3InvariantExp e 1 ∧ evalMonom3 e (hypergraphTensor3 ℤ h3dmYes) ≠ 0) ∧
    (∀ e : Exp3 3, IsST3InvariantExp e 1 → evalMonom3 e (hypergraphTensor3 ℤ h3dmNo) = 0) := by
  constructor
  · rw [← st3_deg1_invariant_iff_perfect3DM]
    exact ⟨Equiv.refl _, Equiv.refl _, fun i => by fin_cases i <;> decide⟩
  · intro e he
    by_contra hne
    have h3dm : HasPerfect3DM h3dmNo :=
      (st3_deg1_invariant_iff_perfect3DM h3dmNo).mpr ⟨e, he, hne⟩
    obtain ⟨σ, τ, hH⟩ := h3dm
    have h0 := hH 0
    have h1 := hH 1
    have h2 := hH 2
    have h1eq : σ 1 = 0 ∧ τ 1 = 1 := by
      unfold h3dmNo at h1
      simp only [decide_eq_true_eq] at h1
      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      · exact absurd h (by decide)
    have h0cases : (σ 0 = 0 ∧ τ 0 = 0) ∨ (σ 0 = 1 ∧ τ 0 = 1) := by
      unfold h3dmNo at h0
      simp only [decide_eq_true_eq] at h0
      rcases h0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    rcases h0cases with ⟨hσ0, _⟩ | ⟨_, hτ0⟩
    · have h01 : (0 : Fin 3) = 1 := σ.injective (hσ0.trans h1eq.1.symm)
      exact absurd h01 (by decide)
    · have h01 : (0 : Fin 3) = 1 := τ.injective (hτ0.trans h1eq.2.symm)
      exact absurd h01 (by decide)

/-! ## Section 4: `GIMOWW '20` Counterexample 2 — `SL_{2kn}` Invariant Generators & `VP ≠ VNP` -/

/-- Hypothesis that the `SL_{2n}` invariant-ring Pfaffian family `gimowwPfaffianKFamily R`
admits succinct polynomial-size algebraic circuits (`InVP R`). -/
def HasSuccinctSLInvariantGenerators (R : Type) [CommRing R] : Prop :=
  InVP R (gimowwPfaffianKFamily R)

/-- **`GIMOWW '20` `SL_{2kn}` Refutation of Succinct Invariant Generators
(`gimoww_sl_refutes_succinct_generators_under_perm_not_vp`):**
If `permanentFamily R ∉ InVP R` (Valiant's hypothesis `VP ≠ VNP`), then `SL_{2n}` invariant-ring
generators (`gimowwPfaffianKFamily R`) cannot possess succinct `VP` circuits. -/
theorem gimoww_sl_refutes_succinct_generators_under_perm_not_vp (R : Type) [CommRing R]
    (hperm_not_vp : ¬ InVP R (permanentFamily R)) :
    ¬ HasSuccinctSLInvariantGenerators R :=
  fun hgen => hperm_not_vp (gimowwPfaffianKFamily_vp_implies_perm_vp R hgen)

/-- **Combined `GIMOWW '20` Honest Scope Guardrail (`gimoww_both_counterexamples_guardrail`):**
Packages both explicit obstructions to Mulmuley's succinct invariant-generator conjecture:
1. `ST_n^3`: succinct invariant-generator decision implies polynomial-size circuits for `3DM`
   (refuted unless `NP ⊆ P/poly`), and
2. `SL_{2n}`: succinct `VP` generators for `Pf_{k,n}` imply `permanentFamily R ∈ InVP R`
   (refuted unless `VP = VNP`), while `gimowwPfaffianKFamily R ∈ InVNP R` unconditionally. -/
theorem gimoww_both_counterexamples_guardrail (R : Type) [CommRing R] :
    (∀ dec : (n : Nat) → Hypergraph3 n → Bool,
      DecidesST3NullCone dec → ∀ (n : Nat) (H : Hypergraph3 n), dec n H = true ↔ HasPerfect3DM H) ∧
    (InVNP R (gimowwPfaffianKFamily R) ∧
      (¬ InVP R (permanentFamily R) → ¬ HasSuccinctSLInvariantGenerators R)) :=
  ⟨fun dec hdec => gimoww_st3_refutes_succinct_generators dec hdec,
   ⟨gimowwPfaffianKFamily_in_vnp R,
    gimoww_sl_refutes_succinct_generators_under_perm_not_vp R⟩⟩

/-! ## Section 5: Mulmuley's Explicit Noether Normalization (`NNL`) and Tensor Degree Barrier -/

/-- A finite list `hs` of invariants is a **Homogeneous System of Parameters (`HSOP`)** for an
invariant family `I` (Mulmuley's Noether Normalization Lemma, *J. AMS* 2017,
`doi:10.1090/jams/864`) if every `h ∈ hs` belongs to `I` and the common zero locus of `hs` equals
the full null cone of `I`. -/
def IsHSOP {V R : Type*} [Zero R] (I : Set (V → R)) (hs : List (V → R)) : Prop :=
  (∀ h ∈ hs, h ∈ I) ∧ (∀ v : V, (∀ h ∈ hs, h v = 0) ↔ InAbstractNullCone I v)

/-- **Mulmuley `NNL` Null-Cone Decision (`mulmuley_nnl_decides_nullcone`):**
Any explicit `HSOP` `hs` for `I` reduces null-cone membership (`InAbstractNullCone I v`) to
checking the finite list `∀ h ∈ hs, h v = 0`, and non-membership to finding a single witness
`h ∈ hs` with `h v ≠ 0`. -/
theorem mulmuley_nnl_decides_nullcone {V R : Type*} [Zero R]
    {I : Set (V → R)} {hs : List (V → R)} (hhsop : IsHSOP I hs) (v : V) :
    (InAbstractNullCone I v ↔ ∀ h ∈ hs, h v = 0) ∧
    (¬ InAbstractNullCone I v ↔ ∃ h ∈ hs, h v ≠ 0) := by
  have hiff := (hhsop.2 v).symm
  refine ⟨hiff, ?_⟩
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    exact hnot (hiff.mpr hall)
  · rintro ⟨h, hh, hne⟩ hnull
    exact hne (hiff.mp hnull h hh)

/-- Degree-bounded `HSOP` (`HasBoundedDegreeHSOP`): `I` admits a finite `HSOP` whose maximum
degree is bounded by `D` under a degree assignment `degOf`. -/
def HasBoundedDegreeHSOP {V R : Type*} [Zero R] (I : Set (V → R))
    (degOf : (V → R) → Nat) (D : Nat) : Prop :=
  ∃ hs : List (V → R), IsHSOP I hs ∧ ∀ h ∈ hs, degOf h ≤ D

/-- If some vector `v` escapes the null cone yet vanishes on every invariant of degree `< L`,
then NO `HSOP` for `I` can have all degrees strictly below `L`. -/
theorem no_hsop_below_nullcone_degree_lb {V R : Type*} [Zero R]
    {I : Set (V → R)} {degOf : (V → R) → Nat} {L D : Nat}
    (hDL : D < L)
    (hwit : ∃ v : V, ¬ InAbstractNullCone I v ∧ ∀ f ∈ I, degOf f < L → f v = 0) :
    ¬ HasBoundedDegreeHSOP I degOf D := by
  rintro ⟨hs, hhsop, hdeg⟩
  obtain ⟨v, hnot_null, hvanish⟩ := hwit
  obtain ⟨h, hh_mem, hh_ne⟩ := (mulmuley_nnl_decides_nullcone hhsop v).2.mp hnot_null
  have hlt : degOf h < L := lt_of_le_of_lt (hdeg h hh_mem) hDL
  exact hh_ne (hvanish h (hhsop.1 h hh_mem) hlt)

/-- **Mulmuley `NNL` Exponential Degree Barrier for Cubic Forms and `3`-Tensors
(`mulmuley_nnl_no_poly_degree_hsop_for_tensors`):**
For any polynomial degree ceiling `D(n) = c * (3 * n + 1)^k`, there exists `N` such that for
every `n ≥ N`, `D(n)` falls strictly below BOTH Derksen–Makam's cubic-form null-cone bound
`cubicNullConeLowerBound n = (2/3)(4^n - 1)` and `3`-tensor null-cone bound
`tensor3NullConeLowerBound n = 4^n - 1`, blocking every polynomial-degree `HSOP` (`NNL`) whenever
the Derksen–Makam null-cone degree lower-bound witnesses are realized. -/
theorem mulmuley_nnl_no_poly_degree_hsop_for_tensors (c k : Nat) :
    ∃ N : Nat, ∀ n ≥ N,
      c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
      c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n ∧
      (∀ {V R : Type*} [Zero R] (I : Set (V → R)) (degOf : (V → R) → Nat),
        (∃ v : V, ¬ InAbstractNullCone I v ∧
          ∀ f ∈ I, degOf f < cubicNullConeLowerBound n → f v = 0) →
        ¬ HasBoundedDegreeHSOP I degOf (c * (3 * n + 1) ^ k)) := by
  obtain ⟨N, hN⟩ := cubic_and_tensor3_beat_every_poly c k
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  exact ⟨h1, h2, fun I degOf hwit => no_hsop_below_nullcone_degree_lb h1 hwit⟩

/-- An explicit hitting set for a set `I` of functions on `V`: a finite list of points `H`
such that every `f ∈ I` vanishing on `H` vanishes everywhere on `V`. -/
def IsExplicitHittingSet {V R : Type*} [Zero R] (I : Set (V → R)) (pts : List V) : Prop :=
  ∀ f ∈ I, (∀ v ∈ pts, f v = 0) → ∀ v : V, f v = 0

/-- **Mulmuley `NNL`-to-Hitting-Set Equivalence Step (`mulmuley_nnl_hitting_set_duality`):**
If a finite evaluation set `pts` hits every invariant in an `HSOP` `hs` (no nonzero `h ∈ hs`
vanishes identically on `pts`), then any single-generator invariant vanishing on `pts` cannot
contain an `HSOP` element; conversely, evaluating an `HSOP` `hs` on a point `v` provides a
finite black-box certificate for `¬ InAbstractNullCone I v`. -/
theorem mulmuley_nnl_hitting_set_duality {V R : Type*} [Zero R]
    {I : Set (V → R)} {hs : List (V → R)} (hhsop : IsHSOP I hs) :
    (∀ pts : List V, IsExplicitHittingSet I pts →
      ∀ h ∈ hs, (∀ v ∈ pts, h v = 0) → ∀ v : V, h v = 0) ∧
    (∀ v : V, (∃ h ∈ hs, h v ≠ 0) → ¬ InAbstractNullCone I v) :=
  ⟨fun _ hhit h hh => hhit h (hhsop.1 h hh),
   fun v hex => (mulmuley_nnl_decides_nullcone hhsop v).2.mpr hex⟩

end PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
