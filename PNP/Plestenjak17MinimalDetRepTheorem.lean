/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Plestenjak17TriangularPencilAlg

/-!
# Plestenjak (2017) Universal Minimal Determinantal Representation, Exact `dc_K(p) = deg(p)`, and Verified Examples

This module completes the full algebraic core of Bor Plestenjak, *"Minimal determinantal
representations of bivariate polynomials"*, *Linear Algebra and its Applications* **533** (2017),
pp. 338–357 (`doi:10.1016/j.laa.2017.07.013`, `arXiv:1607.03969`), Sections 1 and 5 plus Example 5:

1. **Block-Diagonal Multiplicativity & Sharp Degree Lower Bound (`Section 1`):**
   - Constructs `AffineDetRep.blockDiag` via `finSumFinEquiv` and `Matrix.fromBlocks`, proving
     `HasDetRep.mul` and `HasDetRep.list_prod` over any commutative ring `R`.
   - Proves the sharp degree lower bound `totalDegree_le_of_hasDetRep : HasDetRep R f m → f.totalDegree ≤ m`
     over any commutative ring `R` and any finite variable index type `σ`.
2. **Universal Minimal Representation & Exact Determinantal Complexity (`Section 2`, Paper Section 5):**
   - Proves `exists_squarefree_factorization` and `exists_irreducible_factorization` in `K[x, y]`
     over any field `K` (using `totalDegree_mul_eq_add` and `UniqueFactorizationMonoid`).
   - Connects `plestenjak_sec3_preprocess` with `linear_affineDetRep` (`n = 1`) and repaired
     `plestenjak_algorithm3_correct` (`n ≥ 2`) to prove `plestenjak_squarefree_minimal_detRep`.
   - Assembles arbitrary (including non-square-free) bivariate polynomials via block-diagonal
     factorization (`plestenjak_all_bivariate_minimal_detRep`) and establishes the exact minimal
     determinantal complexity **`detComplexity K p = p.totalDegree`** (`plestenjak_exact_detComplexity`)
     for every bivariate polynomial `p` of degree `n ≥ 1` over any algebraically closed field `K`
     of characteristic `0`, together with the constant-polynomial boundary theorem.
3. **Exact Rational Verification of Repaired Example 5 & Section 5 Uniform `7 × 7` Pencil (`Section 3`):**
   - Verifies Paper Example 5 (`5 × 5` over `ℚ`) with the repaired sign `γ₂ = -3` (`ex5_repaired_det_eq`),
     proves that `ex5Poly` satisfies `Alg3Input ℚ 5` (`ex5_alg3_hasDetRep`), and formally witnesses
     the published matrix sign erratum (`γ₂ = +3` at `(1, 3)` differs from `ex5Poly` by
     `6 (x² + 3 x y + 2 y² + x + y) ≠ 0`).
   - Verifies Paper Section 5's uniform `7 × 7` pencil over **any** commutative ring `R` for every
     bivariate polynomial of degree `≤ 4` (`sec5Uniform7x7_det_eq`, `sec5Uniform7x7_hasDetRep`) with
     the repaired `(5, 1)` entry `p₁₂ + p₂₂ x` and leading minus sign, and formally proves the
     exact symbolic perturbation `(c₂₂ - p₂₂) x² y²` of the printed `c₂₂` typo.
-/

set_option autoImplicit false

namespace PNP.Plestenjak17MinimalDetRepTheorem

open scoped BigOperators Matrix Polynomial
open MvPolynomial
open PNP.CaiChenLiCharNe2HessianCore (AffineDetRep HasDetRep)
open PNP.Plestenjak17BivDetTransformCore
open PNP.Plestenjak17TriangularPencilAlg

/-! ## Section 1: Block-Diagonal Multiplicativity & Sharp Degree Lower Bound -/

/-- Block-diagonal composition of two affine determinantal representations of sizes `m` and `n`
yields an `(m + n) × (m + n)` representation of the product `f * g` (Paper Section 5). -/
def AffineDetRep.blockDiag {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f g : MvPolynomial σ R} {m n : ℕ}
    (rf : AffineDetRep R f m) (rg : AffineDetRep R g n) :
    AffineDetRep R (f * g) (m + n) where
  constPart :=
    (Matrix.fromBlocks rf.constPart 0 0 rg.constPart).reindex finSumFinEquiv finSumFinEquiv
  linPart := fun p s =>
    ((Matrix.fromBlocks
      (Matrix.of fun a b => rf.linPart (a, b) s) 0 0
      (Matrix.of fun a b => rg.linPart (a, b) s)).reindex finSumFinEquiv finSumFinEquiv) p.1 p.2
  det_eq := by
    let Mf : Matrix (Fin m) (Fin m) (MvPolynomial σ R) := Matrix.of fun a b =>
      MvPolynomial.C (rf.constPart a b) +
        ∑ s : σ, MvPolynomial.C (rf.linPart (a, b) s) * MvPolynomial.X s
    let Mg : Matrix (Fin n) (Fin n) (MvPolynomial σ R) := Matrix.of fun a b =>
      MvPolynomial.C (rg.constPart a b) +
        ∑ s : σ, MvPolynomial.C (rg.linPart (a, b) s) * MvPolynomial.X s
    have hEq :
        Matrix.of (fun i j : Fin (m + n) =>
          MvPolynomial.C
              ((Matrix.fromBlocks rf.constPart 0 0 rg.constPart).reindex
                finSumFinEquiv finSumFinEquiv i j) +
            ∑ s : σ, MvPolynomial.C
              ((Matrix.fromBlocks
                (Matrix.of fun a b => rf.linPart (a, b) s) 0 0
                (Matrix.of fun a b => rg.linPart (a, b) s)).reindex
                finSumFinEquiv finSumFinEquiv i j) * MvPolynomial.X s) =
        (Matrix.fromBlocks Mf 0 0 Mg).reindex finSumFinEquiv finSumFinEquiv := by
      ext i j
      simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
        simp [Mf, Mg, Matrix.fromBlocks]
    rw [hEq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, rf.det_eq, rg.det_eq]

/-- Multiplicativity of `HasDetRep`: `HasDetRep R f m → HasDetRep R g n → HasDetRep R (f * g) (m + n)`. -/
theorem HasDetRep.mul {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f g : MvPolynomial σ R} {m n : ℕ}
    (hf : HasDetRep R f m) (hg : HasDetRep R g n) :
    HasDetRep R (f * g) (m + n) := by
  obtain ⟨rf⟩ := hf
  obtain ⟨rg⟩ := hg
  exact ⟨AffineDetRep.blockDiag rf rg⟩

/-- The unit polynomial `1` admits a `0 × 0` affine determinantal representation. -/
theorem HasDetRep.one {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] :
    HasDetRep R (1 : MvPolynomial σ R) 0 :=
  ⟨{ constPart := Matrix.of fun i _ => Fin.elim0 i
     linPart := fun p _ => Fin.elim0 p.1
     det_eq := by simp }⟩

/-- Every constant polynomial `C c` admits a `1 × 1` affine determinantal representation. -/
theorem HasDetRep.const {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] (c : R) :
    HasDetRep R (MvPolynomial.C c : MvPolynomial σ R) 1 :=
  ⟨{ constPart := Matrix.of fun _ _ => c
     linPart := fun _ _ => 0
     det_eq := by simp }⟩

/-- List-product multiplicativity of `HasDetRep`: block-diagonal assembly of factor representations
(Paper Section 5). -/
theorem HasDetRep.list_prod {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (fs : List (MvPolynomial σ R)) (ds : List ℕ)
    (hlen : fs.length = ds.length)
    (hrep : ∀ (i : ℕ) (hi : i < fs.length),
      HasDetRep R (fs[i]'hi) (ds[i]'(hlen ▸ hi))) :
    HasDetRep R fs.prod ds.sum := by
  induction fs generalizing ds with
  | nil =>
      cases ds with
      | nil => simpa using (HasDetRep.one (R := R) (σ := σ))
      | cons _ _ => simp at hlen
  | cons f fs ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          simp only [List.prod_cons, List.sum_cons]
          have hf : HasDetRep R f d := hrep 0 (Nat.succ_pos _)
          have hrest : HasDetRep R fs.prod ds.sum :=
            ih ds (Nat.succ.inj hlen) fun i hi => hrep (i + 1) (Nat.succ_lt_succ hi)
          exact HasDetRep.mul hf hrest

/-- Degree-matched list-product assembly: if every factor `f ∈ fs` admits a minimal representation
of size `f.totalDegree`, then `fs.prod` admits a representation of size `(fs.map totalDegree).sum`. -/
theorem HasDetRep.list_prod_totalDegree {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (fs : List (MvPolynomial σ R))
    (hrep : ∀ f ∈ fs, HasDetRep R f f.totalDegree) :
    HasDetRep R fs.prod (fs.map MvPolynomial.totalDegree).sum := by
  induction fs with
  | nil => simpa using (HasDetRep.one (R := R) (σ := σ))
  | cons f fs ih =>
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      exact HasDetRep.mul (hrep f (by simp)) (ih fun g hg => hrep g (by simp [hg]))

private theorem totalDegree_finset_prod_le {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Sharp Degree Lower Bound (Paper Section 1 / Dixon's lower bound):**
Over any commutative ring `R` and any finite variable set `σ`, if `f` admits an `m × m` affine
determinantal representation, then `f.totalDegree ≤ m`. -/
theorem totalDegree_le_of_hasDetRep {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (h : HasDetRep R f m) :
    f.totalDegree ≤ m := by
  obtain ⟨rep⟩ := h
  rw [← rep.det_eq, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hcast : ((τ.sign : ℤ) : MvPolynomial σ R) = MvPolynomial.C ((τ.sign : ℤ) : R) := by
    simp
  rw [hcast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le Finset.univ _).trans ?_
  have hentry : ∀ i : Fin m,
      (MvPolynomial.C (rep.constPart (τ i) i) +
        ∑ s : σ, MvPolynomial.C (rep.linPart (τ i, i) s) * MvPolynomial.X s).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    · refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
      exact (MvPolynomial.isHomogeneous_C_mul_X (rep.linPart (τ i, i) s) s).totalDegree_le
  calc ∑ i : Fin m, (MvPolynomial.C (rep.constPart (τ i) i) +
          ∑ s : σ, MvPolynomial.C (rep.linPart (τ i, i) s) * MvPolynomial.X s).totalDegree
      ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hentry i
    _ = m := by simp

/-! ## Section 2: Universal Minimal Representation & Exact Determinantal Complexity -/

/-- **Square-Free Factorization in `K[x₁, ..., x_k]` (Paper Section 5):**
Over any field `K`, every multivariate polynomial `p` of total degree `≥ 1` factors as a product
`p = ∏ f_i` of square-free polynomials of degree `≥ 1` whose degrees sum to `p.totalDegree`. -/
theorem exists_squarefree_factorization {K : Type*} [Field K] {σ : Type*}
    (p : MvPolynomial σ K) (hp : 1 ≤ p.totalDegree) :
    ∃ fs : List (MvPolynomial σ K),
      (∀ f ∈ fs, Squarefree f ∧ 1 ≤ f.totalDegree) ∧
      fs.prod = p ∧
      (fs.map MvPolynomial.totalDegree).sum = p.totalDegree := by
  have hstrong : ∀ d : ℕ, 1 ≤ d → ∀ q : MvPolynomial σ K, q.totalDegree = d →
      ∃ fs : List (MvPolynomial σ K),
        (∀ f ∈ fs, Squarefree f ∧ 1 ≤ f.totalDegree) ∧
        fs.prod = q ∧
        (fs.map MvPolynomial.totalDegree).sum = q.totalDegree := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro hd q hq
        by_cases hsq : Squarefree q
        · exact ⟨[q], fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact ⟨hsq, by omega⟩,
            by simp, by simp⟩
        · unfold Squarefree at hsq
          push Not at hsq
          obtain ⟨x, ⟨r, hxr⟩, hxnu⟩ := hsq
          have hqne : q ≠ 0 := by
            intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hq; omega
          have hxne : x ≠ 0 := by
            rintro rfl; simp at hxr; exact hqne hxr
          have hyne : x * r ≠ 0 := by
            intro h0; rw [mul_assoc, h0, mul_zero] at hxr; exact hqne hxr
          have hrne : r ≠ 0 := by
            rintro rfl; simp at hyne
          have hxdeg : 1 ≤ x.totalDegree := by
            by_contra hlt
            have hx0 : x.totalDegree = 0 := by omega
            exact hxnu ((isUnit_mvPoly_iff x).mpr ⟨hxne, hx0⟩)
          have hydeg_eq : (x * r).totalDegree = x.totalDegree + r.totalDegree :=
            totalDegree_mul_eq_add hxne hrne
          have hydeg : 1 ≤ (x * r).totalDegree := by omega
          have hqdeg_eq : q.totalDegree = x.totalDegree + (x * r).totalDegree := by
            rw [hxr, mul_assoc]
            exact totalDegree_mul_eq_add hxne hyne
          obtain ⟨fs₁, hfs₁, hprod₁, hsum₁⟩ := ih x.totalDegree (by omega) hxdeg x rfl
          obtain ⟨fs₂, hfs₂, hprod₂, hsum₂⟩ := ih (x * r).totalDegree (by omega) hydeg (x * r) rfl
          refine ⟨fs₁ ++ fs₂, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_append.mp hf with h1 | h2
            · exact hfs₁ f h1
            · exact hfs₂ f h2
          · rw [List.prod_append, hprod₁, hprod₂, ← mul_assoc, ← hxr]
          · rw [List.map_append, List.sum_append, hsum₁, hsum₂, hqdeg_eq]
  exact hstrong p.totalDegree hp p rfl

/-- **Irreducible Factorization in `K[x, y]` (UFD Form of Paper Section 5):**
Over any field `K`, every bivariate polynomial `p` of total degree `≥ 1` factors into irreducibles
(each necessarily square-free) whose total degrees sum to `p.totalDegree`. -/
theorem exists_irreducible_factorization {K : Type*} [Field K]
    (p : MvPolynomial (Fin 2) K) (hp : 1 ≤ p.totalDegree) :
    ∃ fs : List (MvPolynomial (Fin 2) K),
      (∀ f ∈ fs, Irreducible f ∧ Squarefree f ∧ 1 ≤ f.totalDegree) ∧
      fs.prod = p ∧
      (fs.map MvPolynomial.totalDegree).sum = p.totalDegree := by
  have hstrong : ∀ d : ℕ, 1 ≤ d → ∀ q : MvPolynomial (Fin 2) K, q.totalDegree = d →
      ∃ fs : List (MvPolynomial (Fin 2) K),
        (∀ f ∈ fs, Irreducible f ∧ Squarefree f ∧ 1 ≤ f.totalDegree) ∧
        fs.prod = q ∧
        (fs.map MvPolynomial.totalDegree).sum = q.totalDegree := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro hd q hq
        have hqne : q ≠ 0 := by
          intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hq; omega
        have hqnu : ¬ IsUnit q := by
          intro hu; have := ((isUnit_mvPoly_iff q).mp hu).2; omega
        by_cases hirr : Irreducible q
        · exact ⟨[q], fun f hf => by
              simp only [List.mem_singleton] at hf; subst hf
              exact ⟨hirr, hirr.squarefree, by omega⟩,
            by simp, by simp⟩
        · rw [irreducible_iff] at hirr
          push Not at hirr
          obtain ⟨a, b, hab, hanu, hbnu⟩ := hirr hqnu
          have hane : a ≠ 0 := by rintro rfl; simp at hab; exact hqne hab
          have hbne : b ≠ 0 := by rintro rfl; simp at hab; exact hqne hab
          have hadeg : 1 ≤ a.totalDegree := by
            by_contra hlt; exact hanu ((isUnit_mvPoly_iff a).mpr ⟨hane, by omega⟩)
          have hbdeg : 1 ≤ b.totalDegree := by
            by_contra hlt; exact hbnu ((isUnit_mvPoly_iff b).mpr ⟨hbne, by omega⟩)
          have hqdeg : q.totalDegree = a.totalDegree + b.totalDegree := by
            rw [hab]; exact totalDegree_mul_eq_add hane hbne
          obtain ⟨fs₁, hfs₁, hprod₁, hsum₁⟩ := ih a.totalDegree (by omega) hadeg a rfl
          obtain ⟨fs₂, hfs₂, hprod₂, hsum₂⟩ := ih b.totalDegree (by omega) hbdeg b rfl
          refine ⟨fs₁ ++ fs₂, ?_, ?_, ?_⟩
          · intro f hf
            rcases List.mem_append.mp hf with h1 | h2
            · exact hfs₁ f h1
            · exact hfs₂ f h2
          · rw [List.prod_append, hprod₁, hprod₂, ← hab]
          · rw [List.map_append, List.sum_append, hsum₁, hsum₂, hqdeg]
  exact hstrong p.totalDegree hp p rfl

/-- **Minimal `n × n` Determinantal Representation for Every Square-Free Bivariate Polynomial
(Paper Sections 3–4):** Over any algebraically closed field `K` of characteristic `0`, every
square-free `p ∈ K[x, y]` of degree `n ≥ 1` satisfies `HasDetRep K p p.totalDegree`. -/
theorem plestenjak_squarefree_minimal_detRep {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : MvPolynomial (Fin 2) K} (hp : 1 ≤ p.totalDegree) (hsq : Squarefree p) :
    HasDetRep K p p.totalDegree := by
  set n := p.totalDegree
  obtain ⟨T, ξ', _hT, hpT_deg, hlead, h0n, h0n1, hinj, hne0, hhom, hback⟩ :=
    plestenjak_sec3_preprocess hp rfl hsq
  set pT := dehomogenize (homLinSubst T (homogenize n p))
  by_cases hn1 : n = 1
  · have hrep1 : HasDetRep K pT 1 := ⟨linear_affineDetRep (by omega : pT.totalDegree ≤ 1)⟩
    rw [← hn1] at hrep1
    exact hback hrep1
  · have hn2 : 2 ≤ n := by omega
    have hq_eq : qHomRange ξ' 0 (n - 1) =
        ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY) := by
      unfold qHomRange
      have hall : Finset.univ.filter (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < n - 1) =
          Finset.univ := by
        ext i; simp
      rw [hall]
    let inp : Alg3Input K n :=
      { hn := hn2
        p := pT
        ξ := ξ'
        hdeg := hpT_deg.le
        hlead := hlead
        h0n := h0n
        h0n1 := h0n1
        hinj := hinj
        hrem4 := fun i _ => hne0 i
        hhom := by rw [hq_eq]; exact hhom }
    exact hback (plestenjak_algorithm3_correct inp)

/-- **Universal Minimal Determinantal Representation for ALL Bivariate Polynomials
(Paper Section 5):** Over any algebraically closed field `K` of characteristic `0`, EVERY
bivariate polynomial `p ∈ K[x, y]` of degree `n ≥ 1` (square-free or not) admits an `n × n`
affine determinantal representation `det (A + x B + y C) = p(x, y)`. -/
theorem plestenjak_all_bivariate_minimal_detRep {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : MvPolynomial (Fin 2) K} (hp : 1 ≤ p.totalDegree) :
    HasDetRep K p p.totalDegree := by
  obtain ⟨fs, hfs, hprod, hsum⟩ := exists_squarefree_factorization p hp
  have hrep : HasDetRep K fs.prod (fs.map MvPolynomial.totalDegree).sum :=
    HasDetRep.list_prod_totalDegree fs fun f hf =>
      plestenjak_squarefree_minimal_detRep (hfs f hf).2 (hfs f hf).1
  rwa [hprod, hsum] at hrep

/-- The minimal determinantal complexity `dc_R(f) = inf {m : ℕ | HasDetRep R f m}` of a
multivariate polynomial `f ∈ R[X_σ]`. -/
noncomputable def detComplexity (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ R) : ℕ :=
  sInf {m : ℕ | HasDetRep R f m}

/-- **Exact Bivariate Determinantal Complexity (`dc_K(p) = deg(p)`, Plestenjak 2017 + Dixon LB):**
Over any algebraically closed field `K` of characteristic `0`, for EVERY bivariate polynomial
`p ∈ K[x, y]` of degree `n ≥ 1`, `p.totalDegree` is the exact minimum size of an affine
determinantal representation of `p`, and `detComplexity K p = p.totalDegree`. -/
theorem plestenjak_exact_detComplexity {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : MvPolynomial (Fin 2) K} (hp : 1 ≤ p.totalDegree) :
    IsLeast {m : ℕ | HasDetRep K p m} p.totalDegree ∧ detComplexity K p = p.totalDegree := by
  have hleast : IsLeast {m : ℕ | HasDetRep K p m} p.totalDegree :=
    ⟨plestenjak_all_bivariate_minimal_detRep hp, fun _ hm => totalDegree_le_of_hasDetRep hm⟩
  exact ⟨hleast, hleast.csInf_eq⟩

/-- Size-`0` determinantal representation characterization: `HasDetRep R f 0 ↔ f = 1`. -/
theorem hasDetRep_zero_iff {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ R) : HasDetRep R f 0 ↔ f = 1 := by
  constructor
  · rintro ⟨rep⟩
    have h := rep.det_eq
    simp only [Matrix.det_isEmpty] at h
    exact h.symm
  · rintro rfl
    exact HasDetRep.one

/-- Constant-polynomial determinantal complexity boundary: `detComplexity R 1 = 0`, and for any
constant `c ≠ 1` in a commutative ring `R`, `detComplexity R (C c) = 1`. -/
theorem detComplexity_const {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] :
    detComplexity R (1 : MvPolynomial σ R) = 0 ∧
    ∀ c : R, c ≠ 1 → detComplexity R (MvPolynomial.C c : MvPolynomial σ R) = 1 := by
  refine ⟨?_, ?_⟩
  · have hleast : IsLeast {m : ℕ | HasDetRep R (1 : MvPolynomial σ R) m} 0 :=
      ⟨HasDetRep.one, fun _ _ => Nat.zero_le _⟩
    exact hleast.csInf_eq
  · intro c hc
    have hleast : IsLeast {m : ℕ | HasDetRep R (MvPolynomial.C c : MvPolynomial σ R) m} 1 := by
      refine ⟨HasDetRep.const c, fun m hm => ?_⟩
      cases m with
      | zero =>
          have h1 : (MvPolynomial.C c : MvPolynomial σ R) = 1 := (hasDetRep_zero_iff _).mp hm
          have hc1 : c = 1 := by
            have := congrArg (MvPolynomial.eval (fun _ : σ => (0 : R))) h1
            simpa using this
          exact absurd hc1 hc
      | succ k => exact Nat.succ_pos k
    exact hleast.csInf_eq

/-! ## Section 3: Exact Verification of Example 5 (`[Plest17-E1]`) & Section 5 `7 × 7` Pencil (`[Plest17-E5]`) -/

/-- Helper lemma extracting a monomial coefficient of `C c * bivX ^ a * bivY ^ b`. -/
private theorem bivCoeff_C_mul_pow {R : Type*} [CommRing R] (c : R) (a b i j : ℕ) :
    bivCoeff (MvPolynomial.C c * bivX ^ a * bivY ^ b) i j =
      if a = i ∧ b = j then c else 0 := by
  unfold bivCoeff
  rw [← monomial_bivExp, MvPolynomial.coeff_monomial]
  by_cases h : a = i ∧ b = j
  · rw [ite_eq_left h, ite_eq_left (by rw [h.1, h.2])]
  · rw [ite_eq_right h, ite_eq_right]
    intro heq
    apply h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp [bivExp] at h0 h1
    exact ⟨h0, h1⟩

/-- The degree-5 rational bivariate polynomial of Plestenjak (2017), Example 5. -/
noncomputable def ex5Poly : MvPolynomial (Fin 2) ℚ :=
  1 - bivX - 3 * bivY + 3 * bivX ^ 2 - 7 * bivX * bivY - 6 * bivY ^ 2 +
    10 * bivX ^ 3 + 9 * bivX ^ 2 * bivY - 14 * bivX * bivY ^ 2 - 4 * bivY ^ 3 +
    8 * bivX ^ 4 + 7 * bivX ^ 3 * bivY - 8 * bivX ^ 2 * bivY ^ 2 - 4 * bivX * bivY ^ 3 +
    2 * bivX ^ 5 - 10 * bivX ^ 3 * bivY ^ 2 + 8 * bivX * bivY ^ 4

/-- Repaired `5 × 5` pencil data for Paper Example 5, fixing the published matrix sign error at
entry `(1, 3)` (`0`-indexed `(0, 2)`): `γ₂ = -3` (matching Algorithm 3's derivation) rather than
the printed `+3`. -/
def ex5RepairedPencil : PencilData ℚ 5 where
  γ00 := 1
  γ10 := 2
  pTop := 2
  γ := fun j =>
    match j with
    | 1 => -2
    | 2 => -3
    | 3 => 2
    | _ => 0
  α := fun j ℓ =>
    match j, ℓ with
    | 4, 2 => 2
    | _, _ => 1
  β := fun j ℓ =>
    match j, ℓ with
    | 1, 1 => 2
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 1 => -1
    | 3, 2 => 1 / 2
    | 3, 3 => 2
    | 4, 1 => -2
    | 4, 2 => -1
    | 4, 3 => -1 / 2
    | 4, 4 => -3 / 2
    | _, _ => 0

/-- The published (unrepaired) `5 × 5` pencil of Paper Example 5 with the printed sign error
`γ₂ = +3` at entry `(1, 3)`. -/
def ex5PrintedPencil : PencilData ℚ 5 :=
  { ex5RepairedPencil with γ := fun j => if j = 2 then 3 else ex5RepairedPencil.γ j }

private noncomputable abbrev qC (r : ℚ) : MvPolynomial (Fin 2) ℚ := MvPolynomial.C r

private theorem ex5_q1 :
    qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 = bivX + 2 * bivY := by
  rw [qPolyStage_succ]
  simp only [Nat.min_eq_left (by decide : 1 ≤ 4), Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, qPolyStage_zero, mul_one, linForm, ex5RepairedPencil, map_ofNat]
  norm_num

private theorem ex5_q2 :
    qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 =
      bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY := by
  rw [qPolyStage_succ]
  have hIcc : Finset.Icc 1 (min 2 4) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  change linForm ex5RepairedPencil.α ex5RepairedPencil.β 2 1 *
        qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 +
      linForm ex5RepairedPencil.α ex5RepairedPencil.β 2 2 *
        qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 0 = _
  rw [ex5_q1, qPolyStage_zero, mul_one]
  simp only [linForm, ex5RepairedPencil, map_one]
  norm_num
  ring

private theorem ex5_two_q3 :
    2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3 =
      2 * bivX ^ 3 + 4 * bivX ^ 2 * bivY - 2 * bivX * bivY ^ 2 - 4 * bivY ^ 3 +
        4 * bivX ^ 2 + 5 * bivX * bivY + 2 * bivX + 4 * bivY := by
  rw [qPolyStage_succ]
  have hIcc : Finset.Icc 1 (min 3 4) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  change 2 * (linForm ex5RepairedPencil.α ex5RepairedPencil.β 3 1 *
        qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 +
      (linForm ex5RepairedPencil.α ex5RepairedPencil.β 3 2 *
          qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 +
        linForm ex5RepairedPencil.α ex5RepairedPencil.β 3 3 *
          qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 0)) = _
  rw [ex5_q2, ex5_q1, qPolyStage_zero, mul_one]
  simp only [linForm, ex5RepairedPencil, map_one, map_neg, map_ofNat, one_mul]
  have hhalf : (2 : MvPolynomial (Fin 2) ℚ) * qC (1 / 2) = 1 := by
    change MvPolynomial.C (2 : ℚ) * MvPolynomial.C (1 / 2 : ℚ) = MvPolynomial.C (1 : ℚ)
    rw [← map_mul]; norm_num
  have hlin32 : 2 * (bivX + qC (1 / 2) * bivY) = 2 * bivX + bivY := by
    calc 2 * (bivX + qC (1 / 2) * bivY)
        = 2 * bivX + (2 * qC (1 / 2)) * bivY := by ring
      _ = 2 * bivX + bivY := by rw [hhalf, one_mul]
  calc 2 * ((bivX + -1 * bivY) * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY) +
          ((bivX + qC (1 / 2) * bivY) * (bivX + 2 * bivY) + (bivX + 2 * bivY)))
      = 2 * ((bivX - bivY) * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY)) +
          (2 * (bivX + qC (1 / 2) * bivY)) * (bivX + 2 * bivY) + 2 * (bivX + 2 * bivY) := by
          ring
    _ = 2 * ((bivX - bivY) * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY)) +
          (2 * bivX + bivY) * (bivX + 2 * bivY) + 2 * (bivX + 2 * bivY) := by
          rw [hlin32]
    _ = _ := by ring

private theorem ex5_two_q4 :
    2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 4 =
      2 * bivX ^ 4 - 10 * bivX ^ 2 * bivY ^ 2 + 8 * bivY ^ 4 +
        8 * bivX ^ 3 + 7 * bivX ^ 2 * bivY - 8 * bivX * bivY ^ 2 - 4 * bivY ^ 3 +
        8 * bivX ^ 2 + 5 * bivX * bivY - 12 * bivY ^ 2 + 2 * bivX - 3 * bivY := by
  rw [qPolyStage_succ]
  have hIcc : Finset.Icc 1 (min 4 4) = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  change 2 * (linForm ex5RepairedPencil.α ex5RepairedPencil.β 4 1 *
        qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3 +
      (linForm ex5RepairedPencil.α ex5RepairedPencil.β 4 2 *
          qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 +
        (linForm ex5RepairedPencil.α ex5RepairedPencil.β 4 3 *
            qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 +
          linForm ex5RepairedPencil.α ex5RepairedPencil.β 4 4 *
            qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 0))) = _
  rw [ex5_q2, ex5_q1, qPolyStage_zero, mul_one]
  simp only [linForm, ex5RepairedPencil, map_one, map_neg, map_ofNat, one_mul]
  have hm12 : (2 : MvPolynomial (Fin 2) ℚ) * qC (-1 / 2) = -1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℚ) = qC 2 from (map_ofNat MvPolynomial.C 2).symm,
      show (-1 : MvPolynomial (Fin 2) ℚ) = qC (-1) by simp [qC], ← map_mul]
    norm_num
  have hm32 : (2 : MvPolynomial (Fin 2) ℚ) * qC (-3 / 2) = -3 := by
    rw [show (2 : MvPolynomial (Fin 2) ℚ) = qC 2 from (map_ofNat MvPolynomial.C 2).symm,
      show (-3 : MvPolynomial (Fin 2) ℚ) = qC (-3) by simp [qC, map_neg, map_ofNat], ← map_mul]
    norm_num
  have hlin43 : 2 * (bivX + qC (-1 / 2) * bivY) = 2 * bivX - bivY := by
    calc 2 * (bivX + qC (-1 / 2) * bivY)
        = 2 * bivX + (2 * qC (-1 / 2)) * bivY := by ring
      _ = 2 * bivX - bivY := by rw [hm12]; ring
  have hlin44 : 2 * (bivX + qC (-3 / 2) * bivY) = 2 * bivX - 3 * bivY := by
    calc 2 * (bivX + qC (-3 / 2) * bivY)
        = 2 * bivX + (2 * qC (-3 / 2)) * bivY := by ring
      _ = 2 * bivX - 3 * bivY := by rw [hm32]; ring
  calc 2 * ((bivX + -2 * bivY) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3 +
          ((2 * bivX + -1 * bivY) * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY) +
            ((bivX + qC (-1 / 2) * bivY) * (bivX + 2 * bivY) +
              (bivX + qC (-3 / 2) * bivY))))
      = (bivX - 2 * bivY) * (2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3) +
          2 * ((2 * bivX - bivY) * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY)) +
          (2 * (bivX + qC (-1 / 2) * bivY)) * (bivX + 2 * bivY) +
          (2 * (bivX + qC (-3 / 2) * bivY)) := by ring
    _ = (bivX - 2 * bivY) * (2 * bivX ^ 3 + 4 * bivX ^ 2 * bivY - 2 * bivX * bivY ^ 2 -
            4 * bivY ^ 3 + 4 * bivX ^ 2 + 5 * bivX * bivY + 2 * bivX + 4 * bivY) +
          2 * ((2 * bivX - bivY) * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY)) +
          (2 * bivX - bivY) * (bivX + 2 * bivY) + (2 * bivX - 3 * bivY) := by
          rw [ex5_two_q3, hlin43, hlin44]
    _ = _ := by ring

/-- **Exact Rational Verification of Repaired Example 5 (`5 × 5` over `ℚ`):**
With `γ₂ = -3`, `det (pencilMatrix ex5RepairedPencil) = ex5Poly` identically in `ℚ[x, y]`. -/
theorem ex5_repaired_det_eq :
    (pencilMatrix ex5RepairedPencil).det = ex5Poly := by
  rw [det_pencilMatrix (by decide : 2 ≤ 5)]
  unfold pencilDetPoly
  have hIcc : Finset.Icc 1 (5 - 2) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  change (MvPolynomial.C ex5RepairedPencil.γ00 + MvPolynomial.C ex5RepairedPencil.γ10 * bivX) +
      (MvPolynomial.C (ex5RepairedPencil.γ 1) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 +
        (MvPolynomial.C (ex5RepairedPencil.γ 2) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 +
          MvPolynomial.C (ex5RepairedPencil.γ 3) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3)) +
      MvPolynomial.C ex5RepairedPencil.pTop * bivX *
        qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 4 = ex5Poly
  simp only [ex5RepairedPencil, map_one, map_neg, map_ofNat]
  calc (1 + 2 * bivX) +
        (-2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 +
          (-3 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 +
            2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3)) +
        2 * bivX * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 4
      = (1 + 2 * bivX) +
        (-2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 1 +
          (-3 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 +
            (2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 3))) +
        bivX * (2 * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 4) := by ring
    _ = ex5Poly := by
        rw [ex5_q1, ex5_q2, ex5_two_q3, ex5_two_q4]
        unfold ex5Poly
        ring

/-- Repaired Example 5 yields an explicit `5 × 5` `HasDetRep ℚ ex5Poly 5`. -/
theorem ex5_hasDetRep : HasDetRep ℚ ex5Poly 5 :=
  ⟨mkBivAffineDetRep (pencilMatA ex5RepairedPencil) (pencilMatB ex5RepairedPencil)
    (pencilMatC ex5RepairedPencil) ex5_repaired_det_eq⟩

/-- **Verified Erratum Witness for Example 5 (`[Plest17-E1]`):**
Replacing `γ₂ = -3` by the printed `γ₂ = +3` at matrix entry `(1, 3)` alters the determinant by
`6 q₂(x, y) = 6 (x² + 3 x y + 2 y² + x + y) ≠ 0`, so the printed `5 × 5` matrix does not
represent `ex5Poly`. -/
theorem ex5_erratum_e1_discrepancy :
    (pencilMatrix ex5PrintedPencil).det - ex5Poly =
      6 * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY) ∧
    (pencilMatrix ex5PrintedPencil).det ≠ ex5Poly := by
  have hdiff : (pencilMatrix ex5PrintedPencil).det - ex5Poly =
      6 * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY) := by
    rw [← ex5_repaired_det_eq, det_pencilMatrix (by decide : 2 ≤ 5),
      det_pencilMatrix (by decide : 2 ≤ 5)]
    unfold pencilDetPoly
    have hIcc : Finset.Icc 1 (5 - 2) = {1, 2, 3} := by decide
    simp only [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    have hα : ex5PrintedPencil.α = ex5RepairedPencil.α := rfl
    have hβ : ex5PrintedPencil.β = ex5RepairedPencil.β := rfl
    have h00 : ex5PrintedPencil.γ00 = ex5RepairedPencil.γ00 := rfl
    have h10 : ex5PrintedPencil.γ10 = ex5RepairedPencil.γ10 := rfl
    have htop : ex5PrintedPencil.pTop = ex5RepairedPencil.pTop := rfl
    have hg1 : ex5PrintedPencil.γ 1 = ex5RepairedPencil.γ 1 := rfl
    have hg3 : ex5PrintedPencil.γ 3 = ex5RepairedPencil.γ 3 := rfl
    have hg2p : ex5PrintedPencil.γ 2 = 3 := rfl
    have hg2r : ex5RepairedPencil.γ 2 = -3 := rfl
    rw [hα, hβ, h00, h10, htop, hg1, hg3, hg2p, hg2r]
    have hsub :
        (MvPolynomial.C ex5RepairedPencil.γ00 + MvPolynomial.C ex5RepairedPencil.γ10 * bivX) +
            (MvPolynomial.C (ex5RepairedPencil.γ 1) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) 1 +
              (MvPolynomial.C (3 : ℚ) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) 2 +
                MvPolynomial.C (ex5RepairedPencil.γ 3) *
                  qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) 3)) +
            MvPolynomial.C ex5RepairedPencil.pTop * bivX *
              qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) (5 - 1) -
          ((MvPolynomial.C ex5RepairedPencil.γ00 + MvPolynomial.C ex5RepairedPencil.γ10 * bivX) +
            (MvPolynomial.C (ex5RepairedPencil.γ 1) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) 1 +
              (MvPolynomial.C (-3 : ℚ) * qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) 2 +
                MvPolynomial.C (ex5RepairedPencil.γ 3) *
                  qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) 3)) +
            MvPolynomial.C ex5RepairedPencil.pTop * bivX *
              qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β (5 - 1) (5 - 1)) =
        (MvPolynomial.C (3 : ℚ) - MvPolynomial.C (-3 : ℚ)) *
          qPolyStage ex5RepairedPencil.α ex5RepairedPencil.β 4 2 := by ring
    rw [hsub, ex5_q2, map_neg, map_ofNat]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have h0 : (6 * (bivX ^ 2 + 3 * bivX * bivY + 2 * bivY ^ 2 + bivX + bivY) :
      MvPolynomial (Fin 2) ℚ) = 0 := by
    rw [← hdiff, heq, sub_self]
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp [bivX, bivY] at hev

private theorem ex5Poly_monomials :
    ex5Poly =
      MvPolynomial.C (1 : ℚ) * bivX ^ 0 * bivY ^ 0 +
      MvPolynomial.C (-1 : ℚ) * bivX ^ 1 * bivY ^ 0 +
      MvPolynomial.C (-3 : ℚ) * bivX ^ 0 * bivY ^ 1 +
      MvPolynomial.C (3 : ℚ) * bivX ^ 2 * bivY ^ 0 +
      MvPolynomial.C (-7 : ℚ) * bivX ^ 1 * bivY ^ 1 +
      MvPolynomial.C (-6 : ℚ) * bivX ^ 0 * bivY ^ 2 +
      MvPolynomial.C (10 : ℚ) * bivX ^ 3 * bivY ^ 0 +
      MvPolynomial.C (9 : ℚ) * bivX ^ 2 * bivY ^ 1 +
      MvPolynomial.C (-14 : ℚ) * bivX ^ 1 * bivY ^ 2 +
      MvPolynomial.C (-4 : ℚ) * bivX ^ 0 * bivY ^ 3 +
      MvPolynomial.C (8 : ℚ) * bivX ^ 4 * bivY ^ 0 +
      MvPolynomial.C (7 : ℚ) * bivX ^ 3 * bivY ^ 1 +
      MvPolynomial.C (-8 : ℚ) * bivX ^ 2 * bivY ^ 2 +
      MvPolynomial.C (-4 : ℚ) * bivX ^ 1 * bivY ^ 3 +
      MvPolynomial.C (2 : ℚ) * bivX ^ 5 * bivY ^ 0 +
      MvPolynomial.C (-10 : ℚ) * bivX ^ 3 * bivY ^ 2 +
      MvPolynomial.C (8 : ℚ) * bivX ^ 1 * bivY ^ 4 := by
  simp only [ex5Poly, map_neg, map_one, map_ofNat, pow_zero, pow_one, mul_one]
  ring

/-- Validated `Alg3Input ℚ 5` for `ex5Poly` with roots `ξ = ![-2, -1, 1, 2]`, connecting Example 5
directly to the generic Algorithm 3 driver `alg3Build`. -/
noncomputable def ex5Input : Alg3Input ℚ 5 where
  hn := by decide
  p := ex5Poly
  ξ := ![-2, -1, 1, 2]
  hdeg := by
    have hlow : ∀ (c : ℚ) (a b : ℕ), a + b ≤ 5 →
        (MvPolynomial.C c * bivX ^ a * bivY ^ b).totalDegree ≤ 5 := fun c a b hab => by
      rw [← monomial_bivExp]
      exact (MvPolynomial.isHomogeneous_monomial c (bivExp_degree a b)).totalDegree_le.trans
        hab
    rw [ex5Poly_monomials]
    repeat (refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
    all_goals exact hlow _ _ _ (by decide)
  hlead := by
    rw [ex5Poly_monomials]
    simp only [bivCoeff_add, bivCoeff_C_mul_pow]
    norm_num
  h0n := by
    rw [ex5Poly_monomials]
    simp only [bivCoeff_add, bivCoeff_C_mul_pow]
    norm_num
  h0n1 := by
    rw [ex5Poly_monomials]
    simp only [bivCoeff_add, bivCoeff_C_mul_pow]
    norm_num
  hinj := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij
  hrem4 := by
    intro i _
    fin_cases i <;> norm_num
  hhom := by
    have hlow : ∀ (c : ℚ) (a b : ℕ), a + b ≤ 4 →
        (MvPolynomial.C c * bivX ^ a * bivY ^ b).totalDegree ≤ 4 := fun c a b hab => by
      rw [← monomial_bivExp]
      exact (MvPolynomial.isHomogeneous_monomial c (bivExp_degree a b)).totalDegree_le.trans
        hab
    have hlead_val : bivCoeff ex5Poly 5 0 = 2 := by
      rw [ex5Poly_monomials]
      simp only [bivCoeff_add, bivCoeff_C_mul_pow]
      norm_num
    let pLow : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C (1 : ℚ) * bivX ^ 0 * bivY ^ 0 +
      MvPolynomial.C (-1 : ℚ) * bivX ^ 1 * bivY ^ 0 +
      MvPolynomial.C (-3 : ℚ) * bivX ^ 0 * bivY ^ 1 +
      MvPolynomial.C (3 : ℚ) * bivX ^ 2 * bivY ^ 0 +
      MvPolynomial.C (-7 : ℚ) * bivX ^ 1 * bivY ^ 1 +
      MvPolynomial.C (-6 : ℚ) * bivX ^ 0 * bivY ^ 2 +
      MvPolynomial.C (10 : ℚ) * bivX ^ 3 * bivY ^ 0 +
      MvPolynomial.C (9 : ℚ) * bivX ^ 2 * bivY ^ 1 +
      MvPolynomial.C (-14 : ℚ) * bivX ^ 1 * bivY ^ 2 +
      MvPolynomial.C (-4 : ℚ) * bivX ^ 0 * bivY ^ 3 +
      MvPolynomial.C (8 : ℚ) * bivX ^ 4 * bivY ^ 0 +
      MvPolynomial.C (7 : ℚ) * bivX ^ 3 * bivY ^ 1 +
      MvPolynomial.C (-8 : ℚ) * bivX ^ 2 * bivY ^ 2 +
      MvPolynomial.C (-4 : ℚ) * bivX ^ 1 * bivY ^ 3
    let pTop : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C (2 : ℚ) * bivX *
        qHomRange (n := 5) (![-2, -1, 1, 2] : Fin 4 → ℚ) 0 4
    have hq_exp : qHomRange (n := 5) (![-2, -1, 1, 2] : Fin 4 → ℚ) 0 4 =
        (bivX + 2 * bivY) * (bivX + bivY) * (bivX - bivY) * (bivX - 2 * bivY) := by
      unfold qHomRange
      have hall : Finset.univ.filter (fun i : Fin 4 => 0 ≤ i.val ∧ i.val < 4) = Finset.univ := by
        ext i; simp
      rw [hall, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_one, map_ofNat]
      ring
    have hsplit : ex5Poly = pLow + pTop := by
      rw [ex5Poly_monomials]
      simp only [pLow, pTop, hq_exp, map_neg, map_one, map_ofNat, pow_zero, pow_one, mul_one]
      ring
    have hlow_deg : pLow.totalDegree ≤ 4 := by
      dsimp only [pLow]
      repeat (refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_))
      all_goals exact hlow _ _ _ (by decide)
    have htop_hom : pTop.IsHomogeneous 5 := by
      have h1 : (MvPolynomial.C (2 : ℚ) * bivX).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X 2 0
      have h2 : (qHomRange (n := 5) (![-2, -1, 1, 2] : Fin 4 → ℚ) 0 4).IsHomogeneous 4 :=
        qHomRange_isHomogeneous (n := 5) (![-2, -1, 1, 2] : Fin 4 → ℚ) (by decide) (by decide)
      exact h1.mul h2
    rw [hlead_val, hsplit, map_add,
      homogeneousComponent_eq_zero_of_totalDegree_lt (by omega : pLow.totalDegree < 5),
      zero_add, MvPolynomial.homogeneousComponent_of_mem htop_hom]
    simp [pTop]

/-- Running repaired Algorithm 3 directly on `ex5Input` produces a verified `5 × 5` determinantal
representation of `ex5Poly`. -/
theorem ex5_alg3_det_eq :
    (pencilMatrix (alg3PencilData ex5Input)).det = ex5Poly :=
  plestenjak_algorithm3_det_eq ex5Input

/-- The inner `7 × 7` matrix `M₇` of Paper Section 5's uniform degree-`≤ 4` representation
(repaired with `p₁₂ + p₂₂ x` at entry `(5, 1)`, fixing `[Plest17-E5]`). -/
noncomputable def sec5MatM7 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  !![-bivX, 1, 0, 0, 0, 0, 0;
     0, -bivX, 1, 0, 0, 0, 0;
     0, 0, -bivX, 1, 0, 0, 0;
     MvPolynomial.C (c 0 0), MvPolynomial.C (c 1 0), MvPolynomial.C (c 2 0),
       MvPolynomial.C (c 3 0) + MvPolynomial.C (c 4 0) * bivX, -bivY, 0, 0;
     MvPolynomial.C (c 0 1), MvPolynomial.C (c 1 1),
       MvPolynomial.C (c 2 1) + MvPolynomial.C (c 3 1) * bivX, 0, 1, -bivY, 0;
     MvPolynomial.C (c 0 2) + MvPolynomial.C (c 0 3) * bivY,
       MvPolynomial.C (c 1 2) + MvPolynomial.C (c 2 2) * bivX, 0, 0, 0, 1, -bivY;
     MvPolynomial.C (c 1 3) * bivX + MvPolynomial.C (c 0 4) * bivY, 0, 0, 0, 0, 0, 1]

/-- Repaired Section 5 uniform `7 × 7` pencil `A + x B + y C = -M₇` (Paper Section 5,
fixing `[Plest17-E5]` `c₂₂ → p₂₂` with the leading minus sign for odd order `7`). -/
noncomputable def sec5Uniform7x7 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  -sec5MatM7 c

/-- Constant matrix `A` of the Section 5 uniform `7 × 7` pencil. -/
def sec5Uniform7x7A {R : Type*} [CommRing R] (c : ℕ → ℕ → R) : Matrix (Fin 7) (Fin 7) R :=
  !![0, -1, 0, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0;
     -c 0 0, -c 1 0, -c 2 0, -c 3 0, 0, 0, 0;
     -c 0 1, -c 1 1, -c 2 1, 0, -1, 0, 0;
     -c 0 2, -c 1 2, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, -1]

/-- `x`-coefficient matrix `B` of the Section 5 uniform `7 × 7` pencil. -/
def sec5Uniform7x7B {R : Type*} [CommRing R] (c : ℕ → ℕ → R) : Matrix (Fin 7) (Fin 7) R :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, -c 4 0, 0, 0, 0;
     0, 0, -c 3 1, 0, 0, 0, 0;
     0, -c 2 2, 0, 0, 0, 0, 0;
     -c 1 3, 0, 0, 0, 0, 0, 0]

/-- `y`-coefficient matrix `C` of the Section 5 uniform `7 × 7` pencil. -/
def sec5Uniform7x7C {R : Type*} [CommRing R] (c : ℕ → ℕ → R) : Matrix (Fin 7) (Fin 7) R :=
  !![0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     -c 0 3, 0, 0, 0, 0, 0, 1;
     -c 0 4, 0, 0, 0, 0, 0, 0]

/-- The affine pencil `A + x B + y C` agrees entrywise with `sec5Uniform7x7 c`. -/
theorem sec5Uniform7x7_eq_affine {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix.of (fun i j : Fin 7 =>
      MvPolynomial.C (sec5Uniform7x7A c i j) +
        MvPolynomial.C (sec5Uniform7x7B c i j) * bivX +
        MvPolynomial.C (sec5Uniform7x7C c i j) * bivY) = sec5Uniform7x7 c := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (simp [sec5Uniform7x7, sec5MatM7, sec5Uniform7x7A, sec5Uniform7x7B, sec5Uniform7x7C]; try ring)

private noncomputable def sec5LeftY {R : Type*} [CommRing R] :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i = 3 ∧ j = 4 then bivY
    else if i = 3 ∧ j = 5 then bivY ^ 2
    else if i = 3 ∧ j = 6 then bivY ^ 3
    else 0

private noncomputable def sec5RightX {R : Type*} [CommRing R] :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i = 1 ∧ j = 0 then bivX
    else if i = 2 ∧ j = 0 then bivX ^ 2
    else if i = 3 ∧ j = 0 then bivX ^ 3
    else 0

private theorem det_sec5LeftY {R : Type*} [CommRing R] :
    (sec5LeftY (R := R)).det = 1 := by
  have hut : (sec5LeftY (R := R)).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    fin_cases i <;> fin_cases j <;> simp at hij' <;> simp [sec5LeftY]
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun i _ => ?_
  fin_cases i <;> simp [sec5LeftY]

private theorem det_sec5RightX {R : Type*} [CommRing R] :
    (sec5RightX (R := R)).det = 1 := by
  have hlt : (sec5RightX (R := R)).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp at hij' <;> simp [sec5RightX]
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  fin_cases i <;> simp [sec5RightX]

private noncomputable def sec5MRCol0 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Fin 7 → MvPolynomial (Fin 2) R :=
  ![0, 0, 0,
    MvPolynomial.C (c 0 0) + MvPolynomial.C (c 1 0) * bivX +
      MvPolynomial.C (c 2 0) * bivX ^ 2 +
      (MvPolynomial.C (c 3 0) + MvPolynomial.C (c 4 0) * bivX) * bivX ^ 3,
    MvPolynomial.C (c 0 1) + MvPolynomial.C (c 1 1) * bivX +
      (MvPolynomial.C (c 2 1) + MvPolynomial.C (c 3 1) * bivX) * bivX ^ 2,
    (MvPolynomial.C (c 0 2) + MvPolynomial.C (c 0 3) * bivY) +
      (MvPolynomial.C (c 1 2) + MvPolynomial.C (c 2 2) * bivX) * bivX,
    MvPolynomial.C (c 1 3) * bivX + MvPolynomial.C (c 0 4) * bivY]

private noncomputable def sec5MatMR {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j => if j = 0 then sec5MRCol0 c i else sec5MatM7 c i j

private theorem sec5MatM7_mul_rightX {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    sec5MatM7 c * sec5RightX = sec5MatMR c := by
  apply Matrix.ext
  intro i j
  by_cases hj : j = 0
  · subst hj
    fin_cases i <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_succ, sec5MatM7, sec5RightX, sec5MatMR, sec5MRCol0];
        try ring)
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [sec5RightX, sec5MatMR, hj]
    · intro k _ hkj
      simp [sec5RightX, hkj, hj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

private noncomputable def sec5Block11 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) R) :=
  !![0, 1, 0, 0;
     0, -bivX, 1, 0;
     0, 0, -bivX, 1;
     ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range (5 - a),
       MvPolynomial.C (c a b) * bivX ^ a * bivY ^ b,
       MvPolynomial.C (c 1 0) + MvPolynomial.C (c 1 1) * bivY +
         (MvPolynomial.C (c 1 2) + MvPolynomial.C (c 2 2) * bivX) * bivY ^ 2,
       MvPolynomial.C (c 2 0) + (MvPolynomial.C (c 2 1) + MvPolynomial.C (c 3 1) * bivX) * bivY,
       MvPolynomial.C (c 3 0) + MvPolynomial.C (c 4 0) * bivX]

private noncomputable def sec5Block22 {R : Type*} [CommRing R] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) R) :=
  !![1, -bivY, 0;
     0, 1, -bivY;
     0, 0, 1]

private noncomputable def sec5LMRRow3 {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Fin 7 → MvPolynomial (Fin 2) R :=
  ![∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range (5 - a),
      MvPolynomial.C (c a b) * bivX ^ a * bivY ^ b,
    MvPolynomial.C (c 1 0) + MvPolynomial.C (c 1 1) * bivY +
      (MvPolynomial.C (c 1 2) + MvPolynomial.C (c 2 2) * bivX) * bivY ^ 2,
    MvPolynomial.C (c 2 0) + (MvPolynomial.C (c 2 1) + MvPolynomial.C (c 3 1) * bivX) * bivY,
    MvPolynomial.C (c 3 0) + MvPolynomial.C (c 4 0) * bivX,
    0, 0, 0]

private noncomputable def sec5MatLMR {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  Matrix.of fun i j => if i = 3 then sec5LMRRow3 c j else sec5MatMR c i j

private theorem sec5LeftY_mul_matMR {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    sec5LeftY * sec5MatMR c = sec5MatLMR c := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = 3
  · subst hi
    fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_range_succ,
        sec5LeftY, sec5MatMR, sec5MRCol0, sec5MatM7, sec5MatLMR, sec5LMRRow3]; try ring)
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [sec5LeftY, sec5MatLMR, hi]
    · intro k _ hki
      simp [sec5LeftY, hki.symm, hi]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

private theorem finSum_inl_0 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inl (0 : Fin 4)) = (0 : Fin 7) := by decide
private theorem finSum_inl_1 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inl (1 : Fin 4)) = (1 : Fin 7) := by decide
private theorem finSum_inl_2 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inl (2 : Fin 4)) = (2 : Fin 7) := by decide
private theorem finSum_inl_3 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inl (3 : Fin 4)) = (3 : Fin 7) := by decide
private theorem finSum_inr_0 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inr (0 : Fin 3)) = (4 : Fin 7) := by decide
private theorem finSum_inr_1 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inr (1 : Fin 3)) = (5 : Fin 7) := by decide
private theorem finSum_inr_2 :
    finSumFinEquiv (m := 4) (n := 3) (Sum.inr (2 : Fin 3)) = (6 : Fin 7) := by decide

/-- **Symbolic Determinant Identity for Section 5's Uniform `7 × 7` Pencil (Arbitrary Commutative
Ring `R`, Repaired `[Plest17-E5]`):**
Over ANY commutative ring `R`, `det (sec5Uniform7x7 c)` equals the full degree-`≤ 4` bivariate
polynomial `∑_{i+j ≤ 4} c_{i,j} x^i y^j`. -/
theorem sec5Uniform7x7_det_eq {R : Type*} [CommRing R] (c : ℕ → ℕ → R) :
    (sec5Uniform7x7 c).det =
      ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
        MvPolynomial.C (c i j) * bivX ^ i * bivY ^ j := by
  let P : MvPolynomial (Fin 2) R :=
    ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range (5 - i),
      MvPolynomial.C (c i j) * bivX ^ i * bivY ^ j
  have hdet_neg : (sec5Uniform7x7 c).det = -(sec5MatM7 c).det := by
    unfold sec5Uniform7x7
    rw [Matrix.det_neg]
    have hm1 : (-1 : MvPolynomial (Fin 2) R) ^ Fintype.card (Fin 7) = -1 := by
      rw [Fintype.card_fin]; norm_num
    rw [hm1, neg_one_mul]
  rw [hdet_neg]
  have hdetN : (sec5MatM7 c).det = (sec5MatLMR c).det := by
    calc (sec5MatM7 c).det
        = (sec5LeftY * (sec5MatM7 c * sec5RightX)).det := by
            rw [Matrix.det_mul, Matrix.det_mul, det_sec5LeftY, det_sec5RightX, one_mul, mul_one]
      _ = (sec5MatLMR c).det := by rw [sec5MatM7_mul_rightX, sec5LeftY_mul_matMR]
  rw [hdetN]
  let e : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv (m := 4) (n := 3)
  let B := (sec5MatLMR c).reindex e.symm e.symm
  have hBdet : (sec5MatLMR c).det = B.det := (Matrix.det_reindex_self e.symm _).symm
  rw [hBdet, ← Matrix.fromBlocks_toBlocks B]
  have hB12 : B.toBlocks₁₂ = 0 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B, e, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSum_inl_0, finSum_inl_1, finSum_inl_2, finSum_inl_3,
        finSum_inr_0, finSum_inr_1, finSum_inr_2,
        sec5MatLMR, sec5LMRRow3, sec5MatMR, sec5MatM7]
  have hB11_eq : B.toBlocks₁₁ = sec5Block11 c := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B, e, Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSum_inl_0, finSum_inl_1, finSum_inl_2, finSum_inl_3,
        sec5MatLMR, sec5LMRRow3, sec5MatMR, sec5MRCol0, sec5MatM7, sec5Block11]
  have hB22_eq : B.toBlocks₂₂ = sec5Block22 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [B, e, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSum_inr_0, finSum_inr_1, finSum_inr_2,
        sec5MatLMR, sec5MatMR, sec5MatM7, sec5Block22]
  rw [hB12, hB11_eq, hB22_eq, Matrix.det_fromBlocks_zero₁₂]
  have hB22 : (sec5Block22 (R := R)).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [sec5Block22]
  have hB11 : (sec5Block11 c).det = -P := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    have hsub3 : ((sec5Block11 c).submatrix (3 : Fin 4).succAbove Fin.succ).det = 1 := by
      rw [Matrix.det_fin_three]
      simp [sec5Block11, Fin.succAbove]
    rw [hsub3]
    simp [sec5Block11, P]
    ring
  rw [hB11, hB22, mul_one, neg_neg]

/-- Every bivariate polynomial `p` of degree `≤ 4` over **any** commutative ring `R` (square-free
or not, without root-finding or factorization) admits an explicit uniform `7 × 7` affine
determinantal representation (Paper Section 5). -/
theorem sec5Uniform7x7_hasDetRep {R : Type*} [CommRing R] {p : MvPolynomial (Fin 2) R}
    (hdeg : p.totalDegree ≤ 4) : HasDetRep R p 7 := by
  refine ⟨mkBivAffineDetRep
    (sec5Uniform7x7A (bivCoeff p))
    (sec5Uniform7x7B (bivCoeff p))
    (sec5Uniform7x7C (bivCoeff p)) ?_⟩
  rw [sec5Uniform7x7_eq_affine, sec5Uniform7x7_det_eq]
  exact (bivPoly_eq_double_sum hdeg).symm

/-- The published (unrepaired) Section 5 uniform `7 × 7` matrix where entry `(5, 1)` prints
`p₁₂ + c₂₂ x` instead of `p₁₂ + p₂₂ x`. -/
noncomputable def sec5Uniform7x7Printed {R : Type*} [CommRing R] (c : ℕ → ℕ → R) (c22 : R) :
    Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 2) R) :=
  sec5Uniform7x7 (fun i j => if i = 2 ∧ j = 2 then c22 else c i j)

/-- **Symbolic Erratum Witness for Section 5 Uniform `7 × 7` Pencil (`[Plest17-E5]`):**
Over ANY commutative ring `R`, substituting an unrelated coefficient `c₂₂` for `p₂₂` at entry
`(5, 1)` perturbs the determinant by exactly `(c₂₂ - p₂₂) x² y²`. -/
theorem sec5Uniform7x7_e5_perturbation {R : Type*} [CommRing R] (c : ℕ → ℕ → R) (c22 : R) :
    (sec5Uniform7x7Printed c c22).det - (sec5Uniform7x7 c).det =
      MvPolynomial.C (c22 - c 2 2) * bivX ^ 2 * bivY ^ 2 := by
  unfold sec5Uniform7x7Printed
  rw [sec5Uniform7x7_det_eq, sec5Uniform7x7_det_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
  norm_num
  ring

end PNP.Plestenjak17MinimalDetRepTheorem
