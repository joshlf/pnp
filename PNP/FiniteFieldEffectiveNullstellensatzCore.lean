/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sharp Effective Finite-Field Nullstellensatz (`Moshkovitz & Yu '21`)

This module formalizes Section 1 and the `|𝔽| - 1` and `d` tightness constructions of Section 2
from Guy Moshkovitz and Jeffery Yu (*Sharp Effective Finite-Field Nullstellensatz*,
*Amer. Math. Monthly* **130**(8):719–727, 2023, `doi:10.1080/00029890.2023.2230810`; full text
`arXiv:2111.09305v3`, `doi:10.48550/arXiv.2111.09305`), with zero black boxes:

1. **Functional Equivalence, Ideal Characterization, and Trivial Baseline (`Section 1`):**
   - `ZeroSet F P` (`{x : Fin n → F | ∀ i, eval x (P i) = 0}`), `FuncEq F P Q` (`∀ x, eval x P =
     eval x Q`), and the constructive variable-degree reduction operator `reduceFieldPoly F p`
     reducing every exponent `e ≥ 1` modulo `X_i^{|F|} - X_i` to `1 + (e - 1) % (|F| - 1)` without
     increasing `totalDegree`.
   - Proves the multivariate low-degree grid vanishing theorem
     (`mvPoly_eq_zero_of_degreeOf_lt_card`) and exact finite-field ideal characterization
     (`funcEq_iff_ideal_fieldPolys`: `P ≡ Q` over `F^n` iff `P - Q ∈ ⟨X_i^{|F|} - X_i⟩`), alongside
     the trivial Lagrange baseline `n * (|F| - 1)` (`trivial_finite_field_nullstellensatz_ub`).
2. **Theorem 1 (`D = m d (|F| - 1)`) and Weak Corollary (`Section 2`):**
   - Explicit polynomial-method witnesses `my21IndicatorTerm F P i := P_i^{q-2} ∏_{j > i}
     (1 - P_j^{q-1})` and `my21IndicatorPoly F P`, with formal polynomial telescoping identity
     `∑ i, I_i * P_i = 1 - ∏ j, (1 - P_j^{q - 1})` (`my21IndicatorPoly_eq_one_sub_prod`).
   - Proves `my21_theorem1_sharp_finite_field_nullstellensatz` (`D = m * d * (|F| - 1)`
     independent of `n`, together with the explicit `⟨X_i^{|F|} - X_i⟩` ideal identity) and
     `my21_corollary_weak_finite_field_nullstellensatz` (`Q = 1`: `D = m * d * (|F| - 1) - d`),
     plus heterogeneous degree bounds and `List`-indexed Nullstellensatz bridges.
3. **Lucas's Theorem over `ZMod p` and Sharp `|F| - 1` Lower Bound (`Section 3`):**
   - Complete inline proof of Lucas's theorem over `ZMod p` via Freshman's Dream `(1 + X)^p = 1 +
     X^p` (`lucas_step_zmod`, `lucas_digit_ne_zero_iff`) and exact base-`p` digit dominance for
     `C(p^k - 2, (p^k - 1) / 2) ≢ 0 (mod p)` when `p ≥ 3` (`binom_pow_prime_sub_two_ne_zero`).
   - Proves `sq_add_one_ne_zero_of_card_mod_four_eq_three` for every finite field with `|F| ≡ 3
     (mod 4)` (in particular `ZMod p` and `GaloisField p k` for `p ≡ 3 mod 4`, odd `k`), and
     constructs `reducedInvX2Plus1` to prove `|F| - 1 ≤ natDegree R` (and `|F| - 1 ≤ polyDeg R`)
     for every `1 ≡ R * (x^2 + 1)` (`my21_tight_card_prime_power_lb`).
4. **Sharp `d` Lower Bound via `P = H^2 + 1` and Elementary Symmetric Polynomials (`Section 4`):**
   - Proves `my21_tight_degree_H_lb` for every multilinear polynomial `H` (`∀ i, H.degreeOf i ≤ 1`,
     `1 ≤ polyDeg H`), showing `Z_F(H^2 + 1) = ∅`, `polyDeg (H^2 + 1) = 2 * polyDeg H`, and
     `polyDeg H * (|F| - 1) ≤ polyDeg R` for every `1 ≡ R * (H^2 + 1)`, instantiated concretely on
     the elementary symmetric polynomials `elemSymPoly F n k` (`my21_tight_degree_elemSym_lb`).

## References

- Guy Moshkovitz and Jeffery Yu (2023), *Sharp Effective Finite-Field Nullstellensatz*,
  *Amer. Math. Monthly* **130**(8):719–727 (`doi:10.1080/00029890.2023.2230810`; full version
  `arXiv:2111.09305v3`, `doi:10.48550/arXiv.2111.09305`).
- Édouard Lucas (1878), *Théorie des Fonctions Numériques Simplement Périodiques*, *Amer. J. Math.*
  1(4):184–240, 289–321.
-/

set_option autoImplicit false

namespace PNP.FiniteFieldEffectiveNullstellensatzCore

open scoped BigOperators
open PNP.AlgebraicProofCore (polyDeg polyDeg_X_le polyDeg_sum_le)

open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Zero Sets, Functional Equivalence, & Ideal Characterization -/

section FunctionalEquivalenceAndIdeal

/-- Zero set over `F` of an `m`-tuple of `n`-variate polynomials `P : Fin m → MvPolynomial (Fin n) F`. -/
def ZeroSet (F : Type) [CommRing F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) : Set (Fin n → F) :=
  {x : Fin n → F | ∀ i : Fin m, MvPolynomial.eval x (P i) = 0}

/-- Zero set over `F` of a list of `n`-variate polynomials `axioms`. -/
def ZeroSetList (F : Type) [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) : Set (Fin n → F) :=
  {x : Fin n → F | ∀ f ∈ axioms, MvPolynomial.eval x f = 0}

/-- Zero set of a single `n`-variate polynomial `Q`. -/
def SingleZeroSet (F : Type) [CommRing F] {n : Nat}
    (Q : MvPolynomial (Fin n) F) : Set (Fin n → F) :=
  {x : Fin n → F | MvPolynomial.eval x Q = 0}

/-- Functional equality over `F^n`: `P ≡ Q` means `P(x) = Q(x)` for every `x : Fin n → F`. -/
def FuncEq (F : Type) [CommRing F] {n : Nat}
    (P Q : MvPolynomial (Fin n) F) : Prop :=
  ∀ x : Fin n → F, MvPolynomial.eval x P = MvPolynomial.eval x Q

/-- Reflexivity of functional equality `FuncEq`. -/
theorem funcEq_refl {F : Type} [CommRing F] {n : Nat}
    (P : MvPolynomial (Fin n) F) : FuncEq F P P :=
  fun _ => rfl

/-- Symmetry of functional equality `FuncEq`. -/
theorem funcEq_symm {F : Type} [CommRing F] {n : Nat}
    {P Q : MvPolynomial (Fin n) F} (h : FuncEq F P Q) : FuncEq F Q P :=
  fun x => (h x).symm

/-- Transitivity of functional equality `FuncEq`. -/
theorem funcEq_trans {F : Type} [CommRing F] {n : Nat}
    {P Q R : MvPolynomial (Fin n) F} (h1 : FuncEq F P Q) (h2 : FuncEq F Q R) :
    FuncEq F P R :=
  fun x => (h1 x).trans (h2 x)

/-- Addition congruence for functional equality `FuncEq`. -/
theorem funcEq_add {F : Type} [CommRing F] {n : Nat}
    {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin n) F}
    (h1 : FuncEq F P₁ Q₁) (h2 : FuncEq F P₂ Q₂) :
    FuncEq F (P₁ + P₂) (Q₁ + Q₂) := by
  intro x; simp only [map_add, h1 x, h2 x]

/-- Subtraction congruence for functional equality `FuncEq`. -/
theorem funcEq_sub {F : Type} [CommRing F] {n : Nat}
    {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin n) F}
    (h1 : FuncEq F P₁ Q₁) (h2 : FuncEq F P₂ Q₂) :
    FuncEq F (P₁ - P₂) (Q₁ - Q₂) := by
  intro x; simp only [map_sub, h1 x, h2 x]

/-- Multiplication congruence for functional equality `FuncEq`. -/
theorem funcEq_mul {F : Type} [CommRing F] {n : Nat}
    {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin n) F}
    (h1 : FuncEq F P₁ Q₁) (h2 : FuncEq F P₂ Q₂) :
    FuncEq F (P₁ * P₂) (Q₁ * Q₂) := by
  intro x; simp only [map_mul, h1 x, h2 x]

/-- Finite-sum congruence for functional equality `FuncEq`. -/
theorem funcEq_sum {F ι : Type} [CommRing F] {n : Nat} (s : Finset ι)
    {P Q : ι → MvPolynomial (Fin n) F}
    (h : ∀ i ∈ s, FuncEq F (P i) (Q i)) :
    FuncEq F (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  intro x
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi x

/-- Every finite field has cardinality at least `2`. -/
theorem two_le_card_finiteField (F : Type) [Field F] [Fintype F] : 2 ≤ Fintype.card F := by
  have h1 : (0 : F) ≠ 1 := zero_ne_one
  have hlt : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, h1⟩
  omega

/-- Over a finite field `F` of cardinality `q`, `x ^ (q - 1) = [x ≠ 0]` for all `x : F`. -/
theorem finiteField_pow_card_sub_one_eq_ite (F : Type) [Field F] [Fintype F] (x : F) :
    x ^ (Fintype.card F - 1) = if x = 0 then 0 else 1 := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    exact zero_pow (by omega)
  · simp only [hx, ↓reduceIte]
    exact FiniteField.pow_card_sub_one_eq_one x hx

/-- Total degree of `1` is `0`. -/
theorem polyDeg_one_eq_zero {R : Type} [CommRing R] {n : Nat} :
    polyDeg (1 : MvPolynomial (Fin n) R) = 0 :=
  MvPolynomial.totalDegree_one

/-- Total degree of `C c` is `0`. -/
theorem polyDeg_C_eq_zero {R : Type} [CommRing R] {n : Nat} (c : R) :
    polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) R) = 0 :=
  MvPolynomial.totalDegree_C c

/-- Total degree of `a + b` is at most `max (polyDeg a) (polyDeg b)`. -/
theorem polyDeg_add_le {R : Type} [CommRing R] {n : Nat}
    (a b : MvPolynomial (Fin n) R) : polyDeg (a + b) ≤ max (polyDeg a) (polyDeg b) :=
  MvPolynomial.totalDegree_add a b

/-- Total degree of `a - b` is at most `max (polyDeg a) (polyDeg b)`. -/
theorem polyDeg_sub_le {R : Type} [CommRing R] {n : Nat}
    (a b : MvPolynomial (Fin n) R) : polyDeg (a - b) ≤ max (polyDeg a) (polyDeg b) := by
  change (a - b).totalDegree ≤ max a.totalDegree b.totalDegree
  rw [sub_eq_add_neg]
  simpa only [MvPolynomial.totalDegree_neg] using MvPolynomial.totalDegree_add a (-b)

/-- Total degree of `a * b` is at most `polyDeg a + polyDeg b`. -/
theorem polyDeg_mul_le {R : Type} [CommRing R] {n : Nat}
    (a b : MvPolynomial (Fin n) R) : polyDeg (a * b) ≤ polyDeg a + polyDeg b :=
  MvPolynomial.totalDegree_mul a b

/-- Total degree of `a ^ k` is at most `k * polyDeg a`. -/
theorem polyDeg_pow_le {R : Type} [CommRing R] {n : Nat}
    (a : MvPolynomial (Fin n) R) (k : Nat) : polyDeg (a ^ k) ≤ k * polyDeg a :=
  MvPolynomial.totalDegree_pow a k

/-- Total degree of a finite product is at most the sum of its factors' degrees. -/
theorem polyDeg_prod_le {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polyDeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, polyDeg (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyDeg]
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (polyDeg_mul_le (f a) _) (Nat.add_le_add_left ih _)

/-- Exact total degree of a nonzero power over an integral domain:
`polyDeg (p ^ k) = k * polyDeg p` whenever `p ≠ 0`. -/
theorem polyDeg_pow_eq_of_isDomain {R : Type} [CommRing R] [IsDomain R] {n : Nat}
    {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) :
    ∀ k : Nat, polyDeg (p ^ k) = k * polyDeg p
  | 0 => by simp [polyDeg]
  | k + 1 => by
      have hpk : p ^ k ≠ 0 := pow_ne_zero k hp
      change (p ^ (k + 1)).totalDegree = (k + 1) * p.totalDegree
      rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain hpk hp]
      have ih := polyDeg_pow_eq_of_isDomain hp k
      dsimp only [polyDeg] at ih
      rw [ih, Nat.succ_mul]

/-- If `p` is nonzero over a domain and `polyDeg q < polyDeg p`, then
`polyDeg (p + q) = polyDeg p`. -/
theorem polyDeg_add_eq_left_of_lt {R : Type} [CommRing R] {n : Nat}
    {p q : MvPolynomial (Fin n) R} (hlt : polyDeg q < polyDeg p) :
    polyDeg (p + q) = polyDeg p := by
  apply le_antisymm
  · exact le_trans (polyDeg_add_le p q) (max_le le_rfl (le_of_lt hlt))
  · by_contra hnot
    have hlt2 : polyDeg (p + q) < polyDeg p := Nat.lt_of_not_le hnot
    have hp_eq : p = (p + q) + (-q) := by ring
    have hle : polyDeg p ≤ max (polyDeg (p + q)) (polyDeg (-q)) := by
      nth_rw 1 [hp_eq]
      exact polyDeg_add_le (p + q) (-q)
    rw [show polyDeg (-q) = polyDeg q from MvPolynomial.totalDegree_neg q] at hle
    omega

/-- **Multivariate Low-Degree Grid Vanishing (Combinatorial Nullstellensatz Grid Lemma):**
Over any integral domain `R`, if `f : MvPolynomial (Fin n) R` has individual degree
`f.degreeOf i < (S i).card` in every variable and vanishes on the Cartesian grid `∏ i, S i`,
then `f = 0` as a formal polynomial. -/
theorem mvPoly_eq_zero_of_degreeOf_lt_card {R : Type} [CommRing R] [IsDomain R] :
    ∀ {n : Nat} (f : MvPolynomial (Fin n) R) (S : Fin n → Finset R),
      (∀ i : Fin n, f.degreeOf i < (S i).card) →
      (∀ x : Fin n → R, (∀ i : Fin n, x i ∈ S i) → MvPolynomial.eval x f = 0) →
      f = 0
  | 0, f, _, _, heval => by
      have hC := f.eq_C_of_isEmpty
      have h0 := heval (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      rw [hC, MvPolynomial.eval_C] at h0
      rw [hC, h0, map_zero]
  | n + 1, f, S, hdeg, heval => by
      by_contra hf_ne
      let f' : Polynomial (MvPolynomial (Fin n) R) := MvPolynomial.finSuccEquiv R n f
      have hf'_ne : f' ≠ 0 := (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv R n)).mpr hf_ne
      let k := f'.natDegree
      let lc := f'.leadingCoeff
      have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf'_ne
      have hdeg_lc : ∀ j : Fin n, lc.degreeOf j < (S j.succ).card := by
        intro j
        refine lt_of_le_of_lt (MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_) (hdeg j.succ)
        have hcoeff_ne : f.coeff (m.cons k) ≠ 0 := by
          rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hm
        have hmem_f : m.cons k ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
        have hle := MvPolynomial.monomial_le_degreeOf j.succ hmem_f
        simpa using hle
      have hlc_zero_on_grid : ∃ xt : Fin n → R,
          (∀ j : Fin n, xt j ∈ S j.succ) ∧ MvPolynomial.eval xt lc ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hlc_ne (mvPoly_eq_zero_of_degreeOf_lt_card lc (fun j => S j.succ) hdeg_lc hnone)
      obtain ⟨xt, hxt_mem, hxt_ne⟩ := hlc_zero_on_grid
      let g : Polynomial R := f'.map (MvPolynomial.eval xt)
      have hg_deg : g.natDegree = k :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval xt) hxt_ne
      have hg_ne : g ≠ 0 := by
        intro hg0
        have : g.leadingCoeff = 0 := by rw [hg0, Polynomial.leadingCoeff_zero]
        rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval xt) hxt_ne] at this
        exact hxt_ne this
      have hk_lt : g.natDegree < (S 0).card := by
        rw [hg_deg]
        simpa [f', k, MvPolynomial.natDegree_finSuccEquiv] using hdeg 0
      have hroots_sub : S 0 ⊆ g.roots.toFinset := by
        intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
        have hev := heval (Fin.cons y xt) (fun i => by
          cases i using Fin.cases with
          | zero => exact hy
          | succ j => exact hxt_mem j)
        rwa [MvPolynomial.eval_eq_eval_mv_eval'] at hev
      have hcard_le : (S 0).card ≤ g.natDegree :=
        le_trans (Finset.card_le_card hroots_sub)
          (le_trans g.roots.toFinset_card_le g.card_roots')
      omega

/-- Reduction of a natural exponent modulo `q - 1` preserving positive residues:
`reduceExp q 0 = 0`, and for `e ≥ 1` (`q ≥ 2`), `1 + (e - 1) % (q - 1) ∈ {1, ..., q - 1}`. -/
def reduceExp (q e : Nat) : Nat :=
  if e = 0 then 0 else 1 + (e - 1) % (q - 1)

/-- `reduceExp q e < q` whenever `2 ≤ q`. -/
theorem reduceExp_lt {q : Nat} (hq : 2 ≤ q) (e : Nat) : reduceExp q e < q := by
  dsimp only [reduceExp]
  split_ifs with he
  · omega
  · have hm : (e - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    omega

/-- `reduceExp q e ≤ e` whenever `2 ≤ q`. -/
theorem reduceExp_le {q : Nat} (_hq : 2 ≤ q) (e : Nat) : reduceExp q e ≤ e := by
  dsimp only [reduceExp]
  split_ifs with he
  · omega
  · have hm : (e - 1) % (q - 1) ≤ e - 1 := Nat.mod_le _ _
    omega

/-- Over a finite field `F` of cardinality `q`, `(x : F) ^ (reduceExp q e) = x ^ e`. -/
theorem finiteField_pow_reduceExp (F : Type) [Field F] [Fintype F] (x : F) (e : Nat) :
    x ^ reduceExp (Fintype.card F) e = x ^ e := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  dsimp only [reduceExp]
  split_ifs with he
  · subst he; simp
  · have hdiv : e = 1 + (e - 1) % (Fintype.card F - 1) +
        (Fintype.card F - 1) * ((e - 1) / (Fintype.card F - 1)) := by
      have hm := Nat.div_add_mod (e - 1) (Fintype.card F - 1)
      omega
    by_cases hx : x = 0
    · subst hx
      have hpos1 : 0 < 1 + (e - 1) % (Fintype.card F - 1) := by omega
      have hpos2 : 0 < e := by omega
      rw [zero_pow (by omega), zero_pow (by omega)]
    · nth_rw 2 [hdiv]
      rw [pow_add, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, mul_one,
        ← pow_add]

/-- Over any commutative ring `R`, `X_i ^ e - X_i ^ (reduceExp q e)` is a polynomial multiple of
`X_i ^ q - X_i` whenever `2 ≤ q`. -/
theorem pow_sub_pow_reduceExp_dvd {R : Type} [CommRing R] {n q : Nat} (hq : 2 ≤ q)
    (v : Fin n) (e : Nat) :
    ∃ c : MvPolynomial (Fin n) R,
      MvPolynomial.X v ^ e - MvPolynomial.X v ^ reduceExp q e =
        c * (MvPolynomial.X v ^ q - MvPolynomial.X v) := by
  dsimp only [reduceExp]
  split_ifs with he
  · subst he; exact ⟨0, by simp⟩
  · have hdiv : e = (1 + (e - 1) % (q - 1)) + (q - 1) * ((e - 1) / (q - 1)) := by
      have hm := Nat.div_add_mod (e - 1) (q - 1)
      omega
    let r := 1 + (e - 1) % (q - 1)
    let k := (e - 1) / (q - 1)
    have hr : 1 ≤ r := by dsimp only [r]; omega
    suffices hstep : ∀ m : Nat, ∃ c : MvPolynomial (Fin n) R,
        MvPolynomial.X v ^ (r + (q - 1) * m) - MvPolynomial.X v ^ r =
          c * (MvPolynomial.X v ^ q - MvPolynomial.X v) by
      obtain ⟨c, hc⟩ := hstep k
      refine ⟨c, ?_⟩
      change MvPolynomial.X v ^ e - MvPolynomial.X v ^ r = _
      rw [hdiv]
      exact hc
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
        obtain ⟨c, hc⟩ := ih
        let e' := r + (q - 1) * m
        have he'1 : 1 ≤ e' := by dsimp only [e']; omega
        have hstep1 : r + (q - 1) * (m + 1) = (e' - 1) + q := by
          dsimp only [e']; rw [Nat.mul_add, Nat.mul_one]; omega
        have hpow : (MvPolynomial.X v : MvPolynomial (Fin n) R) ^ e' =
            MvPolynomial.X v ^ (e' - 1) * MvPolynomial.X v := by
          rw [← pow_succ, Nat.sub_add_cancel he'1]
        refine ⟨MvPolynomial.X v ^ (e' - 1) + c, ?_⟩
        rw [hstep1, pow_add, add_mul, ← hc, hpow]
        ring

/-- Monomial-wise exponent reduction map modulo `⟨X_i^q - X_i⟩` (`q = Fintype.card F`). -/
def clampFieldMono (q n : Nat) (μ : Fin n →₀ Nat) : Fin n →₀ Nat where
  toFun i := reduceExp q (μ i)
  support := μ.support
  mem_support_toFun i := by
    simp only [Finsupp.mem_support_iff, reduceExp]
    split_ifs with h
    · simp [h]
    · exact ⟨fun _ => by omega, fun _ => h⟩

@[simp]
private theorem clampFieldMono_apply (q n : Nat) (μ : Fin n →₀ Nat) (i : Fin n) :
    clampFieldMono q n μ i = reduceExp q (μ i) := rfl

/-- Reduce a multivariate polynomial `p` modulo `⟨X_i^{|F|} - X_i⟩` so every variable has degree
strictly less than `|F|`. -/
noncomputable def reduceFieldPoly (F : Type) [CommRing F] [Fintype F] {n : Nat}
    (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ μ ∈ p.support, MvPolynomial.monomial (clampFieldMono (Fintype.card F) n μ) (p.coeff μ)

/-- Every variable in `reduceFieldPoly F p` has individual degree strictly less than `|F|`. -/
theorem reduceFieldPoly_degreeOf_lt (F : Type) [Field F] [Fintype F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (i : Fin n) :
    (reduceFieldPoly F p).degreeOf i < Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  rw [MvPolynomial.degreeOf_lt_iff (Nat.zero_lt_of_lt hq)]
  intro m hm
  rw [reduceFieldPoly] at hm
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.mp hmem with ⟨μ, _, hm'⟩
  have hmeq : m = clampFieldMono (Fintype.card F) n μ :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst hmeq
  exact reduceExp_lt hq (μ i)

/-- `reduceFieldPoly F p` does not increase `totalDegree`. -/
theorem reduceFieldPoly_totalDegree_le (F : Type) [Field F] [Fintype F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    polyDeg (reduceFieldPoly F p) ≤ polyDeg p := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  dsimp only [polyDeg, MvPolynomial.totalDegree, reduceFieldPoly]
  refine le_trans (Finset.sup_mono MvPolynomial.support_sum) (Finset.sup_le fun μ hμ => ?_)
  rw [Finset.mem_biUnion] at hμ
  rcases hμ with ⟨ν, hν, hμ'⟩
  have hteq : μ = clampFieldMono (Fintype.card F) n ν :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ')
  subst hteq
  refine le_trans ?_ (Finset.le_sup (f := fun σ : Fin n →₀ Nat => σ.sum fun _ e => e) hν)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum fun i _ => reduceExp_le hq (ν i)

/-- `reduceFieldPoly F p` is functionally equal to `p` over `F^n`. -/
theorem reduceFieldPoly_funcEq (F : Type) [Field F] [Fintype F] {n : Nat}
    (p : MvPolynomial (Fin n) F) : FuncEq F (reduceFieldPoly F p) p := by
  intro x
  rw [reduceFieldPoly, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [clampFieldMono_apply, finiteField_pow_reduceExp]

/-- Prefix-clamping helper `clampFieldPrefix q n k μ` reducing coordinates `< k`. -/
def clampFieldPrefix (q n k : Nat) (μ : Fin n →₀ Nat) : Fin n →₀ Nat where
  toFun i := if i.val < k then reduceExp q (μ i) else μ i
  support := μ.support
  mem_support_toFun i := by
    simp only [Finsupp.mem_support_iff]
    split_ifs with hik
    · dsimp only [reduceExp]
      split_ifs with h0
      · simp [h0]
      · exact ⟨fun _ => by omega, fun _ => h0⟩
    · rfl

private theorem clampFieldPrefix_zero (q n : Nat) (μ : Fin n →₀ Nat) :
    clampFieldPrefix q n 0 μ = μ := by
  ext i; simp [clampFieldPrefix]

private theorem clampFieldPrefix_full (q n : Nat) (μ : Fin n →₀ Nat) :
    clampFieldPrefix q n n μ = clampFieldMono q n μ := by
  ext i; simp [clampFieldPrefix, clampFieldMono]

/-- Every polynomial `p` differs from `reduceFieldPoly F p` by an explicit element of
`⟨X_0^{|F|} - X_0, ..., X_{n-1}^{|F|} - X_{n-1}⟩`. -/
theorem sub_reduceFieldPoly_mem_fieldIdeal (F : Type) [Field F] [Fintype F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    ∃ C : Fin n → MvPolynomial (Fin n) F,
      p - reduceFieldPoly F p =
        ∑ i : Fin n, C i * (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i) := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  have hmono : ∀ (μ : Fin n →₀ Nat), ∃ c : Fin n → MvPolynomial (Fin n) F,
      MvPolynomial.monomial μ (1 : F) -
          MvPolynomial.monomial (clampFieldMono (Fintype.card F) n μ) 1 =
        ∑ i : Fin n, c i * (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i) := by
    intro μ
    have hstep : ∀ (k : Nat) (hk : k ≤ n), ∃ c : Fin n → MvPolynomial (Fin n) F,
        MvPolynomial.monomial μ (1 : F) -
            MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n k μ) 1 =
          ∑ i : Fin n, c i * (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i) := by
      intro k
      induction k with
      | zero =>
          intro _
          refine ⟨fun _ => 0, ?_⟩
          rw [clampFieldPrefix_zero, sub_self, Finset.sum_eq_zero (fun _ _ => zero_mul _)]
      | succ k ih =>
          intro hk
          obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hk)
          let vk : Fin n := ⟨k, hk⟩
          let rest : Fin n →₀ Nat :=
            (clampFieldPrefix (Fintype.card F) n k μ) - Finsupp.single vk (μ vk)
          have hpre_k : clampFieldPrefix (Fintype.card F) n k μ =
              rest + Finsupp.single vk (μ vk) := by
            ext j
            simp only [rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              clampFieldPrefix]
            by_cases hjk : j = vk
            · subst hjk; simp [vk]
            · simp [Ne.symm hjk]
          have hpre_succ : clampFieldPrefix (Fintype.card F) n (k + 1) μ =
              rest + Finsupp.single vk (reduceExp (Fintype.card F) (μ vk)) := by
            ext j
            simp only [rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              clampFieldPrefix]
            by_cases hjk : j = vk
            · subst hjk; simp [vk]
            · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
              have hlt_j : j.val < k + 1 ↔ j.val < k := by omega
              simp only [Finsupp.coe_mk, Ne.symm hjk, ↓reduceIte, tsub_zero, add_zero, hlt_j]
          obtain ⟨ck, hck⟩ := pow_sub_pow_reduceExp_dvd (R := F) (n := n) hq vk (μ vk)
          have hdiff_k : MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n k μ) (1 : F) -
              MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n (k + 1) μ) 1 =
              (MvPolynomial.monomial rest 1 * ck) *
                (MvPolynomial.X vk ^ Fintype.card F - MvPolynomial.X vk) := by
            rw [hpre_k, hpre_succ]
            have hm1 : MvPolynomial.monomial (rest + Finsupp.single vk (μ vk)) (1 : F) =
                MvPolynomial.monomial rest 1 * MvPolynomial.X vk ^ μ vk := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            have hm2 : MvPolynomial.monomial (rest + Finsupp.single vk (reduceExp (Fintype.card F) (μ vk)))
                (1 : F) =
                MvPolynomial.monomial rest 1 *
                  MvPolynomial.X vk ^ reduceExp (Fintype.card F) (μ vk) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
            rw [hm1, hm2, ← mul_sub, hck]
            ring
          refine ⟨fun i => c i + if i = vk then MvPolynomial.monomial rest 1 * ck else 0, ?_⟩
          have hteles : MvPolynomial.monomial μ (1 : F) -
              MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n (k + 1) μ) 1 =
              (MvPolynomial.monomial μ (1 : F) -
                MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n k μ) 1) +
              (MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n k μ) 1 -
                MvPolynomial.monomial (clampFieldPrefix (Fintype.card F) n (k + 1) μ) 1) := by
            ring
          rw [hteles, hc, hdiff_k]
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
    obtain ⟨c, hc⟩ := hstep n le_rfl
    rw [clampFieldPrefix_full] at hc
    exact ⟨c, hc⟩
  choose cOf hcOf using hmono
  refine ⟨fun i => ∑ μ ∈ p.support, MvPolynomial.C (p.coeff μ) * cOf μ i, ?_⟩
  have hlhs : p - reduceFieldPoly F p = ∑ μ ∈ p.support,
      MvPolynomial.C (p.coeff μ) *
        (MvPolynomial.monomial μ (1 : F) -
          MvPolynomial.monomial (clampFieldMono (Fintype.card F) n μ) 1) := by
    nth_rw 1 [MvPolynomial.as_sum p]
    rw [reduceFieldPoly, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hlhs]
  simp_rw [hcOf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => by ring

/-- **Exact Finite-Field Ideal Characterization of Functional Equality:**
Over any finite field `F`, `FuncEq F P Q` holds if and only if `P - Q` lies in the ideal
`⟨X_0^{|F|} - X_0, ..., X_{n-1}^{|F|} - X_{n-1}⟩`. -/
theorem funcEq_iff_ideal_fieldPolys (F : Type) [Field F] [Fintype F] {n : Nat}
    (P Q : MvPolynomial (Fin n) F) :
    FuncEq F P Q ↔ ∃ C : Fin n → MvPolynomial (Fin n) F,
      P = Q + ∑ i : Fin n, C i * (MvPolynomial.X i ^ Fintype.card F - MvPolynomial.X i) := by
  constructor
  · intro hPQ
    let D := P - Q
    have hD_zero : ∀ x : Fin n → F, MvPolynomial.eval x D = 0 := fun x => by
      dsimp only [D]; rw [map_sub, hPQ x, sub_self]
    have hred_zero : reduceFieldPoly F D = 0 := by
      refine mvPoly_eq_zero_of_degreeOf_lt_card (reduceFieldPoly F D) (fun _ => Finset.univ)
        (fun i => by simpa [Finset.card_univ] using reduceFieldPoly_degreeOf_lt F D i)
        (fun x _ => ?_)
      rw [reduceFieldPoly_funcEq F D x, hD_zero x]
    obtain ⟨C, hC⟩ := sub_reduceFieldPoly_mem_fieldIdeal F D
    rw [hred_zero, sub_zero] at hC
    refine ⟨C, ?_⟩
    have hP : P = Q + D := by dsimp only [D]; ring
    rw [hP, hC]
  · rintro ⟨C, rfl⟩ x
    simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X,
      FiniteField.pow_card, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- Pointwise Lagrange indicator polynomial for point `a : Fin n → F` over `F^n`:
`∏ i, (1 - (X i - a i)^{|F|-1})`, of total degree at most `n * (|F| - 1)`. -/
noncomputable def pointIndicatorPoly (F : Type) [Field F] [Fintype F] {n : Nat}
    (a : Fin n → F) : MvPolynomial (Fin n) F :=
  ∏ i : Fin n, (1 - (MvPolynomial.X i - MvPolynomial.C (a i)) ^ (Fintype.card F - 1))

/-- `pointIndicatorPoly F a` evaluates to `1` at `a` and `0` at every `x ≠ a`. -/
theorem eval_pointIndicatorPoly (F : Type) [Field F] [Fintype F] {n : Nat}
    (a x : Fin n → F) :
    MvPolynomial.eval x (pointIndicatorPoly F a) = if x = a then 1 else 0 := by
  classical
  dsimp only [pointIndicatorPoly]
  rw [map_prod]
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [zero_pow (Nat.sub_ne_zero_iff_lt.mpr (two_le_card_finiteField F))]
  · simp only [hxa, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ a i := by
      by_contra hall
      push Not at hall
      exact hxa (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [FiniteField.pow_card_sub_one_eq_one (x i - a i) (sub_ne_zero.mpr hi), sub_self]

/-- Total degree of `pointIndicatorPoly F a` is at most `n * (|F| - 1)`. -/
theorem polyDeg_pointIndicatorPoly_le (F : Type) [Field F] [Fintype F] {n : Nat}
    (a : Fin n → F) :
    polyDeg (pointIndicatorPoly F a) ≤ n * (Fintype.card F - 1) := by
  refine le_trans (polyDeg_prod_le Finset.univ _) ?_
  calc
    (∑ i : Fin n, polyDeg (1 - (MvPolynomial.X i - MvPolynomial.C (a i)) ^ (Fintype.card F - 1))) ≤
        ∑ _i : Fin n, (Fintype.card F - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (polyDeg_sub_le _ _) (max_le (by simp [polyDeg]) ?_)
      refine le_trans (polyDeg_pow_le _ _) ?_
      have hlin : polyDeg (MvPolynomial.X i - MvPolynomial.C (a i) : MvPolynomial (Fin n) F) ≤ 1 := by
        refine le_trans (polyDeg_sub_le _ _) (max_le (polyDeg_X_le i) (by simp [polyDeg]))
      exact le_trans (Nat.mul_le_mul_left _ hlin) (by rw [mul_one])
    _ = n * (Fintype.card F - 1) := by simp

/-- **Trivial `n * (|F| - 1)` Finite-Field Nullstellensatz Baseline:**
Any `Z_F(P) ⊆ Z_F(Q)` admits `Q ≡ ∑ i, R_i P_i` via pointwise Lagrange interpolation with
degree bound `n * (|F| - 1)` (linear in `n`, contrasting with Theorem 1's `n`-independent
`m * d * (|F| - 1)` bound). -/
theorem trivial_finite_field_nullstellensatz_ub (F : Type) [Field F] [Fintype F]
    {n m : Nat} (P : Fin m → MvPolynomial (Fin n) F) (Q : MvPolynomial (Fin n) F)
    (hzero : ZeroSet F P ⊆ SingleZeroSet F Q) :
    ∃ R : Fin m → MvPolynomial (Fin n) F,
      FuncEq F Q (∑ i : Fin m, R i * P i) ∧
      ∀ i : Fin m, polyDeg (R i) ≤ n * (Fintype.card F - 1) := by
  classical
  have hpick : ∀ x : Fin n → F, x ∉ ZeroSet F P →
      ∃ i : Fin m, MvPolynomial.eval x (P i) ≠ 0 := by
    intro x hx
    by_contra hall
    push Not at hall
    exact hx hall
  let iOf : (Fin n → F) → Option (Fin m) := fun x =>
    if hx : x ∈ ZeroSet F P then none else some (Classical.choose (hpick x hx))
  let R : Fin m → MvPolynomial (Fin n) F := fun i =>
    ∑ x : Fin n → F,
      if iOf x = some i then
        MvPolynomial.C (MvPolynomial.eval x Q * (MvPolynomial.eval x (P i))⁻¹) *
          pointIndicatorPoly F x
      else 0
  refine ⟨R, ?_, ?_⟩
  · intro a
    rw [map_sum]
    have hswap : (∑ i : Fin m, MvPolynomial.eval a (R i * P i)) =
        ∑ x : Fin n → F, ∑ i : Fin m,
          if iOf x = some i then
            (MvPolynomial.eval x Q * (MvPolynomial.eval x (P i))⁻¹) *
              MvPolynomial.eval a (pointIndicatorPoly F x) * MvPolynomial.eval a (P i)
          else 0 := by
      simp_rw [R, map_mul, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [map_mul, MvPolynomial.eval_C]
    rw [hswap]
    have hsingle : (∑ x : Fin n → F, ∑ i : Fin m,
          if iOf x = some i then
            (MvPolynomial.eval x Q * (MvPolynomial.eval x (P i))⁻¹) *
              MvPolynomial.eval a (pointIndicatorPoly F x) * MvPolynomial.eval a (P i)
          else 0) =
        ∑ i : Fin m,
          if iOf a = some i then
            (MvPolynomial.eval a Q * (MvPolynomial.eval a (P i))⁻¹) * MvPolynomial.eval a (P i)
          else 0 := by
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [eval_pointIndicatorPoly F a a]
        simp
      · intro x _ hxa
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [eval_pointIndicatorPoly F x a]
        simp [Ne.symm hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsingle]
    by_cases ha : a ∈ ZeroSet F P
    · have haQ : MvPolynomial.eval a Q = 0 := hzero ha
      have hnone : iOf a = none := by simp [iOf, ha]
      simp [haQ, hnone]
    · let i0 := Classical.choose (hpick a ha)
      have hi0_ne : MvPolynomial.eval a (P i0) ≠ 0 := Classical.choose_spec (hpick a ha)
      have hsome : iOf a = some i0 := by simp [iOf, ha, i0]
      simp only [hsome, Option.some.injEq]
      rw [Finset.sum_eq_single i0]
      · simp only [↓reduceIte, mul_assoc, inv_mul_cancel₀ hi0_ne, mul_one]
      · intro i _ hne
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i0) h
  · intro i
    refine le_trans (polyDeg_sum_le Finset.univ _) (Finset.sup_le fun x _ => ?_)
    split_ifs
    · refine le_trans (polyDeg_mul_le _ _) ?_
      rw [polyDeg_C_eq_zero, zero_add]
      exact polyDeg_pointIndicatorPoly_le F x
    · simp [polyDeg]

end FunctionalEquivalenceAndIdeal

/-! ## Section 2: MY '21 Theorem 1 (`D = m d (|F| - 1)`) & Weak Corollary (`Q = 1`) -/

section TheoremOneSharpFFNS

/-- Explicit MY '21 polynomial-method multiplier `I_i`:
`P_i^{q-2} * ∏_{j > i} (1 - P_j^{q-1})`, where `q = |F|`. -/
noncomputable def my21IndicatorTerm (F : Type) [Field F] [Fintype F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (i : Fin m) : MvPolynomial (Fin n) F :=
  P i ^ (Fintype.card F - 2) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
      (1 - P j ^ (Fintype.card F - 1))

/-- Explicit MY '21 non-membership indicator polynomial `∑_{i < m} I_i * P_i`. -/
noncomputable def my21IndicatorPoly (F : Type) [Field F] [Fintype F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ i : Fin m, my21IndicatorTerm F P i * P i

/-- **Formal Telescoping Product Identity (MY '21 Eq. (1)):**
`∑_{i=1}^m I_i P_i = 1 - ∏_{j=1}^m (1 - P_j^{q - 1})` identically in `F[x_1, ..., x_n]`. -/
theorem my21IndicatorPoly_eq_one_sub_prod (F : Type) [Field F] [Fintype F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) :
    my21IndicatorPoly F P =
      1 - ∏ j : Fin m, (1 - P j ^ (Fintype.card F - 1)) := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  have hpow : ∀ i : Fin m,
      (P i ^ (Fintype.card F - 2)) * P i = P i ^ (Fintype.card F - 1) := by
    intro i
    have hexp : Fintype.card F - 2 + 1 = Fintype.card F - 1 := by omega
    rw [← pow_succ, hexp]
  have hgen : ∀ (k : Nat) (Q : Fin k → MvPolynomial (Fin n) F),
      (∑ i : Fin k, Q i ^ (Fintype.card F - 1) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => i.val < j.val),
          (1 - Q j ^ (Fintype.card F - 1))) =
      1 - ∏ j : Fin k, (1 - Q j ^ (Fintype.card F - 1)) := by
    intro k
    induction k with
    | zero => intro Q; simp
    | @succ k ih =>
        intro Q
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
        have hfilt0 : (Finset.univ.filter (fun j : Fin (k + 1) => (0 : Fin (k + 1)).val < j.val)) =
            Finset.univ.image Fin.succ := by
          ext j
          simp only [Finset.mem_univ, true_and, Fin.val_zero, Finset.mem_image]
          cases j using Fin.cases with
          | zero => simp
          | succ r => simp [Fin.succ_pos]
        rw [hfilt0, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
        have htail : (∑ i : Fin k, Q i.succ ^ (Fintype.card F - 1) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.succ.val < j.val),
              (1 - Q j ^ (Fintype.card F - 1))) =
            ∑ i : Fin k, Q i.succ ^ (Fintype.card F - 1) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin k => i.val < j.val),
                (1 - Q j.succ ^ (Fintype.card F - 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hfi : (Finset.univ.filter (fun j : Fin (k + 1) => i.succ.val < j.val)) =
              (Finset.univ.filter (fun j : Fin k => i.val < j.val)).image Fin.succ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            cases j using Fin.cases with
            | zero => simp [Fin.val_succ]
            | succ r =>
                constructor
                · intro hr; exact ⟨r, by simpa [Fin.val_succ] using hr, rfl⟩
                · rintro ⟨r', hr', heq⟩
                  have : r = r' := Fin.succ_inj.mp heq.symm
                  subst this; simpa [Fin.val_succ] using hr'
          rw [hfi, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
        rw [htail, ih (fun i => Q i.succ)]
        ring
  calc
    my21IndicatorPoly F P =
        ∑ i : Fin m, (P i ^ (Fintype.card F - 2) * P i) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (1 - P j ^ (Fintype.card F - 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [my21IndicatorTerm]
      ring
    _ = ∑ i : Fin m, P i ^ (Fintype.card F - 1) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (1 - P j ^ (Fintype.card F - 1)) := by
      refine Finset.sum_congr rfl fun i _ => by rw [hpow i]
    _ = 1 - ∏ j : Fin m, (1 - P j ^ (Fintype.card F - 1)) := hgen m P

/-- Pointwise evaluation of `my21IndicatorPoly F P`: equals `0` on `ZeroSet F P` and `1` off it. -/
theorem eval_my21IndicatorPoly (F : Type) [Field F] [Fintype F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (x : Fin n → F) :
    MvPolynomial.eval x (my21IndicatorPoly F P) =
      if ∀ i : Fin m, MvPolynomial.eval x (P i) = 0 then 0 else 1 := by
  rw [my21IndicatorPoly_eq_one_sub_prod, map_sub, map_one, map_prod]
  by_cases hx : ∀ i : Fin m, MvPolynomial.eval x (P i) = 0
  · split_ifs
    have hprod : (∏ j : Fin m, MvPolynomial.eval x (1 - P j ^ (Fintype.card F - 1))) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      simp only [map_sub, map_one, map_pow, hx j,
        zero_pow (Nat.sub_ne_zero_iff_lt.mpr (two_le_card_finiteField F)), sub_zero]
    rw [hprod, sub_self]
  · split_ifs
    push Not at hx
    obtain ⟨j0, hj0⟩ := hx
    have hprod : (∏ j : Fin m, MvPolynomial.eval x (1 - P j ^ (Fintype.card F - 1))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      simp only [map_sub, map_one, map_pow]
      rw [FiniteField.pow_card_sub_one_eq_one _ hj0, sub_self]
    rw [hprod, sub_zero]

/-- Exact heterogeneous degree bound for `my21IndicatorTerm F P i`:
`polyDeg (I_i) ≤ (|F| - 2) * polyDeg (P i) + ∑_{j > i} (|F| - 1) * polyDeg (P j)`. -/
theorem polyDeg_my21IndicatorTerm_le (F : Type) [Field F] [Fintype F] {n m : Nat}
    (P : Fin m → MvPolynomial (Fin n) F) (i : Fin m) :
    polyDeg (my21IndicatorTerm F P i) ≤
      (Fintype.card F - 2) * polyDeg (P i) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
          (Fintype.card F - 1) * polyDeg (P j) := by
  dsimp only [my21IndicatorTerm]
  refine le_trans (polyDeg_mul_le _ _) ?_
  refine Nat.add_le_add (polyDeg_pow_le _ _) ?_
  refine le_trans (polyDeg_prod_le _ _) (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (polyDeg_sub_le _ _) (max_le (by simp [polyDeg]) (polyDeg_pow_le _ _))

/-- Uniform degree bound `m * d * (|F| - 1) - d` on `my21IndicatorTerm F P i` when
`∀ j, polyDeg (P j) ≤ d` and `1 ≤ m`. -/
theorem polyDeg_my21IndicatorTerm_uniform_le (F : Type) [Field F] [Fintype F]
    {n m d : Nat} (hm : 1 ≤ m) (P : Fin m → MvPolynomial (Fin n) F)
    (hdeg : ∀ j : Fin m, polyDeg (P j) ≤ d) (i : Fin m) :
    polyDeg (my21IndicatorTerm F P i) ≤ m * d * (Fintype.card F - 1) - d := by
  have hq : 2 ≤ Fintype.card F := two_le_card_finiteField F
  have hhet := polyDeg_my21IndicatorTerm_le F P i
  have hcard : (Finset.univ.filter (fun j : Fin m => i.val < j.val)).card ≤ m - 1 := by
    have hsub : Finset.univ.filter (fun j : Fin m => i.val < j.val) ⊆ Finset.univ.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact Nat.lt_irrefl _ hj.2, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hc
    exact hc
  have h1 : (Fintype.card F - 2) * polyDeg (P i) ≤ (Fintype.card F - 2) * d :=
    Nat.mul_le_mul_left _ (hdeg i)
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
        (Fintype.card F - 1) * polyDeg (P j)) ≤
      (m - 1) * ((Fintype.card F - 1) * d) := by
    calc
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (Fintype.card F - 1) * polyDeg (P j)) ≤
          ∑ _j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (Fintype.card F - 1) * d :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hdeg j)
      _ = (Finset.univ.filter (fun j : Fin m => i.val < j.val)).card *
            ((Fintype.card F - 1) * d) := by simp
      _ ≤ (m - 1) * ((Fintype.card F - 1) * d) := Nat.mul_le_mul_right _ hcard
  have hcomb : (Fintype.card F - 2) * d + (m - 1) * ((Fintype.card F - 1) * d) =
      m * d * (Fintype.card F - 1) - d := by
    have hmd : m * d * (Fintype.card F - 1) =
        ((m - 1) + 1) * (d * (Fintype.card F - 1)) := by
      have hm1 : m = (m - 1) + 1 := by omega
      nth_rw 1 [hm1]
      ring
    have hq1 : d * (Fintype.card F - 1) = (Fintype.card F - 2) * d + d := by
      have : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by omega
      rw [this]; ring
    rw [hmd, add_mul, one_mul, Nat.add_sub_assoc (by rw [hq1]; exact Nat.le_add_left d _),
      hq1, Nat.add_sub_cancel]
    have hq_comm : (Fintype.card F - 1) * d = d * (Fintype.card F - 1) := mul_comm _ _
    rw [hq_comm, hq1, add_comm]
  calc
    polyDeg (my21IndicatorTerm F P i) ≤
        (Fintype.card F - 2) * polyDeg (P i) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.val < j.val),
            (Fintype.card F - 1) * polyDeg (P j) := hhet
    _ ≤ (Fintype.card F - 2) * d + (m - 1) * ((Fintype.card F - 1) * d) := Nat.add_le_add h1 h2
    _ = m * d * (Fintype.card F - 1) - d := hcomb

/-- **MY '21 Theorem 1 (Sharp Effective Finite-Field Nullstellensatz):**
Let `F` be any finite field, `P₁, ..., P_m, Q ∈ F_{≤ d}[x₁, ..., x_n]` satisfy
`Z_F(P₁, ..., P_m) ⊆ Z_F(Q)`. Then there exist `R₁, ..., R_m ∈ F_{≤ D}[x₁, ..., x_n]` with
`D = m * d * (|F| - 1)` (independent of `n`) such that `Q ≡ ∑_{i=1}^m R_i P_i`, witnessed
explicitly by `R_i := Q * my21IndicatorTerm F P i`, together with an explicit ideal representation
`Q = ∑_{i=1}^m R_i P_i + ∑_{j=1}^n C_j (x_j^{|F|} - x_j)`. -/
theorem my21_theorem1_sharp_finite_field_nullstellensatz (F : Type) [Field F] [Fintype F]
    {n m d : Nat} (P : Fin m → MvPolynomial (Fin n) F) (Q : MvPolynomial (Fin n) F)
    (hP : ∀ i : Fin m, polyDeg (P i) ≤ d) (hQ : polyDeg Q ≤ d)
    (hzero : ZeroSet F P ⊆ SingleZeroSet F Q) :
    ∃ R : Fin m → MvPolynomial (Fin n) F,
      FuncEq F Q (∑ i : Fin m, R i * P i) ∧
      (∀ i : Fin m, polyDeg (R i) ≤ m * d * (Fintype.card F - 1)) ∧
      (∃ C : Fin n → MvPolynomial (Fin n) F,
        Q = (∑ i : Fin m, R i * P i) +
          ∑ j : Fin n, C j * (MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)) := by
  let R : Fin m → MvPolynomial (Fin n) F := fun i => Q * my21IndicatorTerm F P i
  have hfunc : FuncEq F Q (∑ i : Fin m, R i * P i) := by
    intro x
    have hsum : MvPolynomial.eval x (∑ i : Fin m, R i * P i) =
        MvPolynomial.eval x (Q * my21IndicatorPoly F P) := by
      dsimp only [R, my21IndicatorPoly]
      rw [Finset.mul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [map_mul, mul_assoc]
    rw [hsum, map_mul, eval_my21IndicatorPoly]
    by_cases hx : ∀ i : Fin m, MvPolynomial.eval x (P i) = 0
    · have hxQ : MvPolynomial.eval x Q = 0 := hzero hx
      simp [hx, hxQ]
    · simp [hx]
  have hdegR : ∀ i : Fin m, polyDeg (R i) ≤ m * d * (Fintype.card F - 1) := by
    intro i
    have hm : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have hterm := polyDeg_my21IndicatorTerm_uniform_le F hm P hP i
    refine le_trans (polyDeg_mul_le Q _) ?_
    have hle_md : d ≤ m * d * (Fintype.card F - 1) := by
      have hq1 : 1 ≤ Fintype.card F - 1 := by
        have := two_le_card_finiteField F; omega
      calc
        d = 1 * d * 1 := by ring
        _ ≤ m * d * (Fintype.card F - 1) := Nat.mul_le_mul (Nat.mul_le_mul_right d hm) hq1
    omega
  obtain ⟨C, hC⟩ := (funcEq_iff_ideal_fieldPolys F Q (∑ i : Fin m, R i * P i)).mp hfunc
  exact ⟨R, hfunc, hdegR, C, hC⟩

/-- **MY '21 Weak Finite-Field Nullstellensatz Corollary (`Q = 1`):**
If `Z_F(P₁, ..., P_m) = ∅` for `P₁, ..., P_m ∈ F_{≤ d}[x₁, ..., x_n]`, then `1 ≤ m` and there
exist `R₁, ..., R_m` with `1 ≡ ∑_{i=1}^m R_i P_i` and tightened degree bound
`deg(R_i) ≤ m * d * (|F| - 1) - d`. -/
theorem my21_corollary_weak_finite_field_nullstellensatz (F : Type) [Field F] [Fintype F]
    {n m d : Nat} (P : Fin m → MvPolynomial (Fin n) F)
    (hP : ∀ i : Fin m, polyDeg (P i) ≤ d)
    (hempty : ZeroSet F P = ∅) :
    1 ≤ m ∧ ∃ R : Fin m → MvPolynomial (Fin n) F,
      FuncEq F 1 (∑ i : Fin m, R i * P i) ∧
      (∀ i : Fin m, polyDeg (R i) ≤ m * d * (Fintype.card F - 1) - d) ∧
      (∃ C : Fin n → MvPolynomial (Fin n) F,
        1 = (∑ i : Fin m, R i * P i) +
          ∑ j : Fin n, C j * (MvPolynomial.X j ^ Fintype.card F - MvPolynomial.X j)) := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hz : (fun _ : Fin n => (0 : F)) ∈ ZeroSet F P := fun i => Fin.elim0 i
    rw [hempty] at hz
    exact hz
  let R : Fin m → MvPolynomial (Fin n) F := fun i => my21IndicatorTerm F P i
  have hfunc : FuncEq F 1 (∑ i : Fin m, R i * P i) := by
    intro x
    change MvPolynomial.eval x 1 = MvPolynomial.eval x (my21IndicatorPoly F P)
    rw [map_one, eval_my21IndicatorPoly]
    have hx : ¬ (∀ i : Fin m, MvPolynomial.eval x (P i) = 0) := by
      intro hmem
      have : x ∈ ZeroSet F P := hmem
      rw [hempty] at this
      exact this
    simp [hx]
  have hdegR : ∀ i : Fin m, polyDeg (R i) ≤ m * d * (Fintype.card F - 1) - d :=
    fun i => polyDeg_my21IndicatorTerm_uniform_le F hm P hP i
  obtain ⟨C, hC⟩ := (funcEq_iff_ideal_fieldPolys F 1 (∑ i : Fin m, R i * P i)).mp hfunc
  exact ⟨hm, R, hfunc, hdegR, C, hC⟩

/-- List-indexed version of MY '21 Corollary (`Q = 1`) bridging directly to `ZeroSetList` and
`PNP.AlgebraicProofCore` conventions. -/
theorem my21_weak_ffns_list (F : Type) [Field F] [Fintype F] {n d : Nat}
    (axioms : List (MvPolynomial (Fin n) F))
    (hax : ∀ f ∈ axioms, polyDeg f ≤ d) (hempty : ZeroSetList F axioms = ∅) :
    1 ≤ axioms.length ∧ ∃ (R : List (MvPolynomial (Fin n) F)) (hlen : R.length = axioms.length),
      FuncEq F 1 (∑ j : Fin axioms.length,
        (R[j.val]'(by rw [hlen]; exact j.isLt)) * axioms[j.val]) ∧
      ∀ r ∈ R, polyDeg r ≤ axioms.length * d * (Fintype.card F - 1) - d := by
  let P : Fin axioms.length → MvPolynomial (Fin n) F := fun j => axioms[j.val]
  have hP : ∀ j : Fin axioms.length, polyDeg (P j) ≤ d := fun j => hax _ (List.getElem_mem j.isLt)
  have hzero : ZeroSet F P = ∅ := by
    ext x
    simp only [ZeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxL : x ∈ ZeroSetList F axioms := fun f hf => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
      exact hx ⟨j, hj⟩
    rw [hempty] at hxL
    exact hxL
  obtain ⟨hm, R, hfunc, hdegR, _⟩ :=
    my21_corollary_weak_finite_field_nullstellensatz F P hP hzero
  let Rlist := (List.finRange axioms.length).map R
  have hlen : Rlist.length = axioms.length := by simp [Rlist]
  refine ⟨hm, Rlist, hlen, ?_, ?_⟩
  · intro x
    have heq : (∑ j : Fin axioms.length,
        (Rlist[j.val]'(by rw [hlen]; exact j.isLt)) * axioms[j.val]) =
        ∑ j : Fin axioms.length, R j * P j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Rlist, P]
    rw [heq]
    exact hfunc x
  · intro r hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    exact hdegR j

end TheoremOneSharpFFNS

/-! ## Section 3: Lucas's Theorem over `ZMod p` & Tightness in `|F| - 1` -/

section LucasAndCardTightness

/-- Freshman's Dream in `(ZMod p)[X]`: `(1 + X) ^ p = 1 + X ^ p` for prime `p`. -/
theorem zmod_one_add_X_pow_prime (p : Nat) [Fact p.Prime] :
    (1 + Polynomial.X : Polynomial (ZMod p)) ^ p = 1 + Polynomial.X ^ p := by
  rw [add_pow_char, one_pow]

/-- Coefficient of `X ^ m` in `(1 + X) ^ n` over any commutative ring `R` is `(n.choose m : R)`. -/
theorem coeff_one_add_X_pow {R : Type} [CommRing R] (n m : Nat) :
    ((1 + Polynomial.X : Polynomial R) ^ n).coeff m = (Nat.choose n m : R) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one]
  simp_rw [mul_comm (Polynomial.X ^ _ : Polynomial R), ← Polynomial.C_eq_natCast]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hm
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le (fun h => hm (Nat.lt_succ_of_le h))), Nat.cast_zero]

/-- Coefficient of `X ^ m` in `(1 + X ^ p) ^ q * (1 + X) ^ r` (`r < p`) over `R` equals
`(q.choose (m / p) : R) * (r.choose (m % p) : R)`. -/
theorem coeff_one_add_X_pow_p_mul {R : Type} [CommRing R] {p : Nat} (hp : 0 < p)
    (q r m : Nat) (hr : r < p) :
    (((1 + Polynomial.X ^ p : Polynomial R) ^ q) * ((1 + Polynomial.X : Polynomial R) ^ r)).coeff m =
      (Nat.choose q (m / p) : R) * (Nat.choose r (m % p) : R) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hleft : ∀ i : Nat, ((1 + Polynomial.X ^ p : Polynomial R) ^ q).coeff i =
      if p ∣ i then (Nat.choose q (i / p) : R) else 0 := by
    intro i
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, ← pow_mul, Polynomial.finsetSum_coeff]
    have hterm : ∀ x ∈ Finset.range (q + 1),
        (Polynomial.X ^ (p * x) * (Nat.choose q x : Polynomial R)).coeff i =
          if p * x = i then (Nat.choose q x : R) else 0 := by
      intro x _
      rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
      by_cases hpi : p * x = i
      · simp [hpi]
      · simp [hpi, Ne.symm hpi]
    rw [Finset.sum_congr rfl hterm]
    by_cases hdiv : p ∣ i
    · simp only [hdiv, ↓reduceIte]
      obtain ⟨k, hk⟩ := hdiv
      have hk_eq : i / p = k := by rw [hk, Nat.mul_div_cancel_left k hp]
      rw [hk_eq]
      by_cases hkq : k < q + 1
      · rw [Finset.sum_eq_single k]
        · have hsym : p * k = i := hk.symm
          simp only [hsym, ↓reduceIte]
        · intro x _ hxk
          have hne : p * x ≠ i := fun h => hxk (Nat.eq_of_mul_eq_mul_left hp (h.trans hk))
          simp only [hne, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_range.mpr hkq) h
      · have hqlt : q < k := by omega
        rw [Nat.choose_eq_zero_of_lt hqlt, Nat.cast_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_range] at hx
        have hne : p * x ≠ i := fun h => by
          have : x = k := Nat.eq_of_mul_eq_mul_left hp (h.trans hk)
          omega
        simp only [hne, ↓reduceIte]
    · simp only [hdiv, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : p * x ≠ i := fun h => hdiv ⟨x, h.symm⟩
      simp only [hne, ↓reduceIte]
  have hright : ∀ j : Nat, ((1 + Polynomial.X : Polynomial R) ^ r).coeff j =
      Nat.choose r j := fun j => coeff_one_add_X_pow r j
  have huniq : ∀ x ∈ Finset.range (m + 1),
      (if p ∣ x then (Nat.choose q (x / p) : R) else 0) * (Nat.choose r (m - x) : R) =
        if x = p * (m / p) then (Nat.choose q (m / p) : R) * (Nat.choose r (m % p) : R) else 0 := by
    intro x hx_mem
    by_cases hx : x = p * (m / p)
    · subst hx
      have hdiv : p ∣ p * (m / p) := ⟨m / p, rfl⟩
      have hsub : m - p * (m / p) = m % p := by
        have := Nat.div_add_mod m p
        omega
      simp only [hdiv, ↓reduceIte, Nat.mul_div_cancel_left _ hp, hsub]
    · simp only [hx, ↓reduceIte]
      by_cases hdiv : p ∣ x
      · simp only [hdiv, ↓reduceIte]
        have hr_lt : r < m - x ∨ m < x := by
          obtain ⟨k, rfl⟩ := hdiv
          have hne_k : k ≠ m / p := fun h => hx (by rw [h])
          by_cases hk_lt : k < m / p
          · left
            have : p * k + p ≤ p * (m / p) := by nlinarith
            have := Nat.div_add_mod m p
            omega
          · right
            have : p * (m / p) + p ≤ p * k := by
              have : m / p + 1 ≤ k := by omega
              nlinarith
            have hmod : m % p < p := Nat.mod_lt m hp
            have := Nat.div_add_mod m p
            omega
        rcases hr_lt with hr_lt | hx_gt
        · rw [Nat.choose_eq_zero_of_lt hr_lt, Nat.cast_zero, mul_zero]
        · have hx_lt : m < x := hx_gt
          exfalso
          have := Finset.mem_range.mp hx_mem
          omega
      · simp only [hdiv, ↓reduceIte, zero_mul]
  calc
    (∑ x ∈ Finset.range (m + 1),
        ((1 + Polynomial.X ^ p : Polynomial R) ^ q).coeff x *
          ((1 + Polynomial.X : Polynomial R) ^ r).coeff (m - x)) =
        ∑ x ∈ Finset.range (m + 1),
          (if p ∣ x then (Nat.choose q (x / p) : R) else 0) * (Nat.choose r (m - x) : R) := by
      refine Finset.sum_congr rfl fun x _ => by rw [hleft x, hright (m - x)]
    _ = ∑ x ∈ Finset.range (m + 1),
          if x = p * (m / p) then (Nat.choose q (m / p) : R) * (Nat.choose r (m % p) : R) else 0 :=
      Finset.sum_congr rfl huniq
    _ = (Nat.choose q (m / p) : R) * (Nat.choose r (m % p) : R) := by
      have hmem : p * (m / p) ∈ Finset.range (m + 1) := by
        rw [Finset.mem_range]
        have := Nat.mul_div_le m p
        omega
      rw [Finset.sum_ite_eq']
      simp only [hmem, ↓reduceIte]

/-- **Lucas's Theorem (One-Step Congruence) over `ZMod p`:**
For any prime `p` and `n, m : Nat`,
`(Nat.choose n m : ZMod p) = (Nat.choose (n / p) (m / p) : ZMod p) * (Nat.choose (n % p) (m % p) : ZMod p)`. -/
theorem lucas_step_zmod (p : Nat) [Fact p.Prime] (n m : Nat) :
    (Nat.choose n m : ZMod p) =
      (Nat.choose (n / p) (m / p) : ZMod p) * (Nat.choose (n % p) (m % p) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsplit : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have hpoly : (1 + Polynomial.X : Polynomial (ZMod p)) ^ n =
      (1 + Polynomial.X ^ p : Polynomial (ZMod p)) ^ (n / p) *
        (1 + Polynomial.X : Polynomial (ZMod p)) ^ (n % p) := by
    nth_rw 1 [hsplit]
    rw [pow_add, pow_mul, zmod_one_add_X_pow_prime p]
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff m) hpoly
  rw [coeff_one_add_X_pow, coeff_one_add_X_pow_p_mul hp (n / p) (n % p) m (Nat.mod_lt n hp)] at hcoeff
  exact hcoeff

/-- **Lucas's Theorem Digit Nonvanishing Criterion over `ZMod p`:**
For any prime `p`, `(Nat.choose n m : ZMod p) ≠ 0` if and only if every base-`p` digit of `m` is at
most the corresponding base-`p` digit of `n`. -/
theorem lucas_digit_ne_zero_iff (p : Nat) [Fact p.Prime] (n m : Nat) :
    (Nat.choose n m : ZMod p) ≠ 0 ↔
      ∀ i : Nat, (m / p ^ i) % p ≤ (n / p ^ i) % p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases h0 : n = 0 ∧ m = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp
  · have hlt : n / p < n ∨ (n = 0 ∧ m / p < m) := by
      by_cases hn : n = 0
      · right; exact ⟨hn, Nat.div_lt_self (by omega) hp2⟩
      · left; exact Nat.div_lt_self (by omega) hp2
    have ih : (Nat.choose (n / p) (m / p) : ZMod p) ≠ 0 ↔
        ∀ i : Nat, ((m / p) / p ^ i) % p ≤ ((n / p) / p ^ i) % p :=
      lucas_digit_ne_zero_iff p (n / p) (m / p)
    rw [lucas_step_zmod p n m]
    have hsmall : (Nat.choose (n % p) (m % p) : ZMod p) ≠ 0 ↔ m % p ≤ n % p := by
      constructor
      · intro hne
        by_contra hlt_m
        have : Nat.choose (n % p) (m % p) = 0 :=
          Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hlt_m)
        rw [this, Nat.cast_zero] at hne
        exact hne rfl
      · intro hle h0
        have hdvd : p ∣ Nat.choose (n % p) (m % p) := (ZMod.natCast_eq_zero_iff _ p).mp h0
        have hpos : 0 < Nat.choose (n % p) (m % p) := Nat.choose_pos hle
        have hchoose_lt : Nat.choose (n % p) (m % p) < p := by
          exfalso
          have hdvd_fac : p ∣ (n % p).factorial := by
            have hfac : Nat.choose (n % p) (m % p) *
                ((m % p).factorial * (n % p - m % p).factorial) = (n % p).factorial := by
              rw [← mul_assoc]
              exact Nat.choose_mul_factorial_mul_factorial hle
            exact dvd_trans hdvd ⟨_, hfac.symm⟩
          have hle_p : p ≤ n % p := by
            have hprime : Nat.Prime p := Fact.out
            have hdvd_aux : ∀ k : Nat, p ∣ k.factorial → p ≤ k := by
              intro k hk
              induction k with
              | zero =>
                  rw [Nat.factorial_zero] at hk
                  have hp2 : 2 ≤ p := hprime.two_le
                  have h1 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hk
                  omega
              | succ k ih =>
                  rw [Nat.factorial_succ] at hk
                  rcases hprime.dvd_mul.mp hk with hk1 | hkf
                  · exact Nat.le_of_dvd (Nat.succ_pos k) hk1
                  · exact Nat.le_trans (ih hkf) (Nat.le_succ k)
            exact hdvd_aux (n % p) hdvd_fac
          have hlt_mod : n % p < p := Nat.mod_lt n (by omega)
          omega
        have hle_p : p ≤ Nat.choose (n % p) (m % p) := Nat.le_of_dvd hpos hdvd
        omega
    have hne_mul : ((Nat.choose (n / p) (m / p) : ZMod p) *
        (Nat.choose (n % p) (m % p) : ZMod p) ≠ 0) ↔
        (Nat.choose (n / p) (m / p) : ZMod p) ≠ 0 ∧
          (Nat.choose (n % p) (m % p) : ZMod p) ≠ 0 := mul_ne_zero_iff
    rw [hne_mul, ih, hsmall]
    constructor
    · rintro ⟨hi, h0'⟩ i
      cases i with
      | zero => simpa using h0'
      | succ i =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          exact hi i
    · intro hall
      refine ⟨fun i => ?_, by simpa using hall 0⟩
      have hs := hall (i + 1)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hs
termination_by n + m
decreasing_by
  all_goals
    rcases hlt with h1 | ⟨_, h2⟩
    · have : m / p ≤ m := Nat.div_le_self m p
      omega
    · have : n / p ≤ n := Nat.div_le_self n p
      omega

/-- Helper: base-`p` geometric sum `(p - 1) * ∑_{j < k} p^j = p^k - 1`. -/
private theorem sub_one_mul_geom_sum (p k : Nat) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range k, p ^ j) = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have h2 : (p - 1) * p ^ k = p ^ (k + 1) - p ^ k := by
        rw [Nat.mul_sub_right_distrib, one_mul, pow_succ']
      rw [h2]
      have hle : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp (Nat.le_succ k)
      omega

/-- Exact base-`p` digit expansion formula for `(p^k - 1) / 2` when `p` is odd (`p % 2 = 1`):
`(p^k - 1) / 2 = ∑_{j < k} ((p - 1) / 2) * p^j`. -/
theorem half_pow_sub_one_eq_sum {p k : Nat} (hp_odd : p % 2 = 1) :
    (p ^ k - 1) / 2 = ∑ j ∈ Finset.range k, ((p - 1) / 2) * p ^ j := by
  have hp1 : 1 ≤ p := by omega
  have hp2 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hmul : 2 * (∑ j ∈ Finset.range k, ((p - 1) / 2) * p ^ j) = p ^ k - 1 := by
    calc
      2 * (∑ j ∈ Finset.range k, ((p - 1) / 2) * p ^ j) =
          ∑ j ∈ Finset.range k, (2 * ((p - 1) / 2)) * p ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = (p - 1) * ∑ j ∈ Finset.range k, p ^ j := by
        rw [← hp2, Finset.mul_sum]
      _ = p ^ k - 1 := sub_one_mul_geom_sum p k hp1
  rw [← hmul, Nat.mul_div_cancel_left _ (by decide)]

/-- Base-`p` digit dominance for `C(p^k - 2, (p^k - 1) / 2)` when `p ≥ 3` is odd and `k ≥ 1`. -/
theorem pow_prime_sub_two_digit_ge {p k : Nat} (hp : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hk : 1 ≤ k) (i : Nat) :
    (((p ^ k - 1) / 2) / p ^ i) % p ≤ ((p ^ k - 2) / p ^ i) % p := by
  have hp_pos : 0 < p := by omega
  have hpow_odd_mod : ∀ e : Nat, (p ^ e - 1) % 2 = 0 := fun e => by
    have hm : p ^ e % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; decide
    have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pos
    omega
  have hpk_ge : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp_pos hk
  by_cases hik : k ≤ i
  · have hlt1 : (p ^ k - 1) / 2 < p ^ i := by
      have h1 : p ^ k ≤ p ^ i := Nat.pow_le_pow_right hp_pos hik
      omega
    rw [Nat.div_eq_of_lt hlt1, Nat.zero_mod]
    exact Nat.zero_le _
  · have hik_lt : i < k := Nat.lt_of_not_le hik
    have hhalf_digit : (((p ^ k - 1) / 2) / p ^ i) % p = (p - 1) / 2 := by
      have h1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp_pos
      have h2 : 1 ≤ p ^ (k - i) := Nat.one_le_pow (k - i) p hp_pos
      have hmul : p ^ k = p ^ i * p ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hik_lt)]
      have hsplit : p ^ k - 1 = p ^ i * (p ^ (k - i) - 1) + (p ^ i - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hmul]
        have hle1 : p ^ i ≤ p ^ k := by rw [hmul]; exact Nat.le_mul_of_pos_right _ h2
        omega
      have heven1 : (p ^ i - 1) % 2 = 0 := hpow_odd_mod i
      have heven2 : (p ^ (k - i) - 1) % 2 = 0 := hpow_odd_mod (k - i)
      have h2_1 : p ^ i - 1 = 2 * ((p ^ i - 1) / 2) := by omega
      have h2_2 : p ^ (k - i) - 1 = 2 * ((p ^ (k - i) - 1) / 2) := by omega
      have h2_mul : 2 * (p ^ i * ((p ^ (k - i) - 1) / 2) + (p ^ i - 1) / 2) = p ^ k - 1 := by
        conv_rhs => rw [hsplit, h2_1, h2_2]
        ring
      have hdiv2 : (p ^ k - 1) / 2 = p ^ i * ((p ^ (k - i) - 1) / 2) + (p ^ i - 1) / 2 := by
        rw [← h2_mul, Nat.mul_div_cancel_left _ (by decide)]
      have hrem_lt : (p ^ i - 1) / 2 < p ^ i := by
        have hle_self := Nat.div_le_self (p ^ i - 1) 2
        omega
      rw [hdiv2, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos hp_pos),
        Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
      have hpki_ge1 : 1 ≤ k - i := by omega
      have hpow_ki : p ^ (k - i) = p * p ^ (k - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpki_ge1]
      have h1_sub : 1 ≤ p ^ (k - i - 1) := Nat.one_le_pow (k - i - 1) p hp_pos
      have heven3 : (p ^ (k - i - 1) - 1) % 2 = 0 := hpow_odd_mod (k - i - 1)
      have hcalc : p ^ (k - i) - 1 = p * (p ^ (k - i - 1) - 1) + (p - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_ki]
        have hle_p : p ≤ p ^ (k - i) := by rw [hpow_ki]; exact Nat.le_mul_of_pos_right _ h1_sub
        omega
      have h2_3 : p ^ (k - i - 1) - 1 = 2 * ((p ^ (k - i - 1) - 1) / 2) := by omega
      have h2_p : p - 1 = 2 * ((p - 1) / 2) := by omega
      have h2_mul_ki : 2 * (p * ((p ^ (k - i - 1) - 1) / 2) + (p - 1) / 2) = p ^ (k - i) - 1 := by
        conv_rhs => rw [hcalc, h2_3, h2_p]
        ring
      have hdiv_ki : (p ^ (k - i) - 1) / 2 =
          p * ((p ^ (k - i - 1) - 1) / 2) + (p - 1) / 2 := by
        rw [← h2_mul_ki, Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv_ki, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hhalf_digit]
    cases i with
    | zero =>
        simp only [pow_zero, Nat.div_one]
        have hk1 : p ^ k = p * p ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        have hk1_ge : 1 ≤ p ^ (k - 1) := Nat.one_le_pow (k - 1) p hp_pos
        have hle_pk : p ≤ p ^ k := by rw [hk1]; exact Nat.le_mul_of_pos_right _ hk1_ge
        have heq : p ^ k - 2 = p * (p ^ (k - 1) - 1) + (p - 2) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← hk1]
          omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    | succ i' =>
        have hi_pos : 2 ≤ p ^ (i' + 1) := by
          calc 2 ≤ p := by omega
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (i' + 1) := Nat.pow_le_pow_right hp_pos (Nat.succ_pos i')
        have hpow_mul : p ^ k = p ^ (i' + 1) * p ^ (k - (i' + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hik_lt)]
        have h2_lt : p ^ (i' + 1) - 2 < p ^ (i' + 1) := by omega
        have h2_ge1 : 1 ≤ p ^ (k - (i' + 1)) := Nat.one_le_pow _ p hp_pos
        have hsplit : p ^ k - 2 =
            p ^ (i' + 1) * (p ^ (k - (i' + 1)) - 1) + (p ^ (i' + 1) - 2) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_mul]
          have hle_i : p ^ (i' + 1) ≤ p ^ k := by
            rw [hpow_mul]; exact Nat.le_mul_of_pos_right _ h2_ge1
          omega
        rw [hsplit, Nat.add_comm,
          Nat.add_mul_div_left _ _ (Nat.pow_pos hp_pos), Nat.div_eq_of_lt h2_lt, Nat.zero_add]
        have hki_ge1 : 1 ≤ k - (i' + 1) := by omega
        have hpow_ki : p ^ (k - (i' + 1)) = p * p ^ (k - (i' + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hki_ge1]
        have h1_sub : 1 ≤ p ^ (k - (i' + 1) - 1) := Nat.one_le_pow _ p hp_pos
        have hsub_ki : p ^ (k - (i' + 1)) - 1 =
            p * (p ^ (k - (i' + 1) - 1) - 1) + (p - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← hpow_ki]
          have hle_p : p ≤ p ^ (k - (i' + 1)) := by
            rw [hpow_ki]; exact Nat.le_mul_of_pos_right _ h1_sub
          omega
        rw [hsub_ki, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega

/-- **Nonvanishing of `C(p^k - 2, (p^k - 1) / 2)` modulo `p` (via Lucas's Theorem):**
For every odd prime `p ≥ 3` and every `k ≥ 1`, `C(p^k - 2, (p^k - 1) / 2) ≢ 0 (mod p)`. -/
theorem binom_pow_prime_sub_two_ne_zero (p : Nat) [Fact p.Prime] (hp : 3 ≤ p)
    {k : Nat} (hk : 1 ≤ k) :
    (Nat.choose (p ^ k - 2) ((p ^ k - 1) / 2) : ZMod p) ≠ 0 := by
  have hp_odd : p % 2 = 1 := by
    have hprime : p.Prime := Fact.out
    rcases hprime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  exact (lucas_digit_ne_zero_iff p _ _).mpr (pow_prime_sub_two_digit_ge hp hp_odd hk)

/-- Any odd power of a number congruent to `3 (mod 4)` is congruent to `3 (mod 4)`. -/
theorem odd_pow_mod_four_eq_three {p k : Nat} (hp : p % 4 = 3) (hk : Odd k) :
    p ^ k % 4 = 3 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simpa using hp
  | succ m ih =>
      have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hexp, pow_add, Nat.mul_mod, ih, pow_two]
      have hsq : p * p % 4 = 1 := by
        rw [Nat.mul_mod, hp]
      rw [hsq]

/-- For every finite field `F` with `|F| ≡ 3 (mod 4)` (including prime fields `ZMod p` and
extension fields `GaloisField p k` for `p ≡ 3 mod 4`, `k` odd), `-1` is not a square in `F`, so
`x^2 + 1 ≠ 0` for all `x : F`. -/
theorem sq_add_one_ne_zero_of_card_mod_four_eq_three (F : Type) [Field F] [Fintype F]
    (hcard : Fintype.card F % 4 = 3) (x : F) :
    x ^ 2 + 1 ≠ 0 := by
  have h2_ne : (2 : F) ≠ 0 := by
    intro h2
    have hchar2 : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨n, _, hcard_pow⟩ := FiniteField.card F 2
    have hn1 : 1 ≤ n.val := n.prop
    rcases Nat.eq_or_lt_of_le hn1 with hn_eq | hn_ge2
    · rw [← hn_eq, pow_one] at hcard_pow
      omega
    · have hdvd4 : 4 ∣ 2 ^ (n : Nat) := by
        have hexp : (n : Nat) = 2 + ((n : Nat) - 2) := by omega
        rw [hexp, pow_add]
        exact dvd_mul_right 4 _
      rw [← hcard_pow] at hdvd4
      omega
  intro hx
  have hsq : x ^ 2 = -1 := eq_neg_of_add_eq_zero_left hx
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      one_ne_zero] at hx
  have hpow : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx0
  let b := (Fintype.card F - 1) / 2
  have hb_mul : 2 * b = Fintype.card F - 1 := by dsimp only [b]; omega
  have hb_odd : Odd b := by
    dsimp only [b]
    exact Nat.odd_iff.mpr (by omega)
  rw [← hb_mul, pow_mul, hsq, hb_odd.neg_one_pow] at hpow
  apply h2_ne
  calc (2 : F) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [hpow]
    _ = 0 := sub_self 1

/-- Explicit folded polynomial `R_red(x)` equal to `(x^2 + 1)^{q - 2}` over `F` (`|F| = q` odd),
whose degree is at most `q - 1` and whose `x^{q-1}` coefficient is `C(q - 2, (q - 1) / 2)`. -/
noncomputable def reducedInvX2Plus1 (F : Type) [Field F] [Fintype F] : Polynomial F :=
  let q := Fintype.card F
  let t := q - 2
  let b := (q - 1) / 2
  Polynomial.C ((Nat.choose t b : Nat) : F) * Polynomial.X ^ (2 * b) +
    (∑ j ∈ Finset.Ico 1 b,
      Polynomial.C ((Nat.choose t j + Nat.choose t (j + b) : Nat) : F) * Polynomial.X ^ (2 * j)) +
    1

/-- Over any finite field `F` with `|F| ≡ 3 (mod 4)`, `reducedInvX2Plus1 F` has `natDegree ≤ |F| - 1`
and `x^{|F| - 1}` coefficient equal to `(Nat.choose (|F| - 2) ((|F| - 1) / 2) : F)`. -/
theorem reducedInvX2Plus1_props (F : Type) [Field F] [Fintype F]
    (hcard : Fintype.card F % 4 = 3) :
    let q := Fintype.card F
    (reducedInvX2Plus1 F).natDegree ≤ q - 1 ∧
    (reducedInvX2Plus1 F).coeff (q - 1) = (Nat.choose (q - 2) ((q - 1) / 2) : F) ∧
    ∀ x : F, (reducedInvX2Plus1 F).eval x = (x ^ 2 + 1) ^ (q - 2) := by
  let q := Fintype.card F
  let t := q - 2
  let b := (q - 1) / 2
  have hb_mul : 2 * b = q - 1 := by dsimp only [b]; omega
  have hb_pos : 1 ≤ b := by dsimp only [b]; omega
  have ht_eq : t = 2 * b - 1 := by dsimp only [t, b]; omega
  have hq3 : 3 ≤ q := by dsimp only [q]; omega
  have hdeg_le : (reducedInvX2Plus1 F).natDegree ≤ q - 1 := by
    dsimp only [reducedInvX2Plus1]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
      change 2 * ((Fintype.card F - 1) / 2) ≤ q - 1
      omega
    · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
      rw [Finset.mem_Ico] at hj
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
      change 2 * j ≤ q - 1
      omega
  have hcoeff : (reducedInvX2Plus1 F).coeff (q - 1) = (Nat.choose (q - 2) ((q - 1) / 2) : F) := by
    dsimp only [reducedInvX2Plus1]
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    have h1 : (q - 1 : Nat) = 2 * ((Fintype.card F - 1) / 2) := by dsimp only [q]; omega
    have hlead : (Polynomial.C ((Nat.choose (Fintype.card F - 2) ((Fintype.card F - 1) / 2) : Nat) : F) *
        Polynomial.X ^ (2 * ((Fintype.card F - 1) / 2))).coeff (q - 1) =
        (Nat.choose (q - 2) ((q - 1) / 2) : F) := by
      rw [Polynomial.coeff_C_mul_X_pow]
      conv_lhs => rw [← h1]
      simp [q]
    have hsum0 : (∑ j ∈ Finset.Ico 1 ((Fintype.card F - 1) / 2),
        (Polynomial.C ((Nat.choose (Fintype.card F - 2) j +
          Nat.choose (Fintype.card F - 2) (j + (Fintype.card F - 1) / 2) : Nat) : F) *
          Polynomial.X ^ (2 * j))).coeff (q - 1) = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hne : q - 1 ≠ 2 * j := by dsimp only [q]; omega
      simp only [Polynomial.coeff_C_mul_X_pow, hne, ↓reduceIte]
    have h1_0 : (1 : Polynomial F).coeff (q - 1) = 0 := by
      have hne : q - 1 ≠ 0 := by dsimp only [q]; omega
      simp only [Polynomial.coeff_one, hne, ↓reduceIte]
    rw [hlead, hsum0, h1_0, add_zero, add_zero]
  have heval : ∀ x : F, (reducedInvX2Plus1 F).eval x = (x ^ 2 + 1) ^ (q - 2) := by
    intro x
    have hbinom : (x ^ 2 + 1) ^ t = ∑ i ∈ Finset.range (t + 1), (Nat.choose t i : F) * x ^ (2 * i) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, ← pow_mul, mul_comm, Nat.mul_comm 2 i]
    have htr : t + 1 = 2 * b := by omega
    rw [show q - 2 = t from rfl, hbinom, htr]
    have hsplit_range : (∑ i ∈ Finset.range (2 * b), (Nat.choose t i : F) * x ^ (2 * i)) =
        (Nat.choose t 0 : F) * x ^ (2 * 0) +
        (∑ j ∈ Finset.Ico 1 b, (Nat.choose t j : F) * x ^ (2 * j)) +
        (Nat.choose t b : F) * x ^ (2 * b) +
        (∑ j ∈ Finset.Ico 1 b, (Nat.choose t (j + b) : F) * x ^ (2 * (j + b))) := by
      have h2b : Finset.range (2 * b) = Finset.range b ∪ Finset.Ico b (2 * b) := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (Finset.range b) (Finset.Ico b (2 * b)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      rw [h2b, Finset.sum_union hdisj1]
      have hrb : Finset.range b = insert 0 (Finset.Ico 1 b) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : 0 ∉ Finset.Ico 1 b := by simp
      rw [hrb, Finset.sum_insert h0_not]
      have hico : Finset.Ico b (2 * b) = insert b (Finset.Ico (b + 1) (2 * b)) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hb_not : b ∉ Finset.Ico (b + 1) (2 * b) := by simp
      rw [hico, Finset.sum_insert hb_not]
      have hshift : (∑ i ∈ Finset.Ico (b + 1) (2 * b), (Nat.choose t i : F) * x ^ (2 * i)) =
          ∑ j ∈ Finset.Ico 1 b, (Nat.choose t (j + b) : F) * x ^ (2 * (j + b)) := by
        refine Finset.sum_bij (fun i _ => i - b) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨j + b, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          rw [Nat.sub_add_cancel (by omega)]
      rw [hshift]
      ring
    have hfold : ∀ j ∈ Finset.Ico 1 b, x ^ (2 * (j + b)) = x ^ (2 * j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hexp : 2 * (j + b) = 2 * j + (q - 1) := by omega
      rw [hexp, pow_add]
      by_cases hx0 : x = 0
      · subst hx0
        rw [zero_pow (by omega), zero_mul]
      · rw [FiniteField.pow_card_sub_one_eq_one x hx0, mul_one]
    rw [hsplit_range]
    have hshift_fold : (∑ j ∈ Finset.Ico 1 b, (Nat.choose t (j + b) : F) * x ^ (2 * (j + b))) =
        ∑ j ∈ Finset.Ico 1 b, (Nat.choose t (j + b) : F) * x ^ (2 * j) :=
      Finset.sum_congr rfl fun j hj => by rw [hfold j hj]
    rw [hshift_fold]
    dsimp only [reducedInvX2Plus1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum, Nat.choose_zero_right,
      Nat.cast_one, mul_zero, pow_zero, mul_one]
    have hsum_comb : (∑ j ∈ Finset.Ico 1 b,
        ((Nat.choose t j + Nat.choose t (j + b) : Nat) : F) * x ^ (2 * j)) =
        (∑ j ∈ Finset.Ico 1 b, (Nat.choose t j : F) * x ^ (2 * j)) +
        ∑ j ∈ Finset.Ico 1 b, (Nat.choose t (j + b) : F) * x ^ (2 * j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    change (Nat.choose t b : F) * x ^ (2 * b) +
        (∑ j ∈ Finset.Ico 1 b, ((Nat.choose t j + Nat.choose t (j + b) : Nat) : F) * x ^ (2 * j)) +
        1 = _
    rw [hsum_comb]
    ring
  exact ⟨hdeg_le, hcoeff, heval⟩

/-- Over any field `F` of prime characteristic `p ≥ 3` (`CharP F p`) and `1 ≤ k`, the top
coefficient `(Nat.choose (p^k - 2) ((p^k - 1) / 2) : F)` is nonzero. -/
theorem binom_pow_prime_sub_two_ne_zero_field (F : Type) [Field F] {p k : Nat}
    [Fact p.Prime] [CharP F p] (hp : 3 ≤ p) (hk : 1 ≤ k) :
    ((Nat.choose (p ^ k - 2) ((p ^ k - 1) / 2) : Nat) : F) ≠ 0 := by
  have hz_ne : (Nat.choose (p ^ k - 2) ((p ^ k - 1) / 2) : ZMod p) ≠ 0 :=
    binom_pow_prime_sub_two_ne_zero p hp hk
  have hnot_dvd : ¬ p ∣ Nat.choose (p ^ k - 2) ((p ^ k - 1) / 2) := fun hdvd =>
    hz_ne ((ZMod.natCast_eq_zero_iff _ p).mpr hdvd)
  intro h0
  exact hnot_dvd ((CharP.cast_eq_zero_iff F p _).mp h0)

/-- **Univariate `|F| - 1` Tightness Theorem:**
Over any finite field `F` of cardinality `q = p^k` (`p` prime, `p ≡ 3 mod 4`, `k` odd), `x^2 + 1`
has no roots in `F`, and every polynomial `R : Polynomial F` satisfying `1 ≡ R * (x^2 + 1)` over `F`
must have `natDegree R ≥ |F| - 1`. -/
theorem my21_tight_card_univariate_lb (F : Type) [Field F] [Fintype F]
    {p k : Nat} [Fact p.Prime] [CharP F p] (hp_mod : p % 4 = 3) (hk_odd : Odd k)
    (hcard_eq : Fintype.card F = p ^ k) :
    (∀ x : F, x ^ 2 + 1 ≠ 0) ∧
    ∀ R : Polynomial F, (∀ x : F, R.eval x * (x ^ 2 + 1) = 1) →
      Fintype.card F - 1 ≤ R.natDegree := by
  have hcard_mod : Fintype.card F % 4 = 3 := by
    rw [hcard_eq]; exact odd_pow_mod_four_eq_three hp_mod hk_odd
  have hnz : ∀ x : F, x ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_card_mod_four_eq_three F hcard_mod
  refine ⟨hnz, fun R hR => ?_⟩
  by_contra hlt
  have hR_lt : R.natDegree < Fintype.card F - 1 := Nat.lt_of_not_le hlt
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hR_deg : R.degree < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]; omega
  obtain ⟨hred_deg, hred_coeff, hred_eval⟩ := reducedInvX2Plus1_props F hcard_mod
  have hred_deg' : (reducedInvX2Plus1 F).degree < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    by_cases hr0 : reducedInvX2Plus1 F = 0
    · rw [hr0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hr0, Nat.cast_lt]; omega
  have heq_eval : ∀ x ∈ (Finset.univ : Finset F), R.eval x = (reducedInvX2Plus1 F).eval x := by
    intro x _
    rw [hred_eval x]
    have hpx : (x ^ 2 + 1) ^ (Fintype.card F - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one (x ^ 2 + 1) (hnz x)
    have hexp : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by omega
    have hmul_inv : (x ^ 2 + 1) ^ (Fintype.card F - 2) * (x ^ 2 + 1) = 1 := by
      rw [← pow_succ, ← hexp, hpx]
    have hmul_R := hR x
    have hsub : (R.eval x - (x ^ 2 + 1) ^ (Fintype.card F - 2)) * (x ^ 2 + 1) = 0 := by
      rw [sub_mul, hmul_R, hmul_inv, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (hnz x))
  have hpoly_eq : R = reducedInvX2Plus1 F :=
    Polynomial.eq_of_degrees_lt_of_eval_finset_eq Finset.univ hR_deg hred_deg' heq_eval
  have hcoeff_eq : R.coeff (Fintype.card F - 1) = (reducedInvX2Plus1 F).coeff (Fintype.card F - 1) :=
    congrArg (fun f : Polynomial F => f.coeff (Fintype.card F - 1)) hpoly_eq
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hR_lt, hred_coeff] at hcoeff_eq
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Nat.not_odd_zero hk_odd)
  have hcast_ne := binom_pow_prime_sub_two_ne_zero_field F (p := p) (k := k) hp3 hk1
  rw [hcard_eq] at hcoeff_eq
  exact hcast_ne hcoeff_eq.symm

private theorem eval_mvPolyToUni {F : Type} [CommRing F]
    (R : MvPolynomial (Fin 1) F) (x : F) :
    (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial F)) R).eval x =
      MvPolynomial.eval (fun _ => x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem natDegree_mvPolyToUni_le {F : Type} [Field F] (R : MvPolynomial (Fin 1) F) :
    (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial F)) R).natDegree ≤
      polyDeg R := by
  let φ : MvPolynomial (Fin 1) F →ₐ[F] Polynomial F :=
    MvPolynomial.aeval (fun _ => Polynomial.X)
  change (φ R).natDegree ≤ R.totalDegree
  nth_rw 1 [MvPolynomial.as_sum R]
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun μ hμ => ?_)
  dsimp only [Function.comp_def]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_one, map_pow, MvPolynomial.aeval_X]
  refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
  have hle : μ 0 ≤ R.totalDegree := by
    have hsup := Finset.le_sup (f := fun σ : Fin 1 →₀ Nat => σ.sum fun _ e => e) hμ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one] at hsup
    exact hsup
  exact hle

/-- **Multivariate `|F| - 1` Tightness over Prime Fields `ZMod p` (`p ≡ 3 mod 4`):**
`P = x₀² + 1` has `Z_{𝔽_p}(P) = ∅`, and any `R ∈ 𝔽_p[x₀]` with `1 ≡ R * P` satisfies
`|𝔽_p| - 1 = p - 1 ≤ polyDeg R`. -/
theorem my21_tight_card_prime_lb (p : Nat) [Fact p.Prime] (hp_mod : p % 4 = 3) :
    ZeroSet (ZMod p) ![MvPolynomial.X (0 : Fin 1) ^ 2 + 1] = ∅ ∧
    ∀ R : MvPolynomial (Fin 1) (ZMod p),
      FuncEq (ZMod p) 1 (R * (MvPolynomial.X (0 : Fin 1) ^ 2 + 1)) →
      Fintype.card (ZMod p) - 1 ≤ polyDeg R := by
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
  obtain ⟨hnz, hlb⟩ := my21_tight_card_univariate_lb (ZMod p) hp_mod odd_one hcard
  refine ⟨?_, ?_⟩
  · ext x
    simp only [ZeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0
    simp only [Matrix.cons_val_zero, map_add, map_pow, MvPolynomial.eval_X, map_one] at h0
    exact hnz (x 0) h0
  · intro R hR
    let rPoly := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial (ZMod p))) R
    have hr_eval : ∀ x : ZMod p, rPoly.eval x * (x ^ 2 + 1) = 1 := by
      intro x
      have hx := (hR (fun _ => x)).symm
      rw [map_mul, map_one] at hx
      rw [← eval_mvPolyToUni R x] at hx
      simpa only [map_add, map_pow, MvPolynomial.eval_X, map_one] using hx
    exact le_trans (hlb rPoly hr_eval) (natDegree_mvPolyToUni_le R)

/-- **Multivariate `|F| - 1` Tightness over Non-Prime Extension Fields `GaloisField p k`
(`p ≡ 3 mod 4`, `k` odd):**
Rules out dependence solely on `char(F)`: `P = x₀² + 1` has `Z_F(P) = ∅` over `F = F_{p^k}`
and every `R` with `1 ≡ R * P` satisfies `|F| - 1 = p^k - 1 ≤ polyDeg R`. -/
theorem my21_tight_card_prime_power_lb (p k : Nat) [Fact p.Prime] (hp_mod : p % 4 = 3)
    (hk_odd : Odd k) :
    let F := GaloisField p k
    Nat.card F = p ^ k ∧
    ZeroSet F ![MvPolynomial.X (0 : Fin 1) ^ 2 + 1] = ∅ ∧
    ∀ R : MvPolynomial (Fin 1) F, FuncEq F 1 (R * (MvPolynomial.X (0 : Fin 1) ^ 2 + 1)) →
      p ^ k - 1 ≤ polyDeg R := by
  have hk_ne : k ≠ 0 := fun h0 => by subst h0; exact Nat.not_odd_zero hk_odd
  have : NeZero k := ⟨hk_ne⟩
  let F := GaloisField p k
  have : Fintype F := Fintype.ofFinite F
  have hcard_nat : Nat.card F = p ^ k := GaloisField.card p k hk_ne
  have hcard : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact hcard_nat
  have hchar : CharP F p := inferInstance
  obtain ⟨hnz, hlb⟩ := my21_tight_card_univariate_lb F hp_mod hk_odd hcard
  refine ⟨hcard_nat, ?_, ?_⟩
  · ext x
    simp only [ZeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0
    simp only [Matrix.cons_val_zero, map_add, map_pow, MvPolynomial.eval_X, map_one] at h0
    exact hnz (x 0) h0
  · intro R hR
    let rPoly := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial F)) R
    have hr_eval : ∀ x : F, rPoly.eval x * (x ^ 2 + 1) = 1 := by
      intro x
      have hx := (hR (fun _ => x)).symm
      rw [map_mul, map_one] at hx
      rw [← eval_mvPolyToUni R x] at hx
      simpa only [map_add, map_pow, MvPolynomial.eval_X, map_one] using hx
    exact le_trans (by rw [← hcard]; exact hlb rPoly hr_eval) (natDegree_mvPolyToUni_le R)

end LucasAndCardTightness

/-! ## Section 4: Tightness in `d` via `P = H^2 + 1` & Elementary Symmetric Polynomials -/

section DegreeTightness

/-- Folded multivariate polynomial `(Polynomial.aeval H) (reducedInvX2Plus1 F)` representing
`(H^2 + 1)^{|F| - 2}` over `F^n`. -/
noncomputable def reducedInvH2Plus1 (F : Type) [Field F] [Fintype F] {n : Nat}
    (H : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  Polynomial.aeval H (reducedInvX2Plus1 F)

/-- Evaluation of `Polynomial.aeval H f` at `x` equals `f.eval (H.eval x)`. -/
theorem eval_poly_aeval_mv {R : Type} [CommRing R] {n : Nat}
    (H : MvPolynomial (Fin n) R) (f : Polynomial R) (x : Fin n → R) :
    MvPolynomial.eval x (Polynomial.aeval H f) = f.eval (MvPolynomial.eval x H) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp

/-- Individual degree bound for `Polynomial.aeval H f`:
`(Polynomial.aeval H f).degreeOf i ≤ f.natDegree * H.degreeOf i`. -/
theorem degreeOf_poly_aeval_le {R : Type} [CommRing R] {n : Nat}
    (H : MvPolynomial (Fin n) R) (f : Polynomial R) (i : Fin n) :
    (Polynomial.aeval H f).degreeOf i ≤ f.natDegree * H.degreeOf i := by
  nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow f]
  rw [map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le i _ _) (Finset.sup_le fun k hk => ?_)
  rw [Finset.mem_range] at hk
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine le_trans (MvPolynomial.degreeOf_pow_le i H k) ?_
  exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp hk)

/-- **MY '21 Sharp `d` Lower Bound via `P = H^2 + 1`:**
Over any finite field `F` of cardinality `q = p^k` (`p` prime, `p ≡ 3 mod 4`, `k` odd), for EVERY
polynomial `H : MvPolynomial (Fin n) F` with individual degrees `H.degreeOf i ≤ 1` and
`1 ≤ polyDeg H`:
1. `Z_F(H^2 + 1) = ∅`;
2. `polyDeg (H^2 + 1) = 2 * polyDeg H`;
3. Every `R` with `1 ≡ R * (H^2 + 1)` over `F^n` satisfies
   `polyDeg H * (|F| - 1) = (polyDeg (H^2 + 1) / 2) * (|F| - 1) ≤ polyDeg R`. -/
theorem my21_tight_degree_H_lb (F : Type) [Field F] [Fintype F]
    {p k n : Nat} [Fact p.Prime] [CharP F p] (hp_mod : p % 4 = 3) (hk_odd : Odd k)
    (hcard_eq : Fintype.card F = p ^ k)
    (H : MvPolynomial (Fin n) F) (hindiv : ∀ i : Fin n, H.degreeOf i ≤ 1)
    (hdeg_pos : 1 ≤ polyDeg H) :
    ZeroSet F ![H ^ 2 + 1] = ∅ ∧
    polyDeg (H ^ 2 + 1) = 2 * polyDeg H ∧
    ∀ R : MvPolynomial (Fin n) F, FuncEq F 1 (R * (H ^ 2 + 1)) →
      polyDeg H * (Fintype.card F - 1) ≤ polyDeg R := by
  have hcard_mod : Fintype.card F % 4 = 3 := by
    rw [hcard_eq]; exact odd_pow_mod_four_eq_three hp_mod hk_odd
  have hnz : ∀ x : F, x ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_card_mod_four_eq_three F hcard_mod
  have hH_ne : H ≠ 0 := by
    intro h0
    subst h0
    simp [polyDeg] at hdeg_pos
  have hzero_empty : ZeroSet F ![H ^ 2 + 1] = ∅ := by
    ext x
    simp only [ZeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0
    simp only [Matrix.cons_val_zero, map_add, map_pow, map_one] at h0
    exact hnz (MvPolynomial.eval x H) h0
  have hdeg_P : polyDeg (H ^ 2 + 1) = 2 * polyDeg H := by
    have hsq : polyDeg (H ^ 2) = 2 * polyDeg H := polyDeg_pow_eq_of_isDomain hH_ne 2
    have hlt : polyDeg (1 : MvPolynomial (Fin n) F) < polyDeg (H ^ 2) := by
      rw [polyDeg_one_eq_zero, hsq]; omega
    rw [polyDeg_add_eq_left_of_lt hlt, hsq]
  refine ⟨hzero_empty, hdeg_P, fun R hR => ?_⟩
  let q := Fintype.card F
  let b := (q - 1) / 2
  have hq3 : 3 ≤ q := by dsimp only [q]; omega
  have hb_mul : 2 * b = q - 1 := by dsimp only [b, q]; omega
  have hb_pos : 1 ≤ b := by dsimp only [b, q]; omega
  let Rred := reduceFieldPoly F R
  let Hred := reducedInvH2Plus1 F H
  obtain ⟨hinv_deg, _, hinv_eval⟩ := reducedInvX2Plus1_props F hcard_mod
  have hHred_degOf : ∀ i : Fin n, Hred.degreeOf i < q := fun i => by
    dsimp only [Hred, reducedInvH2Plus1]
    have h1 := degreeOf_poly_aeval_le H (reducedInvX2Plus1 F) i
    have h2 : (reducedInvX2Plus1 F).natDegree * H.degreeOf i ≤ (q - 1) * 1 :=
      Nat.mul_le_mul hinv_deg (hindiv i)
    omega
  have hRred_degOf : ∀ i : Fin n, Rred.degreeOf i < q :=
    fun i => reduceFieldPoly_degreeOf_lt F R i
  have heval_eq : ∀ x : Fin n → F, MvPolynomial.eval x Rred = MvPolynomial.eval x Hred := by
    intro x
    rw [reduceFieldPoly_funcEq F R x]
    dsimp only [Hred, reducedInvH2Plus1]
    rw [eval_poly_aeval_mv, hinv_eval]
    have hHx := hnz (MvPolynomial.eval x H)
    have hpx : (MvPolynomial.eval x H ^ 2 + 1) ^ (q - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one _ hHx
    have hexp : q - 1 = (q - 2) + 1 := by omega
    have hmul_inv : (MvPolynomial.eval x H ^ 2 + 1) ^ (q - 2) *
        (MvPolynomial.eval x H ^ 2 + 1) = 1 := by
      rw [← pow_succ, ← hexp, hpx]
    have hxR := (hR x).symm
    rw [map_mul, map_add, map_pow, map_one] at hxR
    have hsub : (MvPolynomial.eval x R - (MvPolynomial.eval x H ^ 2 + 1) ^ (q - 2)) *
        (MvPolynomial.eval x H ^ 2 + 1) = 0 := by
      rw [sub_mul, hxR, hmul_inv, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hHx)
  have hpoly_eq : Rred = Hred := by
    rw [← sub_eq_zero]
    refine mvPoly_eq_zero_of_degreeOf_lt_card (Rred - Hred) (fun _ => Finset.univ)
      (fun i => by
        rw [Finset.card_univ]
        refine lt_of_le_of_lt ?_ (max_lt (hRred_degOf i) (hHred_degOf i))
        rw [sub_eq_add_neg]
        simpa only [MvPolynomial.degreeOf_neg] using MvPolynomial.degreeOf_add_le i Rred (-Hred))
      (fun x _ => by rw [map_sub, heval_eq x, sub_self])
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Nat.not_odd_zero hk_odd)
  have hcb_ne : ((Nat.choose (q - 2) b : Nat) : F) ≠ 0 := by
    have h := binom_pow_prime_sub_two_ne_zero_field F (p := p) (k := k) hp3 hk1
    rwa [← hcard_eq] at h
  let topTerm : MvPolynomial (Fin n) F :=
    MvPolynomial.C ((Nat.choose (q - 2) b : Nat) : F) * H ^ (2 * b)
  let restTerm : MvPolynomial (Fin n) F :=
    (∑ j ∈ Finset.Ico 1 b,
      MvPolynomial.C ((Nat.choose (q - 2) j + Nat.choose (q - 2) (j + b) : Nat) : F) *
        H ^ (2 * j)) + 1
  have hHred_split : Hred = topTerm + restTerm := by
    dsimp only [Hred, reducedInvH2Plus1, reducedInvX2Plus1, topTerm, restTerm]
    simp only [map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      map_pow, Polynomial.aeval_X, map_sum, map_one]
    change _ = _ + ((∑ j ∈ Finset.Ico 1 ((Fintype.card F - 1) / 2), _) + 1)
    ring
  have htop_deg : polyDeg topTerm = (q - 1) * polyDeg H := by
    have hc_ne : (MvPolynomial.C ((Nat.choose (q - 2) b : Nat) : F) : MvPolynomial (Fin n) F) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr hcb_ne
    have hpow_ne : H ^ (2 * b) ≠ 0 := pow_ne_zero _ hH_ne
    change (MvPolynomial.C ((Nat.choose (q - 2) b : Nat) : F) * H ^ (2 * b)).totalDegree = _
    rw [MvPolynomial.totalDegree_mul_of_isDomain hc_ne hpow_ne, MvPolynomial.totalDegree_C, zero_add]
    have hp := polyDeg_pow_eq_of_isDomain hH_ne (2 * b)
    dsimp only [polyDeg] at hp ⊢
    rw [hp, hb_mul]
  have hrest_lt : polyDeg restTerm ≤ (q - 3) * polyDeg H := by
    dsimp only [restTerm]
    refine le_trans (polyDeg_add_le _ _)
      (max_le ?_ (by rw [polyDeg_one_eq_zero]; exact Nat.zero_le _))
    refine le_trans (polyDeg_sum_le (Finset.Ico 1 b) _) (Finset.sup_le fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    refine le_trans (polyDeg_mul_le _ _) ?_
    rw [polyDeg_C_eq_zero, zero_add]
    exact le_trans (polyDeg_pow_le H (2 * j)) (Nat.mul_le_mul_right _ (by omega))
  have hHred_deg : polyDeg Hred = (q - 1) * polyDeg H := by
    have hlt_strict : polyDeg restTerm < polyDeg topTerm := by
      rw [htop_deg]
      have h1 : (q - 3) * polyDeg H < (q - 1) * polyDeg H :=
        Nat.mul_lt_mul_of_pos_right (by omega) hdeg_pos
      omega
    rw [hHred_split, polyDeg_add_eq_left_of_lt hlt_strict, htop_deg]
  calc
    polyDeg H * (Fintype.card F - 1) = (q - 1) * polyDeg H := Nat.mul_comm _ _
    _ = polyDeg Hred := hHred_deg.symm
    _ = polyDeg Rred := by rw [← hpoly_eq]
    _ ≤ polyDeg R := reduceFieldPoly_totalDegree_le F R

/-- Elementary symmetric polynomial `e_k(x_0, ..., x_{n-1}) = ∑_{|S| = k} ∏_{i ∈ S} x_i`. -/
noncomputable def elemSymPoly (F : Type) [CommRing F] (n k : Nat) : MvPolynomial (Fin n) F :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, MvPolynomial.X i

/-- Every elementary symmetric polynomial `elemSymPoly F n k` has individual degree at most `1` in
every variable `x_i`. -/
theorem degreeOf_elemSymPoly_le_one (F : Type) [CommRing F] (n k : Nat) (i : Fin n) :
    (elemSymPoly F n k).degreeOf i ≤ 1 := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) F)) =
        MvPolynomial.monomial (Finsupp.indicator s (fun _ _ => 1)) (1 : F) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        have hzero : Finsupp.indicator (∅ : Finset (Fin n)) (fun _ _ => 1) = 0 := by
          ext j; simp
        rw [Finset.prod_empty, hzero, MvPolynomial.monomial_zero', map_one]
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, ih]
        have hXa : (MvPolynomial.X a : MvPolynomial (Fin n) F) =
            MvPolynomial.monomial (Finsupp.single a 1) 1 := by
          rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
        have hind : Finsupp.single a 1 + Finsupp.indicator t (fun _ _ => 1) =
            Finsupp.indicator (insert a t) (fun _ _ => 1) := by
          ext j
          rw [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [Ne.symm hja, hja]
        rw [hXa, MvPolynomial.monomial_mul_monomial, one_mul, hind]
  dsimp only [elemSymPoly]
  refine le_trans (MvPolynomial.degreeOf_sum_le i _ _) (Finset.sup_le fun s _ => ?_)
  rw [hprod s]
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  have hmeq : m = Finsupp.indicator s (fun _ _ => 1) :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hmeq
  by_cases his : i ∈ s
  · simp [his]
  · simp [his]

/-- Total degree of `elemSymPoly F n k` equals `k` whenever `k ≤ n` over any nontrivial ring `F`. -/
theorem polyDeg_elemSymPoly_eq (F : Type) [CommRing F] [Nontrivial F] {n k : Nat} (hk : k ≤ n) :
    polyDeg (elemSymPoly F n k) = k := by
  let monoOf : Finset (Fin n) → (Fin n →₀ Nat) := fun s => Finsupp.indicator s (fun _ _ => 1)
  have hprod : ∀ s : Finset (Fin n),
      (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) F)) = MvPolynomial.monomial (monoOf s) 1 := by
    intro s
    induction s using Finset.induction with
    | empty =>
        have hzero : monoOf ∅ = 0 := by ext j; simp [monoOf]
        rw [Finset.prod_empty, hzero, MvPolynomial.monomial_zero', map_one]
    | @insert a t ha ih =>
        rw [Finset.prod_insert ha, ih]
        have hXa : (MvPolynomial.X a : MvPolynomial (Fin n) F) =
            MvPolynomial.monomial (Finsupp.single a 1) 1 := by
          rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
        have hind : Finsupp.single a 1 + monoOf t = monoOf (insert a t) := by
          ext j
          rw [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hja : j = a
          · subst hja; simp [monoOf, ha]
          · simp [monoOf, Ne.symm hja, hja]
        rw [hXa, MvPolynomial.monomial_mul_monomial, one_mul, hind]
  have hle : polyDeg (elemSymPoly F n k) ≤ k := by
    dsimp only [elemSymPoly]
    refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun s hs => ?_)
    rw [Finset.mem_powersetCard] at hs
    refine le_trans (polyDeg_prod_le s _) ?_
    calc
      (∑ i ∈ s, polyDeg (MvPolynomial.X i : MvPolynomial (Fin n) F)) ≤ ∑ _i ∈ s, 1 :=
        Finset.sum_le_sum fun i _ => polyDeg_X_le i
      _ = s.card := by simp
      _ = k := hs.2
  have hinj : ∀ s₁ s₂ : Finset (Fin n), monoOf s₁ = monoOf s₂ → s₁ = s₂ := by
    intro s₁ s₂ heq
    ext j
    have hj := congrFun (congrArg DFunLike.coe heq) j
    by_cases h1 : j ∈ s₁ <;> by_cases h2 : j ∈ s₂ <;> simp [monoOf, h1, h2] at hj ⊢
  let s0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hs0_card : s0.card = k := by
    have hbij : s0 = (Finset.range k).attach.image
        (fun j => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
      ext i
      simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hik; exact ⟨i.val, hik, Fin.ext rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact hv
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (Fin.val_eq_of_eq hab)),
      Finset.card_attach, Finset.card_range]
  have hs0_mem : s0 ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s0, hs0_card⟩
  have hcoeff : (elemSymPoly F n k).coeff (monoOf s0) = 1 := by
    dsimp only [elemSymPoly]
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single s0]
    · simp only [hprod s0, MvPolynomial.coeff_monomial, ↓reduceIte]
    · intro s _ hne
      rw [hprod s, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro h; exact absurd (hinj s s0 h) hne
    · intro h; exact absurd hs0_mem h
  have hmem_supp : monoOf s0 ∈ (elemSymPoly F n k).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact one_ne_zero
  have hge : k ≤ polyDeg (elemSymPoly F n k) := by
    have hsup := Finset.le_sup (f := fun σ : Fin n →₀ Nat => σ.sum fun _ e => e) hmem_supp
    have hsum_s0 : (monoOf s0).sum (fun _ e => e) = k := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have hite : (∑ i : Fin n, monoOf s0 i) = ∑ i : Fin n, if i ∈ s0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s0 <;> simp [monoOf, hi]
      rw [hite, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs0_card,
        Nat.cast_id]
    rw [hsum_s0] at hsup
    exact hsup
  exact le_antisymm hle hge

/-- **MY '21 Sharp `d` Lower Bound via Elementary Symmetric Polynomials `P = e_k(x)^2 + 1`:**
For any finite field `F = GaloisField p k_exp` (`p ≡ 3 mod 4`, `k_exp` odd) and any `1 ≤ d_half ≤ n`,
`P = (elemSymPoly F n d_half)^2 + 1` has `polyDeg P = 2 * d_half`, `Z_F(P) = ∅`, and every `R`
with `1 ≡ R * P` satisfies `d_half * (|F| - 1) = (polyDeg P / 2) * (|F| - 1) ≤ polyDeg R`. -/
theorem my21_tight_degree_elemSym_lb (p k_exp n d_half : Nat) [Fact p.Prime]
    (hp_mod : p % 4 = 3) (hk_odd : Odd k_exp) (hd1 : 1 ≤ d_half) (hdn : d_half ≤ n) :
    let F := GaloisField p k_exp
    let P := (elemSymPoly F n d_half) ^ 2 + 1
    ZeroSet F ![P] = ∅ ∧
    polyDeg P = 2 * d_half ∧
    ∀ R : MvPolynomial (Fin n) F, FuncEq F 1 (R * P) →
      d_half * (p ^ k_exp - 1) ≤ polyDeg R := by
  have hk_ne : k_exp ≠ 0 := fun h0 => by subst h0; exact Nat.not_odd_zero hk_odd
  have : NeZero k_exp := ⟨hk_ne⟩
  let F := GaloisField p k_exp
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k_exp := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k_exp hk_ne
  have hchar : CharP F p := inferInstance
  have hdeg_e : polyDeg (elemSymPoly F n d_half) = d_half := polyDeg_elemSymPoly_eq F hdn
  have hmain := my21_tight_degree_H_lb F hp_mod hk_odd hcard (elemSymPoly F n d_half)
    (degreeOf_elemSymPoly_le_one F n d_half) (by rw [hdeg_e]; exact hd1)
  rw [hdeg_e, hcard] at hmain
  exact hmain

/-- Choice-free `decide` witnesses for MY '21 arithmetic parameters and Lucas nonvanishing
(`p = 3, 7, 11`, `q = 3, 27, 7, 11`). -/
theorem my21_concrete_lucas_decide_witnesses :
    (3 % 4 = 3 ∧ 7 % 4 = 3 ∧ 11 % 4 = 3 ∧ (3 ^ 3) % 4 = 3 ∧ (7 ^ 3) % 4 = 3) ∧
    ((Nat.choose (3 ^ 1 - 2) ((3 ^ 1 - 1) / 2) : ZMod 3) ≠ 0) ∧
    ((Nat.choose (3 ^ 3 - 2) ((3 ^ 3 - 1) / 2) : ZMod 3) ≠ 0) ∧
    ((Nat.choose (7 ^ 1 - 2) ((7 ^ 1 - 1) / 2) : ZMod 7) ≠ 0) ∧
    ((Nat.choose (11 ^ 1 - 2) ((11 ^ 1 - 1) / 2) : ZMod 11) ≠ 0) := by
  decide

/-- Lucas nonvanishing witness for `q = 7^3 = 343` via `binom_pow_prime_sub_two_ne_zero`. -/
theorem my21_concrete_q343_witness :
    ((Nat.choose (7 ^ 3 - 2) ((7 ^ 3 - 1) / 2) : ZMod 7) ≠ 0) := by
  have hprime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact @binom_pow_prime_sub_two_ne_zero 7 hprime7 (by decide) 3 (by decide)

end DegreeTightness

end PNP.FiniteFieldEffectiveNullstellensatzCore

