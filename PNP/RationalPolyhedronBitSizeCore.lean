/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Rational Polyhedral Bit-Size Complexity, Exact Farkas Duality, & Constructive Minkowski–Weyl

This module establishes the quantitative polyhedral-geometry core underlying Schrijver's
rational bit-size complexity bounds (*Theory of Linear and Integer Programming*, Wiley, 1986,
§§2.1, 8.9, 10.2) and Ben-Amram & Genaim (*J. ACM* **61**(4):1–55, 2014,
`doi:10.1145/2629488`, §2.1):

1. **Exact Schrijver / Ben-Amram–Genaim Bit-Size Definitions (`Section 1`):**
   - `integerPoints`, `IsRationalPolyhedron`, `integerHull`, `IsIntegerPolyhedron`,
     `intBitSize`, `ratBitSize`, `vecBitSize`, `ineqBitSize`, `facetSize` (`‖P‖_f`), and
     `vertexSize` (`‖P‖_v`) match `atlas-lean` (`IntegerHullBitSizeWanted.lean`) verbatim,
     including the `r.den = 1` integer convention (`ratBitSize_intCast`, `ratBitSize_div_coprime`),
     empty-polyhedron convention (`vertexSize_empty`), and unbounded recession-cone convention.
   - Algebraic clearing-denominator and Leibniz determinant bounds (`natAbs_add_one_mul_den_le`,
     `det_natAbs_le_prod_row_l1`) bound every `r × r` integer minor without Euclidean norms.
2. **Exact Rational Fourier–Motzkin Elimination & Farkas Duality (`Section 2`):**
   - Constructive variable-by-variable Fourier–Motzkin elimination over `ℚ`
     (`fourier_motzkin_unsat_iff`) proves both homogeneous Farkas' Lemma (`farkas_homogeneous_iff`)
     and affine Farkas' Lemma (`farkas_affine_iff`), as well as finite-cone double duality
     (`cone_double_dual_mem_iff`).
3. **Constructive Minkowski–Weyl Decomposition & Integral Cramer Generators (`Section 3`):**
   - Every rational H-cone `{z ∈ ℚ^d | M *ᵥ z ≤ 0}` with integer matrix `M` equals the conic
     hull of finitely many integer vectors whose entries are `0` or `±` an `r × r` minor of `M`
     (`r ≤ d - 1`), combining a Cramer basis of the lineality space `ker M` with pointed-cone
     active-rank induction (`hcone_eq_pointedCone_hull_cramer`).
   - Homogenizing `P = {x | A *ᵥ x ≤ b}` into `C_P ⊆ ℚ^{n+1}` yields finite generation
     `P = conv(X) + cone(Y)` with integral recession rays `Y`, explicit vertex/ray coordinate
     bounds, and Schrijver's quantitative facet-to-vertex complexity bound
     `vertexSize P ≤ 4 * n ^ 2 * facetSize P` (completed with integer-generator preservation for
     integer polyhedra in `PNP.IntegerHullBitSizeAndMeyerTheorem`).
4. **Boundary-Convention Witnesses (`Section 4`):**
   - Explicit witnesses for the `r.den = 1` convention (`ratBitSize (1 : ℚ) = 2` vs.
     `ratBitSize (1 / 2 : ℚ) = 4`), empty polyhedron (`‖∅‖_v = n`, `‖∅‖_f ≥ 2n + 2`), and
     unbounded recession cone (`P = {x : Fin 1 → ℚ | -x 0 ≤ 0}` with ray `y = ![1]`).

## Scope & Citations

- A. M. Ben-Amram & S. Genaim, *Ranking Functions for Linear-Constraint Loops*,
  *J. ACM* **61**(4):1–55 (2014), `doi:10.1145/2629488`, §2.1.
- R. R. Meyer, *On the existence of optimal solutions to integer and mixed-integer programming
  problems*, *Math. Program.* **7**(1):223–235 (1974), `doi:10.1007/BF01585518`.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley (1986), §§2.1, 8.9, 10.2.
- All results here are exact algebraic statements over `ℚ` and `ℤ` (finite polyhedra and cones);
  no continuous approximation or `P ≠ NP` claim is made.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.RationalPolyhedronBitSizeCore

/-! ## Section 1: Polyhedra, Bit Sizes, and Exact Arithmetic Bounds -/

section Definitions

variable {n : ℕ}

/-- **Integer points.** The points of `ℚ^n` all of whose coordinates are integers, that is, the
image of `ℤ^n` under the coordinatewise embedding. -/
def integerPoints (n : ℕ) : Set (Fin n → ℚ) :=
  Set.range fun z : Fin n → ℤ ↦ fun i ↦ (z i : ℚ)

/-- **Rational polyhedron.** A set `P ⊆ ℚ^n` is a rational polyhedron when it is the solution set
of a finite system `A *ᵥ x ≤ b` (componentwise) with rational `A` and `b`; a system with no rows
describes all of `ℚ^n`. -/
def IsRationalPolyhedron (P : Set (Fin n → ℚ)) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), P = {x | A *ᵥ x ≤ b}

/-- **Integer hull.** The integer hull `P_I = conv(P ∩ ℤ^n)` of `P ⊆ ℚ^n`, the convex hull over
`ℚ` of the integer points of `P`. -/
def integerHull (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  convexHull ℚ (P ∩ integerPoints n)

/-- **Integer polyhedron.** A rational polyhedron equal to its integer hull (`P = P_I`). -/
def IsIntegerPolyhedron (P : Set (Fin n → ℚ)) : Prop :=
  IsRationalPolyhedron P ∧ integerHull P = P

/-- **Bit size of an integer.** `‖x‖ = 1 + ⌈log₂(|x| + 1)⌉`: one sign bit plus the binary length
of `|x|`, so `‖0‖ = 1`. -/
def intBitSize (x : ℤ) : ℕ :=
  1 + Nat.clog 2 (x.natAbs + 1)

/-- **Bit size of a rational.** An integer `r` (`r.den = 1`) has its integer bit size; a
non-integer `r = p / q` in lowest terms with `q ≥ 2` has
`‖r‖ = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉`. -/
def ratBitSize (r : ℚ) : ℕ :=
  if r.den = 1 then intBitSize r.num
  else 1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1)

/-- **Bit size of a vector.** For `a ∈ ℚ^n`, `‖a‖ = n + ∑ᵢ ‖aᵢ‖`. -/
def vecBitSize (a : Fin n → ℚ) : ℕ :=
  n + ∑ i, ratBitSize (a i)

/-- **Bit size of an inequality.** The inequality `a ⬝ᵥ x ≤ c` with `a ∈ ℚ^n` and `c ∈ ℚ` has
size `1 + ‖c‖ + ‖a‖`. -/
def ineqBitSize (a : Fin n → ℚ) (c : ℚ) : ℕ :=
  1 + ratBitSize c + vecBitSize a

/-- **Facet-size budget predicate.** The set of valid facet bit-size budgets `φ ≥ n` for `P`. -/
def facetSizeSet (P : Set (Fin n → ℚ)) : Set ℕ :=
  {φ | n ≤ φ ∧ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    P = {x | A *ᵥ x ≤ b} ∧ ∀ i, ineqBitSize (A i) (b i) ≤ φ}

/-- **Facet size.** `‖P‖_f` is the least `φ ≥ n` such that `P = {x | A *ᵥ x ≤ b}` for a finite
rational system whose inequalities each have bit size at most `φ`. -/
noncomputable def facetSize (P : Set (Fin n → ℚ)) : ℕ :=
  sInf (facetSizeSet P)

/-- **Vertex-size budget predicate.** The set of valid vertex bit-size budgets `ψ ≥ n` for `P`,
requiring integral generators whenever `P` is an integer polyhedron. -/
def vertexSizeSet (P : Set (Fin n → ℚ)) : Set ℕ :=
  {ψ | n ≤ ψ ∧ ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ),
    P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
    (∀ i, vecBitSize (x i) ≤ ψ) ∧ (∀ j, vecBitSize (y j) ≤ ψ) ∧
    (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n)}

/-- **Vertex size.** `‖P‖_v` is the least `ψ ≥ n` admitting a generator representation
`P = conv(x) + cone(y)` with all generators of bit size at most `ψ` (and integral when `P` is
an integer polyhedron). -/
noncomputable def vertexSize (P : Set (Fin n → ℚ)) : ℕ :=
  sInf (vertexSizeSet P)

/-- **Rational bit size on integers.** Coercing an integer `z : ℤ` to `ℚ` satisfies `r.den = 1`,
so `ratBitSize (z : ℚ) = intBitSize z`. -/
theorem ratBitSize_intCast (z : ℤ) : ratBitSize (z : ℚ) = intBitSize z := by
  simp [ratBitSize]

/-- **Rational bit size on reduced non-integer fractions.** For coprime `p : ℤ` and `q : ℕ` with
`2 ≤ q`, `ratBitSize ((p : ℚ) / q) = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉`. -/
theorem ratBitSize_div_coprime (p : ℤ) (q : ℕ) (hq : 2 ≤ q) (hcop : p.natAbs.Coprime q) :
    ratBitSize ((p : ℚ) / q) = 1 + Nat.clog 2 (p.natAbs + 1) + Nat.clog 2 (q + 1) := by
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hcross_q : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have hnd : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := Rat.num_div_den r
    field_simp [hrden0, hq0] at hnd
    linarith
  have hcross : r.num * (q : ℤ) = p * (r.den : ℤ) := by exact_mod_cast hcross_q
  have hnat : r.num.natAbs * q = p.natAbs * r.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hden_dvd_q : r.den ∣ q :=
    r.reduced.symm.dvd_of_dvd_mul_left ⟨p.natAbs, by linarith⟩
  have hq_dvd_den : q ∣ r.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by linarith⟩
  have hden : r.den = q := Nat.dvd_antisymm hden_dvd_q hq_dvd_den
  have hnum : r.num = p := by
    rw [hden] at hcross
    exact Int.eq_of_mul_eq_mul_right (Int.natCast_ne_zero.mpr (by omega)) hcross
  have hqne1 : q ≠ 1 := by omega
  change ratBitSize r = _
  unfold ratBitSize
  rw [hden, hnum]
  simp only [hqne1, ↓reduceIte]

/-- Every integer bit size is at least `1`. -/
theorem one_le_intBitSize (z : ℤ) : 1 ≤ intBitSize z := by
  unfold intBitSize; omega

/-- Every rational bit size is at least `1`. -/
theorem one_le_ratBitSize (r : ℚ) : 1 ≤ ratBitSize r := by
  unfold ratBitSize
  split_ifs
  · exact one_le_intBitSize _
  · omega

/-- Every vector bit size in `ℚ^n` is at least `2 * n`. -/
theorem two_mul_le_vecBitSize (a : Fin n → ℚ) : 2 * n ≤ vecBitSize a := by
  unfold vecBitSize
  have hsum : n ≤ ∑ i : Fin n, ratBitSize (a i) := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, ratBitSize (a i) := Finset.sum_le_sum fun i _ => one_le_ratBitSize (a i)
  omega

/-- Every inequality bit size in `ℚ^n` is at least `2 * n + 2`. -/
theorem two_mul_add_two_le_ineqBitSize (a : Fin n → ℚ) (c : ℚ) :
    2 * n + 2 ≤ ineqBitSize a c := by
  unfold ineqBitSize
  have h1 := one_le_ratBitSize c
  have h2 := two_mul_le_vecBitSize a
  omega

/-- Every rational polyhedron admits a least facet size `facetSize P`. -/
theorem isLeast_facetSize {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P) :
    IsLeast (facetSizeSet P) (facetSize P) := by
  rcases hP with ⟨m, A, b, hEq⟩
  let φ : ℕ := max n (Finset.univ.sup fun i : Fin m => ineqBitSize (A i) (b i))
  have hmem : φ ∈ facetSizeSet P := by
    refine ⟨le_max_left _ _, m, A, b, hEq, fun i => ?_⟩
    exact le_trans (Finset.le_sup (f := fun j : Fin m => ineqBitSize (A j) (b j))
      (Finset.mem_univ i)) (le_max_right _ _)
  exact ⟨Nat.sInf_mem ⟨φ, hmem⟩, fun _ hb => Nat.sInf_le hb⟩

/-- Core algebraic bit-size lemma: for every rational `r`,
`(|r.num| + 1) * r.den ≤ 2 ^ (ratBitSize r - 1)`. -/
theorem natAbs_add_one_mul_den_le (r : ℚ) :
    (r.num.natAbs + 1) * r.den ≤ 2 ^ (ratBitSize r - 1) := by
  unfold ratBitSize
  split_ifs with hden
  · rw [hden, mul_one, intBitSize]
    simp only [Nat.add_sub_cancel_left]
    exact Nat.le_pow_clog (by omega : 1 < 2) (r.num.natAbs + 1)
  · have h1 : r.num.natAbs + 1 ≤ 2 ^ Nat.clog 2 (r.num.natAbs + 1) :=
      Nat.le_pow_clog (by omega : 1 < 2) (r.num.natAbs + 1)
    have h2 : r.den ≤ 2 ^ Nat.clog 2 (r.den + 1) :=
      le_trans (Nat.le_succ r.den) (Nat.le_pow_clog (by omega : 1 < 2) (r.den + 1))
    have hexp : 1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1) - 1 =
        Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1) := by omega
    rw [hexp, pow_add]
    exact Nat.mul_le_mul h1 h2

/-- Upper bound on `intBitSize z` from a power-of-two bound on `z.natAbs`. -/
theorem intBitSize_le_of_natAbs_le_pow {z : ℤ} {k : ℕ} (hz : z.natAbs ≤ 2 ^ k) :
    intBitSize z ≤ k + 2 := by
  unfold intBitSize
  have h1 : z.natAbs + 1 ≤ 2 ^ (k + 1) := by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc z.natAbs + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right hz 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hp _
      _ = 2 ^ (k + 1) := by ring
  have hclog : Nat.clog 2 (z.natAbs + 1) ≤ k + 1 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h1
  omega

/-- Reduced numerator and denominator of `(p : ℚ) / (q : ℚ)` are bounded by `|p|` and `q`. -/
theorem rat_num_den_le_of_div {p : ℤ} {q : ℕ} (hq : 0 < q) :
    (((p : ℚ) / (q : ℚ)).num.natAbs ≤ p.natAbs) ∧ (((p : ℚ) / (q : ℚ)).den ≤ q) := by
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have hcross_q : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have hnd : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := Rat.num_div_den r
    field_simp [hrden0, hq0] at hnd
    linarith
  have hcross : r.num * (q : ℤ) = p * (r.den : ℤ) := by exact_mod_cast hcross_q
  have hnat : r.num.natAbs * q = p.natAbs * r.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hden_dvd : r.den ∣ q := by
    have hcop : r.den.Coprime r.num.natAbs := r.reduced.symm
    exact hcop.dvd_of_dvd_mul_left ⟨p.natAbs, by linarith⟩
  have hden_le : r.den ≤ q := Nat.le_of_dvd hq hden_dvd
  have hnum_le : r.num.natAbs ≤ p.natAbs := by
    rcases hden_dvd with ⟨c, hc⟩
    have hcpos : 0 < c := by
      by_contra hc0
      have : c = 0 := by omega
      rw [this, mul_zero] at hc
      omega
    have hmul : r.num.natAbs * c = p.natAbs := by
      have : r.num.natAbs * (r.den * c) = p.natAbs * r.den := by rw [← hc]; exact hnat
      have hrpos : 0 < r.den := r.den_pos
      have : (r.num.natAbs * c) * r.den = p.natAbs * r.den := by linarith
      exact Nat.eq_of_mul_eq_mul_right hrpos this
    calc r.num.natAbs = r.num.natAbs * 1 := (mul_one _).symm
      _ ≤ r.num.natAbs * c := Nat.mul_le_mul_left _ hcpos
      _ = p.natAbs := hmul
  exact ⟨hnum_le, hden_le⟩

/-- Upper bound on `ratBitSize ((p : ℚ) / (q : ℚ))` from power-of-two bounds on `|p|` and `q`. -/
theorem ratBitSize_div_le_of_le_pow {p : ℤ} {q k : ℕ} (hq : 0 < q)
    (hp : p.natAbs ≤ 2 ^ k) (hqle : q ≤ 2 ^ k) :
    ratBitSize ((p : ℚ) / (q : ℚ)) ≤ 2 * k + 3 := by
  have ⟨hnum_le, hden_le⟩ := rat_num_den_le_of_div (p := p) hq
  have hp2 : ((p : ℚ) / (q : ℚ)).num.natAbs + 1 ≤ 2 ^ (k + 1) := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc ((p : ℚ) / (q : ℚ)).num.natAbs + 1 ≤ p.natAbs + 1 := Nat.add_le_add_right hnum_le 1
      _ ≤ 2 ^ k + 1 := Nat.add_le_add_right hp 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hpow _
      _ = 2 ^ (k + 1) := by ring
  have hq2 : ((p : ℚ) / (q : ℚ)).den + 1 ≤ 2 ^ (k + 1) := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc ((p : ℚ) / (q : ℚ)).den + 1 ≤ q + 1 := Nat.add_le_add_right hden_le 1
      _ ≤ 2 ^ k + 1 := Nat.add_le_add_right hqle 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hpow _
      _ = 2 ^ (k + 1) := by ring
  have hc1 : Nat.clog 2 (((p : ℚ) / (q : ℚ)).num.natAbs + 1) ≤ k + 1 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hp2
  have hc2 : Nat.clog 2 (((p : ℚ) / (q : ℚ)).den + 1) ≤ k + 1 :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hq2
  unfold ratBitSize
  split_ifs
  · unfold intBitSize; omega
  · omega

/-- Sum-to-product elementary inequality on `Finset`: `1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1)`. -/
theorem one_add_sum_le_prod_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hpos : 1 ≤ ∏ i ∈ s, (f i + 1) :=
      Finset.one_le_prod fun i _ => by omega
    calc 1 + (f a + ∑ i ∈ s, f i)
        = f a + (1 + ∑ i ∈ s, f i) := by omega
      _ ≤ f a * (∏ i ∈ s, (f i + 1)) + ∏ i ∈ s, (f i + 1) := by
          have hfa : f a ≤ f a * ∏ i ∈ s, (f i + 1) := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.add_le_add hfa ih
      _ = (f a + 1) * ∏ i ∈ s, (f i + 1) := by ring

/-- Pointwise monotonicity of `Finset.prod` on `ℕ`. -/
theorem prod_le_prod_nat {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Clearing denominators of a finite rational vector `v : Fin d → ℚ`: multiplying by
`D = ∏ j, (v j).den` yields an integer vector whose `ℓ₁` norm plus `D` is bounded by
`2 ^ (∑ j, (ratBitSize (v j) - 1))`. -/
theorem clear_den_l1_bound {d : ℕ} (v : Fin d → ℚ) :
    let D : ℕ := ∏ j : Fin d, (v j).den
    0 < D ∧
    (∀ j : Fin d, ∃ z : ℤ, (D : ℚ) * v j = (z : ℚ) ∧
      z.natAbs = (v j).num.natAbs * (∏ k ∈ Finset.univ.erase j, (v k).den)) ∧
    D + ∑ j : Fin d, ((v j).num.natAbs * (∏ k ∈ Finset.univ.erase j, (v k).den)) ≤
      2 ^ (∑ j : Fin d, (ratBitSize (v j) - 1)) := by
  intro D
  have hDpos : 0 < D := Finset.prod_pos fun j _ => (v j).den_pos
  refine ⟨hDpos, ?_, ?_⟩
  · intro j
    let Pj : ℕ := ∏ k ∈ Finset.univ.erase j, (v k).den
    have hDsplit : D = (v j).den * Pj := by
      simpa [D, Pj] using (Finset.mul_prod_erase Finset.univ (fun k => (v k).den)
        (Finset.mem_univ j)).symm
    refine ⟨(v j).num * (Pj : ℤ), ?_, ?_⟩
    · have hden0 : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).den_ne_zero
      calc (D : ℚ) * v j = ((v j).den : ℚ) * (Pj : ℚ) * ((v j).num / (v j).den) := by
            rw [hDsplit, Nat.cast_mul, Rat.num_div_den]
        _ = ((v j).num : ℚ) * (Pj : ℚ) := by field_simp [hden0]
        _ = (((v j).num * (Pj : ℤ) : ℤ) : ℚ) := by push_cast; ring
    · simp only [Int.natAbs_mul, Int.natAbs_natCast, Pj]
  · have hterm : ∀ j : Fin d,
        (v j).num.natAbs * (∏ k ∈ Finset.univ.erase j, (v k).den) ≤ (v j).num.natAbs * D := by
      intro j
      have hDsplit : D = (v j).den * ∏ k ∈ Finset.univ.erase j, (v k).den := by
        simpa [D] using (Finset.mul_prod_erase Finset.univ (fun k => (v k).den)
          (Finset.mem_univ j)).symm
      have hle : ∏ k ∈ Finset.univ.erase j, (v k).den ≤ D := by
        rw [hDsplit]
        exact Nat.le_mul_of_pos_left _ (v j).den_pos
      exact Nat.mul_le_mul_left _ hle
    calc D + ∑ j : Fin d, (v j).num.natAbs * (∏ k ∈ Finset.univ.erase j, (v k).den)
        ≤ D + ∑ j : Fin d, (v j).num.natAbs * D :=
          Nat.add_le_add_left (Finset.sum_le_sum fun j _ => hterm j) D
      _ = (1 + ∑ j : Fin d, (v j).num.natAbs) * D := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (∏ j : Fin d, ((v j).num.natAbs + 1)) * ∏ j : Fin d, (v j).den :=
          Nat.mul_le_mul_right D (one_add_sum_le_prod_add_one Finset.univ (fun j => (v j).num.natAbs))
      _ = ∏ j : Fin d, ((v j).num.natAbs + 1) * (v j).den := by rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ j : Fin d, 2 ^ (ratBitSize (v j) - 1) :=
          prod_le_prod_nat Finset.univ fun j _ => natAbs_add_one_mul_den_le (v j)
      _ = 2 ^ (∑ j : Fin d, (ratBitSize (v j) - 1)) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Triangle inequality for `Int.natAbs` over a `Finset` sum. -/
theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Multiplicativity of `Int.natAbs` over a `Finset` product. -/
theorem natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

/-- **Leibniz determinant `ℓ₁` bound.** For every `r × r` integer matrix `M`, the absolute value
of `M.det` is bounded by the product of the `ℓ₁` norms of its rows (no Euclidean norm or
Hadamard inequality required). -/
theorem det_natAbs_le_prod_row_l1 {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    M.det.natAbs ≤ ∏ i : Fin r, ∑ j : Fin r, (M i j).natAbs := by
  rw [Matrix.det_apply]
  have h1 : (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, M (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, M (σ i) i).natAbs :=
    natAbs_sum_le _ _
  have h2 : ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, M (σ i) i).natAbs =
      ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (M (σ i) i).natAbs := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [smul_eq_mul, Int.natAbs_mul]
    have hsgn : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsgn, one_mul, natAbs_prod]
  have h3 : ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (M (σ i) i).natAbs =
      ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (M i (σ i)).natAbs := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ fun σ => ?_
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp
  have h4 : ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (M i (σ i)).natAbs ≤
      ∑ f : Fin r → Fin r, ∏ i : Fin r, (M i (f i)).natAbs := by
    have hinj : Function.Injective (fun σ : Equiv.Perm (Fin r) => (σ : Fin r → Fin r)) :=
      fun _ _ h => Equiv.ext (congrFun h)
    calc ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (M i (σ i)).natAbs
        = ∑ f ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin r) => (σ : Fin r → Fin r)),
            ∏ i : Fin r, (M i (f i)).natAbs := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      _ ≤ ∑ f : Fin r → Fin r, ∏ i : Fin r, (M i (f i)).natAbs :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h5 : (∏ i : Fin r, ∑ j : Fin r, (M i j).natAbs) =
      ∑ f : Fin r → Fin r, ∏ i : Fin r, (M i (f i)).natAbs := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i j : Fin r) => (M i j).natAbs))
  have hdet_eq : (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i : Fin r, M (σ i) i) =
      (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, M (σ i) i) := by
    refine Finset.sum_congr rfl fun σ _ => rfl
  rw [hdet_eq]
  omega

/-- If every row of an `r × r` integer matrix `M` has `ℓ₁` norm at most `L`, then
`M.det.natAbs ≤ L ^ r`. -/
theorem det_natAbs_le_pow_of_row_l1_le {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (L : ℕ)
    (hL : ∀ i : Fin r, ∑ j : Fin r, (M i j).natAbs ≤ L) :
    M.det.natAbs ≤ L ^ r := by
  calc M.det.natAbs ≤ ∏ i : Fin r, ∑ j : Fin r, (M i j).natAbs := det_natAbs_le_prod_row_l1 M
    _ ≤ ∏ _i : Fin r, L := prod_le_prod_nat Finset.univ fun i _ => hL i
    _ = L ^ r := by simp

end Definitions

/-! ## Section 2: Exact Rational Fourier–Motzkin Elimination & Farkas Duality -/

section FourierMotzkin

/-- A homogeneous linear inequality over `ℚ^d`: `(a, strict)` encodes `a ⬝ᵥ x < 0` if
`strict = true` and `a ⬝ᵥ x ≤ 0` if `strict = false`. -/
structure HomIneq (d : ℕ) where
  coeff : Fin d → ℚ
  strict : Bool

/-- Satisfaction of a single homogeneous linear inequality at `x : Fin d → ℚ`. -/
def HomIneq.Satisfies {d : ℕ} (ineq : HomIneq d) (x : Fin d → ℚ) : Prop :=
  if ineq.strict then ineq.coeff ⬝ᵥ x < 0 else ineq.coeff ⬝ᵥ x ≤ 0

/-- A nonnegative combination of homogeneous inequalities from `S` that sums to `0` and places
strictly positive weight on at least one strict inequality. -/
def HasStrictZeroComb {d : ℕ} (S : List (HomIneq d)) : Prop :=
  ∃ w : Fin S.length → ℚ,
    (∀ i, 0 ≤ w i) ∧
    (∃ i, (S.get i).strict = true ∧ 0 < w i) ∧
    (∑ i : Fin S.length, w i • (S.get i).coeff) = 0

/-- Soundness of `HasStrictZeroComb`: if `S` admits a strict zero combination, no `x ∈ ℚ^d`
satisfies all inequalities in `S`. -/
theorem not_sat_of_hasStrictZeroComb {d : ℕ} {S : List (HomIneq d)}
    (hcomb : HasStrictZeroComb S) : ¬ ∃ x : Fin d → ℚ, ∀ ineq ∈ S, ineq.Satisfies x := by
  rintro ⟨x, hx⟩
  rcases hcomb with ⟨w, hw, ⟨i0, hstrict0, hw0⟩, hsum0⟩
  have hdot0 : (∑ i : Fin S.length, w i • (S.get i).coeff) ⬝ᵥ x = 0 := by
    rw [hsum0, zero_dotProduct]
  have hsum_dot : (∑ i : Fin S.length, w i • (S.get i).coeff) ⬝ᵥ x =
      ∑ i : Fin S.length, w i * ((S.get i).coeff ⬝ᵥ x) := by
    simp [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hle : ∀ i : Fin S.length, w i * ((S.get i).coeff ⬝ᵥ x) ≤ 0 := by
    intro i
    have hsi := hx (S.get i) (List.get_mem S i)
    unfold HomIneq.Satisfies at hsi
    have hval : (S.get i).coeff ⬝ᵥ x ≤ 0 := by
      split_ifs at hsi
      · exact le_of_lt hsi
      · exact hsi
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) hval
  have hlt0 : w i0 * ((S.get i0).coeff ⬝ᵥ x) < 0 := by
    have hsi := hx (S.get i0) (List.get_mem S i0)
    unfold HomIneq.Satisfies at hsi
    simp only [hstrict0, ↓reduceIte] at hsi
    exact mul_neg_of_pos_of_neg hw0 hsi
  have hneg : ∑ i : Fin S.length, w i * ((S.get i).coeff ⬝ᵥ x) < 0 := by
    calc ∑ i : Fin S.length, w i * ((S.get i).coeff ⬝ᵥ x)
        < ∑ _i : Fin S.length, (0 : ℚ) :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ i0, hlt0⟩
      _ = 0 := by simp
  linarith

/-- Helper: drop the `0`-th coordinate from `a : Fin (d + 1) → ℚ`. -/
def tailVec {d : ℕ} (a : Fin (d + 1) → ℚ) : Fin d → ℚ :=
  fun j => a j.succ

/-- Dot product splits at coordinate `0`. -/
theorem dotProduct_cons_split {d : ℕ} (a x : Fin (d + 1) → ℚ) :
    a ⬝ᵥ x = a 0 * x 0 + tailVec a ⬝ᵥ tailVec x := by
  simp [dotProduct, tailVec, Fin.sum_univ_succ]

/-- One Fourier–Motzkin elimination step removing coordinate `0`: yields a list of inequalities
in `ℚ^d` together with the source indices and positive multipliers that generated each row. -/
private structure FMOrigin (m : ℕ) where
  terms : List (Fin m × ℚ)

private def fmStep {d : ℕ} (S : List (HomIneq (d + 1))) :
    List (HomIneq d × FMOrigin S.length) :=
  let idx := List.finRange S.length
  let zeros : List (HomIneq d × FMOrigin S.length) :=
    idx.filterMap fun i =>
      if (S.get i).coeff 0 = 0 then
        some (⟨tailVec (S.get i).coeff, (S.get i).strict⟩, ⟨[(i, 1)]⟩)
      else none
  let pos : List (Fin S.length) := idx.filter fun i => decide (0 < (S.get i).coeff 0)
  let neg : List (Fin S.length) := idx.filter fun i => decide ((S.get i).coeff 0 < 0)
  let pairs : List (HomIneq d × FMOrigin S.length) :=
    pos.flatMap fun p =>
      neg.map fun q =>
        let ap := (S.get p).coeff 0
        let aq := (S.get q).coeff 0
        let c : Fin d → ℚ := (-aq) • tailVec (S.get p).coeff + ap • tailVec (S.get q).coeff
        (⟨c, (S.get p).strict || (S.get q).strict⟩, ⟨[(p, -aq), (q, ap)]⟩)
  zeros ++ pairs

/-- Every entry `(ineq', orig)` produced by `fmStep S` is a genuine positive combination of rows
of `S` whose `0`-th coordinate cancels, whose tail equals `ineq'.coeff`, and whose strictness
matches whether some contributing row of `S` is strict. -/
private theorem fmStep_origin_spec {d : ℕ} (S : List (HomIneq (d + 1)))
    {entry : HomIneq d × FMOrigin S.length} (he : entry ∈ fmStep S) :
    (∀ t ∈ entry.2.terms, 0 < t.2) ∧
    (entry.1.strict = true → ∃ t ∈ entry.2.terms, (S.get t.1).strict = true) ∧
    (entry.2.terms.map fun t => t.2 * (S.get t.1).coeff 0).sum = 0 ∧
    (∀ j : Fin d,
      (entry.2.terms.map fun t => t.2 * (S.get t.1).coeff j.succ).sum = entry.1.coeff j) := by
  unfold fmStep at he
  rw [List.mem_append] at he
  rcases he with hz | hp
  · rw [List.mem_filterMap] at hz
    rcases hz with ⟨i, _, hi⟩
    split_ifs at hi with h0
    · injection hi with hEq
      subst hEq
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht; simp at ht; subst ht; norm_num
      · intro hs; exact ⟨(i, 1), by simp, hs⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
        exact h0
      · intro j
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
        rfl
  · rw [List.mem_flatMap] at hp
    rcases hp with ⟨p, hp_mem, hq⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨q, hq_mem, hEq⟩
    subst hEq
    rw [List.mem_filter] at hp_mem hq_mem
    have hap : 0 < (S.get p).coeff 0 := of_decide_eq_true hp_mem.2
    have haq : (S.get q).coeff 0 < 0 := of_decide_eq_true hq_mem.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> linarith
    · intro hs
      simp only [Bool.or_eq_true] at hs
      rcases hs with hsp | hsq
      · exact ⟨(p, -(S.get q).coeff 0), by simp, hsp⟩
      · exact ⟨(q, (S.get p).coeff 0), by simp, hsq⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    · intro j
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, tailVec]

/-- Realizing a solution `x' : Fin d → ℚ` of the Fourier–Motzkin projected system into a full
solution `Fin.cons x0 x' : Fin (d + 1) → ℚ` of `S`. -/
private theorem fmStep_lift_solution {d : ℕ} (S : List (HomIneq (d + 1))) (x' : Fin d → ℚ)
    (hx' : ∀ entry ∈ fmStep S, entry.1.Satisfies x') :
    ∃ x0 : ℚ, ∀ ineq ∈ S, ineq.Satisfies (Fin.cons x0 x') := by
  let idx := List.finRange S.length
  let pos : List (Fin S.length) := idx.filter fun i => decide (0 < (S.get i).coeff 0)
  let neg : List (Fin S.length) := idx.filter fun i => decide ((S.get i).coeff 0 < 0)
  -- Upper bounds on `x0` come from `pos`: `x0 ≤ -(tail a ⬝ x') / a 0` (strict if `strict`).
  -- Lower bounds on `x0` come from `neg`: `-(tail a ⬝ x') / a 0 ≤ x0` (strict if `strict`).
  let bound (i : Fin S.length) : ℚ := -(tailVec (S.get i).coeff ⬝ᵥ x') / (S.get i).coeff 0
  have hpair : ∀ p ∈ pos, ∀ q ∈ neg,
      ((S.get p).strict = false ∧ (S.get q).strict = false → bound q ≤ bound p) ∧
      ((S.get p).strict = true ∨ (S.get q).strict = true → bound q < bound p) := by
    intro p hp q hq
    have hap : 0 < (S.get p).coeff 0 := of_decide_eq_true (List.mem_filter.mp hp).2
    have haq : (S.get q).coeff 0 < 0 := of_decide_eq_true (List.mem_filter.mp hq).2
    have hmem : (⟨(-(S.get q).coeff 0) • tailVec (S.get p).coeff +
          (S.get p).coeff 0 • tailVec (S.get q).coeff,
          (S.get p).strict || (S.get q).strict⟩,
        ⟨[(p, -(S.get q).coeff 0), (q, (S.get p).coeff 0)]⟩) ∈ fmStep S := by
      unfold fmStep
      refine List.mem_append_right _ ?_
      rw [List.mem_flatMap]
      refine ⟨p, hp, ?_⟩
      rw [List.mem_map]
      exact ⟨q, hq, rfl⟩
    have hsat := hx' _ hmem
    unfold HomIneq.Satisfies at hsat
    have hdot : ((-(S.get q).coeff 0) • tailVec (S.get p).coeff +
        (S.get p).coeff 0 • tailVec (S.get q).coeff) ⬝ᵥ x' =
        (-(S.get q).coeff 0) * (tailVec (S.get p).coeff ⬝ᵥ x') +
        (S.get p).coeff 0 * (tailVec (S.get q).coeff ⬝ᵥ x') := by
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [hdot] at hsat
    have hprod_neg : (S.get p).coeff 0 * (S.get q).coeff 0 < 0 :=
      mul_neg_of_pos_of_neg hap haq
    have hdiff : bound p - bound q =
        - ((-(S.get q).coeff 0) * (tailVec (S.get p).coeff ⬝ᵥ x') +
           (S.get p).coeff 0 * (tailVec (S.get q).coeff ⬝ᵥ x')) /
          ((S.get p).coeff 0 * (-(S.get q).coeff 0)) := by
      unfold bound
      have hp0 : (S.get p).coeff 0 ≠ 0 := ne_of_gt hap
      have hq0 : (S.get q).coeff 0 ≠ 0 := ne_of_lt haq
      field_simp [hp0, hq0]
      ring
    have hdenom_pos : 0 < (S.get p).coeff 0 * (-(S.get q).coeff 0) :=
      mul_pos hap (neg_pos.mpr haq)
    constructor
    · rintro ⟨hsp, hsq⟩
      simp only [hsp, hsq, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hsat
      have hnn : 0 ≤ bound p - bound q := by
        rw [hdiff]
        exact div_nonneg (by linarith) (le_of_lt hdenom_pos)
      linarith
    · intro hor
      have hor' : ((S.get p).strict || (S.get q).strict) = true := by
        simp only [Bool.or_eq_true]; exact hor
      simp only [hor', ↓reduceIte] at hsat
      have hpos_diff : 0 < bound p - bound q := by
        rw [hdiff]
        exact div_pos (by linarith) hdenom_pos
      linarith
  -- Construct `x0` satisfying all upper bounds (`pos`) and lower bounds (`neg`).
  have hex : ∃ x0 : ℚ,
      (∀ p ∈ pos, if (S.get p).strict then x0 < bound p else x0 ≤ bound p) ∧
      (∀ q ∈ neg, if (S.get q).strict then bound q < x0 else bound q ≤ x0) := by
    by_cases hpos_e : pos = []
    · by_cases hneg_e : neg = []
      · exact ⟨0, by simp [hpos_e], by simp [hneg_e]⟩
      · let M := (neg.map bound).foldr max 0
        refine ⟨M + 1, by simp [hpos_e], fun q hq => ?_⟩
        have hle : bound q ≤ M := by
          have hmem : bound q ∈ neg.map bound := List.mem_map_of_mem hq
          change bound q ≤ (neg.map bound).foldr max 0
          generalize hL : neg.map bound = L
          rw [hL] at hmem
          clear hpos_e hneg_e hpair hL
          induction L with
          | nil => cases hmem
          | cons a t ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih ht) (le_max_right _ _)
        split_ifs <;> linarith
    · by_cases hneg_e : neg = []
      · let m := (pos.map bound).foldr min 0
        refine ⟨m - 1, fun p hp => ?_, by simp [hneg_e]⟩
        have hle : m ≤ bound p := by
          have hmem : bound p ∈ pos.map bound := List.mem_map_of_mem hp
          change (pos.map bound).foldr min 0 ≤ bound p
          generalize hL : pos.map bound = L
          rw [hL] at hmem
          clear hpos_e hneg_e hpair hL
          induction L with
          | nil => cases hmem
          | cons a t ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih ht)
        split_ifs <;> linarith
      · -- Both `pos` and `neg` are nonempty: find the tightest upper bound `p0` and lower bound `q0`.
        have hpos_ne : pos.toFinset.Nonempty := by
          rcases List.exists_mem_of_ne_nil pos hpos_e with ⟨p, hp⟩
          exact ⟨p, List.mem_toFinset.mpr hp⟩
        have hneg_ne : neg.toFinset.Nonempty := by
          rcases List.exists_mem_of_ne_nil neg hneg_e with ⟨q, hq⟩
          exact ⟨q, List.mem_toFinset.mpr hq⟩
        obtain ⟨p0, hp0_fs, hp0_min⟩ := Finset.exists_min_image pos.toFinset bound hpos_ne
        obtain ⟨q0, hq0_fs, hq0_max⟩ := Finset.exists_max_image neg.toFinset bound hneg_ne
        have hp0 : p0 ∈ pos := List.mem_toFinset.mp hp0_fs
        have hq0 : q0 ∈ neg := List.mem_toFinset.mp hq0_fs
        by_cases hlt : bound q0 < bound p0
        · refine ⟨(bound q0 + bound p0) / 2, fun p hp => ?_, fun q hq => ?_⟩
          · have hp_le : bound p0 ≤ bound p := hp0_min p (List.mem_toFinset.mpr hp)
            split_ifs <;> linarith
          · have hq_le : bound q ≤ bound q0 := hq0_max q (List.mem_toFinset.mpr hq)
            split_ifs <;> linarith
        · -- `bound p0 ≤ bound q0`, so in fact `bound q0 = bound p0` and NO tight bound is strict.
          have hle_qp : bound q0 ≤ bound p0 := by
            by_cases hs : (S.get p0).strict = true ∨ (S.get q0).strict = true
            · exact le_of_lt ((hpair p0 hp0 q0 hq0).2 hs)
            · push Not at hs
              have h1 : (S.get p0).strict = false := Bool.eq_false_iff.mpr hs.1
              have h2 : (S.get q0).strict = false := Bool.eq_false_iff.mpr hs.2
              exact (hpair p0 hp0 q0 hq0).1 ⟨h1, h2⟩
          have heq : bound q0 = bound p0 := le_antisymm hle_qp (not_lt.mp hlt)
          refine ⟨bound p0, fun p hp => ?_, fun q hq => ?_⟩
          · have hp_le : bound p0 ≤ bound p := hp0_min p (List.mem_toFinset.mpr hp)
            split_ifs with hsp
            · have hlt_qp : bound q0 < bound p := (hpair p hp q0 hq0).2 (Or.inl hsp)
              linarith
            · exact hp_le
          · have hq_le : bound q ≤ bound q0 := hq0_max q (List.mem_toFinset.mpr hq)
            split_ifs with hsq
            · have hlt_qp : bound q < bound p0 := (hpair p0 hp0 q hq).2 (Or.inr hsq)
              linarith
            · linarith
  rcases hex with ⟨x0, hup, hlo⟩
  refine ⟨x0, fun ineq hineq => ?_⟩
  rcases List.mem_iff_get.mp hineq with ⟨i, rfl⟩
  have htail_cons : tailVec (Fin.cons x0 x') = x' := funext fun _ => rfl
  have hdot : (S.get i).coeff ⬝ᵥ Fin.cons x0 x' =
      (S.get i).coeff 0 * x0 + tailVec (S.get i).coeff ⬝ᵥ x' := by
    rw [dotProduct_cons_split, htail_cons]
    rfl
  unfold HomIneq.Satisfies
  rw [hdot]
  rcases lt_trichotomy ((S.get i).coeff 0) 0 with ha_neg | ha_zero | ha_pos
  · have hi_neg : i ∈ neg := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ha_neg⟩
    have hb := hlo i hi_neg
    have hmul : (S.get i).coeff 0 * bound i = -(tailVec (S.get i).coeff ⬝ᵥ x') := by
      unfold bound
      exact mul_div_cancel₀ _ (ne_of_lt ha_neg)
    split_ifs at hb ⊢
    · have : (S.get i).coeff 0 * x0 < (S.get i).coeff 0 * bound i :=
        mul_lt_mul_of_neg_left hb ha_neg
      linarith
    · have : (S.get i).coeff 0 * x0 ≤ (S.get i).coeff 0 * bound i :=
        mul_le_mul_of_nonpos_left hb (le_of_lt ha_neg)
      linarith
  · have hmem : (⟨tailVec (S.get i).coeff, (S.get i).strict⟩, ⟨[(i, 1)]⟩) ∈ fmStep S := by
      unfold fmStep
      refine List.mem_append_left _ ?_
      rw [List.mem_filterMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      change (if (S.get i).coeff 0 = 0 then
        some (⟨tailVec (S.get i).coeff, (S.get i).strict⟩, ⟨[(i, 1)]⟩)
        else (none : Option (HomIneq d × FMOrigin S.length))) = _
      split_ifs
      rfl
    have hsat := hx' _ hmem
    unfold HomIneq.Satisfies at hsat
    rw [ha_zero, zero_mul, zero_add]
    exact hsat
  · have hi_pos : i ∈ pos := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ha_pos⟩
    have hb := hup i hi_pos
    have hmul : (S.get i).coeff 0 * bound i = -(tailVec (S.get i).coeff ⬝ᵥ x') := by
      unfold bound
      exact mul_div_cancel₀ _ (ne_of_gt ha_pos)
    split_ifs at hb ⊢
    · have : (S.get i).coeff 0 * x0 < (S.get i).coeff 0 * bound i :=
        mul_lt_mul_of_pos_left hb ha_pos
      linarith
    · have : (S.get i).coeff 0 * x0 ≤ (S.get i).coeff 0 * bound i :=
        mul_le_mul_of_nonneg_left hb (le_of_lt ha_pos)
      linarith

/-- **Exact Rational Fourier–Motzkin Theorem (`fourier_motzkin_unsat_iff`).** A finite list of
homogeneous linear inequalities (weak or strict) over `ℚ^d` has no solution iff it admits a
nonnegative linear combination summing to `0` with positive weight on some strict inequality. -/
theorem fourier_motzkin_unsat_iff :
    ∀ {d : ℕ} (S : List (HomIneq d)),
      (¬ ∃ x : Fin d → ℚ, ∀ ineq ∈ S, ineq.Satisfies x) ↔ HasStrictZeroComb S := by
  intro d
  induction d with
  | zero =>
    intro S
    constructor
    · intro hunsat
      by_contra hno
      apply hunsat
      refine ⟨Fin.elim0, fun ineq hineq => ?_⟩
      rcases List.mem_iff_get.mp hineq with ⟨i, rfl⟩
      unfold HomIneq.Satisfies
      split_ifs with hst
      · exfalso
        apply hno
        refine ⟨fun k => if k = i then 1 else 0, fun k => by
            dsimp only
            split_ifs <;> norm_num,
          ⟨i, hst, by simp⟩, ?_⟩
        ext j; exact j.elim0
      · simp [dotProduct]
    · exact not_sat_of_hasStrictZeroComb
  | succ d ih =>
    intro S
    constructor
    · intro hunsat
      let step := fmStep S
      let S' : List (HomIneq d) := step.map Prod.fst
      have hunsat' : ¬ ∃ x' : Fin d → ℚ, ∀ ineq ∈ S', ineq.Satisfies x' := by
        rintro ⟨x', hx'⟩
        have hstep : ∀ entry ∈ step, entry.1.Satisfies x' := fun e he =>
          hx' e.1 (List.mem_map_of_mem he)
        obtain ⟨x0, hx0⟩ := fmStep_lift_solution S x' hstep
        exact hunsat ⟨Fin.cons x0 x', hx0⟩
      obtain ⟨w', hw', ⟨k0, hst0, hw0⟩, hsum0⟩ := (ih S').mp hunsat'
      have hS'len : S'.length = step.length := List.length_map Prod.fst
      -- Pull back weights `w'` along the positive origins of `step`.
      let w : Fin S.length → ℚ := fun i =>
        ∑ k : Fin S'.length,
          w' k * (((step.get (Fin.cast hS'len k)).2.terms.filter
            (fun t => decide (t.1 = i))).map Prod.snd).sum
      have hw_nonneg : ∀ i, 0 ≤ w i := by
        intro i
        refine Finset.sum_nonneg fun k _ => mul_nonneg (hw' k) ?_
        have hspec := fmStep_origin_spec S (List.get_mem step (Fin.cast hS'len k))
        refine List.sum_nonneg fun r hr => ?_
        rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
        exact le_of_lt (hspec.1 t (List.mem_filter.mp ht).1)
      have hstrict_pos : ∃ i : Fin S.length, (S.get i).strict = true ∧ 0 < w i := by
        let k0' : Fin step.length := Fin.cast hS'len k0
        have hspec0 := fmStep_origin_spec S (List.get_mem step k0')
        have hst0' : (step.get k0').1.strict = true := by
          simpa [S', k0'] using hst0
        obtain ⟨t0, ht0_mem, ht0_strict⟩ := hspec0.2.1 hst0'
        refine ⟨t0.1, ht0_strict, ?_⟩
        have ht0_pos : 0 < t0.2 := hspec0.1 t0 ht0_mem
        have hterm_pos : 0 < w' k0 * (((step.get k0').2.terms.filter
            (fun t => decide (t.1 = t0.1))).map Prod.snd).sum := by
          refine mul_pos hw0 ?_
          have hmem_filt : t0 ∈ (step.get k0').2.terms.filter (fun t => decide (t.1 = t0.1)) :=
            List.mem_filter.mpr ⟨ht0_mem, decide_eq_true rfl⟩
          have hmem_snd : t0.2 ∈ ((step.get k0').2.terms.filter
              (fun t => decide (t.1 = t0.1))).map Prod.snd :=
            List.mem_map_of_mem hmem_filt
          have hall_nn : ∀ r ∈ ((step.get k0').2.terms.filter
              (fun t => decide (t.1 = t0.1))).map Prod.snd, 0 ≤ r := by
            intro r hr
            rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
            exact le_of_lt (hspec0.1 t (List.mem_filter.mp ht).1)
          exact lt_of_lt_of_le ht0_pos (List.single_le_sum hall_nn t0.2 hmem_snd)
        have hall_k : ∀ k : Fin S'.length, 0 ≤ w' k * (((step.get (Fin.cast hS'len k)).2.terms.filter
            (fun t => decide (t.1 = t0.1))).map Prod.snd).sum := by
          intro k
          refine mul_nonneg (hw' k) ?_
          have hspec := fmStep_origin_spec S (List.get_mem step (Fin.cast hS'len k))
          exact List.sum_nonneg fun r hr => by
            rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
            exact le_of_lt (hspec.1 t (List.mem_filter.mp ht).1)
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (fun k _ => hall_k k) (Finset.mem_univ k0))
      -- Helper: regrouping a list sum by index `i : Fin S.length`.
      have hregroup : ∀ (L : List (Fin S.length × ℚ)) (f : Fin S.length → ℚ),
          ∑ i : Fin S.length, ((L.filter (fun t => decide (t.1 = i))).map Prod.snd).sum * f i =
          (L.map fun t => t.2 * f t.1).sum := by
        intro L f
        induction L with
        | nil => simp
        | cons a tl ihL =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          have hsplit : ∑ i : Fin S.length,
              (((if decide (a.1 = i) then a :: tl.filter (fun t => decide (t.1 = i))
                else tl.filter (fun t => decide (t.1 = i))).map Prod.snd).sum * f i) =
              a.2 * f a.1 +
              ∑ i : Fin S.length, ((tl.filter (fun t => decide (t.1 = i))).map Prod.snd).sum * f i := by
            have hite : ∀ i : Fin S.length,
                (((if decide (a.1 = i) then a :: tl.filter (fun t => decide (t.1 = i))
                  else tl.filter (fun t => decide (t.1 = i))).map Prod.snd).sum * f i) =
                (if i = a.1 then a.2 * f a.1 else 0) +
                ((tl.filter (fun t => decide (t.1 = i))).map Prod.snd).sum * f i := by
              intro i
              by_cases hia : a.1 = i
              · subst hia; simp [add_mul]
              · have hne : i ≠ a.1 := Ne.symm hia
                simp [hia, hne]
            simp_rw [hite]
            rw [Finset.sum_add_distrib]
            simp
          rw [hsplit, ihL]
      have hsum_eq : (∑ i : Fin S.length, w i • (S.get i).coeff) = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hswap : ∑ i : Fin S.length, w i * (S.get i).coeff j =
            ∑ k : Fin S'.length, w' k *
              (((step.get (Fin.cast hS'len k)).2.terms.map
                fun t => t.2 * (S.get t.1).coeff j).sum) := by
          simp only [w, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, hregroup]
        rw [hswap]
        refine Fin.cases ?_ ?_ j
        · refine Finset.sum_eq_zero fun k _ => ?_
          have hspec := fmStep_origin_spec S (List.get_mem step (Fin.cast hS'len k))
          rw [hspec.2.2.1, mul_zero]
        · intro j'
          have heq_j : ∑ k : Fin S'.length, w' k *
              (((step.get (Fin.cast hS'len k)).2.terms.map
                fun t => t.2 * (S.get t.1).coeff j'.succ).sum) =
              (∑ k : Fin S'.length, w' k • (S'.get k).coeff) j' := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hspec := fmStep_origin_spec S (List.get_mem step (Fin.cast hS'len k))
            rw [hspec.2.2.2 j']
            simp [S']
          rw [heq_j, hsum0]
          rfl
      exact ⟨w, hw_nonneg, hstrict_pos, hsum_eq⟩
    · exact not_sat_of_hasStrictZeroComb

/-- **Homogeneous Farkas' Lemma over `ℚ`.** A linear inequality `c ⬝ᵥ x ≤ 0` follows from
`A *ᵥ x ≤ 0` iff `c` lies in the conic hull of the rows of `A`. -/
theorem farkas_homogeneous_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (c : Fin d → ℚ) :
    (∀ x : Fin d → ℚ, A *ᵥ x ≤ 0 → c ⬝ᵥ x ≤ 0) ↔
      ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = c := by
  constructor
  · intro himp
    let S : List (HomIneq d) :=
      ⟨-c, true⟩ :: (List.finRange m).map fun i => ⟨A i, false⟩
    have hunsat : ¬ ∃ x : Fin d → ℚ, ∀ ineq ∈ S, ineq.Satisfies x := by
      rintro ⟨x, hx⟩
      have hc : (-c) ⬝ᵥ x < 0 := by
        simpa [HomIneq.Satisfies] using hx ⟨-c, true⟩ (by simp [S])
      have hA : A *ᵥ x ≤ 0 := fun i => by
        have hmem : (⟨A i, false⟩ : HomIneq d) ∈ S := by
          simp only [S, List.mem_cons]
          exact Or.inr (List.mem_map_of_mem (List.mem_finRange i))
        simpa [HomIneq.Satisfies, Matrix.mulVec, dotProduct] using hx _ hmem
      have hcle := himp x hA
      rw [neg_dotProduct] at hc
      linarith
    obtain ⟨w, hw, ⟨i0, hst0, hw0⟩, hsum0⟩ := (fourier_motzkin_unsat_iff S).mp hunsat
    have hlen : S.length = m + 1 := by simp [S]
    -- Only index `0` in `S` is strict.
    have hi0 : i0.val = 0 := by
      rcases i0 with ⟨iv, hiv⟩
      cases iv with
      | zero => rfl
      | succ r =>
        exfalso
        have hr : r < m := by omega
        have hget : S.get ⟨r + 1, hiv⟩ = ⟨A ⟨r, hr⟩, false⟩ := by
          simp only [S, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
            List.getElem_finRange]
          rfl
        rw [hget] at hst0
        cases hst0
    let idx0 : Fin S.length := ⟨0, by omega⟩
    have hw_idx0 : 0 < w idx0 := by
      have : idx0 = i0 := Fin.ext hi0.symm
      rwa [this]
    let y : Fin m → ℚ := fun i => (w idx0)⁻¹ * w ⟨i.val + 1, by omega⟩
    refine ⟨y, fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hw_idx0)) (hw _), ?_⟩
    ext j
    have hj := congrFun hsum0 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    -- Split the sum over `Fin S.length` into `0` and `i.succ`.
    let e : Fin (m + 1) ≃ Fin S.length := finCongr hlen.symm
    have hsum_split : (∑ k : Fin S.length, w k * (S.get k).coeff j) =
        w idx0 * (-c j) + ∑ i : Fin m, w ⟨i.val + 1, by omega⟩ * A i j := by
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      have h0 : w (e 0) * (S.get (e 0)).coeff j = w idx0 * (-c j) := by
        have he0 : e 0 = idx0 := Fin.ext rfl
        rw [he0]
        simp [idx0, S]
      have htail : ∑ i : Fin m, w (e i.succ) * (S.get (e i.succ)).coeff j =
          ∑ i : Fin m, w ⟨i.val + 1, by omega⟩ * A i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hei : e i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
        rw [hei]
        have hget : (S.get ⟨i.val + 1, by omega⟩).coeff j = A i j := by
          simp [S, List.get_eq_getElem]
        rw [hget]
      rw [h0, htail]
    rw [hsum_split] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, y]
    have hmul : ∑ i : Fin m, A i j * ((w idx0)⁻¹ * w ⟨i.val + 1, by omega⟩) =
        (w idx0)⁻¹ * ∑ i : Fin m, w ⟨i.val + 1, by omega⟩ * A i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul]
    have hsum_eq : ∑ i : Fin m, w ⟨i.val + 1, by omega⟩ * A i j = w idx0 * c j := by linarith
    rw [hsum_eq, inv_mul_cancel_left₀ (ne_of_gt hw_idx0)]
  · rintro ⟨y, hy, rfl⟩ x hAx
    have htrans : (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := htrans
      _ ≤ 0 := by
          rw [dotProduct]
          exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy i) (hAx i)

/-- **Affine Farkas' Lemma over `ℚ`.** When `{x | A *ᵥ x ≤ b}` is nonempty, `c ⬝ᵥ x ≤ d` holds
on `{x | A *ᵥ x ≤ b}` iff there exists `y ≥ 0` with `Aᵀ *ᵥ y = c` and `y ⬝ᵥ b ≤ d`. -/
theorem farkas_affine_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (c : Fin d → ℚ) (d0 : ℚ) (hne : ∃ x0 : Fin d → ℚ, A *ᵥ x0 ≤ b) :
    (∀ x : Fin d → ℚ, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ d0) ↔
      ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧ Aᵀ *ᵥ y = c ∧ y ⬝ᵥ b ≤ d0 := by
  constructor
  · intro himp
    -- Homogenize to `Fin (d + 1)` with coordinate `0` = `t` and tail = `x`:
    -- Rows: `-t ≤ 0` (row `0`) and `A i ⬝ x - b i * t ≤ 0` (row `i.succ`).
    let M : Matrix (Fin (m + 1)) (Fin (d + 1)) ℚ :=
      Matrix.of fun r =>
        Fin.cases (Fin.cons (-1) 0) (fun i => Fin.cons (-b i) (A i)) r
    let c' : Fin (d + 1) → ℚ := Fin.cons (-d0) c
    have hhom : ∀ z : Fin (d + 1) → ℚ, M *ᵥ z ≤ 0 → c' ⬝ᵥ z ≤ 0 := by
      intro z hz
      have ht : 0 ≤ z 0 := by
        have h0 := hz 0
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_zero,
          Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, neg_one_mul] at h0
        linarith
      have hrows : ∀ i : Fin m, A i ⬝ᵥ tailVec z ≤ b i * z 0 := by
        intro i
        have hi := hz i.succ
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cases_succ,
          Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply] at hi
        change -b i * z 0 + A i ⬝ᵥ tailVec z ≤ 0 at hi
        linarith
      have hc' : c' ⬝ᵥ z = -d0 * z 0 + c ⬝ᵥ tailVec z := by
        simp [c', dotProduct, tailVec, Fin.sum_univ_succ]
      rw [hc']
      rcases eq_or_lt_of_le ht with ht0 | htpos
      · -- `z 0 = 0`: ray `u = tailVec z` satisfies `A *ᵥ u ≤ 0`; test `x0 + k • u`!
        rcases hne with ⟨x0, hx0⟩
        have hAu : A *ᵥ tailVec z ≤ 0 := fun i => by
          have := hrows i; rw [← ht0, mul_zero] at this; exact this
        have hcu : c ⬝ᵥ tailVec z ≤ 0 := by
          by_contra hpos
          push Not at hpos
          let k : ℚ := (d0 - c ⬝ᵥ x0 + 1) / (c ⬝ᵥ tailVec z)
          let k' : ℚ := max 0 k
          have hk'_nn : 0 ≤ k' := le_max_left _ _
          have hmem : A *ᵥ (x0 + k' • tailVec z) ≤ b := by
            intro i
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 := hx0 i
            have h2 := mul_nonpos_of_nonneg_of_nonpos hk'_nn (hAu i)
            linarith
          have hle := himp (x0 + k' • tailVec z) hmem
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
          have hk'_ge : k ≤ k' := le_max_right _ _
          have hmul : k * (c ⬝ᵥ tailVec z) ≤ k' * (c ⬝ᵥ tailVec z) :=
            mul_le_mul_of_nonneg_right hk'_ge (le_of_lt hpos)
          have hk_eq : k * (c ⬝ᵥ tailVec z) = d0 - c ⬝ᵥ x0 + 1 :=
            div_mul_cancel₀ _ (ne_of_gt hpos)
          linarith
        rw [← ht0]; linarith
      · -- `z 0 > 0`: divide by `z 0` and apply `himp` to `(z 0)⁻¹ • tailVec z`.
        have hmem : A *ᵥ ((z 0)⁻¹ • tailVec z) ≤ b := by
          intro i
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hi := hrows i
          have hinv : 0 < (z 0)⁻¹ := inv_pos.mpr htpos
          have hmul := mul_le_mul_of_nonneg_left hi (le_of_lt hinv)
          have hcancel : (z 0)⁻¹ * (b i * z 0) = b i := by
            field_simp [ne_of_gt htpos]
          rw [hcancel] at hmul
          exact hmul
        have hle := himp ((z 0)⁻¹ • tailVec z) hmem
        rw [dotProduct_smul, smul_eq_mul] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt htpos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul] at hmul
        linarith
    obtain ⟨w, hw, hMw⟩ := (farkas_homogeneous_iff M c').mp hhom
    let y : Fin m → ℚ := fun i => w i.succ
    refine ⟨y, fun i => hw i.succ, ?_, ?_⟩
    · ext j
      have hj := congrFun hMw j.succ
      simp only [M, c', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_succ, Pi.zero_apply,
        zero_mul, zero_add] at hj
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, y] using hj
    · have h0 := congrFun hMw 0
      simp only [M, c', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero] at h0
      have hw0 : 0 ≤ w 0 := hw 0
      have hdot : y ⬝ᵥ b = ∑ i : Fin m, w i.succ * b i := rfl
      have hsum : ∑ i : Fin m, (-b i) * w i.succ = -(y ⬝ᵥ b) := by
        rw [hdot, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum] at h0
      linarith
  · rintro ⟨y, hy, rfl, hyb⟩ x hAx
    have htrans : (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := htrans
      _ ≤ y ⬝ᵥ b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAx i) (hy i)
      _ ≤ d0 := hyb

/-- **Finite-Cone Double Duality over `ℚ`.** A vector `x ∈ ℚ^d` lies in `PointedCone.hull ℚ (Set.range v)`
for a finite family `v : Fin k → Fin d → ℚ` iff every linear functional `a` satisfying
`∀ i, a ⬝ᵥ v i ≤ 0` also satisfies `a ⬝ᵥ x ≤ 0`. -/
theorem mem_pointedCone_hull_range_iff_double_dual {k d : ℕ} (v : Fin k → Fin d → ℚ)
    (x : Fin d → ℚ) :
    x ∈ PointedCone.hull ℚ (Set.range v) ↔
      ∀ a : Fin d → ℚ, (∀ i : Fin k, a ⬝ᵥ v i ≤ 0) → a ⬝ᵥ x ≤ 0 := by
  let A : Matrix (Fin k) (Fin d) ℚ := Matrix.of v
  have hiff := farkas_homogeneous_iff A x
  constructor
  · intro hx a ha
    rw [PointedCone.mem_hull_set] at hx
    rcases hx with ⟨c, hsupp, hnn, rfl⟩
    rw [Finsupp.sum]
    have hdot : a ⬝ᵥ ∑ u ∈ c.support, c u • u = ∑ u ∈ c.support, c u * (a ⬝ᵥ u) := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [dotProduct_smul, smul_eq_mul]
    rw [hdot]
    refine Finset.sum_nonpos fun u hu => ?_
    rcases hsupp hu with ⟨i, rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos (hnn _) (ha i)
  · intro hdual
    have hA : ∀ a : Fin d → ℚ, A *ᵥ a ≤ 0 → x ⬝ᵥ a ≤ 0 := by
      intro a ha
      rw [dotProduct_comm]
      exact hdual a fun i => by
        rw [dotProduct_comm]
        exact ha i
    obtain ⟨y, hy, hAy⟩ := hiff.mp hA
    have hx_eq : x = ∑ i : Fin k, y i • v i := by
      ext j
      rw [← hAy]
      simp [A, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact PointedCone.smul_mem _ (hy i) (PointedCone.subset_hull ⟨i, rfl⟩)

end FourierMotzkin

/-! ## Section 3: Constructive Minkowski–Weyl Decomposition & Integral Cramer Bounds -/

section MinkowskiWeyl

/-- Cast an integer matrix to a rational matrix entrywise. -/
def intMatrixToRat {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) : Matrix (Fin m) (Fin d) ℚ :=
  M.map (Int.cast : ℤ → ℚ)

/-- Cast an integer vector to a rational vector entrywise. -/
def intVecToRat {d : ℕ} (z : Fin d → ℤ) : Fin d → ℚ :=
  fun j => (z j : ℚ)

/-- Any integer vector cast to `ℚ^d` lies in `integerPoints d`. -/
theorem intVecToRat_mem_integerPoints {d : ℕ} (z : Fin d → ℤ) :
    intVecToRat z ∈ integerPoints d :=
  ⟨z, rfl⟩

/-- Entrywise integer-to-rational cast commutes with `Matrix.det`. -/
theorem det_intMatrixToRat {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    (intMatrixToRat M).det = (M.det : ℚ) := by
  exact ((Int.castRingHom ℚ).map_det M).symm

/-- Given an `r × (r + 1)` integer matrix `B` whose first `r` columns (indexed via an injection
`cols : Fin r ↪ Fin d` plus one extra column `j0 ∉ range cols`) form a nonsingular `r × r` block,
construct the canonical integral Cramer kernel vector `cramerKerVec B cols j0 ∈ ℤ^d`:
- at `j0`: `det(B_cols)`,
- at `cols k`: `-(adjugate B_cols *ᵥ col j0) k`,
- elsewhere: `0`.
Every entry is `0` or `±` an `r × r` minor of `B`. -/
def cramerKerVec {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (cols : Fin r ↪ Fin d) (j0 : Fin d) : Fin d → ℤ :=
  let B0 : Matrix (Fin r) (Fin r) ℤ := B.submatrix id cols
  let rhs : Fin r → ℤ := fun i => B i j0
  fun j =>
    if j = j0 then B0.det
    else
      match (List.finRange r).find? fun k => decide (cols k = j) with
      | some k => -(B0.adjugate *ᵥ rhs) k
      | none => 0

/-- Helper: `find?` over `List.finRange r` finds the unique preimage of `cols k`. -/
private theorem find_finRange_cols {r d : ℕ} (cols : Fin r ↪ Fin d) (k : Fin r) :
    (List.finRange r).find? (fun k' => decide (cols k' = cols k)) = some k := by
  have hmem : k ∈ List.finRange r := List.mem_finRange k
  cases h : (List.finRange r).find? (fun k' => decide (cols k' = cols k)) with
  | none =>
    have := List.find?_eq_none.mp h k hmem
    simp at this
  | some k' =>
    have hpred := List.find?_some h
    have heq : cols k' = cols k := of_decide_eq_true hpred
    exact congrArg some (cols.injective heq)

/-- Helper: `find?` returns `none` when `j` is not in the range of `cols`. -/
private theorem find_finRange_none {r d : ℕ} (cols : Fin r ↪ Fin d) {j : Fin d}
    (hj : ∀ k : Fin r, cols k ≠ j) :
    (List.finRange r).find? (fun k' => decide (cols k' = j)) = none := by
  refine List.find?_eq_none.mpr fun k _ => ?_
  simp [hj k]

/-- Value of `cramerKerVec` at `j0` is `det(B_cols)`. -/
theorem cramerKerVec_at_free {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (cols : Fin r ↪ Fin d) (j0 : Fin d) :
    cramerKerVec B cols j0 j0 = (B.submatrix id cols).det := by
  simp [cramerKerVec]

/-- Value of `cramerKerVec` at a pivot column `cols k` (when `j0 ∉ range cols`). -/
theorem cramerKerVec_at_pivot {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (cols : Fin r ↪ Fin d) {j0 : Fin d} (hj0 : ∀ k, cols k ≠ j0) (k : Fin r) :
    cramerKerVec B cols j0 (cols k) =
      -((B.submatrix id cols).adjugate *ᵥ (fun i => B i j0)) k := by
  unfold cramerKerVec
  have hne : cols k ≠ j0 := hj0 k
  simp only [hne, ↓reduceIte, find_finRange_cols cols k]

/-- Value of `cramerKerVec` at any coordinate outside `{j0} ∪ range cols` is `0`. -/
theorem cramerKerVec_at_other {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (cols : Fin r ↪ Fin d) {j0 j : Fin d} (h1 : j ≠ j0) (h2 : ∀ k, cols k ≠ j) :
    cramerKerVec B cols j0 j = 0 := by
  unfold cramerKerVec
  simp only [h1, ↓reduceIte, find_finRange_none cols h2]

/-- `cramerKerVec B cols j0` lies in the kernel of `B` (`B *ᵥ cramerKerVec B cols j0 = 0`). -/
theorem mulVec_cramerKerVec {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (cols : Fin r ↪ Fin d) {j0 : Fin d} (hj0 : ∀ k, cols k ≠ j0) :
    B *ᵥ cramerKerVec B cols j0 = 0 := by
  let B0 : Matrix (Fin r) (Fin r) ℤ := B.submatrix id cols
  let rhs : Fin r → ℤ := fun i => B i j0
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  let S : Finset (Fin d) := insert j0 (Finset.univ.image cols)
  have hzero_out : ∀ j ∈ Finset.univ \ S, B i j * cramerKerVec B cols j0 j = 0 := by
    intro j hj
    have hnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have h1 : j ≠ j0 := fun h => hnot (h ▸ Finset.mem_insert_self j0 _)
    have h2 : ∀ k, cols k ≠ j := fun k hk =>
      hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩))
    rw [cramerKerVec_at_other B cols h1 h2, mul_zero]
  have hsum_S : ∑ j : Fin d, B i j * cramerKerVec B cols j0 j =
      ∑ j ∈ S, B i j * cramerKerVec B cols j0 j := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hjnot
    have hj : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjnot⟩
    exact hzero_out j hj
  rw [hsum_S]
  have hj0_not_img : j0 ∉ Finset.univ.image cols := by
    intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    exact hj0 k hk
  rw [Finset.sum_insert hj0_not_img, Finset.sum_image (fun _ _ _ _ h => cols.injective h)]
  rw [cramerKerVec_at_free]
  have hterms : ∑ k : Fin r, B i (cols k) * cramerKerVec B cols j0 (cols k) =
      -((B0 * B0.adjugate) *ᵥ rhs) i := by
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, B0, rhs, Matrix.submatrix_apply, id_eq,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cramerKerVec_at_pivot B cols hj0 k]
    change B i (cols k) * -((B.submatrix id cols).adjugate *ᵥ fun i => B i j0) k =
      -(B i (cols k) * ∑ j, (B.submatrix id cols).adjugate k j * B j j0)
    simp only [Matrix.mulVec, dotProduct]
    ring
  rw [hterms, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul]
  change B i j0 * B0.det + -(B0.det * B i j0) = 0
  ring

/-- Every entry of `cramerKerVec B cols j0` has `natAbs` bounded by `L ^ r` whenever every row
of `B` has `ℓ₁` norm at most `L`. -/
theorem cramerKerVec_natAbs_le_pow {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℤ)
    (cols : Fin r ↪ Fin d) {j0 : Fin d} (hj0 : ∀ k, cols k ≠ j0) (L : ℕ)
    (hL : ∀ i : Fin r, ∑ j : Fin d, (B i j).natAbs ≤ L) (j : Fin d) :
    (cramerKerVec B cols j0 j).natAbs ≤ L ^ r := by
  let B0 : Matrix (Fin r) (Fin r) ℤ := B.submatrix id cols
  let rhs : Fin r → ℤ := fun i => B i j0
  have hrow_sub : ∀ (M : Matrix (Fin r) (Fin r) ℤ) (colMap : Fin r → Fin d)
      (hinj : Function.Injective colMap) (hM : ∀ i k, M i k = B i (colMap k)),
      M.det.natAbs ≤ L ^ r := by
    intro M colMap hinj hM
    refine det_natAbs_le_pow_of_row_l1_le M L fun i => ?_
    have hsum : ∑ k : Fin r, (M i k).natAbs =
        ∑ c ∈ Finset.univ.image colMap, (B i c).natAbs := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_congr rfl fun k _ => by rw [hM i k]
    rw [hsum]
    exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (hL i)
  by_cases hj_free : j = j0
  · subst hj_free
    rw [cramerKerVec_at_free]
    exact hrow_sub B0 cols cols.injective fun _ _ => rfl
  · by_cases hj_piv : ∃ k : Fin r, cols k = j
    · rcases hj_piv with ⟨k, rfl⟩
      rw [cramerKerVec_at_pivot B cols hj0 k, Int.natAbs_neg]
      -- By Cramer's rule, `(B0.adjugate *ᵥ rhs) k = (B0.updateCol k rhs).det`.
      have hcramer : (B0.adjugate *ᵥ rhs) k = (B0.updateCol k rhs).det := by
        simpa [Matrix.cramer_apply] using (Matrix.cramer_eq_adjugate_mulVec B0 rhs).symm |>
          fun h => congrFun h k
      rw [hcramer]
      let colMap : Fin r → Fin d := fun c => if c = k then j0 else cols c
      have hinj : Function.Injective colMap := by
        intro a b hab
        simp only [colMap] at hab
        by_cases ha : a = k <;> by_cases hb : b = k
        · exact ha.trans hb.symm
        · simp only [ha, hb, ↓reduceIte] at hab
          exact absurd hab.symm (hj0 b)
        · simp only [ha, hb, ↓reduceIte] at hab
          exact absurd hab (hj0 a)
        · simp only [ha, hb, ↓reduceIte] at hab
          exact cols.injective hab
      refine hrow_sub (B0.updateCol k rhs) colMap hinj fun i c => ?_
      simp only [colMap, Matrix.updateCol_apply, B0, rhs, Matrix.submatrix_apply, id_eq]
      split_ifs <;> rfl
    · push Not at hj_piv
      rw [cramerKerVec_at_other B cols hj_free hj_piv, Int.natAbs_zero]
      exact Nat.zero_le _

/-- Linear-algebra extraction lemma: for any matrix `A : Matrix (Fin m) (Fin d) ℚ` of rank
`r = Module.finrank ℚ (LinearMap.range A.mulVecLin)`, there exist `r` rows `rows : Fin r ↪ Fin m`
and `r` columns `cols : Fin r ↪ Fin d` such that the `r × r` submatrix `A.submatrix rows cols`
is nonsingular (`det ≠ 0`) and every vector in the kernel of `A.submatrix rows id` lies in the
kernel of `A`. -/
theorem exists_nonsingular_rank_submatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    ∃ (r : ℕ) (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin d),
      r ≤ d ∧
      (A.submatrix rows cols).det ≠ 0 ∧
      (∀ z : Fin d → ℚ, (A.submatrix rows id) *ᵥ z = 0 → A *ᵥ z = 0) ∧
      Module.finrank ℚ (LinearMap.ker A.mulVecLin) + r = d := by
  classical
  -- Work with the row space `R = span ℚ (Set.range A) ≤ (Fin d → ℚ)`.
  let R : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (Set.range A)
  let r : ℕ := Module.finrank ℚ R
  have hr_le : r ≤ d := by
    calc r = Module.finrank ℚ R := rfl
      _ ≤ Module.finrank ℚ (Fin d → ℚ) := Submodule.finrank_le R
      _ = d := by simp
  have hbasis_rows : ∃ rows : Fin r ↪ Fin m,
      LinearIndependent ℚ (fun k : Fin r => A (rows k)) ∧
      Submodule.span ℚ (Set.range (fun k : Fin r => A (rows k))) = R := by
    have hcard : ∃ s : Finset (Fin m),
        LinearIndependent ℚ (fun i : s => A i) ∧
        Submodule.span ℚ (Set.range (fun i : s => A i)) = R := by
      obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range A)
      have hb_fin : b.Finite := Set.Finite.subset (Set.finite_range A) hb_sub
      have hchoose : ∀ v : b, ∃ i : Fin m, A i = v.1 := fun v => hb_sub v.2
      choose f hf using hchoose
      let s : Finset (Fin m) :=
        hb_fin.toFinset.attach.image (fun x => f ⟨x.1, hb_fin.mem_toFinset.mp x.2⟩)
      have hs_eq : Set.range (fun i : s => A i) = b := by
        ext v
        constructor
        · rintro ⟨⟨i, hi⟩, rfl⟩
          rcases Finset.mem_image.mp hi with ⟨⟨u, hu⟩, _, rfl⟩
          dsimp only
          rw [hf]
          exact hb_fin.mem_toFinset.mp hu
        · intro hv
          have hu : v ∈ hb_fin.toFinset := hb_fin.mem_toFinset.mpr hv
          have himg : f ⟨v, hv⟩ ∈ s :=
            Finset.mem_image.mpr ⟨⟨v, hu⟩, Finset.mem_attach _ _, rfl⟩
          exact ⟨⟨f ⟨v, hv⟩, himg⟩, hf ⟨v, hv⟩⟩
      have hli_s : LinearIndependent ℚ (fun i : s => A i) := by
        have hinj_s : Function.Injective (fun i : s => A i) := by
          intro ⟨i1, hi1⟩ ⟨i2, hi2⟩ heq
          rcases Finset.mem_image.mp hi1 with ⟨⟨u1, hu1⟩, _, rfl⟩
          rcases Finset.mem_image.mp hi2 with ⟨⟨u2, hu2⟩, _, rfl⟩
          dsimp only at heq
          rw [hf, hf] at heq
          subst heq
          rfl
        have hcomp : (fun i : s => A i) =
            (Subtype.val : b → Fin d → ℚ) ∘
              (fun i : s => ⟨A i, hs_eq ▸ ⟨i, rfl⟩⟩) := rfl
        rw [hcomp]
        refine hb_li.comp _ fun a b hab => hinj_s (congrArg Subtype.val hab)
      exact ⟨s, hli_s, by rw [hs_eq, hb_span]⟩
    rcases hcard with ⟨s, hs_li, hs_span⟩
    have hcard_eq : s.card = r := by
      have hb : Module.Basis s ℚ R :=
        (Module.Basis.span hs_li).map (LinearEquiv.ofEq _ _ hs_span)
      have hfin := Module.finrank_eq_card_basis hb
      rw [Fintype.card_coe] at hfin
      exact hfin.symm
    let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard_eq])).symm
    refine ⟨⟨fun k => (e k).1, fun a b hab => e.injective (Subtype.ext hab)⟩, ?_, ?_⟩
    · exact hs_li.comp e e.injective
    · rw [← hs_span]
      congr 1
      ext v
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨e k, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨e.symm i, ?_⟩
        change A (e (e.symm i)).1 = A i.1
        rw [Equiv.apply_symm_apply]
  rcases hbasis_rows with ⟨rows, hrows_li, hrows_span⟩
  -- Next, the `r × d` matrix `B = A.submatrix rows id` has `r` linearly independent rows,
  -- so its column space has dimension `r`, giving `r` linearly independent columns `cols`.
  let B : Matrix (Fin r) (Fin d) ℚ := A.submatrix rows id
  have hB_ker : ∀ z : Fin d → ℚ, B *ᵥ z = 0 → A *ᵥ z = 0 := by
    intro z hz
    ext i
    have hi_mem : A i ∈ Submodule.span ℚ (Set.range (fun k : Fin r => A (rows k))) := by
      rw [hrows_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hi_mem
    rcases hi_mem with ⟨c, hc⟩
    change A i ⬝ᵥ z = 0
    have hcsum : c.sum (fun k a => a • A (rows k)) = ∑ k : Fin r, c k • A (rows k) :=
      Finsupp.sum_fintype c _ (fun _ => zero_smul _ _)
    rw [← hc, hcsum, sum_dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    have hzk : A (rows k) ⬝ᵥ z = 0 := congrFun hz k
    rw [hzk, mul_zero]
  -- Extract `r` linearly independent columns of `B` (so `B.submatrix id cols` is nonsingular).
  have hB_surj : Function.Surjective B.mulVecLin := by
    -- `B` has linearly independent rows, so `Bᵀ.mulVecLin` is injective, hence `B.mulVecLin` is surjective.
    have hinjT : Function.Injective Bᵀ.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      have hlin : ∑ k : Fin r, w k • A (rows k) = 0 := by
        ext j
        have hj := congrFun hw j
        simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm] using hj
      exact funext fun k => Fintype.linearIndependent_iff.mp hrows_li w hlin k
    -- By rank-nullity on `Bᵀ`, `finrank (range Bᵀ) = r`; since `B.rank = Bᵀ.rank`, `finrank (range B) = r`.
    have hrank_B : Module.finrank ℚ (LinearMap.range B.mulVecLin) = r := by
      have h1 : B.rank = Bᵀ.rank := (Matrix.rank_transpose B).symm
      have h2 : Bᵀ.rank = r := by
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hinjT, Module.finrank_fin_fun]
      simpa [Matrix.rank] using h1.trans h2
    have htop : LinearMap.range B.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank_B, Module.finrank_fin_fun])
    exact LinearMap.range_eq_top.mp htop
  -- Columns of `B` span `Fin r → ℚ`, so a subset of `r` columns forms a basis!
  have hspan_cols : Submodule.span ℚ (Set.range (fun j : Fin d => Bᵀ j)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rcases hB_surj y with ⟨z, rfl⟩
    have hcomb : B *ᵥ z = ∑ j : Fin d, z j • Bᵀ j := by
      ext k
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change B *ᵥ z ∈ _
    rw [hcomb]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hbasis_cols : ∃ cols : Fin r ↪ Fin d,
      LinearIndependent ℚ (fun k : Fin r => Bᵀ (cols k)) := by
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
      exists_linearIndependent ℚ (Set.range (fun j : Fin d => Bᵀ j))
    have hb_fin : b.Finite := Set.Finite.subset (Set.finite_range _) hb_sub
    have hchoose : ∀ v : b, ∃ j : Fin d, Bᵀ j = v.1 := fun v => hb_sub v.2
    choose f hf using hchoose
    let s : Finset (Fin d) := hb_fin.toFinset.attach.image
      (fun x => f ⟨x.1, hb_fin.mem_toFinset.mp x.2⟩)
    have hs_eq : Set.range (fun j : s => Bᵀ j) = b := by
      ext v
      constructor
      · rintro ⟨⟨j, hj⟩, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨⟨u, hu⟩, _, rfl⟩
        dsimp only
        rw [hf]
        exact hb_fin.mem_toFinset.mp hu
      · intro hv
        have hu : v ∈ hb_fin.toFinset := hb_fin.mem_toFinset.mpr hv
        have himg : f ⟨v, hv⟩ ∈ s :=
          Finset.mem_image.mpr ⟨⟨v, hu⟩, Finset.mem_attach _ _, rfl⟩
        exact ⟨⟨f ⟨v, hv⟩, himg⟩, hf ⟨v, hv⟩⟩
    have hli_s : LinearIndependent ℚ (fun j : s => Bᵀ j) := by
      have hinj_s : Function.Injective (fun j : s => Bᵀ j) := by
        intro ⟨j1, hj1⟩ ⟨j2, hj2⟩ heq
        rcases Finset.mem_image.mp hj1 with ⟨⟨u1, hu1⟩, _, rfl⟩
        rcases Finset.mem_image.mp hj2 with ⟨⟨u2, hu2⟩, _, rfl⟩
        dsimp only at heq
        rw [hf, hf] at heq
        subst heq
        rfl
      have hcomp : (fun j : s => Bᵀ j) =
          (Subtype.val : b → Fin r → ℚ) ∘ (fun j : s => ⟨Bᵀ j, hs_eq ▸ ⟨j, rfl⟩⟩) := rfl
      rw [hcomp]
      exact hb_li.comp _ fun a b hab => hinj_s (congrArg Subtype.val hab)
    have hspan_s : Submodule.span ℚ (Set.range (fun j : s => Bᵀ j)) = ⊤ := by
      rw [hs_eq, hb_span, hspan_cols]
    have hcard_eq : s.card = r := by
      have hb_basis : Module.Basis s ℚ (Fin r → ℚ) :=
        Module.Basis.mk hli_s (by rw [hspan_s])
      simpa using (Module.finrank_eq_card_basis hb_basis).symm
    let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard_eq])).symm
    exact ⟨⟨fun k => (e k).1, fun a b hab => e.injective (Subtype.ext hab)⟩,
      hli_s.comp e e.injective⟩
  rcases hbasis_cols with ⟨cols, hcols_li⟩
  have hdet_ne : (A.submatrix rows cols).det ≠ 0 := by
    have hli_cols : LinearIndependent ℚ (fun k : Fin r => (A.submatrix rows cols)ᵀ k) := hcols_li
    have hunit := (Matrix.linearIndependent_rows_iff_isUnit (A := (A.submatrix rows cols)ᵀ)).mp hli_cols
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero] at hunit
    exact hunit
  have hker_eq : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact ⟨fun h => funext fun k => congrFun h (rows k), hB_ker z⟩
  have hnullity : Module.finrank ℚ (LinearMap.ker A.mulVecLin) + r = d := by
    rw [hker_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hrange_eq : Module.finrank ℚ (LinearMap.range B.mulVecLin) = r := by
      rw [LinearMap.range_eq_top.mpr hB_surj, finrank_top, Module.finrank_fin_fun]
    have hdom : Module.finrank ℚ (Fin d → ℚ) = d := Module.finrank_fin_fun ℚ
    omega
  exact ⟨r, rows, cols, hr_le, hdet_ne, hB_ker, hnullity⟩

/-- Every vector in `ker (intMatrixToRat M)` is a `ℚ`-linear combination of the integral Cramer
kernel vectors `cramerKerVec (M.submatrix rows id) cols j0` over free columns `j0 ∉ range cols`. -/
theorem ker_eq_span_cramerKerVec {m d r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
    (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin d)
    (hdet : ((intMatrixToRat M).submatrix rows cols).det ≠ 0) :
    let B : Matrix (Fin r) (Fin d) ℤ := M.submatrix rows id
    let freeCols := Finset.univ.filter fun j : Fin d => ∀ k : Fin r, cols k ≠ j
    ∀ z : Fin d → ℚ, (intMatrixToRat M) *ᵥ z = 0 →
      z = ∑ j0 ∈ freeCols, ((z j0) / (((B.submatrix id cols).det : ℤ) : ℚ)) •
            intVecToRat (cramerKerVec B cols j0) := by
  intro B freeCols z hz
  have hBdet_ne : (((B.submatrix id cols).det : ℤ) : ℚ) ≠ 0 := by
    have heq : (intMatrixToRat (B.submatrix id cols)).det = (((B.submatrix id cols).det : ℤ) : ℚ) :=
      det_intMatrixToRat (B.submatrix id cols)
    rw [← heq]
    exact hdet
  let w : Fin d → ℚ :=
    z - ∑ j0 ∈ freeCols, ((z j0) / (((B.submatrix id cols).det : ℤ) : ℚ)) •
          intVecToRat (cramerKerVec B cols j0)
  have hw_free : ∀ j0 ∈ freeCols, w j0 = 0 := by
    intro j0 hj0
    simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j1 ∈ freeCols, (z j1 / ((B.submatrix id cols).det : ℚ)) *
        intVecToRat (cramerKerVec B cols j1) j0 = z j0 := by
      rw [Finset.sum_eq_single j0]
      · simp only [intVecToRat, cramerKerVec_at_free]
        exact div_mul_cancel₀ _ hBdet_ne
      · intro j1 hj1 hne
        have hj0_not_piv : ∀ k, cols k ≠ j0 := (Finset.mem_filter.mp hj0).2
        simp only [intVecToRat, cramerKerVec_at_other B cols (Ne.symm hne) hj0_not_piv,
          Int.cast_zero, mul_zero]
      · intro hnot; exact absurd hj0 hnot
    linarith
  have hw_kerB : (intMatrixToRat B) *ᵥ w = 0 := by
    have hMz : (intMatrixToRat B) *ᵥ z = 0 := funext fun k => congrFun hz (rows k)
    have hsum_ker : (intMatrixToRat B) *ᵥ
        (∑ j0 ∈ freeCols, ((z j0) / (((B.submatrix id cols).det : ℤ) : ℚ)) •
          intVecToRat (cramerKerVec B cols j0)) = 0 := by
      change (intMatrixToRat B).mulVecLin _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j0 hj0 => ?_
      rw [LinearMap.map_smul]
      have hmul_int : B *ᵥ cramerKerVec B cols j0 = 0 :=
        mulVec_cramerKerVec B cols (Finset.mem_filter.mp hj0).2
      have hmul_rat : (intMatrixToRat B) *ᵥ intVecToRat (cramerKerVec B cols j0) = 0 := by
        ext i
        have hi := congrFun hmul_int i
        have hcast : (((B *ᵥ cramerKerVec B cols j0) i : ℤ) : ℚ) = 0 := by rw [hi]; simp
        simpa [intMatrixToRat, intVecToRat, Matrix.mulVec, dotProduct] using hcast
      change _ • ((intMatrixToRat B) *ᵥ intVecToRat (cramerKerVec B cols j0)) = 0
      rw [hmul_rat, smul_zero]
    rw [Matrix.mulVec_sub, hMz, hsum_ker, sub_self]
  -- Since `w` vanishes on all free columns and `(intMatrixToRat B) *ᵥ w = 0` with invertible
  -- `B.submatrix id cols`, `w = 0` everywhere!
  have hw_piv : (intMatrixToRat (B.submatrix id cols)) *ᵥ (fun k : Fin r => w (cols k)) = 0 := by
    ext i
    have hi := congrFun hw_kerB i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    let imgCols := Finset.univ.image cols
    have hsplit : ∑ j : Fin d, intMatrixToRat B i j * w j =
        ∑ j ∈ imgCols, intMatrixToRat B i j * w j := by
      rw [← Finset.sum_subset (Finset.subset_univ imgCols)]
      intro j _ hjnot
      have hjfree : j ∈ freeCols := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun k hk => ?_⟩
        exact hjnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      rw [hw_free j hjfree, mul_zero]
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h => cols.injective h)] at hi
    simpa [intMatrixToRat, Matrix.submatrix_apply] using hi
  have hw_piv0 : (fun k : Fin r => w (cols k)) = 0 := by
    have hsub_eq : intMatrixToRat (B.submatrix id cols) = (intMatrixToRat M).submatrix rows cols := by
      ext i j; rfl
    have hunit : IsUnit (intMatrixToRat (B.submatrix id cols)).det :=
      isUnit_iff_ne_zero.mpr (by rw [hsub_eq]; exact hdet)
    have hmul := congrArg (fun u => (intMatrixToRat (B.submatrix id cols))⁻¹ *ᵥ u) hw_piv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  have hw0 : w = 0 := by
    ext j
    by_cases h : ∃ k : Fin r, cols k = j
    · rcases h with ⟨k, rfl⟩
      exact congrFun hw_piv0 k
    · push Not at h
      exact hw_free j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  exact sub_eq_zero.mp hw0

/-- **Bounded-Cramer Integral Generators of an H-Cone (`hcone_eq_pointedCone_hull_cramer`).**
Let `M : Matrix (Fin m) (Fin d) ℤ` have every row of `ℓ₁` norm at most `L` (`1 ≤ L`). Then the
rational polyhedral cone `{z : Fin d → ℚ | intMatrixToRat M *ᵥ z ≤ 0}` is generated as a
`PointedCone ℚ` by finitely many integer vectors `y : Fin l → Fin d → ℤ` satisfying:
- `(intMatrixToRat M) *ᵥ intVecToRat (y j) ≤ 0`, and
- every coordinate satisfies `(y j c).natAbs ≤ L ^ (d - 1)`. -/
theorem hcone_eq_pointedCone_hull_cramer {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (L : ℕ)
    (hL1 : 1 ≤ L) (hL : ∀ i : Fin m, ∑ j : Fin d, (M i j).natAbs ≤ L) :
    ∃ (l : ℕ) (y : Fin l → Fin d → ℤ),
      {z : Fin d → ℚ | intMatrixToRat M *ᵥ z ≤ 0} =
        (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin d → ℚ)) ∧
      (∀ j : Fin l, ∀ c : Fin d, (y j c).natAbs ≤ L ^ (d - 1)) := by
  classical
  let A : Matrix (Fin m) (Fin d) ℚ := intMatrixToRat M
  -- Pool of all bounded integer vectors `v ∈ ℤ^d` in the cone with `|v c| ≤ L ^ (d - 1)`.
  let Bnd : ℕ := L ^ (d - 1)
  let Vset : Set (Fin d → ℤ) :=
    {v : Fin d → ℤ | A *ᵥ intVecToRat v ≤ 0 ∧ ∀ c : Fin d, (v c).natAbs ≤ Bnd}
  have hVfin : Vset.Finite := by
    have hsub : Vset ⊆ Set.pi Set.univ fun _ : Fin d => Set.Icc (-(Bnd : ℤ)) (Bnd : ℤ) := by
      intro v hv c _
      have hc := hv.2 c
      constructor <;> omega
    exact Set.Finite.subset (Set.Finite.pi fun _ => Set.finite_Icc _ _) hsub
  let C : PointedCone ℚ (Fin d → ℚ) := PointedCone.hull ℚ (intVecToRat '' Vset)
  -- It suffices to show `{z | A *ᵥ z ≤ 0} = C`!
  suffices hEq : {z : Fin d → ℚ | A *ᵥ z ≤ 0} = (C : Set (Fin d → ℚ)) by
    let Vfin : Finset (Fin d → ℤ) := hVfin.toFinset
    let e : Fin Vfin.card ≃ Vfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Vfin)).symm
    refine ⟨Vfin.card, fun j => (e j).1, ?_, fun j c => ?_⟩
    · have hrange : Set.range (fun j => intVecToRat (e j).1) = intVecToRat '' Vset := by
        ext u
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨(e j).1, hVfin.mem_toFinset.mp (e j).2, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          let v' : Vfin := ⟨v, hVfin.mem_toFinset.mpr hv⟩
          exact ⟨e.symm v', by simp [v']⟩
      rw [hEq, hrange]
    · exact (hVfin.mem_toFinset.mp (e j).2).2 c
  apply Set.Subset.antisymm
  · -- Hard direction: every `z` with `A *ᵥ z ≤ 0` belongs to `C = cone(Vset)`.
    -- First decompose `z` modulo the lineality space `ker A`!
    obtain ⟨r, rows, cols, hr_le, hdet_ne, hker_sub, _⟩ := exists_nonsingular_rank_submatrix A
    let BM : Matrix (Fin r) (Fin d) ℤ := M.submatrix rows id
    let freeCols := Finset.univ.filter fun j : Fin d => ∀ k : Fin r, cols k ≠ j
    -- Every lineality basis vector `± cramerKerVec BM cols j0` lies in `Vset` (so `ker A ⊆ C`).
    have hker_sub_C : ∀ u : Fin d → ℚ, A *ᵥ u = 0 → u ∈ C := by
      intro u hu
      have hfree_exists : ∀ j0 ∈ freeCols, r ≤ d - 1 := by
        intro j0 hj0
        -- Since `cols : Fin r ↪ Fin d` misses `j0`, `r < d`.
        have hlt : r < d := by
          have hcard_img : (Finset.univ.image cols).card = r := by
            rw [Finset.card_image_of_injective _ cols.injective, Finset.card_fin]
          have hsub : Finset.univ.image cols ⊂ Finset.univ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩
            have : j0 ∈ Finset.univ.image cols := h.symm ▸ Finset.mem_univ j0
            rcases Finset.mem_image.mp this with ⟨k, _, hk⟩
            exact (Finset.mem_filter.mp hj0).2 k hk
          have := Finset.card_lt_card hsub
          simp only [Finset.card_fin] at this
          omega
        omega
      have hu_eq := ker_eq_span_cramerKerVec M rows cols hdet_ne u hu
      rw [hu_eq]
      refine Submodule.sum_mem C fun j0 hj0 => ?_
      let v0 : Fin d → ℤ := cramerKerVec BM cols j0
      have hv0_ker : A *ᵥ intVecToRat v0 = 0 := by
        refine hker_sub (intVecToRat v0) ?_
        have hB0 : BM *ᵥ v0 = 0 := mulVec_cramerKerVec BM cols (Finset.mem_filter.mp hj0).2
        ext k
        have hk := congrFun hB0 k
        have hcast : (((BM *ᵥ v0) k : ℤ) : ℚ) = 0 := by rw [hk]; simp
        simpa [A, BM, intMatrixToRat, intVecToRat, Matrix.mulVec, dotProduct] using hcast
      have hv0_bnd : ∀ c : Fin d, (v0 c).natAbs ≤ Bnd := by
        intro c
        have hpow : (v0 c).natAbs ≤ L ^ r :=
          cramerKerVec_natAbs_le_pow BM cols (Finset.mem_filter.mp hj0).2 L
            (fun k => hL (rows k)) c
        exact le_trans hpow (Nat.pow_le_pow_right hL1 (hfree_exists j0 hj0))
      have hv0_mem : intVecToRat v0 ∈ C :=
        PointedCone.subset_hull ⟨v0, ⟨by rw [hv0_ker], hv0_bnd⟩, rfl⟩
      have hneg_mem : -intVecToRat v0 ∈ C := by
        have heq : -intVecToRat v0 = intVecToRat (-v0) := by
          ext c; simp [intVecToRat]
        rw [heq]
        refine PointedCone.subset_hull ⟨-v0, ⟨?_, fun c => by simpa using hv0_bnd c⟩, rfl⟩
        rw [← heq, Matrix.mulVec_neg, hv0_ker, neg_zero]
      let α : ℚ := u j0 / (((BM.submatrix id cols).det : ℤ) : ℚ)
      by_cases hα : 0 ≤ α
      · exact PointedCone.smul_mem C hα hv0_mem
      · have hneg : α • intVecToRat v0 = (-α) • (-intVecToRat v0) := by
          rw [smul_neg, neg_smul, neg_neg]
        rw [hneg]
        exact PointedCone.smul_mem C (by linarith) hneg_mem
    -- Now prove by strong induction on `dim_ker_active(z)` that every `z` with `A *ᵥ z ≤ 0`
    -- lies in `C`! Specifically, let `active(z) = {i | (A *ᵥ z) i = 0}`, and induct on
    -- `k = finrank (ker (A_active(z))) - finrank (ker A)`.
    let activeKer (z : Fin d → ℚ) : Submodule ℚ (Fin d → ℚ) :=
      { carrier := {w | ∀ i : Fin m, (A *ᵥ z) i = 0 → (A *ᵥ w) i = 0}
        add_mem' := fun {a b} ha hb i hi => by
          rw [Matrix.mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
        zero_mem' := fun i _ => by simp
        smul_mem' := fun c {a} ha i hi => by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha i hi, mul_zero] }
    let linSpace : Submodule ℚ (Fin d → ℚ) := LinearMap.ker A.mulVecLin
    let linDim : ℕ := Module.finrank ℚ linSpace
    have hmain : ∀ (k : ℕ) (z : Fin d → ℚ), A *ᵥ z ≤ 0 →
        Module.finrank ℚ (activeKer z) ≤ linDim + k → z ∈ C := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro z hz hdim
        let Kz : Submodule ℚ (Fin d → ℚ) := activeKer z
        have hlin_le : linSpace ≤ Kz := fun w hw i _ => congrFun hw i
        have hz_mem_Kz : z ∈ Kz := fun _ hi => hi
        -- Case 0: `z ∈ linSpace` (`A *ᵥ z = 0`).
        by_cases hz_lin : z ∈ linSpace
        · exact hker_sub_C z hz_lin
        -- Since `z ∈ Kz \ linSpace`, `linDim < finrank Kz`.
        have hlin_lt : linDim < Module.finrank ℚ Kz := by
          have hlt : linSpace < Kz := lt_of_le_of_ne hlin_le fun heq => hz_lin (heq ▸ hz_mem_Kz)
          exact Submodule.finrank_lt_finrank_of_lt hlt
        -- Check whether `finrank Kz = linDim + 1` (extreme ray modulo `linSpace`!) or `≥ linDim + 2`.
        by_cases hdim1 : Module.finrank ℚ Kz = linDim + 1
        · -- **Extreme ray case:** `Kz = linSpace ⊕ span{z}`!
          let actRows : Finset (Fin m) := Finset.univ.filter fun i => (A *ᵥ z) i = 0
          let eAct : Fin actRows.card ≃ actRows :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe actRows)).symm
          let Mact : Matrix (Fin actRows.card) (Fin d) ℤ :=
            fun a j => M (eAct a).1 j
          let Aact : Matrix (Fin actRows.card) (Fin d) ℚ := intMatrixToRat Mact
          have hker_Aact : LinearMap.ker Aact.mulVecLin = Kz := by
            ext w
            constructor
            · intro hw i hi
              have hi_mem : i ∈ actRows := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              have h0 := congrFun hw (eAct.symm ⟨i, hi_mem⟩)
              have hrow : Aact (eAct.symm ⟨i, hi_mem⟩) = A i := by
                ext j
                change ((Mact (eAct.symm ⟨i, hi_mem⟩) j : ℤ) : ℚ) = ((M i j : ℤ) : ℚ)
                simp [Mact]
              change A i ⬝ᵥ w = 0
              rw [← hrow]
              exact h0
            · intro hw
              ext a
              have hi := (Finset.mem_filter.mp (eAct a).2).2
              have hrow : Aact a = A (eAct a).1 := by
                ext j
                rfl
              change Aact a ⬝ᵥ w = 0
              rw [hrow]
              exact hw (eAct a).1 hi
          obtain ⟨r1, rows1, cols1, hr1_le, hdet1, hker1, hnull1⟩ :=
            exists_nonsingular_rank_submatrix Aact
          have hz_ker1 : Aact *ᵥ z = 0 := by
            have hmem : z ∈ LinearMap.ker Aact.mulVecLin := hker_Aact.symm ▸ hz_mem_Kz
            exact hmem
          let B1 : Matrix (Fin r1) (Fin d) ℤ := Mact.submatrix rows1 id
          let free1 := Finset.univ.filter fun j : Fin d => ∀ p : Fin r1, cols1 p ≠ j
          have hz_decomp := ker_eq_span_cramerKerVec Mact rows1 cols1 hdet1 z hz_ker1
          have hex_nonlin : ∃ j0 ∈ free1, A *ᵥ intVecToRat (cramerKerVec B1 cols1 j0) ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hz_lin
            change A *ᵥ z = 0
            rw [hz_decomp]
            change A.mulVecLin _ = 0
            rw [map_sum]
            refine Finset.sum_eq_zero fun j0 hj0 => ?_
            rw [LinearMap.map_smul]
            change _ • (A *ᵥ intVecToRat (cramerKerVec B1 cols1 j0)) = 0
            rw [hall j0 hj0, smul_zero]
          rcases hex_nonlin with ⟨j0, hj0, hv0_nolin⟩
          let v0 : Fin d → ℤ := cramerKerVec B1 cols1 j0
          have hv0_Kz : intVecToRat v0 ∈ Kz := by
            rw [← hker_Aact, LinearMap.mem_ker, Matrix.mulVecLin_apply]
            refine hker1 (intVecToRat v0) ?_
            have hB0 : B1 *ᵥ v0 = 0 := mulVec_cramerKerVec B1 cols1 (Finset.mem_filter.mp hj0).2
            ext p
            have hp := congrFun hB0 p
            have hcast : (((B1 *ᵥ v0) p : ℤ) : ℚ) = 0 := by rw [hp]; simp
            simpa [Aact, B1, intMatrixToRat, intVecToRat, Matrix.mulVec, dotProduct] using hcast
          have hspan_z : linSpace ⊔ Submodule.span ℚ {intVecToRat v0} = Kz := by
            have hle_sup : linSpace ⊔ Submodule.span ℚ {intVecToRat v0} ≤ Kz :=
              sup_le hlin_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0_Kz))
            have hlt_sup : linSpace < linSpace ⊔ Submodule.span ℚ {intVecToRat v0} :=
              lt_of_le_of_ne le_sup_left fun heq => by
                have hv0_in : intVecToRat v0 ∈ linSpace ⊔ Submodule.span ℚ {intVecToRat v0} :=
                  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
                rw [← heq] at hv0_in
                exact hv0_nolin hv0_in
            have hdim_gt := Submodule.finrank_lt_finrank_of_lt hlt_sup
            have hdim_le : Module.finrank ℚ ↥(linSpace ⊔ Submodule.span ℚ {intVecToRat v0}) ≤
                Module.finrank ℚ Kz := Submodule.finrank_mono hle_sup
            exact Submodule.eq_of_le_of_finrank_eq hle_sup (by omega)
          have hz_in_sup : z ∈ linSpace ⊔ Submodule.span ℚ {intVecToRat v0} := hspan_z ▸ hz_mem_Kz
          rw [Submodule.mem_sup] at hz_in_sup
          rcases hz_in_sup with ⟨u, hu_lin, w, hw_span, hadd⟩
          rw [Submodule.mem_span_singleton] at hw_span
          rcases hw_span with ⟨α, rfl⟩
          have hα_ne : α ≠ 0 := by
            intro h0
            rw [h0, zero_smul, add_zero] at hadd
            exact hz_lin (hadd ▸ hu_lin)
          have hr1_lt : r1 ≤ d - 1 := by
            have hcard_img : (Finset.univ.image cols1).card = r1 := by
              rw [Finset.card_image_of_injective _ cols1.injective, Finset.card_fin]
            have hsub : Finset.univ.image cols1 ⊂ Finset.univ := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => ?_⟩
              have : j0 ∈ Finset.univ.image cols1 := h.symm ▸ Finset.mem_univ j0
              rcases Finset.mem_image.mp this with ⟨p, _, hp⟩
              exact (Finset.mem_filter.mp hj0).2 p hp
            have := Finset.card_lt_card hsub
            simp only [Finset.card_fin] at this
            omega
          have hv0_bnd : ∀ c : Fin d, (v0 c).natAbs ≤ Bnd := by
            intro c
            have hpow : (v0 c).natAbs ≤ L ^ r1 :=
              cramerKerVec_natAbs_le_pow B1 cols1 (Finset.mem_filter.mp hj0).2 L
                (fun p => hL (eAct (rows1 p)).1) c
            exact le_trans hpow (Nat.pow_le_pow_right hL1 hr1_lt)
          have hA_scaled : A *ᵥ (α • intVecToRat v0) ≤ 0 := by
            have hAu : A *ᵥ u = 0 := hu_lin
            have hEqA : A *ᵥ z = A *ᵥ (α • intVecToRat v0) := by
              rw [← hadd, Matrix.mulVec_add, hAu, zero_add]
            rwa [← hEqA]
          have hu_C : u ∈ C := hker_sub_C u hu_lin
          rw [← hadd]
          refine C.add_mem hu_C ?_
          rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
          · have hv_cone : A *ᵥ intVecToRat (-v0) ≤ 0 := by
              intro i
              have hi : α * (A *ᵥ intVecToRat v0) i ≤ 0 := by
                have := hA_scaled i
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
                exact this
              have hdiv : 0 ≤ (A *ᵥ intVecToRat v0) i := by
                by_contra hlt
                push Not at hlt
                have := mul_pos_of_neg_of_neg hα_neg hlt
                linarith
              have hneg_v : intVecToRat (-v0) = -intVecToRat v0 := by ext c; simp [intVecToRat]
              rw [hneg_v, Matrix.mulVec_neg, Pi.neg_apply]
              exact neg_nonpos.mpr hdiv
            have hmem_neg : intVecToRat (-v0) ∈ C :=
              PointedCone.subset_hull ⟨-v0, ⟨hv_cone, fun c => by simpa using hv0_bnd c⟩, rfl⟩
            have hrewrite : α • intVecToRat v0 = (-α) • intVecToRat (-v0) := by
              ext c; simp [intVecToRat]
            rw [hrewrite]
            exact PointedCone.smul_mem C (by linarith) hmem_neg
          · have hv_cone : A *ᵥ intVecToRat v0 ≤ 0 := by
              intro i
              have hi : α * (A *ᵥ intVecToRat v0) i ≤ 0 := by
                have := hA_scaled i
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
                exact this
              have hnn : 0 ≤ α⁻¹ := inv_nonneg.mpr (le_of_lt hα_pos)
              have hmul := mul_nonpos_of_nonneg_of_nonpos hnn hi
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα_pos), one_mul] at hmul
              exact hmul
            have hmem_pos : intVecToRat v0 ∈ C :=
              PointedCone.subset_hull ⟨v0, ⟨hv_cone, hv0_bnd⟩, rfl⟩
            exact PointedCone.smul_mem C (le_of_lt hα_pos) hmem_pos
        · -- **Higher-dimensional face case (`finrank Kz ≥ linDim + 2`):**
          let S_z : Submodule ℚ (Fin d → ℚ) := linSpace ⊔ Submodule.span ℚ {z}
          have hSz_le : S_z ≤ Kz :=
            sup_le hlin_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem_Kz))
          have hSz_dim : Module.finrank ℚ S_z ≤ linDim + 1 := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq linSpace (Submodule.span ℚ {z})
            have h2 : Module.finrank ℚ (Submodule.span ℚ ({z} : Set (Fin d → ℚ))) ≤ 1 := by
              have hle := finrank_span_le_card (R := ℚ) ({z} : Set (Fin d → ℚ))
              simpa using hle
            have h3 : Module.finrank ℚ S_z +
                Module.finrank ℚ ↥(linSpace ⊓ Submodule.span ℚ {z}) =
                linDim + Module.finrank ℚ (Submodule.span ℚ ({z} : Set (Fin d → ℚ))) := h1
            omega
          have hSz_lt : S_z < Kz := by
            refine lt_of_le_of_ne hSz_le fun heq => ?_
            rw [heq] at hSz_dim
            omega
          obtain ⟨dir0, hdir0_Kz, hdir0_not⟩ := SetLike.exists_of_lt hSz_lt
          have hdir0_nolin : A *ᵥ dir0 ≠ 0 := fun h => hdir0_not (Submodule.mem_sup_left h)
          have hex_dir : ∃ dir : Fin d → ℚ, dir ∈ Kz ∧ dir ∉ S_z ∧
              ∃ i : Fin m, 0 < (A *ᵥ dir) i := by
            by_cases hp : ∃ i : Fin m, 0 < (A *ᵥ dir0) i
            · exact ⟨dir0, hdir0_Kz, hdir0_not, hp⟩
            · push Not at hp
              have hneg_pos : ∃ i : Fin m, 0 < (A *ᵥ (-dir0)) i := by
                by_contra hno
                push Not at hno
                apply hdir0_nolin
                ext i
                have h1 : (A *ᵥ dir0) i ≤ 0 := hp i
                have h2 : (A *ᵥ (-dir0)) i ≤ 0 := hno i
                rw [Matrix.mulVec_neg, Pi.neg_apply] at h2
                change (A *ᵥ dir0) i = 0
                linarith
              refine ⟨-dir0, Kz.neg_mem hdir0_Kz, fun h => hdir0_not ?_, hneg_pos⟩
              simpa using S_z.neg_mem h
          rcases hex_dir with ⟨dir, hdir_Kz, hdir_not, i_pos0, hi_pos0⟩
          have h_strict_IH : ∀ u : Fin d → ℚ, A *ᵥ u ≤ 0 →
              (∀ i : Fin m, (A *ᵥ z) i = 0 → (A *ᵥ u) i = 0) →
              (∃ i1 : Fin m, (A *ᵥ z) i1 < 0 ∧ (A *ᵥ u) i1 = 0) → u ∈ C := by
            intro u hu hact ⟨i1, hi1_neg, hi1_zero⟩
            let Ku : Submodule ℚ (Fin d → ℚ) := activeKer u
            have hKu_le : Ku ≤ Kz := fun w hw i hi => hw i (hact i hi)
            have hKu_lt : Ku < Kz := lt_of_le_of_ne hKu_le fun heq => by
              have hz_in : z ∈ Ku := heq ▸ hz_mem_Kz
              have := hz_in i1 hi1_zero
              linarith
            have hdim_lt : Module.finrank ℚ Ku < Module.finrank ℚ Kz :=
              Submodule.finrank_lt_finrank_of_lt hKu_lt
            have hdim' : Module.finrank ℚ Kz ≤ linDim + k := hdim
            have hk_pos : 0 < k := by omega
            refine ih (k - 1) (by omega) u hu ?_
            change Module.finrank ℚ Ku ≤ linDim + (k - 1)
            omega
          let posRows : Finset (Fin m) := Finset.univ.filter fun i => 0 < (A *ᵥ dir) i
          have hpos_ne : posRows.Nonempty := ⟨i_pos0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos0⟩⟩
          let ratioPos (i : Fin m) : ℚ := -(A *ᵥ z) i / (A *ᵥ dir) i
          obtain ⟨i1, hi1_mem, hi1_min⟩ := Finset.exists_min_image posRows ratioPos hpos_ne
          have hi1_dpos : 0 < (A *ᵥ dir) i1 := (Finset.mem_filter.mp hi1_mem).2
          have hi1_zneg : (A *ᵥ z) i1 < 0 := by
            have hle : (A *ᵥ z) i1 ≤ 0 := hz i1
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exfalso; have := hdir_Kz i1 heq; linarith
          let tPlus : ℚ := ratioPos i1
          have htPlus_pos : 0 < tPlus := div_pos (neg_pos.mpr hi1_zneg) hi1_dpos
          let u1 : Fin d → ℚ := z + tPlus • dir
          have hu1_cone : A *ᵥ u1 ≤ 0 := by
            intro i
            change (A *ᵥ u1) i ≤ 0
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hdi : 0 < (A *ᵥ dir) i
            · have hle : tPlus ≤ ratioPos i := hi1_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hdi)
              rw [div_mul_cancel₀ _ (ne_of_gt hdi)] at hmul
              linarith
            · push Not at hdi
              have h1 : (A *ᵥ z) i ≤ 0 := hz i
              have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htPlus_pos) hdi
              linarith
          have hu1_act : ∀ i : Fin m, (A *ᵥ z) i = 0 → (A *ᵥ u1) i = 0 := by
            intro i hi
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hi, hdir_Kz i hi, mul_zero, add_zero]
          have hu1_i1 : (A *ᵥ u1) i1 = 0 := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hcancel : tPlus * (A *ᵥ dir) i1 = -(A *ᵥ z) i1 :=
              div_mul_cancel₀ _ (ne_of_gt hi1_dpos)
            linarith
          have hu1_C : u1 ∈ C := h_strict_IH u1 hu1_cone hu1_act ⟨i1, hi1_zneg, hu1_i1⟩
          by_cases hneg_ex : ∃ i : Fin m, (A *ᵥ dir) i < 0
          · rcases hneg_ex with ⟨i_neg0, hi_neg0⟩
            let negRows : Finset (Fin m) := Finset.univ.filter fun i => (A *ᵥ dir) i < 0
            have hneg_ne : negRows.Nonempty :=
              ⟨i_neg0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg0⟩⟩
            let ratioNeg (i : Fin m) : ℚ := -(A *ᵥ z) i / (-(A *ᵥ dir) i)
            obtain ⟨i2, hi2_mem, hi2_min⟩ := Finset.exists_min_image negRows ratioNeg hneg_ne
            have hi2_dneg : (A *ᵥ dir) i2 < 0 := (Finset.mem_filter.mp hi2_mem).2
            have hi2_zneg : (A *ᵥ z) i2 < 0 := by
              have hle : (A *ᵥ z) i2 ≤ 0 := hz i2
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact hlt
              · exfalso; have := hdir_Kz i2 heq; linarith
            let sPlus : ℚ := ratioNeg i2
            have hsPlus_pos : 0 < sPlus := div_pos (neg_pos.mpr hi2_zneg) (neg_pos.mpr hi2_dneg)
            let u2 : Fin d → ℚ := z - sPlus • dir
            have hu2_cone : A *ᵥ u2 ≤ 0 := by
              intro i
              change (A *ᵥ u2) i ≤ 0
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hdi : (A *ᵥ dir) i < 0
              · have hle : sPlus ≤ ratioNeg i :=
                  hi2_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩)
                have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (neg_pos.mpr hdi))
                rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hdi))] at hmul
                linarith
              · push Not at hdi
                have h1 : (A *ᵥ z) i ≤ 0 := hz i
                have h2 := mul_nonneg (le_of_lt hsPlus_pos) hdi
                linarith
            have hu2_act : ∀ i : Fin m, (A *ᵥ z) i = 0 → (A *ᵥ u2) i = 0 := by
              intro i hi
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                hi, hdir_Kz i hi, mul_zero, sub_zero]
            have hu2_i2 : (A *ᵥ u2) i2 = 0 := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have hcancel : sPlus * (-(A *ᵥ dir) i2) = -(A *ᵥ z) i2 :=
                div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hi2_dneg))
              linarith
            have hu2_C : u2 ∈ C := h_strict_IH u2 hu2_cone hu2_act ⟨i2, hi2_zneg, hu2_i2⟩
            have hdenom_pos : 0 < tPlus + sPlus := by linarith
            have hz_comb : z = (sPlus / (tPlus + sPlus)) • u1 + (tPlus / (tPlus + sPlus)) • u2 := by
              ext c
              simp only [u1, u2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ne_of_gt hdenom_pos]
              ring
            rw [hz_comb]
            exact C.add_mem
              (PointedCone.smul_mem C (div_nonneg (le_of_lt hsPlus_pos) (le_of_lt hdenom_pos)) hu1_C)
              (PointedCone.smul_mem C (div_nonneg (le_of_lt htPlus_pos) (le_of_lt hdenom_pos)) hu2_C)
          · push Not at hneg_ex
            let zNegRows : Finset (Fin m) := Finset.univ.filter fun i => (A *ᵥ z) i < 0
            have hzNeg_ne : zNegRows.Nonempty :=
              ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_zneg⟩⟩
            let ratioB (i : Fin m) : ℚ := (A *ᵥ dir) i / (-(A *ᵥ z) i)
            obtain ⟨i2, hi2_mem, hi2_min⟩ := Finset.exists_min_image zNegRows ratioB hzNeg_ne
            have hi2_zneg : (A *ᵥ z) i2 < 0 := (Finset.mem_filter.mp hi2_mem).2
            let sPlus : ℚ := ratioB i2
            let u2 : Fin d → ℚ := -dir - sPlus • z
            have hu2_cone : A *ᵥ u2 ≤ 0 := by
              intro i
              change (A *ᵥ u2) i ≤ 0
              rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.sub_apply,
                Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              rcases lt_or_eq_of_le (hz i : (A *ᵥ z) i ≤ 0) with hlt | heq
              · have hle : sPlus ≤ ratioB i :=
                  hi2_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (neg_pos.mpr hlt))
                rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hlt))] at hmul
                linarith
              · rw [heq, hdir_Kz i heq]
                norm_num
            have hu2_act : ∀ i : Fin m, (A *ᵥ z) i = 0 → (A *ᵥ u2) i = 0 := by
              intro i hi
              rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.sub_apply,
                Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hi, hdir_Kz i hi]
              norm_num
            have hu2_i2 : (A *ᵥ u2) i2 = 0 := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.sub_apply,
                Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              have hcancel : sPlus * (-(A *ᵥ z) i2) = (A *ᵥ dir) i2 :=
                div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hi2_zneg))
              linarith
            have hu2_C : u2 ∈ C := h_strict_IH u2 hu2_cone hu2_act ⟨i2, hi2_zneg, hu2_i2⟩
            have hst_le : sPlus * tPlus ≤ 1 := by
              have hle1 : sPlus ≤ ratioB i1 :=
                hi2_min i1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1_zneg⟩)
              have hprod1 : ratioB i1 * tPlus = 1 := by
                change ((A *ᵥ dir) i1 / -(A *ᵥ z) i1) * (-(A *ᵥ z) i1 / (A *ᵥ dir) i1) = 1
                have h1 : (A *ᵥ z) i1 ≠ 0 := ne_of_lt hi1_zneg
                have h2 : (A *ᵥ dir) i1 ≠ 0 := ne_of_gt hi1_dpos
                field_simp [h1, h2]
              calc sPlus * tPlus ≤ ratioB i1 * tPlus :=
                    mul_le_mul_of_nonneg_right hle1 (le_of_lt htPlus_pos)
                _ = 1 := hprod1
            have hst_lt : sPlus * tPlus < 1 := by
              rcases lt_or_eq_of_le hst_le with hlt | heq
              · exact hlt
              · exfalso
                have hu_sum0 : u1 + tPlus • u2 = 0 := by
                  ext c
                  simp only [u1, u2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
                    Pi.zero_apply, smul_eq_mul]
                  have h0 : 1 - tPlus * sPlus = 0 := by linarith
                  calc z c + tPlus * dir c + tPlus * (-dir c - sPlus * z c)
                      = (1 - tPlus * sPlus) * z c := by ring
                    _ = 0 := by rw [h0, zero_mul]
                have hAu1_zero : A *ᵥ u1 = 0 := by
                  ext i
                  have h1 : (A *ᵥ u1) i ≤ 0 := hu1_cone i
                  have h2 : (A *ᵥ u2) i ≤ 0 := hu2_cone i
                  have hsum := congrFun (congrArg (fun v => A *ᵥ v) hu_sum0) i
                  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Pi.add_apply,
                    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsum
                  change (A *ᵥ u1) i = 0
                  nlinarith
                have hdir_in_Sz : dir ∈ S_z := by
                  have hu1_in : u1 ∈ S_z := Submodule.mem_sup_left hAu1_zero
                  have hz_in : z ∈ S_z :=
                    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z))
                  have htd : tPlus • dir ∈ S_z := by
                    have heq_td : tPlus • dir = u1 - z := by ext c; simp [u1]
                    rw [heq_td]
                    exact S_z.sub_mem hu1_in hz_in
                  have : dir = tPlus⁻¹ • (tPlus • dir) := by
                    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt htPlus_pos), one_smul]
                  rw [this]
                  exact S_z.smul_mem tPlus⁻¹ htd
                exact hdir_not hdir_in_Sz
            have h1st_pos : 0 < 1 - sPlus * tPlus := by linarith
            have hz_comb : z = (1 - sPlus * tPlus)⁻¹ • u1 +
                (tPlus * (1 - sPlus * tPlus)⁻¹) • u2 := by
              ext c
              simp only [u1, u2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
                smul_eq_mul]
              field_simp [ne_of_gt h1st_pos]
              ring
            rw [hz_comb]
            exact C.add_mem
              (PointedCone.smul_mem C (inv_nonneg.mpr (le_of_lt h1st_pos)) hu1_C)
              (PointedCone.smul_mem C
                (mul_nonneg (le_of_lt htPlus_pos) (inv_nonneg.mpr (le_of_lt h1st_pos))) hu2_C)
    intro z hz
    refine hmain d z hz ?_
    have hle : Module.finrank ℚ (activeKer z) ≤ d := by
      have h1 : Module.finrank ℚ (activeKer z) ≤ Module.finrank ℚ (Fin d → ℚ) :=
        Submodule.finrank_le (activeKer z)
      simpa using h1
    omega
  · -- Easy direction: `C = cone(Vset) ⊆ {z | A *ᵥ z ≤ 0}`.
    intro z hz
    change z ∈ PointedCone.hull ℚ (intVecToRat '' Vset) at hz
    rw [PointedCone.mem_hull_set] at hz
    rcases hz with ⟨c, hsupp, hnn, rfl⟩
    rw [Finsupp.sum]
    intro i
    change (A.mulVecLin (∑ u ∈ c.support, c u • u)) i ≤ 0
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_nonpos fun u hu => ?_
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    rcases hsupp hu with ⟨v, hv, rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos (hnn _) (hv.1 i)

/-- **Homogenized Rational Polyhedron Representation (`polyhedron_hrep_to_vrep_bounded`).**
Let `P = {x : Fin n → ℚ | A *ᵥ x ≤ b}` with `1 ≤ m` rows, each having `ineqBitSize (A i) (b i) ≤ φ`
(so `2 * n + 2 ≤ φ`). Let `B = 2 ^ (n * (φ - 2 * n - 2))`. Then there exist finite families
`x : Fin k → Fin n → ℚ` and integral rays `y : Fin l → Fin n → ℤ` such that:
1. `P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range (fun j => intVecToRat (y j))) : Set (Fin n → ℚ))`,
2. every vertex `x i` is of the form `x i c = (u i c : ℚ) / (t i : ℚ)` with `1 ≤ t i ≤ B` and
   `(u i c).natAbs ≤ B`,
3. every ray `y j` is integral with `(y j c).natAbs ≤ B` and `A *ᵥ intVecToRat (y j) ≤ 0`. -/
theorem polyhedron_hrep_to_vrep_bounded {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (φ : ℕ)
    (hφ : ∀ i : Fin m, ineqBitSize (A i) (b i) ≤ φ) :
    let B : ℕ := 2 ^ (n * (φ - 2 * n - 2))
    ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℤ),
      {z : Fin n → ℚ | A *ᵥ z ≤ b} =
        convexHull ℚ (Set.range x) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) ∧
      (∀ i : Fin k, ∀ c : Fin n, ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ B ∧ p.natAbs ≤ B ∧
        x i c = (p : ℚ) / (q : ℚ)) ∧
      (∀ j : Fin l, ∀ c : Fin n, (y j c).natAbs ≤ B) ∧
      (∀ j : Fin l, A *ᵥ intVecToRat (y j) ≤ 0) := by
  classical
  intro B
  have hφ_ge : 2 * n + 2 ≤ φ :=
    le_trans (two_mul_add_two_le_ineqBitSize (A ⟨0, hm⟩) (b ⟨0, hm⟩)) (hφ ⟨0, hm⟩)
  -- Homogenize to `ℚ^{n + 1}` with coordinate `0` = `t` and tail = `z`:
  -- Row `0`: `-t ≤ 0`; Row `i.succ`: `D_i * (A i ⬝ z - b i * t) ≤ 0`.
  let rowVec (i : Fin m) : Fin (n + 1) → ℚ := Fin.cons (-b i) (A i)
  let D (i : Fin m) : ℕ := ∏ j : Fin (n + 1), (rowVec i j).den
  have hclear : ∀ i : Fin m,
      0 < D i ∧
      (∀ j : Fin (n + 1), ∃ z : ℤ, (D i : ℚ) * rowVec i j = (z : ℚ) ∧
        z.natAbs = (rowVec i j).num.natAbs *
          (∏ k ∈ Finset.univ.erase j, (rowVec i k).den)) ∧
      D i + ∑ j : Fin (n + 1), ((rowVec i j).num.natAbs *
          (∏ k ∈ Finset.univ.erase j, (rowVec i k).den)) ≤
        2 ^ (φ - 2 * n - 2) := by
    intro i
    have hcl := clear_den_l1_bound (rowVec i)
    refine ⟨hcl.1, hcl.2.1, le_trans hcl.2.2 ?_⟩
    refine Nat.pow_le_pow_right (by omega : 1 ≤ 2) ?_
    have hneg_bs : ratBitSize (-b i) = ratBitSize (b i) := by
      unfold ratBitSize intBitSize
      simp only [Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num, Int.natAbs_neg]
    have hsum_eq : ∑ j : Fin (n + 1), (ratBitSize (rowVec i j) - 1) =
        (ratBitSize (b i) - 1) + ∑ c : Fin n, (ratBitSize (A i c) - 1) := by
      rw [Fin.sum_univ_succ]
      simp [rowVec, hneg_bs]
    have hsub_sum : ∑ c : Fin n, (ratBitSize (A i c) - 1) + n = ∑ c : Fin n, ratBitSize (A i c) := by
      calc ∑ c : Fin n, (ratBitSize (A i c) - 1) + n
          = ∑ c : Fin n, (ratBitSize (A i c) - 1) + ∑ _c : Fin n, 1 := by simp
        _ = ∑ c : Fin n, (ratBitSize (A i c) - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ c : Fin n, ratBitSize (A i c) :=
            Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (one_le_ratBitSize (A i c))
    have hrb : 1 ≤ ratBitSize (b i) := one_le_ratBitSize (b i)
    have hineq : 1 + ratBitSize (b i) + (n + ∑ c : Fin n, ratBitSize (A i c)) ≤ φ := hφ i
    omega
  -- Choose integer entries for each cleared row.
  let M_row (i : Fin m) (j : Fin (n + 1)) : ℤ :=
    Classical.choose ((hclear i).2.1 j)
  have hM_row_spec : ∀ i j,
      (D i : ℚ) * rowVec i j = (M_row i j : ℚ) ∧
      (M_row i j).natAbs = (rowVec i j).num.natAbs *
        (∏ k ∈ Finset.univ.erase j, (rowVec i k).den) :=
    fun i j => Classical.choose_spec ((hclear i).2.1 j)
  let M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun r =>
      Fin.cases (Fin.cons (-1) 0) (fun i => M_row i) r
  let L : ℕ := 2 ^ (φ - 2 * n - 2)
  have hL1 : 1 ≤ L := Nat.one_le_pow _ 2 (by omega)
  have hML : ∀ r : Fin (m + 1), ∑ j : Fin (n + 1), (M r j).natAbs ≤ L := by
    intro r
    refine Fin.cases ?_ ?_ r
    · simp only [M, Matrix.of_apply, Fin.cases_zero, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, add_zero]
      exact hL1
    · intro i
      simp only [M, Matrix.of_apply, Fin.cases_succ]
      have hsum : ∑ j : Fin (n + 1), (M_row i j).natAbs =
          ∑ j : Fin (n + 1), (rowVec i j).num.natAbs *
            (∏ k ∈ Finset.univ.erase j, (rowVec i k).den) :=
        Finset.sum_congr rfl fun j _ => (hM_row_spec i j).2
      rw [hsum]
      have hcl := (hclear i).2.2
      omega
  -- Check that `intMatrixToRat M *ᵥ w ≤ 0` iff `0 ≤ w 0 ∧ A *ᵥ tailVec w ≤ w 0 • b`.
  have hM_iff : ∀ w : Fin (n + 1) → ℚ,
      intMatrixToRat M *ᵥ w ≤ 0 ↔
        (0 ≤ w 0 ∧ ∀ i : Fin m, A i ⬝ᵥ tailVec w ≤ b i * w 0) := by
    intro w
    constructor
    · intro hw
      have h0 : (intMatrixToRat M *ᵥ w) 0 ≤ 0 := hw 0
      simp only [M, intMatrixToRat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Fin.cases_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
        Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_neg, Int.cast_one,
        neg_one_mul] at h0
      refine ⟨by linarith, fun i => ?_⟩
      have hi : (intMatrixToRat M *ᵥ w) i.succ ≤ 0 := hw i.succ
      have hrow_eq : (intMatrixToRat M *ᵥ w) i.succ = (D i : ℚ) * (rowVec i ⬝ᵥ w) := by
        simp only [M, intMatrixToRat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fin.cases_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, (hM_row_spec i j).1]
      rw [hrow_eq] at hi
      have hDpos : (0 : ℚ) < (D i : ℚ) := Nat.cast_pos.mpr (hclear i).1
      have hdot_le : rowVec i ⬝ᵥ w ≤ 0 := by nlinarith
      have hdot_split : rowVec i ⬝ᵥ w = -b i * w 0 + A i ⬝ᵥ tailVec w := by
        rw [dotProduct_cons_split]; simp [rowVec]; rfl
      linarith
    · rintro ⟨ht, hrows⟩ r
      refine Fin.cases ?_ ?_ r
      · change (intMatrixToRat M *ᵥ w) 0 ≤ 0
        simp only [M, intMatrixToRat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Fin.cases_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
          Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_neg, Int.cast_one,
          neg_one_mul]
        linarith
      · intro i
        change (intMatrixToRat M *ᵥ w) i.succ ≤ 0
        have hrow_eq : (intMatrixToRat M *ᵥ w) i.succ = (D i : ℚ) * (rowVec i ⬝ᵥ w) := by
          simp only [M, intMatrixToRat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            Fin.cases_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, (hM_row_spec i j).1]
        rw [hrow_eq]
        have hDnn : (0 : ℚ) ≤ (D i : ℚ) := Nat.cast_nonneg _
        have hdot_split : rowVec i ⬝ᵥ w = -b i * w 0 + A i ⬝ᵥ tailVec w := by
          rw [dotProduct_cons_split]; simp [rowVec]; rfl
        have hle : rowVec i ⬝ᵥ w ≤ 0 := by linarith [hrows i]
        exact mul_nonpos_of_nonneg_of_nonpos hDnn hle
  -- Apply Constructive Minkowski–Weyl (`hcone_eq_pointedCone_hull_cramer`) to `M`!
  obtain ⟨gCount, g, hg_eq, hg_bnd⟩ := hcone_eq_pointedCone_hull_cramer M L hL1 hML
  have hLpow : L ^ (n + 1 - 1) = B := by
    simp only [L, B, Nat.add_sub_cancel, ← pow_mul, mul_comm]
  -- Every generator `g s` has `0 ≤ g s 0` (from `-t ≤ 0`) and `|g s j| ≤ B`.
  have hg_in_cone : ∀ s : Fin gCount, intMatrixToRat M *ᵥ intVecToRat (g s) ≤ 0 := by
    intro s
    have hmem : intVecToRat (g s) ∈
        (PointedCone.hull ℚ (Set.range fun j => intVecToRat (g j)) : Set (Fin (n + 1) → ℚ)) :=
      PointedCone.subset_hull ⟨s, rfl⟩
    rw [← hg_eq] at hmem
    exact hmem
  have hg0_nn : ∀ s : Fin gCount, 0 ≤ g s 0 := by
    intro s
    have h0 : (0 : ℚ) ≤ ((g s 0 : ℤ) : ℚ) := ((hM_iff (intVecToRat (g s))).mp (hg_in_cone s)).1
    exact_mod_cast h0
  -- Partition generators into positive-`t` (vertices) and zero-`t` (recession rays)!
  let posGen : Finset (Fin gCount) := Finset.univ.filter fun s => 0 < g s 0
  let zeroGen : Finset (Fin gCount) := Finset.univ.filter fun s => g s 0 = 0
  let ePos : Fin posGen.card ≃ posGen :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe posGen)).symm
  let eZero : Fin zeroGen.card ≃ zeroGen :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe zeroGen)).symm
  let x : Fin posGen.card → Fin n → ℚ := fun i c =>
    ((g (ePos i).1 c.succ : ℤ) : ℚ) / (((g (ePos i).1 0).natAbs : ℕ) : ℚ)
  let y : Fin zeroGen.card → Fin n → ℤ := fun j c => g (eZero j).1 c.succ
  refine ⟨posGen.card, zeroGen.card, x, y, ?_, ?_, ?_, ?_⟩
  · -- Prove `{z | A *ᵥ z ≤ b} = conv(x) + cone(y)`!
    ext z
    constructor
    · intro hz
      have hw_mem : Fin.cons 1 z ∈ {w : Fin (n + 1) → ℚ | intMatrixToRat M *ᵥ w ≤ 0} := by
        change intMatrixToRat M *ᵥ Fin.cons 1 z ≤ 0
        rw [hM_iff]
        refine ⟨by norm_num, fun i => ?_⟩
        have htail : tailVec (Fin.cons (1 : ℚ) z) = z := funext fun _ => rfl
        rw [htail]
        simpa [Matrix.mulVec] using hz i
      rw [hg_eq] at hw_mem
      change Fin.cons 1 z ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (g j)) at hw_mem
      rw [PointedCone.mem_hull_set] at hw_mem
      rcases hw_mem with ⟨fc, hsupp, hnn, hsum_fc⟩
      -- Rewrite `fc.sum` as a finite sum over `Fin gCount` with nonnegative weights `λ s`.
      have hex_lam : ∃ lam : Fin gCount → ℚ, (∀ s, 0 ≤ lam s) ∧
          ∑ s : Fin gCount, lam s • intVecToRat (g s) = Fin.cons 1 z := by
        -- For each `u ∈ fc.support`, pick a preimage index `idx u : Fin gCount` with `intVecToRat (g (idx u)) = u`.
        have hpre : ∀ u : fc.support, ∃ s : Fin gCount, intVecToRat (g s) = u.1 :=
          fun u => hsupp u.2
        choose idx hidx using hpre
        let lam : Fin gCount → ℚ := fun s =>
          ∑ u ∈ fc.support.attach, if idx u = s then fc u.1 else 0
        refine ⟨lam, fun s => Finset.sum_nonneg fun u _ => by
          split_ifs
          · exact hnn _
          · exact le_refl 0, ?_⟩
        have hswap : ∑ s : Fin gCount, lam s • intVecToRat (g s) =
            ∑ u ∈ fc.support.attach, fc u.1 • intVecToRat (g (idx u)) := by
          simp only [lam, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hswap]
        have hrepl : ∑ u ∈ fc.support.attach, fc u.1 • intVecToRat (g (idx u)) =
            ∑ u ∈ fc.support, fc u • u := by
          calc ∑ u ∈ fc.support.attach, fc u.1 • intVecToRat (g (idx u))
              = ∑ u ∈ fc.support.attach, fc u.1 • u.1 :=
                Finset.sum_congr rfl fun u _ => by rw [hidx u]
            _ = ∑ u ∈ fc.support, fc u • u :=
                Finset.sum_attach fc.support (fun u => fc u • u)
        rw [hrepl]
        exact hsum_fc
      rcases hex_lam with ⟨lam, hlam_nn, hlam_sum⟩
      -- Coordinate `0` gives `∑_{s ∈ posGen} lam s * (g s 0) = 1`!
      have hpart : posGen ∪ zeroGen = Finset.univ := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          posGen, zeroGen]
        have := hg0_nn s
        omega
      have hdisj : Disjoint posGen zeroGen := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        have h1 := (Finset.mem_filter.mp hs1).2
        have h2 := (Finset.mem_filter.mp hs2).2
        omega
      have hsum_split : ∑ s : Fin gCount, lam s • intVecToRat (g s) =
          (∑ s ∈ posGen, lam s • intVecToRat (g s)) +
          (∑ s ∈ zeroGen, lam s • intVecToRat (g s)) := by
        rw [← hpart, Finset.sum_union hdisj]
      -- Define convex weights `μ i = lam (ePos i) * (g (ePos i) 0 : ℚ)` and ray part `rVec`.
      let μ : Fin posGen.card → ℚ := fun i => lam (ePos i).1 * ((g (ePos i).1 0 : ℤ) : ℚ)
      have hμ_nn : ∀ i, 0 ≤ μ i := fun i =>
        mul_nonneg (hlam_nn _) (by exact_mod_cast hg0_nn (ePos i).1)
      have hμ_sum : ∑ i : Fin posGen.card, μ i = 1 := by
        have h0 := congrFun hlam_sum 0
        rw [hsum_split] at h0
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero] at h0
        have hz0 : ∑ s ∈ zeroGen, lam s * intVecToRat (g s) 0 = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have := (Finset.mem_filter.mp hs).2
          simp [intVecToRat, this]
        rw [hz0, add_zero] at h0
        have hreindex : ∑ i : Fin posGen.card, μ i = ∑ s ∈ posGen, lam s * intVecToRat (g s) 0 := by
          calc ∑ i : Fin posGen.card, μ i
              = ∑ s : posGen, lam s.1 * intVecToRat (g s.1) 0 :=
                Equiv.sum_comp ePos (fun s : posGen => lam s.1 * intVecToRat (g s.1) 0)
            _ = ∑ s ∈ posGen, lam s * intVecToRat (g s) 0 :=
                Finset.sum_coe_sort posGen (fun s => lam s * intVecToRat (g s) 0)
        rw [hreindex, h0]
      let xPart : Fin n → ℚ := ∑ i : Fin posGen.card, μ i • x i
      let yPart : Fin n → ℚ := ∑ j : Fin zeroGen.card, lam (eZero j).1 • intVecToRat (y j)
      have hxPart_mem : xPart ∈ convexHull ℚ (Set.range x) := by
        rw [convexHull_range_eq_exists_affineCombination]
        refine ⟨Finset.univ, μ, fun i _ => hμ_nn i, hμ_sum, ?_⟩
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
      have hyPart_mem : yPart ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) :=
        Submodule.sum_mem _ fun j _ =>
          PointedCone.smul_mem _ (hlam_nn _) (PointedCone.subset_hull ⟨j, rfl⟩)
      have hadd_eq : xPart + yPart = z := by
        ext c
        have hc := congrFun hlam_sum c.succ
        rw [hsum_split] at hc
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_succ] at hc
        have hx_eq : ∑ i : Fin posGen.card, μ i * x i c =
            ∑ s ∈ posGen, lam s * intVecToRat (g s) c.succ := by
          have hterm : ∀ i : Fin posGen.card, μ i * x i c =
              lam (ePos i).1 * intVecToRat (g (ePos i).1) c.succ := by
            intro i
            have hgpos : 0 < g (ePos i).1 0 := (Finset.mem_filter.mp (ePos i).2).2
            have habs : ((g (ePos i).1 0).natAbs : ℤ) = g (ePos i).1 0 :=
              Int.natAbs_of_nonneg (le_of_lt hgpos)
            have hq_eq : (((g (ePos i).1 0).natAbs : ℕ) : ℚ) = ((g (ePos i).1 0 : ℤ) : ℚ) := by
              rw [← Int.cast_natCast, habs]
            have hne0 : ((g (ePos i).1 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hgpos)
            simp only [μ, x, intVecToRat, hq_eq]
            field_simp [hne0]
          simp_rw [hterm]
          calc ∑ i : Fin posGen.card, lam (ePos i).1 * intVecToRat (g (ePos i).1) c.succ
              = ∑ s : posGen, lam s.1 * intVecToRat (g s.1) c.succ :=
                Equiv.sum_comp ePos (fun s : posGen => lam s.1 * intVecToRat (g s.1) c.succ)
            _ = ∑ s ∈ posGen, lam s * intVecToRat (g s) c.succ :=
                Finset.sum_coe_sort posGen (fun s => lam s * intVecToRat (g s) c.succ)
        have hy_eq : ∑ j : Fin zeroGen.card, lam (eZero j).1 * intVecToRat (y j) c =
            ∑ s ∈ zeroGen, lam s * intVecToRat (g s) c.succ := by
          calc ∑ j : Fin zeroGen.card, lam (eZero j).1 * intVecToRat (y j) c
              = ∑ s : zeroGen, lam s.1 * intVecToRat (g s.1) c.succ :=
                Equiv.sum_comp eZero (fun s : zeroGen => lam s.1 * intVecToRat (g s.1) c.succ)
            _ = ∑ s ∈ zeroGen, lam s * intVecToRat (g s) c.succ :=
                Finset.sum_coe_sort zeroGen (fun s => lam s * intVecToRat (g s) c.succ)
        change xPart c + yPart c = z c
        simp only [xPart, yPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hx_eq, hy_eq, hc]
      exact ⟨xPart, hxPart_mem, yPart, hyPart_mem, hadd_eq⟩
    · -- Converse: `conv(x) + cone(y) ⊆ {z | A *ᵥ z ≤ b}`!
      rintro ⟨xPart, hxPart, yPart, hyPart, rfl⟩
      have hx_in : ∀ i : Fin posGen.card, A *ᵥ x i ≤ b := by
        intro i r
        have hgs := ((hM_iff (intVecToRat (g (ePos i).1))).mp (hg_in_cone (ePos i).1)).2 r
        have hgpos : 0 < g (ePos i).1 0 := (Finset.mem_filter.mp (ePos i).2).2
        have habs : ((g (ePos i).1 0).natAbs : ℤ) = g (ePos i).1 0 :=
          Int.natAbs_of_nonneg (le_of_lt hgpos)
        have hq_eq : (((g (ePos i).1 0).natAbs : ℕ) : ℚ) = ((g (ePos i).1 0 : ℤ) : ℚ) := by
          rw [← Int.cast_natCast, habs]
        have ht_pos : (0 : ℚ) < ((g (ePos i).1 0 : ℤ) : ℚ) := Int.cast_pos.mpr hgpos
        have hx_smul : x i = (((g (ePos i).1 0 : ℤ) : ℚ)⁻¹) • tailVec (intVecToRat (g (ePos i).1)) := by
          ext c
          simp only [x, hq_eq, Pi.smul_apply, smul_eq_mul, tailVec, intVecToRat]
          ring
        rw [hx_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hgs (inv_nonneg.mpr (le_of_lt ht_pos))
        have hcancel : (((g (ePos i).1 0 : ℤ) : ℚ)⁻¹) * (b r * ((g (ePos i).1 0 : ℤ) : ℚ)) = b r := by
          field_simp [ne_of_gt ht_pos]
        simpa [Matrix.mulVec, intVecToRat, hcancel] using hmul
      have hy_in : ∀ j : Fin zeroGen.card, A *ᵥ intVecToRat (y j) ≤ 0 := by
        intro j r
        have hgs := ((hM_iff (intVecToRat (g (eZero j).1))).mp (hg_in_cone (eZero j).1)).2 r
        have hg0 : g (eZero j).1 0 = 0 := (Finset.mem_filter.mp (eZero j).2).2
        have h0q : intVecToRat (g (eZero j).1) 0 = 0 := by simp [intVecToRat, hg0]
        rw [h0q, mul_zero] at hgs
        exact hgs
      have hconv_P : Convex ℚ {z : Fin n → ℚ | A *ᵥ z ≤ b} := by
        intro u hu v hv a b0 ha hb hab r
        change (A *ᵥ (a • u + b0 • v)) r ≤ b r
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have h1 : a * (A *ᵥ u) r ≤ a * b r := mul_le_mul_of_nonneg_left (hu r) ha
        have h2 : b0 * (A *ᵥ v) r ≤ b0 * b r := mul_le_mul_of_nonneg_left (hv r) hb
        have h3 : a * b r + b0 * b r = b r := by
          calc a * b r + b0 * b r = (a + b0) * b r := by ring
            _ = 1 * b r := by rw [hab]
            _ = b r := one_mul _
        linarith
      have hxPart_P : A *ᵥ xPart ≤ b := by
        have hsub : convexHull ℚ (Set.range x) ⊆ {z : Fin n → ℚ | A *ᵥ z ≤ b} :=
          convexHull_min (by rintro _ ⟨i, rfl⟩; exact hx_in i) hconv_P
        exact hsub hxPart
      have hyPart_C : A *ᵥ yPart ≤ 0 := by
        change yPart ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) at hyPart
        rw [PointedCone.mem_hull_set] at hyPart
        rcases hyPart with ⟨fc, hsupp, hnn, rfl⟩
        rw [Finsupp.sum]
        intro r
        change (A.mulVecLin (∑ u ∈ fc.support, fc u • u)) r ≤ 0
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_nonpos fun u hu => ?_
        rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
        rcases hsupp hu with ⟨j, rfl⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hnn _) (hy_in j r)
      intro r
      change (A *ᵥ (xPart + yPart)) r ≤ b r
      rw [Matrix.mulVec_add, Pi.add_apply]
      have h1 : (A *ᵥ xPart) r ≤ b r := hxPart_P r
      have h2 : (A *ᵥ yPart) r ≤ 0 := hyPart_C r
      linarith
  · -- Coordinate bounds on vertices `x i`.
    intro i c
    have hgpos : 0 < g (ePos i).1 0 := (Finset.mem_filter.mp (ePos i).2).2
    refine ⟨g (ePos i).1 c.succ, (g (ePos i).1 0).natAbs, Int.natAbs_pos.mpr (ne_of_gt hgpos),
      ?_, ?_, rfl⟩
    · have h1 := hg_bnd (ePos i).1 0
      rwa [hLpow] at h1
    · have h1 := hg_bnd (ePos i).1 c.succ
      rwa [hLpow] at h1
  · -- Coordinate bounds on integral rays `y j`.
    intro j c
    have h1 := hg_bnd (eZero j).1 c.succ
    rwa [hLpow] at h1
  · -- Recession-cone membership `A *ᵥ intVecToRat (y j) ≤ 0`.
    intro j r
    have hgs := ((hM_iff (intVecToRat (g (eZero j).1))).mp (hg_in_cone (eZero j).1)).2 r
    have hg0 : g (eZero j).1 0 = 0 := (Finset.mem_filter.mp (eZero j).2).2
    have h0q : intVecToRat (g (eZero j).1) 0 = 0 := by simp [intVecToRat, hg0]
    rw [h0q, mul_zero] at hgs
    exact hgs

/-- **Schrijver Facet-to-Vertex Bit-Size Bound (General Rational Generators).**
For every rational polyhedron `P = {x | A *ᵥ x ≤ b} ⊆ ℚ^n` with facet budget `φ ≥ n`, there exist
finite families `x : Fin k → Fin n → ℚ` and integral rays `y : Fin l → Fin n → ℤ` such that
`P = conv(x) + cone(y)` and every generator has bit size at most `4 * n ^ 2 * φ` (and when
`P = ℚ^n` has `m = 0` rows, all generators are integral `0` and `±e_c`). -/
theorem schrijver_rational_vrep_bitSize_bound {n : ℕ} {P : Set (Fin n → ℚ)} {φ : ℕ}
    (hφ : φ ∈ facetSizeSet P) :
    ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℤ),
      P = convexHull ℚ (Set.range x) +
        (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) ∧
      (∀ i, vecBitSize (x i) ≤ 4 * n ^ 2 * φ) ∧
      (∀ j, vecBitSize (intVecToRat (y j)) ≤ 4 * n ^ 2 * φ) ∧
      (∀ j, ∀ z ∈ P, z + intVecToRat (y j) ∈ P) := by
  classical
  rcases hφ with ⟨hnφ, m, A, b, hPeq, hineq⟩
  by_cases hm : m = 0
  · -- `m = 0`: `P = Set.univ = conv{0} + cone{±e_c}`!
    subst hm
    have hPuniv : P = Set.univ := by
      rw [hPeq]; ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i; exact i.elim0
    let x0 : Fin 1 → Fin n → ℚ := fun _ => 0
    let y0 : Fin (n + n) → Fin n → ℤ := fun j =>
      if h : j.val < n then Pi.single ⟨j.val, h⟩ (1 : ℤ)
      else Pi.single ⟨j.val - n, by omega⟩ (-1 : ℤ)
    refine ⟨1, n + n, x0, y0, ?_, ?_, ?_, fun _ _ _ => by rw [hPuniv]; trivial⟩
    · rw [hPuniv]
      ext z
      simp only [Set.mem_univ, true_iff]
      refine ⟨0, subset_convexHull ℚ _ ⟨0, rfl⟩, z, ?_, zero_add z⟩
      have hz_sum : z = ∑ c : Fin n,
          (max (z c) 0 • intVecToRat (y0 ⟨c.val, by omega⟩) +
           max (-z c) 0 • intVecToRat (y0 ⟨c.val + n, by omega⟩)) := by
        ext c0
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single c0]
        · have h1 : intVecToRat (y0 ⟨c0.val, by omega⟩) c0 = 1 := by
            simp [y0, intVecToRat, c0.isLt]
          have h2 : intVecToRat (y0 ⟨c0.val + n, by omega⟩) c0 = -1 := by
            have hnot : ¬ (c0.val + n < n) := by omega
            simp [y0, intVecToRat, hnot]
          rw [h1, h2]
          rcases le_total 0 (z c0) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · intro c _ hcne
          have h1 : intVecToRat (y0 ⟨c.val, by omega⟩) c0 = 0 := by
            simp only [y0, intVecToRat, c.isLt, ↓reduceDIte]
            have hne : c0 ≠ c := Ne.symm hcne
            simp [hne]
          have h2 : intVecToRat (y0 ⟨c.val + n, by omega⟩) c0 = 0 := by
            have hnot : ¬ (c.val + n < n) := by omega
            simp only [y0, intVecToRat, hnot, ↓reduceDIte]
            have hne : c0 ≠ c := Ne.symm hcne
            have hfin : (⟨c.val + n - n, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
            rw [hfin]
            simp [hne]
          rw [h1, h2]; ring
        · intro hnot; exact absurd (Finset.mem_univ c0) hnot
      rw [hz_sum]
      refine Submodule.sum_mem _ fun c _ => Submodule.add_mem _ ?_ ?_
      · exact PointedCone.smul_mem _ (le_max_right _ _) (PointedCone.subset_hull ⟨⟨c.val, by omega⟩, rfl⟩)
      · exact PointedCone.smul_mem _ (le_max_right _ _)
          (PointedCone.subset_hull ⟨⟨c.val + n, by omega⟩, rfl⟩)
    · intro i
      have h0 : vecBitSize (x0 i) = 2 * n := by
        simp [x0, vecBitSize, ratBitSize, intBitSize]
        omega
      rw [h0]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · nlinarith
    · intro j
      have hle_single : ∀ c0 : Fin n, ∀ s : ℤ, s.natAbs = 1 →
          vecBitSize (intVecToRat (Pi.single c0 s)) ≤ 2 * n + 1 := by
        intro c0 s hs
        unfold vecBitSize
        have hsum : ∑ c : Fin n, ratBitSize (intVecToRat (Pi.single c0 s) c) ≤ n + 1 := by
          have hterm : ∀ c : Fin n, ratBitSize (intVecToRat (Pi.single c0 s) c) =
              if c = c0 then 2 else 1 := by
            intro c
            simp only [intVecToRat, ratBitSize_intCast, Pi.single_apply]
            split_ifs
            · unfold intBitSize; rw [hs]; decide
            · unfold intBitSize; decide
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hc1 : (Finset.univ.filter fun c : Fin n => c = c0).card = 1 := by
            rw [Finset.filter_eq']; simp
          have hc2 : (Finset.univ.filter fun c : Fin n => ¬ c = c0).card = n - 1 := by
            have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun c : Fin n => c = c0)
            rw [hc1, Finset.card_fin] at this
            omega
          rw [hc1, hc2]
          have hnpos : 1 ≤ n := by have := c0.isLt; omega
          simp; omega
        omega
      have hy_le : vecBitSize (intVecToRat (y0 j)) ≤ 2 * n + 1 := by
        unfold y0
        split_ifs
        · exact hle_single _ 1 rfl
        · exact hle_single _ (-1) rfl
      have hnpos : 1 ≤ n := by have := j.isLt; omega
      have h4 : 2 * n + 1 ≤ 4 * n ^ 2 * φ := by nlinarith
      exact le_trans hy_le h4
  · -- `0 < m`: invoke `polyhedron_hrep_to_vrep_bounded`!
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨k, l, x, y, hEq, hx_bnd, hy_bnd, hy_rec⟩ :=
      polyhedron_hrep_to_vrep_bounded hmpos A b φ hineq
    have hφ_ge : 2 * n + 2 ≤ φ :=
      le_trans (two_mul_add_two_le_ineqBitSize (A ⟨0, hmpos⟩) (b ⟨0, hmpos⟩)) (hineq ⟨0, hmpos⟩)
    refine ⟨k, l, x, y, hPeq.trans hEq, ?_, ?_, ?_⟩
    · intro i
      unfold vecBitSize
      have hcoord : ∀ c : Fin n, ratBitSize (x i c) ≤ 2 * (n * (φ - 2 * n - 2)) + 3 := by
        intro c
        rcases hx_bnd i c with ⟨p, q, hq, hqle, hple, hxeq⟩
        rw [hxeq]
        exact ratBitSize_div_le_of_le_pow hq hple hqle
      have hsum : ∑ c : Fin n, ratBitSize (x i c) ≤ n * (2 * (n * (φ - 2 * n - 2)) + 3) := by
        calc ∑ c : Fin n, ratBitSize (x i c)
            ≤ ∑ _c : Fin n, (2 * (n * (φ - 2 * n - 2)) + 3) :=
              Finset.sum_le_sum fun c _ => hcoord c
          _ = n * (2 * (n * (φ - 2 * n - 2)) + 3) := by simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hsub : n * (φ - 2 * n - 2) + n * (2 * n + 2) = n * φ := by
          rw [← Nat.mul_add, Nat.sub_sub, Nat.sub_add_cancel hφ_ge]
        nlinarith
    · intro j
      unfold vecBitSize
      have hcoord : ∀ c : Fin n, ratBitSize (intVecToRat (y j) c) ≤ n * (φ - 2 * n - 2) + 2 := by
        intro c
        rw [intVecToRat, ratBitSize_intCast]
        exact intBitSize_le_of_natAbs_le_pow (hy_bnd j c)
      have hsum : ∑ c : Fin n, ratBitSize (intVecToRat (y j) c) ≤
          n * (n * (φ - 2 * n - 2) + 2) := by
        calc ∑ c : Fin n, ratBitSize (intVecToRat (y j) c)
            ≤ ∑ _c : Fin n, (n * (φ - 2 * n - 2) + 2) :=
              Finset.sum_le_sum fun c _ => hcoord c
          _ = n * (n * (φ - 2 * n - 2) + 2) := by simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hsub : n * (φ - 2 * n - 2) + n * (2 * n + 2) = n * φ := by
          rw [← Nat.mul_add, Nat.sub_sub, Nat.sub_add_cancel hφ_ge]
        nlinarith
    · intro j z hz
      rw [hPeq] at hz ⊢
      intro r
      change (A *ᵥ (z + intVecToRat (y j))) r ≤ b r
      rw [Matrix.mulVec_add, Pi.add_apply]
      have h1 : (A *ᵥ z) r ≤ b r := hz r
      have h2 : (A *ᵥ intVecToRat (y j)) r ≤ 0 := hy_rec j r
      linarith

/-- **Quantitative Weyl V-Rep to H-Rep Theorem (`schrijver_vrep_to_hrep_bitSize_bound`).**
Given finite generators `x : Fin k → Fin n → ℚ` and `y : Fin l → Fin n → ℚ` with every generator
having `vecBitSize ≤ ψ` (`n ≤ ψ`), the polyhedron
`P = convexHull ℚ (Set.range x) + PointedCone.hull ℚ (Set.range y)` is a rational polyhedron
with `facetSize P ≤ 4 * n ^ 2 * ψ` (when `k > 0`; and when `k = 0`, `P = ∅` is a rational
polyhedron with `facetSize ∅ ≤ 2 * n + 3`). -/
theorem schrijver_vrep_to_hrep_bitSize_bound {n k l : ℕ}
    (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ) (ψ : ℕ) (hnψ : n ≤ ψ)
    (hx : ∀ i : Fin k, vecBitSize (x i) ≤ ψ) (hy : ∀ j : Fin l, vecBitSize (y j) ≤ ψ) :
    let P : Set (Fin n → ℚ) :=
      convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ))
    IsRationalPolyhedron P ∧
    (0 < k → facetSize P ≤ 4 * n ^ 2 * ψ) ∧
    (k = 0 → facetSize P ≤ 2 * n + 3) := by
  classical
  intro P
  by_cases hk : k = 0
  · -- Empty polyhedron `P = ∅`: represented by `0 ⬝ z ≤ -1` (bit size `2 * n + 3`)!
    subst hk
    have hPempty : P = ∅ := by
      simp [P, Set.range_eq_empty]
    let A0 : Matrix (Fin 1) (Fin n) ℚ := 0
    let b0 : Fin 1 → ℚ := fun _ => -1
    have hrep : P = {z : Fin n → ℚ | A0 *ᵥ z ≤ b0} := by
      rw [hPempty]
      ext z
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      intro h
      have h0 : (A0 *ᵥ z) 0 ≤ b0 0 := h 0
      simp only [A0, b0, Matrix.zero_mulVec, Pi.zero_apply] at h0
      linarith
    have hineq : ∀ i : Fin 1, ineqBitSize (A0 i) (b0 i) ≤ 2 * n + 3 := by
      intro i
      unfold ineqBitSize vecBitSize
      have hA : ∑ c : Fin n, ratBitSize (A0 i c) = n := by
        simp [A0, ratBitSize, intBitSize]
      have hb : ratBitSize (b0 i) = 2 := by
        have : b0 i = ((-1 : ℤ) : ℚ) := rfl
        rw [this, ratBitSize_intCast]
        unfold intBitSize; decide
      rw [hA, hb]; omega
    have hmem : 2 * n + 3 ∈ facetSizeSet P := ⟨by omega, 1, A0, b0, hrep, hineq⟩
    exact ⟨⟨1, A0, b0, hrep⟩, fun h => absurd rfl (ne_of_gt h), fun _ => Nat.sInf_le hmem⟩
  · -- Nonempty `0 < k`: homogenize generators into `V ⊆ ℚ^{n + 1}` and apply dual cone!
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have h2nψ : 2 * n ≤ ψ := le_trans (two_mul_le_vecBitSize (x ⟨0, hkpos⟩)) (hx ⟨0, hkpos⟩)
    -- Homogenized generator family `v : Fin (k + l) → Fin (n + 1) → ℚ`:
    -- coordinate `0` is `1` for `x i` and `0` for `y j`; tail is `x i` / `y j`.
    let v : Fin (k + l) → Fin (n + 1) → ℚ := fun idx =>
      if h : idx.val < k then Fin.cons 1 (x ⟨idx.val, h⟩)
      else Fin.cons 0 (y ⟨idx.val - k, by omega⟩)
    -- Clear denominators of each row `v idx` (clearing only the tail `Fin n` suffices because `v idx 0 ∈ {0, 1}`!).
    let tailV (idx : Fin (k + l)) : Fin n → ℚ :=
      if h : idx.val < k then x ⟨idx.val, h⟩ else y ⟨idx.val - k, by omega⟩
    let D (idx : Fin (k + l)) : ℕ := ∏ c : Fin n, (tailV idx c).den
    have hclear : ∀ idx : Fin (k + l),
        0 < D idx ∧
        (∀ c : Fin n, ∃ z : ℤ, (D idx : ℚ) * tailV idx c = (z : ℚ) ∧
          z.natAbs = (tailV idx c).num.natAbs *
            (∏ c' ∈ Finset.univ.erase c, (tailV idx c').den)) ∧
        D idx + ∑ c : Fin n, ((tailV idx c).num.natAbs *
            (∏ c' ∈ Finset.univ.erase c, (tailV idx c').den)) ≤
          2 ^ (ψ - 2 * n) := by
      intro idx
      have hcl := clear_den_l1_bound (tailV idx)
      refine ⟨hcl.1, hcl.2.1, le_trans hcl.2.2 ?_⟩
      refine Nat.pow_le_pow_right (by omega : 1 ≤ 2) ?_
      have hvb : vecBitSize (tailV idx) ≤ ψ := by
        unfold tailV
        split_ifs
        · exact hx _
        · exact hy _
      have hsub_sum : ∑ c : Fin n, (ratBitSize (tailV idx c) - 1) + n =
          ∑ c : Fin n, ratBitSize (tailV idx c) := by
        calc ∑ c : Fin n, (ratBitSize (tailV idx c) - 1) + n
            = ∑ c : Fin n, (ratBitSize (tailV idx c) - 1) + ∑ _c : Fin n, 1 := by simp
          _ = ∑ c : Fin n, (ratBitSize (tailV idx c) - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ c : Fin n, ratBitSize (tailV idx c) :=
              Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (one_le_ratBitSize _)
      unfold vecBitSize at hvb
      omega
    let M_tail (idx : Fin (k + l)) (c : Fin n) : ℤ :=
      Classical.choose ((hclear idx).2.1 c)
    have hM_tail_spec : ∀ idx c,
        (D idx : ℚ) * tailV idx c = (M_tail idx c : ℚ) ∧
        (M_tail idx c).natAbs = (tailV idx c).num.natAbs *
          (∏ c' ∈ Finset.univ.erase c, (tailV idx c').den) :=
      fun idx c => Classical.choose_spec ((hclear idx).2.1 c)
    let M : Matrix (Fin (k + l)) (Fin (n + 1)) ℤ :=
      Matrix.of fun idx =>
        Fin.cons (if idx.val < k then (D idx : ℤ) else 0) (M_tail idx)
    let L : ℕ := 2 ^ (ψ - 2 * n)
    have hL1 : 1 ≤ L := Nat.one_le_pow _ 2 (by omega)
    have hML : ∀ idx : Fin (k + l), ∑ j : Fin (n + 1), (M idx j).natAbs ≤ L := by
      intro idx
      rw [Fin.sum_univ_succ]
      simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have hsum : ∑ c : Fin n, (M_tail idx c).natAbs =
          ∑ c : Fin n, (tailV idx c).num.natAbs *
            (∏ c' ∈ Finset.univ.erase c, (tailV idx c').den) :=
        Finset.sum_congr rfl fun c _ => (hM_tail_spec idx c).2
      rw [hsum]
      have h0 : (if idx.val < k then (D idx : ℤ) else 0).natAbs ≤ D idx := by
        split_ifs <;> simp
      exact le_trans (Nat.add_le_add_right h0 _) (hclear idx).2.2
    -- Note `intMatrixToRat M *ᵥ a ≤ 0` iff `∀ idx, a ⬝ᵥ v idx ≤ 0`!
    have hdual_iff : ∀ a : Fin (n + 1) → ℚ,
        intMatrixToRat M *ᵥ a ≤ 0 ↔ ∀ idx : Fin (k + l), a ⬝ᵥ v idx ≤ 0 := by
      intro a
      constructor
      · intro ha idx
        have hrow : (intMatrixToRat M *ᵥ a) idx = (D idx : ℚ) * (a ⬝ᵥ v idx) := by
          simp only [M, intMatrixToRat, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have h0 : ((if idx.val < k then (D idx : ℤ) else 0 : ℤ) : ℚ) * a 0 =
              (D idx : ℚ) * (a 0 * v idx 0) := by
            unfold v
            split_ifs <;> simp [mul_comm]
          rw [mul_add, h0, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          have hv_c : v idx c.succ = tailV idx c := by
            unfold v tailV
            split_ifs <;> simp
          rw [hv_c, mul_comm (a c.succ), ← mul_assoc, (hM_tail_spec idx c).1]
        have hle : (intMatrixToRat M *ᵥ a) idx ≤ 0 := ha idx
        rw [hrow] at hle
        have hDpos : (0 : ℚ) < (D idx : ℚ) := Nat.cast_pos.mpr (hclear idx).1
        nlinarith
      · intro ha idx
        have hrow : (intMatrixToRat M *ᵥ a) idx = (D idx : ℚ) * (a ⬝ᵥ v idx) := by
          simp only [M, intMatrixToRat, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have h0 : ((if idx.val < k then (D idx : ℤ) else 0 : ℤ) : ℚ) * a 0 =
              (D idx : ℚ) * (a 0 * v idx 0) := by
            unfold v
            split_ifs <;> simp [mul_comm]
          rw [mul_add, h0, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          have hv_c : v idx c.succ = tailV idx c := by
            unfold v tailV
            split_ifs <;> simp
          rw [hv_c, mul_comm (a c.succ), ← mul_assoc, (hM_tail_spec idx c).1]
        change (intMatrixToRat M *ᵥ a) idx ≤ 0
        rw [hrow]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (ha idx)
    -- Apply `hcone_eq_pointedCone_hull_cramer` to the dual cone `{a | intMatrixToRat M *ᵥ a ≤ 0}`!
    obtain ⟨mRows, w, hw_eq, hw_bnd⟩ := hcone_eq_pointedCone_hull_cramer M L hL1 hML
    -- Extract the rational H-system `A_h *ᵥ z ≤ b_h`: row `r` is `(tailVec (w r)) ⬝ z ≤ -(w r 0)`.
    let A_h : Matrix (Fin mRows) (Fin n) ℚ := Matrix.of fun r c => ((w r c.succ : ℤ) : ℚ)
    let b_h : Fin mRows → ℚ := fun r => -((w r 0 : ℤ) : ℚ)
    -- Prove `P = {z | A_h *ᵥ z ≤ b_h}` via double duality (`mem_pointedCone_hull_range_iff_double_dual`)!
    have hP_eq : P = {z : Fin n → ℚ | A_h *ᵥ z ≤ b_h} := by
      ext z
      -- First prove: `z ∈ P ↔ Fin.cons 1 z ∈ PointedCone.hull ℚ (Set.range v)`.
      have hhom_mem : z ∈ P ↔ Fin.cons 1 z ∈ PointedCone.hull ℚ (Set.range v) := by
        constructor
        · rintro ⟨xPart, hxPart, yPart, hyPart, rfl⟩
          rw [convexHull_range_eq_exists_affineCombination] at hxPart
          rcases hxPart with ⟨s, μ, hμ_nn, hμ_sum, rfl⟩
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
          change yPart ∈ PointedCone.hull ℚ (Set.range y) at hyPart
          rw [PointedCone.mem_hull_set] at hyPart
          rcases hyPart with ⟨fc, hsupp, hnn, rfl⟩
          have hcons_eq : Fin.cons 1 (∑ i ∈ s, μ i • x i + fc.sum fun m r => r • m) =
              (∑ i ∈ s, μ i • v ⟨i.val, by omega⟩) +
              fc.sum (fun m r => r • Fin.cons 0 m) := by
            ext j
            refine Fin.cases ?_ ?_ j
            · simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                Finsupp.sum]
              have hv0 : ∀ i ∈ s, v ⟨i.val, by omega⟩ 0 = 1 := fun i _ => by
                simp [v, i.isLt]
              have h1 : ∑ i ∈ s, μ i * v ⟨i.val, by omega⟩ 0 = 1 := by
                calc ∑ i ∈ s, μ i * v ⟨i.val, by omega⟩ 0 = ∑ i ∈ s, μ i * 1 :=
                      Finset.sum_congr rfl fun i hi => by rw [hv0 i hi]
                  _ = ∑ i ∈ s, μ i := by simp
                  _ = 1 := hμ_sum
              rw [h1]
              simp
            · intro c
              simp only [Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                Finsupp.sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                simp [v, i.isLt]
          rw [hcons_eq]
          refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.sum_mem _ fun i hi =>
              PointedCone.smul_mem _ (hμ_nn i hi) (PointedCone.subset_hull ⟨⟨i.val, by omega⟩, rfl⟩)
          · rw [Finsupp.sum]
            refine Submodule.sum_mem _ fun u hu => ?_
            rcases hsupp hu with ⟨j, rfl⟩
            have hvj : Fin.cons 0 (y j) = v (Fin.natAdd k j) := by
              have hnot : ¬ ((Fin.natAdd k j).val < k) := by simp
              simp only [v, hnot, ↓reduceDIte]
              have hfin : (⟨(Fin.natAdd k j).val - k, by simp⟩ : Fin l) = j := Fin.ext (by simp)
              rw [hfin]
            rw [hvj]
            exact PointedCone.smul_mem _ (hnn _) (PointedCone.subset_hull ⟨Fin.natAdd k j, rfl⟩)
        · intro hcone
          rw [PointedCone.mem_hull_set] at hcone
          rcases hcone with ⟨fc, hsupp, hnn, hsum_fc⟩
          have hex_lam : ∃ lam : Fin (k + l) → ℚ, (∀ idx, 0 ≤ lam idx) ∧
              ∑ idx : Fin (k + l), lam idx • v idx = Fin.cons 1 z := by
            have hpre : ∀ u : fc.support, ∃ idx : Fin (k + l), v idx = u.1 := fun u => hsupp u.2
            choose pick hpick using hpre
            let lam : Fin (k + l) → ℚ := fun idx =>
              ∑ u ∈ fc.support.attach, if pick u = idx then fc u.1 else 0
            refine ⟨lam, fun idx => Finset.sum_nonneg fun u _ => by
              split_ifs
              · exact hnn _
              · exact le_refl 0, ?_⟩
            have hswap : ∑ idx : Fin (k + l), lam idx • v idx =
                ∑ u ∈ fc.support.attach, fc u.1 • v (pick u) := by
              simp only [lam, Finset.sum_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [hswap]
            calc ∑ u ∈ fc.support.attach, fc u.1 • v (pick u)
                = ∑ u ∈ fc.support.attach, fc u.1 • u.1 :=
                  Finset.sum_congr rfl fun u _ => by rw [hpick u]
              _ = ∑ u ∈ fc.support, fc u • u :=
                  Finset.sum_attach fc.support (fun u => fc u • u)
              _ = Fin.cons 1 z := hsum_fc
          rcases hex_lam with ⟨lam, hlam_nn, hlam_sum⟩
          let μ : Fin k → ℚ := fun i => lam (Fin.castAdd l i)
          let ν : Fin l → ℚ := fun j => lam (Fin.natAdd k j)
          have hsum_kl : ∀ f : Fin (k + l) → Fin (n + 1) → ℚ,
              ∑ idx : Fin (k + l), f idx =
                (∑ i : Fin k, f (Fin.castAdd l i)) + (∑ j : Fin l, f (Fin.natAdd k j)) := by
            intro f
            exact Fin.sum_univ_add f
          have hμ_sum : ∑ i : Fin k, μ i = 1 := by
            have h0 := congrFun hlam_sum 0
            rw [hsum_kl] at h0
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Fin.cons_zero] at h0
            have h1 : ∑ i : Fin k, lam (Fin.castAdd l i) * v (Fin.castAdd l i) 0 =
                ∑ i : Fin k, μ i :=
              Finset.sum_congr rfl fun i _ => by
                simp [μ, v, Fin.val_castAdd, i.isLt]
            have h2 : ∑ j : Fin l, lam (Fin.natAdd k j) * v (Fin.natAdd k j) 0 = 0 :=
              Finset.sum_eq_zero fun j _ => by
                simp [v]
            rw [h1, h2, add_zero] at h0
            exact h0
          let xPart : Fin n → ℚ := ∑ i : Fin k, μ i • x i
          let yPart : Fin n → ℚ := ∑ j : Fin l, ν j • y j
          have hxPart_mem : xPart ∈ convexHull ℚ (Set.range x) := by
            rw [convexHull_range_eq_exists_affineCombination]
            refine ⟨Finset.univ, μ, fun i _ => hlam_nn _, hμ_sum, ?_⟩
            rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
          have hyPart_mem : yPart ∈ PointedCone.hull ℚ (Set.range y) :=
            Submodule.sum_mem _ fun j _ =>
              PointedCone.smul_mem _ (hlam_nn _) (PointedCone.subset_hull ⟨j, rfl⟩)
          have hadd_eq : xPart + yPart = z := by
            ext c
            have hc := congrFun hlam_sum c.succ
            rw [hsum_kl] at hc
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Fin.cons_succ] at hc
            have h1 : ∑ i : Fin k, lam (Fin.castAdd l i) * v (Fin.castAdd l i) c.succ =
                ∑ i : Fin k, μ i * x i c :=
              Finset.sum_congr rfl fun i _ => by
                simp [μ, v, Fin.val_castAdd, i.isLt]
            have h2 : ∑ j : Fin l, lam (Fin.natAdd k j) * v (Fin.natAdd k j) c.succ =
                ∑ j : Fin l, ν j * y j c :=
              Finset.sum_congr rfl fun j _ => by
                have hnot : ¬ ((Fin.natAdd k j).val < k) := by simp
                simp only [ν, v, hnot, ↓reduceDIte, Fin.cons_succ]
                have hfin : (⟨(Fin.natAdd k j).val - k, by simp⟩ : Fin l) = j :=
                  Fin.ext (by simp)
                rw [hfin]
            rw [h1, h2] at hc
            simpa [xPart, yPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
          exact ⟨xPart, hxPart_mem, yPart, hyPart_mem, hadd_eq⟩
      rw [hhom_mem, mem_pointedCone_hull_range_iff_double_dual]
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hdual r
        have hwr_mem : intVecToRat (w r) ∈ {a : Fin (n + 1) → ℚ | intMatrixToRat M *ᵥ a ≤ 0} := by
          rw [hw_eq]
          exact PointedCone.subset_hull ⟨r, rfl⟩
        have hle := hdual (intVecToRat (w r)) ((hdual_iff _).mp hwr_mem)
        have hdot : intVecToRat (w r) ⬝ᵥ Fin.cons 1 z =
            ((w r 0 : ℤ) : ℚ) + (A_h *ᵥ z) r := by
          simp [intVecToRat, dotProduct, Fin.sum_univ_succ, A_h, Matrix.mulVec]
        rw [hdot] at hle
        change (A_h *ᵥ z) r ≤ -((w r 0 : ℤ) : ℚ)
        linarith
      · intro hAz a ha
        have ha_mem : a ∈ PointedCone.hull ℚ (Set.range fun r => intVecToRat (w r)) := by
          change a ∈ (PointedCone.hull ℚ (Set.range fun r => intVecToRat (w r)) :
            Set (Fin (n + 1) → ℚ))
          rw [← hw_eq]
          exact (hdual_iff a).mpr ha
        rw [PointedCone.mem_hull_set] at ha_mem
        rcases ha_mem with ⟨fc, hsupp, hnn, rfl⟩
        rw [Finsupp.sum]
        have hdot : (∑ u ∈ fc.support, fc u • u) ⬝ᵥ Fin.cons 1 z =
            ∑ u ∈ fc.support, fc u * (u ⬝ᵥ Fin.cons 1 z) := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun u _ => by rw [smul_dotProduct, smul_eq_mul]
        rw [hdot]
        refine Finset.sum_nonpos fun u hu => ?_
        rcases hsupp hu with ⟨r, rfl⟩
        have hle_r : intVecToRat (w r) ⬝ᵥ Fin.cons 1 z ≤ 0 := by
          have hdot_r : intVecToRat (w r) ⬝ᵥ Fin.cons 1 z =
              ((w r 0 : ℤ) : ℚ) + (A_h *ᵥ z) r := by
            simp [intVecToRat, dotProduct, Fin.sum_univ_succ, A_h, Matrix.mulVec]
          rw [hdot_r]
          have hAzr : (A_h *ᵥ z) r ≤ b_h r := hAz r
          change (A_h *ᵥ z) r ≤ -((w r 0 : ℤ) : ℚ) at hAzr
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (hnn _) hle_r
    -- Finally bound `ineqBitSize (A_h r) (b_h r) ≤ 4 * n ^ 2 * ψ` for `n > 0`!
    have hLpow : L ^ (n + 1 - 1) = 2 ^ (n * (ψ - 2 * n)) := by
      simp only [L, Nat.add_sub_cancel, ← pow_mul, mul_comm]
    refine ⟨⟨mRows, A_h, b_h, hP_eq⟩, fun _ => ?_, fun hk0 => absurd hk0 hk⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hPuniv : P = {z : Fin 0 → ℚ | (0 : Matrix (Fin 0) (Fin 0) ℚ) *ᵥ z ≤ 0} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro _ i; exact i.elim0
        · intro _
          have hz0 : z = x ⟨0, hkpos⟩ := funext fun i => i.elim0
          rw [hz0]
          exact ⟨x ⟨0, hkpos⟩, subset_convexHull ℚ _ ⟨⟨0, hkpos⟩, rfl⟩, 0, Submodule.zero_mem _,
            add_zero _⟩
      have hmem0 : 0 ∈ facetSizeSet P :=
        ⟨le_refl 0, 0, 0, 0, hPuniv, fun i => i.elim0⟩
      exact le_trans (Nat.sInf_le hmem0) (Nat.zero_le _)
    · have hineq_le : ∀ r : Fin mRows, ineqBitSize (A_h r) (b_h r) ≤ 4 * n ^ 2 * ψ := by
        intro r
        unfold ineqBitSize vecBitSize
        have h0 : ratBitSize (b_h r) ≤ n * (ψ - 2 * n) + 2 := by
          have hneg : b_h r = ((-w r 0 : ℤ) : ℚ) := by simp [b_h]
          rw [hneg, ratBitSize_intCast]
          have hb0 : (-w r 0).natAbs ≤ 2 ^ (n * (ψ - 2 * n)) := by
            rw [Int.natAbs_neg, ← hLpow]
            exact hw_bnd r 0
          exact intBitSize_le_of_natAbs_le_pow hb0
        have hc : ∀ c : Fin n, ratBitSize (A_h r c) ≤ n * (ψ - 2 * n) + 2 := by
          intro c
          change ratBitSize ((w r c.succ : ℤ) : ℚ) ≤ _
          rw [ratBitSize_intCast]
          have hbc : (w r c.succ).natAbs ≤ 2 ^ (n * (ψ - 2 * n)) := by
            rw [← hLpow]
            exact hw_bnd r c.succ
          exact intBitSize_le_of_natAbs_le_pow hbc
        have hsum : ∑ c : Fin n, ratBitSize (A_h r c) ≤ n * (n * (ψ - 2 * n) + 2) := by
          calc ∑ c : Fin n, ratBitSize (A_h r c)
              ≤ ∑ _c : Fin n, (n * (ψ - 2 * n) + 2) := Finset.sum_le_sum fun c _ => hc c
            _ = n * (n * (ψ - 2 * n) + 2) := by simp
        have hsub : n * (ψ - 2 * n) + n * (2 * n) = n * ψ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel h2nψ]
        nlinarith
      have hmem : 4 * n ^ 2 * ψ ∈ facetSizeSet P :=
        ⟨by nlinarith, mRows, A_h, b_h, hP_eq, hineq_le⟩
      exact Nat.sInf_le hmem

end MinkowskiWeyl

/-! ## Section 4: Boundary-Convention Witnesses (`r.den = 1`, Empty Polyhedron, Recession Cone) -/

section BoundaryWitnesses

/-- **`r.den = 1` Boundary Witness (`ratBitSize_boundary_witness`).**
Demonstrates the exact lowest-terms integer-vs-non-integer convention of `ratBitSize`:
`‖(0 : ℚ)‖ = 1`, `‖(1 : ℚ)‖ = 2`, `‖(-1 : ℚ)‖ = 2`, whereas `‖(1 / 2 : ℚ)‖ = 4` (counting both
`⌈log₂(|1| + 1)⌉ = 1` and `⌈log₂(2 + 1)⌉ = 2` plus `1` sign bit). -/
theorem ratBitSize_boundary_witness :
    ratBitSize (0 : ℚ) = 1 ∧
    ratBitSize (1 : ℚ) = 2 ∧
    ratBitSize (-1 : ℚ) = 2 ∧
    ratBitSize ((1 : ℚ) / 2) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ratBitSize ((0 : ℤ) : ℚ) = 1; rw [ratBitSize_intCast]; unfold intBitSize; decide
  · change ratBitSize ((1 : ℤ) : ℚ) = 2; rw [ratBitSize_intCast]; unfold intBitSize; decide
  · change ratBitSize ((-1 : ℤ) : ℚ) = 2; rw [ratBitSize_intCast]; unfold intBitSize; decide
  · have hcop : (1 : ℤ).natAbs.Coprime 2 := by decide
    have h := ratBitSize_div_coprime 1 2 (by omega) hcop
    have hval : 1 + Nat.clog 2 ((1 : ℤ).natAbs + 1) + Nat.clog 2 (2 + 1) = 4 := by decide
    simpa only [Int.cast_one, Nat.cast_ofNat, hval] using h

/-- **Empty Polyhedron Convention (`empty_polyhedron_vertexSize_and_facetSize`).**
For every dimension `n`, `∅ ⊆ ℚ^n` is an integer polyhedron with `vertexSize ∅ = n` (witnessed
by `k = l = 0` generators), while every H-representation requires at least one row, so
`2 * n + 2 ≤ facetSize ∅ ≤ 2 * n + 3`. -/
theorem empty_polyhedron_vertexSize_and_facetSize (n : ℕ) :
    IsIntegerPolyhedron (∅ : Set (Fin n → ℚ)) ∧
    vertexSize (∅ : Set (Fin n → ℚ)) = n ∧
    2 * n + 2 ≤ facetSize (∅ : Set (Fin n → ℚ)) ∧
    facetSize (∅ : Set (Fin n → ℚ)) ≤ 2 * n + 3 := by
  let A0 : Matrix (Fin 1) (Fin n) ℚ := 0
  let b0 : Fin 1 → ℚ := fun _ => -1
  have hrep : (∅ : Set (Fin n → ℚ)) = {z | A0 *ᵥ z ≤ b0} := by
    ext z
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
    intro h
    have h0 : (A0 *ᵥ z) 0 ≤ b0 0 := h 0
    simp only [A0, b0, Matrix.zero_mulVec, Pi.zero_apply] at h0
    linarith
  have hrat : IsRationalPolyhedron (∅ : Set (Fin n → ℚ)) := ⟨1, A0, b0, hrep⟩
  have hint : IsIntegerPolyhedron (∅ : Set (Fin n → ℚ)) :=
    ⟨hrat, by simp [integerHull]⟩
  have hv_mem : n ∈ vertexSizeSet (∅ : Set (Fin n → ℚ)) := by
    refine ⟨le_refl n, 0, 0, Fin.elim0, Fin.elim0, ?_, fun i => i.elim0, fun j => j.elim0,
      fun _ => ⟨fun i => i.elim0, fun j => j.elim0⟩⟩
    simp
  have hv_eq : vertexSize (∅ : Set (Fin n → ℚ)) = n :=
    le_antisymm (Nat.sInf_le hv_mem) (le_csInf ⟨n, hv_mem⟩ fun _ h => h.1)
  have hf_le : facetSize (∅ : Set (Fin n → ℚ)) ≤ 2 * n + 3 := by
    have hineq : ∀ i : Fin 1, ineqBitSize (A0 i) (b0 i) ≤ 2 * n + 3 := by
      intro i
      unfold ineqBitSize vecBitSize
      have hA : ∑ c : Fin n, ratBitSize (A0 i c) = n := by
        simp [A0, ratBitSize, intBitSize]
      have hb : ratBitSize (b0 i) = 2 := by
        have : b0 i = ((-1 : ℤ) : ℚ) := rfl
        rw [this, ratBitSize_intCast]; unfold intBitSize; decide
      rw [hA, hb]; omega
    exact Nat.sInf_le ⟨by omega, 1, A0, b0, hrep, hineq⟩
  have hf_ge : 2 * n + 2 ≤ facetSize (∅ : Set (Fin n → ℚ)) := by
    have hleast := (isLeast_facetSize hrat).1
    rcases hleast with ⟨_, m, A, b, hEq, hineq⟩
    have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have h0mem : (0 : Fin n → ℚ) ∈ {z | A *ᵥ z ≤ b} := fun i => i.elim0
      rw [← hEq] at h0mem
      exact h0mem
    exact le_trans (two_mul_add_two_le_ineqBitSize (A ⟨0, hm⟩) (b ⟨0, hm⟩)) (hineq ⟨0, hm⟩)
  exact ⟨hint, hv_eq, hf_ge, hf_le⟩

/-- **Unbounded Recession-Cone Boundary Witness (`unbounded_ray_polyhedron_witness`).**
The nonnegative half-line `P = {x : Fin 1 → ℚ | -x 0 ≤ 0}` is an unbounded integer polyhedron
requiring a nonzero recession ray (`l ≥ 1`, witnessed by `x = ![0]`, `y = ![1]`) and cannot be
written as a finite convex hull alone (`l = 0`). -/
theorem unbounded_ray_polyhedron_witness :
    let P : Set (Fin 1 → ℚ) := {x | 0 ≤ x 0}
    IsIntegerPolyhedron P ∧
    (P = convexHull ℚ (Set.range (fun _ : Fin 1 => (0 : Fin 1 → ℚ))) +
      (PointedCone.hull ℚ (Set.range (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℚ)))) :
        Set (Fin 1 → ℚ))) ∧
    (¬ ∃ (k : ℕ) (x : Fin k → Fin 1 → ℚ), P = convexHull ℚ (Set.range x)) := by
  intro P
  let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => -1
  let b : Fin 1 → ℚ := fun _ => 0
  have hrep : P = {x | A *ᵥ x ≤ b} := by
    ext x
    simp only [P, A, b, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, neg_one_mul]
    constructor <;> intro h <;> linarith
  have hrat : IsRationalPolyhedron P := ⟨1, A, b, hrep⟩
  have hP_conv : Convex ℚ P := by
    intro u hu v hv a b0 ha hb _
    change 0 ≤ a * u 0 + b0 * v 0
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have hint_eq : integerHull P = P := by
    apply Set.Subset.antisymm
    · exact convexHull_min Set.inter_subset_left hP_conv
    · intro x hx
      let N : ℕ := ⌈x 0⌉₊
      by_cases hN : N = 0
      · have hx0 : x 0 = 0 := by
          have hle : x 0 ≤ (0 : ℕ) := by
            have := Nat.le_ceil (x 0)
            simpa [N, hN] using this
          simp only [Nat.cast_zero] at hle
          have hx0_nn : 0 ≤ x 0 := hx
          linarith
        have hx_int : x ∈ P ∩ integerPoints 1 :=
          ⟨hx, fun _ => 0, funext fun i => by fin_cases i; simp [hx0]⟩
        exact subset_convexHull ℚ _ hx_int
      · have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hx_le : x 0 ≤ (N : ℚ) := Nat.le_ceil (x 0)
        let w : ℚ := x 0 / (N : ℚ)
        have hw0 : 0 ≤ w := div_nonneg hx (le_of_lt hNpos)
        have hw1 : w ≤ 1 := (div_le_one hNpos).mpr hx_le
        have h0_mem : (0 : Fin 1 → ℚ) ∈ P ∩ integerPoints 1 :=
          ⟨show (0 : ℚ) ≤ (0 : Fin 1 → ℚ) 0 from le_refl 0, fun _ => 0, funext fun _ => rfl⟩
        have hN_mem : (fun _ : Fin 1 => (N : ℚ)) ∈ P ∩ integerPoints 1 :=
          ⟨show (0 : ℚ) ≤ (N : ℚ) from Nat.cast_nonneg N, fun _ => (N : ℤ), funext fun _ => by simp⟩
        have hcomb : (1 - w) • (0 : Fin 1 → ℚ) + w • (fun _ : Fin 1 => (N : ℚ)) = x := by
          ext i
          fin_cases i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, w]
          exact div_mul_cancel₀ _ (ne_of_gt hNpos)
        rw [← hcomb]
        exact (convex_convexHull ℚ _) (subset_convexHull ℚ _ h0_mem) (subset_convexHull ℚ _ hN_mem)
          (by linarith) hw0 (by ring)
  refine ⟨⟨hrat, hint_eq⟩, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨0, subset_convexHull ℚ _ ⟨0, rfl⟩, x, ?_, zero_add x⟩
      have hx_eq : x = (x 0) • (fun _ : Fin 1 => (1 : ℚ)) := by
        ext i; fin_cases i; simp
      rw [hx_eq]
      exact PointedCone.smul_mem _ hx (PointedCone.subset_hull ⟨0, rfl⟩)
    · rintro ⟨u, hu, v, hv, rfl⟩
      have hu0 : u = 0 := by
        have hsub : convexHull ℚ (Set.range fun _ : Fin 1 => (0 : Fin 1 → ℚ)) ⊆ {(0 : Fin 1 → ℚ)} :=
          convexHull_min (by rintro _ ⟨_, rfl⟩; rfl) (convex_singleton 0)
        exact hsub hu
      change u + v ∈ P
      rw [hu0, zero_add]
      change v ∈ PointedCone.hull ℚ (Set.range (fun _ : Fin 1 => (fun _ : Fin 1 => (1 : ℚ)))) at hv
      rw [PointedCone.mem_hull_set] at hv
      rcases hv with ⟨fc, hsupp, hnn, rfl⟩
      rw [Finsupp.sum]
      change 0 ≤ (∑ a ∈ fc.support, fc a • a) 0
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun a ha => ?_
      rcases hsupp ha with ⟨_, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact hnn _
  · rintro ⟨k, x, hEq⟩
    have h0P : (0 : Fin 1 → ℚ) ∈ P := show (0 : ℚ) ≤ (0 : Fin 1 → ℚ) 0 from le_refl 0
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_cases hk : k = 0
      · subst hk
        have h0 := h0P
        rw [hEq] at h0
        simp [Set.range_eq_empty] at h0
      · exact ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
    let M : ℚ := Finset.univ.sup' hk_ne (fun i : Fin k => x i 0)
    have hbig : (fun _ : Fin 1 => M + 1) ∈ P := by
      have h0 := h0P
      rw [hEq, convexHull_range_eq_exists_affineCombination] at h0
      rcases h0 with ⟨s, μ, hμ_nn, hμ_sum, hcomb⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum] at hcomb
      have h0_le_M : 0 ≤ M := by
        have hval := congrFun hcomb 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        have hle : ∑ i ∈ s, μ i * x i 0 ≤ ∑ i ∈ s, μ i * M :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin k => x j 0) (Finset.mem_univ i))
              (hμ_nn i hi)
        rw [← Finset.sum_mul, hμ_sum, one_mul] at hle
        linarith
      change 0 ≤ M + 1
      linarith
    rw [hEq, convexHull_range_eq_exists_affineCombination] at hbig
    rcases hbig with ⟨s, μ, hμ_nn, hμ_sum, hcomb⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum] at hcomb
    have hval := congrFun hcomb 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hle : ∑ i ∈ s, μ i * x i 0 ≤ ∑ i ∈ s, μ i * M :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin k => x j 0) (Finset.mem_univ i))
          (hμ_nn i hi)
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hle
    linarith

end BoundaryWitnesses

end PNP.RationalPolyhedronBitSizeCore
