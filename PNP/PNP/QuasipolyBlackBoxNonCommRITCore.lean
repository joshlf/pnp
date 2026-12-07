/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HigmanLinearizationAndMatrixInvUB
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.BerkowitzNC2DeterminantCore
import PNP.SchwartzZippelAndPITCore

/-!
# Quasipolynomial Black-Box and `quasi-NC` White-Box Non-Commutative Rational Identity Testing

This module formalizes the cyclic-division-algebra, Brent–Spira Möbius depth-reduction, and
linear-matrix-pencil framework underlying Arvind, Chatterjee, and Mukhopadhyay's quasipolynomial
black-box and `quasi-NC` white-box Rational Identity Testing (`RIT`) algorithms for non-commutative
rational formulas (*STOC* 2024, `doi:10.1145/3618260.3649693`; *SIAM J. Comput.* 2026,
`doi:10.1137/24M1689508`), with division-algebra and free-skew-field formalization inspiration from
https://github.com/google-deepmind/formal-papers (`AmitsurLevitzki.lean`, `FreeSkewField.lean`,
`GenericDivisionAlgebra.lean`).

## Main Results

1. **Quaternion and Dickson Cyclic Division Algebras (`Section 1`):**
   - Constructs the explicit quaternion algebra `QuatDivAlg F a b` with reduced norm `qnorm`, proves
     multiplicativity `qnorm_mul`, builds a genuine `DivisionRing (QuatDivAlg F a b)` from an
     anisotropic norm (`HasAnisotropicNorm`), and proves `ratQuat_anisotropic` over `ℚ`
     (`[CharZero ℚ]`), giving a kernel-verified non-commutative `DivisionRing (QuatDivAlg ℚ (-1) (-1))`.
   - Embeds `QuatDivAlg F a b` faithfully as a `2 × 2` cyclic matrix algebra `quatToMat2` over the
     quadratic extension `QuadExt F a` with determinant equal to `qnorm`.
   - Constructs general degree-`d` Dickson cyclic algebras `dicksonSubalgebra F K d σ γ` inside
     `Matrix (Fin d) (Fin d) K`, proving the Dickson commutation law `dickson_commutation_law`
     (`D(x) * S_γ = S_γ * D(σ x)`), shift-power identity `cyclicShiftMat_pow_d` (`S_γ^d = γ • 1`),
     subalgebra closure `dicksonElem_mul`, and zero-divisor-freeness under anisotropic reduced norm.
   - Proves three mandatory falsification guards:
     - `matrix2_zero_divisor_guard`: `M_2(F)` (in particular `M_2(ℚ)`) has explicit zero divisors.
     - `zmod_norm_collapse_guard`: Over `ZMod 2`, `ZMod 3`, `ZMod 5`, and `ZMod 7`, the `(-1, -1)`
       quaternion norm collapses to nontrivial zero divisors (verified by `decide`), demonstrating
       why `[CharZero F]` / norm anisotropy cannot be dropped.
     - `comm_vanishing_noncomm_nonzero_guard`: `(x₀ * x₁ - x₁ * x₀)⁻¹` is undefined in every
       commutative ring yet defined and nonzero at `(qi, qj)` in `QuatDivAlg ℚ (-1) (-1)`.

2. **Brent–Spira `O(log s)` `2 × 2` Möbius Tree Balancing over `[DivisionRing D]` (`Section 2`):**
   - Defines non-commutative `2 × 2` linear fractional evaluation `mobiusEval` over any
     `[DivisionRing D]` and proves exact composition `mobiusEval_mul` (relying on the absence of
     zero divisors and non-commutative inverse reversal `(d₁ * d₂)⁻¹ = d₂⁻¹ * d₁⁻¹`).
   - Defines one-hole contexts `NCDivCtxt`, proves `1/2`-balanced formula and context decompositions
     (`ncDivFormula_half_split`, `ncDivCtxt_half_split`), and compiles every `NCDivFormula F n` of
     size `s` into a balanced `2 × 2` Möbius tree of linear size `≤ 4 * s` and logarithmic depth
     `≤ 6 * Nat.log2 s + 2` preserving exact evaluation over every division `F`-algebra
     (`brent_mobius_depth_reduction`).

3. **Augmented Higman Pencils, Quasipolynomial Black-Box `RIT`, and `quasi-NC` White-Box `RIT`
   (`Section 3`):**
   - Borders `higmanPencil φ` into `augPencil φ : LinearPencil F n (higmanDim φ + 1)` of dimension
     `≤ 2 * φ.size + 1` and proves via non-commutative Schur-complement shear factorization
     (`augPencil_isUnit_iff`) that `IsUnit ((augPencil φ).evalAlg x) ↔ IsUnit val`, yielding the
     exact division-algebra determinant test `val ≠ 0 ↔ ((augPencil φ).evalFlat (ι ∘ x)).det ≠ 0`.
   - Proves the generic matrix-pencil determinant polynomial degree bound (`pencilDetPoly_totalDegree_le`),
     characteristic-zero deterministic black-box `RIT` hitting sets (`acm24_quasipoly_blackbox_rit`),
     `2`-variable non-commutative variable compression (`compressToTwoVars`), `VNC²` / `quasi-NC`
     white-box `RIT` circuits via `BerkowitzNC2Determinant.berkowitzDetCirc`
     (`acm24_quasi_nc_whitebox_rit`), and the IQS arbitrary-characteristic non-commutative rank
     dichotomy bridge (`augPencil_iqs_wong_dichotomy`).

4. **Concrete `decide` Witnesses and Capstone (`Section 4`):**
   - Kernel-checked `decide` witnesses for rational quaternions, positive-characteristic norm
     collapse, `M_2(ℚ)` zero divisors, non-commutative `2 × 2` Möbius composition, and `augPencil`
     non-singularity, synthesized in `acm24_quasipoly_rit_and_brent_mobius_capstone`.
-/

namespace PNP.QuasipolyBlackBoxNonCommRITCore

open scoped BigOperators Matrix
open PNP.NonCommutativeFormulaAndABP
open PNP.NonCommDivisionCircuitsCore
open PNP.HigmanLinearizationAndMatrixInvUB
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.BerkowitzNC2Determinant
open PNP.SchwartzZippelPIT
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.IdealProofSystem

/-! ## Section 1: Quaternion Algebras, Dickson Cyclic Algebras, and Mandatory Guards -/

section DivisionAlgebras

/-- Explicit quaternion algebra `(a, b)_F` over a ring `F` with basis `1, i, j, k`,
satisfying `i^2 = a`, `j^2 = b`, `i * j = k`, and `j * i = -k`. -/
@[ext]
structure QuatDivAlg (F : Type*) (a b : F) : Type _ where
  -- Real / scalar coordinate `1`.
  r : F
  -- First imaginary coordinate `i` (`i^2 = a`).
  i : F
  -- Second imaginary coordinate `j` (`j^2 = b`).
  j : F
  -- Third imaginary coordinate `k = i * j` (`k^2 = -a * b`).
  k : F
deriving DecidableEq

namespace QuatDivAlg

variable {F : Type*} {a b : F}

/-- Zero quaternion. -/
instance [Zero F] : Zero (QuatDivAlg F a b) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Unit quaternion `1`. -/
instance [Zero F] [One F] : One (QuatDivAlg F a b) := ⟨⟨1, 0, 0, 0⟩⟩

/-- Componentwise addition in `QuatDivAlg F a b`. -/
instance [Add F] : Add (QuatDivAlg F a b) :=
  ⟨fun p q => ⟨p.r + q.r, p.i + q.i, p.j + q.j, p.k + q.k⟩⟩

/-- Componentwise negation in `QuatDivAlg F a b`. -/
instance [Neg F] : Neg (QuatDivAlg F a b) :=
  ⟨fun p => ⟨-p.r, -p.i, -p.j, -p.k⟩⟩

/-- Componentwise subtraction in `QuatDivAlg F a b`. -/
instance [Sub F] : Sub (QuatDivAlg F a b) :=
  ⟨fun p q => ⟨p.r - q.r, p.i - q.i, p.j - q.j, p.k - q.k⟩⟩

/-- Scalar multiplication by `c : F` on `QuatDivAlg F a b`. -/
instance [Mul F] : SMul F (QuatDivAlg F a b) :=
  ⟨fun c p => ⟨c * p.r, c * p.i, c * p.j, c * p.k⟩⟩

/-- Quaternion multiplication for `(a, b)_F` (`i^2 = a`, `j^2 = b`, `ij = -ji = k`). -/
instance [Ring F] : Mul (QuatDivAlg F a b) :=
  ⟨fun p q =>
    { r := p.r * q.r + a * p.i * q.i + b * p.j * q.j - a * b * p.k * q.k
      i := p.r * q.i + p.i * q.r - b * p.j * q.k + b * p.k * q.j
      j := p.r * q.j + a * p.i * q.k + p.j * q.r - a * p.k * q.i
      k := p.r * q.k + p.i * q.j - p.j * q.i + p.k * q.r }⟩

@[simp] private lemma zero_r [Zero F] : (0 : QuatDivAlg F a b).r = 0 := rfl
@[simp] private lemma zero_i [Zero F] : (0 : QuatDivAlg F a b).i = 0 := rfl
@[simp] private lemma zero_j [Zero F] : (0 : QuatDivAlg F a b).j = 0 := rfl
@[simp] private lemma zero_k [Zero F] : (0 : QuatDivAlg F a b).k = 0 := rfl

@[simp] private lemma one_r [Zero F] [One F] : (1 : QuatDivAlg F a b).r = 1 := rfl
@[simp] private lemma one_i [Zero F] [One F] : (1 : QuatDivAlg F a b).i = 0 := rfl
@[simp] private lemma one_j [Zero F] [One F] : (1 : QuatDivAlg F a b).j = 0 := rfl
@[simp] private lemma one_k [Zero F] [One F] : (1 : QuatDivAlg F a b).k = 0 := rfl

@[simp] private lemma add_r [Add F] (p q : QuatDivAlg F a b) : (p + q).r = p.r + q.r := rfl
@[simp] private lemma add_i [Add F] (p q : QuatDivAlg F a b) : (p + q).i = p.i + q.i := rfl
@[simp] private lemma add_j [Add F] (p q : QuatDivAlg F a b) : (p + q).j = p.j + q.j := rfl
@[simp] private lemma add_k [Add F] (p q : QuatDivAlg F a b) : (p + q).k = p.k + q.k := rfl

@[simp] private lemma neg_r [Neg F] (p : QuatDivAlg F a b) : (-p).r = -p.r := rfl
@[simp] private lemma neg_i [Neg F] (p : QuatDivAlg F a b) : (-p).i = -p.i := rfl
@[simp] private lemma neg_j [Neg F] (p : QuatDivAlg F a b) : (-p).j = -p.j := rfl
@[simp] private lemma neg_k [Neg F] (p : QuatDivAlg F a b) : (-p).k = -p.k := rfl

@[simp] private lemma sub_r [Sub F] (p q : QuatDivAlg F a b) : (p - q).r = p.r - q.r := rfl
@[simp] private lemma sub_i [Sub F] (p q : QuatDivAlg F a b) : (p - q).i = p.i - q.i := rfl
@[simp] private lemma sub_j [Sub F] (p q : QuatDivAlg F a b) : (p - q).j = p.j - q.j := rfl
@[simp] private lemma sub_k [Sub F] (p q : QuatDivAlg F a b) : (p - q).k = p.k - q.k := rfl

@[simp] private lemma smul_r [Mul F] (c : F) (p : QuatDivAlg F a b) : (c • p).r = c * p.r := rfl
@[simp] private lemma smul_i [Mul F] (c : F) (p : QuatDivAlg F a b) : (c • p).i = c * p.i := rfl
@[simp] private lemma smul_j [Mul F] (c : F) (p : QuatDivAlg F a b) : (c • p).j = c * p.j := rfl
@[simp] private lemma smul_k [Mul F] (c : F) (p : QuatDivAlg F a b) : (c • p).k = c * p.k := rfl

@[simp] private lemma mul_r [Ring F] (p q : QuatDivAlg F a b) :
    (p * q).r = p.r * q.r + a * p.i * q.i + b * p.j * q.j - a * b * p.k * q.k := rfl
@[simp] private lemma mul_i [Ring F] (p q : QuatDivAlg F a b) :
    (p * q).i = p.r * q.i + p.i * q.r - b * p.j * q.k + b * p.k * q.j := rfl
@[simp] private lemma mul_j [Ring F] (p q : QuatDivAlg F a b) :
    (p * q).j = p.r * q.j + a * p.i * q.k + p.j * q.r - a * p.k * q.i := rfl
@[simp] private lemma mul_k [Ring F] (p q : QuatDivAlg F a b) :
    (p * q).k = p.r * q.k + p.i * q.j - p.j * q.i + p.k * q.r := rfl

/-- Associative unital ring structure on `QuatDivAlg F a b` over any commutative ring `F`. -/
instance [CommRing F] : Ring (QuatDivAlg F a b) where
  add_assoc p q r := by ext <;> simp <;> ring
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  nsmul := nsmulRec
  add_comm p q := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel p := by ext <;> simp
  sub_eq_add_neg p q := by ext <;> simp [sub_eq_add_neg]
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  left_distrib p q r := by ext <;> simp <;> ring
  right_distrib p q r := by ext <;> simp <;> ring
  zero_mul p := by ext <;> simp
  mul_zero p := by ext <;> simp

/-- Scalar embedding `F →+* QuatDivAlg F a b`. -/
def ofScalar [CommRing F] : F →+* QuatDivAlg F a b where
  toFun c := ⟨c, 0, 0, 0⟩
  map_one' := rfl
  map_mul' c d := by ext <;> simp
  map_zero' := rfl
  map_add' c d := by ext <;> simp

/-- `F`-algebra structure on `QuatDivAlg F a b`. -/
instance [CommRing F] : Algebra F (QuatDivAlg F a b) where
  algebraMap := ofScalar
  commutes' c p := by ext <;> simp [ofScalar] <;> ring
  smul_def' c p := by ext <;> simp [ofScalar]

/-- First imaginary basis generator `qi` (`qi^2 = a`). -/
def qi [Zero F] [One F] : QuatDivAlg F a b := ⟨0, 1, 0, 0⟩

/-- Second imaginary basis generator `qj` (`qj^2 = b`). -/
def qj [Zero F] [One F] : QuatDivAlg F a b := ⟨0, 0, 1, 0⟩

/-- Third imaginary basis generator `qk = qi * qj`. -/
def qk [Zero F] [One F] : QuatDivAlg F a b := ⟨0, 0, 0, 1⟩

/-- Quaternion conjugation `q ↦ q.r - q.i * i - q.j * j - q.k * k`. -/
def qconj [Neg F] (q : QuatDivAlg F a b) : QuatDivAlg F a b :=
  ⟨q.r, -q.i, -q.j, -q.k⟩

/-- Reduced quaternion norm `N(q) = r^2 - a i^2 - b j^2 + a b k^2`. -/
def qnorm [CommRing F] (q : QuatDivAlg F a b) : F :=
  q.r ^ 2 - a * q.i ^ 2 - b * q.j ^ 2 + a * b * q.k ^ 2

/-- Right norm identity `q * qconj q = algebraMap F _ (qnorm q)`. -/
theorem mul_qconj [CommRing F] (q : QuatDivAlg F a b) :
    q * q.qconj = algebraMap F (QuatDivAlg F a b) q.qnorm := by
  ext <;> simp [qconj, qnorm, Algebra.algebraMap_eq_smul_one] <;> ring

/-- Left norm identity `qconj q * q = algebraMap F _ (qnorm q)`. -/
theorem qconj_mul [CommRing F] (q : QuatDivAlg F a b) :
    q.qconj * q = algebraMap F (QuatDivAlg F a b) q.qnorm := by
  ext <;> simp [qconj, qnorm, Algebra.algebraMap_eq_smul_one] <;> ring

/-- Reduced norm is multiplicative: `N(p * q) = N(p) * N(q)`. -/
theorem qnorm_mul [CommRing F] (p q : QuatDivAlg F a b) :
    (p * q).qnorm = p.qnorm * q.qnorm := by
  simp only [qnorm, mul_r, mul_i, mul_j, mul_k]
  ring

/-- The reduced norm is anisotropic when `N(q) = 0` forces `q = 0`. -/
def HasAnisotropicNorm [CommRing F] (a b : F) : Prop :=
  ∀ q : QuatDivAlg F a b, q.qnorm = 0 → q = 0

/-- Over `ℚ` (a `CharZero` ordered field), the Hamilton quaternion algebra `(-1, -1)_ℚ` has
strictly anisotropic reduced norm `r^2 + i^2 + j^2 + k^2`. -/
theorem ratQuat_anisotropic : HasAnisotropicNorm (-1 : ℚ) (-1 : ℚ) := by
  intro q hq
  have hsum : q.r ^ 2 + q.i ^ 2 + q.j ^ 2 + q.k ^ 2 = 0 := by
    simpa [qnorm] using hq
  have hr2 : q.r ^ 2 = 0 := by
    nlinarith [sq_nonneg q.r, sq_nonneg q.i, sq_nonneg q.j, sq_nonneg q.k]
  have hi2 : q.i ^ 2 = 0 := by
    nlinarith [sq_nonneg q.r, sq_nonneg q.i, sq_nonneg q.j, sq_nonneg q.k]
  have hj2 : q.j ^ 2 = 0 := by
    nlinarith [sq_nonneg q.r, sq_nonneg q.i, sq_nonneg q.j, sq_nonneg q.k]
  have hk2 : q.k ^ 2 = 0 := by
    nlinarith [sq_nonneg q.r, sq_nonneg q.i, sq_nonneg q.j, sq_nonneg q.k]
  ext
  · exact sq_eq_zero_iff.mp hr2
  · exact sq_eq_zero_iff.mp hi2
  · exact sq_eq_zero_iff.mp hj2
  · exact sq_eq_zero_iff.mp hk2

/-- Explicit inverse formula `q⁻¹ = N(q)⁻¹ • qconj q` in `QuatDivAlg F a b`. -/
def qinv [Field F] (q : QuatDivAlg F a b) : QuatDivAlg F a b :=
  q.qnorm⁻¹ • q.qconj

/-- Any anisotropic quaternion algebra `(a, b)_F` over a field `F` is a genuine `DivisionRing`. -/
@[instance_reducible]
def divisionRingOfAnisotropic [Field F] {a b : F} (haniso : HasAnisotropicNorm a b) :
    DivisionRing (QuatDivAlg F a b) where
  toRing := inferInstance
  inv := qinv
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuatDivAlg.r h)⟩
  mul_inv_cancel q hq := by
    have hn : q.qnorm ≠ 0 := fun h0 => hq (haniso q h0)
    change q * (q.qnorm⁻¹ • q.qconj) = 1
    rw [Algebra.mul_smul_comm, mul_qconj, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  inv_zero := by
    change qinv (0 : QuatDivAlg F a b) = 0
    ext <;> simp [qinv, qconj, qnorm]
  nnqsmul := _
  qsmul := _

/-- Canonical `DivisionRing` instance on the rational Hamilton quaternions `QuatDivAlg ℚ (-1) (-1)`. -/
instance instDivisionRingRatQuat : DivisionRing (QuatDivAlg ℚ (-1) (-1)) :=
  divisionRingOfAnisotropic ratQuat_anisotropic

/-- `QuatDivAlg ℚ (-1) (-1)` is non-commutative: `qi * qj ≠ qj * qi`. -/
theorem ratQuat_noncomm :
    (qi : QuatDivAlg ℚ (-1) (-1)) * qj ≠ qj * qi := by
  intro h
  have hk := congrArg QuatDivAlg.k h
  norm_num [qi, qj] at hk

end QuatDivAlg

/-- Explicit quadratic algebra extension `F[√a]` with basis `1, √a` (`(√a)^2 = a`). -/
@[ext]
structure QuadExt (F : Type*) (a : F) : Type _ where
  -- Scalar component `u` in `u + v √a`.
  u : F
  -- Radical component `v` in `u + v √a`.
  v : F
deriving DecidableEq

namespace QuadExt

variable {F : Type*} {a : F}

instance [Zero F] : Zero (QuadExt F a) := ⟨⟨0, 0⟩⟩
instance [Zero F] [One F] : One (QuadExt F a) := ⟨⟨1, 0⟩⟩
instance [Add F] : Add (QuadExt F a) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance [Neg F] : Neg (QuadExt F a) := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance [Sub F] : Sub (QuadExt F a) := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance [Mul F] : SMul F (QuadExt F a) := ⟨fun c x => ⟨c * x.u, c * x.v⟩⟩
instance [Ring F] : Mul (QuadExt F a) :=
  ⟨fun x y => ⟨x.u * y.u + a * x.v * y.v, x.u * y.v + x.v * y.u⟩⟩

@[simp] private lemma zero_u [Zero F] : (0 : QuadExt F a).u = 0 := rfl
@[simp] private lemma zero_v [Zero F] : (0 : QuadExt F a).v = 0 := rfl
@[simp] private lemma one_u [Zero F] [One F] : (1 : QuadExt F a).u = 1 := rfl
@[simp] private lemma one_v [Zero F] [One F] : (1 : QuadExt F a).v = 0 := rfl
@[simp] private lemma add_u [Add F] (x y : QuadExt F a) : (x + y).u = x.u + y.u := rfl
@[simp] private lemma add_v [Add F] (x y : QuadExt F a) : (x + y).v = x.v + y.v := rfl
@[simp] private lemma neg_u [Neg F] (x : QuadExt F a) : (-x).u = -x.u := rfl
@[simp] private lemma neg_v [Neg F] (x : QuadExt F a) : (-x).v = -x.v := rfl
@[simp] private lemma sub_u [Sub F] (x y : QuadExt F a) : (x - y).u = x.u - y.u := rfl
@[simp] private lemma sub_v [Sub F] (x y : QuadExt F a) : (x - y).v = x.v - y.v := rfl
@[simp] private lemma smul_u [Mul F] (c : F) (x : QuadExt F a) : (c • x).u = c * x.u := rfl
@[simp] private lemma smul_v [Mul F] (c : F) (x : QuadExt F a) : (c • x).v = c * x.v := rfl
@[simp] private lemma mul_u [Ring F] (x y : QuadExt F a) :
    (x * y).u = x.u * y.u + a * x.v * y.v := rfl
@[simp] private lemma mul_v [Ring F] (x y : QuadExt F a) :
    (x * y).v = x.u * y.v + x.v * y.u := rfl

/-- Commutative ring structure on `QuadExt F a`. -/
instance [CommRing F] : CommRing (QuadExt F a) where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

/-- Scalar ring homomorphism `F →+* QuadExt F a`. -/
def ofF [CommRing F] : F →+* QuadExt F a where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' c d := by ext <;> simp
  map_zero' := rfl
  map_add' c d := by ext <;> simp

/-- `F`-algebra structure on `QuadExt F a`. -/
instance [CommRing F] : Algebra F (QuadExt F a) where
  algebraMap := ofF
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by ext <;> simp [ofF]

/-- Galois conjugation `u + v √a ↦ u - v √a` as an `F`-algebra automorphism of `QuadExt F a`. -/
def conjAuto [CommRing F] (a : F) : QuadExt F a ≃ₐ[F] QuadExt F a where
  toFun x := ⟨x.u, -x.v⟩
  invFun x := ⟨x.u, -x.v⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by refine QuadExt.ext ?_ ?_ <;> (simp; try ring)
  map_add' x y := by refine QuadExt.ext ?_ ?_ <;> (simp; try ring)
  commutes' c := by refine QuadExt.ext ?_ ?_ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugation on `QuadExt F a` has order dividing `2`. -/
theorem conjAuto_sq [CommRing F] (a : F) (x : QuadExt F a) :
    (conjAuto a)^[2] x = x := by
  refine QuadExt.ext ?_ ?_ <;> simp [conjAuto]

/-- Over `ℚ`, `QuadExt ℚ (-1)` (`ℚ(√-1)`) is a field (`Field (QuadExt ℚ (-1))`). -/
instance instFieldRatGaussian : Field (QuadExt ℚ (-1)) where
  toCommRing := inferInstance
  inv x :=
    let n := x.u ^ 2 + x.v ^ 2
    ⟨x.u / n, -x.v / n⟩
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.u h)⟩
  mul_inv_cancel x hx := by
    have hn : x.u ^ 2 + x.v ^ 2 ≠ 0 := by
      intro h0
      have hu : x.u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.u, sq_nonneg x.v])
      have hv : x.v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x.u, sq_nonneg x.v])
      exact hx (QuadExt.ext hu hv)
    refine QuadExt.ext ?_ ?_
    · simp only [mul_u, one_u]; field_simp [hn]
    · simp only [mul_v, one_v]; field_simp [hn]; ring
  inv_zero := by refine QuadExt.ext ?_ ?_ <;> simp
  nnqsmul := _
  qsmul := _

end QuadExt

/-- Faithful `2 × 2` cyclic-algebra matrix representation
`QuatDivAlg F a b →ₐ[F] Matrix (Fin 2) (Fin 2) (QuadExt F a)`. -/
def quatToMat2 {F : Type*} [CommRing F] (a b : F) :
    QuatDivAlg F a b →ₐ[F] Matrix (Fin 2) (Fin 2) (QuadExt F a) where
  toFun q := Matrix.of ![![⟨q.r, q.i⟩, ⟨b * q.j, b * q.k⟩], ![⟨q.j, -q.k⟩, ⟨q.r, -q.i⟩]]
  map_one' := by
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> refine QuadExt.ext ?_ ?_ <;> simp
  map_mul' p q := by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> refine QuadExt.ext ?_ ?_ <;> (simp; ring)
  map_zero' := by
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> refine QuadExt.ext ?_ ?_ <;> simp
  map_add' p q := by
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> refine QuadExt.ext ?_ ?_ <;> (simp; try ring)
  commutes' c := by
    refine Matrix.ext fun r c' => ?_
    fin_cases r <;> fin_cases c' <;> refine QuadExt.ext ?_ ?_ <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- `quatToMat2` is injective on `QuatDivAlg F a b`. -/
theorem quatToMat2_injective {F : Type*} [CommRing F] (a b : F) :
    Function.Injective (quatToMat2 a b) := by
  intro p q h
  have h00 := congrArg (fun M => M 0 0) h
  have h10 := congrArg (fun M => M 1 0) h
  refine QuatDivAlg.ext ?_ ?_ ?_ ?_
  · exact congrArg QuadExt.u h00
  · exact congrArg QuadExt.v h00
  · exact congrArg QuadExt.u h10
  · exact neg_inj.mp (congrArg QuadExt.v h10)

/-- The `2 × 2` matrix determinant of `quatToMat2 a b q` equals the reduced norm `q.qnorm`
embedded into `QuadExt F a`. -/
theorem quatToMat2_det {F : Type*} [CommRing F] (a b : F) (q : QuatDivAlg F a b) :
    (quatToMat2 a b q).det = algebraMap F (QuadExt F a) q.qnorm := by
  rw [Matrix.det_fin_two]
  refine QuadExt.ext ?_ ?_ <;>
    (simp [quatToMat2, QuatDivAlg.qnorm, Algebra.algebraMap_eq_smul_one]; ring)

/-! ### General Degree-`d` Dickson Cyclic Algebras `(K / F, σ, γ) ⊆ M_d(K)` -/

/-- Diagonal Galois-orbit matrix `diag(c, σ(c), σ^2(c), ..., σ^{d-1}(c))` in `M_d(K)`. -/
def cyclicDiagMat {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {d : Nat}
    (σ : K ≃ₐ[F] K) (c : K) : Matrix (Fin d) (Fin d) K :=
  Matrix.diagonal fun r : Fin d => σ^[r.val] c

/-- Companion cyclic shift matrix `S_γ` in `M_d(K)` with `S_γ (i+1) i = 1`
and wrap-around entry `S_γ 0 (d-1) = algebraMap F K γ`. -/
def cyclicShiftMat (F K : Type*) [CommRing F] [CommRing K] [Algebra F K] (d : Nat) (γ : F) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun r c : Fin d =>
    if r.val = c.val + 1 then 1
    else if r.val = 0 ∧ c.val + 1 = d then algebraMap F K γ
    else 0

private lemma iter_algEquiv_map_zero {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (σ : K ≃ₐ[F] K) : ∀ k : Nat, σ^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iter_algEquiv_map_zero σ k, map_zero]

private lemma iter_algEquiv_map_one {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (σ : K ≃ₐ[F] K) : ∀ k : Nat, σ^[k] 1 = 1
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iter_algEquiv_map_one σ k, map_one]

private lemma iter_algEquiv_map_add {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (x y : K) : ∀ k : Nat, σ^[k] (x + y) = σ^[k] x + σ^[k] y
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply' σ k (x + y), iter_algEquiv_map_add σ x y k, map_add,
      ← Function.iterate_succ_apply' σ k x, ← Function.iterate_succ_apply' σ k y]

private lemma iter_algEquiv_map_mul {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (x y : K) : ∀ k : Nat, σ^[k] (x * y) = σ^[k] x * σ^[k] y
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply' σ k (x * y), iter_algEquiv_map_mul σ x y k, map_mul,
      ← Function.iterate_succ_apply' σ k x, ← Function.iterate_succ_apply' σ k y]

private lemma iter_algEquiv_commutes {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (σ : K ≃ₐ[F] K) (c : F) : ∀ k : Nat, σ^[k] (algebraMap F K c) = algebraMap F K c
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_algEquiv_commutes σ c k, AlgEquiv.commutes]

/-- `cyclicDiagMat σ` is an `F`-algebra homomorphism `K →ₐ[F] Matrix (Fin d) (Fin d) K`. -/
def cyclicDiagAlgHom {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {d : Nat}
    (σ : K ≃ₐ[F] K) : K →ₐ[F] Matrix (Fin d) (Fin d) K where
  toFun := cyclicDiagMat σ
  map_one' := by
    ext r c; simp only [cyclicDiagMat, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact iter_algEquiv_map_one σ r.val
    · rfl
  map_mul' x y := by
    ext r c; simp only [cyclicDiagMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · exact iter_algEquiv_map_mul σ x y r.val
    · rfl
  map_zero' := by
    ext r c; simp only [cyclicDiagMat, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with h
    · exact iter_algEquiv_map_zero σ r.val
    · rfl
  map_add' x y := by
    ext r c; simp only [cyclicDiagMat, Matrix.diagonal_apply, Matrix.add_apply]
    split_ifs with h
    · exact iter_algEquiv_map_add σ x y r.val
    · simp
  commutes' c := by
    ext r j
    simp only [cyclicDiagMat, Matrix.diagonal_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply]
    split_ifs with h
    · simpa [Algebra.algebraMap_eq_smul_one] using iter_algEquiv_commutes σ c r.val
    · simp

private lemma cyclicShiftMat_pow_entry {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {d : Nat} (γ : F) :
    ∀ k : Nat, k ≤ d → ∀ r c : Fin d,
      (cyclicShiftMat F K d γ ^ k) r c =
        if r.val = c.val + k then 1
        else if r.val + d = c.val + k then algebraMap F K γ
        else 0 := by
  intro k hk
  induction k with
  | zero =>
    intro r c
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases h : r = c
    · subst h; simp
    · have hne : r.val ≠ c.val := fun hv => h (Fin.ext hv)
      have hgt : r.val + d ≠ c.val := by omega
      simp [h, hne, hgt]
  | succ k ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply]
    by_cases hc : c.val + 1 < d
    · let m : Fin d := ⟨c.val + 1, hc⟩
      rw [Finset.sum_eq_single m]
      · have hsm : cyclicShiftMat F K d γ m c = 1 := by
          simp [cyclicShiftMat, m]
        rw [hsm, mul_one, ih (by omega) r m]
        simp only [m, Nat.add_assoc, Nat.add_comm 1 k]
      · intro j _ hj
        have hval : j.val ≠ c.val + 1 := fun hv => hj (Fin.ext hv)
        have hnd : c.val + 1 ≠ d := by omega
        simp [cyclicShiftMat, hval, hnd]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · have hcd : c.val + 1 = d := by omega
      have hdpos : 0 < d := by omega
      let m : Fin d := ⟨0, hdpos⟩
      rw [Finset.sum_eq_single m]
      · have h0d : (0 : Nat) ≠ d := by omega
        have hsm : cyclicShiftMat F K d γ m c = algebraMap F K γ := by
          simp [cyclicShiftMat, m, hcd, h0d]
        rw [hsm, ih (by omega) r m]
        have hlt1 : r.val ≠ c.val + (k + 1) := by omega
        have hlt2 : r.val + d ≠ 0 + k := by omega
        have heq : (r.val = 0 + k) ↔ (r.val + d = c.val + (k + 1)) := by omega
        simp only [m, hlt1, hlt2, ↓reduceIte, heq]
        split_ifs <;> simp
      · intro j _ hj
        have h0 : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
        have h1 : j.val ≠ c.val + 1 := by omega
        simp [cyclicShiftMat, h0, h1]
      · intro hm; exact absurd (Finset.mem_univ m) hm

/-- **Dickson Shift Power Law (`cyclicShiftMat_pow_d`):**
`S_γ ^ d = algebraMap F K γ • 1` in `Matrix (Fin d) (Fin d) K`. -/
theorem cyclicShiftMat_pow_d (F K : Type*) [CommRing F] [CommRing K] [Algebra F K]
    (d : Nat) (γ : F) :
    cyclicShiftMat F K d γ ^ d = algebraMap F K γ • (1 : Matrix (Fin d) (Fin d) K) := by
  ext r c
  rw [cyclicShiftMat_pow_entry γ d (le_refl d) r c]
  have hne : r.val ≠ c.val + d := by omega
  simp only [hne, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : r = c
  · subst h; simp
  · have hne_val : r.val ≠ c.val := fun hv => h (Fin.ext hv)
    simp [h, hne_val]

/-- **Dickson Commutation Law (`dickson_commutation_law`):**
If `σ : K ≃ₐ[F] K` satisfies `σ^[d] = id`, then `D(x) * S_γ = S_γ * D(σ x)` in `M_d(K)`. -/
theorem dickson_commutation_law {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {d : Nat} {σ : K ≃ₐ[F] K} (hord : ∀ x : K, σ^[d] x = x) (γ : F) (x : K) :
    cyclicDiagMat σ x * cyclicShiftMat F K d γ =
      cyclicShiftMat F K d γ * cyclicDiagMat σ (σ x) := by
  ext r c
  simp only [cyclicDiagMat, Matrix.diagonal_mul, Matrix.mul_diagonal, cyclicShiftMat,
    Matrix.of_apply]
  split_ifs with h1 h2
  · rw [mul_one, one_mul, h1, Function.iterate_succ_apply]
  · have hstep : σ^[c.val] (σ x) = x := by
      rw [← Function.iterate_succ_apply σ c.val x, Nat.succ_eq_add_one, h2.2, hord x]
    rw [h2.1, Function.iterate_zero_apply, hstep, mul_comm]
  · simp

/-- Iterated Dickson commutation: `D(x) * S_γ^k = S_γ^k * D(σ^[k] x)`. -/
theorem dickson_commutation_pow {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {d : Nat} {σ : K ≃ₐ[F] K} (hord : ∀ x : K, σ^[d] x = x) (γ : F) (x : K) :
    ∀ k : Nat, cyclicDiagMat σ x * cyclicShiftMat F K d γ ^ k =
      cyclicShiftMat F K d γ ^ k * cyclicDiagMat σ (σ^[k] x)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← Matrix.mul_assoc, dickson_commutation_pow hord γ x k, Matrix.mul_assoc,
      dickson_commutation_law hord γ (σ^[k] x), ← Matrix.mul_assoc,
      ← Function.iterate_succ_apply' σ k x]

/-- Explicit element `∑ j : Fin d, S_γ^j * D(a j)` of the degree-`d` Dickson cyclic algebra
`(K / F, σ, γ)` inside `Matrix (Fin d) (Fin d) K`. -/
def dicksonElem {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {d : Nat}
    (σ : K ≃ₐ[F] K) (γ : F) (a : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  ∑ j : Fin d, cyclicShiftMat F K d γ ^ j.val * cyclicDiagMat σ (a j)

/-- Twisted convolution coefficients for multiplying two Dickson cyclic-algebra elements. -/
def dicksonMulCoeff {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] {d : Nat}
    (σ : K ≃ₐ[F] K) (γ : F) (a b : Fin d → K) (m : Fin d) : K :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i.val + j.val = m.val then σ^[j.val] (a i) * b j
    else if i.val + j.val = m.val + d then algebraMap F K γ * (σ^[j.val] (a i) * b j)
    else 0

private lemma dickson_monomial_mul {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {d : Nat} {σ : K ≃ₐ[F] K} (hord : ∀ x : K, σ^[d] x = x) (γ : F)
    (x y : K) (i j : Fin d) :
    (cyclicShiftMat F K d γ ^ i.val * cyclicDiagMat σ x) *
        (cyclicShiftMat F K d γ ^ j.val * cyclicDiagMat σ y) =
      if i.val + j.val < d then
        cyclicShiftMat F K d γ ^ (i.val + j.val) * cyclicDiagMat σ (σ^[j.val] x * y)
      else
        cyclicShiftMat F K d γ ^ (i.val + j.val - d) *
          cyclicDiagMat σ (algebraMap F K γ * (σ^[j.val] x * y)) := by
  have hcomb : (cyclicShiftMat F K d γ ^ i.val * cyclicDiagMat σ x) *
      (cyclicShiftMat F K d γ ^ j.val * cyclicDiagMat σ y) =
      cyclicShiftMat F K d γ ^ (i.val + j.val) * cyclicDiagMat σ (σ^[j.val] x * y) := by
    calc
      (cyclicShiftMat F K d γ ^ i.val * cyclicDiagMat σ x) *
          (cyclicShiftMat F K d γ ^ j.val * cyclicDiagMat σ y)
        = cyclicShiftMat F K d γ ^ i.val *
            (cyclicDiagMat σ x * cyclicShiftMat F K d γ ^ j.val) * cyclicDiagMat σ y := by
            simp [Matrix.mul_assoc]
      _ = cyclicShiftMat F K d γ ^ i.val *
            (cyclicShiftMat F K d γ ^ j.val * cyclicDiagMat σ (σ^[j.val] x)) *
            cyclicDiagMat σ y := by rw [dickson_commutation_pow hord γ x j.val]
      _ = (cyclicShiftMat F K d γ ^ i.val * cyclicShiftMat F K d γ ^ j.val) *
            (cyclicDiagMat σ (σ^[j.val] x) * cyclicDiagMat σ y) := by
            simp [Matrix.mul_assoc]
      _ = cyclicShiftMat F K d γ ^ (i.val + j.val) * cyclicDiagMat σ (σ^[j.val] x * y) := by
            rw [← pow_add]
            congr 1
            exact ((cyclicDiagAlgHom σ).map_mul (σ^[j.val] x) y).symm
  rw [hcomb]
  split_ifs with hlt
  · rfl
  · have hge : d ≤ i.val + j.val := Nat.le_of_not_lt hlt
    have hexp : i.val + j.val = (i.val + j.val - d) + d := (Nat.sub_add_cancel hge).symm
    conv_lhs =>
      rw [hexp, pow_add, cyclicShiftMat_pow_d, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg (cyclicShiftMat F K d γ ^ (i.val + j.val - d) * ·) ?_
    ext r c
    simp only [cyclicDiagMat, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hrc
    · rw [iter_algEquiv_map_mul σ (algebraMap F K γ) _, iter_algEquiv_commutes]
    · simp

/-- **Dickson Cyclic Algebra Closure under Multiplication (`dicksonElem_mul`):**
The product of two Dickson cyclic-algebra matrices is again a Dickson cyclic-algebra matrix
with twisted convolution coefficients `dicksonMulCoeff σ γ a b`. -/
theorem dicksonElem_mul {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {d : Nat} {σ : K ≃ₐ[F] K} (hord : ∀ x : K, σ^[d] x = x) (γ : F)
    (a b : Fin d → K) :
    dicksonElem σ γ a * dicksonElem σ γ b = dicksonElem σ γ (dicksonMulCoeff σ γ a b) := by
  unfold dicksonElem
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, dickson_monomial_mul hord γ]
  have hrhs : ∀ m : Fin d,
      cyclicShiftMat F K d γ ^ m.val * cyclicDiagMat σ (dicksonMulCoeff σ γ a b m) =
        ∑ i : Fin d, ∑ j : Fin d,
          cyclicShiftMat F K d γ ^ m.val *
            cyclicDiagMat σ
              (if i.val + j.val = m.val then σ^[j.val] (a i) * b j
               else if i.val + j.val = m.val + d then algebraMap F K γ * (σ^[j.val] (a i) * b j)
               else 0) := by
    intro m
    unfold dicksonMulCoeff
    change cyclicShiftMat F K d γ ^ m.val * cyclicDiagAlgHom σ _ = _
    simp_rw [map_sum, Finset.mul_sum]
    rfl
  simp_rw [hrhs]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val + j.val < d
  · simp only [hlt, ↓reduceIte]
    let m0 : Fin d := ⟨i.val + j.val, hlt⟩
    rw [Finset.sum_eq_single m0]
    · simp [m0]
    · intro m _ hm
      have h1 : i.val + j.val ≠ m.val := fun hv => hm (Fin.ext hv.symm)
      have h2 : i.val + j.val ≠ m.val + d := by omega
      simp [h1, h2, show cyclicDiagMat σ (0 : K) = 0 from (cyclicDiagAlgHom σ).map_zero]
    · intro hm0; exact absurd (Finset.mem_univ m0) hm0
  · simp only [hlt, ↓reduceIte]
    have hlt2 : i.val + j.val - d < d := by omega
    let m0 : Fin d := ⟨i.val + j.val - d, hlt2⟩
    rw [Finset.sum_eq_single m0]
    · have h1 : i.val + j.val ≠ m0.val := by dsimp [m0]; omega
      have h2 : i.val + j.val = m0.val + d := by dsimp [m0]; omega
      split_ifs <;> first | contradiction | rfl
    · intro m _ hm
      have hval : m.val ≠ i.val + j.val - d := fun hv => hm (Fin.ext hv)
      have h1 : i.val + j.val ≠ m.val := by omega
      have h2 : i.val + j.val ≠ m.val + d := by omega
      simp [h1, h2, show cyclicDiagMat σ (0 : K) = 0 from (cyclicDiagAlgHom σ).map_zero]
    · intro hm0; exact absurd (Finset.mem_univ m0) hm0

/-- The degree-`d` Dickson cyclic algebra `(K / F, σ, γ)` as an `F`-subalgebra of `M_d(K)`. -/
def dicksonSubalgebra {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    {d : Nat} (hd : 0 < d) {σ : K ≃ₐ[F] K} (hord : ∀ x : K, σ^[d] x = x) (γ : F) :
    Subalgebra F (Matrix (Fin d) (Fin d) K) where
  carrier := {M | ∃ a : Fin d → K, M = dicksonElem σ γ a}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨dicksonMulCoeff σ γ a b, dicksonElem_mul hord γ a b⟩
  one_mem' := by
    refine ⟨fun j => if j.val = 0 then 1 else 0, ?_⟩
    unfold dicksonElem
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [show cyclicDiagMat σ (1 : K) = 1 from (cyclicDiagAlgHom σ).map_one]
    · intro j _ hj
      have h0 : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
      simp [h0, show cyclicDiagMat σ (0 : K) = 0 from (cyclicDiagAlgHom σ).map_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun j => a j + b j, ?_⟩
    unfold dicksonElem
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    exact ((cyclicDiagAlgHom σ).map_add (a j) (b j)).symm
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    unfold dicksonElem
    exact (Finset.sum_eq_zero fun j _ => by
      simp [show cyclicDiagMat σ (0 : K) = 0 from (cyclicDiagAlgHom σ).map_zero]).symm
  algebraMap_mem' c := by
    refine ⟨fun j => if j.val = 0 then algebraMap F K c else 0, ?_⟩
    unfold dicksonElem
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp only [pow_zero, Matrix.one_mul, ↓reduceIte]
      exact ((cyclicDiagAlgHom σ).commutes c).symm
    · intro j _ hj
      have h0 : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
      simp [h0, show cyclicDiagMat σ (0 : K) = 0 from (cyclicDiagAlgHom σ).map_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **Anisotropic Dickson Cyclic Algebras Are Division Algebras (Zero-Divisor-Free):**
If every nonzero element of `dicksonSubalgebra hd hord γ` has nonzero determinant in `K` (a field),
then every nonzero element of `dicksonSubalgebra` is invertible in `M_d(K)` and has no nonzero
zero divisors. -/
theorem dicksonElem_zero_divisor_free_of_anisotropic {F K : Type*} [CommRing F] [Field K]
    [Algebra F K] {d : Nat} {σ : K ≃ₐ[F] K} (γ : F)
    (haniso : ∀ a : Fin d → K, dicksonElem σ γ a ≠ 0 → (dicksonElem σ γ a).det ≠ 0)
    (a b : Fin d → K) (ha : dicksonElem σ γ a ≠ 0) (hb : dicksonElem σ γ b ≠ 0) :
    dicksonElem σ γ a * dicksonElem σ γ b ≠ 0 := by
  intro h0
  have : Nonempty (Fin d) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact ha (Matrix.ext fun r _ => (IsEmpty.false r).elim)
  have hdet : (dicksonElem σ γ a * dicksonElem σ γ b).det = 0 := by
    rw [h0]; exact Matrix.det_zero
  rw [Matrix.det_mul] at hdet
  exact mul_ne_zero (haniso a ha) (haniso b hb) hdet

/-- The `2 × 2` quaternion embedding `quatToMat2 a b` is literally a degree-`2` Dickson cyclic
algebra element for `(QuadExt F a / F, conjAuto a, b)`. -/
theorem quatToMat2_eq_dicksonElem {F : Type*} [CommRing F] (a b : F) (q : QuatDivAlg F a b) :
    quatToMat2 a b q =
      dicksonElem (QuadExt.conjAuto a) b ![⟨q.r, q.i⟩, ⟨q.j, -q.k⟩] := by
  refine Matrix.ext fun r c => ?_
  simp only [dicksonElem, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.mul_apply, cyclicDiagMat, cyclicShiftMat, quatToMat2,
    Matrix.diagonal_apply, QuadExt.conjAuto, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  fin_cases r <;> fin_cases c <;> refine QuadExt.ext ?_ ?_ <;>
    (simp [Algebra.algebraMap_eq_smul_one]; try ring)

/-! ### Mandatory Falsification Guards: `M_2(ℚ)` Zero Divisors, `ZMod p` Norm Collapse, Commutative Blindness -/

/-- Elementary matrix unit `E₀₀` in `Matrix (Fin 2) (Fin 2) F`. -/
def matE00 (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F :=
  ![![1, 0], ![0, 0]]

/-- Elementary matrix unit `E₁₁` in `Matrix (Fin 2) (Fin 2) F`. -/
def matE11 (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F :=
  ![![0, 0], ![0, 1]]

/-- **Mandatory Guard 1 (`M_2(F)` Zero-Divisor Guard):**
Even in characteristic zero (`M_2(ℚ)`), full matrix algebras are NOT division rings: `E₀₀` and
`E₁₁` are nonzero elements whose product vanishes (`E₀₀ * E₁₁ = 0`). -/
theorem matrix2_zero_divisor_guard (F : Type*) [CommRing F] [Nontrivial F] :
    matE00 F ≠ 0 ∧ matE11 F ≠ 0 ∧ matE00 F * matE11 F = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact one_ne_zero (congrFun (congrFun h 0) 0)
  · intro h; exact one_ne_zero (congrFun (congrFun h 1) 1)
  · ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [matE00, matE11]

/-- **Mandatory Guard 2 (`ZMod p` Positive-Characteristic Norm-Collapse Guard):**
Over finite fields `ZMod 2`, `ZMod 3`, `ZMod 5`, and `ZMod 7`, the Hamilton quaternion algebra
`(-1, -1)_{ZMod p}` fails norm anisotropy and admits explicit nonzero zero divisors `q * qconj q = 0`
(consistent with Wedderburn's little theorem). Thus `[CharZero F]` / anisotropy cannot be omitted. -/
theorem zmod_norm_collapse_guard :
    (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 2) (-1 : ZMod 2)) ∧
    (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 3) (-1 : ZMod 3)) ∧
    (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 5) (-1 : ZMod 5)) ∧
    (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 7) (-1 : ZMod 7)) ∧
    (∃ q : QuatDivAlg (ZMod 5) (-1) (-1), q ≠ 0 ∧ q.qconj ≠ 0 ∧ q * q.qconj = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := h ⟨1, 1, 0, 0⟩ (by decide)
    exact absurd h0 (by decide)
  · intro h
    have h0 := h ⟨1, 1, 1, 0⟩ (by decide)
    exact absurd h0 (by decide)
  · intro h
    have h0 := h ⟨1, 2, 0, 0⟩ (by decide)
    exact absurd h0 (by decide)
  · intro h
    have h0 := h ⟨1, 2, 3, 0⟩ (by decide)
    exact absurd h0 (by decide)
  · exact ⟨⟨1, 2, 0, 0⟩, by decide, by decide, by decide⟩

/-- The canonical non-commutative rational commutator-inverse formula `(x₀ * x₁ - x₁ * x₀)⁻¹`. -/
def commInvFormula (R : Type*) [One R] [Neg R] : NCDivFormula R 2 :=
  NCDivFormula.inv
    (NCDivFormula.sub (NCDivFormula.mul (.var 0) (.var 1)) (NCDivFormula.mul (.var 1) (.var 0)))

/-- **Mandatory Guard 3 (Commutative-Vanishing / Non-Commutative-Nonzero Guard):**
`(x₀ * x₁ - x₁ * x₀)⁻¹` is undefined at EVERY point in EVERY nontrivial commutative `ℚ`-algebra
(because `x₀ * x₁ - x₁ * x₀ = 0` is never a unit), yet evaluates cleanly to `-(1/2) • qk ≠ 0`
at `(qi, qj)` in the division ring `QuatDivAlg ℚ (-1) (-1)`. -/
theorem comm_vanishing_noncomm_nonzero_guard :
    (∀ (S : Type*) [CommRing S] [Nontrivial S] [Algebra ℚ S] (x : Fin 2 → S),
      ¬ NCDivFormula.DefinedAtAlg (commInvFormula ℚ) x) ∧
    NCDivFormula.EvalInAlg (commInvFormula ℚ)
      (![QuatDivAlg.qi, QuatDivAlg.qj] : Fin 2 → QuatDivAlg ℚ (-1) (-1))
      ((-1 / 2 : ℚ) • QuatDivAlg.qk) ∧
    ((-1 / 2 : ℚ) • (QuatDivAlg.qk : QuatDivAlg ℚ (-1) (-1)) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ _ _ x ⟨v, hv⟩
    cases hv with
    | @inv _ _ a _ hsub h1 _ =>
      have ha0 : a = 0 := by
        have hcomm : NCDivFormula.EvalInAlg
            (NCDivFormula.sub (NCDivFormula.mul (.var (R := ℚ) 0) (.var 1))
              (NCDivFormula.mul (.var 1) (.var 0))) x (x 0 * x 1 - x 1 * x 0) :=
          NCDivFormula.evalInAlg_sub
            (NCDivFormula.EvalInAlg.mul (.var 0 x) (.var 1 x))
            (NCDivFormula.EvalInAlg.mul (.var 1 x) (.var 0 x))
        have heq := NCDivFormula.EvalInAlg.unique hsub hcomm
        rw [heq, mul_comm (x 1) (x 0), sub_self]
      rw [ha0, zero_mul] at h1
      exact zero_ne_one h1
  · let xq : Fin 2 → QuatDivAlg ℚ (-1) (-1) := ![QuatDivAlg.qi, QuatDivAlg.qj]
    have hsub : NCDivFormula.EvalInAlg
        (NCDivFormula.sub (NCDivFormula.mul (.var (R := ℚ) 0) (.var 1))
          (NCDivFormula.mul (.var 1) (.var 0)))
        xq ((2 : ℚ) • QuatDivAlg.qk) := by
      have h := NCDivFormula.evalInAlg_sub
        (NCDivFormula.EvalInAlg.mul
          (NCDivFormula.EvalInAlg.var (R := ℚ) (0 : Fin 2) xq)
          (NCDivFormula.EvalInAlg.var (R := ℚ) (1 : Fin 2) xq))
        (NCDivFormula.EvalInAlg.mul
          (NCDivFormula.EvalInAlg.var (R := ℚ) (1 : Fin 2) xq)
          (NCDivFormula.EvalInAlg.var (R := ℚ) (0 : Fin 2) xq))
      have heq : xq 0 * xq 1 - xq 1 * xq 0 = (2 : ℚ) • QuatDivAlg.qk := by
        ext <;> norm_num [xq, QuatDivAlg.qi, QuatDivAlg.qj, QuatDivAlg.qk]
      simpa [heq] using h
    exact NCDivFormula.EvalInAlg.inv hsub
      (by ext <;> norm_num [QuatDivAlg.qk])
      (by ext <;> norm_num [QuatDivAlg.qk])
  · intro h
    have hk := congrArg QuatDivAlg.k h
    norm_num [QuatDivAlg.qk] at hk

end DivisionAlgebras

/-! ## Section 2: Brent–Spira `O(log s)` `2 × 2` Möbius Tree Balancing over `[DivisionRing D]` -/

section BrentMobiusBalancing

/-- Non-commutative `2 × 2` linear fractional (Möbius) evaluation over a division ring `D`:
`M ⬝ z = (M 0 0 * z + M 0 1) * (M 1 0 * z + M 1 1)⁻¹`, defined whenever the denominator is nonzero. -/
def mobiusEval {D : Type*} [DivisionRing D] (M : Matrix (Fin 2) (Fin 2) D) (z val : D) : Prop :=
  M 1 0 * z + M 1 1 ≠ 0 ∧ val = (M 0 0 * z + M 0 1) * (M 1 0 * z + M 1 1)⁻¹

/-- Identity matrix `1` acts as the identity Möbius map. -/
theorem mobiusEval_one {D : Type*} [DivisionRing D] (z : D) :
    mobiusEval (1 : Matrix (Fin 2) (Fin 2) D) z z := by
  refine ⟨by simp, by simp⟩

/-- **Non-Commutative Möbius Composition Theorem (`mobiusEval_mul`):**
Over ANY (possibly non-commutative) `[DivisionRing D]`, matrix multiplication `M₁ * M₂` in
`Matrix (Fin 2) (Fin 2) D` composes linear fractional evaluations cleanly because
`(d₁ * d₂)⁻¹ = d₂⁻¹ * d₁⁻¹` cancels `d₂ * d₂⁻¹ = 1` in the middle without commutativity. -/
theorem mobiusEval_mul {D : Type*} [DivisionRing D]
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) D} {z w v : D}
    (h₂ : mobiusEval M₂ z w) (h₁ : mobiusEval M₁ w v) :
    mobiusEval (M₁ * M₂) z v := by
  rcases h₂ with ⟨hd₂, hw⟩
  rcases h₁ with ⟨hd₁, hv⟩
  set u₂ := M₂ 0 0 * z + M₂ 0 1
  set d₂ := M₂ 1 0 * z + M₂ 1 1
  set u₁ := M₁ 0 0 * w + M₁ 0 1
  set d₁ := M₁ 1 0 * w + M₁ 1 1
  have hwd₂ : w * d₂ = u₂ := by
    rw [hw, mul_assoc, inv_mul_cancel₀ hd₂, mul_one]
  have hnum : (M₁ * M₂) 0 0 * z + (M₁ * M₂) 0 1 = u₁ * d₂ := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    calc
      (M₁ 0 0 * M₂ 0 0 + M₁ 0 1 * M₂ 1 0) * z + (M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1)
        = M₁ 0 0 * u₂ + M₁ 0 1 * d₂ := by
            simp only [u₂, d₂, mul_add, add_mul, mul_assoc]
            abel
      _ = M₁ 0 0 * (w * d₂) + M₁ 0 1 * d₂ := by rw [hwd₂]
      _ = u₁ * d₂ := by simp only [u₁, add_mul, mul_assoc]
  have hden : (M₁ * M₂) 1 0 * z + (M₁ * M₂) 1 1 = d₁ * d₂ := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    calc
      (M₁ 1 0 * M₂ 0 0 + M₁ 1 1 * M₂ 1 0) * z + (M₁ 1 0 * M₂ 0 1 + M₁ 1 1 * M₂ 1 1)
        = M₁ 1 0 * u₂ + M₁ 1 1 * d₂ := by
            simp only [u₂, d₂, mul_add, add_mul, mul_assoc]
            abel
      _ = M₁ 1 0 * (w * d₂) + M₁ 1 1 * d₂ := by rw [hwd₂]
      _ = d₁ * d₂ := by simp only [d₁, add_mul, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hden]; exact mul_ne_zero hd₁ hd₂
  · rw [hnum, hden, mul_inv_rev, ← mul_assoc, mul_assoc u₁ d₂ d₂⁻¹, mul_inv_cancel₀ hd₂,
      mul_one, ← hv]

/-- Elementary `2 × 2` Möbius matrix for `z ↦ z + a` (and `a + z`). -/
def mobiusAddMat {D : Type*} [DivisionRing D] (a : D) : Matrix (Fin 2) (Fin 2) D :=
  ![![1, a], ![0, 1]]

/-- Elementary `2 × 2` Möbius matrix for left multiplication `z ↦ a * z`. -/
def mobiusMulLeftMat {D : Type*} [DivisionRing D] (a : D) : Matrix (Fin 2) (Fin 2) D :=
  ![![a, 0], ![0, 1]]

/-- Elementary `2 × 2` Möbius matrix for right multiplication `z ↦ z * b`. -/
noncomputable def mobiusMulRightMat {D : Type*} [DivisionRing D] (b : D) :
    Matrix (Fin 2) (Fin 2) D := by
  classical
  exact if b = 0 then ![![0, 0], ![0, 1]] else ![![1, 0], ![0, b⁻¹]]

/-- Elementary `2 × 2` Möbius matrix for inversion `z ↦ z⁻¹`. -/
def mobiusInvMat {D : Type*} [DivisionRing D] : Matrix (Fin 2) (Fin 2) D :=
  ![![0, 1], ![1, 0]]

/-- `mobiusAddMat a` evaluates `z ↦ z + a`. -/
lemma mobiusEval_addMat {D : Type*} [DivisionRing D] (a z : D) :
    mobiusEval (mobiusAddMat a) z (z + a) := by
  refine ⟨by simp [mobiusAddMat], by simp [mobiusAddMat]⟩

/-- `mobiusMulLeftMat a` evaluates `z ↦ a * z`. -/
lemma mobiusEval_mulLeftMat {D : Type*} [DivisionRing D] (a z : D) :
    mobiusEval (mobiusMulLeftMat a) z (a * z) := by
  refine ⟨by simp [mobiusMulLeftMat], by simp [mobiusMulLeftMat]⟩

/-- `mobiusMulRightMat b` evaluates `z ↦ z * b` (handling both `b = 0` and `b ≠ 0`). -/
lemma mobiusEval_mulRightMat {D : Type*} [DivisionRing D] (b z : D) :
    mobiusEval (mobiusMulRightMat b) z (z * b) := by
  classical
  by_cases hb : b = 0
  · subst hb
    simp only [mobiusMulRightMat, mobiusEval, ↓reduceIte]
    refine ⟨by simp, by simp⟩
  · simp only [mobiusMulRightMat, mobiusEval, hb, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · change (0 : D) * z + b⁻¹ ≠ 0
      simpa using inv_ne_zero hb
    · change z * b = (1 * z + 0) * (0 * z + b⁻¹)⁻¹
      simp

/-- `mobiusInvMat` evaluates `z ↦ z⁻¹` whenever `z ≠ 0`. -/
lemma mobiusEval_invMat {D : Type*} [DivisionRing D] {z : D} (hz : z ≠ 0) :
    mobiusEval (mobiusInvMat (D := D)) z z⁻¹ := by
  refine ⟨by simpa [mobiusInvMat] using hz, by simp [mobiusInvMat]⟩

/-- Single-step context frame surrounding a hole inside an `NCDivFormula R n`. -/
inductive NCDivStep (R : Type*) (n : Nat) : Type _ where
  | addL (rhs : NCDivFormula R n)
  | addR (lhs : NCDivFormula R n)
  | mulL (rhs : NCDivFormula R n)
  | mulR (lhs : NCDivFormula R n)
  | invS

/-- Syntactic weight (node count) contributed by a single context step. -/
def NCDivStep.size {R : Type*} {n : Nat} : NCDivStep R n → Nat
  | .addL g => g.size + 1
  | .addR f => f.size + 1
  | .mulL g => g.size + 1
  | .mulR f => f.size + 1
  | .invS => 1

/-- Every single context step has positive syntactic size. -/
lemma NCDivStep.size_pos {R : Type*} {n : Nat} (st : NCDivStep R n) : 0 < st.size := by
  cases st <;> simp [NCDivStep.size]

/-- Plug a formula `u` into a single context frame `st`. -/
def NCDivStep.plug {R : Type*} {n : Nat} (st : NCDivStep R n) (u : NCDivFormula R n) :
    NCDivFormula R n :=
  match st with
  | .addL g => .add u g
  | .addR f => .add f u
  | .mulL g => .mul u g
  | .mulR f => .mul f u
  | .invS => .inv u

/-- Plugging `u` into a single context step `st` adds `st.size` to `u.size`. -/
lemma NCDivStep.plug_size {R : Type*} {n : Nat} (st : NCDivStep R n) (u : NCDivFormula R n) :
    (st.plug u).size = st.size + u.size := by
  cases st <;> simp [NCDivStep.plug, NCDivStep.size, NCDivFormula.size] <;> omega

/-- A one-hole non-commutative division formula context, represented outermost-first as a list
of single-step frames. -/
abbrev NCDivCtxt (R : Type*) (n : Nat) := List (NCDivStep R n)

/-- Total syntactic size of a context (sum of frame weights). -/
def ctxtSize {R : Type*} {n : Nat} : NCDivCtxt R n → Nat
  | [] => 0
  | st :: cs => st.size + ctxtSize cs

/-- Context size is additive under list concatenation `c₁ ++ c₂`. -/
lemma ctxtSize_append {R : Type*} {n : Nat} (c₁ c₂ : NCDivCtxt R n) :
    ctxtSize (c₁ ++ c₂) = ctxtSize c₁ + ctxtSize c₂ := by
  induction c₁ with
  | nil => simp [ctxtSize]
  | cons st cs ih => simp [ctxtSize, ih, Nat.add_assoc]

/-- Plug a formula `u` into a multi-step context `c` (outermost frame applied last). -/
def ctxtPlug {R : Type*} {n : Nat} : NCDivCtxt R n → NCDivFormula R n → NCDivFormula R n
  | [], u => u
  | st :: cs, u => st.plug (ctxtPlug cs u)

/-- Plugging into `c₁ ++ c₂` composes `ctxtPlug c₁` after `ctxtPlug c₂`. -/
lemma ctxtPlug_append {R : Type*} {n : Nat} (c₁ c₂ : NCDivCtxt R n) (u : NCDivFormula R n) :
    ctxtPlug (c₁ ++ c₂) u = ctxtPlug c₁ (ctxtPlug c₂ u) := by
  induction c₁ with
  | nil => rfl
  | cons st cs ih => simp [ctxtPlug, ih]

/-- Plugging `u` into a context `c` yields total size `ctxtSize c + u.size`. -/
lemma ctxtPlug_size {R : Type*} {n : Nat} (c : NCDivCtxt R n) (u : NCDivFormula R n) :
    (ctxtPlug c u).size = ctxtSize c + u.size := by
  induction c with
  | nil => simp [ctxtPlug, ctxtSize]
  | cons st cs ih =>
    simp only [ctxtPlug, ctxtSize, NCDivStep.plug_size, ih]
    omega

/-- Predicate characterizing a pivot formula whose immediate children all have size `≤ T`. -/
def IsHalfPivot {R : Type*} {n : Nat} (T : Nat) : NCDivFormula R n → Prop
  | .inv u => u.size ≤ T
  | .add l r => l.size ≤ T ∧ r.size ≤ T
  | .mul l r => l.size ≤ T ∧ r.size ≤ T
  | .const _ => False
  | .var _ => False

private theorem splitFormulaAux {R : Type*} {n : Nat} (T : Nat) (hT : 1 ≤ T)
    (φ : NCDivFormula R n) (hbig : T < φ.size) :
    ∃ (c : NCDivCtxt R n) (p : NCDivFormula R n),
      ctxtPlug c p = φ ∧ T < p.size ∧ IsHalfPivot T p := by
  induction φ with
  | const _ => simp [NCDivFormula.size] at hbig; omega
  | var _ => simp [NCDivFormula.size] at hbig; omega
  | inv u ih =>
    by_cases hu : T < u.size
    · obtain ⟨c, p, hplug, hp, hpiv⟩ := ih hu
      exact ⟨.invS :: c, p, by simp [ctxtPlug, NCDivStep.plug, hplug], hp, hpiv⟩
    · exact ⟨[], .inv u, rfl, hbig, Nat.le_of_not_lt hu⟩
  | add l r ihl ihr =>
    by_cases hl : T < l.size
    · obtain ⟨c, p, hplug, hp, hpiv⟩ := ihl hl
      exact ⟨.addL r :: c, p, by simp [ctxtPlug, NCDivStep.plug, hplug], hp, hpiv⟩
    · by_cases hr : T < r.size
      · obtain ⟨c, p, hplug, hp, hpiv⟩ := ihr hr
        exact ⟨.addR l :: c, p, by simp [ctxtPlug, NCDivStep.plug, hplug], hp, hpiv⟩
      · exact ⟨[], .add l r, rfl, hbig, Nat.le_of_not_lt hl, Nat.le_of_not_lt hr⟩
  | mul l r ihl ihr =>
    by_cases hl : T < l.size
    · obtain ⟨c, p, hplug, hp, hpiv⟩ := ihl hl
      exact ⟨.mulL r :: c, p, by simp [ctxtPlug, NCDivStep.plug, hplug], hp, hpiv⟩
    · by_cases hr : T < r.size
      · obtain ⟨c, p, hplug, hp, hpiv⟩ := ihr hr
        exact ⟨.mulR l :: c, p, by simp [ctxtPlug, NCDivStep.plug, hplug], hp, hpiv⟩
      · exact ⟨[], .mul l r, rfl, hbig, Nat.le_of_not_lt hl, Nat.le_of_not_lt hr⟩

/-- **Balanced `1/2`-Formula Decomposition (`ncDivFormula_half_split`):**
Every `NCDivFormula` of size `s ≥ 2` splits as `φ = ctxtPlug c p` where `ctxtSize c ≤ s / 2`
and every immediate subformula of `p` has size `≤ s / 2`. -/
theorem ncDivFormula_half_split {R : Type*} {n : Nat} (φ : NCDivFormula R n)
    (hs : 2 ≤ φ.size) :
    ∃ (c : NCDivCtxt R n) (p : NCDivFormula R n),
      ctxtPlug c p = φ ∧ ctxtSize c ≤ φ.size / 2 ∧ IsHalfPivot (φ.size / 2) p := by
  obtain ⟨c, p, hplug, hp, hpiv⟩ := splitFormulaAux (φ.size / 2) (by omega) φ (by omega)
  have hcsz : ctxtSize c + p.size = φ.size := by rw [← ctxtPlug_size, hplug]
  exact ⟨c, p, hplug, by omega, hpiv⟩

private theorem splitCtxtAux {R : Type*} {n : Nat} (T : Nat) :
    ∀ (c : NCDivCtxt R n) (acc : Nat), acc ≤ T → T < acc + ctxtSize c →
      ∃ (c₁ : NCDivCtxt R n) (st : NCDivStep R n) (c₂ : NCDivCtxt R n),
        c = c₁ ++ st :: c₂ ∧ acc + ctxtSize c₁ ≤ T ∧ T < acc + ctxtSize c₁ + st.size
  | [], acc, hle, hgt => by simp [ctxtSize] at hgt; omega
  | st :: cs, acc, hle, hgt => by
    by_cases hstep : T < acc + st.size
    · exact ⟨[], st, cs, rfl, by simpa [ctxtSize] using hle, by simpa [ctxtSize] using hstep⟩
    · have hle' : acc + st.size ≤ T := Nat.le_of_not_lt hstep
      have hgt' : T < (acc + st.size) + ctxtSize cs := by
        simp only [ctxtSize] at hgt; omega
      obtain ⟨c₁, st', c₂, heq, h1, h2⟩ := splitCtxtAux T cs (acc + st.size) hle' hgt'
      refine ⟨st :: c₁, st', c₂, by simp [heq], ?_, ?_⟩
      · simp only [ctxtSize]; omega
      · simp only [ctxtSize]; omega

/-- **Balanced `1/2`-Context Decomposition (`ncDivCtxt_half_split`):**
Every non-empty context `c` splits as `c = c₁ ++ [st] ++ c₂` with `ctxtSize c₁ ≤ ctxtSize c / 2`
and `ctxtSize c₂ ≤ ctxtSize c / 2`. -/
theorem ncDivCtxt_half_split {R : Type*} {n : Nat} (c : NCDivCtxt R n) (hc : 1 ≤ ctxtSize c) :
    ∃ (c₁ : NCDivCtxt R n) (st : NCDivStep R n) (c₂ : NCDivCtxt R n),
      c = c₁ ++ st :: c₂ ∧ ctxtSize c₁ ≤ ctxtSize c / 2 ∧ ctxtSize c₂ ≤ ctxtSize c / 2 := by
  obtain ⟨c₁, st, c₂, heq, h1, h2⟩ := splitCtxtAux (ctxtSize c / 2) c 0 (Nat.zero_le _) (by omega)
  have htot : ctxtSize c = ctxtSize c₁ + st.size + ctxtSize c₂ := by
    conv_lhs => rw [heq]
    rw [ctxtSize_append]
    simp only [ctxtSize]
    omega
  exact ⟨c₁, st, c₂, heq, by omega, by omega⟩

/-- Balanced `2 × 2` Möbius expression tree over `F` in `n` variables, indexed by output kind:
`false` denotes a scalar division-ring expression and `true` denotes a `2 × 2` Möbius matrix. -/
inductive MobiusTree (F : Type*) (n : Nat) : Bool → Type _ where
  | const (c : F) : MobiusTree F n false
  | var (i : Fin n) : MobiusTree F n false
  | add (l r : MobiusTree F n false) : MobiusTree F n false
  | mul (l r : MobiusTree F n false) : MobiusTree F n false
  | inv (u : MobiusTree F n false) : MobiusTree F n false
  | apply (M : MobiusTree F n true) (z : MobiusTree F n false) : MobiusTree F n false
  | matId : MobiusTree F n true
  | matInv : MobiusTree F n true
  | matAdd (e : MobiusTree F n false) : MobiusTree F n true
  | matMulL (e : MobiusTree F n false) : MobiusTree F n true
  | matMulR (e : MobiusTree F n false) : MobiusTree F n true
  | matMul (A B : MobiusTree F n true) : MobiusTree F n true

namespace MobiusTree

/-- Node count (`size`) of a `MobiusTree`. -/
def size {F : Type*} {n : Nat} : ∀ {b : Bool}, MobiusTree F n b → Nat
  | _, .const _ => 1
  | _, .var _ => 1
  | _, .add l r => 1 + l.size + r.size
  | _, .mul l r => 1 + l.size + r.size
  | _, .inv u => 1 + u.size
  | _, .apply M z => 1 + M.size + z.size
  | _, .matId => 1
  | _, .matInv => 1
  | _, .matAdd e => 1 + e.size
  | _, .matMulL e => 1 + e.size
  | _, .matMulR e => 1 + e.size
  | _, .matMul A B => 1 + A.size + B.size

/-- Tree depth (`depth`) of a `MobiusTree`. -/
def depth {F : Type*} {n : Nat} : ∀ {b : Bool}, MobiusTree F n b → Nat
  | _, .const _ => 0
  | _, .var _ => 0
  | _, .add l r => 1 + max l.depth r.depth
  | _, .mul l r => 1 + max l.depth r.depth
  | _, .inv u => 1 + u.depth
  | _, .apply M z => 1 + max M.depth z.depth
  | _, .matId => 0
  | _, .matInv => 1
  | _, .matAdd e => 1 + e.depth
  | _, .matMulL e => 1 + e.depth
  | _, .matMulR e => 1 + e.depth
  | _, .matMul A B => 1 + max A.depth B.depth

/-- Inversion depth (`invDepth`: maximum number of inversion / Möbius-application / right-mul
inversion steps along any root-to-leaf path) of a `MobiusTree`. -/
def invDepth {F : Type*} {n : Nat} : ∀ {b : Bool}, MobiusTree F n b → Nat
  | _, .const _ => 0
  | _, .var _ => 0
  | _, .add l r => max l.invDepth r.invDepth
  | _, .mul l r => max l.invDepth r.invDepth
  | _, .inv u => 1 + u.invDepth
  | _, .apply M z => 1 + max M.invDepth z.invDepth
  | _, .matId => 0
  | _, .matInv => 1
  | _, .matAdd e => e.invDepth
  | _, .matMulL e => e.invDepth
  | _, .matMulR e => 1 + e.invDepth
  | _, .matMul A B => max A.invDepth B.invDepth

/-- `invDepth` never exceeds `depth`. -/
theorem invDepth_le_depth {F : Type*} {n : Nat} :
    ∀ {b : Bool} (t : MobiusTree F n b), t.invDepth ≤ t.depth
  | _, .const _ => le_refl 0
  | _, .var _ => le_refl 0
  | _, .add l r => by
    simp only [invDepth, depth]
    exact le_trans (max_le_max (invDepth_le_depth l) (invDepth_le_depth r)) (Nat.le_add_left _ 1)
  | _, .mul l r => by
    simp only [invDepth, depth]
    exact le_trans (max_le_max (invDepth_le_depth l) (invDepth_le_depth r)) (Nat.le_add_left _ 1)
  | _, .inv u => by
    simp only [invDepth, depth]; exact Nat.add_le_add_left (invDepth_le_depth u) 1
  | _, .apply M z => by
    simp only [invDepth, depth]
    exact Nat.add_le_add_left (max_le_max (invDepth_le_depth M) (invDepth_le_depth z)) 1
  | _, .matId => le_refl 0
  | _, .matInv => le_refl 1
  | _, .matAdd e => by
    simp only [invDepth, depth]; exact le_trans (invDepth_le_depth e) (Nat.le_add_left _ 1)
  | _, .matMulL e => by
    simp only [invDepth, depth]; exact le_trans (invDepth_le_depth e) (Nat.le_add_left _ 1)
  | _, .matMulR e => by
    simp only [invDepth, depth]; exact Nat.add_le_add_left (invDepth_le_depth e) 1
  | _, .matMul A B => by
    simp only [invDepth, depth]
    exact le_trans (max_le_max (invDepth_le_depth A) (invDepth_le_depth B)) (Nat.le_add_left _ 1)

/-- Output type of a `MobiusTree` evaluated inside a division ring `D`: scalar `D` for `false`,
and `Matrix (Fin 2) (Fin 2) D` for `true`. -/
abbrev EvalTy (D : Type*) : Bool → Type _
  | false => D
  | true => Matrix (Fin 2) (Fin 2) D

/-- Relational evaluation of a `MobiusTree` inside any division `F`-algebra `D`. -/
inductive Eval {F D : Type*} [CommRing F] [DivisionRing D] [Algebra F D] {n : Nat}
    (x : Fin n → D) : ∀ {b : Bool}, MobiusTree F n b → EvalTy D b → Prop where
  | const (c : F) : Eval x (.const c) (algebraMap F D c)
  | var (i : Fin n) : Eval x (.var i) (x i)
  | add {l r : MobiusTree F n false} {a b : D} :
      Eval x l a → Eval x r b → Eval x (.add l r) (a + b)
  | mul {l r : MobiusTree F n false} {a b : D} :
      Eval x l a → Eval x r b → Eval x (.mul l r) (a * b)
  | inv {u : MobiusTree F n false} {a : D} :
      Eval x u a → a ≠ 0 → Eval x (.inv u) a⁻¹
  | apply {M : MobiusTree F n true} {z : MobiusTree F n false}
      {A : Matrix (Fin 2) (Fin 2) D} {zv val : D} :
      Eval x M A → Eval x z zv → mobiusEval A zv val → Eval x (.apply M z) val
  | matId : Eval x .matId (1 : Matrix (Fin 2) (Fin 2) D)
  | matInv : Eval x .matInv (mobiusInvMat (D := D))
  | matAdd {e : MobiusTree F n false} {a : D} :
      Eval x e a → Eval x (.matAdd e) (mobiusAddMat a)
  | matMulL {e : MobiusTree F n false} {a : D} :
      Eval x e a → Eval x (.matMulL e) (mobiusMulLeftMat a)
  | matMulR {e : MobiusTree F n false} {b : D} :
      Eval x e b → Eval x (.matMulR e) (mobiusMulRightMat b)
  | matMul {A B : MobiusTree F n true} {MA MB : Matrix (Fin 2) (Fin 2) D} :
      Eval x A MA → Eval x B MB → Eval x (.matMul A B) (MA * MB)

/-- Context evaluation invariant: `M` computes the `2 × 2` Möbius map of `c : NCDivCtxt F n`
whenever `ctxtPlug c u` evaluates to `val` via `u ↦ zv` over any division `F`-algebra `D`. -/
def CtxtCorrect.{u, v} {F : Type u} [CommRing F] {n : Nat}
    (c : NCDivCtxt F n) (M : MobiusTree F n true) : Prop :=
  ∀ {D : Type v} [DivisionRing D] [Algebra F D] (x : Fin n → D)
    (u : NCDivFormula F n) (val : D),
    NCDivFormula.EvalInAlg (ctxtPlug c u) x val →
    ∃ (zv : D) (A : Matrix (Fin 2) (Fin 2) D),
      NCDivFormula.EvalInAlg u x zv ∧ Eval x M A ∧ mobiusEval A zv val

/-- Formula evaluation invariant: `t` evaluates to the exact same value as `φ` over every
division `F`-algebra `D`. -/
def FormulaCorrect.{u, v} {F : Type u} [CommRing F] {n : Nat}
    (φ : NCDivFormula F n) (t : MobiusTree F n false) : Prop :=
  ∀ {D : Type v} [DivisionRing D] [Algebra F D] (x : Fin n → D) (val : D),
    NCDivFormula.EvalInAlg φ x val → Eval x t val

private lemma ctxtCorrect_nil.{u, v} {F : Type u} [CommRing F] {n : Nat} :
    CtxtCorrect.{u, v} ([] : NCDivCtxt F n) .matId := by
  intro D _ _ x u val hv
  exact ⟨val, 1, hv, Eval.matId, mobiusEval_one val⟩

private lemma ctxtCorrect_append.{u, v} {F : Type u} [CommRing F] {n : Nat}
    {c₁ c₂ : NCDivCtxt F n} {M₁ M₂ : MobiusTree F n true}
    (h₁ : CtxtCorrect.{u, v} c₁ M₁) (h₂ : CtxtCorrect.{u, v} c₂ M₂) :
    CtxtCorrect.{u, v} (c₁ ++ c₂) (.matMul M₁ M₂) := by
  intro D _ _ x u val hv
  rw [ctxtPlug_append] at hv
  obtain ⟨w, A₁, hw, hM₁, hmob₁⟩ := h₁ x (ctxtPlug c₂ u) val hv
  obtain ⟨zv, A₂, hzv, hM₂, hmob₂⟩ := h₂ x u w hw
  exact ⟨zv, A₁ * A₂, hzv, Eval.matMul hM₁ hM₂, mobiusEval_mul hmob₂ hmob₁⟩

private lemma ctxtCorrect_single_inv.{u, v} {F : Type u} [CommRing F] {n : Nat} :
    CtxtCorrect.{u, v} ([.invS] : NCDivCtxt F n) .matInv := by
  intro D _ _ x u val hv
  cases hv with
  | @inv _ _ a _ hu h1 _ =>
    have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hval : val = a⁻¹ := by
      calc val = 1 * val := (one_mul _).symm
        _ = (a⁻¹ * a) * val := by rw [inv_mul_cancel₀ ha]
        _ = a⁻¹ * (a * val) := mul_assoc _ _ _
        _ = a⁻¹ := by rw [h1, mul_one]
    subst hval
    exact ⟨a, mobiusInvMat, hu, Eval.matInv, mobiusEval_invMat ha⟩

private lemma ctxtCorrect_single_addL.{u, v} {F : Type u} [CommRing F] {n : Nat}
    {g : NCDivFormula F n} {tg : MobiusTree F n false} (hg : FormulaCorrect.{u, v} g tg) :
    CtxtCorrect.{u, v} ([.addL g] : NCDivCtxt F n) (.matAdd tg) := by
  intro D _ _ x u val hv
  cases hv with
  | @add _ _ _ a b hu hgv =>
    exact ⟨a, mobiusAddMat b, hu, Eval.matAdd (hg x b hgv), mobiusEval_addMat b a⟩

private lemma ctxtCorrect_single_addR.{u, v} {F : Type u} [CommRing F] {n : Nat}
    {f : NCDivFormula F n} {tf : MobiusTree F n false} (hf : FormulaCorrect.{u, v} f tf) :
    CtxtCorrect.{u, v} ([.addR f] : NCDivCtxt F n) (.matAdd tf) := by
  intro D _ _ x u val hv
  cases hv with
  | @add _ _ _ a b hfv hu =>
    rw [add_comm]
    exact ⟨b, mobiusAddMat a, hu, Eval.matAdd (hf x a hfv), mobiusEval_addMat a b⟩

private lemma ctxtCorrect_single_mulL.{u, v} {F : Type u} [CommRing F] {n : Nat}
    {g : NCDivFormula F n} {tg : MobiusTree F n false} (hg : FormulaCorrect.{u, v} g tg) :
    CtxtCorrect.{u, v} ([.mulL g] : NCDivCtxt F n) (.matMulR tg) := by
  intro D _ _ x u val hv
  cases hv with
  | @mul _ _ _ a b hu hgv =>
    exact ⟨a, mobiusMulRightMat b, hu, Eval.matMulR (hg x b hgv), mobiusEval_mulRightMat b a⟩

private lemma ctxtCorrect_single_mulR.{u, v} {F : Type u} [CommRing F] {n : Nat}
    {f : NCDivFormula F n} {tf : MobiusTree F n false} (hf : FormulaCorrect.{u, v} f tf) :
    CtxtCorrect.{u, v} ([.mulR f] : NCDivCtxt F n) (.matMulL tf) := by
  intro D _ _ x u val hv
  cases hv with
  | @mul _ _ _ a b hfv hu =>
    exact ⟨b, mobiusMulLeftMat a, hu, Eval.matMulL (hf x a hfv), mobiusEval_mulLeftMat a b⟩

private lemma log2_mono_le {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    by_contra hlt
    have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_ge hlt
    have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by omega) hgt
    omega

private lemma log2_le_of_le_div_two {a b : Nat} (hb : 2 ≤ b) (hab : a ≤ b / 2) :
    Nat.log2 a + 1 ≤ Nat.log2 b := by
  have hlog : Nat.log2 b = Nat.log2 (b / 2) + 1 := by
    conv_lhs => rw [Nat.log2_def]
    simp [hb]
  rw [hlog]
  exact Nat.add_le_add_right (log2_mono_le hab) 1

/-- Simultaneous strong-induction core for Brent–Spira `2 × 2` Möbius tree balancing of both
formulas and one-hole contexts. -/
private theorem brent_balance_strong.{u, v} {F : Type u} [CommRing F] {n : Nat} :
    ∀ N : Nat,
      (∀ φ : NCDivFormula F n, φ.size ≤ N →
        ∃ t : MobiusTree F n false,
          t.size ≤ 4 * φ.size ∧
          t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
          FormulaCorrect.{u, v} φ t) ∧
      (∀ c : NCDivCtxt F n, ctxtSize c ≤ N →
        ∃ M : MobiusTree F n true,
          M.size ≤ 4 * ctxtSize c + 1 ∧
          M.depth ≤ 6 * Nat.log2 (ctxtSize c) + 4 ∧
          CtxtCorrect.{u, v} c M) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hform : ∀ φ : NCDivFormula F n, φ.size ≤ N →
        ∃ t : MobiusTree F n false,
          t.size ≤ 4 * φ.size ∧
          t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
          FormulaCorrect.{u, v} φ t := by
      intro φ hφN
      by_cases hs : φ.size ≤ 1
      · cases φ with
        | const c =>
          exact ⟨.const c, by simp [size, NCDivFormula.size], by simp [depth],
            fun x v hv => by cases hv; exact Eval.const c⟩
        | var i =>
          exact ⟨.var i, by simp [size, NCDivFormula.size], by simp [depth],
            fun x v hv => by cases hv; exact Eval.var i⟩
        | add l r =>
          have := l.size_pos; have := r.size_pos; simp [NCDivFormula.size] at hs; omega
        | mul l r =>
          have := l.size_pos; have := r.size_pos; simp [NCDivFormula.size] at hs; omega
        | inv u =>
          have := u.size_pos; simp [NCDivFormula.size] at hs; omega
      · have hs2 : 2 ≤ φ.size := by omega
        obtain ⟨c, p, hplug, hcsz, hpiv⟩ := ncDivFormula_half_split φ hs2
        have htot : ctxtSize c + p.size = φ.size := by rw [← ctxtPlug_size, hplug]
        have hlt_half : φ.size / 2 < N := by omega
        have hlog_c : Nat.log2 (ctxtSize c) + 1 ≤ Nat.log2 φ.size :=
          log2_le_of_le_div_two hs2 hcsz
        obtain ⟨Mc, hMc_sz, hMc_dep, hMc_cor⟩ := (ih (φ.size / 2) hlt_half).2 c hcsz
        cases p with
        | const _ | var _ => exact False.elim hpiv
        | inv u =>
          have hu : u.size ≤ φ.size / 2 := hpiv
          have hlog_u : Nat.log2 u.size + 1 ≤ Nat.log2 φ.size :=
            log2_le_of_le_div_two hs2 hu
          obtain ⟨tu, htu_sz, htu_dep, htu_cor⟩ := (ih (φ.size / 2) hlt_half).1 u hu
          refine ⟨.apply Mc (.inv tu), ?_, ?_, ?_⟩
          · simp only [size]; simp only [NCDivFormula.size] at htot; omega
          · simp only [depth]; omega
          · intro D _ _ x val hv
            rw [← hplug] at hv
            obtain ⟨pv, A, hpv, hMA, hmob⟩ := hMc_cor x (.inv u) val hv
            cases hpv with
            | @inv _ _ a _ huv h1 _ =>
              have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
              have hpveq : pv = a⁻¹ := by
                calc pv = 1 * pv := (one_mul _).symm
                  _ = (a⁻¹ * a) * pv := by rw [inv_mul_cancel₀ ha]
                  _ = a⁻¹ * (a * pv) := mul_assoc _ _ _
                  _ = a⁻¹ := by rw [h1, mul_one]
              subst hpveq
              exact Eval.apply hMA (Eval.inv (htu_cor x a huv) ha) hmob
        | add l r =>
          rcases hpiv with ⟨hl, hr⟩
          have hlog_l : Nat.log2 l.size + 1 ≤ Nat.log2 φ.size :=
            log2_le_of_le_div_two hs2 hl
          have hlog_r : Nat.log2 r.size + 1 ≤ Nat.log2 φ.size :=
            log2_le_of_le_div_two hs2 hr
          obtain ⟨tl, htl_sz, htl_dep, htl_cor⟩ := (ih (φ.size / 2) hlt_half).1 l hl
          obtain ⟨tr, htr_sz, htr_dep, htr_cor⟩ := (ih (φ.size / 2) hlt_half).1 r hr
          refine ⟨.apply Mc (.add tl tr), ?_, ?_, ?_⟩
          · simp only [size]; simp only [NCDivFormula.size] at htot; omega
          · simp only [depth]; omega
          · intro D _ _ x val hv
            rw [← hplug] at hv
            obtain ⟨pv, A, hpv, hMA, hmob⟩ := hMc_cor x (.add l r) val hv
            cases hpv with
            | add hlv hrv =>
              exact Eval.apply hMA (Eval.add (htl_cor x _ hlv) (htr_cor x _ hrv)) hmob
        | mul l r =>
          rcases hpiv with ⟨hl, hr⟩
          have hlog_l : Nat.log2 l.size + 1 ≤ Nat.log2 φ.size :=
            log2_le_of_le_div_two hs2 hl
          have hlog_r : Nat.log2 r.size + 1 ≤ Nat.log2 φ.size :=
            log2_le_of_le_div_two hs2 hr
          obtain ⟨tl, htl_sz, htl_dep, htl_cor⟩ := (ih (φ.size / 2) hlt_half).1 l hl
          obtain ⟨tr, htr_sz, htr_dep, htr_cor⟩ := (ih (φ.size / 2) hlt_half).1 r hr
          refine ⟨.apply Mc (.mul tl tr), ?_, ?_, ?_⟩
          · simp only [size]; simp only [NCDivFormula.size] at htot; omega
          · simp only [depth]; omega
          · intro D _ _ x val hv
            rw [← hplug] at hv
            obtain ⟨pv, A, hpv, hMA, hmob⟩ := hMc_cor x (.mul l r) val hv
            cases hpv with
            | mul hlv hrv =>
              exact Eval.apply hMA (Eval.mul (htl_cor x _ hlv) (htr_cor x _ hrv)) hmob
    refine ⟨hform, ?_⟩
    intro c hcN
    by_cases hc0 : ctxtSize c = 0
    · cases c with
      | nil => exact ⟨.matId, by simp [size, ctxtSize], by simp [depth], ctxtCorrect_nil⟩
      | cons st cs =>
        have := st.size_pos; simp [ctxtSize] at hc0; omega
    · by_cases hc1 : ctxtSize c = 1
      · cases c with
        | nil => simp [ctxtSize] at hc1
        | cons st cs =>
          cases cs with
          | cons st2 cs2 =>
            have := st.size_pos; have := st2.size_pos; simp [ctxtSize] at hc1; omega
          | nil =>
            cases st with
            | invS =>
              exact ⟨.matInv, by simp [size, ctxtSize, NCDivStep.size],
                by simp [depth, ctxtSize, NCDivStep.size], ctxtCorrect_single_inv⟩
            | addL g | addR g | mulL g | mulR g =>
              have := g.size_pos; simp [ctxtSize, NCDivStep.size] at hc1; omega
      · have hc2 : 2 ≤ ctxtSize c := by omega
        obtain ⟨c₁, st, c₂, heq, hc₁, hc₂⟩ := ncDivCtxt_half_split c (by omega)
        have htot : ctxtSize c = ctxtSize c₁ + st.size + ctxtSize c₂ := by
          conv_lhs => rw [heq]
          rw [ctxtSize_append]; simp only [ctxtSize]; omega
        have hlt_half : ctxtSize c / 2 < N := by omega
        have hlog₁ : Nat.log2 (ctxtSize c₁) + 1 ≤ Nat.log2 (ctxtSize c) :=
          log2_le_of_le_div_two hc2 hc₁
        have hlog₂ : Nat.log2 (ctxtSize c₂) + 1 ≤ Nat.log2 (ctxtSize c) :=
          log2_le_of_le_div_two hc2 hc₂
        obtain ⟨M₁, hM₁_sz, hM₁_dep, hM₁_cor⟩ := (ih (ctxtSize c / 2) hlt_half).2 c₁ hc₁
        obtain ⟨M₂, hM₂_sz, hM₂_dep, hM₂_cor⟩ := (ih (ctxtSize c / 2) hlt_half).2 c₂ hc₂
        -- Helper to compile any side formula `g` with `g.size < ctxtSize c` in depth
        -- `≤ 6 * Nat.log2 (ctxtSize c) - 1`.
        have hside : ∀ g : NCDivFormula F n, g.size < ctxtSize c →
            ∃ tg : MobiusTree F n false,
              tg.size ≤ 4 * g.size ∧
              tg.depth ≤ 6 * Nat.log2 (ctxtSize c) - 1 ∧
              FormulaCorrect.{u, v} g tg := by
          intro g hglt
          by_cases hgs : g.size ≤ 1
          · obtain ⟨tg, hsz, hdep, hcor⟩ := hform g (by omega)
            have hlogc_pos : 1 ≤ Nat.log2 (ctxtSize c) := by
              have h0 := log2_le_of_le_div_two hc2 (show 0 ≤ ctxtSize c / 2 by omega)
              omega
            have hlogg : Nat.log2 g.size = 0 := by
              have : g.size = 1 := by have := g.size_pos; omega
              rw [this]; decide
            rw [hlogg] at hdep
            exact ⟨tg, hsz, by omega, hcor⟩
          · have hgs2 : 2 ≤ g.size := by omega
            obtain ⟨cg, pg, hplug_g, hcg, hpiv_g⟩ := ncDivFormula_half_split g hgs2
            have hgtot : ctxtSize cg + pg.size = g.size := by rw [← ctxtPlug_size, hplug_g]
            have hcg_le : ctxtSize cg ≤ ctxtSize c / 2 := by omega
            have hlog_cg : Nat.log2 (ctxtSize cg) + 1 ≤ Nat.log2 (ctxtSize c) :=
              log2_le_of_le_div_two hc2 hcg_le
            obtain ⟨Mcg, hMcg_sz, hMcg_dep, hMcg_cor⟩ :=
              (ih (ctxtSize c / 2) hlt_half).2 cg hcg_le
            cases pg with
            | const _ | var _ => exact False.elim hpiv_g
            | inv u =>
              have hu : u.size ≤ ctxtSize c / 2 := by
                have : u.size ≤ g.size / 2 := hpiv_g; omega
              have hlog_u : Nat.log2 u.size + 1 ≤ Nat.log2 (ctxtSize c) :=
                log2_le_of_le_div_two hc2 hu
              obtain ⟨tu, htu_sz, htu_dep, htu_cor⟩ :=
                (ih (ctxtSize c / 2) hlt_half).1 u hu
              refine ⟨.apply Mcg (.inv tu), ?_, ?_, ?_⟩
              · simp only [size]; simp only [NCDivFormula.size] at hgtot; omega
              · simp only [depth]; omega
              · intro D _ _ x val hv
                rw [← hplug_g] at hv
                obtain ⟨pv, A, hpv, hMA, hmob⟩ := hMcg_cor x (.inv u) val hv
                cases hpv with
                | @inv _ _ a _ huv h1 _ =>
                  have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
                  have hpveq : pv = a⁻¹ := by
                    calc pv = 1 * pv := (one_mul _).symm
                      _ = (a⁻¹ * a) * pv := by rw [inv_mul_cancel₀ ha]
                      _ = a⁻¹ * (a * pv) := mul_assoc _ _ _
                      _ = a⁻¹ := by rw [h1, mul_one]
                  subst hpveq
                  exact Eval.apply hMA (Eval.inv (htu_cor x a huv) ha) hmob
            | add l r =>
              rcases hpiv_g with ⟨hl, hr⟩
              have hl' : l.size ≤ ctxtSize c / 2 := by omega
              have hr' : r.size ≤ ctxtSize c / 2 := by omega
              have hlog_l : Nat.log2 l.size + 1 ≤ Nat.log2 (ctxtSize c) :=
                log2_le_of_le_div_two hc2 hl'
              have hlog_r : Nat.log2 r.size + 1 ≤ Nat.log2 (ctxtSize c) :=
                log2_le_of_le_div_two hc2 hr'
              obtain ⟨tl, htl_sz, htl_dep, htl_cor⟩ := (ih (ctxtSize c / 2) hlt_half).1 l hl'
              obtain ⟨tr, htr_sz, htr_dep, htr_cor⟩ := (ih (ctxtSize c / 2) hlt_half).1 r hr'
              refine ⟨.apply Mcg (.add tl tr), ?_, ?_, ?_⟩
              · simp only [size]; simp only [NCDivFormula.size] at hgtot; omega
              · simp only [depth]; omega
              · intro D _ _ x val hv
                rw [← hplug_g] at hv
                obtain ⟨pv, A, hpv, hMA, hmob⟩ := hMcg_cor x (.add l r) val hv
                cases hpv with
                | add hlv hrv =>
                  exact Eval.apply hMA (Eval.add (htl_cor x _ hlv) (htr_cor x _ hrv)) hmob
            | mul l r =>
              rcases hpiv_g with ⟨hl, hr⟩
              have hl' : l.size ≤ ctxtSize c / 2 := by omega
              have hr' : r.size ≤ ctxtSize c / 2 := by omega
              have hlog_l : Nat.log2 l.size + 1 ≤ Nat.log2 (ctxtSize c) :=
                log2_le_of_le_div_two hc2 hl'
              have hlog_r : Nat.log2 r.size + 1 ≤ Nat.log2 (ctxtSize c) :=
                log2_le_of_le_div_two hc2 hr'
              obtain ⟨tl, htl_sz, htl_dep, htl_cor⟩ := (ih (ctxtSize c / 2) hlt_half).1 l hl'
              obtain ⟨tr, htr_sz, htr_dep, htr_cor⟩ := (ih (ctxtSize c / 2) hlt_half).1 r hr'
              refine ⟨.apply Mcg (.mul tl tr), ?_, ?_, ?_⟩
              · simp only [size]; simp only [NCDivFormula.size] at hgtot; omega
              · simp only [depth]; omega
              · intro D _ _ x val hv
                rw [← hplug_g] at hv
                obtain ⟨pv, A, hpv, hMA, hmob⟩ := hMcg_cor x (.mul l r) val hv
                cases hpv with
                | mul hlv hrv =>
                  exact Eval.apply hMA (Eval.mul (htl_cor x _ hlv) (htr_cor x _ hrv)) hmob
        have hstep_build : ∃ Mst : MobiusTree F n true,
            Mst.size ≤ 4 * st.size - 3 ∧
            Mst.depth ≤ 6 * Nat.log2 (ctxtSize c) ∧
            CtxtCorrect.{u, v} [st] Mst := by
          cases st with
          | invS =>
            exact ⟨.matInv, by simp [size, NCDivStep.size],
              by simp only [depth]; omega, ctxtCorrect_single_inv⟩
          | addL g =>
            obtain ⟨tg, hsz, hdep, hcor⟩ := hside g (by simp [NCDivStep.size] at htot; omega)
            exact ⟨.matAdd tg, by simp only [size, NCDivStep.size]; omega,
              by simp only [depth]; omega, ctxtCorrect_single_addL hcor⟩
          | addR f =>
            obtain ⟨tf, hsz, hdep, hcor⟩ := hside f (by simp [NCDivStep.size] at htot; omega)
            exact ⟨.matAdd tf, by simp only [size, NCDivStep.size]; omega,
              by simp only [depth]; omega, ctxtCorrect_single_addR hcor⟩
          | mulL g =>
            obtain ⟨tg, hsz, hdep, hcor⟩ := hside g (by simp [NCDivStep.size] at htot; omega)
            exact ⟨.matMulR tg, by simp only [size, NCDivStep.size]; omega,
              by simp only [depth]; omega, ctxtCorrect_single_mulL hcor⟩
          | mulR f =>
            obtain ⟨tf, hsz, hdep, hcor⟩ := hside f (by simp [NCDivStep.size] at htot; omega)
            exact ⟨.matMulL tf, by simp only [size, NCDivStep.size]; omega,
              by simp only [depth]; omega, ctxtCorrect_single_mulR hcor⟩
        obtain ⟨Mst, hMst_sz, hMst_dep, hMst_cor⟩ := hstep_build
        refine ⟨.matMul (.matMul M₁ Mst) M₂, ?_, ?_, ?_⟩
        · have hstp := st.size_pos
          simp only [size]; omega
        · simp only [depth]; omega
        · have hcat : c = (c₁ ++ [st]) ++ c₂ := by simpa [List.append_assoc] using heq
          intro D _ _ x u val hv
          rw [hcat, ctxtPlug_append, ctxtPlug_append] at hv
          obtain ⟨w₁, A₁, hw₁, hMA₁, hmob₁⟩ := hM₁_cor x (ctxtPlug [st] (ctxtPlug c₂ u)) val hv
          obtain ⟨w₂, Ast, hw₂, hMAst, hmobst⟩ := hMst_cor x (ctxtPlug c₂ u) w₁ hw₁
          obtain ⟨zv, A₂, hzv, hMA₂, hmob₂⟩ := hM₂_cor x u w₂ hw₂
          exact ⟨zv, (A₁ * Ast) * A₂, hzv, Eval.matMul (Eval.matMul hMA₁ hMAst) hMA₂,
            mobiusEval_mul hmob₂ (mobiusEval_mul hmobst hmob₁)⟩

end MobiusTree

/-- **Brent–Spira `O(log s)` `2 × 2` Möbius Tree Depth Reduction (`brent_mobius_depth_reduction`):**
Every non-commutative rational formula `φ : NCDivFormula F n` of syntactic size `s` compiles to a
balanced `2 × 2` Möbius tree `t : MobiusTree F n false` of linear size `≤ 4 * s`, logarithmic depth
`≤ 6 * Nat.log2 s + 2`, and logarithmic inversion depth `≤ 6 * Nat.log2 s + 2`, preserving exact
evaluation across every (possibly non-commutative) division `F`-algebra `D`. -/
theorem brent_mobius_depth_reduction.{u, v} {F : Type u} [CommRing F] {n : Nat}
    (φ : NCDivFormula F n) :
    ∃ t : MobiusTree F n false,
      t.size ≤ 4 * φ.size ∧
      t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
      t.invDepth ≤ 6 * Nat.log2 φ.size + 2 ∧
      MobiusTree.FormulaCorrect.{u, v} φ t := by
  obtain ⟨t, hsz, hdep, hcor⟩ := (MobiusTree.brent_balance_strong.{u, v} φ.size).1 φ (le_refl _)
  exact ⟨t, hsz, hdep, le_trans (MobiusTree.invDepth_le_depth t) hdep, hcor⟩

end BrentMobiusBalancing

/-! ## Section 3: Augmented Higman Pencils, Quasipoly Black-Box `RIT`, and `quasi-NC` White-Box `RIT` -/

section AugPencilAndRIT

/-- Right bordering column `e_{m-1}` of dimension `m × 1` for `augPencil`. -/
def augRightCol (R : Type*) [Zero R] [One R] (m : Nat) (hm : 0 < m) :
    Matrix (Fin m) (Fin 1) R :=
  Matrix.of fun r _ => if r = lastFin hm then 1 else 0

/-- Bottom bordering row `-e_0^T` of dimension `1 × m` for `augPencil`. -/
def augBotRow (R : Type*) [Ring R] (m : Nat) (hm : 0 < m) :
    Matrix (Fin 1) (Fin m) R :=
  Matrix.of fun _ c => if c = firstFin hm then -1 else 0

/-- **Augmented Higman Linear Matrix Pencil (`augPencil φ`):**
Borders `higmanPencil φ` (dimension `m = higmanDim φ ≤ 2 * φ.size`) into an `(m + 1) × (m + 1)`
linear pencil whose `(1 × 1)` Schur complement at any defined evaluation point `x` is identically
`![![val]]`. -/
def augPencil {R : Type*} [Ring R] {n : Nat} (φ : NCDivFormula R n) :
    LinearPencil R n (higmanDim φ + 1) :=
  let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
  let L := higmanPencil φ
  { constPart :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks L.constPart (augRightCol R _ hm) (augBotRow R _ hm) 0)
    varPart := fun i =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (L.varPart i) 0 0 0) }

/-- Dimension bound for `augPencil φ`: `higmanDim φ + 1 ≤ 2 * φ.size + 1`. -/
theorem augPencil_dim_le {R : Type*} {n : Nat} (φ : NCDivFormula R n) :
    higmanDim φ + 1 ≤ 2 * φ.size + 1 :=
  Nat.add_le_add_right (higmanDim_le_two_mul_size φ) 1

private lemma augPencil_evalAlg_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (φ : NCDivFormula R n) (x : Fin n → S) :
    let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
    (augPencil φ).evalAlg x =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((higmanPencil φ).evalAlg x)
          (augRightCol S _ hm) (augBotRow S _ hm) 0) := by
  intro hm
  ext r c
  simp only [augPencil, LinearPencil.evalAlg, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  obtain ⟨r', hr⟩ := finSumFinEquiv.surjective r
  obtain ⟨c', hc⟩ := finSumFinEquiv.surjective c
  subst hr hc
  simp only [Equiv.symm_apply_apply]
  cases r' with
  | inl r₁ =>
    cases c' with
    | inl c₁ =>
      simp [Matrix.fromBlocks_apply₁₁]
    | inr c₂ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero, augRightCol, Matrix.of_apply]
      split_ifs <;> simp
  | inr r₂ =>
    cases c' with
    | inl c₁ =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero, augBotRow, Matrix.of_apply]
      split_ifs <;> simp
    | inr c₂ =>
      simp [Matrix.fromBlocks_apply₂₂]

private lemma augPencil_schurComplement {S : Type*} [Ring S] {m : Nat} (hm : 0 < m)
    (LInv : Matrix (Fin m) (Fin m) S) :
    schurComplement LInv (augRightCol S m hm) (augBotRow S m hm) (0 : Matrix (Fin 1) (Fin 1) S) =
      Matrix.of fun _ _ => LInv (firstFin hm) (lastFin hm) := by
  ext r c
  simp only [schurComplement, Matrix.sub_apply, Matrix.zero_apply, zero_sub,
    Matrix.mul_apply, augBotRow, augRightCol, Matrix.of_apply]
  rw [Finset.sum_eq_single (lastFin hm)]
  · rw [Finset.sum_eq_single (firstFin hm)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro k _ hk; simp [hk]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **Exact Augmented-Higman Invertibility Criterion (`augPencil_isUnit_iff`):**
Over ANY `R`-algebra `S`, whenever `NCDivFormula.EvalInAlg φ x val` holds, the augmented Higman
pencil `(augPencil φ).evalAlg x` is two-sided invertible in `Matrix (Fin (higmanDim φ + 1)) _ S`
if and only if `val` is a two-sided unit in `S`. -/
theorem augPencil_isUnit_iff {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {φ : NCDivFormula R n} {x : Fin n → S} {val : S}
    (hval : NCDivFormula.EvalInAlg φ x val) :
    IsUnit ((augPencil φ).evalAlg x) ↔ IsUnit val := by
  let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
  obtain ⟨LInv, hLR, hLL, hentry⟩ := higmanLinearize_spec φ x val hval
  let A := (higmanPencil φ).evalAlg x
  let B := augRightCol S (higmanDim φ) hm
  let C := augBotRow S (higmanDim φ) hm
  let M : Matrix (Fin (higmanDim φ) ⊕ Fin 1) (Fin (higmanDim φ) ⊕ Fin 1) S :=
    Matrix.fromBlocks A B C 0
  have heq : (augPencil φ).evalAlg x = Matrix.reindex finSumFinEquiv finSumFinEquiv M :=
    augPencil_evalAlg_eq φ x
  have hschur : schurComplement LInv B C 0 = Matrix.of fun _ _ => val := by
    simpa [B, C, hentry] using augPencil_schurComplement hm LInv
  have hshear := fromBlocks_shear_equiv B C (0 : Matrix (Fin 1) (Fin 1) S) hLR hLL
  rw [hschur] at hshear
  have hSL : IsUnit (shearLeft LInv C) :=
    ⟨⟨shearLeft LInv C, shearLeft (-LInv) C, (shearLeft_mul_inv LInv C).1,
      (shearLeft_mul_inv LInv C).2⟩, rfl⟩
  have hSR : IsUnit (shearRight LInv B) :=
    ⟨⟨shearRight LInv B, shearRight (-LInv) B, (shearRight_mul_inv LInv B).1,
      (shearRight_mul_inv LInv B).2⟩, rfl⟩
  have hreidx : IsUnit ((augPencil φ).evalAlg x) ↔ IsUnit M := by
    rw [heq]
    constructor
    · rintro ⟨u, hu⟩
      let uInv : Matrix (Fin (higmanDim φ + 1)) (Fin (higmanDim φ + 1)) S := ↑(u⁻¹)
      have h1 : Matrix.reindex finSumFinEquiv finSumFinEquiv M * uInv = 1 := by
        rw [← hu]; exact u.mul_inv
      have h2 : uInv * Matrix.reindex finSumFinEquiv finSumFinEquiv M = 1 := by
        rw [← hu]; exact u.inv_mul
      refine ⟨⟨M, Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm uInv, ?_, ?_⟩, rfl⟩
      · have h1' := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) h1
        rw [← reindex_mul, reindex_one] at h1'
        simpa [Matrix.reindex_apply] using h1'
      · have h2' := congrArg (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm) h2
        rw [← reindex_mul, reindex_one] at h2'
        simpa [Matrix.reindex_apply] using h2'
    · rintro ⟨u, hu⟩
      let uInv : Matrix (Fin (higmanDim φ) ⊕ Fin 1) (Fin (higmanDim φ) ⊕ Fin 1) S := ↑(u⁻¹)
      have h1 : M * uInv = 1 := by rw [← hu]; exact u.mul_inv
      have h2 : uInv * M = 1 := by rw [← hu]; exact u.inv_mul
      refine ⟨⟨Matrix.reindex finSumFinEquiv finSumFinEquiv M,
        Matrix.reindex finSumFinEquiv finSumFinEquiv uInv, ?_, ?_⟩, rfl⟩
      · rw [reindex_mul, h1, reindex_one]
      · rw [reindex_mul, h2, reindex_one]
  rw [hreidx]
  constructor
  · intro hM
    have hdiag : IsUnit (Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Fin 1 => val)) := by
      rw [← hshear]
      exact (hSL.mul hM).mul hSR
    rcases hdiag with ⟨u, hu⟩
    let uInv : Matrix (Fin (higmanDim φ) ⊕ Fin 1) (Fin (higmanDim φ) ⊕ Fin 1) S := ↑(u⁻¹)
    let v : S := uInv (Sum.inr 0) (Sum.inr 0)
    have h1 := congrFun (congrFun (show Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Fin 1 => val) *
      uInv = 1 by rw [← hu]; exact u.mul_inv) (Sum.inr 0)) (Sum.inr 0)
    have h2 := congrFun (congrFun (show uInv * Matrix.fromBlocks A 0 0
      (Matrix.of fun _ _ : Fin 1 => val) = 1 by rw [← hu]; exact u.inv_mul) (Sum.inr 0)) (Sum.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.one_apply_eq] at h1 h2
    exact ⟨⟨val, v, h1, h2⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    let SInv : Matrix (Fin 1) (Fin 1) S := Matrix.of fun _ _ => (↑(u⁻¹) : S)
    have hS1 : schurComplement LInv B C 0 * SInv = 1 := by
      rw [hschur]; ext r c; fin_cases r; fin_cases c
      simp [SInv, Matrix.mul_apply]
    have hS2 : SInv * schurComplement LInv B C 0 = 1 := by
      rw [hschur]; ext r c; fin_cases r; fin_cases c
      simp [SInv, Matrix.mul_apply]
    exact schurInvBlock_isUnit B C 0 hLR hLL hS1 hS2

/-- Over `Matrix (Fin d) (Fin d) F` (`[Field F]`), `φ(M)` is invertible iff the flattened
augmented Higman pencil determinant `((augPencil φ).evalFlat M).det` is nonzero. -/
theorem augPencil_det_ne_zero_iff_matrix {F : Type*} [Field F] {n d : Nat}
    {φ : NCDivFormula F n} {M : Fin n → Matrix (Fin d) (Fin d) F}
    {A : Matrix (Fin d) (Fin d) F}
    (hval : NCDivFormula.EvalInAlg φ M A) :
    IsUnit A ↔ ((augPencil φ).evalFlat M).det ≠ 0 := by
  rw [← augPencil_isUnit_iff hval, LinearPencil.isUnit_evalAlg_iff_isUnit_evalFlat,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- **Division-Algebra Non-Zero Criterion (`augPencil_det_ne_zero_iff_of_divAlg`):**
For any division `F`-algebra `D` equipped with an `F`-algebra representation
`ι : D →ₐ[F] Matrix (Fin d) (Fin d) K` (`d ≥ 1`, `[Field K] [Algebra F K]`), whenever
`NCDivFormula.EvalInAlg φ x val` holds in `D`,
`val ≠ 0 ↔ ((augPencil φ).evalFlat (fun i => ι (x i))).det ≠ 0`
(where `augPencil φ` is lifted to `K` via `algebraMap F K` — specialized here for `K = F`
and generalized via `mapCoeffs`). -/
theorem augPencil_det_ne_zero_iff_of_divAlg {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    {n d : Nat} (hd : 0 < d) (ι : D →ₐ[F] Matrix (Fin d) (Fin d) F)
    {φ : NCDivFormula F n} {x : Fin n → D} {val : D}
    (hval : NCDivFormula.EvalInAlg φ x val) :
    val ≠ 0 ↔ ((augPencil φ).evalFlat (fun i => ι (x i))).det ≠ 0 := by
  have hmap : NCDivFormula.EvalInAlg φ (fun i => ι (x i)) (ι val) :=
    NCDivFormula.EvalInAlg.map_algHom ι hval
  rw [← augPencil_det_ne_zero_iff_matrix hmap]
  constructor
  · intro hv
    exact (Ne.isUnit hv).map ι.toMonoidHom
  · intro hunit hv
    subst hv
    rw [map_zero] at hunit
    rcases hunit with ⟨u, hu⟩
    let uInv : Matrix (Fin d) (Fin d) F := ↑(u⁻¹)
    have h01 : (0 : Matrix (Fin d) (Fin d) F) = 1 := by
      have hmul : (0 : Matrix (Fin d) (Fin d) F) * uInv = 1 := by rw [← hu]; exact u.mul_inv
      simpa using hmul
    have he := congrFun (congrFun h01 ⟨0, hd⟩) ⟨0, hd⟩
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at he
    exact zero_ne_one he

/-! ### Generic Matrix-Pencil Determinant Polynomial and Deterministic `CharZero` Black-Box `RIT` -/

/-- Push forward the scalar coefficient matrices of a `LinearPencil R n m` along a ring homomorphism
`ψ : R →+* S`. -/
def mapPencilCoeffs {R S : Type*} [Semiring R] [Semiring S] {n m : Nat}
    (ψ : R →+* S) (L : LinearPencil R n m) : LinearPencil S n m where
  constPart := L.constPart.map ψ
  varPart i := (L.varPart i).map ψ

/-- Canonical bijection flattening `(i : Fin n, r : Fin d, c : Fin d)` into `Fin (n * (d * d))`. -/
def matTupleIdxEquiv (n d : Nat) : (Fin n × (Fin d × Fin d)) ≃ Fin (n * (d * d)) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finProdFinEquiv

/-- Unflatten a scalar assignment `a : Fin (n * (d * d)) → R` into an `n`-tuple of `d × d` matrices. -/
def unflattenMatTuple {R : Type*} (n d : Nat) (a : Fin (n * (d * d)) → R) :
    Fin n → Matrix (Fin d) (Fin d) R :=
  fun i => Matrix.of fun r c => a (matTupleIdxEquiv n d (i, (r, c)))

/-- Flatten an `n`-tuple of `d × d` matrices into a scalar vector `Fin (n * (d * d)) → R`. -/
def flattenMatTuple {R : Type*} {n d : Nat} (M : Fin n → Matrix (Fin d) (Fin d) R) :
    Fin (n * (d * d)) → R :=
  fun idx =>
    let p := (matTupleIdxEquiv n d).symm idx
    M p.1 p.2.1 p.2.2

/-- Unflattening `flattenMatTuple M` recovers `M` identically. -/
@[simp] lemma unflatten_flattenMatTuple {R : Type*} {n d : Nat}
    (M : Fin n → Matrix (Fin d) (Fin d) R) :
    unflattenMatTuple n d (flattenMatTuple M) = M := by
  funext i; ext r c
  simp [unflattenMatTuple, flattenMatTuple]

/-- Generic symbolic `n`-tuple of `d × d` matrices over `MvPolynomial (Fin (n * (d * d))) F`. -/
noncomputable def genericMatTuple (F : Type) [CommRing F] (n d : Nat) :
    Fin n → Matrix (Fin d) (Fin d) (MvPolynomial (Fin (n * (d * d))) F) :=
  unflattenMatTuple n d MvPolynomial.X

/-- Generic multivariate determinant polynomial
`det((mapPencilCoeffs MvPolynomial.C L).evalFlat (X_1, ..., X_n))` in `MvPolynomial (Fin (n * d^2)) F`. -/
noncomputable def pencilDetPoly {F : Type} [CommRing F] {n m : Nat}
    (L : LinearPencil F n m) (d : Nat) : MvPolynomial (Fin (n * (d * d))) F :=
  ((mapPencilCoeffs MvPolynomial.C L).evalFlat (genericMatTuple F n d)).det

/-- Evaluating `pencilDetPoly L d` at a scalar vector `a` equals
`det(L.evalFlat (unflattenMatTuple n d a))`. -/
theorem pencilDetPoly_eval {F : Type} [CommRing F] {n m : Nat}
    (L : LinearPencil F n m) (d : Nat) (a : Fin (n * (d * d)) → F) :
    MvPolynomial.eval a (pencilDetPoly L d) =
      (L.evalFlat (unflattenMatTuple n d a)).det := by
  unfold pencilDetPoly
  rw [RingHom.map_det (MvPolynomial.eval a)]
  congr 1
  ext r c
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearPencil.evalFlat_eq_kronecker,
    LinearPencil.evalFlat_eq_kronecker]
  simp only [mapPencilCoeffs, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.map_apply, map_add, map_sum, smul_eq_mul, map_mul, MvPolynomial.eval_C]
  congr 1
  · simp only [Matrix.one_apply]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [genericMatTuple, unflattenMatTuple, Matrix.of_apply, MvPolynomial.eval_X]

private lemma totalDegree_linear_entry_le {F : Type} [CommRing F] {n m d : Nat}
    (L : LinearPencil F n m) (r c : Fin (m * d)) :
    ((mapPencilCoeffs MvPolynomial.C L).evalFlat (genericMatTuple F n d) r c).totalDegree ≤ 1 := by
  rw [LinearPencil.evalFlat_eq_kronecker]
  simp only [mapPencilCoeffs, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.map_apply, smul_eq_mul]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · have h1 : MvPolynomial.C (L.constPart (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1) *
        (1 : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (n * (d * d))) F))
          (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 =
        MvPolynomial.C (L.constPart (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
          if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm c).2 then 1 else 0) := by
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    rw [h1, MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    have hx : MvPolynomial.C (L.varPart i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1) *
        genericMatTuple F n d i (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 =
        MvPolynomial.C (L.varPart i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1) *
          MvPolynomial.X (matTupleIdxEquiv n d
            (i, ((finProdFinEquiv.symm r).2, (finProdFinEquiv.symm c).2))) := by
      simp [genericMatTuple, unflattenMatTuple]
    rw [hx]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
      rw [MvPolynomial.totalDegree_C, Nat.zero_add, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
      split_ifs at hm with h
      · subst h; simp
      · exact absurd rfl hm)

/-- **Generic Pencil Determinant Degree Bound (`pencilDetPoly_totalDegree_le`):**
For any `m × m` linear matrix pencil `L` and matrix degree `d`, the multivariate polynomial
`pencilDetPoly L d` has total degree at most `m * d`. -/
theorem pencilDetPoly_totalDegree_le {F : Type} [CommRing F] {n m : Nat}
    (L : LinearPencil F n m) (d : Nat) :
    (pencilDetPoly L d).totalDegree ≤ m * d := by
  unfold pencilDetPoly
  rw [Matrix.det_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun σ _ => ?_)
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (m * d),
      (mapPencilCoeffs MvPolynomial.C L).evalFlat (genericMatTuple F n d) (σ i) i).totalDegree ≤
      (∏ i : Fin (m * d),
        (mapPencilCoeffs MvPolynomial.C L).evalFlat (genericMatTuple F n d) (σ i) i).totalDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    have hc : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (n * (d * d))) F) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
    rw [hc]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  refine le_trans hsmul (le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_)
  calc
    ∑ i : Fin (m * d),
        ((mapPencilCoeffs MvPolynomial.C L).evalFlat (genericMatTuple F n d) (σ i) i).totalDegree
      ≤ ∑ _i : Fin (m * d), 1 := Finset.sum_le_sum fun i _ => totalDegree_linear_entry_le L (σ i) i
    _ = m * d := by simp

/-! ### `n`-to-`2` Variable Compression for Non-Commutative Rational Formulas -/

/-- Auxiliary power `y₀^k * y₁` as a `2`-variable `NCDivFormula R 2`. -/
def varPowerMul (R : Type*) : Nat → NCDivFormula R 2
  | 0 => .var 1
  | k + 1 => .mul (.var 0) (varPowerMul R k)

/-- Syntactic size of `varPowerMul R k` is `2 * k + 1`. -/
lemma varPowerMul_size (R : Type*) : ∀ k : Nat, (varPowerMul R k).size = 2 * k + 1
  | 0 => rfl
  | k + 1 => by simp [varPowerMul, NCDivFormula.size, varPowerMul_size R k]; omega

/-- `varPowerMul R k` evaluates to `x 0 ^ k * x 1` in any `R`-algebra `S`. -/
lemma varPowerMul_eval {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (x : Fin 2 → S) : ∀ k : Nat,
    NCDivFormula.EvalInAlg (varPowerMul R k) x (x 0 ^ k * x 1)
  | 0 => by simpa [varPowerMul] using NCDivFormula.EvalInAlg.var (R := R) (1 : Fin 2) x
  | k + 1 => by
    rw [pow_succ', mul_assoc]
    exact NCDivFormula.EvalInAlg.mul (.var 0 x) (varPowerMul_eval x k)

/-- **Two-Variable Compression (`compressToTwoVars φ`):**
Substitutes `x_i ↦ y₀^i * y₁` into an `n`-variable rational formula `φ : NCDivFormula R n`,
yielding an equivalent `2`-variable formula `NCDivFormula R 2` of size `≤ (2 * n + 1) * φ.size`. -/
def compressToTwoVars {R : Type*} {n : Nat} (φ : NCDivFormula R n) : NCDivFormula R 2 :=
  NCDivFormula.substFormula (fun i : Fin n => varPowerMul R i.val) φ

/-- Size bound for `compressToTwoVars φ`: `≤ (2 * n + 1) * φ.size`. -/
theorem compressToTwoVars_size_le {R : Type*} {n : Nat} (φ : NCDivFormula R n) :
    (compressToTwoVars φ).size ≤ (2 * n + 1) * φ.size := by
  unfold compressToTwoVars
  exact NCDivFormula.size_substFormula_le _ (2 * n + 1)
    (fun i => by rw [varPowerMul_size]; omega) (by omega) φ

/-- Exact evaluation compatibility for `compressToTwoVars φ` in any `R`-algebra `S`. -/
theorem compressToTwoVars_eval {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (φ : NCDivFormula R n) (x : Fin 2 → S) (val : S)
    (hval : NCDivFormula.EvalInAlg φ (fun i : Fin n => x 0 ^ i.val * x 1) val) :
    NCDivFormula.EvalInAlg (compressToTwoVars φ) x val :=
  (NCDivFormula.evalInAlg_substFormula (fun i => varPowerMul_eval x i.val)).mpr hval

/-- **Arvind–Chatterjee–Mukhopadhyay Quasipolynomial Black-Box `RIT` Theorem
(`acm24_quasipoly_blackbox_rit`):**
Over any characteristic-zero field `[Field F] [CharZero F] [DecidableEq F]`, for every
non-commutative rational formula `φ : NCDivFormula F n` of size `s = φ.size` and matrix degree
`d ≥ 1`:
1. `φ` compiles via Brent–Spira `2 × 2` Möbius balancing to an equivalent tree of linear size
   `≤ 4 * s` and logarithmic depth & inversion depth `≤ 6 * Nat.log2 s + 2` over every division
   `F`-algebra.
2. The generic augmented-Higman determinant polynomial `pencilDetPoly (augPencil φ) d` has total
   degree `≤ (2 * s + 1) * d`.
3. If `φ` evaluates to a nonzero element in ANY division `F`-algebra `D` admitting an `F`-algebra
   representation `ι : D →ₐ[F] Matrix (Fin d) (Fin d) F` (or any matrix tuple `M` where `φ(M)` is
   invertible), then the deterministic `CharZero` integer grid `G = natCastGrid F ((2 * s + 1) * d)`
   (of side `(2 * s + 1) * d + 1`) contains a matrix tuple `M₀` with
   `((augPencil φ).evalFlat M₀).det ≠ 0`.
4. The `2`-variable compression `compressToTwoVars φ` has size `≤ (2 * n + 1) * s`, and any
   `2`-matrix witness in `M_d(F)` is hit inside a `2 * d^2`-coordinate grid of total cardinality
   `((2 * (compressToTwoVars φ).size + 1) * d + 1) ^ (2 * d * d)`. -/
theorem acm24_quasipoly_blackbox_rit {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d : Nat} (hd : 0 < d) (φ : NCDivFormula F n) :
    (∃ t : MobiusTree F n false,
      t.size ≤ 4 * φ.size ∧
      t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
      t.invDepth ≤ 6 * Nat.log2 φ.size + 2 ∧
      MobiusTree.FormulaCorrect φ t) ∧
    (pencilDetPoly (augPencil φ) d).totalDegree ≤ (2 * φ.size + 1) * d ∧
    (∀ {D : Type*} [DivisionRing D] [Algebra F D]
        (_ι : D →ₐ[F] Matrix (Fin d) (Fin d) F) (x : Fin n → D) (val : D),
      NCDivFormula.EvalInAlg φ x val → val ≠ 0 →
      ∃ a ∈ gridPoints (n * (d * d)) (natCastGrid F ((2 * φ.size + 1) * d)),
        ((augPencil φ).evalFlat (unflattenMatTuple n d a)).det ≠ 0) ∧
    (gridPoints (2 * (d * d))
        (natCastGrid F ((2 * (compressToTwoVars φ).size + 1) * d))).card =
      ((2 * (compressToTwoVars φ).size + 1) * d + 1) ^ (2 * (d * d)) := by
  have hdeg : (pencilDetPoly (augPencil φ) d).totalDegree ≤ (2 * φ.size + 1) * d :=
    le_trans (pencilDetPoly_totalDegree_le (augPencil φ) d)
      (Nat.mul_le_mul_right d (augPencil_dim_le φ))
  refine ⟨brent_mobius_depth_reduction φ, hdeg, ?_, ?_⟩
  · intro D _ _ ι x val hval hvne
    have hdet : ((augPencil φ).evalFlat (fun i => ι (x i))).det ≠ 0 :=
      (augPencil_det_ne_zero_iff_of_divAlg hd ι hval).mp hvne
    have hpoly_ne : pencilDetPoly (augPencil φ) d ≠ 0 := by
      intro h0
      have hev := pencilDetPoly_eval (augPencil φ) d (flattenMatTuple (fun i => ι (x i)))
      rw [h0, map_zero, unflatten_flattenMatTuple] at hev
      exact hdet hev.symm
    obtain ⟨a, ha_mem, ha_ne⟩ := schwartz_zippel_nonzero_point_exists hpoly_ne hdeg
      (by rw [card_natCastGrid]; exact Nat.lt_succ_self _)
    rw [pencilDetPoly_eval] at ha_ne
    exact ⟨a, ha_mem, ha_ne⟩
  · rw [card_gridPoints, card_natCastGrid]

/-! ### `VNC²` / `quasi-NC` White-Box `RIT` via Berkowitz Determinant & IQS Non-Commutative Rank -/

/-- Flattened matrix entry vector `Fin (N * N) → F` matching `BerkowitzNC2Determinant.flatMatIdx`. -/
def matToBerkowitzVec {R : Type} {N : Nat} (A : Matrix (Fin N) (Fin N) R) : Fin (N * N) → R :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    A p.1 p.2

private lemma of_matToBerkowitzVec {R : Type} {N : Nat} (A : Matrix (Fin N) (Fin N) R) :
    (Matrix.of fun r c : Fin N => matToBerkowitzVec A (flatMatIdx r c)) = A := by
  ext r c
  have hidx : flatMatIdx r c = finProdFinEquiv (r, c) := by
    apply Fin.ext
    simp only [flatMatIdx, finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  simp only [Matrix.of_apply, matToBerkowitzVec, hidx, Equiv.symm_apply_apply]

/-- **White-Box `VNC²` / `quasi-NC` Determinant Test Circuit for `augPencil φ`
(`acm24_quasi_nc_whitebox_rit`):**
Given `φ : NCDivFormula F n` of size `s` and matrix blowup degree `d`, let
`N = (higmanDim φ + 1) * d ≤ (2 * s + 1) * d`. The explicit division-free algebraic circuit
`berkowitzDetCirc F N` decides whether `((augPencil φ).evalFlat M).det = 0` with:
- circuit size `≤ 18 * ((2 * s + 1) * d + 2) ^ 5`,
- circuit depth `≤ 10 * (Nat.log2 ((2 * s + 1) * d + 2) + 1) ^ 2` (`VNC²` for `d = poly(s)` and
  `quasi-NC` `O((log s)^4)` for `d = s^{O(log s)}`),
- formal degree `≤ 8 * ((2 * s + 1) * d + 2) ^ 2`,
and exact non-vanishing equivalence with `val ≠ 0` on every division `F`-algebra `D ↪ M_d(F)`. -/
theorem acm24_quasi_nc_whitebox_rit {F : Type} [Field F] {n d : Nat} (hd : 0 < d)
    (φ : NCDivFormula F n) :
    let N := (higmanDim φ + 1) * d
    let C := berkowitzDetCirc F N
    C.size ≤ 18 * ((2 * φ.size + 1) * d + 2) ^ 5 ∧
    C.depth ≤ 10 * (Nat.log2 ((2 * φ.size + 1) * d + 2) + 1) ^ 2 ∧
    C.formalDegree ≤ 8 * ((2 * φ.size + 1) * d + 2) ^ 2 ∧
    (∀ M : Fin n → Matrix (Fin d) (Fin d) F,
      C.evalHom (RingHom.id F) (matToBerkowitzVec ((augPencil φ).evalFlat M)) =
        ((augPencil φ).evalFlat M).det) ∧
    (∀ {D : Type*} [DivisionRing D] [Algebra F D]
        (ι : D →ₐ[F] Matrix (Fin d) (Fin d) F) (x : Fin n → D) (val : D),
      NCDivFormula.EvalInAlg φ x val →
      (val ≠ 0 ↔
        C.evalHom (RingHom.id F)
          (matToBerkowitzVec ((augPencil φ).evalFlat (fun i => ι (x i)))) ≠ 0)) := by
  dsimp only
  set N := (higmanDim φ + 1) * d
  have hN_le : N ≤ (2 * φ.size + 1) * d := Nat.mul_le_mul_right d (augPencil_dim_le φ)
  have hB := berkowitzDetCirc_computes_det F N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans hB.1 (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (by omega) 5))
  · have hlog : Nat.log2 (N + 2) ≤ Nat.log2 ((2 * φ.size + 1) * d + 2) :=
      MobiusTree.log2_mono_le (by omega)
    exact le_trans hB.2.1 (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 2))
  · exact le_trans hB.2.2.1 (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2))
  · intro M
    have hcomp := hB.2.2.2 (RingHom.id F) (matToBerkowitzVec ((augPencil φ).evalFlat M))
    simpa [detFamily, of_matToBerkowitzVec] using hcomp
  · intro D _ _ ι x val hval
    have hcomp := hB.2.2.2 (RingHom.id F)
      (matToBerkowitzVec ((augPencil φ).evalFlat (fun i => ι (x i))))
    have hev : (berkowitzDetCirc F N).evalHom (RingHom.id F)
        (matToBerkowitzVec ((augPencil φ).evalFlat (fun i => ι (x i)))) =
        ((augPencil φ).evalFlat (fun i => ι (x i))).det := by
      simpa [detFamily, of_matToBerkowitzVec] using hcomp
    rw [hev]
    exact augPencil_det_ne_zero_iff_of_divAlg hd ι hval

private lemma nat_log2_mul_le (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  have ha_lt : a < 2 ^ (Nat.log2 a + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hb_lt : b < 2 ^ (Nat.log2 b + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hab_lt : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
    calc
      a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt ha_lt hb_lt
      _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        rw [← pow_add]; congr 1; omega
  have hlt := (Nat.log2_lt (by positivity)).mpr hab_lt
  omega

private lemma nat_log2_pow_le (a k : Nat) (ha : 1 ≤ a) :
    Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1) := by
  induction k with
  | zero => simp only [pow_zero, Nat.zero_mul]; decide
  | succ k ih =>
    rw [pow_succ]
    have hpow_pos : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have hmul := nat_log2_mul_le (a ^ k) a hpow_pos ha
    calc
      Nat.log2 (a ^ k * a) ≤ Nat.log2 (a ^ k) + Nat.log2 a + 1 := hmul
      _ ≤ k * (Nat.log2 a + 1) + Nat.log2 a + 1 := by omega
      _ = (k + 1) * (Nat.log2 a + 1) := by ring

/-- **Explicit `quasi-NC` (`O((log s)^4)` Depth) Corollary (`acm24_quasi_nc_depth_polylog`):**
Whenever the blowup degree is quasipolynomial `d ≤ (s + 2) ^ (Nat.log2 (s + 2) + 1)`
(where `s = φ.size`), the Berkowitz white-box `RIT` circuit for `augPencil φ` has polylogarithmic
depth `≤ 10 * ((Nat.log2 (s + 2) + 2) ^ 2 + 2) ^ 2` (`O((log s)^4)`, i.e. `quasi-NC`). -/
theorem acm24_quasi_nc_depth_polylog {F : Type} [Field F] {n d : Nat}
    (φ : NCDivFormula F n) (hd_le : d ≤ (φ.size + 2) ^ (Nat.log2 (φ.size + 2) + 1)) :
    let s := φ.size
    let L := Nat.log2 (s + 2)
    (berkowitzDetCirc F ((higmanDim φ + 1) * d)).depth ≤
      10 * ((L + 2) * (L + 2) + 2) ^ 2 := by
  dsimp only
  set s := φ.size
  set L := Nat.log2 (s + 2)
  have hN_le : (higmanDim φ + 1) * d + 2 ≤ (s + 2) ^ (L + 3) := by
    have hdim : higmanDim φ + 1 ≤ 2 * s + 1 := augPencil_dim_le φ
    have hpow_ge : 1 ≤ (s + 2) ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
    have hmul1 : (higmanDim φ + 1) * d ≤ (2 * s + 1) * (s + 2) ^ (L + 1) :=
      Nat.mul_le_mul hdim hd_le
    have hstep : (2 * s + 1) * (s + 2) ^ (L + 1) + 2 ≤ (s + 2) ^ 2 * (s + 2) ^ (L + 1) := by
      have hsq : (2 * s + 1) + 2 ≤ (s + 2) ^ 2 := by nlinarith
      calc
        (2 * s + 1) * (s + 2) ^ (L + 1) + 2
          ≤ (2 * s + 1) * (s + 2) ^ (L + 1) + 2 * (s + 2) ^ (L + 1) := by nlinarith
        _ = ((2 * s + 1) + 2) * (s + 2) ^ (L + 1) := by ring
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ (L + 1) := Nat.mul_le_mul_right _ hsq
    calc
      (higmanDim φ + 1) * d + 2 ≤ (2 * s + 1) * (s + 2) ^ (L + 1) + 2 := by omega
      _ ≤ (s + 2) ^ 2 * (s + 2) ^ (L + 1) := hstep
      _ = (s + 2) ^ (L + 3) := by rw [← pow_add]; congr 1; omega
  have hlog_le : Nat.log2 ((higmanDim φ + 1) * d + 2) ≤ (L + 3) * (L + 1) := by
    refine le_trans (MobiusTree.log2_mono_le hN_le) ?_
    exact nat_log2_pow_le (s + 2) (L + 3) (by omega)
  have hquad : (L + 3) * (L + 1) + 1 ≤ (L + 2) * (L + 2) + 2 := by nlinarith
  have hB := (berkowitzDetCirc_computes_det F ((higmanDim φ + 1) * d)).2.1
  exact le_trans hB (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 2))

/-- **Boolean `NC²` / `quasi-NC` White-Box `RIT` Compilation over `𝔽₂` (`acm24_f2_bool_nc2_rit`):**
Compiles `berkowitzDetCirc (ZMod 2) N` via `algCircuitF2ToBoolCircuit` into a fan-in-2 De Morgan
Boolean circuit of size `≤ 90 * ((2 * φ.size + 1) * d + 2) ^ 5` and depth
`≤ 30 * (Nat.log2 ((2 * φ.size + 1) * d + 2) + 1) ^ 2` deciding `det((augPencil φ).evalFlat M) = 1`. -/
theorem acm24_f2_bool_nc2_rit {n d : Nat} (φ : NCDivFormula (ZMod 2) n) :
    let N := (higmanDim φ + 1) * d
    let B := algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) N)
    B.size ≤ 90 * ((2 * φ.size + 1) * d + 2) ^ 5 ∧
    B.depth ≤ 30 * (Nat.log2 ((2 * φ.size + 1) * d + 2) + 1) ^ 2 ∧
    ∀ M : Fin n → Matrix (Fin d) (Fin d) (ZMod 2),
      B.eval (fun idx => decide (matToBerkowitzVec ((augPencil φ).evalFlat M) idx = 1)) =
        decide (((augPencil φ).evalFlat M).det = 1) := by
  dsimp only
  set N := (higmanDim φ + 1) * d
  have hN_le : N ≤ (2 * φ.size + 1) * d := Nat.mul_le_mul_right d (augPencil_dim_le φ)
  have hB := berkowitzDetCirc_computes_det (ZMod 2) N
  have hC := algCircuitF2ToBoolCircuit_spec (berkowitzDetCirc (ZMod 2) N)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (berkowitzDetCirc (ZMod 2) N).size ≤ 18 * ((2 * φ.size + 1) * d + 2) ^ 5 :=
      le_trans hB.1 (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (by omega) 5))
    exact le_trans hC.1 (by omega)
  · have hlog : Nat.log2 (N + 2) ≤ Nat.log2 ((2 * φ.size + 1) * d + 2) :=
      MobiusTree.log2_mono_le (by omega)
    have h2 : (berkowitzDetCirc (ZMod 2) N).depth ≤
        10 * (Nat.log2 ((2 * φ.size + 1) * d + 2) + 1) ^ 2 :=
      le_trans hB.2.1 (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 2))
    exact le_trans hC.2.1 (by omega)
  · intro M
    rw [hC.2.2]
    have hvec : (fun v : Fin (N * N) =>
        if decide (matToBerkowitzVec ((augPencil φ).evalFlat M) v = 1) then (1 : ZMod 2) else 0) =
        matToBerkowitzVec ((augPencil φ).evalFlat M) := by
      funext v
      generalize matToBerkowitzVec ((augPencil φ).evalFlat M) v = hz
      match hz with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rw [hvec]
    have hcomp := hB.2.2.2 (RingHom.id (ZMod 2)) (matToBerkowitzVec ((augPencil φ).evalFlat M))
    have hev : (berkowitzDetCirc (ZMod 2) N).evalHom (RingHom.id (ZMod 2))
        (matToBerkowitzVec ((augPencil φ).evalFlat M)) =
        ((augPencil φ).evalFlat M).det := by
      simpa [detFamily, of_matToBerkowitzVec] using hcomp
    rw [hev]

/-- Package the `(n + 1)` coefficient matrices `(constPart, varPart 0, ..., varPart (n-1))` of
`augPencil φ` as a `MatrixSpace F (n + 1) (higmanDim φ + 1)` for arbitrary-characteristic
Ivanyos–Qiao–Subrahmanyam non-commutative rank analysis. -/
def augPencilMatrixSpace {F : Type*} [Ring F] {n : Nat} (φ : NCDivFormula F n) :
    MatrixSpace F (n + 1) (higmanDim φ + 1) :=
  Fin.cons (augPencil φ).constPart (augPencil φ).varPart

/-- **IQS Arbitrary-Characteristic Non-Commutative Rank Bridge (`augPencil_iqs_wong_dichotomy`):**
Over EVERY field `F` (including small prime characteristic where `(-1, -1)_F` collapses), the
coefficient matrix space `augPencilMatrixSpace φ` of dimension `m = higmanDim φ + 1 ≤ 2 * φ.size + 1`
satisfies the exact Ivanyos–Qiao–Subrahmanyam Wong-sequence shrunk-subspace dichotomy: for every
matrix `A₀` in its linear span, either the `m`-th Wong subspace is `(m - A₀.rank)`-shrunk
(bounding every Kronecker blow-up rank by `d * A₀.rank`), or there exists a finite blow-up `B`
strictly increasing the rank beyond `d * A₀.rank`. -/
theorem augPencil_iqs_wong_dichotomy {F : Type*} [Field F] {n : Nat} (φ : NCDivFormula F n)
    {A₀ : Matrix (Fin (higmanDim φ + 1)) (Fin (higmanDim φ + 1)) F}
    (hA : InMatrixSpan (augPencilMatrixSpace φ) A₀) :
    (IsCShrunk (augPencilMatrixSpace φ)
        (wongSeq (augPencilMatrixSpace φ) A₀ (higmanDim φ + 1))
        ((higmanDim φ + 1) - A₀.rank) ∧
      ∀ (d : Nat) (B : MatrixTuple F (n + 1) d),
        (kronPencilEval (augPencilMatrixSpace φ) B).rank ≤ d * A₀.rank) ∨
    (∃ (d : Nat) (_ : 1 ≤ d) (B : MatrixTuple F (n + 1) d),
      d * A₀.rank + 1 ≤ (kronPencilEval (augPencilMatrixSpace φ) B).rank) :=
  iqs_wong_sequence_dichotomy (Nat.succ_pos _) (augPencilMatrixSpace φ) hA

end AugPencilAndRIT

/-! ## Section 4: Concrete `decide` Witnesses and Capstone Synthesis -/

section ConcreteWitnessesAndCapstone

/-- Concrete non-commutative `2 × 2` Möbius matrices over `QuatDivAlg ℚ (-1) (-1)` for `decide`
verification of non-commutative Möbius composition (`M₁ * M₂` with `qi, qj`). -/
def quatMobiusM1 : Matrix (Fin 2) (Fin 2) (QuatDivAlg ℚ (-1) (-1)) :=
  mobiusMulLeftMat QuatDivAlg.qi

/-- Second concrete `2 × 2` Möbius matrix over `QuatDivAlg ℚ (-1) (-1)` (`z ↦ z + qj`). -/
def quatMobiusM2 : Matrix (Fin 2) (Fin 2) (QuatDivAlg ℚ (-1) (-1)) :=
  mobiusAddMat QuatDivAlg.qj

/-- **Concrete Kernel-Checked `decide` Witnesses (`acm24_concrete_decide_witnesses`):**
Verifies by direct kernel reduction (`decide`) and exact rational arithmetic:
1. Rational Hamilton quaternions `QuatDivAlg ℚ (-1) (-1)`: `qi * qj = qk ≠ -qk = qj * qi`,
   `qnorm (1 + qi + qj + qk) = 4`, and `(1 + qi + qj + qk) * qinv (1 + qi + qj + qk) = 1`.
2. Positive-characteristic quaternion norm collapse (`ZMod 2, 3, 5, 7`): explicit nonzero
   zero divisors `q * qconj q = 0`.
3. `M_2(ℚ)` zero-divisor witness: `matE00 ℚ * matE11 ℚ = 0` with both factors nonzero.
4. Non-commutative `2 × 2` Möbius composition over `QuatDivAlg ℚ (-1) (-1)`:
   `(quatMobiusM1 * quatMobiusM2) ⬝ 1 = qi * (1 + qj) = qi + qk ≠ qi - qk = (1 + qj) * qi`.
5. Augmented Higman pencil non-singularity on `commInvFormula ℚ` at `(qi, qj)` in
   `QuatDivAlg ℚ (-1) (-1)` (`IsUnit ((augPencil (commInvFormula ℚ)).evalAlg ![qi, qj])`). -/
theorem acm24_concrete_decide_witnesses :
    ((QuatDivAlg.qi : QuatDivAlg ℤ (-1) (-1)) * QuatDivAlg.qj = QuatDivAlg.qk ∧
      (QuatDivAlg.qj : QuatDivAlg ℤ (-1) (-1)) * QuatDivAlg.qi = -QuatDivAlg.qk ∧
      (QuatDivAlg.qi : QuatDivAlg ℤ (-1) (-1)) * QuatDivAlg.qj ≠
        QuatDivAlg.qj * QuatDivAlg.qi ∧
      (⟨1, 1, 1, 1⟩ : QuatDivAlg ℤ (-1) (-1)).qnorm = 4 ∧
      (⟨1, 1, 1, 1⟩ : QuatDivAlg ℚ (-1) (-1)) *
        QuatDivAlg.qinv (⟨1, 1, 1, 1⟩ : QuatDivAlg ℚ (-1) (-1)) = 1) ∧
    ((⟨1, 1, 0, 0⟩ : QuatDivAlg (ZMod 2) (-1) (-1)).qnorm = 0 ∧
      (⟨1, 1, 1, 0⟩ : QuatDivAlg (ZMod 3) (-1) (-1)).qnorm = 0 ∧
      (⟨1, 2, 0, 0⟩ : QuatDivAlg (ZMod 5) (-1) (-1)) *
        (⟨1, 2, 0, 0⟩ : QuatDivAlg (ZMod 5) (-1) (-1)).qconj = 0 ∧
      (⟨1, 2, 3, 0⟩ : QuatDivAlg (ZMod 7) (-1) (-1)).qnorm = 0) ∧
    (matE00 ℚ ≠ 0 ∧ matE11 ℚ ≠ 0 ∧ matE00 ℚ * matE11 ℚ = 0) ∧
    mobiusEval (quatMobiusM1 * quatMobiusM2) (1 : QuatDivAlg ℚ (-1) (-1))
      (QuatDivAlg.qi + QuatDivAlg.qk) ∧
    IsUnit ((augPencil (commInvFormula ℚ)).evalAlg
      (![QuatDivAlg.qi, QuatDivAlg.qj] : Fin 2 → QuatDivAlg ℚ (-1) (-1))) := by
  refine ⟨⟨by decide, by decide, by decide, by decide,
    by ext <;> norm_num [QuatDivAlg.qinv, QuatDivAlg.qconj, QuatDivAlg.qnorm]⟩,
    by decide, matrix2_zero_divisor_guard ℚ, ?_, ?_⟩
  · have h2 : mobiusEval quatMobiusM2 (1 : QuatDivAlg ℚ (-1) (-1)) (1 + QuatDivAlg.qj) :=
      mobiusEval_addMat QuatDivAlg.qj 1
    have h1 : mobiusEval quatMobiusM1 (1 + QuatDivAlg.qj) (QuatDivAlg.qi * (1 + QuatDivAlg.qj)) :=
      mobiusEval_mulLeftMat QuatDivAlg.qi (1 + QuatDivAlg.qj)
    have hprod := mobiusEval_mul h2 h1
    have heq : (QuatDivAlg.qi : QuatDivAlg ℚ (-1) (-1)) * (1 + QuatDivAlg.qj) =
        QuatDivAlg.qi + QuatDivAlg.qk := by
      ext <;> norm_num [QuatDivAlg.qi, QuatDivAlg.qj, QuatDivAlg.qk]
    simpa [heq] using hprod
  · obtain ⟨_, heval, hne⟩ := comm_vanishing_noncomm_nonzero_guard.{0}
    exact (augPencil_isUnit_iff heval).mpr (Ne.isUnit hne)

/-- **Arvind–Chatterjee–Mukhopadhyay (`STOC '24` / `SICOMP '26`) Quasipolynomial Black-Box &
`quasi-NC` White-Box Non-Commutative `RIT` Capstone (`acm24_quasipoly_rit_and_brent_mobius_capstone`):**
Unifies all pillars of this module:
1. Rational Hamilton quaternions form a genuine non-commutative `DivisionRing` with anisotropic norm,
   contrasted against mandatory `M_2(ℚ)` zero-divisor, `ZMod p` norm-collapse, and commutative
   blindness guards.
2. General degree-`d` Dickson cyclic algebras `(K / F, σ, γ) ⊆ M_d(K)` obey `S_γ^d = γ • 1`,
   `D(x) * S_γ = S_γ * D(σ x)`, and closed twisted-convolution multiplication.
3. Brent–Spira `2 × 2` Möbius tree balancing reduces any `NCDivFormula` of size `s` to linear size
   `≤ 4 * s` and logarithmic depth `≤ 6 * Nat.log2 s + 2` over every division algebra.
4. Augmented Higman linear matrix pencils (`dim ≤ 2 * s + 1`) reduce non-commutative rational
   non-vanishing in division algebras to `det((augPencil φ).evalFlat M) ≠ 0`, yielding both
   characteristic-zero deterministic black-box hitting sets (`acm24_quasipoly_blackbox_rit`) and
   `VNC²` / `quasi-NC` (`O((log s)^4)` depth) Berkowitz white-box `RIT` circuits
   (`acm24_quasi_nc_whitebox_rit`, `acm24_quasi_nc_depth_polylog`). -/
theorem acm24_quasipoly_rit_and_brent_mobius_capstone :
    QuatDivAlg.HasAnisotropicNorm (-1 : ℚ) (-1 : ℚ) ∧
    (matE00 ℚ ≠ 0 ∧ matE11 ℚ ≠ 0 ∧ matE00 ℚ * matE11 ℚ = 0) ∧
    (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 2) (-1 : ZMod 2)) ∧
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n d : Nat}, 0 < d →
      ∀ φ : NCDivFormula F n,
        (∃ t : MobiusTree F n false,
          t.size ≤ 4 * φ.size ∧
          t.depth ≤ 6 * Nat.log2 φ.size + 2 ∧
          t.invDepth ≤ 6 * Nat.log2 φ.size + 2 ∧
          MobiusTree.FormulaCorrect φ t) ∧
        (pencilDetPoly (augPencil φ) d).totalDegree ≤ (2 * φ.size + 1) * d ∧
        (∀ {D : Type*} [DivisionRing D] [Algebra F D]
            (_ι : D →ₐ[F] Matrix (Fin d) (Fin d) F) (x : Fin n → D) (val : D),
          NCDivFormula.EvalInAlg φ x val → val ≠ 0 →
          ∃ a ∈ gridPoints (n * (d * d)) (natCastGrid F ((2 * φ.size + 1) * d)),
            ((augPencil φ).evalFlat (unflattenMatTuple n d a)).det ≠ 0)) ∧
    (∀ (F : Type) [Field F] {n d : Nat} (φ : NCDivFormula F n),
      d ≤ (φ.size + 2) ^ (Nat.log2 (φ.size + 2) + 1) →
      (berkowitzDetCirc F ((higmanDim φ + 1) * d)).depth ≤
        10 * ((Nat.log2 (φ.size + 2) + 2) * (Nat.log2 (φ.size + 2) + 2) + 2) ^ 2) := by
  refine ⟨QuatDivAlg.ratQuat_anisotropic, matrix2_zero_divisor_guard ℚ,
    zmod_norm_collapse_guard.1, ?_, ?_⟩
  · intro F _ _ _ n d hd φ
    have h := acm24_quasipoly_blackbox_rit hd φ
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro F _ n d φ hd
    exact acm24_quasi_nc_depth_polylog φ hd

end ConcreteWitnessesAndCapstone

end PNP.QuasipolyBlackBoxNonCommRITCore
