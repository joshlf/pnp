/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StrassenHomogenizationCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Truncated Formal Power Series Ring, Recursive Inversion, & `O(d²)` Homogeneous Compilation

This module develops the truncated power-series algebra (`MvPolynomial (Fin n) R` modulo
`⟨X_0, …, X_{n-1}⟩^{d+1}`) and exact `O(d²)` homogeneous circuit inversion engine at the heart of
Volker Strassen's *Vermeidung von Divisionen* (*J. Reine Angew. Math.* 264:184–202, 1973,
`doi:10.1515/crll.1973.264.184`):

1. **Truncated Power-Series Ring `TruncSeries R n d` (`Section 1`):**
   - Represents degree-`≤ d` homogeneous component tuples `Fin (d + 1) → MvPolynomial (Fin n) R`
     equipped with Cauchy-convolution multiplication and a full `CommRing (TruncSeries R n d)`
     instance.
   - Proves that `truncPolyHom d : MvPolynomial (Fin n) R →+* TruncSeries R n d` is a ring
     homomorphism (`trunc_add`, `trunc_sub`, `trunc_mul`, `trunc_C`, `trunc_X`,
     `trunc_mul_eq_zero_of_eq`), recovers exact polynomials `sumTrunc (truncPolyHom d p) = p`
     whenever `p.totalDegree ≤ d`, and proves nilpotency `u.comp 0 = 0 → u ^ (d + 1) = 0`.
2. **Recursive Power-Series Inversion & Geometric Series Equivalence (`Section 2`):**
   - Defines Strassen's recursive inverse `seriesInv d c v` (`w_0 = C c⁻¹`,
     `w_{k+1} = -C c⁻¹ * ∑_{j=0}^k v_{j+1} * w_{k-j}`), proving two-sided invertibility
     (`truncMul_seriesInv_right`, `truncMul_seriesInv_left`), uniqueness (`seriesInv_unique`),
     homogeneity preservation (`isHomogSeries_seriesInv`), and exact equivalence to the
     truncated Neumann geometric series (`seriesInv_eq_geomSeries`):
     `seriesInv d c v = truncC d c⁻¹ * ∑_{m=0}^d (1 - truncC d c⁻¹ * v)^m`.
3. **Exact Compatibility with `FractionRing (MvPolynomial (Fin n) F)` (`Section 3`):**
   - Defines the local ring predicate `DefinedAtOriginFrac r` (`r = p / q` with `q.coeff 0 ≠ 0`)
     and canonical truncation `truncFrac d r`, proving representation-independence
     (`truncFracPair_eq_of_frac_eq`), preservation of `+`, `-`, `*`, `/`, and `algebraMap`, and
     exact polynomial recovery (`sumTrunc_truncFrac_of_eq_poly`, `sumTrunc_truncFrac_algebraMap`).
4. **Exact `O(d²)` Homogeneous Circuit Compilation (`Section 4`):**
   - Compiles `seriesInv d c v` via `emitSeriesInvHomog` in exactly `d * (d + 1) + 2 ≤ 2 * (d + 1)^2`
     syntactically homogeneous gates, and binary truncated division `u * seriesInv d c v` via
     `emitTruncDivHomog` in exactly `d * (d + 1) + 2 + (d + 1)^2 ≤ 3 * (d + 1)^2` homogeneous gates.
-/

namespace PNP.StrassenTruncatedSeriesInversionCore

open scoped BigOperators
open MvPolynomial
open PNP.StrassenHomogenizationCore

/-! ## Section 1: Truncated Power-Series Ring `TruncSeries R n d` -/

/-- Degree-`≤ d` truncated formal power series represented by its tuple of `d + 1` polynomial
components `comp : Fin (d + 1) → MvPolynomial (Fin n) R`. -/
structure TruncSeries (R : Type*) [CommSemiring R] (n d : Nat) where
  -- Degree-`k` component for `0 ≤ k ≤ d`.
  comp : Fin (d + 1) → MvPolynomial (Fin n) R

/-- Extensionality for `TruncSeries`. -/
@[ext]
theorem TruncSeries.ext {R : Type*} [CommSemiring R] {n d : Nat}
    {f g : TruncSeries R n d} (h : ∀ k : Fin (d + 1), f.comp k = g.comp k) : f = g := by
  cases f; cases g; congr; funext k; exact h k

/-- Zero element of `TruncSeries R n d`. -/
noncomputable def TruncSeries.zero {R : Type*} [CommSemiring R] {n d : Nat} : TruncSeries R n d :=
  ⟨fun _ => 0⟩

/-- Multiplicative identity `1` of `TruncSeries R n d`. -/
noncomputable def TruncSeries.one {R : Type*} [CommSemiring R] {n d : Nat} : TruncSeries R n d :=
  ⟨fun k => if k.val = 0 then 1 else 0⟩

/-- Componentwise addition on `TruncSeries R n d`. -/
noncomputable def TruncSeries.add {R : Type*} [CommSemiring R] {n d : Nat}
    (f g : TruncSeries R n d) : TruncSeries R n d :=
  ⟨fun k => f.comp k + g.comp k⟩

/-- Componentwise negation on `TruncSeries R n d`. -/
noncomputable def TruncSeries.neg {R : Type*} [CommRing R] {n d : Nat}
    (f : TruncSeries R n d) : TruncSeries R n d :=
  ⟨fun k => -f.comp k⟩

/-- Componentwise subtraction on `TruncSeries R n d`. -/
noncomputable def TruncSeries.sub {R : Type*} [CommRing R] {n d : Nat}
    (f g : TruncSeries R n d) : TruncSeries R n d :=
  ⟨fun k => f.comp k - g.comp k⟩

/-- Truncated Cauchy-convolution product on `TruncSeries R n d`:
`(truncMul f g)_k = ∑_{i=0}^k f_i * g_{k - i}`. -/
noncomputable def truncMul {R : Type*} [CommSemiring R] {n d : Nat}
    (f g : TruncSeries R n d) : TruncSeries R n d :=
  ⟨fun k => ∑ i ∈ Finset.range (k.val + 1),
    f.comp ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
      g.comp ⟨min (k.val - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

noncomputable instance {R : Type*} [CommSemiring R] {n d : Nat} : Zero (TruncSeries R n d) :=
  ⟨TruncSeries.zero⟩
noncomputable instance {R : Type*} [CommSemiring R] {n d : Nat} : One (TruncSeries R n d) :=
  ⟨TruncSeries.one⟩
noncomputable instance {R : Type*} [CommSemiring R] {n d : Nat} : Add (TruncSeries R n d) :=
  ⟨TruncSeries.add⟩
noncomputable instance {R : Type*} [CommRing R] {n d : Nat} : Neg (TruncSeries R n d) :=
  ⟨TruncSeries.neg⟩
noncomputable instance {R : Type*} [CommRing R] {n d : Nat} : Sub (TruncSeries R n d) :=
  ⟨TruncSeries.sub⟩
noncomputable instance {R : Type*} [CommSemiring R] {n d : Nat} : Mul (TruncSeries R n d) :=
  ⟨truncMul⟩

/-- Component of `0`. -/
@[simp]
theorem TruncSeries.comp_zero_val {R : Type*} [CommSemiring R] {n d : Nat} (k : Fin (d + 1)) :
    (0 : TruncSeries R n d).comp k = 0 := rfl

/-- Component of `1`. -/
@[simp]
theorem TruncSeries.comp_one_val {R : Type*} [CommSemiring R] {n d : Nat} (k : Fin (d + 1)) :
    (1 : TruncSeries R n d).comp k = if k.val = 0 then 1 else 0 := rfl

/-- Component of `f + g`. -/
@[simp]
theorem TruncSeries.comp_add {R : Type*} [CommSemiring R] {n d : Nat}
    (f g : TruncSeries R n d) (k : Fin (d + 1)) :
    (f + g).comp k = f.comp k + g.comp k := rfl

/-- Component of `-f`. -/
@[simp]
theorem TruncSeries.comp_neg {R : Type*} [CommRing R] {n d : Nat}
    (f : TruncSeries R n d) (k : Fin (d + 1)) :
    (-f).comp k = -f.comp k := rfl

/-- Component of `f - g`. -/
@[simp]
theorem TruncSeries.comp_sub {R : Type*} [CommRing R] {n d : Nat}
    (f g : TruncSeries R n d) (k : Fin (d + 1)) :
    (f - g).comp k = f.comp k - g.comp k := rfl

/-- Component formula for `f * g` (`truncMul f g`). -/
theorem TruncSeries.comp_mul {R : Type*} [CommSemiring R] {n d : Nat}
    (f g : TruncSeries R n d) (k : Fin (d + 1)) :
    (f * g).comp k = ∑ i ∈ Finset.range (k.val + 1),
      f.comp ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
        g.comp ⟨min (k.val - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := rfl

private lemma truncMul_comm_aux {R : Type*} [CommSemiring R] {n d : Nat}
    (f g : TruncSeries R n d) : f * g = g * f := by
  apply TruncSeries.ext; intro k
  rw [TruncSeries.comp_mul, TruncSeries.comp_mul,
    ← Finset.sum_range_reflect (fun i =>
      f.comp ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
        g.comp ⟨min (k.val - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : k.val + 1 - 1 - i = k.val - i := by omega
  have hsub2 : k.val - (k.val - i) = i := by omega
  rw [hsub, hsub2, mul_comm]

private lemma truncMul_one_aux {R : Type*} [CommSemiring R] {n d : Nat}
    (f : TruncSeries R n d) : f * 1 = f := by
  apply TruncSeries.ext; intro k
  rw [TruncSeries.comp_mul]
  have hk_mem : k.val ∈ Finset.range (k.val + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  rw [Finset.sum_eq_single k.val]
  · simp only [TruncSeries.comp_one_val, Nat.sub_self, Nat.zero_min, ↓reduceIte, mul_one]
    have hmin : (⟨min k.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = k :=
      Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp k.isLt))
    rw [hmin]
  · intro i hi hne
    have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : min (k.val - i) d ≠ 0 := by
      have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
      have : min (k.val - i) d = k.val - i := Nat.min_eq_left (by omega)
      omega
    simp [TruncSeries.comp_one_val, hpos]
  · intro hnot; exact absurd hk_mem hnot

private lemma truncMul_assoc_aux {R : Type*} [CommSemiring R] {n d : Nat}
    (f g h : TruncSeries R n d) : f * g * h = f * (g * h) := by
  apply TruncSeries.ext; intro k
  have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
  rw [TruncSeries.comp_mul, TruncSeries.comp_mul]
  simp_rw [TruncSeries.comp_mul, Finset.sum_mul, Finset.mul_sum]
  change ∑ a ∈ Finset.range (k.val + 1), ∑ b ∈ Finset.range (min a d + 1),
      f.comp ⟨min b d, _⟩ * g.comp ⟨min (min a d - b) d, _⟩ * h.comp ⟨min (k.val - a) d, _⟩ =
    ∑ b ∈ Finset.range (k.val + 1), ∑ c ∈ Finset.range (min (k.val - b) d + 1),
      f.comp ⟨min b d, _⟩ * (g.comp ⟨min c d, _⟩ * h.comp ⟨min (min (k.val - b) d - c) d, _⟩)
  rw [← Finset.sum_sigma (Finset.range (k.val + 1)) (fun a => Finset.range (min a d + 1))
      (fun p : Σ _ : Nat, Nat =>
        f.comp ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
          g.comp ⟨min (min p.1 d - p.2) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
          h.comp ⟨min (k.val - p.1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩),
    ← Finset.sum_sigma (Finset.range (k.val + 1)) (fun b => Finset.range (min (k.val - b) d + 1))
      (fun q : Σ _ : Nat, Nat =>
        f.comp ⟨min q.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
          (g.comp ⟨min q.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            h.comp ⟨min (min (k.val - q.1) d - q.2) d,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have hma : min p.1 d = p.1 := Nat.min_eq_left (by omega)
    have hmb : min (k.val - p.2) d = k.val - p.2 := Nat.min_eq_left (by omega)
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    have hmb : min (k.val - q.1) d = k.val - q.1 := Nat.min_eq_left (by omega)
    have hmq : min (q.1 + q.2) d = q.1 + q.2 := Nat.min_eq_left (by omega)
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hma : min p.1 d = p.1 := Nat.min_eq_left (by omega)
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hma : min p.1 d = p.1 := Nat.min_eq_left (by omega)
    have hmb : min (k.val - p.2) d = k.val - p.2 := Nat.min_eq_left (by omega)
    have h1 : min (min p.1 d - p.2) d = min (p.1 - p.2) d := by rw [hma]
    have h2 : min (k.val - p.1) d = min (min (k.val - p.2) d - (p.1 - p.2)) d := by
      rw [hmb]; congr 1; omega
    dsimp only
    rw [mul_assoc]
    congr 2
    · congr 1; exact Fin.ext h1
    · congr 1; exact Fin.ext h2

noncomputable instance {R : Type*} [CommRing R] {n d : Nat} : CommRing (TruncSeries R n d) where
  add := TruncSeries.add
  add_assoc a b c := by apply TruncSeries.ext; intro k; exact add_assoc _ _ _
  zero := TruncSeries.zero
  zero_add a := by apply TruncSeries.ext; intro k; exact zero_add _
  add_zero a := by apply TruncSeries.ext; intro k; exact add_zero _
  nsmul := nsmulRec
  neg := TruncSeries.neg
  sub := TruncSeries.sub
  sub_eq_add_neg a b := by apply TruncSeries.ext; intro k; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply TruncSeries.ext; intro k; exact neg_add_cancel _
  add_comm a b := by apply TruncSeries.ext; intro k; exact add_comm _ _
  mul := truncMul
  mul_assoc := truncMul_assoc_aux
  one := TruncSeries.one
  one_mul a := by rw [truncMul_comm_aux, truncMul_one_aux]
  mul_one := truncMul_one_aux
  zero_mul a := by
    apply TruncSeries.ext; intro k
    rw [TruncSeries.comp_mul]; exact Finset.sum_eq_zero fun _ _ => zero_mul _
  mul_zero a := by
    apply TruncSeries.ext; intro k
    rw [TruncSeries.comp_mul]; exact Finset.sum_eq_zero fun _ _ => mul_zero _
  left_distrib a b c := by
    apply TruncSeries.ext; intro k
    simp only [TruncSeries.comp_mul, TruncSeries.comp_add, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply TruncSeries.ext; intro k
    simp only [TruncSeries.comp_mul, TruncSeries.comp_add, add_mul, Finset.sum_add_distrib]
  mul_comm := truncMul_comm_aux

/-- Constant series `C c` embedded at degree `0` in `TruncSeries R n d`. -/
noncomputable def truncC {R : Type*} [CommSemiring R] {n : Nat} (d : Nat) (c : R) :
    TruncSeries R n d :=
  ⟨fun k => if k.val = 0 then MvPolynomial.C c else 0⟩

/-- Coordinate indeterminate `X i` embedded at degree `1` in `TruncSeries R n d`. -/
noncomputable def truncX {R : Type*} [CommSemiring R] {n : Nat} (d : Nat) (i : Fin n) :
    TruncSeries R n d :=
  ⟨fun k => if k.val = 1 then MvPolynomial.X i else 0⟩

/-- Multiplication by a constant series `truncC d c` acts componentwise by `MvPolynomial.C c * ·`. -/
theorem truncC_mul_comp {R : Type*} [CommRing R] {n d : Nat} (c : R)
    (f : TruncSeries R n d) (k : Fin (d + 1)) :
    (truncC d c * f).comp k = MvPolynomial.C c * f.comp k := by
  rw [TruncSeries.comp_mul]
  have h0_mem : 0 ∈ Finset.range (k.val + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  rw [Finset.sum_eq_single 0]
  · simp only [truncC, Nat.zero_min, ↓reduceIte, Nat.sub_zero]
    have hmin : (⟨min k.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = k :=
      Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp k.isLt))
    rw [hmin]
  · intro i hi hne
    have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmin : min i d = i := Nat.min_eq_left (by omega)
    simp [truncC, hmin, hne]
  · intro hnot; exact absurd h0_mem hnot

/-- `truncC d` is multiplicative: `truncC d a * truncC d b = truncC d (a * b)`. -/
theorem truncC_mul_truncC {R : Type*} [CommRing R] {n d : Nat} (a b : R) :
    truncC (n := n) d a * truncC d b = truncC d (a * b) := by
  apply TruncSeries.ext; intro k
  rw [truncC_mul_comp]
  dsimp only [truncC]
  split_ifs with hk
  · rw [map_mul]
  · simp

/-- `truncC d 1 = 1`. -/
@[simp]
theorem truncC_one {R : Type*} [CommSemiring R] {n d : Nat} :
    truncC (R := R) (n := n) d 1 = 1 := by
  apply TruncSeries.ext; intro k; simp [truncC]

/-- Predicate asserting that every degree-`k` component of `f : TruncSeries R n d` is
homogeneous of exact degree `k`. -/
def IsHomogSeries {R : Type*} [CommSemiring R] {n d : Nat} (f : TruncSeries R n d) : Prop :=
  ∀ k : Fin (d + 1), (f.comp k).IsHomogeneous k.val

/-- Recombine a `TruncSeries` into a single polynomial `∑_{k=0}^d f.comp k`. -/
noncomputable def sumTrunc {R : Type*} [CommSemiring R] {n d : Nat} (f : TruncSeries R n d) :
    MvPolynomial (Fin n) R :=
  ∑ k : Fin (d + 1), f.comp k

/-- Canonical truncation ring homomorphism `MvPolynomial (Fin n) R →+* TruncSeries R n d`
sending `p` to `(homogComp 0 p, …, homogComp d p)`. -/
noncomputable def truncPolyHom {R : Type*} [CommRing R] {n : Nat} (d : Nat) :
    MvPolynomial (Fin n) R →+* TruncSeries R n d where
  toFun p := ⟨fun k => homogComp k.val p⟩
  map_one' := by apply TruncSeries.ext; intro k; exact homogComp_one k.val
  map_mul' p q := by
    apply TruncSeries.ext; intro k
    rw [TruncSeries.comp_mul]
    change homogComp k.val (p * q) = _
    rw [homogComp_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : min i d = i := Nat.min_eq_left (by omega)
    have h2 : min (k.val - i) d = k.val - i := Nat.min_eq_left (by omega)
    simp [h1, h2]
  map_zero' := by apply TruncSeries.ext; intro k; exact homogComp_zero k.val
  map_add' p q := by apply TruncSeries.ext; intro k; exact homogComp_add k.val p q

/-- Truncation preserves addition. -/
@[simp]
theorem trunc_add {R : Type*} [CommRing R] {n d : Nat} (p q : MvPolynomial (Fin n) R) :
    truncPolyHom d (p + q) = truncPolyHom d p + truncPolyHom d q :=
  map_add (truncPolyHom d) p q

/-- Truncation preserves subtraction. -/
@[simp]
theorem trunc_sub {R : Type*} [CommRing R] {n d : Nat} (p q : MvPolynomial (Fin n) R) :
    truncPolyHom d (p - q) = truncPolyHom d p - truncPolyHom d q :=
  map_sub (truncPolyHom d) p q

/-- Truncation preserves multiplication (`truncMul`). -/
@[simp]
theorem trunc_mul {R : Type*} [CommRing R] {n d : Nat} (p q : MvPolynomial (Fin n) R) :
    truncPolyHom d (p * q) = truncPolyHom d p * truncPolyHom d q :=
  map_mul (truncPolyHom d) p q

/-- Truncation sends `C c` to `truncC d c`. -/
@[simp]
theorem trunc_C {R : Type*} [CommRing R] {n d : Nat} (c : R) :
    truncPolyHom d (MvPolynomial.C c : MvPolynomial (Fin n) R) = truncC d c := by
  apply TruncSeries.ext; intro k; exact homogComp_C c k.val

/-- Truncation sends `X i` to `truncX d i`. -/
@[simp]
theorem trunc_X {R : Type*} [CommRing R] {n d : Nat} (i : Fin n) :
    truncPolyHom d (MvPolynomial.X i : MvPolynomial (Fin n) R) = truncX d i := by
  apply TruncSeries.ext; intro k; exact homogComp_X i k.val

/-- Truncation sends `1` to `1`. -/
@[simp]
theorem trunc_one {R : Type*} [CommRing R] {n d : Nat} :
    truncPolyHom d (1 : MvPolynomial (Fin n) R) = 1 :=
  map_one (truncPolyHom d)

/-- Truncation sends `0` to `0`. -/
@[simp]
theorem trunc_zero {R : Type*} [CommRing R] {n d : Nat} :
    truncPolyHom d (0 : MvPolynomial (Fin n) R) = 0 :=
  map_zero (truncPolyHom d)

/-- Congruence consequence: equal polynomials have equal truncated products. -/
theorem trunc_mul_eq_zero_of_eq {R : Type*} [CommRing R] {n d : Nat}
    {p q : MvPolynomial (Fin n) R} (h : p = q) :
    truncPolyHom d p - truncPolyHom d q = 0 := by
  rw [h, sub_self]

/-- Every truncated polynomial `truncPolyHom d p` is a homogeneous series. -/
theorem isHomogSeries_truncPoly {R : Type*} [CommRing R] {n d : Nat}
    (p : MvPolynomial (Fin n) R) : IsHomogSeries (truncPolyHom d p) :=
  fun k => isHomogeneous_homogComp k.val p

/-- `IsHomogSeries` is preserved under truncated multiplication. -/
theorem isHomogSeries_mul {R : Type*} [CommRing R] {n d : Nat}
    {f g : TruncSeries R n d} (hf : IsHomogSeries f) (hg : IsHomogSeries g) :
    IsHomogSeries (f * g) := by
  intro k
  rw [TruncSeries.comp_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ k.val fun i hi => ?_
  have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
  have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : min i d = i := Nat.min_eq_left (by omega)
  have h2 : min (k.val - i) d = k.val - i := Nat.min_eq_left (by omega)
  have hmul := (hf ⟨min i d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).mul
    (hg ⟨min (k.val - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  simpa [h1, h2, Nat.add_sub_of_le hi_le] using hmul

/-- Exact polynomial recovery: `sumTrunc (truncPolyHom d p) = p` whenever `p.totalDegree ≤ d`. -/
theorem sumTrunc_truncPoly_eq_of_totalDegree_le {R : Type*} [CommRing R] {n d : Nat}
    {p : MvPolynomial (Fin n) R} (hd : p.totalDegree ≤ d) :
    sumTrunc (truncPolyHom d p) = p :=
  sum_homogComp_fin_eq hd

/-- Any series `u` with zero constant term satisfies `(u ^ m).comp k = 0` for all `k < m`. -/
theorem pow_comp_eq_zero_of_lt {R : Type*} [CommRing R] {n d : Nat}
    {u : TruncSeries R n d} (hu0 : u.comp 0 = 0) :
    ∀ (m : Nat) (k : Fin (d + 1)), k.val < m → (u ^ m).comp k = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
    rw [pow_succ', TruncSeries.comp_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hi_le : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : (⟨min 0 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = 0 :=
        Fin.ext (Nat.zero_min d)
      rw [h0, hu0, zero_mul]
    · have hlt : (⟨min (k.val - i) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)).val < m := by
        dsimp only
        have : min (k.val - i) d = k.val - i := Nat.min_eq_left (by omega)
        omega
      rw [pow_comp_eq_zero_of_lt hu0 m _ hlt, mul_zero]

/-- **Nilpotency in `TruncSeries R n d`:** every series `u` with `u.comp 0 = 0` satisfies
`u ^ (d + 1) = 0`. -/
theorem pow_succ_eq_zero_of_comp_zero {R : Type*} [CommRing R] {n d : Nat}
    {u : TruncSeries R n d} (hu0 : u.comp 0 = 0) :
    u ^ (d + 1) = 0 := by
  apply TruncSeries.ext; intro k
  exact pow_comp_eq_zero_of_lt hu0 (d + 1) k k.isLt

/-- Finite geometric series identity `(1 - u) * ∑_{m=0}^k u^m = 1 - u^{k+1}` in any `CommRing`. -/
theorem one_sub_mul_geom_sum {A : Type*} [CommRing A] (u : A) :
    ∀ k : Nat, (1 - u) * ∑ m ∈ Finset.range (k + 1), u ^ m = 1 - u ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum u k]
    ring

/-! ## Section 2: Recursive Power-Series Inversion & Geometric-Series Equivalence -/

/-- Recursive degree-`k` component of Strassen's truncated power-series inverse:
`w_0 = C c⁻¹`, `w_{k+1} = -C c⁻¹ * ∑_{j=0}^k v_{j+1} * w_{k-j}`. -/
noncomputable def seriesInvAux {F : Type*} [Field F] {n : Nat} (d : Nat) (c : F)
    (v : TruncSeries F n d) : Nat → MvPolynomial (Fin n) F
  | 0 => MvPolynomial.C c⁻¹
  | k + 1 =>
    -(MvPolynomial.C c⁻¹) *
      ∑ j : Fin (k + 1),
        v.comp ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
          seriesInvAux d c v (k - j.val)
termination_by k => k
decreasing_by omega

/-- Strassen's recursive truncated power-series inverse `seriesInv d c v`. -/
noncomputable def seriesInv {F : Type*} [Field F] {n : Nat} (d : Nat) (c : F)
    (v : TruncSeries F n d) : TruncSeries F n d :=
  ⟨fun k => seriesInvAux d c v k.val⟩

/-- Degree-`0` component of `seriesInv d c v` is `C c⁻¹`. -/
@[simp]
theorem seriesInv_comp_zero {F : Type*} [Field F] {n d : Nat} (c : F)
    (v : TruncSeries F n d) :
    (seriesInv d c v).comp 0 = MvPolynomial.C c⁻¹ := by
  simp [seriesInv, seriesInvAux]

/-- Degree-`(k + 1)` recurrence for `seriesInv d c v` (for `k < d`). -/
theorem seriesInv_comp_succ {F : Type*} [Field F] {n d : Nat} (c : F)
    (v : TruncSeries F n d) (k : Nat) (hk : k < d) :
    (seriesInv d c v).comp ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      -(MvPolynomial.C c⁻¹) *
        ∑ j ∈ Finset.range (k + 1),
          v.comp ⟨min (j + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (seriesInv d c v).comp ⟨min (k - j) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
  dsimp only [seriesInv]
  rw [seriesInvAux, Fin.sum_univ_eq_sum_range (fun j =>
    v.comp ⟨min (j + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
      seriesInvAux d c v (k - j)) (k + 1)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmin : min (k - j) d = k - j := Nat.min_eq_left (by omega)
  simp [hmin]

/-- **Right Inverse Law (`truncMul_seriesInv_right`):**
Whenever `v.comp 0 = C c` with `c ≠ 0`, `v * seriesInv d c v = 1` in `TruncSeries F n d`. -/
theorem truncMul_seriesInv_right {F : Type*} [Field F] {n d : Nat} {c : F}
    {v : TruncSeries F n d} (hv0 : v.comp 0 = MvPolynomial.C c) (hc : c ≠ 0) :
    v * seriesInv d c v = 1 := by
  apply TruncSeries.ext; intro k
  rcases k with ⟨kv, hkv⟩
  cases kv with
  | zero =>
    rw [TruncSeries.comp_mul, Finset.sum_range_one]
    have h0 : (⟨min 0 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = 0 :=
      Fin.ext (Nat.zero_min d)
    simp only [Nat.sub_zero, h0, hv0, seriesInv_comp_zero, TruncSeries.comp_one_val, ↓reduceIte]
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  | succ m =>
    have hm : m < d := Nat.lt_of_succ_lt_succ hkv
    rw [TruncSeries.comp_mul, Finset.sum_range_succ']
    have h0 : (⟨min 0 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = 0 :=
      Fin.ext (Nat.zero_min d)
    have hmk : (⟨min (m + 1 - 0) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) =
        ⟨m + 1, hkv⟩ := Fin.ext (Nat.min_eq_left (by omega))
    simp only [h0, hmk, hv0, TruncSeries.comp_one_val, Nat.succ_ne_zero, ↓reduceIte]
    rw [seriesInv_comp_succ c v m hm]
    have hshift :
        ∑ j ∈ Finset.range (m + 1),
          v.comp ⟨min (j + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (seriesInv d c v).comp
              ⟨min (m + 1 - (j + 1)) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ =
        ∑ j ∈ Finset.range (m + 1),
          v.comp ⟨min (j + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (seriesInv d c v).comp ⟨min (m - j) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ m j]
    rw [hshift]
    set S := ∑ j ∈ Finset.range (m + 1),
      v.comp ⟨min (j + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
        (seriesInv d c v).comp ⟨min (m - j) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hcancel : MvPolynomial.C c * (-(MvPolynomial.C c⁻¹) * S) = -S := by
      calc MvPolynomial.C c * (-(MvPolynomial.C c⁻¹) * S)
          = -((MvPolynomial.C c * MvPolynomial.C c⁻¹) * S) := by ring
        _ = -(MvPolynomial.C (c * c⁻¹) * S) := by rw [← map_mul]
        _ = -S := by rw [mul_inv_cancel₀ hc, map_one, one_mul]
    rw [hcancel, add_neg_cancel]

/-- **Left Inverse Law (`truncMul_seriesInv_left`):**
Whenever `v.comp 0 = C c` with `c ≠ 0`, `seriesInv d c v * v = 1` in `TruncSeries F n d`. -/
theorem truncMul_seriesInv_left {F : Type*} [Field F] {n d : Nat} {c : F}
    {v : TruncSeries F n d} (hv0 : v.comp 0 = MvPolynomial.C c) (hc : c ≠ 0) :
    seriesInv d c v * v = 1 := by
  rw [mul_comm]
  exact truncMul_seriesInv_right hv0 hc

/-- **Uniqueness of Truncated Power-Series Inverse (`seriesInv_unique`):**
Any `w : TruncSeries F n d` with `v * w = 1` equals `seriesInv d c v`. -/
theorem seriesInv_unique {F : Type*} [Field F] {n d : Nat} {c : F}
    {v w : TruncSeries F n d} (hv0 : v.comp 0 = MvPolynomial.C c) (hc : c ≠ 0)
    (hw : v * w = 1) : w = seriesInv d c v := by
  calc w = 1 * w := (one_mul w).symm
    _ = (seriesInv d c v * v) * w := by rw [truncMul_seriesInv_left hv0 hc]
    _ = seriesInv d c v * (v * w) := mul_assoc _ _ _
    _ = seriesInv d c v := by rw [hw, mul_one]

private lemma isHomog_seriesInvAux {F : Type*} [Field F] {n d : Nat} (c : F)
    {v : TruncSeries F n d} (hv : IsHomogSeries v) :
    ∀ k : Nat, k ≤ d → (seriesInvAux d c v k).IsHomogeneous k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero =>
      rw [seriesInvAux]
      exact MvPolynomial.isHomogeneous_C (Fin n) c⁻¹
    | succ m =>
      rw [seriesInvAux]
      have hsum : (∑ j : Fin (m + 1),
          v.comp ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            seriesInvAux d c v (m - j.val)).IsHomogeneous (m + 1) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ (m + 1) fun j _ => ?_
        have hj_le : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
        have hmin : min (j.val + 1) d = j.val + 1 := Nat.min_eq_left (by omega)
        have h1 : (v.comp ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).IsHomogeneous
            (j.val + 1) := by
          simpa [hmin] using hv ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        have h2 : (seriesInvAux d c v (m - j.val)).IsHomogeneous (m - j.val) :=
          ih (m - j.val) (by omega) (by omega)
        have hdeg : j.val + 1 + (m - j.val) = m + 1 := by omega
        exact Eq.mp (congrArg (MvPolynomial.IsHomogeneous _) hdeg) (h1.mul h2)
      have hneg : (-(MvPolynomial.C c⁻¹ : MvPolynomial (Fin n) F)).IsHomogeneous 0 :=
        (MvPolynomial.isHomogeneous_C (Fin n) c⁻¹).neg
      simpa using hneg.mul hsum

/-- `seriesInv` preserves homogeneity: if `v` is a homogeneous series, so is `seriesInv d c v`. -/
theorem isHomogSeries_seriesInv {F : Type*} [Field F] {n d : Nat} (c : F)
    {v : TruncSeries F n d} (hv : IsHomogSeries v) :
    IsHomogSeries (seriesInv d c v) :=
  fun k => isHomog_seriesInvAux c hv k.val (Nat.lt_succ_iff.mp k.isLt)

/-- **Neumann / Geometric Series Equivalence (`seriesInv_eq_geomSeries`):**
Strassen's recursive inverse equals the exact truncated geometric series
`c⁻¹ · ∑_{m=0}^d (1 - c⁻¹ · v)^m` in `TruncSeries F n d`. -/
theorem seriesInv_eq_geomSeries {F : Type*} [Field F] {n d : Nat} {c : F}
    {v : TruncSeries F n d} (hv0 : v.comp 0 = MvPolynomial.C c) (hc : c ≠ 0) :
    seriesInv d c v =
      truncC d c⁻¹ * ∑ m ∈ Finset.range (d + 1), (1 - truncC d c⁻¹ * v) ^ m := by
  symm
  apply seriesInv_unique hv0 hc
  let u : TruncSeries F n d := 1 - truncC d c⁻¹ * v
  have hu0 : u.comp 0 = 0 := by
    simp only [u, TruncSeries.comp_sub, TruncSeries.comp_one_val, Fin.val_zero, ↓reduceIte,
      truncC_mul_comp, hv0]
    rw [← map_mul, inv_mul_cancel₀ hc, map_one, sub_self]
  have hnil : u ^ (d + 1) = 0 := pow_succ_eq_zero_of_comp_zero hu0
  have hgeom : (1 - u) * ∑ m ∈ Finset.range (d + 1), u ^ m = 1 := by
    rw [one_sub_mul_geom_sum, hnil, sub_zero]
  have h1mu : 1 - u = truncC d c⁻¹ * v := by dsimp only [u]; ring
  calc v * (truncC d c⁻¹ * ∑ m ∈ Finset.range (d + 1), u ^ m)
      = (truncC d c⁻¹ * v) * ∑ m ∈ Finset.range (d + 1), u ^ m := by ring
    _ = (1 - u) * ∑ m ∈ Finset.range (d + 1), u ^ m := by rw [h1mu]
    _ = 1 := hgeom

/-! ## Section 3: Exact Compatibility with `FractionRing (MvPolynomial (Fin n) F)` -/

/-- Predicate asserting that a rational function `r ∈ FractionRing (MvPolynomial (Fin n) F)` is
regular (defined) at the origin `0`: it has a representation `r = p / q` with `q.coeff 0 ≠ 0`. -/
def DefinedAtOriginFrac {F : Type*} [Field F] {n : Nat}
    (r : FractionRing (MvPolynomial (Fin n) F)) : Prop :=
  ∃ p q : MvPolynomial (Fin n) F,
    q.coeff 0 ≠ 0 ∧
    r = algebraMap (MvPolynomial (Fin n) F) _ p / algebraMap (MvPolynomial (Fin n) F) _ q

/-- Truncated power-series expansion of an explicit fraction pair `(p, q)` at the origin. -/
noncomputable def truncFracPair {F : Type*} [Field F] {n : Nat} (d : Nat)
    (p q : MvPolynomial (Fin n) F) : TruncSeries F n d :=
  truncPolyHom d p * seriesInv d (q.coeff 0) (truncPolyHom d q)

private lemma algebraMap_frac_ne_zero {F : Type*} [Field F] {n : Nat}
    {q : MvPolynomial (Fin n) F} (hq : q.coeff 0 ≠ 0) :
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) q ≠ 0 := by
  intro h0
  have hq0 : q = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
      (by rw [map_zero]; exact h0)
  exact hq (by simp [hq0])

private lemma truncPolyHom_comp_zero {R : Type*} [CommRing R] {n d : Nat}
    (p : MvPolynomial (Fin n) R) :
    (truncPolyHom d p).comp 0 = MvPolynomial.C (p.coeff 0) :=
  homogComp_zero_eq_C_coeff_zero p

/-- **Representation Independence (`truncFracPair_eq_of_frac_eq`):**
Equal rational functions in `FractionRing` with nonzero constant-term denominators have
identical degree-`≤ d` truncated power series. -/
theorem truncFracPair_eq_of_frac_eq {F : Type*} [Field F] {n d : Nat}
    {p₁ q₁ p₂ q₂ : MvPolynomial (Fin n) F}
    (hq₁ : q₁.coeff 0 ≠ 0) (hq₂ : q₂.coeff 0 ≠ 0)
    (heq : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p₁ /
        algebraMap (MvPolynomial (Fin n) F) _ q₁ =
      algebraMap (MvPolynomial (Fin n) F) _ p₂ /
        algebraMap (MvPolynomial (Fin n) F) _ q₂) :
    truncFracPair d p₁ q₁ = truncFracPair d p₂ q₂ := by
  have hq₁' := algebraMap_frac_ne_zero hq₁
  have hq₂' := algebraMap_frac_ne_zero hq₂
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) F)
      (FractionRing (MvPolynomial (Fin n) F))
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hq₁' hq₂').mp heq
  have htcross : truncPolyHom d p₁ * truncPolyHom d q₂ = truncPolyHom d p₂ * truncPolyHom d q₁ := by
    rw [← trunc_mul, ← trunc_mul, hcross]
  have hinv₁ : truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₁) hq₁
  have hinv₂ : truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₂) hq₂
  unfold truncFracPair
  calc truncPolyHom d p₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁)
      = truncPolyHom d p₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
          (truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) := by
        rw [hinv₂, mul_one]
    _ = (truncPolyHom d p₁ * truncPolyHom d q₂) *
          (seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
            seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) := by ring
    _ = (truncPolyHom d p₂ * truncPolyHom d q₁) *
          (seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
            seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) := by rw [htcross]
    _ = truncPolyHom d p₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) *
          (truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁)) := by ring
    _ = truncPolyHom d p₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) := by
        rw [hinv₁, mul_one]

/-- Canonical degree-`≤ d` truncated power series of any rational function regular at `0`. -/
noncomputable def truncFrac {F : Type*} [Field F] {n : Nat} (d : Nat)
    (r : FractionRing (MvPolynomial (Fin n) F)) (hr : DefinedAtOriginFrac r) :
    TruncSeries F n d :=
  truncFracPair d hr.choose hr.choose_spec.choose

private lemma truncFrac_proof_irrel {F : Type*} [Field F] {n d : Nat}
    {r₁ r₂ : FractionRing (MvPolynomial (Fin n) F)} (hr₁ : DefinedAtOriginFrac r₁)
    (hr₂ : DefinedAtOriginFrac r₂) (h : r₁ = r₂) :
    truncFrac d r₁ hr₁ = truncFrac d r₂ hr₂ := by
  subst h; rfl

/-- `truncFrac d r hr` equals `truncFracPair d p q` for ANY representation `r = p / q` with
`q.coeff 0 ≠ 0`. -/
theorem truncFrac_eq_pair {F : Type*} [Field F] {n d : Nat}
    {r : FractionRing (MvPolynomial (Fin n) F)} (hr : DefinedAtOriginFrac r)
    {p q : MvPolynomial (Fin n) F} (hq : q.coeff 0 ≠ 0)
    (heq : r = algebraMap (MvPolynomial (Fin n) F) _ p / algebraMap (MvPolynomial (Fin n) F) _ q) :
    truncFrac d r hr = truncFracPair d p q :=
  truncFracPair_eq_of_frac_eq hr.choose_spec.choose_spec.1 hq
    (hr.choose_spec.choose_spec.2.symm.trans heq)

/-- Every polynomial embedded in `FractionRing` is regular at `0`. -/
theorem definedAtOriginFrac_algebraMap {F : Type*} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    DefinedAtOriginFrac
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p) :=
  ⟨p, 1, by simp, by simp⟩

/-- `truncFrac` restricts to `truncPolyHom` on polynomials. -/
theorem truncFrac_algebraMap {F : Type*} [Field F] {n d : Nat}
    (p : MvPolynomial (Fin n) F)
    (hr : DefinedAtOriginFrac
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p)) :
    truncFrac d (algebraMap (MvPolynomial (Fin n) F) _ p) hr = truncPolyHom d p := by
  rw [truncFrac_eq_pair hr (p := p) (q := 1) (by simp) (by simp)]
  unfold truncFracPair
  have h1 : seriesInv d ((1 : MvPolynomial (Fin n) F).coeff 0)
      (truncPolyHom d (1 : MvPolynomial (Fin n) F)) = 1 :=
    (seriesInv_unique
      (truncPolyHom_comp_zero (1 : MvPolynomial (Fin n) F)) (by simp) (by simp)).symm
  rw [h1, mul_one]

/-- Degree-`0` component of `truncFracPair d p q` is `C (p.coeff 0 / q.coeff 0)`. -/
theorem truncFracPair_comp_zero {F : Type*} [Field F] {n d : Nat}
    (p q : MvPolynomial (Fin n) F) :
    (truncFracPair d p q).comp 0 = MvPolynomial.C (p.coeff 0 / q.coeff 0) := by
  unfold truncFracPair
  rw [TruncSeries.comp_mul]
  simp only [Fin.val_zero, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
  have h0 : (⟨min 0 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = 0 :=
    Fin.ext (Nat.zero_min d)
  simp only [h0, seriesInv_comp_zero]
  rw [truncPolyHom_comp_zero, ← map_mul, div_eq_mul_inv]

/-- `DefinedAtOriginFrac` is closed under addition, and `truncFrac` preserves addition. -/
theorem truncFrac_add {F : Type*} [Field F] {n d : Nat}
    {r₁ r₂ : FractionRing (MvPolynomial (Fin n) F)}
    (hr₁ : DefinedAtOriginFrac r₁) (hr₂ : DefinedAtOriginFrac r₂) :
    ∃ hr : DefinedAtOriginFrac (r₁ + r₂),
      truncFrac d (r₁ + r₂) hr = truncFrac d r₁ hr₁ + truncFrac d r₂ hr₂ := by
  rcases hr₁ with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hr₂ with ⟨p₂, q₂, hq₂, rfl⟩
  have hq₁' := algebraMap_frac_ne_zero hq₁
  have hq₂' := algebraMap_frac_ne_zero hq₂
  have hq12 : (q₁ * q₂).coeff 0 ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq]
    exact mul_ne_zero hq₁ hq₂
  have hadd : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p₁ /
        algebraMap (MvPolynomial (Fin n) F) _ q₁ +
      algebraMap (MvPolynomial (Fin n) F) _ p₂ / algebraMap (MvPolynomial (Fin n) F) _ q₂ =
      algebraMap (MvPolynomial (Fin n) F) _ (p₁ * q₂ + p₂ * q₁) /
        algebraMap (MvPolynomial (Fin n) F) _ (q₁ * q₂) := by
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁' hq₂']
    ring
  have hr : DefinedAtOriginFrac _ := ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, hq12, hadd⟩
  refine ⟨hr, ?_⟩
  rw [truncFrac_eq_pair hr hq12 hadd,
    truncFrac_eq_pair ⟨p₁, q₁, hq₁, rfl⟩ hq₁ rfl,
    truncFrac_eq_pair ⟨p₂, q₂, hq₂, rfl⟩ hq₂ rfl]
  unfold truncFracPair
  have hinv₁ : truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₁) hq₁
  have hinv₂ : truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₂) hq₂
  have hinv12 : seriesInv d ((q₁ * q₂).coeff 0) (truncPolyHom d (q₁ * q₂)) =
      seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
        seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) := by
    symm
    apply seriesInv_unique (truncPolyHom_comp_zero (q₁ * q₂)) hq12
    rw [trunc_mul]
    calc truncPolyHom d q₁ * truncPolyHom d q₂ *
          (seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
            seriesInv d (q₂.coeff 0) (truncPolyHom d q₂))
        = (truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁)) *
          (truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) := by ring
      _ = 1 := by rw [hinv₁, hinv₂, mul_one]
  rw [hinv12, trunc_add, trunc_mul, trunc_mul]
  calc (truncPolyHom d p₁ * truncPolyHom d q₂ + truncPolyHom d p₂ * truncPolyHom d q₁) *
        (seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
          seriesInv d (q₂.coeff 0) (truncPolyHom d q₂))
      = truncPolyHom d p₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
          (truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) +
        truncPolyHom d p₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) *
          (truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁)) := by ring
    _ = truncPolyHom d p₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) +
        truncPolyHom d p₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) := by
      rw [hinv₁, hinv₂, mul_one, mul_one]

/-- `DefinedAtOriginFrac` is closed under subtraction, and `truncFrac` preserves subtraction. -/
theorem truncFrac_sub {F : Type*} [Field F] {n d : Nat}
    {r₁ r₂ : FractionRing (MvPolynomial (Fin n) F)}
    (hr₁ : DefinedAtOriginFrac r₁) (hr₂ : DefinedAtOriginFrac r₂) :
    ∃ hr : DefinedAtOriginFrac (r₁ - r₂),
      truncFrac d (r₁ - r₂) hr = truncFrac d r₁ hr₁ - truncFrac d r₂ hr₂ := by
  have hneg : ∃ hrn : DefinedAtOriginFrac (-r₂), truncFrac d (-r₂) hrn = -truncFrac d r₂ hr₂ := by
    rcases hr₂ with ⟨p₂, q₂, hq₂, rfl⟩
    have hrn : DefinedAtOriginFrac _ := ⟨-p₂, q₂, hq₂, by rw [map_neg, neg_div]⟩
    refine ⟨hrn, ?_⟩
    rw [truncFrac_eq_pair hrn hq₂ (by rw [map_neg, neg_div]),
      truncFrac_eq_pair ⟨p₂, q₂, hq₂, rfl⟩ hq₂ rfl]
    unfold truncFracPair
    rw [map_neg, neg_mul]
  obtain ⟨hrn, htr_neg⟩ := hneg
  obtain ⟨hr, htr_add⟩ := truncFrac_add (d := d) hr₁ hrn
  refine ⟨by rwa [sub_eq_add_neg], ?_⟩
  rw [truncFrac_proof_irrel (by rwa [sub_eq_add_neg]) hr (sub_eq_add_neg r₁ r₂),
    htr_add, htr_neg, sub_eq_add_neg]

/-- `DefinedAtOriginFrac` is closed under multiplication, and `truncFrac` preserves multiplication. -/
theorem truncFrac_mul {F : Type*} [Field F] {n d : Nat}
    {r₁ r₂ : FractionRing (MvPolynomial (Fin n) F)}
    (hr₁ : DefinedAtOriginFrac r₁) (hr₂ : DefinedAtOriginFrac r₂) :
    ∃ hr : DefinedAtOriginFrac (r₁ * r₂),
      truncFrac d (r₁ * r₂) hr = truncFrac d r₁ hr₁ * truncFrac d r₂ hr₂ := by
  rcases hr₁ with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hr₂ with ⟨p₂, q₂, hq₂, rfl⟩
  have hq12 : (q₁ * q₂).coeff 0 ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq]
    exact mul_ne_zero hq₁ hq₂
  have hmul : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p₁ /
        algebraMap (MvPolynomial (Fin n) F) _ q₁ *
      (algebraMap (MvPolynomial (Fin n) F) _ p₂ / algebraMap (MvPolynomial (Fin n) F) _ q₂) =
      algebraMap (MvPolynomial (Fin n) F) _ (p₁ * p₂) /
        algebraMap (MvPolynomial (Fin n) F) _ (q₁ * q₂) := by
    rw [map_mul, map_mul]; ring
  have hr : DefinedAtOriginFrac _ := ⟨p₁ * p₂, q₁ * q₂, hq12, hmul⟩
  refine ⟨hr, ?_⟩
  rw [truncFrac_eq_pair hr hq12 hmul,
    truncFrac_eq_pair ⟨p₁, q₁, hq₁, rfl⟩ hq₁ rfl,
    truncFrac_eq_pair ⟨p₂, q₂, hq₂, rfl⟩ hq₂ rfl]
  unfold truncFracPair
  have hinv₁ : truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₁) hq₁
  have hinv₂ : truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₂) hq₂
  have hinv12 : seriesInv d ((q₁ * q₂).coeff 0) (truncPolyHom d (q₁ * q₂)) =
      seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
        seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) := by
    symm
    apply seriesInv_unique (truncPolyHom_comp_zero (q₁ * q₂)) hq12
    rw [trunc_mul]
    calc truncPolyHom d q₁ * truncPolyHom d q₂ *
          (seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
            seriesInv d (q₂.coeff 0) (truncPolyHom d q₂))
        = (truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁)) *
          (truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) := by ring
      _ = 1 := by rw [hinv₁, hinv₂, mul_one]
  rw [hinv12, trunc_mul]; ring

/-- `truncFrac` compatibility with division: whenever `r₂` has nonzero constant term `c`
(`(truncFrac d r₂ hr₂).comp 0 = C c`, `c ≠ 0`), `r₁ / r₂` is regular at `0` and its truncation
equals `truncFrac d r₁ hr₁ * seriesInv d c (truncFrac d r₂ hr₂)`. -/
theorem truncFrac_div {F : Type*} [Field F] {n d : Nat}
    {r₁ r₂ : FractionRing (MvPolynomial (Fin n) F)}
    (hr₁ : DefinedAtOriginFrac r₁) (hr₂ : DefinedAtOriginFrac r₂)
    {c : F} (hc0 : (truncFrac d r₂ hr₂).comp 0 = MvPolynomial.C c) (hc : c ≠ 0) :
    ∃ hr : DefinedAtOriginFrac (r₁ / r₂),
      truncFrac d (r₁ / r₂) hr = truncFrac d r₁ hr₁ * seriesInv d c (truncFrac d r₂ hr₂) := by
  rcases hr₁ with ⟨p₁, q₁, hq₁, rfl⟩
  rcases hr₂ with ⟨p₂, q₂, hq₂, rfl⟩
  have hc_eq : c = p₂.coeff 0 / q₂.coeff 0 := by
    rw [truncFrac_eq_pair ⟨p₂, q₂, hq₂, rfl⟩ hq₂ rfl, truncFracPair_comp_zero] at hc0
    exact (MvPolynomial.C_injective (Fin n) F hc0).symm
  have hp₂ : p₂.coeff 0 ≠ 0 := by
    intro h0; apply hc; rw [hc_eq, h0, zero_div]
  have hq1p2 : (q₁ * p₂).coeff 0 ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
      MvPolynomial.constantCoeff_eq]
    exact mul_ne_zero hq₁ hp₂
  have hdiv : (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) p₁ /
        algebraMap (MvPolynomial (Fin n) F) _ q₁) /
      (algebraMap (MvPolynomial (Fin n) F) _ p₂ / algebraMap (MvPolynomial (Fin n) F) _ q₂) =
      algebraMap (MvPolynomial (Fin n) F) _ (p₁ * q₂) /
        algebraMap (MvPolynomial (Fin n) F) _ (q₁ * p₂) := by
    rw [map_mul, map_mul, div_div_div_eq]
  have hr : DefinedAtOriginFrac _ := ⟨p₁ * q₂, q₁ * p₂, hq1p2, hdiv⟩
  refine ⟨hr, ?_⟩
  rw [truncFrac_eq_pair hr hq1p2 hdiv,
    truncFrac_eq_pair ⟨p₁, q₁, hq₁, rfl⟩ hq₁ rfl,
    truncFrac_eq_pair ⟨p₂, q₂, hq₂, rfl⟩ hq₂ rfl]
  have hinv_p₂ : truncPolyHom d p₂ * seriesInv d (p₂.coeff 0) (truncPolyHom d p₂) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero p₂) hp₂
  have hinv_q₁ : truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₁) hq₁
  have hinv_q₂ : truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) = 1 :=
    truncMul_seriesInv_right (truncPolyHom_comp_zero q₂) hq₂
  have hinv_r₂ : seriesInv d c (truncFracPair d p₂ q₂) =
      truncPolyHom d q₂ * seriesInv d (p₂.coeff 0) (truncPolyHom d p₂) := by
    symm
    apply seriesInv_unique (by rw [truncFracPair_comp_zero, ← hc_eq]) hc
    unfold truncFracPair
    calc truncPolyHom d p₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂) *
          (truncPolyHom d q₂ * seriesInv d (p₂.coeff 0) (truncPolyHom d p₂))
        = (truncPolyHom d p₂ * seriesInv d (p₂.coeff 0) (truncPolyHom d p₂)) *
          (truncPolyHom d q₂ * seriesInv d (q₂.coeff 0) (truncPolyHom d q₂)) := by ring
      _ = 1 := by rw [hinv_p₂, hinv_q₂, mul_one]
  have hinv_q1p2 : seriesInv d ((q₁ * p₂).coeff 0) (truncPolyHom d (q₁ * p₂)) =
      seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
        seriesInv d (p₂.coeff 0) (truncPolyHom d p₂) := by
    symm
    apply seriesInv_unique (truncPolyHom_comp_zero (q₁ * p₂)) hq1p2
    rw [trunc_mul]
    calc truncPolyHom d q₁ * truncPolyHom d p₂ *
          (seriesInv d (q₁.coeff 0) (truncPolyHom d q₁) *
            seriesInv d (p₂.coeff 0) (truncPolyHom d p₂))
        = (truncPolyHom d q₁ * seriesInv d (q₁.coeff 0) (truncPolyHom d q₁)) *
          (truncPolyHom d p₂ * seriesInv d (p₂.coeff 0) (truncPolyHom d p₂)) := by ring
      _ = 1 := by rw [hinv_q₁, hinv_p₂, mul_one]
  rw [hinv_r₂]
  unfold truncFracPair
  rw [hinv_q1p2, trunc_mul]; ring

/-- **Exact Polynomial Recovery from Quotient (`sumTrunc_truncFrac_of_eq_poly`):**
If `p = q * f` in `MvPolynomial (Fin n) F` with `q.coeff 0 ≠ 0` and `f.totalDegree ≤ d`, then
`truncPolyHom d f = truncPolyHom d p * seriesInv d (q.coeff 0) (truncPolyHom d q)` and
`sumTrunc (truncFracPair d p q) = f`. -/
theorem sumTrunc_truncFrac_of_eq_poly {F : Type*} [Field F] {n d : Nat}
    {p q f : MvPolynomial (Fin n) F} (hq : q.coeff 0 ≠ 0) (heq : p = q * f)
    (hdeg : f.totalDegree ≤ d) :
    truncPolyHom d f = truncFracPair d p q ∧ sumTrunc (truncFracPair d p q) = f := by
  have htrunc : truncPolyHom d f = truncFracPair d p q := by
    unfold truncFracPair
    rw [heq, trunc_mul]
    have hinv := truncMul_seriesInv_right (d := d) (truncPolyHom_comp_zero q) hq
    calc truncPolyHom d f = 1 * truncPolyHom d f := (one_mul _).symm
      _ = (truncPolyHom d q * seriesInv d (q.coeff 0) (truncPolyHom d q)) * truncPolyHom d f := by
        rw [hinv]
      _ = truncPolyHom d q * truncPolyHom d f * seriesInv d (q.coeff 0) (truncPolyHom d q) := by
        ring
  exact ⟨htrunc, by rw [← htrunc]; exact sumTrunc_truncPoly_eq_of_totalDegree_le hdeg⟩

/-- **Exact Polynomial Recovery from `FractionRing` (`sumTrunc_truncFrac_algebraMap`):**
If `r = algebraMap _ _ f` is regular at `0` and `f.totalDegree ≤ d`, then
`sumTrunc (truncFrac d r hr) = f`. -/
theorem sumTrunc_truncFrac_algebraMap {F : Type*} [Field F] {n d : Nat}
    {r : FractionRing (MvPolynomial (Fin n) F)} (hr : DefinedAtOriginFrac r)
    {f : MvPolynomial (Fin n) F} (heq : r = algebraMap (MvPolynomial (Fin n) F) _ f)
    (hdeg : f.totalDegree ≤ d) :
    sumTrunc (truncFrac d r hr) = f := by
  subst heq
  rw [truncFrac_algebraMap f hr]
  exact sumTrunc_truncPoly_eq_of_totalDegree_le hdeg

/-! ## Section 4: Exact `O(d²)` Homogeneous Circuit Compilation of `seriesInv` & Division -/

/-- Emit degree-`(k + 1)` recursive inverse step `-C c⁻¹ * ∑_{j=0}^k v_{j+1} * w_{k-j}` using
`k + 1` multiplications, `k` additions, and `1` final multiplication (`2 * k + 2` gates total). -/
def emitSeriesInvStep {F : Type*} {n : Nat} (d k negCInvW : Nat)
    (wv : Fin (d + 1) → Nat) (curWs : List Nat) (gs : List (HomogGate F n)) :
    List (HomogGate F n) × Nat :=
  let base := gs.length
  let prods : List (HomogGate F n) := List.ofFn fun j : Fin (k + 1) =>
    HomogGate.mul
      (wv ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (curWs.getD (k - j.val) 0)
  let prodWires : List Nat := List.ofFn fun j : Fin (k + 1) => base + j.val
  let (gs₁, sumW) := emitHomogSumSameDeg (k + 1) (gs ++ prods) prodWires
  (gs₁ ++ [.mul negCInvW sumW], gs₁.length)

/-- Emit degrees `1..m` of `seriesInv` sequentially. -/
def emitSeriesInvAux {F : Type*} {n : Nat} (d negCInvW : Nat) (wv : Fin (d + 1) → Nat) :
    Nat → List (HomogGate F n) → List Nat → List (HomogGate F n) × List Nat
  | 0, gs, curWs => (gs, curWs)
  | m + 1, gs, curWs =>
    let (gs₁, ws₁) := emitSeriesInvAux d negCInvW wv m gs curWs
    let (gs₂, wNext) := emitSeriesInvStep d m negCInvW wv ws₁ gs₁
    (gs₂, ws₁ ++ [wNext])

/-- Compile `seriesInv d c v` into syntactically homogeneous gates in exactly
`d * (d + 1) + 2 ≤ 2 * (d + 1)^2` gates. -/
def emitSeriesInvHomog {F : Type*} [Field F] {n : Nat} (d : Nat) (c : F)
    (wv : Fin (d + 1) → Nat) (gs : List (HomogGate F n)) :
    List (HomogGate F n) × (Fin (d + 1) → Nat) :=
  let w0 := gs.length
  let negCInvW := gs.length + 1
  let gs0 := gs ++ [.const c⁻¹, .const (-c⁻¹)]
  let (gs', ws) := emitSeriesInvAux d negCInvW wv d gs0 [w0]
  (gs', fun k => ws.getD k.val 0)

/-- Compile truncated binary division `u * seriesInv d c v` into syntactically homogeneous gates
in exactly `d * (d + 1) + 2 + (d + 1)^2 ≤ 3 * (d + 1)^2` gates. -/
def emitTruncDivHomog {F : Type*} [Field F] {n : Nat} (d : Nat) (c : F)
    (wu wv : Fin (d + 1) → Nat) (gs : List (HomogGate F n)) :
    List (HomogGate F n) × (Fin (d + 1) → Nat) :=
  let (gs₁, wInv) := emitSeriesInvHomog d c wv gs
  emitTruncMulHomog d wu wInv gs₁

private lemma getD_append_left_s {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_s {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma emitSeriesInvStep_spec {F : Type*} [Field F] {n : Nat} (d k negCInvW : Nat)
    (hk : k < d) (c : F) (v : TruncSeries F n d)
    (wv : Fin (d + 1) → Nat) (curWs : List Nat) (gs : List (HomogGate F n))
    (hvalid : homogGatesValid [] gs = true)
    (hnegW : negCInvW < gs.length ∧ (evalHomogDegs [] gs).getD negCInvW 0 = 0 ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD negCInvW 0 = MvPolynomial.C (-c⁻¹))
    (hwv : ∀ j : Fin (d + 1), wv j < gs.length ∧
      (evalHomogDegs [] gs).getD (wv j) 0 = j.val ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wv j) 0 = v.comp j)
    (hcur : ∀ (i : Nat) (hi : i ≤ k), curWs.getD i 0 < gs.length ∧
      (evalHomogDegs [] gs).getD (curWs.getD i 0) 0 = i ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (curWs.getD i 0) 0 =
        (seriesInv d c v).comp ⟨i, by omega⟩) :
    let res := emitSeriesInvStep d k negCInvW wv curWs gs
    ∃ ext : List (HomogGate F n),
      res.1 = gs ++ ext ∧
      ext.length = 2 * k + 2 ∧
      homogGatesValid [] res.1 = true ∧
      res.2 < res.1.length ∧
      (evalHomogDegs [] res.1).getD res.2 0 = k + 1 ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD res.2 0 =
        (seriesInv d c v).comp ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  unfold emitSeriesInvStep
  set prods : List (HomogGate F n) := List.ofFn fun j : Fin (k + 1) =>
    HomogGate.mul
      (wv ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      (curWs.getD (k - j.val) 0)
  set prodWires : List Nat := List.ofFn fun j : Fin (k + 1) => gs.length + j.val
  have hdl : (evalHomogDegs [] gs).length = gs.length := by simp [evalHomogDegs_length]
  have hlayer : ∀ (j : Nat) (hj : j < prods.length),
      (prods[j]'hj).valid (evalHomogDegs [] gs) = true := by
    intro j hj
    have hj_lt : j < k + 1 := by simpa [prods] using hj
    simp only [prods, List.getElem_ofFn, HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq, hdl]
    exact ⟨(hwv _).1, (hcur (k - j) (by omega)).1⟩
  obtain ⟨hmid_val, hmid_deg, hmid_ev⟩ := evalHomogLayer_spec gs prods hvalid hlayer
  have hpw : ∀ w ∈ prodWires, w < (gs ++ prods).length ∧
      (evalHomogDegs [] (gs ++ prods)).getD w 0 = k + 1 := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hw
    have hj_lt : j.val < prods.length := by rw [List.length_ofFn]; exact j.isLt
    refine ⟨by rw [List.length_append, List.length_ofFn]; exact Nat.add_lt_add_left j.isLt _, ?_⟩
    rw [hmid_deg j.val hj_lt]
    simp only [prods, List.getElem_ofFn, HomogGate.degStep]
    rw [(hwv _).2.1, (hcur (k - j.val) (by omega)).2.1]
    dsimp only
    have hj_le : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hmin : min (j.val + 1) d = j.val + 1 := Nat.min_eq_left (by omega)
    rw [hmin]
    omega
  obtain ⟨extSum, heqSum, hneSum, _, hvalSum, houtSum, hdegSum, hevSum⟩ :=
    emitHomogSumSameDeg_spec (k + 1) (gs ++ prods) prodWires hmid_val hpw
  have hlenSum : extSum.length = k := by simpa [prodWires] using hneSum (by simp [prodWires])
  set resSum := emitHomogSumSameDeg (k + 1) (gs ++ prods) prodWires
  have hresSum_eq : resSum.1 = gs ++ (prods ++ extSum) := by rw [heqSum, List.append_assoc]
  have hneg_lt : negCInvW < resSum.1.length := by
    rw [hresSum_eq, List.length_append]; have := hnegW.1; omega
  have hneg_deg : (evalHomogDegs [] resSum.1).getD negCInvW 0 = 0 := by
    rw [hresSum_eq, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
      simp [evalHomogDegs_length]; exact hnegW.1)]
    exact hnegW.2.1
  have hneg_ev : (evalHomogGates MvPolynomial.C MvPolynomial.X [] resSum.1).getD negCInvW 0 =
      MvPolynomial.C (-c⁻¹) := by
    rw [hresSum_eq, evalHomogGates_append]
    rw [evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _ (prods ++ extSum) (by
      rw [evalHomogGates_length]; simp; exact hnegW.1)]
    exact hnegW.2.2
  have hdl1 : (evalHomogDegs [] resSum.1).length = resSum.1.length := by simp [evalHomogDegs_length]
  have hvl1 : (evalHomogGates MvPolynomial.C MvPolynomial.X [] resSum.1).length = resSum.1.length := by
    simp [evalHomogGates_length]
  refine ⟨prods ++ extSum ++ [.mul negCInvW resSum.2], ?_, ?_, ?_, by simp, ?_, ?_⟩
  · change resSum.1 ++ [.mul negCInvW resSum.2] = _
    rw [hresSum_eq, List.append_assoc]
  · simp [prods, hlenSum]; omega
  · change homogGatesValid [] (resSum.1 ++ [.mul negCInvW resSum.2]) = true
    rw [homogGatesValid_append, hvalSum, Bool.true_and]
    simp only [homogGatesValid, HomogGate.valid, Bool.and_eq_true, decide_eq_true_eq, hdl1]
    exact ⟨⟨hneg_lt, houtSum⟩, trivial⟩
  · change (evalHomogDegs [] (resSum.1 ++ [.mul negCInvW resSum.2])).getD resSum.1.length 0 = k + 1
    rw [evalHomogDegs_append]
    simp only [evalHomogDegs, HomogGate.degStep]
    rw [getD_append_right_s _ _ _ 0 (by omega), hdl1, Nat.sub_self, List.getD_cons_zero,
      hneg_deg, hdegSum, Nat.zero_add]
  · change (evalHomogGates MvPolynomial.C MvPolynomial.X []
        (resSum.1 ++ [.mul negCInvW resSum.2])).getD resSum.1.length 0 = _
    rw [evalHomogGates_append]
    simp only [evalHomogGates, evalHomogGate]
    rw [getD_append_right_s _ _ _ 0 (by omega), hvl1, Nat.sub_self, List.getD_cons_zero,
      hneg_ev, hevSum]
    have hmap : prodWires.map (fun w =>
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] (gs ++ prods)).getD w 0) =
        List.ofFn fun j : Fin (k + 1) =>
          v.comp ⟨min (j.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
            (seriesInv d c v).comp ⟨min (k - j.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
      apply List.ext_getElem
      · simp [prodWires]
      · intro idx h1 h2
        have hidx : idx < k + 1 := by simpa [prodWires] using h1
        simp only [prodWires, List.getElem_map, List.getElem_ofFn]
        rw [hmid_ev idx (by rw [List.length_ofFn]; exact hidx)]
        simp only [prods, List.getElem_ofFn, evalHomogGate]
        rw [(hwv _).2.2, (hcur (k - idx) (by omega)).2.2]
        have hmin : (⟨k - idx, by omega⟩ : Fin (d + 1)) =
            ⟨min (k - idx) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :=
          Fin.ext (Nat.min_eq_left (by omega)).symm
        rw [hmin]
    rw [hmap, List.sum_ofFn, seriesInv_comp_succ c v k hk, map_neg]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j =>
      v.comp ⟨min (j + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ *
        (seriesInv d c v).comp ⟨min (k - j) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) (k + 1)

private lemma emitSeriesInvAux_spec {F : Type*} [Field F] {n : Nat} (d negCInvW w0 : Nat)
    (c : F) (v : TruncSeries F n d) (wv : Fin (d + 1) → Nat) (gs0 : List (HomogGate F n))
    (hvalid : homogGatesValid [] gs0 = true)
    (hnegW : negCInvW < gs0.length ∧ (evalHomogDegs [] gs0).getD negCInvW 0 = 0 ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs0).getD negCInvW 0 = MvPolynomial.C (-c⁻¹))
    (hw0 : w0 < gs0.length ∧ (evalHomogDegs [] gs0).getD w0 0 = 0 ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs0).getD w0 0 = MvPolynomial.C c⁻¹)
    (hwv : ∀ j : Fin (d + 1), wv j < gs0.length ∧
      (evalHomogDegs [] gs0).getD (wv j) 0 = j.val ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs0).getD (wv j) 0 = v.comp j) :
    ∀ (m : Nat) (hm : m ≤ d),
      let res := emitSeriesInvAux d negCInvW wv m gs0 [w0]
      ∃ ext : List (HomogGate F n),
        res.1 = gs0 ++ ext ∧
        ext.length = m * (m + 1) ∧
        homogGatesValid [] res.1 = true ∧
        res.2.length = m + 1 ∧
        ∀ (i : Nat) (hi : i ≤ m),
          res.2.getD i 0 < res.1.length ∧
          (evalHomogDegs [] res.1).getD (res.2.getD i 0) 0 = i ∧
          (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2.getD i 0) 0 =
            (seriesInv d c v).comp ⟨i, by omega⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨[], by simp [emitSeriesInvAux], by simp, hvalid, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [emitSeriesInvAux, seriesInv_comp_zero] using hw0
  | succ k ih =>
    intro hk
    obtain ⟨ext₀, heq₀, hlen₀, hval₀, hws₀, hinv₀⟩ := ih (Nat.le_of_lt hk)
    set res₀ := emitSeriesInvAux d negCInvW wv k gs0 [w0]
    have hneg₀ : negCInvW < res₀.1.length ∧ (evalHomogDegs [] res₀.1).getD negCInvW 0 = 0 ∧
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] res₀.1).getD negCInvW 0 =
          MvPolynomial.C (-c⁻¹) := by
      refine ⟨by rw [heq₀, List.length_append]; have := hnegW.1; omega, ?_, ?_⟩
      · rw [heq₀, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
          simp [evalHomogDegs_length]; exact hnegW.1)]
        exact hnegW.2.1
      · rw [heq₀, evalHomogGates_append, evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _
          ext₀ (by rw [evalHomogGates_length]; simp; exact hnegW.1)]
        exact hnegW.2.2
    have hwv₀ : ∀ j : Fin (d + 1), wv j < res₀.1.length ∧
        (evalHomogDegs [] res₀.1).getD (wv j) 0 = j.val ∧
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] res₀.1).getD (wv j) 0 = v.comp j := by
      intro j
      refine ⟨by rw [heq₀, List.length_append]; have := (hwv j).1; omega, ?_, ?_⟩
      · rw [heq₀, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
          simp [evalHomogDegs_length]; exact (hwv j).1)]
        exact (hwv j).2.1
      · rw [heq₀, evalHomogGates_append, evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _
          ext₀ (by rw [evalHomogGates_length]; simp; exact (hwv j).1)]
        exact (hwv j).2.2
    obtain ⟨extK, heqK, hlenK, hvalK, houtK, hdegK, hevK⟩ :=
      emitSeriesInvStep_spec d k negCInvW (by omega) c v wv res₀.2 res₀.1
        hval₀ hneg₀ hwv₀ hinv₀
    refine ⟨ext₀ ++ extK, ?_, ?_, hvalK, by simp [emitSeriesInvAux, res₀, hws₀], ?_⟩
    · simp only [emitSeriesInvAux, res₀] at heqK ⊢
      rw [heqK, heq₀, List.append_assoc]
    · simp only [List.length_append, hlen₀, hlenK]; ring
    · intro i hi
      change (res₀.2 ++ [(emitSeriesInvStep d k negCInvW wv res₀.2 res₀.1).2]).getD i 0 <
          (emitSeriesInvStep d k negCInvW wv res₀.2 res₀.1).1.length ∧
        (evalHomogDegs [] (emitSeriesInvStep d k negCInvW wv res₀.2 res₀.1).1).getD
          ((res₀.2 ++ [(emitSeriesInvStep d k negCInvW wv res₀.2 res₀.1).2]).getD i 0) 0 = i ∧
        (evalHomogGates MvPolynomial.C MvPolynomial.X []
          (emitSeriesInvStep d k negCInvW wv res₀.2 res₀.1).1).getD
          ((res₀.2 ++ [(emitSeriesInvStep d k negCInvW wv res₀.2 res₀.1).2]).getD i 0) 0 =
          (seriesInv d c v).comp ⟨i, by omega⟩
      by_cases hlt : i ≤ k
      · rw [getD_append_left_s res₀.2 _ i 0 (by omega)]
        have hi₀ := hinv₀ i hlt
        refine ⟨by rw [heqK, List.length_append]; have := hi₀.1; omega, ?_, ?_⟩
        · rw [heqK, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
            simp [evalHomogDegs_length]; exact hi₀.1)]
          exact hi₀.2.1
        · rw [heqK, evalHomogGates_append, evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _
            extK (by rw [evalHomogGates_length]; simp; exact hi₀.1)]
          exact hi₀.2.2
      · have hieq : i = k + 1 := by omega
        subst hieq
        rw [getD_append_right_s res₀.2 _ _ 0 (by omega), hws₀, Nat.sub_self, List.getD_cons_zero]
        exact ⟨houtK, hdegK, hevK⟩

/-- **Exact `O(d²)` Homogeneous Circuit Compilation of `seriesInv` (`emitSeriesInvHomog_spec`):**
Adds exactly `d * (d + 1) + 2 ≤ 2 * (d + 1)^2` syntactically homogeneous gates computing every
degree-`k` component of `seriesInv d c v`. -/
theorem emitSeriesInvHomog_spec {F : Type*} [Field F] {n : Nat} (d : Nat) (c : F)
    (v : TruncSeries F n d) (wv : Fin (d + 1) → Nat) (gs : List (HomogGate F n))
    (hvalid : homogGatesValid [] gs = true)
    (hwv : ∀ j : Fin (d + 1), wv j < gs.length ∧
      (evalHomogDegs [] gs).getD (wv j) 0 = j.val ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wv j) 0 = v.comp j) :
    let res := emitSeriesInvHomog d c wv gs
    ∃ ext : List (HomogGate F n),
      res.1 = gs ++ ext ∧
      ext.length = d * (d + 1) + 2 ∧
      ext.length ≤ 2 * (d + 1) ^ 2 ∧
      homogGatesValid [] res.1 = true ∧
      ∀ k : Fin (d + 1),
        res.2 k < res.1.length ∧
        (evalHomogDegs [] res.1).getD (res.2 k) 0 = k.val ∧
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2 k) 0 =
          (seriesInv d c v).comp k := by
  let cLayer : List (HomogGate F n) := [.const c⁻¹, .const (-c⁻¹)]
  have hclayer : ∀ (j : Nat) (hj : j < cLayer.length),
      (cLayer[j]'hj).valid (evalHomogDegs [] gs) = true := by
    intro j hj
    have hj2 : j < 2 := by simpa [cLayer] using hj
    interval_cases j <;> rfl
  obtain ⟨hval0, hdeg0, hev0⟩ := evalHomogLayer_spec gs cLayer hvalid hclayer
  have hw0 : gs.length < (gs ++ cLayer).length ∧
      (evalHomogDegs [] (gs ++ cLayer)).getD gs.length 0 = 0 ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (gs ++ cLayer)).getD gs.length 0 =
        MvPolynomial.C c⁻¹ := by
    refine ⟨by simp [cLayer], ?_, ?_⟩
    · simpa [cLayer, HomogGate.degStep] using hdeg0 0 (by simp [cLayer])
    · simpa [cLayer, evalHomogGate] using hev0 0 (by simp [cLayer])
  have hnegW : gs.length + 1 < (gs ++ cLayer).length ∧
      (evalHomogDegs [] (gs ++ cLayer)).getD (gs.length + 1) 0 = 0 ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (gs ++ cLayer)).getD (gs.length + 1) 0 =
        MvPolynomial.C (-c⁻¹) := by
    refine ⟨by simp [cLayer], ?_, ?_⟩
    · simpa [cLayer, HomogGate.degStep] using hdeg0 1 (by simp [cLayer])
    · simpa [cLayer, evalHomogGate] using hev0 1 (by simp [cLayer])
  have hwv0 : ∀ j : Fin (d + 1), wv j < (gs ++ cLayer).length ∧
      (evalHomogDegs [] (gs ++ cLayer)).getD (wv j) 0 = j.val ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] (gs ++ cLayer)).getD (wv j) 0 = v.comp j := by
    intro j
    refine ⟨by simp [cLayer]; have := (hwv j).1; omega, ?_, ?_⟩
    · rw [evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
        simp [evalHomogDegs_length]; exact (hwv j).1)]
      exact (hwv j).2.1
    · rw [evalHomogGates_append, evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _
        cLayer (by rw [evalHomogGates_length]; simp; exact (hwv j).1)]
      exact (hwv j).2.2
  obtain ⟨ext, heq, hlen, hval, _, hinv⟩ :=
    emitSeriesInvAux_spec d (gs.length + 1) gs.length c v wv (gs ++ cLayer)
      hval0 hnegW hw0 hwv0 d le_rfl
  refine ⟨cLayer ++ ext, ?_, ?_, ?_, hval, fun k => hinv k.val (Nat.lt_succ_iff.mp k.isLt)⟩
  · change (emitSeriesInvAux d (gs.length + 1) wv d (gs ++ cLayer) [gs.length]).1 = _
    rw [heq, List.append_assoc]
  · simp [cLayer, hlen]
  · simp [cLayer, hlen]; nlinarith

/-- **Exact `O(d²)` Homogeneous Circuit Compilation of Truncated Division
(`emitTruncDivHomog_spec`):**
Compiles `u * seriesInv d c v` in exactly `d * (d + 1) + 2 + (d + 1)^2 ≤ 3 * (d + 1)^2`
syntactically homogeneous gates. -/
theorem emitTruncDivHomog_spec {F : Type*} [Field F] {n : Nat} (d : Nat) (c : F)
    (u v : TruncSeries F n d) (wu wv : Fin (d + 1) → Nat) (gs : List (HomogGate F n))
    (hvalid : homogGatesValid [] gs = true)
    (hwu : ∀ j : Fin (d + 1), wu j < gs.length ∧
      (evalHomogDegs [] gs).getD (wu j) 0 = j.val ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wu j) 0 = u.comp j)
    (hwv : ∀ j : Fin (d + 1), wv j < gs.length ∧
      (evalHomogDegs [] gs).getD (wv j) 0 = j.val ∧
      (evalHomogGates MvPolynomial.C MvPolynomial.X [] gs).getD (wv j) 0 = v.comp j) :
    let res := emitTruncDivHomog d c wu wv gs
    ∃ ext : List (HomogGate F n),
      res.1 = gs ++ ext ∧
      ext.length ≤ 3 * (d + 1) ^ 2 ∧
      homogGatesValid [] res.1 = true ∧
      ∀ k : Fin (d + 1),
        res.2 k < res.1.length ∧
        (evalHomogDegs [] res.1).getD (res.2 k) 0 = k.val ∧
        (evalHomogGates MvPolynomial.C MvPolynomial.X [] res.1).getD (res.2 k) 0 =
          (u * seriesInv d c v).comp k := by
  obtain ⟨ext₁, heq₁, hlen₁, _, hval₁, hinv₁⟩ :=
    emitSeriesInvHomog_spec d c v wv gs hvalid hwv
  set res₁ := emitSeriesInvHomog d c wv gs
  have hwu₁ : ∀ j : Fin (d + 1), wu j < res₁.1.length ∧
      (evalHomogDegs [] res₁.1).getD (wu j) 0 = j.val := fun j => by
    refine ⟨by rw [heq₁, List.length_append]; have := (hwu j).1; omega, ?_⟩
    rw [heq₁, evalHomogDegs_append, evalHomogDegs_prefix_getD _ _ (by
      simp [evalHomogDegs_length]; exact (hwu j).1)]
    exact (hwu j).2.1
  obtain ⟨ext₂, heq₂, hlen₂, hval₂, hdeg₂, hev₂⟩ :=
    emitTruncMulHomog_spec d wu res₁.2 res₁.1 hval₁ hwu₁
      (fun j => ⟨(hinv₁ j).1, (hinv₁ j).2.1⟩)
  refine ⟨ext₁ ++ ext₂, ?_, ?_, hval₂, fun k => ⟨(hdeg₂ k).1, (hdeg₂ k).2, ?_⟩⟩
  · change (emitTruncMulHomog d wu res₁.2 res₁.1).1 = _
    rw [heq₂, heq₁, List.append_assoc]
  · simp only [List.length_append, hlen₁, hlen₂]; nlinarith
  · change (evalHomogGates MvPolynomial.C MvPolynomial.X []
        (emitTruncMulHomog d wu res₁.2 res₁.1).1).getD
        ((emitTruncMulHomog d wu res₁.2 res₁.1).2 k) 0 = _
    rw [hev₂ k, TruncSeries.comp_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hinv₁ _).2.2, heq₁, evalHomogGates_append,
      evalHomogGates_prefix_getD MvPolynomial.C MvPolynomial.X _ ext₁ (by
        rw [evalHomogGates_length]; simp; exact (hwu _).1),
      (hwu _).2.2]

end PNP.StrassenTruncatedSeriesInversionCore
