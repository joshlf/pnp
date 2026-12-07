/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GR00Depth3RankSupportAndDegreeCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.Comap
import Mathlib.Data.Rat.Lemmas

/-!
# Grigoriev–Razborov (2000) Smolensky Tail and Exponential `ΣΠΣ` Lower Bounds

This module proves unconditional `2^{Ω(n)}` exponential lower bounds on the top fan-in (and
hence circuit size) of unrestricted, non-homogeneous depth-3 `ΣΠΣ` arithmetic circuits over
fixed finite prime fields `ZMod p`, following Dima Grigoriev and Alexander A. Razborov,
*"Exponential Lower Bounds for Depth 3 Arithmetic Circuits in Algebras of Functions over
Finite Fields"*, *Applicable Algebra in Engineering, Communication and Computing*
10(6):465–487 (2000, `doi:10.1007/s002009900021`; *39th IEEE FOCS*, 1998, pp. 269–278,
`doi:10.1109/sfcs.1998.743456`).

## Main Results

1. **Explicit Quadratic Extension `GF4 = 𝔽₂[ω]` (`ω² = ω + 1`):**
   Constructs the 4-element finite field `GF4` with `Field GF4`, `Fintype GF4`, and the
   canonical embedding `zmod2ToGF4 : ZMod 2 →+* GF4`.
2. **Exact `GF4` Smolensky Dimension Lower Bound (`gr00_mod3_degree_d_error_lower_bound`):**
   Any `P : MvPolynomial (Fin m) GF4` of total degree at most `d` disagrees with the `MOD₃`
   character `x ↦ ω^(∑ x_i.val)` on at least `∑_{j = (m + d)/2 + 1}^m Nat.choose m j` points
   of `Fin m → ZMod 2`.
3. **Pure-`ℕ` Binomial Tail and Unconditional `MOD₃` Exponential Lower Bound Over `𝔽₂`
   (`gr00_mod3_indicator_depth3_exp_lb`):**
   Combines the File-1 rank–support–degree decomposition with pure-`ℕ` consecutive binomial
   ratios (`3 * C(m, t) ≤ 4 * C(m, t + 1)`) and a three-residue coordinate restriction to
   prove that every non-homogeneous `Depth3Circuit 2 n` computing the single-output Boolean
   indicator `mod3Indicator n` satisfies `3 ^ ((n - 2) / 20) ≤ 8 * (n - 1) * C.topFanIn` for
   all `n ≥ 22` and `2 ^ ((n - 2) / 20) ≤ C.topFanIn` for all `n ≥ 422`.
4. **General Prime Field `ZMod p` Exponential Lower Bound (`gr00_weightThreshold_fp_depth3_exp_lb`):**
   Using a falling-factorial triangular basis over `ZMod p`, Fermat monomial reduction, and a
   pure-`ℚ` exponentially tilted Chebyshev lower bound, proves that for *every* prime `p`
   (`Fact (Nat.Prime p)`), the explicit threshold function `weightThreshold p n` (which
   specializes at `p = 2` to majority `MAJ_n`) requires top fan-in at least
   `2 ^ (n / (10000 * p ^ 2) - 2)` for all `n ≥ 5 * 10 ^ 7 * p ^ 2`, together with a tighter
   pure-`ℕ` `MAJ_n` bound `3 ^ (n / 20 + 1) ≤ 4 * (n + 1) * 2 ^ (n / 20) * C.topFanIn` for
   all `n ≥ 40`.
-/

namespace PNP.GR00SmolenskyTailAndExponentialLBCore

open scoped BigOperators
open PNP.GR00Depth3RankSupportAndDegreeCore

/-! ## Section 1: Explicit 4-Element Field `GF4 = 𝔽₂[ω]` (`ω² = ω + 1`) -/

/-- Explicit 4-element finite field `𝔽₂[ω] / (ω² + ω + 1)`, represented as pairs `(re, im)`
over `ZMod 2` encoding `re + im · ω`. -/
@[ext] structure GF4 where
  re : ZMod 2
  im : ZMod 2
  deriving DecidableEq

/-- Canonical equivalence between `GF4` and `ZMod 2 × ZMod 2`. -/
def GF4.equivProd : GF4 ≃ ZMod 2 × ZMod 2 where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GF4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) GF4.equivProd.symm

/-- Primitive cube root of unity `ω = 0 + 1·ω ∈ GF4` satisfying `ω² = ω + 1` and `ω³ = 1`. -/
def GF4.omega : GF4 := ⟨0, 1⟩

instance : Zero GF4 := ⟨⟨0, 0⟩⟩
instance : One GF4 := ⟨⟨1, 0⟩⟩
instance : Add GF4 := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GF4 := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GF4 := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul GF4 :=
  ⟨fun a b => ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩⟩
instance : Inv GF4 := ⟨fun a => ⟨a.re + a.im, a.im⟩⟩
instance : Div GF4 := ⟨fun a b => a * b⁻¹⟩

instance : CommRing GF4 where
  add := (· + ·)
  add_assoc := by decide
  zero := 0
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg := by decide
  zsmul := zsmulRec
  neg_add_cancel := by decide
  add_comm := by decide
  mul := (· * ·)
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one := 1
  one_mul := by decide
  mul_one := by decide
  npow := npowRec
  mul_comm := by decide

instance : Field GF4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv := (·⁻¹)
  mul_inv_cancel := by decide
  inv_zero := by decide
  div := (· / ·)
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- Canonical field embedding `ZMod 2 →+* GF4` mapping `a` to `⟨a, 0⟩`. -/
def zmod2ToGF4 : ZMod 2 →+* GF4 where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

/-- Minimal polynomial relation `ω² = ω + 1` in `GF4`. -/
theorem gf4_omega_sq : GF4.omega ^ 2 = GF4.omega + 1 := by decide

/-- `ω` is a cube root of unity in `GF4`: `ω³ = 1`. -/
theorem gf4_omega_cube : GF4.omega ^ 3 = 1 := by decide

/-- Powers of `ω` depend only on the exponent modulo `3`. -/
theorem gf4_omega_pow_mod_three (k : ℕ) : GF4.omega ^ k = GF4.omega ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, gf4_omega_cube, one_pow, one_mul]

/-- The affine change of coordinates `yVal b = ω^{b.val} ∈ {1, ω} ⊆ GF4` for `b : ZMod 2`. -/
def yVal (b : ZMod 2) : GF4 := if b = 0 then 1 else GF4.omega

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `yVal b` equals `ω ^ b.val` for every `b : ZMod 2`. -/
theorem yVal_eq_omega_pow (b : ZMod 2) : yVal b = GF4.omega ^ b.val := by
  fin_cases b <;> decide

/-- `yVal b` is affine linear in `zmod2ToGF4 b`: `yVal b = 1 + (ω + 1) * zmod2ToGF4 b`. -/
theorem yVal_eq_affine (b : ZMod 2) : yVal b = 1 + (GF4.omega + 1) * zmod2ToGF4 b := by
  fin_cases b <;> decide

/-- Inverse affine relation recovering `zmod2ToGF4 b` from `yVal b`:
`zmod2ToGF4 b = ω * (yVal b + 1)`. -/
theorem zmod2ToGF4_eq_affine_yVal (b : ZMod 2) :
    zmod2ToGF4 b = GF4.omega * (yVal b + 1) := by
  fin_cases b <;> decide

/-- Quadratic reduction identity on `{1, ω}`: `(yVal b)² = (ω + 1) * yVal b + ω`. -/
theorem yVal_sq (b : ZMod 2) : yVal b * yVal b = (GF4.omega + 1) * yVal b + GF4.omega := by
  fin_cases b <;> decide

/-- Affine multiplicative inverse identity on `{1, ω}`:
`yVal b * (ω² * yVal b + ω) = 1`. -/
theorem yVal_mul_inv_affine (b : ZMod 2) :
    yVal b * (GF4.omega ^ 2 * yVal b + GF4.omega) = 1 := by
  fin_cases b <;> decide

/-- Mapping coefficients of an `MvPolynomial` via a ring homomorphism does not increase
`totalDegree`. -/
theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  refine Finset.sup_mono ?_
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs ⊢
  rw [MvPolynomial.coeff_map] at hs
  intro h0
  rw [h0, map_zero] at hs
  exact hs rfl

/-! ## Section 2: Exact `GF4` Smolensky Dimension Lower Bound for `MOD₃` -/

/-- The `GF4`-valued `MOD₃` character `x ↦ ω^(∑ i, (x i).val)` on `Fin m → ZMod 2`. -/
def mod3Char (m : ℕ) (x : Fin m → ZMod 2) : GF4 :=
  GF4.omega ^ (∑ i : Fin m, (x i).val)

/-- Product factorization of `mod3Char` in the `yVal` coordinates:
`mod3Char m x = ∏ i, yVal (x i)`. -/
theorem mod3Char_eq_prod_yVal (m : ℕ) (x : Fin m → ZMod 2) :
    mod3Char m x = ∏ i : Fin m, yVal (x i) := by
  unfold mod3Char
  rw [Finset.prod_congr rfl (fun i _ => yVal_eq_omega_pow (x i))]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Multilinear monomial `∏ i ∈ A, yVal (x i)` in the `{1, ω}`-coordinates. -/
def yMonom {m : ℕ} (A : Finset (Fin m)) (x : Fin m → ZMod 2) : GF4 :=
  ∏ i ∈ A, yVal (x i)

/-- The `GF4`-subspace of functions `S → GF4` spanned by all multilinear `y`-monomials of
degree at most `D`. -/
noncomputable def lowDegYSpan (m D : ℕ) (S : Finset (Fin m → ZMod 2)) :
    Submodule GF4 (S → GF4) :=
  Submodule.span GF4
    (Set.image (fun A : Finset (Fin m) => fun x : S => yMonom A x.1)
      {A : Finset (Fin m) | A.card ≤ D})

/-- Monotonicity of `lowDegYSpan` in the degree bound `D`. -/
theorem lowDegYSpan_mono {m D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (S : Finset (Fin m → ZMod 2)) :
    lowDegYSpan m D₁ S ≤ lowDegYSpan m D₂ S := by
  refine Submodule.span_mono ?_
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, le_trans hA h, rfl⟩

/-- Multiplying a `y`-monomial of degree `≤ k` by `yVal (x i)` stays in `lowDegYSpan m (k + 1) S`
using the quadratic relation `(yVal b)² = (ω + 1) * yVal b + ω`. -/
theorem yVal_mul_yMonom_mem_lowDegYSpan {m k : ℕ} (S : Finset (Fin m → ZMod 2))
    (i : Fin m) {A : Finset (Fin m)} (hA : A.card ≤ k) :
    (fun x : S => yVal (x.1 i) * yMonom A x.1) ∈ lowDegYSpan m (k + 1) S := by
  classical
  by_cases hi : i ∈ A
  · have hfun :
        (fun x : S => yVal (x.1 i) * yMonom A x.1) =
          (GF4.omega + 1) • (fun x : S => yMonom A x.1) +
            GF4.omega • (fun x : S => yMonom (A.erase i) x.1) := by
      funext x
      have hsplit : yMonom A x.1 = yVal (x.1 i) * yMonom (A.erase i) x.1 := by
        unfold yMonom
        exact (Finset.mul_prod_erase A (fun j => yVal (x.1 j)) hi).symm
      calc
        yVal (x.1 i) * yMonom A x.1
          = (yVal (x.1 i) * yVal (x.1 i)) * yMonom (A.erase i) x.1 := by
            rw [hsplit, mul_assoc]
        _ = ((GF4.omega + 1) * yVal (x.1 i) + GF4.omega) * yMonom (A.erase i) x.1 := by
            rw [yVal_sq]
        _ = (GF4.omega + 1) * (yVal (x.1 i) * yMonom (A.erase i) x.1) +
              GF4.omega * yMonom (A.erase i) x.1 := by ring
        _ = (GF4.omega + 1) * yMonom A x.1 + GF4.omega * yMonom (A.erase i) x.1 := by
            rw [← hsplit]
    rw [hfun]
    have h1 : (fun x : S => yMonom A x.1) ∈ lowDegYSpan m (k + 1) S :=
      Submodule.subset_span ⟨A, le_trans hA (Nat.le_succ k), rfl⟩
    have h2 : (fun x : S => yMonom (A.erase i) x.1) ∈ lowDegYSpan m (k + 1) S :=
      Submodule.subset_span ⟨A.erase i,
        le_trans Finset.card_erase_le (le_trans hA (Nat.le_succ k)), rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  · have hfun :
        (fun x : S => yVal (x.1 i) * yMonom A x.1) =
          (fun x : S => yMonom (insert i A) x.1) := by
      funext x
      unfold yMonom
      rw [Finset.prod_insert hi]
    rw [hfun]
    refine Submodule.subset_span ⟨insert i A, ?_, rfl⟩
    change (insert i A).card ≤ k + 1
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- Multiplying any element of `lowDegYSpan m k S` by `yVal (x i)` lies in
`lowDegYSpan m (k + 1) S`. -/
theorem yVal_mul_mem_lowDegYSpan {m k : ℕ} (S : Finset (Fin m → ZMod 2))
    (i : Fin m) {f : S → GF4} (hf : f ∈ lowDegYSpan m k S) :
    (fun x : S => yVal (x.1 i) * f x) ∈ lowDegYSpan m (k + 1) S := by
  let M : (S → GF4) →ₗ[GF4] (S → GF4) :=
    { toFun := fun g x => yVal (x.1 i) * g x
      map_add' := fun g₁ g₂ => by funext x; simp [mul_add]
      map_smul' := fun c g => by funext x; simp [mul_left_comm] }
  change M f ∈ lowDegYSpan m (k + 1) S
  have hle : Submodule.map M (lowDegYSpan m k S) ≤ lowDegYSpan m (k + 1) S := by
    rw [lowDegYSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact yVal_mul_yMonom_mem_lowDegYSpan S i hA
  exact hle ⟨f, hf, rfl⟩

/-- Multiplying any element of `lowDegYSpan m k S` by `(yVal (x i)) ^ e` lies in
`lowDegYSpan m (k + e) S`. -/
theorem yVal_pow_mul_mem_lowDegYSpan {m k : ℕ} (S : Finset (Fin m → ZMod 2))
    (i : Fin m) (e : ℕ) {f : S → GF4} (hf : f ∈ lowDegYSpan m k S) :
    (fun x : S => yVal (x.1 i) ^ e * f x) ∈ lowDegYSpan m (k + e) S := by
  induction e with
  | zero =>
    simpa using hf
  | succ e ih =>
    have hstep := yVal_mul_mem_lowDegYSpan S i ih
    have hfun :
        (fun x : S => yVal (x.1 i) ^ (e + 1) * f x) =
          (fun x : S => yVal (x.1 i) * (yVal (x.1 i) ^ e * f x)) := by
      funext x
      rw [pow_succ', mul_assoc]
    rw [hfun, ← Nat.add_assoc]
    exact hstep

/-- Every exponent monomial `∏ i, (yVal (x i)) ^ (d i)` belongs to
`lowDegYSpan m (d.sum (fun _ e => e)) S`. -/
theorem finsupp_prod_yVal_mem_lowDegYSpan {m : ℕ} (S : Finset (Fin m → ZMod 2))
    (d : Fin m →₀ ℕ) :
    (fun x : S => d.prod (fun i e => yVal (x.1 i) ^ e)) ∈
      lowDegYSpan m (d.sum (fun _ e => e)) S := by
  classical
  induction d using Finsupp.induction with
  | zero =>
    have hfun : (fun x : S => (0 : Fin m →₀ ℕ).prod (fun i e => yVal (x.1 i) ^ e)) =
        (fun x : S => yMonom ∅ x.1) := by
      funext x
      simp [yMonom]
    rw [hfun]
    exact Submodule.subset_span ⟨∅, by simp, rfl⟩
  | single_add i e g hi he ih =>
    have hsum : (Finsupp.single i e + g).sum (fun _ c => c) =
        g.sum (fun _ c => c) + e := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, add_comm]
    rw [hsum]
    have hfun :
        (fun x : S => (Finsupp.single i e + g).prod (fun j c => yVal (x.1 j) ^ c)) =
          (fun x : S => yVal (x.1 i) ^ e * g.prod (fun j c => yVal (x.1 j) ^ c)) := by
      funext x
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun j c => yVal (x.1 j) ^ c) (pow_zero _)
    rw [hfun]
    exact yVal_pow_mul_mem_lowDegYSpan S i e ih

/-- Evaluating any `Q : MvPolynomial (Fin m) GF4` at `yVal ∘ x` lies in
`lowDegYSpan m Q.totalDegree S`. -/
theorem eval_yVal_mem_lowDegYSpan {m : ℕ} (S : Finset (Fin m → ZMod 2))
    (Q : MvPolynomial (Fin m) GF4) :
    (fun x : S => MvPolynomial.eval (fun i => yVal (x.1 i)) Q) ∈
      lowDegYSpan m Q.totalDegree S := by
  classical
  have hfun :
      (fun x : S => MvPolynomial.eval (fun i => yVal (x.1 i)) Q) =
        ∑ d ∈ Q.support, (Q.coeff d) •
          (fun x : S => d.prod (fun i e => yVal (x.1 i) ^ e)) := by
    funext x
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp [MvPolynomial.monomial_eq, map_mul, map_pow, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  refine Submodule.smul_mem _ _ ?_
  exact lowDegYSpan_mono (MvPolynomial.le_totalDegree hd) S
    (finsupp_prod_yVal_mem_lowDegYSpan S d)

/-- Converts any polynomial `P : MvPolynomial (Fin m) GF4` in `x`-coordinates into a polynomial
of no larger total degree in `y`-coordinates via `X i ↦ C ω * (X i + 1)`. -/
noncomputable def polyXToY {m : ℕ} (P : MvPolynomial (Fin m) GF4) :
    MvPolynomial (Fin m) GF4 :=
  MvPolynomial.bind₁
    (fun i => MvPolynomial.C GF4.omega * (MvPolynomial.X i + 1)) P

/-- `polyXToY P` has total degree at most `P.totalDegree`. -/
theorem totalDegree_polyXToY_le {m : ℕ} (P : MvPolynomial (Fin m) GF4) :
    (polyXToY P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_bind₁_le_of_le_one _ (fun i => ?_) P
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  exact max_le (totalDegree_X_le_one i) (by simp)

/-- Evaluating `polyXToY P` at `yVal ∘ x` equals evaluating `P` at `zmod2ToGF4 ∘ x`. -/
theorem eval_polyXToY {m : ℕ} (P : MvPolynomial (Fin m) GF4) (x : Fin m → ZMod 2) :
    MvPolynomial.eval (fun i => yVal (x i)) (polyXToY P) =
      MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P := by
  unfold polyXToY
  have hbind :
      MvPolynomial.eval (fun i => yVal (x i))
        (MvPolynomial.bind₁ (fun i => MvPolynomial.C GF4.omega * (MvPolynomial.X i + 1)) P) =
      MvPolynomial.eval
        (fun i => MvPolynomial.eval (fun j => yVal (x j))
          (MvPolynomial.C GF4.omega * (MvPolynomial.X i + 1))) P :=
    MvPolynomial.eval₂Hom_bind₁ (RingHom.id GF4) (fun i => yVal (x i)) _ P
  rw [hbind]
  have hfn :
      (fun i => MvPolynomial.eval (fun j => yVal (x j))
        (MvPolynomial.C GF4.omega * (MvPolynomial.X i + 1))) =
      (fun i => zmod2ToGF4 (x i)) := by
    funext i
    simp [zmod2ToGF4_eq_affine_yVal]
  rw [hfn]

/-- Every function `g : S → GF4` lies in `lowDegYSpan m m S`. -/
theorem all_functions_mem_lowDegYSpan_full {m : ℕ} (S : Finset (Fin m → ZMod 2))
    (g : S → GF4) :
    g ∈ lowDegYSpan m m S := by
  classical
  let indX : (Fin m → ZMod 2) → MvPolynomial (Fin m) GF4 := fun a =>
    ∏ i : Fin m, (if a i = 0 then 1 + MvPolynomial.X i else MvPolynomial.X i)
  let Q : MvPolynomial (Fin m) GF4 :=
    ∑ a ∈ S.attach, MvPolynomial.C (g a) * indX a.1
  have hQ_deg : Q.totalDegree ≤ m := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro a _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    have hfac : ∀ i : Fin m,
        (if a.1 i = 0 then (1 : MvPolynomial (Fin m) GF4) + MvPolynomial.X i
          else MvPolynomial.X i).totalDegree ≤ 1 := by
      intro i
      by_cases h0 : a.1 i = 0
      · simp only [h0, ↓reduceIte]
        refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
        exact max_le (by simp) (totalDegree_X_le_one i)
      · simp only [h0, ↓reduceIte]
        exact totalDegree_X_le_one i
    have hsum : ∑ i : Fin m,
        (if a.1 i = 0 then (1 : MvPolynomial (Fin m) GF4) + MvPolynomial.X i
          else MvPolynomial.X i).totalDegree ≤ ∑ _i : Fin m, 1 :=
      Finset.sum_le_sum (fun i _ => hfac i)
    simpa using hsum
  have hQ_eval : ∀ x : S, MvPolynomial.eval (fun i => zmod2ToGF4 (x.1 i)) Q = g x := by
    intro x
    have hind : ∀ a : Fin m → ZMod 2,
        MvPolynomial.eval (fun i => zmod2ToGF4 (x.1 i)) (indX a) =
          if x.1 = a then 1 else 0 := by
      intro a
      unfold indX
      rw [map_prod]
      by_cases hxa : x.1 = a
      · subst hxa
        simp only [↓reduceIte]
        refine Finset.prod_eq_one (fun i _ => ?_)
        rcases zmod2_eq_zero_or_one (x.1 i) with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp only [hxa, ↓reduceIte]
        have hex : ∃ i : Fin m, x.1 i ≠ a i := by
          by_contra hall
          push Not at hall
          exact hxa (funext hall)
        rcases hex with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rcases zmod2_eq_zero_or_one (x.1 i) with hx0 | hx1 <;>
          rcases zmod2_eq_zero_or_one (a i) with ha0 | ha1
        · exact absurd (hx0.trans ha0.symm) hi
        · simp [hx0, ha1]
        · simp [hx1, ha0]
          decide
        · exact absurd (hx1.trans ha1.symm) hi
    have hsum :
        MvPolynomial.eval (fun i => zmod2ToGF4 (x.1 i)) Q =
          ∑ a ∈ S.attach, g a * (if x.1 = a.1 then 1 else 0) := by
      unfold Q
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp [map_mul, hind a.1]
    rw [hsum]
    have hfilt :
        ∑ a ∈ S.attach, g a * (if x.1 = a.1 then 1 else 0) = g x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hne
        have hval : x.1 ≠ a.1 := fun h => hne (Subtype.ext h.symm)
        simp [hval]
      · intro hxmem
        exact absurd (Finset.mem_attach S x) hxmem
    exact hfilt
  have hg_eq : g = fun x : S => MvPolynomial.eval (fun i => yVal (x.1 i)) (polyXToY Q) := by
    funext x
    rw [eval_polyXToY, hQ_eval x]
  rw [hg_eq]
  exact lowDegYSpan_mono (le_trans (totalDegree_polyXToY_le Q) hQ_deg) S
    (eval_yVal_mem_lowDegYSpan S (polyXToY Q))

/-- Key Smolensky degree-halving step: if `P : MvPolynomial (Fin m) GF4` of total degree `≤ d`
agrees with `mod3Char m` on `S`, then `lowDegYSpan m ((m + d) / 2) S = ⊤`. -/
theorem lowDegYSpan_eq_top_of_agree_mod3 {m d : ℕ} {S : Finset (Fin m → ZMod 2)}
    {P : MvPolynomial (Fin m) GF4} (hdeg : P.totalDegree ≤ d)
    (hagree : ∀ x ∈ S, MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P = mod3Char m x) :
    lowDegYSpan m ((m + d) / 2) S = ⊤ := by
  classical
  rw [eq_top_iff]
  intro g _
  have hg_full : g ∈ lowDegYSpan m m S := all_functions_mem_lowDegYSpan_full S g
  have hle : lowDegYSpan m m S ≤ lowDegYSpan m ((m + d) / 2) S := by
    rw [lowDegYSpan, Submodule.span_le]
    rintro _ ⟨A, _, rfl⟩
    by_cases hA : A.card ≤ (m + d) / 2
    · exact Submodule.subset_span ⟨A, hA, rfl⟩
    · let Ac : Finset (Fin m) := Aᶜ
      let invProd : MvPolynomial (Fin m) GF4 :=
        ∏ i ∈ Ac, (MvPolynomial.C (GF4.omega ^ 2) * MvPolynomial.X i + MvPolynomial.C GF4.omega)
      let R : MvPolynomial (Fin m) GF4 := polyXToY P * invProd
      have hR_deg : R.totalDegree ≤ (m + d) / 2 := by
        have hinv_deg : invProd.totalDegree ≤ Ac.card := by
          unfold invProd
          refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
          have hfac : ∀ i ∈ Ac,
              (MvPolynomial.C (GF4.omega ^ 2) * MvPolynomial.X i +
                MvPolynomial.C GF4.omega).totalDegree ≤ 1 := by
            intro i _
            refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
            refine max_le ?_ (by simp)
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact totalDegree_X_le_one i
          have hsum := Finset.sum_le_sum hfac
          simpa using hsum
        have hAc : Ac.card = m - A.card := by
          simp [Ac, Finset.card_compl, Fintype.card_fin]
        have h1 : R.totalDegree ≤ (polyXToY P).totalDegree + invProd.totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        have h2 : (polyXToY P).totalDegree ≤ d := le_trans (totalDegree_polyXToY_le P) hdeg
        have hle_m : A.card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ A
        omega
      have hR_eval :
          (fun x : S => yMonom A x.1) =
            (fun x : S => MvPolynomial.eval (fun i => yVal (x.1 i)) R) := by
        funext x
        have hprod_split :
            mod3Char m x.1 = yMonom A x.1 * ∏ i ∈ Ac, yVal (x.1 i) := by
          rw [mod3Char_eq_prod_yVal]
          unfold yMonom Ac
          exact (Finset.prod_mul_prod_compl A (fun i => yVal (x.1 i))).symm
        have hinv_cancel :
            (∏ i ∈ Ac, yVal (x.1 i)) *
              MvPolynomial.eval (fun i => yVal (x.1 i)) invProd = 1 := by
          unfold invProd
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one (fun i _ => ?_)
          simp [map_add, map_mul, yVal_mul_inv_affine]
        have hP_eval :
            MvPolynomial.eval (fun i => yVal (x.1 i)) (polyXToY P) = mod3Char m x.1 := by
          rw [eval_polyXToY, hagree x.1 x.2]
        change yMonom A x.1 =
          MvPolynomial.eval (fun i => yVal (x.1 i)) (polyXToY P * invProd)
        rw [map_mul, hP_eval, hprod_split, mul_assoc, hinv_cancel, mul_one]
      change (fun x : S => yMonom A x.1) ∈ lowDegYSpan m ((m + d) / 2) S
      rw [hR_eval]
      exact lowDegYSpan_mono hR_deg S (eval_yVal_mem_lowDegYSpan S R)
  exact hle hg_full

/-- Number of subsets of `Fin m` of cardinality at most `D` equals
`∑ j ∈ Finset.range (D + 1), Nat.choose m j`. -/
theorem card_subsets_card_le (m D : ℕ) :
    (Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ D)).card =
      ∑ j ∈ Finset.range (D + 1), Nat.choose m j := by
  classical
  have hEq :
      Finset.univ.filter (fun A : Finset (Fin m) => A.card ≤ D) =
        (Finset.range (D + 1)).biUnion
          (fun j => (Finset.univ : Finset (Fin m)).powersetCard j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h
      exact ⟨A.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Finset.card_powersetCard, Fintype.card_fin]
  · intro j₁ _ j₂ _ hne
    change Disjoint ((Finset.univ : Finset (Fin m)).powersetCard j₁)
      ((Finset.univ : Finset (Fin m)).powersetCard j₂)
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- **Exact `GF4` Smolensky Agreement Upper Bound (`MOD₃`):**
If `P : MvPolynomial (Fin m) GF4` of total degree `≤ d` agrees with `mod3Char m` on `S`, then
`S.card ≤ ∑ j ∈ Finset.range ((m + d) / 2 + 1), Nat.choose m j`. -/
theorem gr00_mod3_degree_d_agree_card_le {m d : ℕ} {S : Finset (Fin m → ZMod 2)}
    {P : MvPolynomial (Fin m) GF4} (hdeg : P.totalDegree ≤ d)
    (hagree : ∀ x ∈ S, MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P = mod3Char m x) :
    S.card ≤ ∑ j ∈ Finset.range ((m + d) / 2 + 1), Nat.choose m j := by
  classical
  let D := (m + d) / 2
  let genFin : Finset (Finset (Fin m)) := Finset.univ.filter (fun A => A.card ≤ D)
  let genVecs : Finset (S → GF4) := genFin.image (fun A x => yMonom A x.1)
  have hspan_top : Submodule.span GF4 (genVecs : Set (S → GF4)) = ⊤ := by
    have hcoe : (genVecs : Set (S → GF4)) =
        Set.image (fun A : Finset (Fin m) => fun x : S => yMonom A x.1)
          {A : Finset (Fin m) | A.card ≤ D} := by
      ext f
      simp [genVecs, genFin]
    rw [hcoe]
    exact lowDegYSpan_eq_top_of_agree_mod3 hdeg hagree
  have hfr_le : Module.finrank GF4 (S → GF4) ≤ genVecs.card := by
    have h1 := finrank_span_le_card (R := GF4) (s := (genVecs : Set (S → GF4)))
    rw [hspan_top, finrank_top] at h1
    simpa [Fintype.card_coe] using h1
  have hfr_S : Module.finrank GF4 (S → GF4) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  calc
    S.card = Module.finrank GF4 (S → GF4) := hfr_S.symm
    _ ≤ genVecs.card := hfr_le
    _ ≤ genFin.card := Finset.card_image_le
    _ = ∑ j ∈ Finset.range (D + 1), Nat.choose m j := card_subsets_card_le m D

/-- **Exact `GF4` Smolensky Error Lower Bound (`MOD₃`):**
Every `P : MvPolynomial (Fin m) GF4` of total degree at most `d` disagrees with `mod3Char m` on
at least `∑ j ∈ Finset.Icc ((m + d) / 2 + 1) m, Nat.choose m j` inputs of `Fin m → ZMod 2`. -/
theorem gr00_mod3_degree_d_error_lower_bound {m d : ℕ}
    {P : MvPolynomial (Fin m) GF4} (hdeg : P.totalDegree ≤ d) :
    ∑ j ∈ Finset.Icc ((m + d) / 2 + 1) m, Nat.choose m j ≤
      (Finset.univ.filter (fun x : Fin m → ZMod 2 =>
        MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P ≠ mod3Char m x)).card := by
  classical
  let D := (m + d) / 2
  let S : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (fun x => MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P = mod3Char m x)
  let E : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter (fun x => MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P ≠ mod3Char m x)
  change ∑ j ∈ Finset.Icc (D + 1) m, Nat.choose m j ≤ E.card
  have hS_le : S.card ≤ ∑ j ∈ Finset.range (D + 1), Nat.choose m j :=
    gr00_mod3_degree_d_agree_card_le hdeg (fun x hx => (Finset.mem_filter.mp hx).2)
  have hSE : S.card + E.card = 2 ^ m := by
    have hdisj : Disjoint S E := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : S ∪ E = Finset.univ := by
      ext x
      simp only [S, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hbinom_total : ∑ j ∈ Finset.range (m + 1), Nat.choose m j = 2 ^ m :=
    Nat.sum_range_choose m
  by_cases hDm : D < m
  · have hsplit :
        ∑ j ∈ Finset.range (m + 1), Nat.choose m j =
          (∑ j ∈ Finset.range (D + 1), Nat.choose m j) +
            ∑ j ∈ Finset.Icc (D + 1) m, Nat.choose m j := by
      have hdisj : Disjoint (Finset.range (D + 1)) (Finset.Icc (D + 1) m) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range] at hj1
        simp only [Finset.mem_Icc] at hj2
        omega
      have hunion : Finset.range (D + 1) ∪ Finset.Icc (D + 1) m = Finset.range (m + 1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj]
    omega
  · have hempty : Finset.Icc (D + 1) m = ∅ := by
      ext j
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    exact Nat.zero_le _

/-! ## Section 3: Pure-`ℕ` Binomial Tail and Unconditional `MOD₃` Exponential Lower Bound -/

/-- Central binomial lower bound: `2 ^ m ≤ (m + 1) * Nat.choose m (m / 2)` for every `m : ℕ`. -/
theorem central_choose_mul_ge_pow (m : ℕ) :
    2 ^ m ≤ (m + 1) * Nat.choose m (m / 2) := by
  have hsum : ∑ j ∈ Finset.range (m + 1), Nat.choose m j = 2 ^ m := Nat.sum_range_choose m
  rw [← hsum]
  calc
    ∑ j ∈ Finset.range (m + 1), Nat.choose m j
      ≤ ∑ _j ∈ Finset.range (m + 1), Nat.choose m (m / 2) :=
        Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j m)
    _ = (m + 1) * Nat.choose m (m / 2) := by simp

/-- One-step pure-`ℕ` binomial ratio: whenever `7 * t + 3 ≤ 4 * m`,
`3 * Nat.choose m t ≤ 4 * Nat.choose m (t + 1)`. -/
theorem choose_step_three_four {m t : ℕ} (ht : 7 * t + 3 ≤ 4 * m) :
    3 * Nat.choose m t ≤ 4 * Nat.choose m (t + 1) := by
  have hid : (t + 1) * Nat.choose m (t + 1) = (m - t) * Nat.choose m t := by
    have h := Nat.choose_succ_right_eq m t
    linarith
  have hmul : (t + 1) * (3 * Nat.choose m t) ≤ (t + 1) * (4 * Nat.choose m (t + 1)) := by
    have h4 : 4 * ((t + 1) * Nat.choose m (t + 1)) = 4 * (m - t) * Nat.choose m t := by
      rw [hid]; ring
    have hcoeff : 3 * (t + 1) ≤ 4 * (m - t) := by omega
    calc
      (t + 1) * (3 * Nat.choose m t) = 3 * (t + 1) * Nat.choose m t := by ring
      _ ≤ 4 * (m - t) * Nat.choose m t := Nat.mul_le_mul_right _ hcoeff
      _ = 4 * ((t + 1) * Nat.choose m (t + 1)) := h4.symm
      _ = (t + 1) * (4 * Nat.choose m (t + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos t)

/-- Iterated pure-`ℕ` binomial ratio: if `7 * (h + Δ) ≤ 4 * m + 4`, then
`3 ^ Δ * Nat.choose m h ≤ 4 ^ Δ * Nat.choose m (h + Δ)`. -/
theorem choose_iter_three_four {m h Δ : ℕ} (hbound : ∀ t, h ≤ t → t < h + Δ → 7 * t + 3 ≤ 4 * m) :
    3 ^ Δ * Nat.choose m h ≤ 4 ^ Δ * Nat.choose m (h + Δ) := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    have ih' : 3 ^ Δ * Nat.choose m h ≤ 4 ^ Δ * Nat.choose m (h + Δ) :=
      ih (fun t ht1 ht2 => hbound t ht1 (Nat.lt_succ_of_lt ht2))
    have hstep : 3 * Nat.choose m (h + Δ) ≤ 4 * Nat.choose m (h + Δ + 1) :=
      choose_step_three_four (hbound (h + Δ) (Nat.le_add_right h Δ) (Nat.lt_succ_self _))
    calc
      3 ^ (Δ + 1) * Nat.choose m h
        = 3 * (3 ^ Δ * Nat.choose m h) := by ring
      _ ≤ 3 * (4 ^ Δ * Nat.choose m (h + Δ)) := Nat.mul_le_mul_left 3 ih'
      _ = 4 ^ Δ * (3 * Nat.choose m (h + Δ)) := by ring
      _ ≤ 4 ^ Δ * (4 * Nat.choose m (h + Δ + 1)) := Nat.mul_le_mul_left (4 ^ Δ) hstep
      _ = 4 ^ (Δ + 1) * Nat.choose m (h + (Δ + 1)) := by
          rw [Nat.add_assoc]; ring

/-- **Pure-`ℕ` Linear-Deviation Binomial Tail Lower Bound:**
For every `m ≥ 20`, with `r = m / 10` and `D = (m + r) / 2`, the binomial tail above `D`
satisfies `3 ^ (m / 20 + 1) * 2 ^ m ≤ (m + 1) * 4 ^ (D + 1 - m / 2) * ∑_{j = D+1}^m C(m, j)`. -/
theorem gr00_binomial_tail_linear_exp_lb {m : ℕ} (hm : 20 ≤ m) :
    3 ^ (m / 20 + 1) * 2 ^ m ≤
      (m + 1) * 4 ^ ((m + m / 10) / 2 + 1 - m / 2) *
        ∑ j ∈ Finset.Icc ((m + m / 10) / 2 + 1) m, Nat.choose m j := by
  let r := m / 10
  let D := (m + r) / 2
  let h := m / 2
  let k := D + 1
  let Δ := k - h
  have hk_ge_h : h ≤ k := by omega
  have hadd : h + Δ = k := Nat.add_sub_of_le hk_ge_h
  have hΔ_lb : m / 20 + 1 ≤ Δ := by omega
  have hk_le_m : k ≤ m := by omega
  have hstep_all : ∀ t, h ≤ t → t < h + Δ → 7 * t + 3 ≤ 4 * m := by
    intro t _ ht2
    omega
  have hratio : 3 ^ Δ * Nat.choose m h ≤ 4 ^ Δ * Nat.choose m k := by
    have := choose_iter_three_four (m := m) (h := h) (Δ := Δ) hstep_all
    rwa [hadd] at this
  have hsingle_le_tail :
      Nat.choose m k ≤ ∑ j ∈ Finset.Icc k m, Nat.choose m j :=
    Finset.single_le_sum (f := fun j => Nat.choose m j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_refl k, hk_le_m⟩)
  have hpow_mono : 3 ^ (m / 20 + 1) ≤ 3 ^ Δ := Nat.pow_le_pow_right (by omega) hΔ_lb
  calc
    3 ^ (m / 20 + 1) * 2 ^ m
      ≤ 3 ^ Δ * 2 ^ m := Nat.mul_le_mul_right _ hpow_mono
    _ ≤ 3 ^ Δ * ((m + 1) * Nat.choose m h) :=
        Nat.mul_le_mul_left _ (central_choose_mul_ge_pow m)
    _ = (m + 1) * (3 ^ Δ * Nat.choose m h) := by ring
    _ ≤ (m + 1) * (4 ^ Δ * Nat.choose m k) := Nat.mul_le_mul_left _ hratio
    _ ≤ (m + 1) * (4 ^ Δ * ∑ j ∈ Finset.Icc k m, Nat.choose m j) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsingle_le_tail)
    _ = (m + 1) * 4 ^ Δ * ∑ j ∈ Finset.Icc k m, Nat.choose m j := by ring

/-- Single-output Boolean `MOD₃` indicator function over `ZMod 2`:
`mod3Indicator n x = 1` iff `(∑ i, (x i).val) % 3 = 0`, else `0`. -/
def mod3Indicator (n : ℕ) (x : Fin n → ZMod 2) : ZMod 2 :=
  if (∑ i : Fin n, (x i).val) % 3 = 0 then 1 else 0

/-- Restricting the last two coordinates of `mod3Indicator (m + 2)` to `(0, 0)`, `(1, 1)`, and
`(1, 0)` extracts all three residue indicators modulo `3` on `Fin m → ZMod 2`. -/
theorem mod3Indicator_snoc_residues (m : ℕ) (x : Fin m → ZMod 2) :
    mod3Indicator (m + 2) (Fin.snoc (Fin.snoc x 0) 0) =
      (if (∑ i : Fin m, (x i).val) % 3 = 0 then 1 else 0) ∧
    mod3Indicator (m + 2) (Fin.snoc (Fin.snoc x 1) 1) =
      (if (∑ i : Fin m, (x i).val) % 3 = 1 then 1 else 0) ∧
    mod3Indicator (m + 2) (Fin.snoc (Fin.snoc x 1) 0) =
      (if (∑ i : Fin m, (x i).val) % 3 = 2 then 1 else 0) := by
  have hsum : ∀ (a b : ZMod 2),
      (∑ i : Fin (m + 2),
        ((Fin.snoc (α := fun _ => ZMod 2)
          (Fin.snoc (α := fun _ => ZMod 2) x a) b) i).val) =
        (∑ i : Fin m, (x i).val) + a.val + b.val := by
    intro a b
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    have hinner :
        (∑ i : Fin (m + 1),
          ((Fin.snoc (α := fun _ => ZMod 2)
            (Fin.snoc (α := fun _ => ZMod 2) x a) b) i.castSucc).val) =
          (∑ i : Fin m, (x i).val) + a.val := by
      simp only [Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp [Fin.snoc_castSucc]
    rw [hinner]
  refine ⟨?_, ?_, ?_⟩
  · unfold mod3Indicator
    rw [hsum 0 0]
    simp
  · unfold mod3Indicator
    rw [hsum 1 1]
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    rw [hval1]
    have hiff : ((∑ i : Fin m, (x i).val) + 1 + 1) % 3 = 0 ↔
        (∑ i : Fin m, (x i).val) % 3 = 1 := by omega
    simp [hiff]
  · unfold mod3Indicator
    rw [hsum 1 0]
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have hval0 : (0 : ZMod 2).val = 0 := rfl
    rw [hval1, hval0]
    have hiff : ((∑ i : Fin m, (x i).val) + 1 + 0) % 3 = 0 ↔
        (∑ i : Fin m, (x i).val) % 3 = 2 := by omega
    simp [hiff]

/-- **Three-Residue Decomposition Lemma for Single-Output `MOD₃`:**
If `C : Depth3Circuit 2 (m + 2)` computes `mod3Indicator (m + 2)`, then for any rank threshold
`r : ℕ`, there exists `P : MvPolynomial (Fin m) GF4` of total degree at most `r` disagreeing
with `mod3Char m` on at most `3 * C.topFanIn * 2 ^ (m - r)` points of `Fin m → ZMod 2`. -/
theorem gr00_mod3_indicator_to_gf4_approx {m : ℕ} (C : Depth3Circuit 2 (m + 2))
    (hC : ∀ x : Fin (m + 2) → ZMod 2, C.eval x = mod3Indicator (m + 2) x) (r : ℕ) :
    ∃ P : MvPolynomial (Fin m) GF4,
      P.totalDegree ≤ r ∧
      (Finset.univ.filter (fun x : Fin m → ZMod 2 =>
        MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P ≠ mod3Char m x)).card ≤
          3 * C.topFanIn * 2 ^ (m - r) := by
  classical
  let C₀ : Depth3Circuit 2 m := (C.restrictLast 0).restrictLast 0
  let C₁ : Depth3Circuit 2 m := (C.restrictLast 1).restrictLast 1
  let C₂ : Depth3Circuit 2 m := (C.restrictLast 0).restrictLast 1
  obtain ⟨P₀, hdeg₀, herr₀⟩ := gr00_depth3_f2_decomp C₀ r
  obtain ⟨P₁, hdeg₁, herr₁⟩ := gr00_depth3_f2_decomp C₁ r
  obtain ⟨P₂, hdeg₂, herr₂⟩ := gr00_depth3_f2_decomp C₂ r
  let P : MvPolynomial (Fin m) GF4 :=
    MvPolynomial.map zmod2ToGF4 P₀ +
      MvPolynomial.C GF4.omega * MvPolynomial.map zmod2ToGF4 P₁ +
      MvPolynomial.C (GF4.omega ^ 2) * MvPolynomial.map zmod2ToGF4 P₂
  refine ⟨P, ?_, ?_⟩
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (totalDegree_map_le zmod2ToGF4 P₀) hdeg₀
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact le_trans (totalDegree_map_le zmod2ToGF4 P₁) hdeg₁
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact le_trans (totalDegree_map_le zmod2ToGF4 P₂) hdeg₂
  · let E₀ := Finset.univ.filter (fun x : Fin m → ZMod 2 => C₀.eval x ≠ MvPolynomial.eval x P₀)
    let E₁ := Finset.univ.filter (fun x : Fin m → ZMod 2 => C₁.eval x ≠ MvPolynomial.eval x P₁)
    let E₂ := Finset.univ.filter (fun x : Fin m → ZMod 2 => C₂.eval x ≠ MvPolynomial.eval x P₂)
    have hsub :
        Finset.univ.filter (fun x : Fin m → ZMod 2 =>
          MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P ≠ mod3Char m x) ⊆
        E₀ ∪ (E₁ ∪ E₂) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_contra hnot
      simp only [E₀, E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1, h2⟩
      apply hx
      have hres := mod3Indicator_snoc_residues m x
      have hC0 : C₀.eval x = if (∑ i : Fin m, (x i).val) % 3 = 0 then 1 else 0 := by
        simp only [C₀, Depth3Circuit.eval_restrictLast, hC]
        exact hres.1
      have hC1 : C₁.eval x = if (∑ i : Fin m, (x i).val) % 3 = 1 then 1 else 0 := by
        simp only [C₁, Depth3Circuit.eval_restrictLast, hC]
        exact hres.2.1
      have hC2 : C₂.eval x = if (∑ i : Fin m, (x i).val) % 3 = 2 then 1 else 0 := by
        simp only [C₂, Depth3Circuit.eval_restrictLast, hC]
        exact hres.2.2
      have hmap : ∀ Q : MvPolynomial (Fin m) (ZMod 2),
          MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) (MvPolynomial.map zmod2ToGF4 Q) =
            zmod2ToGF4 (MvPolynomial.eval x Q) := by
        intro Q
        rw [MvPolynomial.eval_map]
        exact (MvPolynomial.hom_eval₂ Q (RingHom.id (ZMod 2)) zmod2ToGF4 x).symm
      have hevalP :
          MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P =
            zmod2ToGF4 (C₀.eval x) + GF4.omega * zmod2ToGF4 (C₁.eval x) +
              GF4.omega ^ 2 * zmod2ToGF4 (C₂.eval x) := by
        simp only [P, map_add, map_mul, MvPolynomial.eval_C, hmap, ← h0, ← h1, ← h2]
      rw [hevalP, hC0, hC1, hC2]
      unfold mod3Char
      conv_rhs => rw [gf4_omega_pow_mod_three]
      have hmod : (∑ i : Fin m, (x i).val) % 3 = 0 ∨
          (∑ i : Fin m, (x i).val) % 3 = 1 ∨
          (∑ i : Fin m, (x i).val) % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · rw [hm0]; simp
      · rw [hm1]; simp
      · rw [hm2]; simp
    have hcard_union : (E₀ ∪ (E₁ ∪ E₂)).card ≤ E₀.card + E₁.card + E₂.card := by
      calc
        (E₀ ∪ (E₁ ∪ E₂)).card ≤ E₀.card + (E₁ ∪ E₂).card := Finset.card_union_le _ _
        _ ≤ E₀.card + (E₁.card + E₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = E₀.card + E₁.card + E₂.card := by ring
    have ht0 : C₀.topFanIn = C.topFanIn := by simp [C₀]
    have ht1 : C₁.topFanIn = C.topFanIn := by simp [C₁]
    have ht2 : C₂.topFanIn = C.topFanIn := by simp [C₂]
    have hE0 : E₀.card ≤ C.topFanIn * 2 ^ (m - r) := ht0 ▸ herr₀
    have hE1 : E₁.card ≤ C.topFanIn * 2 ^ (m - r) := ht1 ▸ herr₁
    have hE2 : E₂.card ≤ C.topFanIn * 2 ^ (m - r) := ht2 ▸ herr₂
    calc
      (Finset.univ.filter (fun x : Fin m → ZMod 2 =>
        MvPolynomial.eval (fun i => zmod2ToGF4 (x i)) P ≠ mod3Char m x)).card
        ≤ (E₀ ∪ (E₁ ∪ E₂)).card := Finset.card_le_card hsub
      _ ≤ E₀.card + E₁.card + E₂.card := hcard_union
      _ ≤ C.topFanIn * 2 ^ (m - r) + C.topFanIn * 2 ^ (m - r) + C.topFanIn * 2 ^ (m - r) := by
          omega
      _ = 3 * C.topFanIn * 2 ^ (m - r) := by ring

/-- **Unconditional Grigoriev–Razborov Exponential Lower Bound for `MOD₃` Over `𝔽₂` (All `n ≥ 22`):**
Every non-homogeneous `Depth3Circuit 2 n` computing `mod3Indicator n` satisfies
`3 ^ ((n - 2) / 20) ≤ 8 * (n - 1) * C.topFanIn`. -/
theorem gr00_mod3_indicator_depth3_exp_lb_all_ge22 {n : ℕ} (hn : 22 ≤ n)
    (C : Depth3Circuit 2 n) (hC : ∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) :
    3 ^ ((n - 2) / 20) ≤ 8 * (n - 1) * C.topFanIn := by
  have hmain : ∀ m : ℕ, 20 ≤ m →
      ∀ (C' : Depth3Circuit 2 (m + 2)),
        (∀ x : Fin (m + 2) → ZMod 2, C'.eval x = mod3Indicator (m + 2) x) →
        3 ^ (m / 20) ≤ 8 * (m + 1) * C'.topFanIn := by
    intro m hm C' hC'
    let r := m / 10
    let D := (m + r) / 2
    let Δ := D + 1 - m / 2
    obtain ⟨P, hdeg, herr⟩ := gr00_mod3_indicator_to_gf4_approx C' hC' r
    have hsmol := gr00_mod3_degree_d_error_lower_bound hdeg
    have htail := gr00_binomial_tail_linear_exp_lb hm
    have hcomb :
        3 ^ (m / 20 + 1) * 2 ^ m ≤
          (m + 1) * 4 ^ Δ * (3 * C'.topFanIn * 2 ^ (m - r)) :=
      le_trans htail (Nat.mul_le_mul_left _ (le_trans hsmol herr))
    have h2m : 2 ^ m = 2 ^ r * 2 ^ (m - r) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ m)]
    rw [h2m] at hcomb
    have hpos_mr : 0 < 2 ^ (m - r) := Nat.pos_of_ne_zero (by positivity)
    have hcancel_mr :
        3 ^ (m / 20 + 1) * 2 ^ r ≤ (m + 1) * 4 ^ Δ * (3 * C'.topFanIn) := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos_mr
      calc
        3 ^ (m / 20 + 1) * 2 ^ r * 2 ^ (m - r)
          = 3 ^ (m / 20 + 1) * (2 ^ r * 2 ^ (m - r)) := by ring
        _ ≤ (m + 1) * 4 ^ Δ * (3 * C'.topFanIn * 2 ^ (m - r)) := hcomb
        _ = (m + 1) * 4 ^ Δ * (3 * C'.topFanIn) * 2 ^ (m - r) := by ring
    have h4Δ : 4 ^ Δ ≤ 8 * 2 ^ r := by
      have h2Δ : 2 * Δ ≤ r + 3 := by omega
      calc
        4 ^ Δ = (2 ^ 2) ^ Δ := by norm_num
        _ = 2 ^ (2 * Δ) := by rw [← pow_mul]
        _ ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by omega) h2Δ
        _ = 8 * 2 ^ r := by rw [pow_add]; ring
    have hstep : 3 ^ (m / 20 + 1) * 2 ^ r ≤ (m + 1) * (8 * 2 ^ r) * (3 * C'.topFanIn) :=
      le_trans hcancel_mr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4Δ))
    have hpos_3r : 0 < 3 * 2 ^ r := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos_3r
    calc
      3 ^ (m / 20) * (3 * 2 ^ r) = 3 ^ (m / 20 + 1) * 2 ^ r := by rw [pow_succ]; ring
      _ ≤ (m + 1) * (8 * 2 ^ r) * (3 * C'.topFanIn) := hstep
      _ = 8 * (m + 1) * C'.topFanIn * (3 * 2 ^ r) := by ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  simpa [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using
    hmain m (by omega) C hC

/-- Pure-`ℕ` exponential domination helper: `160 * (k + 1) * 2 ^ k ≤ 3 ^ k` for all `k ≥ 21`. -/
theorem linear_mul_pow2_le_pow3 {k : ℕ} (hk : 21 ≤ k) :
    160 * (k + 1) * 2 ^ k ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hcoeff : 320 * (k + 2) ≤ 3 * (160 * (k + 1)) := by omega
    calc
      160 * (k + 1 + 1) * 2 ^ (k + 1)
        = 320 * (k + 2) * 2 ^ k := by rw [pow_succ]; ring
      _ ≤ 3 * (160 * (k + 1)) * 2 ^ k := Nat.mul_le_mul_right _ hcoeff
      _ = 3 * (160 * (k + 1) * 2 ^ k) := by ring
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) := by rw [pow_succ]; ring

/-- **Flagship Unconditional Exponential `ΣΠΣ` Lower Bound for `MOD₃` Over `𝔽₂`:**
For every `n ≥ 422`, every unrestricted (non-homogeneous) depth-3 `ΣΠΣ` arithmetic circuit
`C : Depth3Circuit 2 n` computing `mod3Indicator n` has top fan-in at least `2 ^ ((n - 2) / 20)`. -/
theorem gr00_mod3_indicator_depth3_exp_lb {n : ℕ} (hn : 422 ≤ n)
    (C : Depth3Circuit 2 n) (hC : ∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) :
    2 ^ ((n - 2) / 20) ≤ C.topFanIn := by
  have hge22 : 22 ≤ n := by omega
  have hlb := gr00_mod3_indicator_depth3_exp_lb_all_ge22 hge22 C hC
  let k := (n - 2) / 20
  have hk : 21 ≤ k := by omega
  have hlin : 8 * (n - 1) ≤ 160 * (k + 1) := by omega
  have hdom : 8 * (n - 1) * 2 ^ k ≤ 3 ^ k :=
    le_trans (Nat.mul_le_mul_right _ hlin) (linear_mul_pow2_le_pow3 hk)
  have hpos : 0 < 8 * (n - 1) := by omega
  exact Nat.le_of_mul_le_mul_left (le_trans hdom hlb) hpos

/-- Helper showing that `2 ^ (m / 20)` eventually strictly exceeds any polynomial `A * n ^ k`. -/
theorem exists_exp_gt_poly (A k : ℕ) :
    ∃ n₀ : ℕ, 422 ≤ n₀ ∧ ∀ n ≥ n₀, A * n ^ k < 2 ^ ((n - 2) / 20) := by
  have h2z : ∀ z : ℕ, 2 ≤ z → 2 * z ≤ 2 ^ z := by
    intro z hz
    induction z, hz using Nat.le_induction with
    | base => norm_num
    | succ z hz ih =>
      rw [pow_succ]
      omega
  have haux : ∀ (d B : ℕ), ∃ T : ℕ, 1 ≤ T ∧ ∀ t ≥ T, B * t ^ d < 2 ^ t := by
    intro d
    induction d with
    | zero =>
      intro B
      refine ⟨B + 1, by omega, fun t ht => ?_⟩
      simp only [pow_zero, mul_one]
      have hlt : t < 2 ^ t := Nat.lt_two_pow_self
      omega
    | succ d ih =>
      intro B
      obtain ⟨T₀, hT₀1, hT₀⟩ := ih (B * 3 ^ d + 1)
      refine ⟨max 4 (2 * T₀), by omega, fun t ht => ?_⟩
      let u := t / 2
      have hu : T₀ ≤ u := by omega
      have ht_le_3u : t ≤ 3 * u := by omega
      have htu_ge2 : 2 ≤ t - u := by omega
      have ht_le_pow : t ≤ 2 ^ (t - u) := by
        have h1 := h2z (t - u) htu_ge2
        omega
      have hih_u : (B * 3 ^ d + 1) * u ^ d < 2 ^ u := hT₀ u hu
      have hpos_tu : 0 < 2 ^ (t - u) := by positivity
      calc
        B * t ^ (d + 1) = B * t ^ d * t := by rw [pow_succ]; ring
        _ ≤ B * (3 * u) ^ d * 2 ^ (t - u) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left B (Nat.pow_le_pow_left ht_le_3u d)) ht_le_pow
        _ = (B * 3 ^ d) * u ^ d * 2 ^ (t - u) := by rw [mul_pow]; ring
        _ ≤ (B * 3 ^ d + 1) * u ^ d * 2 ^ (t - u) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
        _ < 2 ^ u * 2 ^ (t - u) := Nat.mul_lt_mul_of_pos_right hih_u hpos_tu
        _ = 2 ^ t := by rw [← pow_add, Nat.add_sub_of_le (by omega : u ≤ t)]
  obtain ⟨T, hT1, hT⟩ := haux k (A * 40 ^ k)
  refine ⟨max 422 (20 * T + 2), by omega, fun n hn => ?_⟩
  let t := (n - 2) / 20
  have htT : T ≤ t := by omega
  have hn_le : n ≤ 40 * t := by omega
  calc
    A * n ^ k ≤ A * (40 * t) ^ k := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn_le k)
    _ = (A * 40 ^ k) * t ^ k := by rw [mul_pow]; ring
    _ < 2 ^ t := hT t htT

/-- **Super-Polynomial / Exponential Separation Corollary (`MOD₃ ∉ poly-ΣΠΣ(𝔽₂)`):**
For every polynomial top fan-in bound `A * n ^ k`, for all sufficiently large `n`, no
unrestricted depth-3 `ΣΠΣ` circuit of top fan-in at most `A * n ^ k` over `ZMod 2` computes
`mod3Indicator n`. -/
theorem gr00_mod3_not_poly_depth3_f2 (A k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C : Depth3Circuit 2 n,
      (∀ x : Fin n → ZMod 2, C.eval x = mod3Indicator n x) → A * n ^ k < C.topFanIn := by
  obtain ⟨n₀, hn₀, hdom⟩ := exists_exp_gt_poly A k
  refine ⟨n₀, fun n hn C hC => ?_⟩
  exact lt_of_lt_of_le (hdom n hn) (gr00_mod3_indicator_depth3_exp_lb (le_trans hn₀ hn) C hC)

/-! ## Section 4: General Prime Field `ZMod p` Exponential Lower Bound (`weightThreshold p n`) -/

/-- The integer digit-sum weight `∑ i, (x i).val ∈ {0, ..., (p - 1) * n}` of `x : Fin n → ZMod p`. -/
def hammingWeightZMod {p n : ℕ} (x : Fin n → ZMod p) : ℕ :=
  ∑ i : Fin n, (x i).val

/-- Explicit half-weight threshold function on `Fin n → ZMod p`:
`weightThreshold p n x = 1` iff `(p - 1) * n / 2 + 1 ≤ ∑ i, (x i).val`, else `0`.
For `p = 2`, this is the Boolean majority function `MAJ_n`. -/
def weightThreshold (p n : ℕ) (x : Fin n → ZMod p) : ZMod p :=
  if (p - 1) * n / 2 + 1 ≤ hammingWeightZMod x then 1 else 0

/-- Falling-factorial polynomial `∏ i, ∏ c < (a i).val, (X i - C (c : ZMod p))` anchored at
`a : Fin n → ZMod p`. -/
noncomputable def fallingFactPoly {p n : ℕ} (a : Fin n → ZMod p) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∏ i : Fin n, ∏ c ∈ Finset.range (a i).val, (MvPolynomial.X i - MvPolynomial.C (c : ZMod p))

/-- `fallingFactPoly a` has total degree at most `hammingWeightZMod a`. -/
theorem totalDegree_fallingFactPoly_le {p n : ℕ} (a : Fin n → ZMod p) :
    (fallingFactPoly a).totalDegree ≤ hammingWeightZMod a := by
  unfold fallingFactPoly hammingWeightZMod
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hfac : ∀ c ∈ Finset.range (a i).val,
      (MvPolynomial.X i - MvPolynomial.C (c : ZMod p) : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤
        1 := by
    intro c _
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    refine max_le (totalDegree_X_le_one i) ?_
    refine le_trans (totalDegree_neg_le _) ?_
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  simpa using Finset.sum_le_sum hfac

/-- Diagonal nonvanishing of `fallingFactPoly a` at `x = a` over a prime field `ZMod p`. -/
theorem eval_fallingFactPoly_self_ne_zero {p n : ℕ} [Fact (Nat.Prime p)] (a : Fin n → ZMod p) :
    MvPolynomial.eval a (fallingFactPoly a) ≠ 0 := by
  unfold fallingFactPoly
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro c hc
  rw [Finset.mem_range] at hc
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  intro h0
  have hEq : a i = (c : ZMod p) := sub_eq_zero.mp h0
  have hc_lt : c < p := lt_trans hc (ZMod.val_lt (a i))
  have hval : (c : ZMod p).val = c := ZMod.val_natCast_of_lt hc_lt
  have : (a i).val = c := by rw [hEq, hval]
  omega

/-- Strict triangular vanishing of `fallingFactPoly a`: if `hammingWeightZMod y ≤ hammingWeightZMod a`
and `y ≠ a`, then `MvPolynomial.eval y (fallingFactPoly a) = 0`. -/
theorem eval_fallingFactPoly_eq_zero_of_weight_le {p n : ℕ} [NeZero p]
    {a y : Fin n → ZMod p} (hw : hammingWeightZMod y ≤ hammingWeightZMod a) (hne : y ≠ a) :
    MvPolynomial.eval y (fallingFactPoly a) = 0 := by
  have hex : ∃ i : Fin n, (y i).val < (a i).val := by
    by_contra hall
    push Not at hall
    have heq_val : ∀ i : Fin n, (y i).val = (a i).val := by
      intro i
      by_contra hne_i
      have hlt : (a i).val < (y i).val := lt_of_le_of_ne (hall i) (Ne.symm hne_i)
      have hsum_lt : ∑ j : Fin n, (a j).val < ∑ j : Fin n, (y j).val :=
        Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
      exact absurd hsum_lt (not_lt_of_ge hw)
    apply hne
    funext i
    exact ZMod.val_injective p (heq_val i)
  rcases hex with ⟨i, hi⟩
  unfold fallingFactPoly
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
  simp [map_sub]

/-- Every function `g : (Fin n → ZMod p) → ZMod p` agrees on `{x | hammingWeightZMod x ≤ d}`
with a multivariate polynomial of total degree at most `d`. -/
theorem gr00_low_weight_interpolates {p n : ℕ} [Fact (Nat.Prime p)] (d : ℕ)
    (g : (Fin n → ZMod p) → ZMod p) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p),
      Q.totalDegree ≤ d ∧
      ∀ x : Fin n → ZMod p, hammingWeightZMod x ≤ d → MvPolynomial.eval x Q = g x := by
  classical
  induction d with
  | zero =>
    refine ⟨MvPolynomial.C (g 0), by simp, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      funext i
      have hval0 : (x i).val = 0 := by
        have hle : (x i).val ≤ ∑ j : Fin n, (x j).val :=
          Finset.single_le_sum (f := fun j => (x j).val) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        unfold hammingWeightZMod at hx
        omega
      exact ZMod.val_injective p (by simpa using hval0)
    simp [hx0]
  | succ d ih =>
    obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ := ih
    let layer : Finset (Fin n → ZMod p) :=
      Finset.univ.filter (fun a => hammingWeightZMod a = d + 1)
    let Δ : MvPolynomial (Fin n) (ZMod p) :=
      ∑ a ∈ layer,
        MvPolynomial.C
          ((g a - MvPolynomial.eval a Q₀) * (MvPolynomial.eval a (fallingFactPoly a))⁻¹) *
          fallingFactPoly a
    refine ⟨Q₀ + Δ, ?_, ?_⟩
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_trans hQ₀_deg (Nat.le_succ d)) ?_)
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro a ha
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have hwa : hammingWeightZMod a = d + 1 := (Finset.mem_filter.mp ha).2
      exact hwa ▸ totalDegree_fallingFactPoly_le a
    · intro x hx
      rw [map_add]
      by_cases hle : hammingWeightZMod x ≤ d
      · have hΔ0 : MvPolynomial.eval x Δ = 0 := by
          unfold Δ
          rw [map_sum]
          refine Finset.sum_eq_zero (fun a ha => ?_)
          have hwa : hammingWeightZMod a = d + 1 := (Finset.mem_filter.mp ha).2
          have hne : x ≠ a := fun h => by rw [h] at hle; omega
          have hw : hammingWeightZMod x ≤ hammingWeightZMod a := by omega
          simp [map_mul, eval_fallingFactPoly_eq_zero_of_weight_le hw hne]
        rw [hΔ0, add_zero, hQ₀_eval x hle]
      · have hwx : hammingWeightZMod x = d + 1 := by omega
        have hx_mem : x ∈ layer := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx⟩
        have hΔx : MvPolynomial.eval x Δ = g x - MvPolynomial.eval x Q₀ := by
          unfold Δ
          rw [map_sum, Finset.sum_eq_single x]
          · simp only [map_mul, MvPolynomial.eval_C]
            rw [mul_assoc, inv_mul_cancel₀ (eval_fallingFactPoly_self_ne_zero x), mul_one]
          · intro a ha hne
            have hwa : hammingWeightZMod a = d + 1 := (Finset.mem_filter.mp ha).2
            have hw : hammingWeightZMod x ≤ hammingWeightZMod a := by omega
            simp [map_mul, eval_fallingFactPoly_eq_zero_of_weight_le hw hne.symm]
          · intro hnot
            exact absurd hx_mem hnot
        rw [hΔx]
        ring

/-- Every function `g : (Fin n → ZMod p) → ZMod p` agrees on
`{x | (p - 1) * n - d ≤ hammingWeightZMod x}` with a polynomial of total degree at most `d`,
obtained via the degree-`1` involution `x_i ↦ (p - 1 : ZMod p) - x_i`. -/
theorem gr00_high_weight_interpolates {p n : ℕ} [Fact (Nat.Prime p)] (d : ℕ)
    (g : (Fin n → ZMod p) → ZMod p) :
    ∃ Q : MvPolynomial (Fin n) (ZMod p),
      Q.totalDegree ≤ d ∧
      ∀ x : Fin n → ZMod p, (p - 1) * n - d ≤ hammingWeightZMod x →
        MvPolynomial.eval x Q = g x := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let flip : (Fin n → ZMod p) → (Fin n → ZMod p) := fun x i => ((p - 1 : ℕ) : ZMod p) - x i
  have hflip_val : ∀ (a : ZMod p), (((p - 1 : ℕ) : ZMod p) - a).val = (p - 1) - a.val := by
    intro a
    have ha : a.val < p := ZMod.val_lt a
    have hlt : (p - 1) - a.val < p := by omega
    have hcast : (((p - 1) - a.val : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) - a := by
      rw [Nat.cast_sub (by omega : a.val ≤ p - 1), ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  have hflip_inv : ∀ x : Fin n → ZMod p, flip (flip x) = x := by
    intro x
    funext i
    simp [flip]
  have hflip_wt : ∀ x : Fin n → ZMod p,
      hammingWeightZMod (flip x) + hammingWeightZMod x = (p - 1) * n := by
    intro x
    unfold hammingWeightZMod
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin n, (flip x i).val + (x i).val = p - 1 := by
      intro i
      rw [hflip_val (x i)]
      have := ZMod.val_lt (x i)
      omega
    simp [Finset.sum_congr rfl (fun i _ => hpt i), mul_comm]
  obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ := gr00_low_weight_interpolates d (fun y => g (flip y))
  let subMap : Fin n → MvPolynomial (Fin n) (ZMod p) :=
    fun i => MvPolynomial.C ((p - 1 : ℕ) : ZMod p) - MvPolynomial.X i
  let Q : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.bind₁ subMap Q₀
  refine ⟨Q, ?_, ?_⟩
  · refine le_trans (totalDegree_bind₁_le_of_le_one subMap (fun i => ?_) Q₀) hQ₀_deg
    unfold subMap
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    refine max_le ?_ (le_trans (totalDegree_neg_le _) (totalDegree_X_le_one i))
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  · intro x hx
    change MvPolynomial.eval x (MvPolynomial.bind₁ subMap Q₀) = g x
    have hbind :
        MvPolynomial.eval x (MvPolynomial.bind₁ subMap Q₀) =
          MvPolynomial.eval (fun i => MvPolynomial.eval x (subMap i)) Q₀ :=
      MvPolynomial.eval₂Hom_bind₁ (RingHom.id (ZMod p)) x subMap Q₀
    rw [hbind]
    have hfun : (fun i => MvPolynomial.eval x (subMap i)) = flip x := by
      funext i
      simp [subMap, flip]
    rw [hfun]
    have hwt_flip : hammingWeightZMod (flip x) ≤ d := by
      have := hflip_wt x
      omega
    rw [hQ₀_eval (flip x) hwt_flip, hflip_inv x]

/-- Reduced monomial `∏ i, (x i) ^ (e i).val` indexed by `e : Fin n → ZMod p`. -/
def zmodMonom {p n : ℕ} (e : Fin n → ZMod p) (x : Fin n → ZMod p) : ZMod p :=
  ∏ i : Fin n, (x i) ^ (e i).val

/-- The `ZMod p`-subspace of functions `S → ZMod p` spanned by reduced monomials `zmodMonom e`
with `hammingWeightZMod e ≤ D`. -/
noncomputable def lowDegZModSpan (p n D : ℕ) (S : Finset (Fin n → ZMod p)) :
    Submodule (ZMod p) (S → ZMod p) :=
  Submodule.span (ZMod p)
    (Set.image (fun e : Fin n → ZMod p => fun x : S => zmodMonom e x.1)
      {e : Fin n → ZMod p | hammingWeightZMod e ≤ D})

/-- Monotonicity of `lowDegZModSpan` in `D`. -/
theorem lowDegZModSpan_mono {p n D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (S : Finset (Fin n → ZMod p)) :
    lowDegZModSpan p n D₁ S ≤ lowDegZModSpan p n D₂ S := by
  refine Submodule.span_mono ?_
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, le_trans he h, rfl⟩

/-- Multiplying a reduced monomial `zmodMonom e` (`hammingWeightZMod e ≤ k`) by `x j` stays in
`lowDegZModSpan p n (k + 1) S`, using Fermat's Little Theorem `x^p = x` when `(e j).val = p - 1`. -/
theorem x_mul_zmodMonom_mem_lowDegZModSpan {p n k : ℕ} [Fact (Nat.Prime p)]
    (S : Finset (Fin n → ZMod p)) (j : Fin n) {e : Fin n → ZMod p}
    (he : hammingWeightZMod e ≤ k) :
    (fun x : S => x.1 j * zmodMonom e x.1) ∈ lowDegZModSpan p n (k + 1) S := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  by_cases htop : (e j).val + 1 < p
  · let e' : Fin n → ZMod p := Function.update e j (e j + 1)
    have hval_j : (e' j).val = (e j).val + 1 := by
      simp only [e', Function.update_self]
      have hcast : (((e j).val + 1 : ℕ) : ZMod p) = e j + 1 := by
        simp [Nat.cast_add]
      rw [← hcast, ZMod.val_natCast_of_lt htop]
    have hfun : (fun x : S => x.1 j * zmodMonom e x.1) = (fun x : S => zmodMonom e' x.1) := by
      funext x
      unfold zmodMonom
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (x.1 i) ^ (e' i).val) (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (x.1 i) ^ (e i).val) (Finset.mem_univ j)]
      rw [hval_j, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [e', Function.update_of_ne hne]
    rw [hfun]
    refine Submodule.subset_span ⟨e', ?_, rfl⟩
    have hwt : hammingWeightZMod e' = hammingWeightZMod e + 1 := by
      unfold hammingWeightZMod
      rw [← Finset.add_sum_erase Finset.univ (fun i => (e' i).val) (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase Finset.univ (fun i => (e i).val) (Finset.mem_univ j)]
      rw [hval_j]
      have hrest :
          ∑ i ∈ Finset.univ.erase j, (e' i).val = ∑ i ∈ Finset.univ.erase j, (e i).val := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [e', Function.update_of_ne hne]
      rw [hrest]
      omega
    change hammingWeightZMod e' ≤ k + 1
    omega
  · have hmax : (e j).val + 1 = p := by
      have := ZMod.val_lt (e j)
      omega
    let e' : Fin n → ZMod p := Function.update e j 1
    have hval1 : (e' j).val = 1 := by
      simp only [e', Function.update_self]
      have hcast : ((1 : ℕ) : ZMod p) = (1 : ZMod p) := Nat.cast_one
      rw [← hcast, ZMod.val_natCast_of_lt (by omega : 1 < p)]
    have hfun : (fun x : S => x.1 j * zmodMonom e x.1) = (fun x : S => zmodMonom e' x.1) := by
      funext x
      unfold zmodMonom
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (x.1 i) ^ (e' i).val) (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (x.1 i) ^ (e i).val) (Finset.mem_univ j)]
      rw [hval1, pow_one, ← mul_assoc, ← pow_succ', hmax]
      have hflt : (x.1 j) ^ p = x.1 j := by
        have := FiniteField.pow_card (x.1 j)
        rwa [ZMod.card] at this
      rw [hflt]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [e', Function.update_of_ne hne]
    rw [hfun]
    refine Submodule.subset_span ⟨e', ?_, rfl⟩
    have hwt : hammingWeightZMod e' ≤ hammingWeightZMod e := by
      unfold hammingWeightZMod
      rw [← Finset.add_sum_erase Finset.univ (fun i => (e' i).val) (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase Finset.univ (fun i => (e i).val) (Finset.mem_univ j)]
      rw [hval1]
      have hrest :
          ∑ i ∈ Finset.univ.erase j, (e' i).val = ∑ i ∈ Finset.univ.erase j, (e i).val := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [e', Function.update_of_ne hne]
      rw [hrest]
      omega
    change hammingWeightZMod e' ≤ k + 1
    omega

/-- Multiplying any element of `lowDegZModSpan p n k S` by `(x j) ^ c` stays in
`lowDegZModSpan p n (k + c) S`. -/
theorem x_pow_mul_mem_lowDegZModSpan {p n k : ℕ} [Fact (Nat.Prime p)]
    (S : Finset (Fin n → ZMod p)) (j : Fin n) (c : ℕ)
    {f : S → ZMod p} (hf : f ∈ lowDegZModSpan p n k S) :
    (fun x : S => (x.1 j) ^ c * f x) ∈ lowDegZModSpan p n (k + c) S := by
  have hmul1 : ∀ {m : ℕ} {g : S → ZMod p}, g ∈ lowDegZModSpan p n m S →
      (fun x : S => x.1 j * g x) ∈ lowDegZModSpan p n (m + 1) S := by
    intro m g hg
    let M : (S → ZMod p) →ₗ[ZMod p] (S → ZMod p) :=
      { toFun := fun h x => x.1 j * h x
        map_add' := fun h₁ h₂ => by funext x; simp [mul_add]
        map_smul' := fun r h => by funext x; simp [mul_left_comm] }
    change M g ∈ lowDegZModSpan p n (m + 1) S
    have hle : Submodule.map M (lowDegZModSpan p n m S) ≤ lowDegZModSpan p n (m + 1) S := by
      rw [lowDegZModSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact x_mul_zmodMonom_mem_lowDegZModSpan S j he
    exact hle ⟨g, hg, rfl⟩
  induction c with
  | zero => simpa using hf
  | succ c ih =>
    have hfun : (fun x : S => (x.1 j) ^ (c + 1) * f x) =
        (fun x : S => x.1 j * ((x.1 j) ^ c * f x)) := by
      funext x
      rw [pow_succ', mul_assoc]
    rw [hfun, ← Nat.add_assoc]
    exact hmul1 ih

/-- Every polynomial `Q : MvPolynomial (Fin n) (ZMod p)` evaluates on `S` inside
`lowDegZModSpan p n Q.totalDegree S`. -/
theorem eval_mem_lowDegZModSpan {p n : ℕ} [Fact (Nat.Prime p)]
    (S : Finset (Fin n → ZMod p)) (Q : MvPolynomial (Fin n) (ZMod p)) :
    (fun x : S => MvPolynomial.eval x.1 Q) ∈ lowDegZModSpan p n Q.totalDegree S := by
  classical
  have hmon : ∀ d : Fin n →₀ ℕ,
      (fun x : S => d.prod (fun i e => (x.1 i) ^ e)) ∈
        lowDegZModSpan p n (d.sum (fun _ e => e)) S := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
      have hfun : (fun x : S => (0 : Fin n →₀ ℕ).prod (fun i e => (x.1 i) ^ e)) =
          (fun x : S => zmodMonom (0 : Fin n → ZMod p) x.1) := by
        funext x
        simp [zmodMonom]
      rw [hfun]
      exact Submodule.subset_span ⟨0, by simp [hammingWeightZMod], rfl⟩
    | single_add i e g _ _ ih =>
      have hsum : (Finsupp.single i e + g).sum (fun _ c => c) =
          g.sum (fun _ c => c) + e := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, add_comm]
      rw [hsum]
      have hfun :
          (fun x : S => (Finsupp.single i e + g).prod (fun j c => (x.1 j) ^ c)) =
            (fun x : S => (x.1 i) ^ e * g.prod (fun j c => (x.1 j) ^ c)) := by
        funext x
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        congr 1
        exact Finsupp.prod_single_index (h := fun j c => (x.1 j) ^ c) (pow_zero _)
      rw [hfun]
      exact x_pow_mul_mem_lowDegZModSpan S i e ih
  have hfun :
      (fun x : S => MvPolynomial.eval x.1 Q) =
        ∑ d ∈ Q.support, (Q.coeff d) •
          (fun x : S => d.prod (fun i e => (x.1 i) ^ e)) := by
    funext x
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp [MvPolynomial.monomial_eq, map_mul, map_pow, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  refine Submodule.smul_mem _ _ ?_
  exact lowDegZModSpan_mono (MvPolynomial.le_totalDegree hd) S (hmon d)

/-- **Exact Degree-`d` Approximation Lower Bound for `weightThreshold p n` Over Every Prime `p`:**
If `P : MvPolynomial (Fin n) (ZMod p)` has `P.totalDegree ≤ d`, then `P` disagrees with
`weightThreshold p n` on at least `|{x : Fin n → ZMod p | (p - 1) * n / 2 + d < hammingWeightZMod x}|`
inputs of `Fin n → ZMod p`. -/
theorem gr00_weightThreshold_degree_d_error_lb {p n d : ℕ} [Fact (Nat.Prime p)]
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ d) :
    (Finset.univ.filter (fun x : Fin n → ZMod p =>
      (p - 1) * n / 2 + d < hammingWeightZMod x)).card ≤
    (Finset.univ.filter (fun x : Fin n → ZMod p =>
      MvPolynomial.eval x P ≠ weightThreshold p n x)).card := by
  classical
  let h := (p - 1) * n / 2
  let D := h + d
  let S : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun x => MvPolynomial.eval x P = weightThreshold p n x)
  let E : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun x => MvPolynomial.eval x P ≠ weightThreshold p n x)
  have htop : lowDegZModSpan p n D S = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let gExt : (Fin n → ZMod p) → ZMod p := fun x => if hx : x ∈ S then g ⟨x, hx⟩ else 0
    obtain ⟨Q₀, hQ₀_deg, hQ₀_eval⟩ := gr00_low_weight_interpolates h gExt
    obtain ⟨Q₁, hQ₁_deg, hQ₁_eval⟩ := gr00_high_weight_interpolates h gExt
    let R : MvPolynomial (Fin n) (ZMod p) := Q₀ + P * (Q₁ - Q₀)
    have hR_deg : R.totalDegree ≤ D := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hsub : (Q₁ - Q₀).totalDegree ≤ h := by
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
        exact max_le hQ₁_deg (le_trans (totalDegree_neg_le _) hQ₀_deg)
      omega
    have hR_eval : g = fun x : S => MvPolynomial.eval x.1 R := by
      funext x
      have hPx : MvPolynomial.eval x.1 P = weightThreshold p n x.1 := (Finset.mem_filter.mp x.2).2
      change g x = MvPolynomial.eval x.1 (Q₀ + P * (Q₁ - Q₀))
      rw [map_add, map_mul, map_sub, hPx]
      unfold weightThreshold
      by_cases hge : (p - 1) * n / 2 + 1 ≤ hammingWeightZMod x.1
      · simp only [hge, ↓reduceIte, one_mul, add_sub_cancel]
        have hhi : (p - 1) * n - h ≤ hammingWeightZMod x.1 := by omega
        rw [hQ₁_eval x.1 hhi]
        simp [gExt, x.2]
      · simp only [hge, ↓reduceIte, zero_mul, add_zero]
        have hlo : hammingWeightZMod x.1 ≤ h := by omega
        rw [hQ₀_eval x.1 hlo]
        simp [gExt, x.2]
    rw [hR_eval]
    exact lowDegZModSpan_mono hR_deg S (eval_mem_lowDegZModSpan S R)
  let genFin : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun e => hammingWeightZMod e ≤ D)
  let genVecs : Finset (S → ZMod p) := genFin.image (fun e x => zmodMonom e x.1)
  have hspan_top : Submodule.span (ZMod p) (genVecs : Set (S → ZMod p)) = ⊤ := by
    have hcoe : (genVecs : Set (S → ZMod p)) =
        Set.image (fun e : Fin n → ZMod p => fun x : S => zmodMonom e x.1)
          {e : Fin n → ZMod p | hammingWeightZMod e ≤ D} := by
      ext f
      simp [genVecs, genFin]
    rw [hcoe]
    exact htop
  have hS_le : S.card ≤ genFin.card := by
    have hfr_le := finrank_span_le_card (R := ZMod p) (s := (genVecs : Set (S → ZMod p)))
    rw [hspan_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfr_le
    have hto : (genVecs : Set (S → ZMod p)).toFinset = genVecs := by
      ext f
      simp
    rw [hto] at hfr_le
    exact le_trans hfr_le Finset.card_image_le
  have hpart1 : S.card + E.card = p ^ n := by
    have hdisj : Disjoint S E := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : S ∪ E = Finset.univ := by
      ext x
      simp only [S, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  let tailFin : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun e => D < hammingWeightZMod e)
  have hpart2 : genFin.card + tailFin.card = p ^ n := by
    have hdisj : Disjoint genFin tailFin := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    have hunion : genFin ∪ tailFin = Finset.univ := by
      ext e
      simp only [genFin, tailFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  change tailFin.card ≤ E.card
  omega

/-- Over `ZMod 2`, the cardinality of `{x : Fin n → ZMod 2 | D < hammingWeightZMod x}` equals
the exact binomial tail `∑ j ∈ Finset.Icc (D + 1) n, Nat.choose n j`. -/
theorem card_weight_gt_f2_eq_binom_tail (n D : ℕ) :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => D < hammingWeightZMod x)).card =
      ∑ j ∈ Finset.Icc (D + 1) n, Nat.choose n j := by
  classical
  let toSet : (Fin n → ZMod 2) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun i => x i = 1)
  have hwt : ∀ x : Fin n → ZMod 2, hammingWeightZMod x = (toSet x).card := by
    intro x
    unfold hammingWeightZMod toSet
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases zmod2_eq_zero_or_one (x i) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hbij :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => D < hammingWeightZMod x)).card =
        (Finset.univ.filter (fun A : Finset (Fin n) => D < A.card)).card := by
    refine Finset.card_bij (fun x _ => toSet x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [← hwt x]
    · intro x₁ _ x₂ _ hEq
      funext i
      have hi : x₁ i = 1 ↔ x₂ i = 1 := by
        have := Finset.ext_iff.mp hEq i
        simpa [toSet] using this
      rcases zmod2_eq_zero_or_one (x₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (x₂ i) with h2 | h2 <;> simp_all
    · intro A hA
      refine ⟨fun i => if i ∈ A then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
        rw [hwt]
        have hto : toSet (fun i => if i ∈ A then 1 else 0) = A := by
          ext i
          simp [toSet]
        rwa [hto]
      · ext i
        simp [toSet]
  rw [hbij]
  have htot :
      (Finset.univ.filter (fun A : Finset (Fin n) => A.card ≤ D)).card +
        (Finset.univ.filter (fun A : Finset (Fin n) => D < A.card)).card = 2 ^ n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun A : Finset (Fin n) => A.card ≤ D))
        (Finset.univ.filter (fun A : Finset (Fin n) => D < A.card)) := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion :
        Finset.univ.filter (fun A : Finset (Fin n) => A.card ≤ D) ∪
          Finset.univ.filter (fun A : Finset (Fin n) => D < A.card) = Finset.univ := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  rw [card_subsets_card_le n D] at htot
  have hbinom := Nat.sum_range_choose n
  by_cases hDn : D < n
  · have hsplit :
        ∑ j ∈ Finset.range (n + 1), Nat.choose n j =
          (∑ j ∈ Finset.range (D + 1), Nat.choose n j) +
            ∑ j ∈ Finset.Icc (D + 1) n, Nat.choose n j := by
      have hdisj : Disjoint (Finset.range (D + 1)) (Finset.Icc (D + 1) n) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_range] at h1
        simp only [Finset.mem_Icc] at h2
        omega
      have hunion : Finset.range (D + 1) ∪ Finset.Icc (D + 1) n = Finset.range (n + 1) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj]
    omega
  · have hempty : Finset.Icc (D + 1) n = ∅ := by
      ext j
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have hge_empty : Finset.univ.filter (fun A : Finset (Fin n) => D < A.card) = ∅ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
      omega
    rw [hempty, hge_empty, Finset.sum_empty, Finset.card_empty]

/-- **Unconditional Exponential `ΣΠΣ` Lower Bound for `MAJ_n` (`weightThreshold 2 n`) Over `𝔽₂`:**
For every `n ≥ 40`, every non-homogeneous `Depth3Circuit 2 n` computing `weightThreshold 2 n`
satisfies `3 ^ (n / 20 + 1) ≤ 4 * (n + 1) * 2 ^ (n / 20) * C.topFanIn`. -/
theorem gr00_maj_f2_depth3_exp_lb_ratio {n : ℕ} (hn : 40 ≤ n)
    (C : Depth3Circuit 2 n) (hC : ∀ x : Fin n → ZMod 2, C.eval x = weightThreshold 2 n x) :
    3 ^ (n / 20 + 1) ≤ 4 * (n + 1) * 2 ^ (n / 20) * C.topFanIn := by
  let r := n / 20
  let h := n / 2
  let D := h + r
  let k := D + 1
  obtain ⟨P, hdeg, herr⟩ := gr00_depth3_f2_decomp C r
  have hlb := gr00_weightThreshold_degree_d_error_lb (p := 2) hdeg
  have herr' :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        MvPolynomial.eval x P ≠ weightThreshold 2 n x)).card ≤ C.topFanIn * 2 ^ (n - r) := by
    have hEq :
        Finset.univ.filter (fun x : Fin n → ZMod 2 =>
          MvPolynomial.eval x P ≠ weightThreshold 2 n x) =
        Finset.univ.filter (fun x : Fin n → ZMod 2 => C.eval x ≠ MvPolynomial.eval x P) := by
      ext x
      simp [hC x, ne_comm]
    rw [hEq]
    exact herr
  have htail_le : ∑ j ∈ Finset.Icc k n, Nat.choose n j ≤ C.topFanIn * 2 ^ (n - r) := by
    have h1 : (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        (2 - 1) * n / 2 + r < hammingWeightZMod x)).card =
        ∑ j ∈ Finset.Icc k n, Nat.choose n j := by
      simpa [k, D, h] using card_weight_gt_f2_eq_binom_tail n D
    rw [← h1]
    exact le_trans hlb herr'
  have hratio : 3 ^ (r + 1) * Nat.choose n h ≤ 4 ^ (r + 1) * Nat.choose n k := by
    have hstep : ∀ t, h ≤ t → t < h + (r + 1) → 7 * t + 3 ≤ 4 * n := by
      intro t _ ht2
      omega
    have := choose_iter_three_four (m := n) (h := h) (Δ := r + 1) hstep
    simpa [k, D, Nat.add_assoc] using this
  have hsingle : Nat.choose n k ≤ ∑ j ∈ Finset.Icc k n, Nat.choose n j :=
    Finset.single_le_sum (f := fun j => Nat.choose n j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_refl k, by omega⟩)
  have hcomb :
      3 ^ (r + 1) * 2 ^ n ≤ (n + 1) * 4 ^ (r + 1) * (C.topFanIn * 2 ^ (n - r)) := by
    calc
      3 ^ (r + 1) * 2 ^ n
        ≤ 3 ^ (r + 1) * ((n + 1) * Nat.choose n h) :=
          Nat.mul_le_mul_left _ (central_choose_mul_ge_pow n)
      _ = (n + 1) * (3 ^ (r + 1) * Nat.choose n h) := by ring
      _ ≤ (n + 1) * (4 ^ (r + 1) * Nat.choose n k) := Nat.mul_le_mul_left _ hratio
      _ ≤ (n + 1) * (4 ^ (r + 1) * ∑ j ∈ Finset.Icc k n, Nat.choose n j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsingle)
      _ ≤ (n + 1) * (4 ^ (r + 1) * (C.topFanIn * 2 ^ (n - r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htail_le)
      _ = (n + 1) * 4 ^ (r + 1) * (C.topFanIn * 2 ^ (n - r)) := by ring
  have h2n : 2 ^ n = 2 ^ r * 2 ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : r ≤ n)]
  rw [h2n] at hcomb
  have hpos : 0 < 2 ^ r * 2 ^ (n - r) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have h4r : 4 ^ (r + 1) = 4 * (2 ^ r * 2 ^ r) := by
    rw [pow_succ, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    ring
  calc
    3 ^ (r + 1) * (2 ^ r * 2 ^ (n - r))
      ≤ (n + 1) * 4 ^ (r + 1) * (C.topFanIn * 2 ^ (n - r)) := hcomb
    _ = 4 * (n + 1) * 2 ^ r * C.topFanIn * (2 ^ r * 2 ^ (n - r)) := by
        rw [h4r]; ring

/-- Pure-`ℕ` exponential domination helper for `MAJ_n`:
`320 * (k + 1) * 32 ^ k ≤ 81 ^ k` for all `k ≥ 9`. -/
theorem maj_domination_nat {k : ℕ} (hk : 9 ≤ k) :
    320 * (k + 1) * 32 ^ k ≤ 81 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hcoeff : 320 * (k + 2) * 32 ≤ 81 * (320 * (k + 1)) := by omega
    calc
      320 * (k + 1 + 1) * 32 ^ (k + 1)
        = (320 * (k + 2) * 32) * 32 ^ k := by rw [pow_succ]; ring
      _ ≤ 81 * (320 * (k + 1)) * 32 ^ k := Nat.mul_le_mul_right _ hcoeff
      _ = 81 * (320 * (k + 1) * 32 ^ k) := by ring
      _ ≤ 81 * 81 ^ k := Nat.mul_le_mul_left 81 ih
      _ = 81 ^ (k + 1) := by rw [pow_succ]; ring

/-- **Explicit Exponential `ΣΠΣ` Lower Bound for `MAJ_n` (`weightThreshold 2 n`) Over `𝔽₂`:**
For every `n ≥ 720`, every non-homogeneous `Depth3Circuit 2 n` computing `weightThreshold 2 n`
satisfies `2 ^ (n / 80) ≤ C.topFanIn`. -/
theorem gr00_maj_f2_depth3_exp_lb {n : ℕ} (hn : 720 ≤ n)
    (C : Depth3Circuit 2 n) (hC : ∀ x : Fin n → ZMod 2, C.eval x = weightThreshold 2 n x) :
    2 ^ (n / 80) ≤ C.topFanIn := by
  have hratio := gr00_maj_f2_depth3_exp_lb_ratio (by omega : 40 ≤ n) C hC
  let k := n / 80
  let r := n / 20
  have hk9 : 9 ≤ k := by omega
  have hr_ge : 4 * k ≤ r := by omega
  have h81 : 320 * (k + 1) * 32 ^ k ≤ 81 ^ k := maj_domination_nat hk9
  have hj : 2 ^ r * 3 ^ (4 * k) ≤ 2 ^ (4 * k) * 3 ^ r := by
    let j := r - 4 * k
    have hr_eq : r = 4 * k + j := by omega
    rw [hr_eq, pow_add, pow_add]
    have h23 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by omega) j
    calc
      2 ^ (4 * k) * 2 ^ j * 3 ^ (4 * k)
        = 2 ^ (4 * k) * 3 ^ (4 * k) * 2 ^ j := by ring
      _ ≤ 2 ^ (4 * k) * 3 ^ (4 * k) * 3 ^ j := Nat.mul_le_mul_left _ h23
      _ = 2 ^ (4 * k) * (3 ^ (4 * k) * 3 ^ j) := by ring
  have hlin : 4 * (n + 1) ≤ 320 * (k + 1) := by omega
  have hdom : 4 * (n + 1) * 2 ^ r * 2 ^ k ≤ 3 ^ (r + 1) := by
    have hpos3 : 0 < 3 ^ (4 * k) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos3
    calc
      4 * (n + 1) * 2 ^ r * 2 ^ k * 3 ^ (4 * k)
        = 4 * (n + 1) * 2 ^ k * (2 ^ r * 3 ^ (4 * k)) := by ring
      _ ≤ 320 * (k + 1) * 2 ^ k * (2 ^ (4 * k) * 3 ^ r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hlin) hj
      _ = (320 * (k + 1) * 32 ^ k) * 3 ^ r := by
          rw [show (32 : ℕ) = 2 * 2 ^ 4 by norm_num, mul_pow, ← pow_mul]
          ring
      _ ≤ 81 ^ k * 3 ^ r := Nat.mul_le_mul_right _ h81
      _ = 3 ^ (4 * k) * 3 ^ r := by rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul]
      _ ≤ 3 ^ (r + 1) * 3 ^ (4 * k) := by
          rw [pow_succ]; nlinarith [Nat.one_le_pow r 3 (by omega), Nat.one_le_pow (4 * k) 3 (by omega)]
  have hpos_lhs : 0 < 4 * (n + 1) * 2 ^ r := by positivity
  exact Nat.le_of_mul_le_mul_left (le_trans hdom hratio) hpos_lhs

/-! ### Pure-`ℚ` Exponential Tilt and General Prime Field `ZMod p` Exponential Lower Bound -/

/-- Bernoulli's inequality in `ℚ`: for `0 ≤ t`, `1 + (k : ℚ) * t ≤ (1 + t) ^ k`. -/
theorem rat_bernoulli_lower {t : ℚ} (ht : 0 ≤ t) (k : ℕ) :
    1 + (k : ℚ) * t ≤ (1 + t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hnonneg : 0 ≤ (k : ℚ) * t * t := by positivity
    nlinarith

/-- Linear upper bound on `(1 + t) ^ k` in `ℚ`: when `0 ≤ t` and `2 * (k : ℚ) * t ≤ 1`,
`(1 + t) ^ k ≤ 1 + 2 * (k : ℚ) * t`. -/
theorem rat_pow_one_add_le_linear {t : ℚ} (ht : 0 ≤ t) :
    ∀ k : ℕ, 2 * (k : ℚ) * t ≤ 1 → (1 + t) ^ k ≤ 1 + 2 * (k : ℚ) * t
  | 0, _ => by simp
  | k + 1, hkt => by
    have hk_prev : 2 * (k : ℚ) * t ≤ 1 := by
      have : (k : ℚ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    have ih := rat_pow_one_add_le_linear ht k hk_prev
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Reciprocal upper bound on `(1 + t) ^ k` in `ℚ`: for `0 ≤ t`,
`(1 - (k : ℚ) * t) * (1 + t) ^ k ≤ 1`. -/
theorem rat_one_sub_mul_pow_le_one {t : ℚ} (ht : 0 ≤ t) (k : ℕ) :
    (1 - (k : ℚ) * t) * (1 + t) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - ((k : ℚ) + 1) * t) * (1 + t) =
        (1 - (k : ℚ) * t) - ((k : ℚ) + 1) * t * t := by ring
    have h2 : (1 - ((k : ℚ) + 1) * t) * ((1 + t) ^ k * (1 + t)) =
        ((1 - ((k : ℚ) + 1) * t) * (1 + t)) * (1 + t) ^ k := by ring
    rw [h2, h1]
    have hpow_nonneg : 0 ≤ (1 + t) ^ k := by positivity
    have hrem : 0 ≤ ((k : ℚ) + 1) * t * t * (1 + t) ^ k := by positivity
    have hsub : ((1 - (k : ℚ) * t) - ((k : ℚ) + 1) * t * t) * (1 + t) ^ k ≤
        (1 - (k : ℚ) * t) * (1 + t) ^ k := by
      linarith
    exact le_trans hsub ih

/-- Exact sum of squared centered digits:
`3 * ∑ a ∈ Finset.range p, (2 * (a : ℚ) - (p - 1 : ℚ)) ^ 2 = (p : ℚ) * ((p : ℚ) ^ 2 - 1)`. -/
theorem sum_centered_digits_sq (p : ℕ) :
    3 * ∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 =
      (p : ℚ) * ((p : ℚ) ^ 2 - 1) := by
  have hlin_zero : ∀ q : ℕ, ∑ a ∈ Finset.range q, (2 * (a : ℚ) - ((q : ℚ) - 1)) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [Finset.sum_range_succ]
      have hstep :
          ∑ a ∈ Finset.range q, (2 * (a : ℚ) - (((q + 1 : ℕ) : ℚ) - 1)) =
            (∑ a ∈ Finset.range q, (2 * (a : ℚ) - ((q : ℚ) - 1))) - (q : ℚ) := by
        have hex : ∀ a ∈ Finset.range q,
            2 * (a : ℚ) - (((q + 1 : ℕ) : ℚ) - 1) =
              (2 * (a : ℚ) - ((q : ℚ) - 1)) - 1 := by
          intro a _; push_cast; ring
        rw [Finset.sum_congr rfl hex, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hstep, ihq]
      push_cast
      ring
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ a ∈ Finset.range p, (2 * (a : ℚ) - (((p + 1 : ℕ) : ℚ) - 1)) ^ 2 =
          (∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2) -
            2 * (∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1))) + (p : ℚ) := by
      have hexp : ∀ a ∈ Finset.range p,
          (2 * (a : ℚ) - (((p + 1 : ℕ) : ℚ) - 1)) ^ 2 =
            (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 - 2 * (2 * (a : ℚ) - ((p : ℚ) - 1)) + 1 := by
        intro a _
        push_cast
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hshift, hlin_zero p]
    push_cast
    linarith

/-- Symmetric AM-GM lower bound for the geometric partition function in `ℚ`:
for `α > 0`, `(p : ℚ) ^ 2 * α ^ (p - 1) ≤ (∑ a ∈ Finset.range p, α ^ a) ^ 2`. -/
theorem geom_sum_sq_ge_pow (p : ℕ) (hp : 1 ≤ p) {α : ℚ} (hα : 0 < α) :
    (p : ℚ) ^ 2 * α ^ (p - 1) ≤ (∑ a ∈ Finset.range p, α ^ a) ^ 2 := by
  have hrev : ∑ a ∈ Finset.range p, α ^ (p - 1 - a) = ∑ a ∈ Finset.range p, α ^ a := by
    refine Finset.sum_bij (fun a _ => p - 1 - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_range] at ha ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ hEq
      rw [Finset.mem_range] at ha₁ ha₂
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨p - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  have hdouble :
      2 * (∑ a ∈ Finset.range p, α ^ a) ^ 2 =
        ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
          (α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a))) := by
    have h1 : (∑ a ∈ Finset.range p, α ^ a) ^ 2 =
        ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, α ^ (a + (p - 1 - b)) := by
      rw [sq]
      conv_lhs => arg 2; rw [← hrev]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [pow_add]
    have h2 : (∑ a ∈ Finset.range p, α ^ a) ^ 2 =
        ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, α ^ (b + (p - 1 - a)) := by
      rw [h1, Finset.sum_comm]
    calc
      2 * (∑ a ∈ Finset.range p, α ^ a) ^ 2
        = (∑ a ∈ Finset.range p, α ^ a) ^ 2 + (∑ a ∈ Finset.range p, α ^ a) ^ 2 := by ring
      _ = (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, α ^ (a + (p - 1 - b))) +
            (∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, α ^ (b + (p - 1 - a))) := by
          conv_lhs => arg 1; rw [h1]
          conv_lhs => arg 2; rw [h2]
      _ = ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
            (α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← Finset.sum_add_distrib]
  have hpair : ∀ a ∈ Finset.range p, ∀ b ∈ Finset.range p,
      2 * α ^ (p - 1) ≤ α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    by_cases hab : b ≤ a
    · have h1 : a + (p - 1 - b) = (p - 1) + (a - b) := by omega
      have h2 : b + (p - 1 - a) + (a - b) = p - 1 := by omega
      have hprod : α ^ (a + (p - 1 - b)) * α ^ (b + (p - 1 - a)) = (α ^ (p - 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      have hsq : 0 ≤ (α ^ (a + (p - 1 - b)) - α ^ (b + (p - 1 - a))) ^ 2 := sq_nonneg _
      have hsum_sq : (2 * α ^ (p - 1)) ^ 2 ≤
          (α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a))) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a)) := by positivity
      nlinarith
    · have hprod : α ^ (a + (p - 1 - b)) * α ^ (b + (p - 1 - a)) = (α ^ (p - 1)) ^ 2 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      have hsq : 0 ≤ (α ^ (a + (p - 1 - b)) - α ^ (b + (p - 1 - a))) ^ 2 := sq_nonneg _
      have hnonneg : 0 ≤ α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a)) := by positivity
      nlinarith
  have hsum_ge :
      2 * ((p : ℚ) ^ 2 * α ^ (p - 1)) ≤
        ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
          (α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a))) := by
    calc
      2 * ((p : ℚ) ^ 2 * α ^ (p - 1))
        = ∑ _a ∈ Finset.range p, ∑ _b ∈ Finset.range p, (2 * α ^ (p - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p,
            (α ^ (a + (p - 1 - b)) + α ^ (b + (p - 1 - a))) :=
          Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hpair a ha b hb))
  linarith

/-- Product factorization of the tilted partition function over `Fin n → ZMod p`:
`∑ x : Fin n → ZMod p, α ^ (hammingWeightZMod x) = (∑ a ∈ Finset.range p, α ^ a) ^ n`. -/
theorem tilted_partition_eq_pow {p n : ℕ} [NeZero p] (α : ℚ) :
    ∑ x : Fin n → ZMod p, α ^ (hammingWeightZMod x) =
      (∑ a ∈ Finset.range p, α ^ a) ^ n := by
  have hprod :
      ∑ x : Fin n → ZMod p, α ^ (hammingWeightZMod x) =
        ∑ x : Fin n → ZMod p, ∏ i : Fin n, α ^ (x i).val := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold hammingWeightZMod
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod p) => α ^ a.val)]
  have hone : ∑ a : ZMod p, α ^ a.val = ∑ a ∈ Finset.range p, α ^ a := by
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a₁ _ a₂ _ hEq
      exact ZMod.val_injective p hEq
    · intro b hb
      rw [Finset.mem_range] at hb
      exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt hb⟩
    · intro _ _
      rfl
  simp [hone]

/-- Exact variance upper bound under the i.i.d. exponentially tilted product weight `α ^ W(x)`
on `Fin n → ZMod p`:
`∑ x, α ^ W(x) * ((W(x) : ℚ) - n * μ) ^ 2 ≤ n * p ^ 2 * (∑ a < p, α ^ a) ^ n`. -/
theorem tilted_variance_bound {p n : ℕ} [Fact (Nat.Prime p)] {α : ℚ} (hα : 0 < α) :
    let S₀ : ℚ := ∑ a ∈ Finset.range p, α ^ a
    let S₁ : ℚ := ∑ a ∈ Finset.range p, (a : ℚ) * α ^ a
    let μ : ℚ := S₁ / S₀
    ∑ x : Fin n → ZMod p, α ^ (hammingWeightZMod x) * ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ) ^ 2 ≤
      (n : ℚ) * (p : ℚ) ^ 2 * S₀ ^ n := by
  classical
  intro S₀ S₁ μ
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hS₀_pos : 0 < S₀ := by
    unfold S₀
    exact Finset.sum_pos (fun a _ => pow_pos hα a) ⟨0, Finset.mem_range.mpr hp_pos⟩
  have hS₀_ne : S₀ ≠ 0 := ne_of_gt hS₀_pos
  have hone_sum : ∀ f : ℕ → ℚ,
      ∑ a : ZMod p, f a.val = ∑ a ∈ Finset.range p, f a := by
    intro f
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a₁ _ a₂ _ hEq; exact ZMod.val_injective p hEq
    · intro b hb
      rw [Finset.mem_range] at hb
      exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt hb⟩
    · intro _ _; rfl
  have hzero_mean : ∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) = 0 := by
    rw [hone_sum (fun a => α ^ a * ((a : ℚ) - μ))]
    have : ∑ a ∈ Finset.range p, α ^ a * ((a : ℚ) - μ) = S₁ - μ * S₀ := by
      simp only [mul_sub, Finset.sum_sub_distrib, S₁, S₀, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [this]
    simp [μ, div_mul_cancel₀ _ hS₀_ne]
  have hμ_bounds : 0 ≤ μ ∧ μ ≤ (p : ℚ) := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun a _ => by positivity)) (le_of_lt hS₀_pos)
    · rw [div_le_iff₀ hS₀_pos]
      calc
        S₁ = ∑ a ∈ Finset.range p, (a : ℚ) * α ^ a := rfl
        _ ≤ ∑ a ∈ Finset.range p, (p : ℚ) * α ^ a := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            rw [Finset.mem_range] at ha
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt ha) (by positivity)
        _ = (p : ℚ) * S₀ := by rw [← Finset.mul_sum]
  have hcoord_sq : ∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) ^ 2 ≤ (p : ℚ) ^ 2 * S₀ := by
    rw [hone_sum (fun a => α ^ a * ((a : ℚ) - μ) ^ 2)]
    calc
      ∑ a ∈ Finset.range p, α ^ a * ((a : ℚ) - μ) ^ 2
        ≤ ∑ a ∈ Finset.range p, α ^ a * (p : ℚ) ^ 2 := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          rw [Finset.mem_range] at ha
          have ha_le : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast le_of_lt ha
          have hsq_le : ((a : ℚ) - μ) ^ 2 ≤ (p : ℚ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (p : ℚ) ^ 2 * S₀ := by rw [← Finset.sum_mul, mul_comm]
  -- Expand `(∑ i, ((x i).val - μ)) ^ 2 = ∑ i, ∑ j, ((x i).val - μ) * ((x j).val - μ)`.
  have hexpand :
      ∑ x : Fin n → ZMod p, α ^ (hammingWeightZMod x) *
        ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        ∑ x : Fin n → ZMod p,
          (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x j).val : ℚ) - μ) := by
    have hinner : ∀ x : Fin n → ZMod p,
        α ^ (hammingWeightZMod x) * ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x j).val : ℚ) - μ) := by
      intro x
      have hdiff : (hammingWeightZMod x : ℚ) - (n : ℚ) * μ =
          ∑ i : Fin n, (((x i).val : ℚ) - μ) := by
        unfold hammingWeightZMod
        push_cast
        simp [Finset.sum_sub_distrib]
      have hpow : α ^ (hammingWeightZMod x) = ∏ k : Fin n, α ^ (x k).val := by
        unfold hammingWeightZMod
        rw [Finset.prod_pow_eq_pow_sum]
      rw [hdiff, hpow, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [hexpand]
  -- Factor each `(i, j)` term via `Fintype.prod_sum`!
  have hterm : ∀ i j : Fin n,
      ∑ x : Fin n → ZMod p,
        (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x j).val : ℚ) - μ) =
      if i = j then
        (∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) ^ 2) * S₀ ^ (n - 1)
      else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      let f : Fin n → ZMod p → ℚ := fun k a =>
        if k = i then α ^ a.val * ((a.val : ℚ) - μ) ^ 2 else α ^ a.val
      have hfun : ∀ x : Fin n → ZMod p,
          (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x i).val : ℚ) - μ) =
            ∏ k : Fin n, f k (x k) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (x k)) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => α ^ (x k).val) (Finset.mem_univ i)]
        have hrest :
            ∏ k ∈ Finset.univ.erase i, f k (x k) =
              ∏ k ∈ Finset.univ.erase i, α ^ (x k).val := by
          refine Finset.prod_congr rfl (fun k hk => ?_)
          simp [f, (Finset.mem_erase.mp hk).1]
        rw [hrest]
        simp only [f, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl (fun x _ => hfun x), ← Fintype.prod_sum f]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ a : ZMod p, f k a) (Finset.mem_univ i)]
      have hrest :
          ∏ k ∈ Finset.univ.erase i, (∑ a : ZMod p, f k a) = S₀ ^ (n - 1) := by
        have hpt : ∀ k ∈ Finset.univ.erase i, ∑ a : ZMod p, f k a = S₀ := by
          intro k hk
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simp only [f, hne, ↓reduceIte]
          exact hone_sum (fun a => α ^ a)
        rw [Finset.prod_congr rfl hpt, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [hrest]
      simp [f]
    · simp only [hij, ↓reduceIte]
      let f : Fin n → ZMod p → ℚ := fun k a =>
        if k = i then α ^ a.val * ((a.val : ℚ) - μ)
        else if k = j then α ^ a.val * ((a.val : ℚ) - μ)
        else α ^ a.val
      have hfun : ∀ x : Fin n → ZMod p,
          (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x j).val : ℚ) - μ) =
            ∏ k : Fin n, f k (x k) := by
        intro x
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun k => f k (x k)) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (x k)) hj_mem]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => α ^ (x k).val) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => α ^ (x k).val) hj_mem]
        have hrest :
            ∏ k ∈ (Finset.univ.erase i).erase j, f k (x k) =
              ∏ k ∈ (Finset.univ.erase i).erase j, α ^ (x k).val := by
          refine Finset.prod_congr rfl (fun k hk => ?_)
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [f, hki, hkj]
        rw [hrest]
        simp only [f, ↓reduceIte, Ne.symm hij]
        ring
      rw [Finset.sum_congr rfl (fun x _ => hfun x), ← Fintype.prod_sum f]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [f] using hzero_mean
  have hdiag :
      ∑ i : Fin n, ∑ j : Fin n,
        ∑ x : Fin n → ZMod p,
          (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x j).val : ℚ) - μ) =
      (n : ℚ) * ((∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) ^ 2) * S₀ ^ (n - 1)) := by
    have h1 : ∀ i : Fin n,
        ∑ j : Fin n,
          ∑ x : Fin n → ZMod p,
            (∏ k : Fin n, α ^ (x k).val) * (((x i).val : ℚ) - μ) * (((x j).val : ℚ) - μ) =
          (∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) ^ 2) * S₀ ^ (n - 1) := by
      intro i
      rw [Finset.sum_congr rfl (fun j _ => hterm i j)]
      simp
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  rw [hdiag]
  cases n with
  | zero => simp
  | succ m =>
    have hpow_succ : S₀ ^ (m + 1) = S₀ * S₀ ^ m := pow_succ' S₀ m
    simp only [Nat.add_sub_cancel, hpow_succ]
    have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℚ) * S₀ ^ m := by positivity
    calc
      ((m + 1 : ℕ) : ℚ) * ((∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) ^ 2) * S₀ ^ m)
        = (((m + 1 : ℕ) : ℚ) * S₀ ^ m) * (∑ a : ZMod p, α ^ a.val * ((a.val : ℚ) - μ) ^ 2) := by
          ring
      _ ≤ (((m + 1 : ℕ) : ℚ) * S₀ ^ m) * ((p : ℚ) ^ 2 * S₀) :=
          mul_le_mul_of_nonneg_left hcoord_sq hnonneg
      _ = ((m + 1 : ℕ) : ℚ) * (p : ℚ) ^ 2 * (S₀ * S₀ ^ m) := by ring

/-- Bounds on the tilted single-coordinate mean `μ = S₁ / S₀` for `t = 1 / (100 * p ^ 2)` and
`α = 1 + t`: `(p - 1)/2 + 1/2400 ≤ μ ≤ (p - 1)/2 + 1/400`. -/
theorem tilted_mean_bounds {p : ℕ} [Fact (Nat.Prime p)] :
    let t : ℚ := 1 / (100 * (p : ℚ) ^ 2)
    let α : ℚ := 1 + t
    let S₀ : ℚ := ∑ a ∈ Finset.range p, α ^ a
    let S₁ : ℚ := ∑ a ∈ Finset.range p, (a : ℚ) * α ^ a
    let μ : ℚ := S₁ / S₀
    ((p : ℚ) - 1) / 2 + 1 / 2400 ≤ μ ∧ μ ≤ ((p : ℚ) - 1) / 2 + 1 / 400 := by
  intro t α S₀ S₁ μ
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
  have ht_pos : 0 < t := by positivity
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have hα_ge1 : 1 ≤ α := by linarith
  have hα_pow_ub : ∀ k : ℕ, k ≤ p → α ^ k ≤ 1 + 2 * (k : ℚ) * t := by
    intro k hk
    refine rat_pow_one_add_le_linear ht_nonneg k ?_
    have hkQ : (k : ℚ) ≤ (p : ℚ) := by exact_mod_cast hk
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have : 2 * (k : ℚ) * t = (2 * (k : ℚ)) / (100 * (p : ℚ) ^ 2) := by
      unfold t; ring
    rw [this, div_le_one (by positivity)]
    nlinarith
  have hS₀_lb : (p : ℚ) ≤ S₀ := by
    calc
      (p : ℚ) = ∑ _a ∈ Finset.range p, (1 : ℚ) := by simp
      _ ≤ ∑ a ∈ Finset.range p, α ^ a :=
          Finset.sum_le_sum (fun a _ => one_le_pow₀ hα_ge1)
  have hS₀_ub : S₀ ≤ (3 / 2 : ℚ) * (p : ℚ) := by
    calc
      S₀ = ∑ a ∈ Finset.range p, α ^ a := rfl
      _ ≤ ∑ _a ∈ Finset.range p, (3 / 2 : ℚ) := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          rw [Finset.mem_range] at ha
          have h1 := hα_pow_ub a (le_of_lt ha)
          have haQ : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast le_of_lt ha
          have h2 : 2 * (a : ℚ) * t ≤ 1 / 2 := by
            have : 2 * (a : ℚ) * t = (2 * (a : ℚ)) / (100 * (p : ℚ) ^ 2) := by unfold t; ring
            rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
      _ = (3 / 2 : ℚ) * (p : ℚ) := by simp [mul_comm]
  have hS₀_pos : 0 < S₀ := by linarith
  -- Pair `a` with `p - 1 - a` in `2 * S₁ - (p - 1) * S₀`:
  have hpair_id :
      2 * (2 * S₁ - ((p : ℚ) - 1) * S₀) =
        ∑ a ∈ Finset.range p,
          (2 * (a : ℚ) - ((p : ℚ) - 1)) * (α ^ a - α ^ (p - 1 - a)) := by
    have h1 : 2 * S₁ - ((p : ℚ) - 1) * S₀ =
        ∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) * α ^ a := by
      simp only [S₁, S₀, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    have h2 : 2 * S₁ - ((p : ℚ) - 1) * S₀ =
        ∑ a ∈ Finset.range p, (- (2 * (a : ℚ) - ((p : ℚ) - 1))) * α ^ (p - 1 - a) := by
      rw [h1]
      refine Finset.sum_bij (fun a _ => p - 1 - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ hEq; rw [Finset.mem_range] at ha₁ ha₂; omega
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨p - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a ha
        rw [Finset.mem_range] at ha
        have hsub : ((p - 1 - a : ℕ) : ℚ) = (p : ℚ) - 1 - (a : ℚ) := by
          have : a ≤ p - 1 := by omega
          rw [Nat.cast_sub this, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hsub2 : p - 1 - (p - 1 - a) = a := by omega
        rw [hsub, hsub2]
        ring
    calc
      2 * (2 * S₁ - ((p : ℚ) - 1) * S₀)
        = (2 * S₁ - ((p : ℚ) - 1) * S₀) + (2 * S₁ - ((p : ℚ) - 1) * S₀) := by ring
      _ = (∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) * α ^ a) +
            (∑ a ∈ Finset.range p, (- (2 * (a : ℚ) - ((p : ℚ) - 1))) * α ^ (p - 1 - a)) := by
          conv_lhs => arg 1; rw [h1]
          conv_lhs => arg 2; rw [h2]
      _ = ∑ a ∈ Finset.range p,
            (2 * (a : ℚ) - ((p : ℚ) - 1)) * (α ^ a - α ^ (p - 1 - a)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun a _ => by ring)
  -- Pointwise bounds on `(2a - (p-1)) * (α^a - α^(p-1-a))`:
  have hpt_bounds : ∀ a ∈ Finset.range p,
      t * (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 ≤
        (2 * (a : ℚ) - ((p : ℚ) - 1)) * (α ^ a - α ^ (p - 1 - a)) ∧
      (2 * (a : ℚ) - ((p : ℚ) - 1)) * (α ^ a - α ^ (p - 1 - a)) ≤
        3 * t * (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 := by
    intro a ha
    rw [Finset.mem_range] at ha
    have hdiff_bounds : ∀ u v : ℕ, v ≤ u → u < p →
        ((u - v : ℕ) : ℚ) * t ≤ α ^ u - α ^ v ∧
          α ^ u - α ^ v ≤ 3 * ((u - v : ℕ) : ℚ) * t := by
      intro u v hvu hup
      have hfac : α ^ u - α ^ v = α ^ v * (α ^ (u - v) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hvu]
      rw [hfac]
      have h1 : ((u - v : ℕ) : ℚ) * t ≤ α ^ (u - v) - 1 := by
        have := rat_bernoulli_lower ht_nonneg (u - v)
        linarith
      have h2 : α ^ (u - v) - 1 ≤ 2 * ((u - v : ℕ) : ℚ) * t := by
        have := hα_pow_ub (u - v) (by omega)
        linarith
      have h3 : 1 ≤ α ^ v := one_le_pow₀ hα_ge1
      have h4 : α ^ v ≤ 3 / 2 := by
        have hv1 := hα_pow_ub v (by omega)
        have hvQ : (v : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : v ≤ p)
        have hv2 : 2 * (v : ℚ) * t ≤ 1 / 2 := by
          have : 2 * (v : ℚ) * t = (2 * (v : ℚ)) / (100 * (p : ℚ) ^ 2) := by unfold t; ring
          rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      constructor
      · have hnonneg : 0 ≤ ((u - v : ℕ) : ℚ) * t := by positivity
        nlinarith
      · have hnonneg : 0 ≤ α ^ (u - v) - 1 := by linarith [one_le_pow₀ (n := u - v) hα_ge1]
        nlinarith
    by_cases hcmp : p - 1 - a ≤ a
    · have hbd := hdiff_bounds a (p - 1 - a) hcmp ha
      have hcast : ((a - (p - 1 - a) : ℕ) : ℚ) = 2 * (a : ℚ) - ((p : ℚ) - 1) := by
        have h1 : p - 1 - a ≤ a := hcmp
        have h2 : a ≤ p - 1 := by omega
        have h3 : 1 ≤ p := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_one]
        ring
      have hnonneg : 0 ≤ 2 * (a : ℚ) - ((p : ℚ) - 1) := by
        rw [← hcast]; positivity
      rw [hcast] at hbd
      constructor <;> nlinarith
    · have hcmp' : a ≤ p - 1 - a := by omega
      have hbd := hdiff_bounds (p - 1 - a) a hcmp' (by omega)
      have hcast : (((p - 1 - a) - a : ℕ) : ℚ) = - (2 * (a : ℚ) - ((p : ℚ) - 1)) := by
        have h2 : a ≤ p - 1 := by omega
        have h3 : 1 ≤ p := by omega
        rw [Nat.cast_sub hcmp', Nat.cast_sub h2, Nat.cast_sub h3, Nat.cast_one]
        ring
      have hnonneg : 0 ≤ - (2 * (a : ℚ) - ((p : ℚ) - 1)) := by
        rw [← hcast]; positivity
      rw [hcast] at hbd
      constructor <;> nlinarith
  have hsum_lb : t * ((p : ℚ) * ((p : ℚ) ^ 2 - 1) / 3) ≤ 2 * (2 * S₁ - ((p : ℚ) - 1) * S₀) := by
    rw [hpair_id]
    have hsq := sum_centered_digits_sq p
    have hsum_eq :
        ∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 =
          (p : ℚ) * ((p : ℚ) ^ 2 - 1) / 3 := by linarith
    have h1 :
        ∑ a ∈ Finset.range p, t * (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 ≤
          ∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) * (α ^ a - α ^ (p - 1 - a)) :=
      Finset.sum_le_sum (fun a ha => (hpt_bounds a ha).1)
    rw [← Finset.mul_sum, hsum_eq] at h1
    exact h1
  have hsum_ub : 2 * (2 * S₁ - ((p : ℚ) - 1) * S₀) ≤ 3 * t * ((p : ℚ) * ((p : ℚ) ^ 2 - 1) / 3) := by
    rw [hpair_id]
    have hsq := sum_centered_digits_sq p
    have hsum_eq :
        ∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 =
          (p : ℚ) * ((p : ℚ) ^ 2 - 1) / 3 := by linarith
    have h1 :
        ∑ a ∈ Finset.range p, (2 * (a : ℚ) - ((p : ℚ) - 1)) * (α ^ a - α ^ (p - 1 - a)) ≤
          ∑ a ∈ Finset.range p, 3 * t * (2 * (a : ℚ) - ((p : ℚ) - 1)) ^ 2 :=
      Finset.sum_le_sum (fun a ha => (hpt_bounds a ha).2)
    rw [← Finset.mul_sum, hsum_eq] at h1
    exact h1
  have hp_sq_lb : (3 / 4 : ℚ) * (p : ℚ) ^ 2 ≤ (p : ℚ) ^ 2 - 1 := by nlinarith
  have hnum_lb : t * (p : ℚ) * ((p : ℚ) ^ 2 - 1) / 6 ≤ 2 * S₁ - ((p : ℚ) - 1) * S₀ := by linarith
  have hnum_ub : 2 * S₁ - ((p : ℚ) - 1) * S₀ ≤ t * (p : ℚ) * ((p : ℚ) ^ 2 - 1) / 2 := by linarith
  have hS₀_ne : S₀ ≠ 0 := ne_of_gt hS₀_pos
  have hμ_diff : μ - ((p : ℚ) - 1) / 2 = (2 * S₁ - ((p : ℚ) - 1) * S₀) / (2 * S₀) := by
    unfold μ
    field_simp [hS₀_ne]
  constructor
  · have : (1 / 2400 : ℚ) ≤ μ - ((p : ℚ) - 1) / 2 := by
      rw [hμ_diff, le_div_iff₀ (by linarith)]
      have h1 : t * (p : ℚ) * ((p : ℚ) ^ 2 - 1) / 6 ≥ (1 / 800 : ℚ) * (p : ℚ) := by
        have htp : t * (p : ℚ) ^ 2 = 1 / 100 := by
          unfold t; field_simp [show (p : ℚ) ≠ 0 by linarith]
        have : t * (p : ℚ) * ((p : ℚ) ^ 2 - 1) ≥ t * (p : ℚ) * ((3 / 4 : ℚ) * (p : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left hp_sq_lb (by positivity)
        have hrew : t * (p : ℚ) * ((3 / 4 : ℚ) * (p : ℚ) ^ 2) = (3 / 4 : ℚ) * (t * (p : ℚ) ^ 2) * (p : ℚ) := by
          ring
        rw [hrew, htp] at this
        linarith
      linarith
    linarith
  · have : μ - ((p : ℚ) - 1) / 2 ≤ 1 / 400 := by
      rw [hμ_diff, div_le_iff₀ (by linarith)]
      have h1 : t * (p : ℚ) * ((p : ℚ) ^ 2 - 1) / 2 ≤ (1 / 200 : ℚ) * (p : ℚ) := by
        have htp : t * (p : ℚ) ^ 2 = 1 / 100 := by
          unfold t; field_simp [show (p : ℚ) ≠ 0 by linarith]
        have : t * (p : ℚ) * ((p : ℚ) ^ 2 - 1) ≤ t * (p : ℚ) * (p : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hrew : t * (p : ℚ) * (p : ℚ) ^ 2 = (t * (p : ℚ) ^ 2) * (p : ℚ) := by ring
        rw [hrew, htp] at this
        linarith
      linarith
    linarith

/-- **Pure-`ℚ` Tilted Chebyshev Tail Lower Bound Over Every Prime `p`:**
For every prime `p` (`Fact (Nat.Prime p)`) and every `n ≥ 5 * 10 ^ 7 * p ^ 2`, with
`r = n / (5000 * p)` and `b = n / (10000 * p ^ 2)`, the upper weight tail satisfies
`p ^ (2 * n) ≤ 4 * 3 ^ (b + 1) * |{x : Fin n → ZMod p | (p - 1) * n / 2 + (p - 1) * r < hammingWeightZMod x}| ^ 2`. -/
theorem gr00_fp_weight_tail_exp_lb {p n : ℕ} [Fact (Nat.Prime p)] (hn : 5 * 10 ^ 7 * p ^ 2 ≤ n) :
    let r := n / (5000 * p)
    let b := n / (10000 * p ^ 2)
    p ^ (2 * n) ≤
      4 * 3 ^ (b + 1) *
        (Finset.univ.filter (fun x : Fin n → ZMod p =>
          (p - 1) * n / 2 + (p - 1) * r < hammingWeightZMod x)).card ^ 2 := by
  classical
  intro r b
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
  have hnQ : (5 * 10 ^ 7 : ℚ) * (p : ℚ) ^ 2 ≤ (n : ℚ) := by exact_mod_cast hn
  let t : ℚ := 1 / (100 * (p : ℚ) ^ 2)
  let α : ℚ := 1 + t
  let S₀ : ℚ := ∑ a ∈ Finset.range p, α ^ a
  let S₁ : ℚ := ∑ a ∈ Finset.range p, (a : ℚ) * α ^ a
  let μ : ℚ := S₁ / S₀
  have ht_pos : 0 < t := by positivity
  have hα_pos : 0 < α := by linarith
  have hα_ge1 : 1 ≤ α := by linarith
  have hμ := tilted_mean_bounds (p := p)
  change ((p : ℚ) - 1) / 2 + 1 / 2400 ≤ μ ∧ μ ≤ ((p : ℚ) - 1) / 2 + 1 / 400 at hμ
  let B : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun x => |((hammingWeightZMod x : ℚ) - (n : ℚ) * μ)| ≤ (n : ℚ) / 5000)
  let tail : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun x => (p - 1) * n / 2 + (p - 1) * r < hammingWeightZMod x)
  have hB_sub : B ⊆ tail := by
    intro x hx
    simp only [B, tail, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hlow : (n : ℚ) * μ - (n : ℚ) / 5000 ≤ (hammingWeightZMod x : ℚ) := by
      have := (abs_le.mp hx).1
      linarith
    have hpr : ((p - 1) * r : ℚ) ≤ (n : ℚ) / 5000 := by
      have hr1 : r * (5000 * p) ≤ n := Nat.div_mul_le_self n (5000 * p)
      have hr2 : (p - 1) * r * 5000 ≤ n := by
        have hle : p - 1 ≤ p := Nat.sub_le p 1
        calc
          (p - 1) * r * 5000 ≤ p * r * 5000 :=
            Nat.mul_le_mul_right 5000 (Nat.mul_le_mul_right r hle)
          _ = r * (5000 * p) := by ring
          _ ≤ n := hr1
      have hr2Q : ((p - 1 : ℕ) : ℚ) * (r : ℚ) * 5000 ≤ (n : ℚ) := by exact_mod_cast hr2
      have hcast : (((p - 1) * r : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) * (r : ℚ) := by push_cast; rfl
      have : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      nlinarith
    have hhalf : (((p - 1) * n / 2 : ℕ) : ℚ) ≤ ((p : ℚ) - 1) / 2 * (n : ℚ) := by
      have h2 : 2 * ((p - 1) * n / 2) ≤ (p - 1) * n := Nat.mul_div_le ((p - 1) * n) 2
      have h2Q : 2 * (((p - 1) * n / 2 : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) * (n : ℚ) := by
        exact_mod_cast h2
      have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hp1] at h2Q
      linarith
    have hltQ : (((p - 1) * n / 2 + (p - 1) * r : ℕ) : ℚ) < (hammingWeightZMod x : ℚ) := by
      push_cast
      have h1 : (n : ℚ) * (((p : ℚ) - 1) / 2 + 1 / 2400) ≤ (n : ℚ) * μ :=
        mul_le_mul_of_nonneg_left hμ.1 (by positivity)
      have hn_pos : (0 : ℚ) < (n : ℚ) := by nlinarith
      have hcast_p1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hcast_p1]
      linarith
    exact_mod_cast hltQ
  -- Chebyshev bound: `∑_{x ∈ B} α ^ W(x) ≥ (1/2) * S₀ ^ n`.
  have hcheb : (1 / 2 : ℚ) * S₀ ^ n ≤ ∑ x ∈ B, α ^ (hammingWeightZMod x) := by
    let Bc : Finset (Fin n → ZMod p) :=
      Finset.univ.filter (fun x => (n : ℚ) / 5000 < |((hammingWeightZMod x : ℚ) - (n : ℚ) * μ)|)
    have hpart : (∑ x ∈ B, α ^ (hammingWeightZMod x)) + (∑ x ∈ Bc, α ^ (hammingWeightZMod x)) =
        S₀ ^ n := by
      have hdisj : Disjoint B Bc := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        linarith
      have hunion : B ∪ Bc = Finset.univ := by
        ext x
        simp only [B, Bc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt _ _
      rw [← Finset.sum_union hdisj, hunion, tilted_partition_eq_pow]
    have hvar := tilted_variance_bound (p := p) (n := n) hα_pos
    have hBc_ub : ((n : ℚ) / 5000) ^ 2 * ∑ x ∈ Bc, α ^ (hammingWeightZMod x) ≤
        (n : ℚ) * (p : ℚ) ^ 2 * S₀ ^ n := by
      calc
        ((n : ℚ) / 5000) ^ 2 * ∑ x ∈ Bc, α ^ (hammingWeightZMod x)
          = ∑ x ∈ Bc, α ^ (hammingWeightZMod x) * ((n : ℚ) / 5000) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
        _ ≤ ∑ x ∈ Bc, α ^ (hammingWeightZMod x) * ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ) ^ 2 := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            have hx' := (Finset.mem_filter.mp hx).2
            have hsq : ((n : ℚ) / 5000) ^ 2 ≤ ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ) ^ 2 := by
              rw [← sq_abs ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ)]
              have hn0 : 0 ≤ (n : ℚ) / 5000 := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ ∑ x : Fin n → ZMod p,
              α ^ (hammingWeightZMod x) * ((hammingWeightZMod x : ℚ) - (n : ℚ) * μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)
        _ ≤ (n : ℚ) * (p : ℚ) ^ 2 * S₀ ^ n := hvar
    have hBc_half : ∑ x ∈ Bc, α ^ (hammingWeightZMod x) ≤ (1 / 2 : ℚ) * S₀ ^ n := by
      have hpos_r2 : 0 < ((n : ℚ) / 5000) ^ 2 := by
        have : (0 : ℚ) < (n : ℚ) := by nlinarith
        positivity
      have hS₀_nonneg : 0 ≤ S₀ ^ n := by positivity
      have hcoeff : (n : ℚ) * (p : ℚ) ^ 2 ≤ (1 / 2 : ℚ) * ((n : ℚ) / 5000) ^ 2 := by
        nlinarith
      have hmul : ((n : ℚ) / 5000) ^ 2 * ∑ x ∈ Bc, α ^ (hammingWeightZMod x) ≤
          ((n : ℚ) / 5000) ^ 2 * ((1 / 2 : ℚ) * S₀ ^ n) := by
        calc
          ((n : ℚ) / 5000) ^ 2 * ∑ x ∈ Bc, α ^ (hammingWeightZMod x)
            ≤ (n : ℚ) * (p : ℚ) ^ 2 * S₀ ^ n := hBc_ub
          _ ≤ (1 / 2 : ℚ) * ((n : ℚ) / 5000) ^ 2 * S₀ ^ n :=
              mul_le_mul_of_nonneg_right hcoeff hS₀_nonneg
          _ = ((n : ℚ) / 5000) ^ 2 * ((1 / 2 : ℚ) * S₀ ^ n) := by ring
      exact le_of_mul_le_mul_left hmul hpos_r2
    linarith
  -- Upper bound on `α ^ (2 * W(x))` for every `x ∈ B`:
  have hB_wt_ub : ∀ x ∈ B, 2 * hammingWeightZMod x ≤ (p - 1) * n + 60 * p ^ 2 * (b + 1) := by
    intro x hx
    have hx' := (abs_le.mp (Finset.mem_filter.mp hx).2).2
    have h1 : (hammingWeightZMod x : ℚ) ≤ (n : ℚ) * μ + (n : ℚ) / 5000 := by linarith
    have h2 : (n : ℚ) * μ ≤ (n : ℚ) * (((p : ℚ) - 1) / 2 + 1 / 400) :=
      mul_le_mul_of_nonneg_left hμ.2 (by positivity)
    have hn_lt : n < 10000 * p ^ 2 * (b + 1) := by
      have hlt := Nat.lt_div_mul_add (a := n) (b := 10000 * p ^ 2) (by positivity)
      have hmul : b * (10000 * p ^ 2) + 10000 * p ^ 2 = 10000 * p ^ 2 * (b + 1) := by ring
      change n < b * (10000 * p ^ 2) + 10000 * p ^ 2 at hlt
      omega
    have hn_ltQ : (n : ℚ) ≤ (10000 * (p : ℚ) ^ 2) * ((b : ℚ) + 1) := by
      have : (n : ℚ) < ((10000 * p ^ 2 * (b + 1) : ℕ) : ℚ) := by exact_mod_cast hn_lt
      push_cast at this
      linarith
    have hQ : (2 * hammingWeightZMod x : ℚ) ≤
        ((p - 1) * n + 60 * p ^ 2 * (b + 1) : ℕ) := by
      push_cast
      have hcast_p1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hcast_p1]
      nlinarith
    exact_mod_cast hQ
  have hα60 : α ^ (60 * p ^ 2) ≤ 3 := by
    have hinv := rat_one_sub_mul_pow_le_one (le_of_lt ht_pos) (60 * p ^ 2)
    have hkt : ((60 * p ^ 2 : ℕ) : ℚ) * t = 3 / 5 := by
      push_cast
      unfold t
      field_simp [show (p : ℚ) ≠ 0 by linarith]
      ring
    rw [hkt] at hinv
    linarith
  have hsum_B_sq :
      (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2 ≤
        (B.card : ℚ) ^ 2 * (α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1)) := by
    have hpt : ∀ x ∈ B, (α ^ (hammingWeightZMod x)) ^ 2 ≤ α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1) := by
      intro x hx
      rw [← pow_mul, mul_comm (hammingWeightZMod x) 2]
      calc
        α ^ (2 * hammingWeightZMod x)
          ≤ α ^ ((p - 1) * n + 60 * p ^ 2 * (b + 1)) :=
            pow_le_pow_right₀ hα_ge1 (hB_wt_ub x hx)
        _ = α ^ ((p - 1) * n) * (α ^ (60 * p ^ 2)) ^ (b + 1) := by
            rw [pow_add]
            congr 1
            rw [pow_mul]
        _ ≤ α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα60 (b + 1)) (by positivity)
    have hcs : (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2 ≤
        (B.card : ℚ) * ∑ x ∈ B, (α ^ (hammingWeightZMod x)) ^ 2 := by
      have hdiff_nonneg :
          0 ≤ ∑ x ∈ B, ∑ y ∈ B,
            (α ^ (hammingWeightZMod x) - α ^ (hammingWeightZMod y)) ^ 2 :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
      have hexp :
          ∑ x ∈ B, ∑ y ∈ B,
            (α ^ (hammingWeightZMod x) - α ^ (hammingWeightZMod y)) ^ 2 =
          2 * (B.card : ℚ) * (∑ x ∈ B, (α ^ (hammingWeightZMod x)) ^ 2) -
            2 * (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2 := by
        have h1 : ∀ x ∈ B,
            ∑ y ∈ B, (α ^ (hammingWeightZMod x) - α ^ (hammingWeightZMod y)) ^ 2 =
              (B.card : ℚ) * (α ^ (hammingWeightZMod x)) ^ 2 -
                2 * α ^ (hammingWeightZMod x) * (∑ y ∈ B, α ^ (hammingWeightZMod y)) +
                ∑ y ∈ B, (α ^ (hammingWeightZMod y)) ^ 2 := by
          intro x _
          have hsq : ∀ y ∈ B,
              (α ^ (hammingWeightZMod x) - α ^ (hammingWeightZMod y)) ^ 2 =
                (α ^ (hammingWeightZMod x)) ^ 2 -
                  2 * α ^ (hammingWeightZMod x) * α ^ (hammingWeightZMod y) +
                  (α ^ (hammingWeightZMod y)) ^ 2 := fun y _ => by ring
          rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hmid :
            ∑ x ∈ B, 2 * α ^ (hammingWeightZMod x) * ∑ y ∈ B, α ^ (hammingWeightZMod y) =
              2 * (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hmid]
        ring
      linarith
    calc
      (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2
        ≤ (B.card : ℚ) * ∑ x ∈ B, (α ^ (hammingWeightZMod x)) ^ 2 := hcs
      _ ≤ (B.card : ℚ) * ∑ _x ∈ B, (α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (B.card : ℚ) ^ 2 * (α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hS₀_sq : (p : ℚ) ^ (2 * n) * α ^ ((p - 1) * n) ≤ (S₀ ^ n) ^ 2 := by
    have h1 := geom_sum_sq_ge_pow p (by omega) hα_pos
    have hpow := pow_le_pow_left₀ (by positivity) h1 n
    calc
      (p : ℚ) ^ (2 * n) * α ^ ((p - 1) * n)
        = ((p : ℚ) ^ 2 * α ^ (p - 1)) ^ n := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (S₀ ^ 2) ^ n := hpow
      _ = (S₀ ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hfinalQ :
      (p : ℚ) ^ (2 * n) * α ^ ((p - 1) * n) ≤
        4 * (3 : ℚ) ^ (b + 1) * (tail.card : ℚ) ^ 2 * α ^ ((p - 1) * n) := by
    have hB_le_tail : (B.card : ℚ) ≤ (tail.card : ℚ) := by
      exact_mod_cast Finset.card_le_card hB_sub
    have hcheb_sq : (1 / 4 : ℚ) * (S₀ ^ n) ^ 2 ≤ (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2 := by
      have h0 : 0 ≤ (1 / 2 : ℚ) * S₀ ^ n := by positivity
      nlinarith
    have hB2_le : (B.card : ℚ) ^ 2 ≤ (tail.card : ℚ) ^ 2 := by nlinarith
    have hstep1 : (1 / 4 : ℚ) * ((p : ℚ) ^ (2 * n) * α ^ ((p - 1) * n)) ≤
        (tail.card : ℚ) ^ 2 * (α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1)) := by
      calc
        (1 / 4 : ℚ) * ((p : ℚ) ^ (2 * n) * α ^ ((p - 1) * n))
          ≤ (1 / 4 : ℚ) * (S₀ ^ n) ^ 2 := by linarith
        _ ≤ (∑ x ∈ B, α ^ (hammingWeightZMod x)) ^ 2 := hcheb_sq
        _ ≤ (B.card : ℚ) ^ 2 * (α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1)) := hsum_B_sq
        _ ≤ (tail.card : ℚ) ^ 2 * (α ^ ((p - 1) * n) * (3 : ℚ) ^ (b + 1)) :=
            mul_le_mul_of_nonneg_right hB2_le (by positivity)
    linarith
  have hcancel : (p : ℚ) ^ (2 * n) ≤ 4 * (3 : ℚ) ^ (b + 1) * (tail.card : ℚ) ^ 2 :=
    le_of_mul_le_mul_right hfinalQ (pow_pos hα_pos _)
  exact_mod_cast hcancel

/-- **Flagship General Prime Field `ZMod p` Exponential `ΣΠΣ` Lower Bound:**
For *every* prime `p` (`Fact (Nat.Prime p)`) and every `n ≥ 5 * 10 ^ 7 * p ^ 2`, every
unrestricted (non-homogeneous) depth-3 `ΣΠΣ` arithmetic circuit `C : Depth3Circuit p n`
computing `weightThreshold p n` satisfies `2 ^ (n / (10000 * p ^ 2) - 2) ≤ C.topFanIn`. -/
theorem gr00_weightThreshold_fp_depth3_exp_lb {p n : ℕ} [Fact (Nat.Prime p)]
    (hn : 5 * 10 ^ 7 * p ^ 2 ≤ n) (C : Depth3Circuit p n)
    (hC : ∀ x : Fin n → ZMod p, C.eval x = weightThreshold p n x) :
    2 ^ (n / (10000 * p ^ 2) - 2) ≤ C.topFanIn := by
  let r := n / (5000 * p)
  let b := n / (10000 * p ^ 2)
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hb_ge : 2 ≤ b := by
    have : 5000 ≤ b := by
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      nlinarith
    omega
  have hr_ge : 2 * b * p ≤ r := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have hb_mul : b * (10000 * p ^ 2) ≤ n := Nat.div_mul_le_self n (10000 * p ^ 2)
    calc
      2 * b * p * (5000 * p) = b * (10000 * p ^ 2) := by ring
      _ ≤ n := hb_mul
  have hr_le_n : r ≤ n := Nat.div_le_self n (5000 * p)
  obtain ⟨P, hdeg, herr⟩ := gr00_depth3_low_degree_plus_sparse_error C r
  have hlb := gr00_weightThreshold_degree_d_error_lb (p := p) hdeg
  have herr_wt :
      (Finset.univ.filter (fun x : Fin n → ZMod p =>
        MvPolynomial.eval x P ≠ weightThreshold p n x)).card ≤
          C.topFanIn * ((p - 1) ^ r * p ^ (n - r)) := by
    have hEq :
        Finset.univ.filter (fun x : Fin n → ZMod p =>
          MvPolynomial.eval x P ≠ weightThreshold p n x) =
        Finset.univ.filter (fun x : Fin n → ZMod p => C.eval x ≠ MvPolynomial.eval x P) := by
      ext x
      simp [hC x, ne_comm]
    rw [hEq]
    exact herr
  have htail_le :
      (Finset.univ.filter (fun x : Fin n → ZMod p =>
        (p - 1) * n / 2 + (p - 1) * r < hammingWeightZMod x)).card ≤
          C.topFanIn * ((p - 1) ^ r * p ^ (n - r)) :=
    le_trans hlb herr_wt
  have htail_lb := gr00_fp_weight_tail_exp_lb (p := p) hn
  have hcomb :
      p ^ (2 * n) ≤
        4 * 3 ^ (b + 1) * (C.topFanIn * ((p - 1) ^ r * p ^ (n - r))) ^ 2 :=
    le_trans htail_lb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htail_le 2))
  have hsplit_pn : p ^ (2 * n) = p ^ (2 * r) * (p ^ (n - r)) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hsplit_pn] at hcomb
  have hpos_nr : 0 < (p ^ (n - r)) ^ 2 := by positivity
  have hcancel_nr :
      p ^ (2 * r) ≤ 4 * 3 ^ (b + 1) * C.topFanIn ^ 2 * (p - 1) ^ (2 * r) := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos_nr
    calc
      p ^ (2 * r) * (p ^ (n - r)) ^ 2
        ≤ 4 * 3 ^ (b + 1) * (C.topFanIn * ((p - 1) ^ r * p ^ (n - r))) ^ 2 := hcomb
      _ = 4 * 3 ^ (b + 1) * C.topFanIn ^ 2 * (p - 1) ^ (2 * r) * (p ^ (n - r)) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm r 2]
          ring
  -- Bernoulli: `2 * (p - 1) ^ p ≤ p ^ p` (since `(1 + 1/(p-1))^p ≥ 1 + p/(p-1) ≥ 2`):
  have hbern : 2 * (p - 1) ^ p ≤ p ^ p := by
    have hp1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
      have : 1 ≤ p - 1 := by omega
      exact_mod_cast this
    have h1 := rat_bernoulli_lower (t := 1 / ((p - 1 : ℕ) : ℚ)) (by positivity) p
    have hadd : (1 : ℚ) + 1 / ((p - 1 : ℕ) : ℚ) = (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
      have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      field_simp [ne_of_gt hp1_pos]
      linarith
    rw [hadd, div_pow] at h1
    have h2 : (2 : ℚ) ≤ 1 + (p : ℚ) * (1 / ((p - 1 : ℕ) : ℚ)) := by
      have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have : (1 : ℚ) ≤ (p : ℚ) / ((p - 1 : ℕ) : ℚ) := by
        rw [one_le_div hp1_pos, hcast]; linarith
      rw [mul_one_div]
      linarith
    have h3 : (2 : ℚ) ≤ (p : ℚ) ^ p / ((p - 1 : ℕ) : ℚ) ^ p := le_trans h2 h1
    have h4 : (2 : ℚ) * ((p - 1 : ℕ) : ℚ) ^ p ≤ (p : ℚ) ^ p :=
      (le_div_iff₀ (pow_pos hp1_pos p)).mp h3
    exact_mod_cast h4
  have h16 : 16 ^ b * (p - 1) ^ (2 * r) ≤ p ^ (2 * r) := by
    have h4bp : 4 * b * p ≤ 2 * r := by
      have : 4 * b * p = 2 * (2 * b * p) := by ring
      omega
    have hpow4b : 16 ^ b * ((p - 1) ^ p) ^ (4 * b) ≤ (p ^ p) ^ (4 * b) := by
      have hpow := Nat.pow_le_pow_left hbern (4 * b)
      rw [mul_pow] at hpow
      have h16eq : 2 ^ (4 * b) = 16 ^ b := by rw [pow_mul]; norm_num
      rwa [h16eq] at hpow
    have hbase : 16 ^ b * (p - 1) ^ (4 * b * p) ≤ p ^ (4 * b * p) := by
      simpa [← pow_mul, mul_comm p (4 * b)] using hpow4b
    let d := 2 * r - 4 * b * p
    have hd : 2 * r = 4 * b * p + d := by omega
    rw [hd, pow_add, pow_add]
    have hpd : (p - 1) ^ d ≤ p ^ d := Nat.pow_le_pow_left (Nat.sub_le p 1) d
    calc
      16 ^ b * ((p - 1) ^ (4 * b * p) * (p - 1) ^ d)
        = (16 ^ b * (p - 1) ^ (4 * b * p)) * (p - 1) ^ d := by ring
      _ ≤ p ^ (4 * b * p) * p ^ d := Nat.mul_le_mul hbase hpd
  have hpos_pm1 : 0 < (p - 1) ^ (2 * r) := by
    have : 0 < p - 1 := by omega
    positivity
  have h16_le : 16 ^ b ≤ 4 * 3 ^ (b + 1) * C.topFanIn ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos_pm1
    exact le_trans h16 hcancel_nr
  have hsq : (2 ^ (b - 2)) ^ 2 ≤ C.topFanIn ^ 2 := by
    have h4_le : 4 ^ (b - 2) * (4 * 3 ^ (b + 1)) ≤ 16 ^ b := by
      have h12 : 4 ^ (b - 2) * (4 * 3 ^ (b + 1)) = 12 * 4 ^ (b - 2) * 3 ^ b := by
        rw [pow_succ]; ring
      have h16_split : 16 ^ b = 16 ^ 2 * 16 ^ (b - 2) := by
        rw [← pow_add, Nat.add_sub_of_le hb_ge]
      have h3_split : 3 ^ b = 9 * 3 ^ (b - 2) := by
        have : b = 2 + (b - 2) := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      rw [h12, h3_split, h16_split]
      have h12_le_16 : 12 ^ (b - 2) ≤ 16 ^ (b - 2) := Nat.pow_le_pow_left (by omega) (b - 2)
      calc
        12 * 4 ^ (b - 2) * (9 * 3 ^ (b - 2))
          = 108 * (4 ^ (b - 2) * 3 ^ (b - 2)) := by ring
        _ = 108 * 12 ^ (b - 2) := by rw [← mul_pow]; norm_num
        _ ≤ 256 * 16 ^ (b - 2) := Nat.mul_le_mul (by norm_num) h12_le_16
        _ = 16 ^ 2 * 16 ^ (b - 2) := by norm_num
    have hpos3 : 0 < 4 * 3 ^ (b + 1) := by positivity
    have h4eq : (2 ^ (b - 2)) ^ 2 = 4 ^ (b - 2) := by
      rw [← pow_mul, mul_comm (b - 2) 2, pow_mul]; norm_num
    rw [h4eq]
    refine Nat.le_of_mul_le_mul_left ?_ hpos3
    calc
      4 * 3 ^ (b + 1) * 4 ^ (b - 2) = 4 ^ (b - 2) * (4 * 3 ^ (b + 1)) := by ring
      _ ≤ 16 ^ b := h4_le
      _ ≤ 4 * 3 ^ (b + 1) * C.topFanIn ^ 2 := h16_le
  by_contra hlt
  push Not at hlt
  have : C.topFanIn ^ 2 < (2 ^ (b - 2)) ^ 2 := by nlinarith
  omega

end PNP.GR00SmolenskyTailAndExponentialLBCore
