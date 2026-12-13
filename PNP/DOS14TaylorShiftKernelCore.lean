/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNisanWigdersonHSG
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Multivariate Taylor Expansion, Directional Derivatives, & Shift Stabilizer Kernel (`DOS14` §3–§4)

This module develops the formal algebraic foundations for Zeev Dvir, Rafael Oliveira, and Amir
Shpilka, *"Testing Equivalence of Polynomials under Shifts"* (`ECCC TR14-003` Rev #2,
`https://eccc.weizmann.ac.il/report/2014/003/`, `https://arxiv.org/abs/1401.3714`,
`https://doi.org/10.1007/978-3-662-43948-7_35`):

1. **Shift Homomorphisms, Kernel, Cosets, & Characteristic Guard (`Section 1`):**
   - Reuses `PNP.AlgebraicNisanWigdersonHSG.shiftHom` for `x ↦ x + a` and defines the shift
     stabilizer kernel `shiftKernel f` (`S_f`, `Definition 4.1`) and shift coset `shiftCoset f g`
     (`S_{f,g}`, `Definition 4.3`).
   - Proves bidirectional shift-equivalence symmetry `a ∈ shiftCoset f g ↔ -a ∈ shiftCoset g f`
     and establishes the characteristic guard `CharZero F ∨ D < ringChar F` needed so `0..D`
     embed injectively and `k! ≠ 0` for `k ≤ D`.
2. **Directional Derivatives & Domino Effect (`Section 2`, `Def 3.1`, `Obs 3.3–3.4`):**
   - Defines explicit multi-index directional derivatives `dirDeriv` (`Eq. (4)`) and homogeneous
     component derivatives `dirDerivHomog` (`Eq. (5)`), proving equivalence with recursive
     application `dirDerivRec` (`Observation 3.3`, `Eq. (6)`).
   - Proves commutativity of first-order directional operators and the **Domino Effect**
     (`Observation 3.4`): `dirDeriv a 1 f = dirDeriv b 1 f → ∀ r ≥ 1, dirDeriv a r f = dirDeriv b r f`.
3. **Univariate Taylor Polynomial & Taylor Expansion (`Section 3`, `Lem 3.5`, `Obs 3.2`, `Obs 3.6`):**
   - Constructs `taylorPoly a f : Polynomial (MvPolynomial (Fin n) F)` evaluating `f(x + T • a)`
     and proves `(taylorPoly a f).derivative = taylorPoly a (dirDeriv1 a f)` over any commutative
     ring, deriving `Lemma 3.5`, `Observation 3.2`, and `Observation 3.6` without basis changes.
4. **Stabilizer Subspace Structure & Small-Characteristic Counterexamples (`Section 4`, `Obs 4.2`,
   `Lem 4.4–4.7`):**
   - Proves `shiftKernel f` is a vector subspace (`Observation 4.2`), coset structure (`Lemma 4.4`),
     `a ∈ shiftKernel f ↔ dirDeriv a 1 f = 0` (`Lemma 4.5`), `Corollary 4.6`, and `Lemma 4.7`,
     together with explicit finite-field counterexamples (`ZMod 2` and `ZMod 3`) showing why
     `CharZero F ∨ f.totalDegree < ringChar F` is necessary.
-/

set_option autoImplicit false

namespace PNP.DOS14TaylorShiftKernelCore

open scoped BigOperators
open PNP.AlgebraicNisanWigdersonHSG

/-! ## Section 1: Shift Homomorphisms, Kernel, Cosets, & Characteristic Guard -/

section ShiftAndCharacteristic

/-- `shiftHom a` fixes constant polynomials `MvPolynomial.C c`. -/
@[simp] theorem shiftHom_C {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (c : R) :
    shiftHom a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [shiftHom]

/-- `shiftHom a` maps variable `MvPolynomial.X i` to `MvPolynomial.X i + MvPolynomial.C (a i)`. -/
@[simp] theorem shiftHom_X {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (i : Fin n) :
    shiftHom a (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (a i) := by
  simp [shiftHom]

/-- Shifting by `0` is the identity polynomial automorphism. -/
@[simp] theorem shiftHom_zero {R : Type} [CommRing R] {n : Nat} (f : MvPolynomial (Fin n) R) :
    shiftHom (0 : Fin n → R) f = f := by
  change shiftHom (0 : Fin n → R) f = AlgHom.id R (MvPolynomial (Fin n) R) f
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp

/-- Shift homomorphisms compose additively: `shiftHom a (shiftHom b f) = shiftHom (a + b) f`. -/
theorem shiftHom_comp_add {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    shiftHom a (shiftHom b f) = shiftHom (a + b) f := by
  change (shiftHom a).comp (shiftHom b) f = shiftHom (a + b) f
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [Pi.add_apply, add_assoc]

/-- `shiftHom (-a)` is the two-sided inverse of `shiftHom a`. -/
@[simp] theorem shiftHom_neg_comp {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    shiftHom (-a) (shiftHom a f) = f := by
  rw [shiftHom_comp_add, neg_add_cancel, shiftHom_zero]

/-- Evaluating `shiftHom a f` at `x` equals evaluating `f` at `x + a`. -/
@[simp] theorem eval_shiftHom {R : Type} [CommRing R] {n : Nat} (a x : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.eval x (shiftHom a f) = MvPolynomial.eval (fun i => x i + a i) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Shifting never increases total degree. -/
theorem totalDegree_shiftHom_le {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    (shiftHom a f).totalDegree ≤ f.totalDegree := by
  have hf : f = ∑ μ ∈ f.support, MvPolynomial.C (f.coeff μ) *
      ∏ j : Fin n, MvPolynomial.X j ^ μ j := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  conv_lhs => rw [hf, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum f.support _).trans (Finset.sup_le fun μ hμ => ?_)
  rw [map_mul, shiftHom_C, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (∏ j : Fin n, shiftHom a (MvPolynomial.X j ^ μ j)).totalDegree ≤
      ∑ j : Fin n, μ j := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
      (Finset.sum_le_sum fun j _ => ?_)
    rw [map_pow, shiftHom_X]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hlin : (MvPolynomial.X j + MvPolynomial.C (a j) : MvPolynomial (Fin n) R).totalDegree ≤
        1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left (μ j) hlin).trans (by simp)
  have hsum_eq : (∑ j : Fin n, μ j) = μ.sum fun _ k => k := by
    rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    exact Finsupp.notMem_support_iff.mp hj
  exact hprod.trans (hsum_eq ▸ MvPolynomial.le_totalDegree hμ)

/-- **Shift Stabilizer Kernel (`Definition 4.1`, `S_f`):**
The set of shift vectors `a : Fin n → F` leaving `f(x + a) = f(x)` identically. -/
def shiftKernel {R : Type} [CommRing R] {n : Nat} (f : MvPolynomial (Fin n) R) :
    Set (Fin n → R) :=
  {a | shiftHom a f = f}

/-- **Shift Equivalence Coset (`Definition 4.3`, `S_{f,g}`):**
The set of shift vectors `a : Fin n → F` satisfying `f(x + a) = g(x)` identically. -/
def shiftCoset {R : Type} [CommRing R] {n : Nat} (f g : MvPolynomial (Fin n) R) :
    Set (Fin n → R) :=
  {a | shiftHom a f = g}

/-- `shiftKernel f` coincides with `shiftCoset f f`. -/
theorem shiftKernel_eq_shiftCoset_self {R : Type} [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) :
    shiftKernel f = shiftCoset f f :=
  rfl

/-- Zero shift always stabilizes `f`. -/
theorem zero_mem_shiftKernel {R : Type} [CommRing R] {n : Nat} (f : MvPolynomial (Fin n) R) :
    (0 : Fin n → R) ∈ shiftKernel f :=
  shiftHom_zero f

/-- Bidirectional shift-equivalence equivalence: `f(x + a) = g(x)` iff `g(x - a) = f(x)`. -/
theorem mem_shiftCoset_iff_neg {R : Type} [CommRing R] {n : Nat}
    (f g : MvPolynomial (Fin n) R) (a : Fin n → R) :
    a ∈ shiftCoset f g ↔ -a ∈ shiftCoset g f := by
  change shiftHom a f = g ↔ shiftHom (-a) g = f
  constructor
  · intro h
    calc shiftHom (-a) g = shiftHom (-a) (shiftHom a f) := by rw [h]
      _ = f := shiftHom_neg_comp a f
  · intro h
    calc shiftHom a f = shiftHom a (shiftHom (-a) g) := by rw [h]
      _ = shiftHom (a + -a) g := shiftHom_comp_add a (-a) g
      _ = g := by rw [add_neg_cancel, shiftHom_zero]

/-- Under `CharZero F ∨ D < ringChar F`, any nonzero natural number `m ≤ D` casts to a nonzero
element of `F`. -/
theorem natCast_ne_zero_of_charGuard {F : Type} [Field F] {D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) {m : Nat} (hm_pos : 0 < m) (hm_le : m ≤ D) :
    (m : F) ≠ 0 := by
  rcases hchar with _ | hlt
  · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  · intro h0
    have hdvd : ringChar F ∣ m := (ringChar.spec F m).mp h0
    exact Nat.not_le.mpr (lt_of_le_of_lt hm_le hlt) (Nat.le_of_dvd hm_pos hdvd)

/-- Under `CharZero F ∨ D < ringChar F`, the map `k ↦ (k : F)` is injective on `{0, …, D}`. -/
theorem natCast_inj_of_charGuard {F : Type} [Field F] {D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) {a b : Nat} (ha : a ≤ D) (hb : b ≤ D)
    (heq : (a : F) = (b : F)) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hdiff : ((b - a : Nat) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hlt), heq, sub_self]
    exact natCast_ne_zero_of_charGuard hchar (Nat.sub_pos_of_lt hlt) (by omega) hdiff
  · rfl
  · exfalso
    have hdiff : ((a - b : Nat) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hgt), heq, sub_self]
    exact natCast_ne_zero_of_charGuard hchar (Nat.sub_pos_of_lt hgt) (by omega) hdiff

/-- Under `CharZero F ∨ D < ringChar F`, `k!` is nonzero in `F` for every `k ≤ D`. -/
theorem factorial_ne_zero_of_charGuard {F : Type} [Field F] {D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) {k : Nat} (hk : k ≤ D) :
    ((k.factorial : Nat) : F) ≠ 0 := by
  rcases hchar with _ | hlt
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  · rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
    · intro h0
      have hdvd : ringChar F ∣ k.factorial := (ringChar.spec F k.factorial).mp h0
      have hnot : ∀ m : Nat, m < ringChar F → ¬ ringChar F ∣ m.factorial := by
        intro m
        induction m with
        | zero =>
          intro _
          simpa [Nat.factorial_zero] using hp.not_dvd_one
        | succ m ih =>
          intro hm hdv
          rw [Nat.factorial_succ] at hdv
          rcases hp.dvd_mul.mp hdv with h1 | h2
          · exact Nat.not_le.mpr hm (Nat.le_of_dvd (Nat.succ_pos m) h1)
          · exact ih (Nat.lt_of_succ_lt hm) h2
      exact hnot k (lt_of_le_of_lt hk hlt) hdvd
    · rw [hz] at hlt; exact absurd hlt (Nat.not_lt_zero D)

end ShiftAndCharacteristic

/-! ## Section 2: Directional Derivatives & Domino Effect (`Def 3.1`, `Obs 3.3–3.4`) -/

section DirectionalDerivatives

/-- First-order formal directional derivative `∑ t, a_t * ∂f/∂x_t` (`Definition 3.1`, Eq. (3)). -/
noncomputable def dirDeriv1 {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ t : Fin n, MvPolynomial.C (a t) * MvPolynomial.pderiv t f

/-- Iterated formal partial derivative `∂^r f / (∂x_{e_0} … ∂x_{e_{r-1}})`. -/
noncomputable def iterPDerivSeq {R : Type} [CommRing R] {n : Nat} :
    ∀ {r : Nat}, (Fin r → Fin n) → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | 0, _, f => f
  | _ + 1, e, f => MvPolynomial.pderiv (e 0) (iterPDerivSeq (Fin.tail e) f)

/-- Higher-order formal directional derivative `f^{(r)}(a, x)` (`Definition 3.1`, Eq. (4)). -/
noncomputable def dirDeriv {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (r : Nat) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ e : Fin r → Fin n, MvPolynomial.C (∏ k : Fin r, a (e k)) * iterPDerivSeq e f

/-- Homogeneous-component directional derivative `f_l^{(r)}(a, x)` (`Definition 3.1`, Eq. (5)). -/
noncomputable def dirDerivHomog {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (r l : Nat) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  dirDeriv a r (MvPolynomial.homogeneousComponent l f)

/-- Recursive directional derivative `(dirDeriv1 a)^[r] f` (`Observation 3.3`, Eq. (6)). -/
noncomputable def dirDerivRec {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) : Nat → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | 0, f => f
  | r + 1, f => dirDeriv1 a (dirDerivRec a r f)

/-- Zero-order directional derivative is the identity. -/
@[simp] theorem dirDeriv_zero {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    dirDeriv a 0 f = f := by
  unfold dirDeriv
  simp [iterPDerivSeq]

/-- First-order directional derivative equals `dirDeriv1`. -/
@[simp] theorem dirDeriv_one {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    dirDeriv a 1 f = dirDeriv1 a f := by
  unfold dirDeriv dirDeriv1
  let eqv : Fin n ≃ (Fin 1 → Fin n) :=
    { toFun := fun t _ => t
      invFun := fun e => e 0
      left_inv := fun _ => rfl
      right_inv := fun e => funext fun k => by rw [Fin.eq_zero k] }
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [eqv, iterPDerivSeq]

/-- First directional derivative `dirDeriv1 a` of a constant polynomial is `0`. -/
@[simp] theorem dirDeriv1_C {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (c : R) :
    dirDeriv1 a (MvPolynomial.C c) = 0 := by
  simp [dirDeriv1]

/-- First directional derivative `dirDeriv1 a (X i)` equals `C (a i)`. -/
@[simp] theorem dirDeriv1_X {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (i : Fin n) :
    dirDeriv1 a (MvPolynomial.X i) = MvPolynomial.C (a i) := by
  unfold dirDeriv1
  simp only [MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht
    simp [ht]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- First directional derivative `dirDeriv1 a` of `0` is `0`. -/
@[simp] theorem dirDeriv1_zero_poly {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) :
    dirDeriv1 a (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [dirDeriv1]

/-- Additivity of `dirDeriv1 a` in the polynomial argument. -/
@[simp] theorem dirDeriv1_add {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f g : MvPolynomial (Fin n) R) :
    dirDeriv1 a (f + g) = dirDeriv1 a f + dirDeriv1 a g := by
  unfold dirDeriv1
  simp_rw [map_add, mul_add, Finset.sum_add_distrib]

/-- Subtraction compatibility of `dirDeriv1 a`. -/
@[simp] theorem dirDeriv1_sub {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f g : MvPolynomial (Fin n) R) :
    dirDeriv1 a (f - g) = dirDeriv1 a f - dirDeriv1 a g := by
  unfold dirDeriv1
  simp_rw [map_sub, mul_sub, Finset.sum_sub_distrib]

/-- Negation compatibility of `dirDeriv1 a`. -/
@[simp] theorem dirDeriv1_neg {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 a (-f) = -dirDeriv1 a f := by
  unfold dirDeriv1
  simp_rw [map_neg, mul_neg, Finset.sum_neg_distrib]

/-- Leibniz product rule for `dirDeriv1 a`. -/
theorem dirDeriv1_mul {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f g : MvPolynomial (Fin n) R) :
    dirDeriv1 a (f * g) = dirDeriv1 a f * g + f * dirDeriv1 a g := by
  unfold dirDeriv1
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

/-- Scalar multiplication compatibility of `dirDeriv1 a`. -/
@[simp] theorem dirDeriv1_smul {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (c : R) (f : MvPolynomial (Fin n) R) :
    dirDeriv1 a (c • f) = c • dirDeriv1 a f := by
  rw [MvPolynomial.smul_eq_C_mul, dirDeriv1_mul, dirDeriv1_C, zero_mul, zero_add,
    MvPolynomial.smul_eq_C_mul]

/-- First directional derivative along the zero direction `0` vanishes identically. -/
@[simp] theorem dirDeriv1_zero_dir {R : Type} [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 (0 : Fin n → R) f = 0 := by
  simp [dirDeriv1]

/-- Linearity of `dirDeriv1` in the direction vector: addition. -/
theorem dirDeriv1_add_dir {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 (a + b) f = dirDeriv1 a f + dirDeriv1 b f := by
  unfold dirDeriv1
  simp_rw [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Linearity of `dirDeriv1` in the direction vector: subtraction. -/
theorem dirDeriv1_sub_dir {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 (a - b) f = dirDeriv1 a f - dirDeriv1 b f := by
  unfold dirDeriv1
  simp_rw [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `dirDeriv1` in the direction vector: scalar multiplication. -/
theorem dirDeriv1_smul_dir {R : Type} [CommRing R] {n : Nat} (c : R) (a : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 (c • a) f = c • dirDeriv1 a f := by
  unfold dirDeriv1
  simp_rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, MvPolynomial.smul_eq_C_mul,
    Finset.mul_sum]

/-- Expansion of `dirDeriv1 a f` in coordinate partial derivatives `∂f/∂x_t`. -/
theorem dirDeriv1_eq_sum_single {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 a f = ∑ t : Fin n, a t • dirDeriv1 (Pi.single (M := fun _ => R) t 1) f := by
  unfold dirDeriv1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hs : ∑ u : Fin n,
      MvPolynomial.C (Pi.single (M := fun _ => R) t 1 u) * MvPolynomial.pderiv u f =
      MvPolynomial.pderiv t f := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ t) h
  rw [hs, MvPolynomial.smul_eq_C_mul]

private theorem pderiv_swap_local {R : Type} [CommRing R] {n : Nat} (i j : Fin n)
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, map_add, smul_eq_mul, hp]
      have hp0 : ∀ u : Fin n, MvPolynomial.pderiv u (0 : MvPolynomial (Fin n) R) = 0 :=
        fun u => by simp
      have hp1 : ∀ u : Fin n, MvPolynomial.pderiv u (1 : MvPolynomial (Fin n) R) = 0 :=
        fun u => by rw [← MvPolynomial.C_1, MvPolynomial.pderiv_C]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; simp [hkj, hp1]
      · subst hki; simp [hkj, hp1]; ring
      · subst hkj; simp [hki, hp0, hp1]; ring
      · simp [hki, hkj, hp0]

/-- Partial derivative commutes with `dirDeriv1 a`. -/
theorem pderiv_dirDeriv1 {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (j : Fin n)
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv j (dirDeriv1 a f) = dirDeriv1 a (MvPolynomial.pderiv j f) := by
  unfold dirDeriv1
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Derivation.leibniz, pderiv_swap_local j t f]

/-- First-order directional derivatives commute for arbitrary directions `a, b`. -/
theorem dirDeriv1_comm {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 a (dirDeriv1 b f) = dirDeriv1 b (dirDeriv1 a f) := by
  conv_lhs => rw [dirDeriv1]
  conv_rhs => rw [dirDeriv1]
  simp only [pderiv_dirDeriv1]
  simp only [dirDeriv1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [pderiv_swap_local s t f]
  ring

private theorem dirDeriv_succ {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (r : Nat)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv a (r + 1) f = dirDeriv1 a (dirDeriv a r f) := by
  unfold dirDeriv
  let consFn : Fin n → (Fin r → Fin n) → (Fin (r + 1) → Fin n) :=
    fun j e k => Fin.cases j e k
  let eqv : Fin n × (Fin r → Fin n) ≃ (Fin (r + 1) → Fin n) :=
    { toFun := fun p => consFn p.1 p.2
      invFun := fun e => (e 0, Fin.tail e)
      left_inv := fun p => by ext <;> rfl
      right_inv := fun e => by
        ext k
        refine Fin.cases rfl (fun i => rfl) k }
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  unfold dirDeriv1
  simp_rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => ?_
  dsimp only [eqv, Equiv.coe_fn_mk]
  have hprod : (∏ k : Fin (r + 1), a (consFn j e k)) = a j * ∏ k : Fin r, a (e k) := by
    rw [Fin.prod_univ_succ]
    rfl
  have hiter : iterPDerivSeq (consFn j e) f = MvPolynomial.pderiv j (iterPDerivSeq e f) := by
    dsimp only [iterPDerivSeq]
    have h0 : consFn j e 0 = j := rfl
    have htail : Fin.tail (consFn j e) = e := by ext k; rfl
    rw [h0, htail]
  rw [hprod, hiter, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero, map_mul]
  ring

/-- **Recursive Structure of Higher Directional Derivatives (`Observation 3.3`, Eq. (6)):**
`dirDeriv a r f` coincides with `r`-fold iteration `dirDerivRec a r f`. -/
theorem dirDeriv_eq_dirDerivRec {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) :
    ∀ (r : Nat) (f : MvPolynomial (Fin n) R), dirDeriv a r f = dirDerivRec a r f
  | 0, f => by simp [dirDerivRec]
  | r + 1, f => by rw [dirDeriv_succ, dirDerivRec, dirDeriv_eq_dirDerivRec a r f]

/-- `dirDeriv a r` is additive in `f`. -/
theorem dirDeriv_add {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (r : Nat)
    (f g : MvPolynomial (Fin n) R) :
    dirDeriv a r (f + g) = dirDeriv a r f + dirDeriv a r g := by
  rw [dirDeriv_eq_dirDerivRec, dirDeriv_eq_dirDerivRec, dirDeriv_eq_dirDerivRec]
  induction r generalizing f g with
  | zero => rfl
  | succ r ih => simp [dirDerivRec, ih]

/-- `dirDeriv a r` respects scalar multiplication in `f`. -/
theorem dirDeriv_smul {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (r : Nat)
    (c : R) (f : MvPolynomial (Fin n) R) :
    dirDeriv a r (c • f) = c • dirDeriv a r f := by
  rw [dirDeriv_eq_dirDerivRec, dirDeriv_eq_dirDerivRec]
  induction r with
  | zero => rfl
  | succ r ih => simp [dirDerivRec, ih]

/-- `dirDeriv a r` maps `0` to `0`. -/
@[simp] theorem dirDeriv_zero_poly {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (r : Nat) :
    dirDeriv a r (0 : MvPolynomial (Fin n) R) = 0 := by
  rw [dirDeriv_eq_dirDerivRec]
  induction r with
  | zero => rfl
  | succ r ih => simp [dirDerivRec, ih]

/-- `dirDeriv a r` is zero when `a = 0` and `r ≥ 1`. -/
theorem dirDeriv_zero_dir {R : Type} [CommRing R] {n : Nat} (r : Nat) (hr : 1 ≤ r)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv (0 : Fin n → R) r f = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [dirDeriv_succ, dirDeriv1_zero_dir]

private theorem dirDerivRec_comm_one {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R) :
    ∀ (r : Nat) (f : MvPolynomial (Fin n) R),
      dirDeriv1 a (dirDerivRec b r f) = dirDerivRec b r (dirDeriv1 a f)
  | 0, f => rfl
  | r + 1, f => by
      simp only [dirDerivRec]
      rw [dirDeriv1_comm a b, dirDerivRec_comm_one a b r f]

/-- **Domino Effect (`Observation 3.4`):**
If two directions `a` and `b` agree on the first-order directional derivative of `f`, then they
agree on all higher-order directional derivatives `dirDeriv a r f = dirDeriv b r f` (`r ≥ 1`). -/
theorem dirDeriv_domino {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) (h1 : dirDeriv a 1 f = dirDeriv b 1 f) :
    ∀ r : Nat, 1 ≤ r → dirDeriv a r f = dirDeriv b r f := by
  rw [dirDeriv_one, dirDeriv_one] at h1
  intro r hr
  rw [dirDeriv_eq_dirDerivRec, dirDeriv_eq_dirDerivRec]
  have hmain : ∀ m : Nat, dirDerivRec a (m + 1) f = dirDerivRec b (m + 1) f := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih =>
        change dirDeriv1 a (dirDerivRec a (m + 1) f) = dirDeriv1 b (dirDerivRec b (m + 1) f)
        rw [ih, dirDerivRec_comm_one a b (m + 1) f, h1, ← dirDerivRec_comm_one b b (m + 1) f]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact hmain m

private theorem pderiv_isHomogeneous_local {R : Type} [CommRing R] {n : Nat} (t : Fin n) {d : Nat}
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) :
    (MvPolynomial.pderiv t f).IsHomogeneous (d - 1) := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hne : f.coeff (s + Finsupp.single t 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    exact hs rfl
  have hdeg := hf hne
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hdeg ⊢
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hdeg
  omega

private theorem isHomogeneous_zero_eq_C {R : Type} [CommRing R] {n : Nat}
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have hzero : f.coeff μ = 0 := by
      by_contra hne
      have hdeg := hf hne
      have hsum : ∑ j : Fin n, μ j = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
      apply hμ
      ext i
      have hle : μ i ≤ ∑ j : Fin n, μ j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [hzero, MvPolynomial.coeff_C]
    simp [Ne.symm hμ]

/-- Directional derivative `dirDeriv a r f` of a homogeneous polynomial of degree `d` is
homogeneous of degree `d - r` (and vanishes whenever `d < r`). -/
theorem dirDeriv_isHomogeneous {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) :
    ∀ (r d : Nat) {f : MvPolynomial (Fin n) R}, f.IsHomogeneous d →
      (dirDeriv a r f).IsHomogeneous (d - r) ∧ (d < r → dirDeriv a r f = 0)
  | 0, d, f, hf => by
      constructor
      · simpa [dirDeriv_zero] using hf
      · intro h; exact absurd h (Nat.not_lt_zero d)
  | r + 1, d, f, hf => by
      have ih := dirDeriv_isHomogeneous a r d hf
      rw [dirDeriv_succ]
      have hhom1 : (dirDeriv1 a (dirDeriv a r f)).IsHomogeneous ((d - r) - 1) := by
        unfold dirDeriv1
        refine MvPolynomial.IsHomogeneous.sum Finset.univ _ ((d - r) - 1) fun t _ => ?_
        exact MvPolynomial.IsHomogeneous.C_mul (pderiv_isHomogeneous_local t ih.1) (a t)
      have hsub : (d - r) - 1 = d - (r + 1) := by omega
      rw [hsub] at hhom1
      refine ⟨hhom1, fun hlt => ?_⟩
      by_cases hlt' : d < r
      · rw [ih.2 hlt', dirDeriv1_zero_poly]
      · have heq : d - r = 0 := by omega
        have hhom0 : (dirDeriv a r f).IsHomogeneous 0 := heq ▸ ih.1
        rw [isHomogeneous_zero_eq_C hhom0, dirDeriv1_C]

/-- Shifting commutes with `dirDeriv1 a`. -/
theorem dirDeriv1_shiftHom {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv1 a (shiftHom b f) = shiftHom b (dirDeriv1 a f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [map_mul, dirDeriv1_mul, dirDeriv1_mul, map_add, map_mul, map_mul, hp,
        shiftHom_X, dirDeriv1_add, dirDeriv1_X, dirDeriv1_C, add_zero, shiftHom_C]

/-- Shifting commutes with higher-order `dirDeriv a r`. -/
theorem dirDeriv_shiftHom {R : Type} [CommRing R] {n : Nat} (a b : Fin n → R) (r : Nat)
    (f : MvPolynomial (Fin n) R) :
    dirDeriv a r (shiftHom b f) = shiftHom b (dirDeriv a r f) := by
  rw [dirDeriv_eq_dirDerivRec, dirDeriv_eq_dirDerivRec]
  induction r with
  | zero => rfl
  | succ r ih => simp only [dirDerivRec, ih, dirDeriv1_shiftHom]

end DirectionalDerivatives

/-! ## Section 3: Univariate Taylor Polynomial & Taylor Expansion (`Lem 3.5`, `Obs 3.2`, `Obs 3.6`) -/

section TaylorExpansion

private theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne_local
    {R : Type} [CommRing R] {n d k : Nat} {f : MvPolynomial (Fin n) R}
    (hf : f.IsHomogeneous d) (hne : d ≠ k) :
    MvPolynomial.homogeneousComponent k f = 0 := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hk
  · by_contra hnz
    have hd : μ.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf hnz
    exact hne (by omega)
  · rfl

/-- Univariate Taylor lift `P(T) := f(x + T • a) ∈ (MvPolynomial (Fin n) R)[T]`. -/
noncomputable def taylorPoly {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) :
    MvPolynomial (Fin n) R →+* Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (a i)) * Polynomial.X)

/-- Taylor ring homomorphism `taylorPoly a` fixes constants `C c`. -/
@[simp] theorem taylorPoly_C {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (c : R) :
    taylorPoly a (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [taylorPoly]

/-- Taylor ring homomorphism `taylorPoly a` maps `X i` to `X i + a i * T`. -/
@[simp] theorem taylorPoly_X {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) (i : Fin n) :
    taylorPoly a (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (a i)) * Polynomial.X := by
  simp [taylorPoly]

/-- Evaluating `taylorPoly a f` at `0` recovers `f`. -/
@[simp] theorem taylorPoly_eval_zero {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    (taylorPoly a f).eval 0 = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluating `taylorPoly a f` at `1` recovers `shiftHom a f`. -/
@[simp] theorem taylorPoly_eval_one {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    (taylorPoly a f).eval 1 = shiftHom a f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluating `taylorPoly a f` at scalar `C t` recovers `shiftHom (t • a) f`. -/
@[simp] theorem taylorPoly_eval_C {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (t : R) (f : MvPolynomial (Fin n) R) :
    (taylorPoly a f).eval (MvPolynomial.C t) = shiftHom (t • a) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul, hp, taylorPoly_X, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, shiftHom_X, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (MvPolynomial.C (a i)) (MvPolynomial.C t)]

/-- `Polynomial.natDegree` of `taylorPoly a f` is bounded by `f.totalDegree`. -/
theorem taylorPoly_natDegree_le {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    (taylorPoly a f).natDegree ≤ f.totalDegree := by
  have hf : f = ∑ μ ∈ f.support, MvPolynomial.C (f.coeff μ) *
      ∏ j : Fin n, MvPolynomial.X j ^ μ j := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]
  conv_lhs => rw [hf, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun μ hμ => ?_)
  dsimp only [Function.comp_apply]
  rw [map_mul, taylorPoly_C, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod : (∏ j : Fin n, taylorPoly a (MvPolynomial.X j ^ μ j)).natDegree ≤ ∑ j : Fin n, μ j := by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_pow, taylorPoly_X]
    refine Polynomial.natDegree_pow_le.trans ?_
    have hlin : (Polynomial.C (MvPolynomial.X j) +
        Polynomial.C (MvPolynomial.C (a j)) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact (Nat.mul_le_mul_left (μ j) hlin).trans (by simp)
  have hsum_eq : (∑ j : Fin n, μ j) = μ.sum fun _ k => k := by
    rw [Finsupp.sum, ← Finset.sum_subset (Finset.subset_univ μ.support)]
    intro j _ hj
    exact Finsupp.notMem_support_iff.mp hj
  exact hprod.trans (hsum_eq ▸ MvPolynomial.le_totalDegree hμ)

/-- Formal univariate derivative commutes with `taylorPoly a` via `dirDeriv1 a`. -/
theorem taylorPoly_derivative {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (f : MvPolynomial (Fin n) R) :
    (taylorPoly a f).derivative = taylorPoly a (dirDeriv1 a f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, hp, taylorPoly_X, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
        mul_one, dirDeriv1_mul, dirDeriv1_X, map_add, map_mul, map_mul, taylorPoly_X, taylorPoly_C]

/-- `r`-fold formal derivative of `taylorPoly a f` equals `taylorPoly a (dirDeriv a r f)`. -/
theorem taylorPoly_iterate_derivative {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) :
    ∀ (r : Nat) (f : MvPolynomial (Fin n) R),
      Polynomial.derivative^[r] (taylorPoly a f) = taylorPoly a (dirDeriv a r f)
  | 0, f => by simp
  | r + 1, f => by
      rw [Function.iterate_succ_apply', taylorPoly_iterate_derivative a r f,
        taylorPoly_derivative, dirDeriv_eq_dirDerivRec]
      have heq : dirDeriv1 a (dirDerivRec a r f) = dirDerivRec a (r + 1) f := rfl
      rw [heq, ← dirDeriv_eq_dirDerivRec]

private theorem iterate_derivative_eval_zero {A : Type} [CommRing A] :
    ∀ (r : Nat) (p : Polynomial A),
      (Polynomial.derivative^[r] p).eval 0 = (r.factorial : A) * p.coeff r
  | 0, p => by simp [Polynomial.coeff_zero_eq_eval_zero]
  | r + 1, p => by
      rw [Function.iterate_succ_apply, iterate_derivative_eval_zero r p.derivative,
        Polynomial.coeff_derivative, Nat.factorial_succ]
      push_cast
      ring

/-- Coefficient identity for `taylorPoly`: `r! • (taylorPoly a f).coeff r = dirDeriv a r f`. -/
theorem factorial_smul_coeff_taylorPoly {R : Type} [CommRing R] {n : Nat}
    (a : Fin n → R) (r : Nat) (f : MvPolynomial (Fin n) R) :
    (r.factorial : R) • (taylorPoly a f).coeff r = dirDeriv a r f := by
  have h1 := congrArg (fun p : Polynomial (MvPolynomial (Fin n) R) => p.eval 0)
    (taylorPoly_iterate_derivative a r f)
  rw [iterate_derivative_eval_zero, taylorPoly_eval_zero] at h1
  simpa [MvPolynomial.smul_eq_C_mul, eq_natCast] using h1

/-- **Polynomial Taylor Expansion Formula (`shiftHom a f`):**
Over any field `F` with `CharZero F ∨ D < ringChar F` and any `f` with `f.totalDegree ≤ D`,
`shiftHom a f = ∑ r ∈ Finset.range (D + 1), (r! : F)⁻¹ • dirDeriv a r f`. -/
theorem shiftHom_eq_sum_dirDeriv {F : Type} [Field F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) (a : Fin n → F)
    {f : MvPolynomial (Fin n) F} (hdeg : f.totalDegree ≤ D) :
    shiftHom a f =
      ∑ r ∈ Finset.range (D + 1), ((r.factorial : F)⁻¹) • dirDeriv a r f := by
  let P := taylorPoly a f
  have hP_deg : P.natDegree ≤ D := (taylorPoly_natDegree_le a f).trans hdeg
  have hP_sum : P = ∑ r ∈ Finset.range (D + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
    conv_lhs => rw [Polynomial.as_sum_range' P (D + 1) (Nat.lt_succ_of_le hP_deg)]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Polynomial.C_mul_X_pow_eq_monomial.symm
  have hev : P.eval 1 = ∑ r ∈ Finset.range (D + 1), P.coeff r := by
    conv_lhs => rw [hP_sum]
    simp [Polynomial.eval_finsetSum]
  rw [taylorPoly_eval_one] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrD : r ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfac : ((r.factorial : Nat) : F) ≠ 0 := factorial_ne_zero_of_charGuard hchar hrD
  have hcoeff := factorial_smul_coeff_taylorPoly a r f
  calc P.coeff r
      = ((r.factorial : F)⁻¹ * (r.factorial : F)) • P.coeff r := by
          rw [inv_mul_cancel₀ hfac, one_smul]
    _ = ((r.factorial : F)⁻¹) • ((r.factorial : F) • P.coeff r) := by
          rw [smul_smul]
    _ = ((r.factorial : F)⁻¹) • dirDeriv a r f := by
          rw [hcoeff]

/-- **Taylor Expansion Lemma (`Lemma 3.5`, Eq. (7)):**
For any `f : MvPolynomial (Fin n) F` with `f.totalDegree ≤ D`, `CharZero F ∨ D < ringChar F`,
and `i ≤ D`, `H^i(f(x + a)) = ∑ j ∈ Icc i D, (1 / (j - i)!) • f_j^{(j - i)}(a, x)`. -/
theorem taylor_expansion_homogeneousComponent {F : Type} [Field F] {n D : Nat}
    (hchar : CharZero F ∨ D < ringChar F) (a : Fin n → F)
    {f : MvPolynomial (Fin n) F} (hdeg : f.totalDegree ≤ D) {i : Nat} (_hi : i ≤ D) :
    MvPolynomial.homogeneousComponent i (shiftHom a f) =
      ∑ j ∈ Finset.Icc i D, ((Nat.factorial (j - i) : F)⁻¹) • dirDerivHomog a (j - i) j f := by
  have hf_sum : f = ∑ j ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent j f := by
    have hs := MvPolynomial.sum_homogeneousComponent f
    have hsub : Finset.range (f.totalDegree + 1) ⊆ Finset.range (D + 1) :=
      fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx)
        (Nat.succ_le_succ hdeg))
    conv_lhs => rw [← hs]
    refine Finset.sum_subset hsub fun j _ hnj => ?_
    have hlt : f.totalDegree < j := by
      by_contra hc
      exact hnj (Finset.mem_range.mpr (by omega))
    exact MvPolynomial.homogeneousComponent_eq_zero j f hlt
  have hcomp_deg : ∀ j ∈ Finset.range (D + 1),
      (MvPolynomial.homogeneousComponent j f).totalDegree ≤ j := fun j _ =>
    (MvPolynomial.homogeneousComponent_isHomogeneous j f).totalDegree_le
  conv_lhs =>
    rw [hf_sum, map_sum, map_sum]
  have hinner : ∀ j ∈ Finset.range (D + 1),
      MvPolynomial.homogeneousComponent i
        (shiftHom a (MvPolynomial.homogeneousComponent j f)) =
      if i ≤ j then ((Nat.factorial (j - i) : F)⁻¹) • dirDerivHomog a (j - i) j f else 0 := by
    intro j hj
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchar_j : CharZero F ∨ j < ringChar F := hchar.imp id (fun h => lt_of_le_of_lt hjD h)
    rw [shiftHom_eq_sum_dirDeriv hchar_j a (hcomp_deg j hj), map_sum]
    simp only [LinearMap.map_smul]
    have hterm : ∀ r ∈ Finset.range (j + 1),
        ((r.factorial : F)⁻¹) • MvPolynomial.homogeneousComponent i
          (dirDeriv a r (MvPolynomial.homogeneousComponent j f)) =
        if i ≤ j ∧ r = j - i then
          ((Nat.factorial (j - i) : F)⁻¹) • dirDerivHomog a (j - i) j f
        else 0 := by
      intro r hr
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hhom := (dirDeriv_isHomogeneous a r j
        (MvPolynomial.homogeneousComponent_isHomogeneous j f)).1
      by_cases hcond : i ≤ j ∧ r = j - i
      · rcases hcond with ⟨hij, rfl⟩
        simp only [hij, and_self, ↓reduceIte]
        have hsub : j - (j - i) = i := by omega
        rw [hsub] at hhom
        rw [MvPolynomial.homogeneousComponent_eq_self hhom]
        rfl
      · simp only [hcond, ↓reduceIte]
        have hne : j - r ≠ i := by omega
        rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne_local hhom hne, smul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hij : i ≤ j
    · simp only [hij, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (j - i)]
      · simp
      · intro r _ hrne; simp [hrne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hij, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner]
  have hIcc : Finset.Icc i D = (Finset.range (D + 1)).filter (fun j => i ≤ j) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [hIcc, Finset.sum_filter]

private theorem monomProd_shift_homog {R : Type} [CommRing R] {n : Nat} (a : Fin n → R) :
    ∀ vs : List (Fin n),
      let P : MvPolynomial (Fin n) R := (vs.map MvPolynomial.X).prod
      P.IsHomogeneous vs.length ∧
      MvPolynomial.homogeneousComponent vs.length (shiftHom a P) = P ∧
      (∀ r : Nat, vs.length < r → MvPolynomial.homogeneousComponent r (shiftHom a P) = 0) ∧
      (1 ≤ vs.length →
        MvPolynomial.homogeneousComponent (vs.length - 1) (shiftHom a P) = dirDeriv1 a P)
  | [] => by
      refine ⟨?_, ?_, ?_, fun h => by rw [List.length_nil] at h; omega⟩
      · rw [List.length_nil]; exact MvPolynomial.isHomogeneous_one _ _
      · simp only [List.length_nil, List.map_nil, List.prod_nil, map_one]
        exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ _)
      · intro r hr
        rw [List.length_nil] at hr
        simp only [List.map_nil, List.prod_nil, map_one]
        exact homogeneousComponent_eq_zero_of_isHomogeneous_ne_local
          (MvPolynomial.isHomogeneous_one _ _) (by omega)
  | v :: vs => by
      have ih := monomProd_shift_homog a vs
      set Q : MvPolynomial (Fin n) R := (vs.map MvPolynomial.X).prod
      set L : MvPolynomial (Fin n) R := MvPolynomial.X v + MvPolynomial.C (a v)
      have hL0 : MvPolynomial.homogeneousComponent 0 L = MvPolynomial.C (a v) := by
        simp only [L, map_add]
        rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne_local
            (MvPolynomial.isHomogeneous_X R v) (by omega),
          MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C _ _), zero_add]
      have hL1 : MvPolynomial.homogeneousComponent 1 L = MvPolynomial.X v := by
        simp only [L, map_add]
        rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X R v),
          homogeneousComponent_eq_zero_of_isHomogeneous_ne_local
            (MvPolynomial.isHomogeneous_C _ _) (by omega), add_zero]
      have hL_ge2 : ∀ j : Nat, 2 ≤ j → MvPolynomial.homogeneousComponent j L = 0 := by
        intro j hj
        simp only [L, map_add]
        rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne_local
            (MvPolynomial.isHomogeneous_X R v) (by omega),
          homogeneousComponent_eq_zero_of_isHomogeneous_ne_local
            (MvPolynomial.isHomogeneous_C _ _) (by omega), add_zero]
      have hP_hom : (MvPolynomial.X v * Q).IsHomogeneous (vs.length + 1) := by
        simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X R v).mul ih.1
      have hP_top : MvPolynomial.homogeneousComponent (vs.length + 1)
          (shiftHom a (MvPolynomial.X v * Q)) = MvPolynomial.X v * Q := by
        rw [map_mul, shiftHom_X, homogeneousComponent_mul]
        rw [Finset.sum_eq_single 1]
        · rw [hL1, Nat.add_sub_cancel, ih.2.1]
        · intro j hj hne
          have hj_le : j ≤ vs.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          cases j with
          | zero =>
              rw [Nat.sub_zero, ih.2.2.1 (vs.length + 1) (by omega), mul_zero]
          | succ j' =>
              have hj2 : 2 ≤ j' + 1 := by omega
              rw [hL_ge2 (j' + 1) hj2, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hP_gt : ∀ r : Nat, vs.length + 1 < r →
          MvPolynomial.homogeneousComponent r (shiftHom a (MvPolynomial.X v * Q)) = 0 := by
        intro r hr
        refine MvPolynomial.homogeneousComponent_eq_zero r _ (lt_of_le_of_lt ?_ hr)
        exact (totalDegree_shiftHom_le a _).trans hP_hom.totalDegree_le
      have hP_sub : MvPolynomial.homogeneousComponent vs.length
          (shiftHom a (MvPolynomial.X v * Q)) = dirDeriv1 a (MvPolynomial.X v * Q) := by
        rw [map_mul, shiftHom_X, homogeneousComponent_mul, dirDeriv1_mul, dirDeriv1_X]
        by_cases h0 : vs.length = 0
        · have hQ1 : Q = 1 := by
            cases vs with
            | nil => rfl
            | cons _ _ => simp at h0
          have hQ0 : MvPolynomial.homogeneousComponent 0 (shiftHom a Q) = Q := by
            simpa [h0] using ih.2.1
          have hd1 : dirDeriv1 a (1 : MvPolynomial (Fin n) R) = 0 := by
            rw [← MvPolynomial.C_1, dirDeriv1_C]
          rw [h0, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, hL0, hQ0, hQ1,
            hd1, mul_zero, add_zero]
        · have hrange : Finset.range (vs.length + 1) =
              insert 0 (insert 1 ((Finset.range (vs.length + 1)).filter fun j => 2 ≤ j)) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
          rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hrest : ∑ j ∈ (Finset.range (vs.length + 1)).filter (fun j => 2 ≤ j),
              MvPolynomial.homogeneousComponent j L *
                MvPolynomial.homogeneousComponent (vs.length - j) (shiftHom a Q) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [hL_ge2 j (Finset.mem_filter.mp hj).2, zero_mul]
          have ih_sub := ih.2.2.2 (by omega)
          rw [hrest, add_zero, hL0, hL1, Nat.sub_zero, ih.2.1, ih_sub]
      refine ⟨hP_hom, hP_top, hP_gt, fun _ => by simpa [List.length_cons] using hP_sub⟩

private theorem listRepOfFinsupp_spec {R : Type} [CommRing R] {n : Nat} (μ : Fin n →₀ Nat) :
    let vs : List (Fin n) := (List.finRange n).flatMap fun j => List.replicate (μ j) j
    vs.length = ∑ j : Fin n, μ j ∧
      (vs.map (MvPolynomial.X (R := R))).prod = ∏ j : Fin n, MvPolynomial.X j ^ μ j := by
  have hgen : ∀ (js : List (Fin n)),
      let vs := js.flatMap fun j => List.replicate (μ j) j
      vs.length = (js.map μ).sum ∧
        (vs.map (MvPolynomial.X (R := R))).prod = (js.map fun j => MvPolynomial.X j ^ μ j).prod := by
    intro js
    induction js with
    | nil => simp
    | cons j js ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.map_cons,
          List.sum_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          List.prod_cons, ih, and_self]
  have hg := hgen (List.finRange n)
  refine ⟨?_, ?_⟩
  · have h1 := hg.1
    simp only [Fin.sum_univ_def] at h1 ⊢
    exact h1
  · have h2 := hg.2
    simp only [Fin.prod_univ_def] at h2 ⊢
    exact h2

private theorem dirDeriv1_sum {R : Type} [CommRing R] {n : Nat} {ι : Type*}
    (s : Finset ι) (a : Fin n → R) (g : ι → MvPolynomial (Fin n) R) :
    dirDeriv1 a (∑ μ ∈ s, g μ) = ∑ μ ∈ s, dirDeriv1 a (g μ) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dirDeriv1_zero_poly]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, dirDeriv1_add, ih]

/-- **`Observation 3.2`:**
For any commutative ring `R` and homogeneous polynomial `h` of degree `k + 1` (arbitrary
characteristic!), `H^k(h(x + a)) = dirDeriv a 1 h`. -/
theorem observation_3_2 {R : Type} [CommRing R] {n : Nat} (a : Fin n → R)
    (k : Nat) {h : MvPolynomial (Fin n) R} (hh : h.IsHomogeneous (k + 1)) :
    MvPolynomial.homogeneousComponent k (shiftHom a h) = dirDeriv a 1 h := by
  have hcoeff_sum : h = ∑ μ ∈ h.support, MvPolynomial.C (h.coeff μ) *
      ∏ j : Fin n, MvPolynomial.X j ^ μ j := by
    conv_lhs => rw [MvPolynomial.as_sum h]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
  conv_lhs => rw [hcoeff_sum, map_sum, map_sum]
  conv_rhs => rw [hcoeff_sum, dirDeriv_one, dirDeriv1_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ_deg : ∑ j : Fin n, μ j = k + 1 := by
    have hm := hh (MvPolynomial.mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hm
    simpa using hm
  let vs : List (Fin n) := (List.finRange n).flatMap fun j => List.replicate (μ j) j
  have hvs := listRepOfFinsupp_spec (R := R) μ
  have hlen : vs.length = k + 1 := hvs.1.trans hμ_deg
  have hm := (monomProd_shift_homog (R := R) a vs).2.2.2 (by omega)
  rw [hlen, Nat.add_sub_cancel, hvs.2] at hm
  rw [map_mul, shiftHom_C, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, hm]
  conv_rhs => rw [← MvPolynomial.smul_eq_C_mul, dirDeriv1_smul]

/-- **`Observation 3.6`:**
For any field `F`, `k` with `CharZero F ∨ k < ringChar F`, and `r ≤ k`,
`f_k^{(r)}(a, x) = r! • H^{k - r}(H^k(f)(x + a))`. -/
theorem observation_3_6 {F : Type} [Field F] {n k r : Nat}
    (hchar : CharZero F ∨ k < ringChar F) (hr : r ≤ k) (a : Fin n → F)
    (f : MvPolynomial (Fin n) F) :
    dirDerivHomog a r k f =
      (r.factorial : F) • MvPolynomial.homogeneousComponent (k - r)
        (shiftHom a (MvPolynomial.homogeneousComponent k f)) := by
  let hk := MvPolynomial.homogeneousComponent k f
  have hkhom : hk.IsHomogeneous k := MvPolynomial.homogeneousComponent_isHomogeneous k f
  have hdeg : hk.totalDegree ≤ k := hkhom.totalDegree_le
  have hte := taylor_expansion_homogeneousComponent hchar a hdeg (Nat.sub_le k r)
  rw [hte, Finset.sum_eq_single k]
  · have hsub : k - (k - r) = r := by omega
    rw [hsub]
    unfold dirDerivHomog
    rw [MvPolynomial.homogeneousComponent_eq_self hkhom]
    have hfac : ((r.factorial : Nat) : F) ≠ 0 := factorial_ne_zero_of_charGuard hchar hr
    rw [smul_smul, mul_inv_cancel₀ hfac, one_smul]
  · intro j _ hjk
    simp only [dirDerivHomog]
    rw [homogeneousComponent_eq_zero_of_isHomogeneous_ne_local hkhom (Ne.symm hjk),
      dirDeriv_zero_poly, smul_zero]
  · intro hk_not
    exact absurd (Finset.mem_Icc.mpr ⟨Nat.sub_le k r, le_refl k⟩) hk_not

end TaylorExpansion

/-! ## Section 4: Stabilizer Subspace, Coset, & Characteristic Counterexamples -/

section KernelAndCoset

/-- **`Lemma 4.5` (`a ∈ S_f ↔ f^{(1)}(a, x) = 0`):**
Under `CharZero F ∨ f.totalDegree < ringChar F`, `a` stabilizes `f` (`shiftHom a f = f`) if and
only if the first-order directional derivative `dirDeriv a 1 f` vanishes identically. -/
theorem mem_shiftKernel_iff_dirDeriv1_eq_zero {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hchar : CharZero F ∨ f.totalDegree < ringChar F)
    (a : Fin n → F) :
    a ∈ shiftKernel f ↔ dirDeriv a 1 f = 0 := by
  classical
  let P := taylorPoly a f
  have hP_deg : P.natDegree ≤ f.totalDegree := taylorPoly_natDegree_le a f
  rw [dirDeriv_one]
  constructor
  · intro ha
    have hka : ∀ k : Nat, ((k : F) • a) ∈ shiftKernel f := by
      intro k
      induction k with
      | zero => simpa [zero_smul] using zero_mem_shiftKernel f
      | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul]
          change shiftHom ((k : F) • a + a) f = f
          rw [← shiftHom_comp_add, ha, ih]
    let Q : Polynomial (MvPolynomial (Fin n) F) := P - Polynomial.C f
    have hQ_roots : ∀ k : Nat, Q.eval (MvPolynomial.C (k : F)) = 0 := by
      intro k
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C]
      rw [taylorPoly_eval_C]
      change shiftHom ((k : F) • a) f - f = 0
      rw [hka k, sub_self]
    let S : Finset (MvPolynomial (Fin n) F) :=
      (Finset.range (f.totalDegree + 1)).image (fun k : Nat => MvPolynomial.C (k : F))
    have hS_card : S.card = f.totalDegree + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro u hu v hv heq
      have hu' : u ≤ f.totalDegree :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hu))
      have hv' : v ≤ f.totalDegree :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hv))
      exact natCast_inj_of_charGuard hchar hu' hv' (MvPolynomial.C_injective (Fin n) F heq)
    have hQ0 : Q = 0 := by
      by_contra hQnz
      have hQ_deg : Q.natDegree ≤ f.totalDegree :=
        (Polynomial.natDegree_sub_le P (Polynomial.C f)).trans
          (max_le hP_deg (by simp))
      have hsub : S ⊆ Q.roots.toFinset := by
        intro r hr
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQnz).mpr (hQ_roots k))
      have hcard := (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
      rw [hS_card] at hcard
      omega
    have hP_eq : P = Polynomial.C f := sub_eq_zero.mp hQ0
    have hd0 : P.derivative = 0 := by rw [hP_eq, Polynomial.derivative_C]
    rw [taylorPoly_derivative] at hd0
    have hev0 := congrArg (fun q : Polynomial (MvPolynomial (Fin n) F) => q.eval 0) hd0
    simpa [taylorPoly_eval_zero] using hev0
  · intro hd1
    have hd0 : P.derivative = 0 := by rw [taylorPoly_derivative, hd1, map_zero]
    have hcoeff0 : ∀ r ≥ 1, P.coeff r = 0 := by
      intro r hr
      by_cases hlt : f.totalDegree < r
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg hlt)
      · have hr_le : r ≤ f.totalDegree := by omega
        have hfac : ((r.factorial : Nat) : F) ≠ 0 := factorial_ne_zero_of_charGuard hchar hr_le
        have hiter : (Polynomial.derivative^[r] P).eval 0 = 0 := by
          obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
          rw [Function.iterate_succ_apply, hd0]
          simp
        rw [iterate_derivative_eval_zero] at hiter
        have hsm : ((r.factorial : Nat) : F) • P.coeff r = 0 := by
          simpa [MvPolynomial.smul_eq_C_mul] using hiter
        calc P.coeff r
            = ((r.factorial : F)⁻¹ * (r.factorial : F)) • P.coeff r := by
                rw [inv_mul_cancel₀ hfac, one_smul]
          _ = ((r.factorial : F)⁻¹) • ((r.factorial : F) • P.coeff r) := by rw [smul_smul]
          _ = 0 := by rw [hsm, smul_zero]
    have hP_const : P = Polynomial.C f := by
      ext r
      cases r with
      | zero =>
          have hz := taylorPoly_eval_zero a f
          rw [← Polynomial.coeff_zero_eq_eval_zero] at hz
          rw [hz, Polynomial.coeff_C_zero]
      | succ r' =>
          rw [hcoeff0 (r' + 1) (by omega), Polynomial.coeff_C_succ]
    have hev1 := congrArg (fun q : Polynomial (MvPolynomial (Fin n) F) => q.eval 1) hP_const
    change shiftHom a f = f
    simpa [P] using hev1

/-- **`Observation 4.2` (Stabilizer Subspace):**
Under `CharZero F ∨ f.totalDegree < ringChar F`, `shiftKernel f` forms an `F`-linear subspace
of `Fin n → F`. -/
noncomputable def shiftKernelSubmodule {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hchar : CharZero F ∨ f.totalDegree < ringChar F) :
    Submodule F (Fin n → F) where
  carrier := shiftKernel f
  zero_mem' := zero_mem_shiftKernel f
  add_mem' := fun {a b} ha hb => by
    change shiftHom (a + b) f = f
    change shiftHom a f = f at ha
    change shiftHom b f = f at hb
    rw [← shiftHom_comp_add, hb, ha]
  smul_mem' := fun c {a} ha => by
    rw [mem_shiftKernel_iff_dirDeriv1_eq_zero hchar] at ha ⊢
    rw [dirDeriv_one] at ha ⊢
    rw [dirDeriv1_smul_dir, ha, smul_zero]

/-- Membership in `shiftKernelSubmodule hchar` equals membership in `shiftKernel f`. -/
@[simp] theorem mem_shiftKernelSubmodule {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hchar : CharZero F ∨ f.totalDegree < ringChar F)
    (a : Fin n → F) :
    a ∈ shiftKernelSubmodule hchar ↔ a ∈ shiftKernel f :=
  Iff.rfl

/-- **`Corollary 4.6`:**
Under `CharZero F ∨ f.totalDegree < ringChar F`, every stabilizer shift `a ∈ shiftKernel f`
annihilates all higher-order directional derivatives `dirDeriv a r f` (`r ≥ 1`). -/
theorem mem_shiftKernel_dirDeriv_eq_zero {F : Type} [Field F] {n : Nat}
    {f : MvPolynomial (Fin n) F} (hchar : CharZero F ∨ f.totalDegree < ringChar F)
    {a : Fin n → F} (ha : a ∈ shiftKernel f) :
    ∀ r : Nat, 1 ≤ r → dirDeriv a r f = 0 := by
  have h1 : dirDeriv a 1 f = dirDeriv 0 1 f := by
    rw [(mem_shiftKernel_iff_dirDeriv1_eq_zero hchar a).mp ha, dirDeriv_one, dirDeriv1_zero_dir]
  intro r hr
  rw [dirDeriv_domino a 0 f h1 r hr, dirDeriv_zero_dir r hr f]

/-- **`Lemma 4.4` (Coset Structure of `S_{f,g}`):**
If `a ∈ shiftCoset f g`, then `shiftKernel f = shiftKernel g` and `shiftCoset f g` is the affine
coset `a + shiftKernel f`. -/
theorem shiftKernel_eq_of_mem_shiftCoset {R : Type} [CommRing R] {n : Nat}
    {f g : MvPolynomial (Fin n) R} {a : Fin n → R} (ha : a ∈ shiftCoset f g) :
    shiftKernel f = shiftKernel g ∧
      ∀ b : Fin n → R, b ∈ shiftCoset f g ↔ b - a ∈ shiftKernel f := by
  change shiftHom a f = g at ha
  constructor
  · ext b
    change shiftHom b f = f ↔ shiftHom b g = g
    constructor
    · intro hb
      calc shiftHom b g = shiftHom b (shiftHom a f) := by rw [ha]
        _ = shiftHom (b + a) f := shiftHom_comp_add b a f
        _ = shiftHom (a + b) f := by rw [add_comm]
        _ = shiftHom a (shiftHom b f) := (shiftHom_comp_add a b f).symm
        _ = shiftHom a f := by rw [hb]
        _ = g := ha
    · intro hb
      have hneg := (mem_shiftCoset_iff_neg f g a).mp ha
      change shiftHom (-a) g = f at hneg
      calc shiftHom b f = shiftHom b (shiftHom (-a) g) := by rw [hneg]
        _ = shiftHom (b + -a) g := shiftHom_comp_add b (-a) g
        _ = shiftHom (-a + b) g := by rw [add_comm]
        _ = shiftHom (-a) (shiftHom b g) := (shiftHom_comp_add (-a) b g).symm
        _ = shiftHom (-a) g := by rw [hb]
        _ = f := hneg
  · intro b
    change shiftHom b f = g ↔ shiftHom (b - a) f = f
    rw [sub_eq_add_neg, add_comm b (-a), ← shiftHom_comp_add]
    constructor
    · intro hb
      rw [hb]
      exact (mem_shiftCoset_iff_neg f g a).mp ha
    · intro hb
      calc shiftHom b f = shiftHom (a + (-a + b)) f := by congr 1; abel
        _ = shiftHom a (shiftHom (-a) (shiftHom b f)) := by
            rw [← shiftHom_comp_add, ← shiftHom_comp_add]
        _ = shiftHom a f := by rw [hb]
        _ = g := ha

/-- **`Lemma 4.7` (First-Order Directional Derivative Characterization of `S_{f,g}`):**
Under `CharZero F ∨ f.totalDegree < ringChar F` and `f.totalDegree ≤ D`, if `a ∈ shiftCoset f g`,
then `b ∈ shiftCoset f g` iff `dirDeriv b 1 f = dirDeriv a 1 f`, equivalently iff
`∀ i ≤ D, dirDerivHomog b 1 i f = dirDerivHomog a 1 i f`. -/
theorem mem_shiftCoset_iff_dirDeriv1_eq {F : Type} [Field F] {n D : Nat}
    {f g : MvPolynomial (Fin n) F} (hchar : CharZero F ∨ f.totalDegree < ringChar F)
    (hdeg : f.totalDegree ≤ D) {a : Fin n → F} (ha : a ∈ shiftCoset f g) (b : Fin n → F) :
    (b ∈ shiftCoset f g ↔ dirDeriv b 1 f = dirDeriv a 1 f) ∧
      (b ∈ shiftCoset f g ↔ ∀ i ≤ D, dirDerivHomog b 1 i f = dirDerivHomog a 1 i f) := by
  have hcoset := (shiftKernel_eq_of_mem_shiftCoset ha).2 b
  have h1 : b ∈ shiftCoset f g ↔ dirDeriv b 1 f = dirDeriv a 1 f := by
    rw [hcoset, mem_shiftKernel_iff_dirDeriv1_eq_zero hchar (b - a),
      dirDeriv_one, dirDeriv_one, dirDeriv_one, dirDeriv1_sub_dir, sub_eq_zero]
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro heq i _
    unfold dirDerivHomog
    rw [dirDeriv_one, dirDeriv_one] at heq ⊢
    have hcomp_deriv : ∀ c : Fin n → F,
        dirDeriv1 c (MvPolynomial.homogeneousComponent i f) =
          if i = 0 then 0 else MvPolynomial.homogeneousComponent (i - 1) (dirDeriv1 c f) := by
      intro c
      cases i with
      | zero =>
          simp only [↓reduceIte]
          have hhc := MvPolynomial.homogeneousComponent_isHomogeneous (R := F) 0 f
          rw [isHomogeneous_zero_eq_C hhc, dirDeriv1_C]
      | succ i' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hf_sum : f = ∑ j ∈ Finset.range (f.totalDegree + 1),
              MvPolynomial.homogeneousComponent j f :=
            (MvPolynomial.sum_homogeneousComponent f).symm
          have hrhs : dirDeriv1 c f = ∑ j ∈ Finset.range (f.totalDegree + 1),
              dirDeriv1 c (MvPolynomial.homogeneousComponent j f) := by
            conv_lhs => rw [hf_sum]
            unfold dirDeriv1
            simp_rw [map_sum, Finset.mul_sum]
            exact Finset.sum_comm
          rw [hrhs, map_sum]
          have hterm : ∀ j ∈ Finset.range (f.totalDegree + 1),
              MvPolynomial.homogeneousComponent i'
                (dirDeriv1 c (MvPolynomial.homogeneousComponent j f)) =
              if j = i' + 1 then dirDeriv1 c (MvPolynomial.homogeneousComponent (i' + 1) f)
              else 0 := by
            intro j _
            have hj := (dirDeriv_isHomogeneous c 1 j
              (MvPolynomial.homogeneousComponent_isHomogeneous j f)).1
            rw [dirDeriv_one] at hj
            by_cases hjeq : j = i' + 1
            · subst hjeq
              simp only [↓reduceIte, Nat.add_sub_cancel] at hj ⊢
              exact MvPolynomial.homogeneousComponent_eq_self hj
            · simp only [hjeq, ↓reduceIte]
              by_cases hj0 : j = 0
              · subst hj0
                have hz := isHomogeneous_zero_eq_C
                  (MvPolynomial.homogeneousComponent_isHomogeneous (R := F) 0 f)
                rw [hz, dirDeriv1_C, map_zero]
              · have hne : j - 1 ≠ i' := by omega
                exact homogeneousComponent_eq_zero_of_isHomogeneous_ne_local hj hne
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : i' + 1 ≤ f.totalDegree
          · rw [Finset.sum_eq_single (i' + 1)]
            · simp
            · intro j _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · have hlt : f.totalDegree < i' + 1 := by omega
            have h0 : MvPolynomial.homogeneousComponent (i' + 1) f = 0 :=
              MvPolynomial.homogeneousComponent_eq_zero (i' + 1) f hlt
            rw [h0, dirDeriv1_zero_poly]
            symm
            exact Finset.sum_eq_zero fun j hj => by
              have hjlt : j < f.totalDegree + 1 := Finset.mem_range.mp hj
              have hne : j ≠ i' + 1 := by omega
              simp [hne]
    rw [hcomp_deriv b, hcomp_deriv a, heq]
  · intro hall
    have hf_sum : f = ∑ i ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent i f := by
      have hs := MvPolynomial.sum_homogeneousComponent f
      conv_lhs => rw [← hs]
      refine Finset.sum_subset (fun x hx => Finset.mem_range.mpr
        (Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_succ hdeg))) fun i _ hni => ?_
      have hlt : f.totalDegree < i := by
        by_contra hc; exact hni (Finset.mem_range.mpr (by omega))
      exact MvPolynomial.homogeneousComponent_eq_zero i f hlt
    rw [dirDeriv_one, dirDeriv_one]
    have hsum_dir : ∀ c : Fin n → F,
        dirDeriv1 c f = ∑ i ∈ Finset.range (D + 1), dirDerivHomog c 1 i f := by
      intro c
      conv_lhs => rw [hf_sum]
      unfold dirDerivHomog dirDeriv1
      simp_rw [dirDeriv_one, dirDeriv1, map_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_dir b, hsum_dir a]
    refine Finset.sum_congr rfl fun i hi => hall i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-! ### Finite-Characteristic Refutation Witnesses (`[DOS14-CHAR]`) -/

/-- Counterexample in characteristic `2` (`d = 2 = ringChar (ZMod 2)`):
`f = x_0^2 + x_1^2` has `dirDeriv ![1, 0] 1 f = 0`, yet `![1, 0] ∉ shiftKernel f`. -/
theorem char2_lemma45_counterexample :
    let f : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let a : Fin 2 → ZMod 2 := ![1, 0]
    dirDeriv a 1 f = 0 ∧ a ∉ shiftKernel f := by
  intro f a
  constructor
  · rw [dirDeriv_one]
    unfold dirDeriv1 f
    simp only [map_add, Fin.sum_univ_two]
    have h0 : MvPolynomial.pderiv (0 : Fin 2)
        ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ 2) = 0 := by
      rw [pow_two, Derivation.leibniz, MvPolynomial.pderiv_X]
      have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
        have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
        rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = ((2 : Nat) : MvPolynomial (Fin 2) (ZMod 2))
          by norm_num, ← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ZMod 2)) 2, hz, map_zero]
      simp only [smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one]
      calc (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) + MvPolynomial.X 0
          = (2 : MvPolynomial (Fin 2) (ZMod 2)) * MvPolynomial.X 0 := by ring
        _ = 0 := by rw [h2, zero_mul]
    have h1 : MvPolynomial.pderiv (1 : Fin 2)
        ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ 2) = 0 := by
      rw [pow_two, Derivation.leibniz, MvPolynomial.pderiv_X]
      have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
        have hz : ((2 : Nat) : ZMod 2) = 0 := by decide
        rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = ((2 : Nat) : MvPolynomial (Fin 2) (ZMod 2))
          by norm_num, ← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ZMod 2)) 2, hz, map_zero]
      simp only [smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one]
      calc (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) + MvPolynomial.X 1
          = (2 : MvPolynomial (Fin 2) (ZMod 2)) * MvPolynomial.X 1 := by ring
        _ = 0 := by rw [h2, zero_mul]
    simp [h0, h1, a]
  · intro ha
    change shiftHom a f = f at ha
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ZMod 2)) ha
    simp only [eval_shiftHom, Pi.zero_apply, zero_add, map_add, map_pow, MvPolynomial.eval_X,
      f, a, Matrix.cons_val_zero, Matrix.cons_val_one] at hev
    revert hev; decide

/-- Counterexample in characteristic `3` (`d = 3 = ringChar (ZMod 3)`):
`f = x_0^3` has `dirDeriv ![1] 1 f = 0`, yet `![1] ∉ shiftKernel f`. -/
theorem char3_lemma45_counterexample :
    let f : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0 ^ 3
    let a : Fin 1 → ZMod 3 := ![1]
    dirDeriv a 1 f = 0 ∧ a ∉ shiftKernel f := by
  intro f a
  constructor
  · rw [dirDeriv_one]
    unfold dirDeriv1 f
    simp only [Fin.sum_univ_one, Fin.isValue]
    have h0 : MvPolynomial.pderiv (0 : Fin 1)
        ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) ^ 3) = 0 := by
      rw [show (3 : Nat) = 1 + 2 by decide, pow_add, pow_one, pow_two,
        Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_X]
      have h3 : (3 : MvPolynomial (Fin 1) (ZMod 3)) = 0 := by
        have hz : ((3 : Nat) : ZMod 3) = 0 := by decide
        rw [show (3 : MvPolynomial (Fin 1) (ZMod 3)) = ((3 : Nat) : MvPolynomial (Fin 1) (ZMod 3))
          by norm_num, ← map_natCast (MvPolynomial.C (σ := Fin 1) (R := ZMod 3)) 3, hz, map_zero]
      simp only [smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one]
      calc (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) *
            (MvPolynomial.X 0 + MvPolynomial.X 0) +
            MvPolynomial.X 0 * MvPolynomial.X 0
          = (3 : MvPolynomial (Fin 1) (ZMod 3)) * MvPolynomial.X 0 ^ 2 := by ring
        _ = 0 := by rw [h3, zero_mul]
    simp [h0]
  · intro ha
    change shiftHom a f = f at ha
    have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ZMod 3)) ha
    simp only [eval_shiftHom, Pi.zero_apply, zero_add, map_pow, MvPolynomial.eval_X,
      f, a, Matrix.cons_val_zero] at hev
    revert hev; decide

end KernelAndCoset

end PNP.DOS14TaylorShiftKernelCore
