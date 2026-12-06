/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LocalCommNCFormulaIPSCore
import PNP.TC0FregeCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pauli `ncSoS`, Quantum Kikuchi Spectral Bounds, & `LWE` Hardness of `TC⁰`-Frege Weak Automatability

This module formalizes two foundational pillars at the interface of non-commutative algebraic proof
complexity, quantum many-body spectral bounds, and post-quantum proof-complexity automatability:

1. **Pillar A — Kocurek–Nirkhe (`arXiv:2511.02264`) Pauli Algebra & Quantum Kikuchi Matrix `ncSoS`
   Bounds:**
   - Constructs the exact Gaussian-rational `n`-qubit Pauli `*-algebra` `PauliAlg n` over
     `GaussRat` (`ℚ[i]`), proving the exact canonical anticommutation / commutation relations
     (`X_i Z_i = -Z_i X_i`, `P * Q = (-1)^{symp(P, Q)} Q * P`, `P^2 = 1`, `P^* = P`) and the
     faithful tracial state `pauliTrace` (`pauliTrace (star f * f) = ∑ |f_P|^2 ≥ 0`).
   - Formalizes degree-`2d` Pauli `ncSoS` upper-bound certificates (`PauliNCSosCert n d H lam`) and
     dual `PauliPseudoExpectation n d`, proving unconditional soundness (`pauliNCSos_sound`).
   - Constructs the **Quantum Kikuchi Matrix** `kikuchiEntry H U V` indexed by weight-`ℓ` Pauli
     strings `KikuchiIdx n ℓ`, proving Hermiticity (`kikuchiEntry_hermitian`), weight-uniform
     multiplicity (`kikuchiMult_eq_of_weight_eq`), the exact algebraic decomposition
     `∑_{U,V} K_{U,V}^* (U * V) = N(n, k, ℓ) • H` (`kikuchi_sum_eq_mult_mul_H`), the
     spectral-Gram-to-`ncSoS` theorem (`kikuchi_gram_to_ncSoS_cert`), and the constructive
     row-sum `ncSoS` certificate (`kikuchi_rowsum_ncSoS_cert`).
   - Proves a universal lifting theorem (`ncSosPseudo_to_pauliPseudo`) from any
     `NCSosPseudoExpectation d G b` to a genuine non-commutative `PauliPseudoExpectation n d`,
     yielding an unconditional `Ω(m)` Pauli `ncSoS` degree lower bound on 4-local grid Tseitin
     Pauli Hamiltonians (`gridPauliHamiltonian_ncSoS_degree_lb`), together with concrete `decide`
     witnesses (`pauli_xz_anticomm_decide`, `pauli_xz_ncSoS_17_12_witness`).

2. **Pillar B — Arteche–Carenini–Gray (*Comput. Complex.* 2025, `doi:10.1007/s00037-025-00271-w`,
   `arXiv:2402.10351`) `LWE` Hardness of Quantum-Weak-Automating `TC⁰`-Frege:**
   - Formalizes Regev `LWE` public-key bit encryption over `ZMod q` (`LWEParams`, `LWEPublicKey`,
     `regevEncrypt`, `regevDecrypt`), proving exact decryption correctness on `L₀(pk)` and `L₁(pk)`
     and unconditional ciphertext disjointness `regev_ct0_ct1_disjoint`.
   - Connects directly to `PNP.TC0Frege.PKTRefutation` / `tc0PKFregeSystem d`, proving the
     single-query black-box post-quantum reduction (`weak_automatable_tc0Frege_breaks_lwe_indcpa`)
     showing that any classical or quantum (`BQP`) weak automator for `TC⁰`-Frege breaks Regev
     `LWE` IND-CPA with advantage `≥ 1/3` and (via the finite-distribution hybrid triangle
     inequality `indcpa_advantage_implies_decision_lwe_gap`) breaks `LWE` pseudorandomness with
     advantage `≥ 1/6`.
   - Instantiates a concrete `q = 17, n = 2, m = 2, B = 1` Regev `LWE` key (`lwePK17`) with
     decidable decryption witnesses AND an explicit depth-`1` `PNP.TC0Frege.PKTRefutation`
     (`lweDisjCompiler17`), proving non-vacuity of the disjoint-pair compiler interface.

## Prior-Art Credit

We credit `https://github.com/cslib-community/cslib-frontier` (`MIPStar/Defs.lean` for synchronous
nonlocal games and `LWE/` for Lean 4 Learning With Errors definitions), which our self-contained
Pauli `ncSoS` Kikuchi algebra and `TC⁰`-Frege `PKTRefutation` weak-automatability reduction
complement without overlapping or claiming priority over those developments.
-/

namespace PNP.QuantumKikuchiPauliNCSosCore

open PNP.NonCommutativeFormulaAndABP
open PNP.LocalCommNCFormulaIPSCore
open PNP.TC0Frege
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word

/-! ## Section 1: Exact Gaussian Rationals `ℚ[i]` (`GaussRat`) -/

/-- Exact rational absolute value (computable without `Real` or `abs` instance overhead). -/
def ratAbs (q : ℚ) : ℚ :=
  if 0 ≤ q then q else -q

/-- Exact rational sign in `{-1, 1}` matching `ratAbs q * ratSign q = q`. -/
def ratSign (q : ℚ) : ℚ :=
  if 0 ≤ q then 1 else -1

/-- `ratAbs q` is always nonnegative. -/
lemma ratAbs_nonneg (q : ℚ) : 0 ≤ ratAbs q := by
  unfold ratAbs; split_ifs with h <;> linarith

/-- `ratAbs q * ratSign q = q`. -/
lemma ratAbs_mul_ratSign (q : ℚ) : ratAbs q * ratSign q = q := by
  unfold ratAbs ratSign; split_ifs <;> ring

/-- `ratSign q * ratSign q = 1`. -/
lemma ratSign_mul_self (q : ℚ) : ratSign q * ratSign q = 1 := by
  unfold ratSign; split_ifs <;> ring

/-- `ratAbs (-q) = ratAbs q`. -/
lemma ratAbs_neg (q : ℚ) : ratAbs (-q) = ratAbs q := by
  unfold ratAbs; split_ifs <;> linarith

/-- Exact Gaussian rationals `ℚ[i] = {re + im · i | re, im ∈ ℚ}` with computable ring operations. -/
structure GaussRat where
  -- Real component.
  re : ℚ
  -- Imaginary component.
  im : ℚ
  deriving DecidableEq, Repr

namespace GaussRat

/-- Extensionality for `GaussRat` (kept non-`@[ext]` so `ext P` on `PauliAlg` stops at `GaussRat`). -/
lemma ext_mk {x y : GaussRat} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; cases hre; cases him; rfl

/-- Zero Gaussian rational `0 + 0i`. -/
def zero : GaussRat := ⟨0, 0⟩

/-- Unit Gaussian rational `1 + 0i`. -/
def one : GaussRat := ⟨1, 0⟩

/-- Imaginary unit `i = 0 + 1i`. -/
def imagUnit : GaussRat := ⟨0, 1⟩

/-- Embed a rational `q : ℚ` into `ℚ[i]` as `q + 0i`. -/
def ofRat (q : ℚ) : GaussRat := ⟨q, 0⟩

/-- Complex conjugation `(a + bi)^* = a - bi`. -/
def conj (z : GaussRat) : GaussRat := ⟨z.re, -z.im⟩

/-- Squared Euclidean norm `|a + bi|^2 = a^2 + b^2 ∈ ℚ`. -/
def normSq (z : GaussRat) : ℚ := z.re * z.re + z.im * z.im

/-- Exact `ℓ₁` upper bound `|re| + |im|` (equals `|z|` whenever `z` is pure real or pure imag). -/
def l1Norm (z : GaussRat) : ℚ := ratAbs z.re + ratAbs z.im

/-- Addition in `ℚ[i]`. -/
def add (x y : GaussRat) : GaussRat := ⟨x.re + y.re, x.im + y.im⟩

/-- Negation in `ℚ[i]`. -/
def neg (x : GaussRat) : GaussRat := ⟨-x.re, -x.im⟩

/-- Subtraction in `ℚ[i]`. -/
def sub (x y : GaussRat) : GaussRat := ⟨x.re - y.re, x.im - y.im⟩

/-- Multiplication in `ℚ[i]`: `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`. -/
def mul (x y : GaussRat) : GaussRat := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

instance : Zero GaussRat := ⟨zero⟩
instance : One GaussRat := ⟨one⟩
instance : Add GaussRat := ⟨add⟩
instance : Neg GaussRat := ⟨neg⟩
instance : Sub GaussRat := ⟨sub⟩
instance : Mul GaussRat := ⟨mul⟩

/-- Real part of `0 : GaussRat`. -/
@[simp] lemma zero_re : (0 : GaussRat).re = 0 := rfl
/-- Imaginary part of `0 : GaussRat`. -/
@[simp] lemma zero_im : (0 : GaussRat).im = 0 := rfl
/-- Real part of `1 : GaussRat`. -/
@[simp] lemma one_re : (1 : GaussRat).re = 1 := rfl
/-- Imaginary part of `1 : GaussRat`. -/
@[simp] lemma one_im : (1 : GaussRat).im = 0 := rfl
/-- Real part of `x + y`. -/
@[simp] lemma add_re (x y : GaussRat) : (x + y).re = x.re + y.re := rfl
/-- Imaginary part of `x + y`. -/
@[simp] lemma add_im (x y : GaussRat) : (x + y).im = x.im + y.im := rfl
/-- Real part of `-x`. -/
@[simp] lemma neg_re (x : GaussRat) : (-x).re = -x.re := rfl
/-- Imaginary part of `-x`. -/
@[simp] lemma neg_im (x : GaussRat) : (-x).im = -x.im := rfl
/-- Real part of `x - y`. -/
@[simp] lemma sub_re (x y : GaussRat) : (x - y).re = x.re - y.re := rfl
/-- Imaginary part of `x - y`. -/
@[simp] lemma sub_im (x y : GaussRat) : (x - y).im = x.im - y.im := rfl
/-- Real part of `x * y`. -/
@[simp] lemma mul_re (x y : GaussRat) : (x * y).re = x.re * y.re - x.im * y.im := rfl
/-- Imaginary part of `x * y`. -/
@[simp] lemma mul_im (x y : GaussRat) : (x * y).im = x.re * y.im + x.im * y.re := rfl
/-- Real part of `x.conj`. -/
@[simp] lemma conj_re (x : GaussRat) : x.conj.re = x.re := rfl
/-- Imaginary part of `x.conj`. -/
@[simp] lemma conj_im (x : GaussRat) : x.conj.im = -x.im := rfl
/-- Real part of `ofRat q`. -/
@[simp] lemma ofRat_re (q : ℚ) : (ofRat q).re = q := rfl
/-- Imaginary part of `ofRat q`. -/
@[simp] lemma ofRat_im (q : ℚ) : (ofRat q).im = 0 := rfl

/-- `CommRing` instance for `GaussRat` (`ℚ[i]`). -/
instance instCommRing : CommRing GaussRat where
  add := add
  add_assoc a b c := by apply ext_mk <;> simp <;> ring
  zero := zero
  zero_add a := by apply ext_mk <;> simp
  add_zero a := by apply ext_mk <;> simp
  nsmul := nsmulRec
  neg := neg
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext_mk <;> simp [neg]
  add_comm a b := by apply ext_mk <;> simp <;> ring
  sub := sub
  sub_eq_add_neg a b := by apply ext_mk <;> simp [neg, sub_eq_add_neg]
  mul := mul
  mul_assoc a b c := by apply ext_mk <;> simp <;> ring
  one := one
  one_mul a := by apply ext_mk <;> simp
  mul_one a := by apply ext_mk <;> simp
  left_distrib a b c := by apply ext_mk <;> simp <;> ring
  right_distrib a b c := by apply ext_mk <;> simp <;> ring
  zero_mul a := by apply ext_mk <;> simp
  mul_zero a := by apply ext_mk <;> simp
  mul_comm a b := by apply ext_mk <;> simp <;> ring

/-- Conjugation preserves `0`. -/
@[simp] lemma conj_zero : (0 : GaussRat).conj = 0 := by apply ext_mk <;> simp

/-- Conjugation preserves `1`. -/
@[simp] lemma conj_one : (1 : GaussRat).conj = 1 := by apply ext_mk <;> simp

/-- Conjugation is involutive. -/
@[simp] lemma conj_conj (z : GaussRat) : z.conj.conj = z := by apply ext_mk <;> simp

/-- Conjugation preserves addition. -/
@[simp] lemma conj_add (x y : GaussRat) : (x + y).conj = x.conj + y.conj := by
  apply ext_mk
  · simp
  · simp; ring

/-- Conjugation preserves negation. -/
@[simp] lemma conj_neg (x : GaussRat) : (-x).conj = -x.conj := by
  apply ext_mk <;> simp

/-- Conjugation preserves subtraction. -/
@[simp] lemma conj_sub (x y : GaussRat) : (x - y).conj = x.conj - y.conj := by
  apply ext_mk
  · simp
  · simp; ring

/-- Conjugation preserves multiplication. -/
@[simp] lemma conj_mul (x y : GaussRat) : (x * y).conj = x.conj * y.conj := by
  apply ext_mk
  · simp
  · simp; ring

/-- Conjugation fixes `ofRat q`. -/
@[simp] lemma conj_ofRat (q : ℚ) : (ofRat q).conj = ofRat q := by apply ext_mk <;> simp

/-- `z^* * z = ofRat (z.normSq)`. -/
lemma conj_mul_self (z : GaussRat) : z.conj * z = ofRat z.normSq := by
  apply ext_mk
  · simp [normSq]
  · simp; ring

/-- `normSq z ≥ 0`. -/
lemma normSq_nonneg (z : GaussRat) : 0 ≤ z.normSq :=
  add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

/-- `normSq z = 0 ↔ z = 0`. -/
lemma normSq_eq_zero_iff (z : GaussRat) : z.normSq = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have hr : 0 ≤ z.re * z.re := mul_self_nonneg z.re
    have hi : 0 ≤ z.im * z.im := mul_self_nonneg z.im
    have hre : z.re * z.re = 0 := by linarith
    have him : z.im * z.im = 0 := by linarith
    apply ext_mk
    · exact mul_self_eq_zero.mp hre
    · exact mul_self_eq_zero.mp him
  · rintro rfl; simp [normSq]

/-- `l1Norm z ≥ 0`. -/
lemma l1Norm_nonneg (z : GaussRat) : 0 ≤ z.l1Norm :=
  add_nonneg (ratAbs_nonneg _) (ratAbs_nonneg _)

/-- `l1Norm z.conj = l1Norm z`. -/
lemma l1Norm_conj (z : GaussRat) : z.conj.l1Norm = z.l1Norm := by
  simp [l1Norm, ratAbs_neg]

/-- `ofRat` preserves `0`. -/
@[simp] lemma ofRat_zero : ofRat 0 = 0 := rfl

/-- `ofRat` preserves `1`. -/
@[simp] lemma ofRat_one : ofRat 1 = 1 := rfl

/-- `ofRat` preserves addition. -/
@[simp] lemma ofRat_add (a b : ℚ) : ofRat (a + b) = ofRat a + ofRat b := by apply ext_mk <;> simp

/-- `ofRat` preserves subtraction. -/
@[simp] lemma ofRat_sub (a b : ℚ) : ofRat (a - b) = ofRat a - ofRat b := by apply ext_mk <;> simp

/-- `ofRat` preserves negation. -/
@[simp] lemma ofRat_neg (a : ℚ) : ofRat (-a) = -ofRat a := by apply ext_mk <;> simp

/-- `ofRat` preserves multiplication. -/
@[simp] lemma ofRat_mul (a b : ℚ) : ofRat (a * b) = ofRat a * ofRat b := by apply ext_mk <;> simp

/-- `re` commutes with finite sums. -/
lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussRat) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_re, ih]

/-- `conj` commutes with finite sums. -/
lemma conj_sum {ι : Type*} (s : Finset ι) (f : ι → GaussRat) :
    (∑ i ∈ s, f i).conj = ∑ i ∈ s, (f i).conj := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, conj_add, ih]

/-- `ofRat` commutes with finite sums. -/
lemma ofRat_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ofRat (∑ i ∈ s, f i) = ∑ i ∈ s, ofRat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ofRat_add, ih]

/-- `ofRat` preserves natural-number casts. -/
lemma ofRat_natCast (k : Nat) : ofRat (k : ℚ) = (k : GaussRat) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

end GaussRat

/-! ## Section 2: `n`-Qubit Pauli Group, Symplectic Form, & Exact `*-Algebra` (`PauliAlg n`) -/

/-- Single-qubit Pauli basis elements `{I, X, Y, Z}`. -/
inductive Pauli1 : Type where
  -- Identity matrix `I`.
  | I
  -- Pauli-`X` bit-flip observable.
  | X
  -- Pauli-`Y = i X Z` observable.
  | Y
  -- Pauli-`Z` phase-flip observable.
  | Z
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `Pauli1` (`card = 4`). -/
instance instFintypePauli1 : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete := fun x => by cases x <;> simp

/-- Fourth roots of unity `{1, i, -1, -i}` arising as Pauli multiplication phases. -/
inductive Phase4 : Type where
  -- `+1`.
  | p1
  -- `+i`.
  | pi
  -- `-1`.
  | m1
  -- `-i`.
  | mi
  deriving DecidableEq, Repr

namespace Phase4

/-- Multiplication table on `{1, i, -1, -i}`. -/
def mul : Phase4 → Phase4 → Phase4
  | .p1, q => q
  | q, .p1 => q
  | .m1, .m1 => .p1
  | .m1, .pi => .mi
  | .m1, .mi => .pi
  | .pi, .m1 => .mi
  | .mi, .m1 => .pi
  | .pi, .pi => .m1
  | .pi, .mi => .p1
  | .mi, .pi => .p1
  | .mi, .mi => .m1

/-- Complex conjugation on `{1, i, -1, -i}`. -/
def conj : Phase4 → Phase4
  | .p1 => .p1
  | .pi => .mi
  | .m1 => .m1
  | .mi => .pi

/-- Embed `Phase4` into `GaussRat`. -/
def toGaussRat : Phase4 → GaussRat
  | .p1 => ⟨1, 0⟩
  | .pi => ⟨0, 1⟩
  | .m1 => ⟨-1, 0⟩
  | .mi => ⟨0, -1⟩

/-- Associativity of `Phase4.mul`. -/
lemma mul_assoc (a b c : Phase4) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Commutativity of `Phase4.mul`. -/
lemma mul_comm (a b : Phase4) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

/-- Left unit `p1`. -/
@[simp] lemma p1_mul (a : Phase4) : Phase4.p1.mul a = a := by cases a <;> rfl

/-- Right unit `p1`. -/
@[simp] lemma mul_p1 (a : Phase4) : a.mul .p1 = a := by cases a <;> rfl

/-- `conj` is multiplicative on `Phase4`. -/
lemma conj_mul (a b : Phase4) : (a.mul b).conj = a.conj.mul b.conj := by
  cases a <;> cases b <;> rfl

/-- `a.conj * a = p1`. -/
@[simp] lemma conj_mul_self (a : Phase4) : a.conj.mul a = .p1 := by
  cases a <;> rfl

/-- `toGaussRat` is a monoid homomorphism into `GaussRat`. -/
lemma toGaussRat_mul (a b : Phase4) : (a.mul b).toGaussRat = a.toGaussRat * b.toGaussRat := by
  cases a <;> cases b <;> apply GaussRat.ext_mk <;> norm_num [mul, toGaussRat]

/-- `toGaussRat` intertwines conjugation. -/
lemma toGaussRat_conj (a : Phase4) : a.conj.toGaussRat = a.toGaussRat.conj := by
  cases a <;> apply GaussRat.ext_mk <;> norm_num [conj, toGaussRat]

/-- `Phase4.p1.toGaussRat = 1`. -/
@[simp] lemma toGaussRat_p1 : Phase4.p1.toGaussRat = 1 := rfl

/-- `Phase4.m1.toGaussRat = -1`. -/
@[simp] lemma toGaussRat_m1 : Phase4.m1.toGaussRat = -1 := rfl

/-- `(a.toGaussRat).conj * a.toGaussRat = 1`. -/
@[simp] lemma toGaussRat_conj_mul_self (a : Phase4) :
    a.toGaussRat.conj * a.toGaussRat = 1 := by
  rw [← toGaussRat_conj, ← toGaussRat_mul, conj_mul_self]; rfl

end Phase4

/-- Exact single-qubit Pauli multiplication `a * b = (phase, op)`. -/
def pauli1Mul : Pauli1 → Pauli1 → Phase4 × Pauli1
  | .I, b => (.p1, b)
  | a, .I => (.p1, a)
  | .X, .X => (.p1, .I)
  | .Y, .Y => (.p1, .I)
  | .Z, .Z => (.p1, .I)
  | .X, .Y => (.pi, .Z)
  | .Y, .Z => (.pi, .X)
  | .Z, .X => (.pi, .Y)
  | .Y, .X => (.mi, .Z)
  | .Z, .Y => (.mi, .X)
  | .X, .Z => (.mi, .Y)

/-- Single-qubit symplectic inner product: `true` iff `a` and `b` anticommute. -/
def pauli1Symp : Pauli1 → Pauli1 → Bool
  | .I, _ => false
  | _, .I => false
  | a, b => decide (a ≠ b)

/-- Single-qubit Pauli op multiplication is self-inverse (`a ∘ a = I`). -/
@[simp] lemma pauli1Mul_self (a : Pauli1) : pauli1Mul a a = (.p1, .I) := by
  cases a <;> rfl

/-- Single-qubit Pauli op component is commutative. -/
lemma pauli1Mul_op_comm (a b : Pauli1) : (pauli1Mul a b).2 = (pauli1Mul b a).2 := by
  cases a <;> cases b <;> rfl

/-- Single-qubit Pauli op component is associative. -/
lemma pauli1Mul_op_assoc (a b c : Pauli1) :
    (pauli1Mul (pauli1Mul a b).2 c).2 = (pauli1Mul a (pauli1Mul b c).2).2 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Single-qubit Pauli phase associativity law. -/
lemma pauli1Mul_phase_assoc (a b c : Pauli1) :
    (pauli1Mul a b).1.mul (pauli1Mul (pauli1Mul a b).2 c).1 =
    (pauli1Mul b c).1.mul (pauli1Mul a (pauli1Mul b c).2).1 := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Single-qubit Pauli phase commutation via the symplectic form. -/
lemma pauli1Mul_phase_comm (a b : Pauli1) :
    (pauli1Mul a b).1 =
      (if pauli1Symp a b then Phase4.m1 else Phase4.p1).mul (pauli1Mul b a).1 := by
  cases a <;> cases b <;> rfl

/-- Single-qubit Hermiticity phase law: `phase(a, b)^* = phase(b, a)`. -/
lemma pauli1Mul_phase_conj_swap (a b : Pauli1) :
    (pauli1Mul a b).1.conj = (pauli1Mul b a).1 := by
  cases a <;> cases b <;> rfl

/-- `n`-qubit Pauli string `P : Fin n → Pauli1`. -/
abbrev PauliString (n : Nat) := Fin n → Pauli1

/-- Identity `n`-qubit Pauli string `I^{⊗ n}`. -/
def pauliId (n : Nat) : PauliString n := fun _ => .I

/-- Single-site `n`-qubit Pauli string placing `p` on qubit `i` and `I` elsewhere. -/
def singlePauli {n : Nat} (i : Fin n) (p : Pauli1) : PauliString n :=
  fun j => if j = i then p else .I

/-- Pauli weight (locality): number of non-identity tensor factors. -/
def pauliWeight {n : Nat} (P : PauliString n) : Nat :=
  (Finset.univ.filter fun i : Fin n => P i ≠ .I).card

/-- Operator-part multiplication `P ∘ Q` of `n`-qubit Pauli strings (an elementary abelian 2-group). -/
def pauliStringOpMul {n : Nat} (P Q : PauliString n) : PauliString n :=
  fun i => (pauli1Mul (P i) (Q i)).2

/-- Exact phase `φ(P, Q) ∈ {1, i, -1, -i}` such that `P * Q = φ(P, Q) • (P ∘ Q)`. -/
def pauliStringPhase {n : Nat} (P Q : PauliString n) : Phase4 :=
  (List.finRange n).foldl (fun acc i => acc.mul (pauli1Mul (P i) (Q i)).1) .p1

/-- Exact `𝔽₂`-symplectic inner product `⟨P, Q⟩_ω ∈ Bool`: `true` iff `P` and `Q` anticommute. -/
def pauliSymplectic {n : Nat} (P Q : PauliString n) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (pauli1Symp (P i) (Q i))) false

/-- Fold helper for `Phase4.mul` starting from an arbitrary accumulator. -/
private lemma foldl_phase4_init {α : Type*} (f : α → Phase4) :
    ∀ (xs : List α) (init : Phase4),
      xs.foldl (fun (acc : Phase4) x => acc.mul (f x)) init =
        init.mul (xs.foldl (fun (acc : Phase4) x => acc.mul (f x)) Phase4.p1)
  | [], init => by simp
  | x :: rest, init => by
    simp only [List.foldl_cons, Phase4.p1_mul]
    rw [foldl_phase4_init f rest (init.mul (f x)), foldl_phase4_init f rest (f x), Phase4.mul_assoc]

/-- Fold product of `Phase4` is multiplicative in the integrand. -/
private lemma foldl_phase4_mul {α : Type*} (f g : α → Phase4) :
    ∀ xs : List α,
      xs.foldl (fun (acc : Phase4) x => acc.mul ((f x).mul (g x))) Phase4.p1 =
        (xs.foldl (fun (acc : Phase4) x => acc.mul (f x)) Phase4.p1).mul
        (xs.foldl (fun (acc : Phase4) x => acc.mul (g x)) Phase4.p1)
  | [] => rfl
  | x :: rest => by
    simp only [List.foldl_cons, Phase4.p1_mul]
    rw [foldl_phase4_init (fun y => (f y).mul (g y)) rest, foldl_phase4_init f rest,
      foldl_phase4_init g rest, foldl_phase4_mul f g rest]
    rw [← Phase4.mul_assoc, ← Phase4.mul_assoc, Phase4.mul_assoc (f x),
      Phase4.mul_comm (g x) (rest.foldl _ _), ← Phase4.mul_assoc, Phase4.mul_assoc]

/-- Fold of `Phase4.conj` equals `conj` of fold. -/
private lemma foldl_phase4_conj {α : Type*} (f : α → Phase4) :
    ∀ xs : List α,
      (xs.foldl (fun (acc : Phase4) x => acc.mul (f x)) Phase4.p1).conj =
        xs.foldl (fun (acc : Phase4) x => acc.mul (f x).conj) Phase4.p1
  | [] => rfl
  | x :: rest => by
    simp only [List.foldl_cons, Phase4.p1_mul]
    rw [foldl_phase4_init f rest, foldl_phase4_init (fun y => (f y).conj) rest,
      Phase4.conj_mul, foldl_phase4_conj f rest]

/-- Fold of constant `.p1` equals `.p1`. -/
private lemma foldl_phase4_const_p1 {α : Type*} :
    ∀ xs : List α, xs.foldl (fun (acc : Phase4) (_ : α) => acc.mul Phase4.p1) Phase4.p1 = Phase4.p1
  | [] => rfl
  | _ :: rest => by simp only [List.foldl_cons, Phase4.p1_mul]; exact foldl_phase4_const_p1 rest

/-- Fold helper for `Bool.xor` starting from an arbitrary accumulator. -/
private lemma foldl_xor_init_pauli {α : Type*} (f : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun acc x => xor acc (f x)) init =
        xor init (xs.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by simp
  | x :: rest, init => by
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init_pauli f rest (xor init (f x)), foldl_xor_init_pauli f rest (f x),
      Bool.xor_assoc]

/-- Relating `Phase4` fold of `(-1)^{b_i}` to `(-1)^{⊕ b_i}`. -/
private lemma foldl_phase4_sign_eq_xor {α : Type*} (f : α → Bool) :
    ∀ xs : List α,
      xs.foldl (fun (acc : Phase4) x => acc.mul (if f x then Phase4.m1 else Phase4.p1)) Phase4.p1 =
        if xs.foldl (fun acc x => xor acc (f x)) false then Phase4.m1 else Phase4.p1
  | [] => rfl
  | x :: rest => by
    simp only [List.foldl_cons, Phase4.p1_mul, Bool.false_xor]
    rw [foldl_phase4_init (fun y => if f y then Phase4.m1 else Phase4.p1) rest,
      foldl_xor_init_pauli f rest, foldl_phase4_sign_eq_xor f rest]
    cases f x <;> cases rest.foldl (fun acc y => xor acc (f y)) false <;> rfl

/-- `pauliStringOpMul` is self-inverse (`P ∘ P = pauliId n`). -/
@[simp] lemma pauliStringOpMul_self {n : Nat} (P : PauliString n) :
    pauliStringOpMul P P = pauliId n := by
  funext i; simp [pauliStringOpMul, pauliId]

/-- `pauliStringOpMul` left identity. -/
@[simp] lemma pauliStringOpMul_id_left {n : Nat} (P : PauliString n) :
    pauliStringOpMul (pauliId n) P = P := by
  funext i; simp [pauliStringOpMul, pauliId, pauli1Mul]

/-- `pauliStringOpMul` right identity. -/
@[simp] lemma pauliStringOpMul_id_right {n : Nat} (P : PauliString n) :
    pauliStringOpMul P (pauliId n) = P := by
  funext i; cases h : P i <;> simp [pauliStringOpMul, pauliId, pauli1Mul, h]

/-- `pauliStringOpMul` is commutative. -/
lemma pauliStringOpMul_comm {n : Nat} (P Q : PauliString n) :
    pauliStringOpMul P Q = pauliStringOpMul Q P := by
  funext i; exact pauli1Mul_op_comm (P i) (Q i)

/-- `pauliStringOpMul` is associative. -/
lemma pauliStringOpMul_assoc {n : Nat} (P Q R : PauliString n) :
    pauliStringOpMul (pauliStringOpMul P Q) R = pauliStringOpMul P (pauliStringOpMul Q R) := by
  funext i; exact pauli1Mul_op_assoc (P i) (Q i) (R i)

/-- `P ∘ (P ∘ Q) = Q`. -/
@[simp] lemma pauliStringOpMul_cancel_left {n : Nat} (P Q : PauliString n) :
    pauliStringOpMul P (pauliStringOpMul P Q) = Q := by
  rw [← pauliStringOpMul_assoc, pauliStringOpMul_self, pauliStringOpMul_id_left]

/-- `(P ∘ Q) ∘ Q = P`. -/
@[simp] lemma pauliStringOpMul_cancel_right {n : Nat} (P Q : PauliString n) :
    pauliStringOpMul (pauliStringOpMul P Q) Q = P := by
  rw [pauliStringOpMul_assoc, pauliStringOpMul_self, pauliStringOpMul_id_right]

/-- `pauliStringPhase P P = .p1`. -/
@[simp] lemma pauliStringPhase_self {n : Nat} (P : PauliString n) :
    pauliStringPhase P P = .p1 := by
  unfold pauliStringPhase
  have h : (fun (acc : Phase4) (i : Fin n) => acc.mul (pauli1Mul (P i) (P i)).1) =
      (fun (acc : Phase4) (_ : Fin n) => acc.mul Phase4.p1) := by
    funext acc i; simp
  rw [h]; exact foldl_phase4_const_p1 _

/-- `pauliStringPhase (pauliId n) P = .p1`. -/
@[simp] lemma pauliStringPhase_id_left {n : Nat} (P : PauliString n) :
    pauliStringPhase (pauliId n) P = .p1 := by
  unfold pauliStringPhase
  have h : (fun (acc : Phase4) (i : Fin n) => acc.mul (pauli1Mul (pauliId n i) (P i)).1) =
      (fun (acc : Phase4) (_ : Fin n) => acc.mul Phase4.p1) := by
    funext acc i; simp [pauliId, pauli1Mul]
  rw [h]; exact foldl_phase4_const_p1 _

/-- `pauliStringPhase P (pauliId n) = .p1`. -/
@[simp] lemma pauliStringPhase_id_right {n : Nat} (P : PauliString n) :
    pauliStringPhase P (pauliId n) = .p1 := by
  unfold pauliStringPhase
  have h : (fun (acc : Phase4) (i : Fin n) => acc.mul (pauli1Mul (P i) (pauliId n i)).1) =
      (fun (acc : Phase4) (_ : Fin n) => acc.mul Phase4.p1) := by
    funext acc i; cases P i <;> simp [pauliId, pauli1Mul]
  rw [h]; exact foldl_phase4_const_p1 _

/-- Exact `n`-qubit Pauli phase associativity law. -/
lemma pauliStringPhase_assoc {n : Nat} (P Q R : PauliString n) :
    (pauliStringPhase P Q).mul (pauliStringPhase (pauliStringOpMul P Q) R) =
    (pauliStringPhase Q R).mul (pauliStringPhase P (pauliStringOpMul Q R)) := by
  unfold pauliStringPhase
  rw [← foldl_phase4_mul, ← foldl_phase4_mul]
  congr 1; funext acc i
  unfold pauliStringOpMul
  rw [pauli1Mul_phase_assoc (P i) (Q i) (R i)]

/-- Exact `n`-qubit Pauli Hermiticity phase law: `φ(P, Q)^* = φ(Q, P)`. -/
lemma pauliStringPhase_conj_swap {n : Nat} (P Q : PauliString n) :
    (pauliStringPhase P Q).conj = pauliStringPhase Q P := by
  unfold pauliStringPhase
  rw [foldl_phase4_conj]
  congr 1; funext acc i
  rw [pauli1Mul_phase_conj_swap (P i) (Q i)]

/-- Exact `n`-qubit Pauli phase commutation law via `pauliSymplectic`. -/
lemma pauliStringPhase_comm {n : Nat} (P Q : PauliString n) :
    pauliStringPhase P Q =
      (if pauliSymplectic P Q then Phase4.m1 else Phase4.p1).mul (pauliStringPhase Q P) := by
  unfold pauliStringPhase pauliSymplectic
  rw [← foldl_phase4_sign_eq_xor, ← foldl_phase4_mul]
  congr 1; funext acc i
  rw [pauli1Mul_phase_comm (P i) (Q i)]

/-- Weight of `pauliId n` is `0`. -/
@[simp] lemma pauliWeight_id (n : Nat) : pauliWeight (pauliId n) = 0 := by
  simp [pauliWeight, pauliId]

/-- Subadditivity of Pauli weight: `wt(P ∘ Q) ≤ wt(P) + wt(Q)`. -/
lemma pauliWeight_mul_le {n : Nat} (P Q : PauliString n) :
    pauliWeight (pauliStringOpMul P Q) ≤ pauliWeight P + pauliWeight Q := by
  unfold pauliWeight
  have hsub : (Finset.univ.filter fun i : Fin n => pauliStringOpMul P Q i ≠ .I) ⊆
      (Finset.univ.filter fun i : Fin n => P i ≠ .I) ∪
      (Finset.univ.filter fun i : Fin n => Q i ≠ .I) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    have h1 : P i = .I := h.1
    have h2 : Q i = .I := h.2
    exact hi (by simp [pauliStringOpMul, h1, h2, pauli1Mul])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Weight of `singlePauli i p` is `1` when `p ≠ .I`. -/
lemma pauliWeight_single {n : Nat} (i : Fin n) {p : Pauli1} (hp : p ≠ .I) :
    pauliWeight (singlePauli i p) = 1 := by
  unfold pauliWeight singlePauli
  have hfilt : (Finset.univ.filter fun j : Fin n => (if j = i then p else .I) ≠ .I) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : j = i
    · subst h; simp [hp]
    · simp [h]
  rw [hfilt, Finset.card_singleton]

/-- Exact `n`-qubit Pauli `*-algebra` over `GaussRat` (`ℚ[i]`), represented by its coordinate map
`coeff : PauliString n → GaussRat` in the Pauli basis. -/
@[ext]
structure PauliAlg (n : Nat) where
  -- Coefficient of each `n`-qubit Pauli basis string `P`.
  coeff : PauliString n → GaussRat
  deriving DecidableEq

namespace PauliAlg

/-- Basis element corresponding to Pauli string `P : PauliString n`. -/
def basis {n : Nat} (P : PauliString n) : PauliAlg n :=
  ⟨fun Q => if Q = P then 1 else 0⟩

/-- Complex (`GaussRat`) scalar multiplication on `PauliAlg n`. -/
def smul {n : Nat} (c : GaussRat) (f : PauliAlg n) : PauliAlg n :=
  ⟨fun P => c * f.coeff P⟩

/-- Rational scalar multiplication on `PauliAlg n`. -/
def ratSmul {n : Nat} (q : ℚ) (f : PauliAlg n) : PauliAlg n :=
  smul (GaussRat.ofRat q) f

/-- Hermitean `*-involution` on `PauliAlg n`: `(∑ c_P P)^* = ∑ c_P^* P`. -/
def star {n : Nat} (f : PauliAlg n) : PauliAlg n :=
  ⟨fun P => (f.coeff P).conj⟩

/-- Zero element of `PauliAlg n`. -/
def zero {n : Nat} : PauliAlg n := ⟨fun _ => 0⟩

/-- Multiplicative identity `I^{⊗ n}` of `PauliAlg n`. -/
def one {n : Nat} : PauliAlg n := basis (pauliId n)

/-- Addition in `PauliAlg n`. -/
def add {n : Nat} (f g : PauliAlg n) : PauliAlg n :=
  ⟨fun P => f.coeff P + g.coeff P⟩

/-- Negation in `PauliAlg n`. -/
def neg {n : Nat} (f : PauliAlg n) : PauliAlg n :=
  ⟨fun P => -f.coeff P⟩

/-- Subtraction in `PauliAlg n`. -/
def sub {n : Nat} (f g : PauliAlg n) : PauliAlg n :=
  ⟨fun P => f.coeff P - g.coeff P⟩

/-- Non-commutative Pauli convolution multiplication in `PauliAlg n`. -/
def mul {n : Nat} (f g : PauliAlg n) : PauliAlg n :=
  ⟨fun R =>
    ∑ P : PauliString n,
      f.coeff P * g.coeff (pauliStringOpMul P R) *
        (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat⟩

instance {n : Nat} : Zero (PauliAlg n) := ⟨zero⟩
instance {n : Nat} : One (PauliAlg n) := ⟨one⟩
instance {n : Nat} : Add (PauliAlg n) := ⟨add⟩
instance {n : Nat} : Neg (PauliAlg n) := ⟨neg⟩
instance {n : Nat} : Sub (PauliAlg n) := ⟨sub⟩
instance {n : Nat} : Mul (PauliAlg n) := ⟨mul⟩

/-- Coefficient of `0 : PauliAlg n`. -/
@[simp] lemma zero_coeff {n : Nat} (P : PauliString n) : (0 : PauliAlg n).coeff P = 0 := rfl
/-- Coefficient of `f + g`. -/
@[simp] lemma add_coeff {n : Nat} (f g : PauliAlg n) (P : PauliString n) :
    (f + g).coeff P = f.coeff P + g.coeff P := rfl
/-- Coefficient of `-f`. -/
@[simp] lemma neg_coeff {n : Nat} (f : PauliAlg n) (P : PauliString n) :
    (-f).coeff P = -f.coeff P := rfl
/-- Coefficient of `f - g`. -/
@[simp] lemma sub_coeff {n : Nat} (f g : PauliAlg n) (P : PauliString n) :
    (f - g).coeff P = f.coeff P - g.coeff P := rfl
/-- Coefficient of `smul c f`. -/
@[simp] lemma smul_coeff {n : Nat} (c : GaussRat) (f : PauliAlg n) (P : PauliString n) :
    (smul c f).coeff P = c * f.coeff P := rfl
/-- Coefficient of `ratSmul q f`. -/
@[simp] lemma ratSmul_coeff {n : Nat} (q : ℚ) (f : PauliAlg n) (P : PauliString n) :
    (ratSmul q f).coeff P = GaussRat.ofRat q * f.coeff P := rfl
/-- Coefficient of `star f`. -/
@[simp] lemma star_coeff {n : Nat} (f : PauliAlg n) (P : PauliString n) :
    (star f).coeff P = (f.coeff P).conj := rfl
/-- Coefficient of `basis P`. -/
@[simp] lemma basis_coeff {n : Nat} (P Q : PauliString n) :
    (basis P).coeff Q = if Q = P then 1 else 0 := rfl
/-- Coefficient of `1 : PauliAlg n`. -/
@[simp] lemma one_coeff {n : Nat} (P : PauliString n) :
    (1 : PauliAlg n).coeff P = if P = pauliId n then 1 else 0 := rfl

/-- Associativity of Pauli algebra multiplication. -/
theorem mul_assoc_pauli {n : Nat} (f g h : PauliAlg n) : (f * g) * h = f * (g * h) := by
  ext S
  change ∑ Q : PauliString n,
      (∑ P : PauliString n, f.coeff P * g.coeff (pauliStringOpMul P Q) *
        (pauliStringPhase P (pauliStringOpMul P Q)).toGaussRat) *
      h.coeff (pauliStringOpMul Q S) * (pauliStringPhase Q (pauliStringOpMul Q S)).toGaussRat =
    ∑ P : PauliString n,
      f.coeff P * (∑ B : PauliString n, g.coeff B *
        h.coeff (pauliStringOpMul B (pauliStringOpMul P S)) *
        (pauliStringPhase B (pauliStringOpMul B (pauliStringOpMul P S))).toGaussRat) *
      (pauliStringPhase P (pauliStringOpMul P S)).toGaussRat
  conv_lhs =>
    arg 2; ext Q
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  let e : PauliString n ≃ PauliString n :=
    { toFun := fun Q => pauliStringOpMul P Q
      invFun := fun B => pauliStringOpMul P B
      left_inv := fun Q => pauliStringOpMul_cancel_left P Q
      right_inv := fun B => pauliStringOpMul_cancel_left P B }
  refine Fintype.sum_equiv e _ _ fun Q => ?_
  change f.coeff P * g.coeff (pauliStringOpMul P Q) *
      (pauliStringPhase P (pauliStringOpMul P Q)).toGaussRat *
      h.coeff (pauliStringOpMul Q S) * (pauliStringPhase Q (pauliStringOpMul Q S)).toGaussRat =
    f.coeff P * (g.coeff (pauliStringOpMul P Q) *
      h.coeff (pauliStringOpMul (pauliStringOpMul P Q) (pauliStringOpMul P S)) *
      (pauliStringPhase (pauliStringOpMul P Q)
        (pauliStringOpMul (pauliStringOpMul P Q) (pauliStringOpMul P S))).toGaussRat) *
      (pauliStringPhase P (pauliStringOpMul P S)).toGaussRat
  have h1 : pauliStringOpMul (pauliStringOpMul P Q) (pauliStringOpMul P S) =
      pauliStringOpMul Q S := by
    rw [pauliStringOpMul_comm P Q, pauliStringOpMul_assoc, pauliStringOpMul_cancel_left]
  have hph : (pauliStringPhase P (pauliStringOpMul P Q)).toGaussRat *
      (pauliStringPhase Q (pauliStringOpMul Q S)).toGaussRat =
      (pauliStringPhase (pauliStringOpMul P Q) (pauliStringOpMul Q S)).toGaussRat *
      (pauliStringPhase P (pauliStringOpMul P S)).toGaussRat := by
    rw [← Phase4.toGaussRat_mul, ← Phase4.toGaussRat_mul]
    congr 1
    have ha := pauliStringPhase_assoc P (pauliStringOpMul P Q) (pauliStringOpMul Q S)
    have h3 : pauliStringOpMul (pauliStringOpMul P Q) (pauliStringOpMul Q S) =
        pauliStringOpMul P S := by
      rw [pauliStringOpMul_assoc, pauliStringOpMul_cancel_left]
    rwa [pauliStringOpMul_cancel_left, h3] at ha
  rw [h1]
  calc f.coeff P * g.coeff (pauliStringOpMul P Q) *
          (pauliStringPhase P (pauliStringOpMul P Q)).toGaussRat *
          h.coeff (pauliStringOpMul Q S) * (pauliStringPhase Q (pauliStringOpMul Q S)).toGaussRat
      = f.coeff P * g.coeff (pauliStringOpMul P Q) * h.coeff (pauliStringOpMul Q S) *
          ((pauliStringPhase P (pauliStringOpMul P Q)).toGaussRat *
           (pauliStringPhase Q (pauliStringOpMul Q S)).toGaussRat) := by ring
    _ = f.coeff P * g.coeff (pauliStringOpMul P Q) * h.coeff (pauliStringOpMul Q S) *
          ((pauliStringPhase (pauliStringOpMul P Q) (pauliStringOpMul Q S)).toGaussRat *
           (pauliStringPhase P (pauliStringOpMul P S)).toGaussRat) := by rw [hph]
    _ = f.coeff P * (g.coeff (pauliStringOpMul P Q) * h.coeff (pauliStringOpMul Q S) *
          (pauliStringPhase (pauliStringOpMul P Q) (pauliStringOpMul Q S)).toGaussRat) *
          (pauliStringPhase P (pauliStringOpMul P S)).toGaussRat := by ring

/-- `Ring` instance for the `n`-qubit Pauli algebra `PauliAlg n`. -/
instance instRing {n : Nat} : Ring (PauliAlg n) where
  add := add
  add_assoc a b c := by ext P; simp [add_assoc]
  zero := zero
  zero_add a := by ext P; simp
  add_zero a := by ext P; simp
  nsmul := nsmulRec
  neg := neg
  zsmul := zsmulRec
  neg_add_cancel a := by ext P; simp [neg]
  add_comm a b := by ext P; simp [add_comm]
  sub := sub
  sub_eq_add_neg a b := by ext P; simp [neg, sub_eq_add_neg]
  mul := mul
  mul_assoc := mul_assoc_pauli
  one := one
  one_mul a := by
    ext R
    change ∑ P : PauliString n, (if P = pauliId n then 1 else 0) *
      a.coeff (pauliStringOpMul P R) *
      (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat = a.coeff R
    rw [Finset.sum_eq_single (pauliId n)]
    · simp
    · intro P _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    ext R
    change ∑ P : PauliString n, a.coeff P *
      (if pauliStringOpMul P R = pauliId n then 1 else 0) *
      (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat = a.coeff R
    rw [Finset.sum_eq_single R]
    · simp
    · intro P _ hne
      have hne' : pauliStringOpMul P R ≠ pauliId n := by
        intro heq
        have := congrArg (fun X => pauliStringOpMul X R) heq
        simp at this
        exact hne this
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  left_distrib a b c := by
    ext R
    change ∑ P : PauliString n, a.coeff P * (b.coeff _ + c.coeff _) * _ =
      (∑ P : PauliString n, _) + (∑ P : PauliString n, _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => by ring
  right_distrib a b c := by
    ext R
    change ∑ P : PauliString n, (a.coeff P + b.coeff P) * c.coeff _ * _ =
      (∑ P : PauliString n, _) + (∑ P : PauliString n, _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => by ring
  zero_mul a := by ext R; change ∑ P : PauliString n, 0 * _ * _ = 0; simp
  mul_zero a := by ext R; change ∑ P : PauliString n, _ * 0 * _ = 0; simp

/-- `coeff` commutes with finite sums in `PauliAlg n`. -/
lemma coeff_sum {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → PauliAlg n) (P : PauliString n) :
    (∑ i ∈ s, f i).coeff P = ∑ i ∈ s, (f i).coeff P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coeff, ih]

/-- `coeff` commutes with `List.sum` in `PauliAlg n`. -/
lemma coeff_list_sum {n : Nat} (xs : List (PauliAlg n)) (P : PauliString n) :
    xs.sum.coeff P = (xs.map fun f => f.coeff P).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]

/-- Basis expansion of any element of `PauliAlg n`: `f = ∑ P, smul (f.coeff P) (basis P)`. -/
lemma sum_basis_eq {n : Nat} (f : PauliAlg n) :
    ∑ P : PauliString n, smul (f.coeff P) (basis P) = f := by
  ext R
  rw [coeff_sum, Finset.sum_eq_single R]
  · simp
  · intro P _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `star` is an anti-multiplicative involution: `(f * g)^* = g^* * f^*`. -/
theorem star_mul {n : Nat} (f g : PauliAlg n) : star (f * g) = star g * star f := by
  ext R
  change (∑ P : PauliString n, f.coeff P * g.coeff (pauliStringOpMul P R) *
      (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat).conj =
    ∑ Q : PauliString n, (g.coeff Q).conj * (f.coeff (pauliStringOpMul Q R)).conj *
      (pauliStringPhase Q (pauliStringOpMul Q R)).toGaussRat
  rw [GaussRat.conj_sum]
  let e : PauliString n ≃ PauliString n :=
    { toFun := fun P => pauliStringOpMul P R
      invFun := fun Q => pauliStringOpMul Q R
      left_inv := fun P => pauliStringOpMul_cancel_right P R
      right_inv := fun Q => pauliStringOpMul_cancel_right Q R }
  refine Fintype.sum_equiv e _ _ fun P => ?_
  change (f.coeff P * g.coeff (pauliStringOpMul P R) *
      (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat).conj =
    (g.coeff (pauliStringOpMul P R)).conj *
      (f.coeff (pauliStringOpMul (pauliStringOpMul P R) R)).conj *
      (pauliStringPhase (pauliStringOpMul P R) (pauliStringOpMul (pauliStringOpMul P R) R)).toGaussRat
  rw [pauliStringOpMul_cancel_right, GaussRat.conj_mul, GaussRat.conj_mul,
    ← Phase4.toGaussRat_conj, pauliStringPhase_conj_swap]
  ring

/-- `star` is involutive. -/
@[simp] lemma star_star {n : Nat} (f : PauliAlg n) : star (star f) = f := by
  ext P; simp

/-- `star` preserves addition. -/
@[simp] lemma star_add {n : Nat} (f g : PauliAlg n) : star (f + g) = star f + star g := by
  ext P; simp

/-- `star` preserves subtraction. -/
@[simp] lemma star_sub {n : Nat} (f g : PauliAlg n) : star (f - g) = star f - star g := by
  ext P; simp

/-- `star` conjugates scalar multiplication. -/
@[simp] lemma star_smul {n : Nat} (c : GaussRat) (f : PauliAlg n) :
    star (smul c f) = smul c.conj (star f) := by
  ext P; simp

/-- `star` fixes rational scalar multiplication. -/
@[simp] lemma star_ratSmul {n : Nat} (q : ℚ) (f : PauliAlg n) :
    star (ratSmul q f) = ratSmul q (star f) := by
  ext P; simp

/-- Every Pauli basis element is Hermitian (`star (basis P) = basis P`). -/
@[simp] lemma star_basis {n : Nat} (P : PauliString n) : star (basis P) = basis P := by
  ext Q; by_cases h : Q = P <;> simp [h]

/-- `star` fixes `1`. -/
@[simp] lemma star_one {n : Nat} : star (1 : PauliAlg n) = 1 := star_basis (pauliId n)

/-- `star` commutes with finite sums. -/
lemma star_sum {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → PauliAlg n) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  ext P; simp [coeff_sum, GaussRat.conj_sum]

/-- `smul` distributes over addition. -/
lemma smul_add {n : Nat} (c : GaussRat) (f g : PauliAlg n) :
    smul c (f + g) = smul c f + smul c g := by ext P; simp [mul_add]

/-- `smul` distributes over subtraction. -/
lemma smul_sub {n : Nat} (c : GaussRat) (f g : PauliAlg n) :
    smul c (f - g) = smul c f - smul c g := by ext P; simp [mul_sub]

/-- `smul` composes by multiplication. -/
lemma smul_smul {n : Nat} (a b : GaussRat) (f : PauliAlg n) :
    smul a (smul b f) = smul (a * b) f := by ext P; simp [mul_assoc]

/-- `smul 1 f = f`. -/
@[simp] lemma smul_one {n : Nat} (f : PauliAlg n) : smul 1 f = f := by ext P; simp

/-- `smul 0 f = 0`. -/
@[simp] lemma smul_zero_scalar {n : Nat} (f : PauliAlg n) : smul 0 f = 0 := by ext P; simp

/-- `smul` pulls out of the left factor of multiplication. -/
lemma smul_mul {n : Nat} (c : GaussRat) (f g : PauliAlg n) :
    smul c f * g = smul c (f * g) := by
  ext R
  change ∑ P : PauliString n, (c * f.coeff P) * g.coeff _ * _ = c * ∑ P : PauliString n, _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => by ring

/-- `smul` pulls out of the right factor of multiplication. -/
lemma mul_smul {n : Nat} (c : GaussRat) (f g : PauliAlg n) :
    f * smul c g = smul c (f * g) := by
  ext R
  change ∑ P : PauliString n, f.coeff P * (c * g.coeff _) * _ = c * ∑ P : PauliString n, _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => by ring

/-- `smul` commutes with finite sums. -/
lemma smul_sum {n : Nat} {ι : Type*} (c : GaussRat) (s : Finset ι) (f : ι → PauliAlg n) :
    smul c (∑ i ∈ s, f i) = ∑ i ∈ s, smul c (f i) := by
  ext P; simp [coeff_sum, Finset.mul_sum]

/-- `ratSmul` adds in the scalar argument. -/
lemma ratSmul_add_scalar {n : Nat} (a b : ℚ) (f : PauliAlg n) :
    ratSmul (a + b) f = ratSmul a f + ratSmul b f := by
  ext P; simp [ratSmul, add_mul]

/-- `ratSmul` distributes over addition. -/
lemma ratSmul_add {n : Nat} (q : ℚ) (f g : PauliAlg n) :
    ratSmul q (f + g) = ratSmul q f + ratSmul q g := smul_add _ f g

/-- `ratSmul` composes by multiplication. -/
lemma ratSmul_ratSmul {n : Nat} (a b : ℚ) (f : PauliAlg n) :
    ratSmul a (ratSmul b f) = ratSmul (a * b) f := by
  ext P; simp [ratSmul, mul_assoc]

/-- `ratSmul` commutes with finite sums. -/
lemma ratSmul_sum {n : Nat} {ι : Type*} (q : ℚ) (s : Finset ι) (f : ι → PauliAlg n) :
    ratSmul q (∑ i ∈ s, f i) = ∑ i ∈ s, ratSmul q (f i) := smul_sum _ s f

/-- **Exact Pauli Basis Multiplication Law:**
`basis P * basis Q = φ(P, Q) • basis (P ∘ Q)`. -/
theorem basis_mul_basis {n : Nat} (P Q : PauliString n) :
    basis P * basis Q = smul (pauliStringPhase P Q).toGaussRat (basis (pauliStringOpMul P Q)) := by
  ext R
  change ∑ A : PauliString n, (if A = P then 1 else 0) *
      (if pauliStringOpMul A R = Q then 1 else 0) *
      (pauliStringPhase A (pauliStringOpMul A R)).toGaussRat =
    (pauliStringPhase P Q).toGaussRat * (if R = pauliStringOpMul P Q then 1 else 0)
  rw [Finset.sum_eq_single P]
  · by_cases h : R = pauliStringOpMul P Q
    · subst h; simp
    · have h' : pauliStringOpMul P R ≠ Q := by
        intro heq
        have := congrArg (fun X => pauliStringOpMul P X) heq
        simp at this
        exact h this
      simp [h, h']
  · intro A _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every Pauli string is an involution in `PauliAlg n`: `(basis P)^2 = 1`. -/
@[simp] theorem basis_mul_self {n : Nat} (P : PauliString n) : basis P * basis P = 1 := by
  rw [basis_mul_basis, pauliStringOpMul_self, pauliStringPhase_self]
  ext R; simp

/-- **Exact `n`-Qubit Symplectic Commutation / Anticommutation Law:**
`basis P * basis Q = (-1)^{⟨P, Q⟩_ω} • (basis Q * basis P)`. -/
theorem basis_comm_symplectic {n : Nat} (P Q : PauliString n) :
    basis P * basis Q =
      if pauliSymplectic P Q then -(basis Q * basis P) else basis Q * basis P := by
  rw [basis_mul_basis P Q, basis_mul_basis Q P, pauliStringOpMul_comm Q P,
    pauliStringPhase_comm P Q, Phase4.toGaussRat_mul]
  cases pauliSymplectic P Q
  · ext R; simp
  · ext R; by_cases h : R = pauliStringOpMul P Q <;> simp [h]

/-- **Exact Single-Qubit Anticommutation `X_i Z_i = -Z_i X_i` (`basis_single_XZ_anticomm`):**
for EVERY qubit index `i : Fin n`, `X_i * Z_i = -(Z_i * X_i)`. -/
theorem basis_single_XZ_anticomm {n : Nat} (i : Fin n) :
    basis (singlePauli i .X) * basis (singlePauli i .Z) =
      -(basis (singlePauli i .Z) * basis (singlePauli i .X)) := by
  have hsymp : pauliSymplectic (singlePauli i .X) (singlePauli i .Z) = true := by
    unfold pauliSymplectic
    have haux : ∀ xs : List (Fin n), xs.Nodup →
        xs.foldl (fun acc j => xor acc (pauli1Symp (singlePauli i .X j) (singlePauli i .Z j))) false =
        decide (i ∈ xs) := by
      intro xs hnd
      induction xs with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init_pauli _ rest, ih hnd.2]
        by_cases h : a = i
        · subst h
          have hn : decide (a ∈ rest) = false := decide_eq_false hnd.1
          simp [singlePauli, pauli1Symp, hn]
        · simp [singlePauli, h, pauli1Symp, List.mem_cons, Ne.symm h]
    rw [haux (List.finRange n) (List.nodup_finRange n)]
    exact decide_eq_true (List.mem_finRange i)
  rw [basis_comm_symplectic, hsymp]; rfl

/-- Distinct-qubit Pauli operators commute: `i ≠ j → (p_i) * (q_j) = (q_j) * (p_i)`. -/
theorem basis_single_disjoint_comm {n : Nat} {i j : Fin n} (hij : i ≠ j) (p q : Pauli1) :
    basis (singlePauli i p) * basis (singlePauli j q) =
      basis (singlePauli j q) * basis (singlePauli i p) := by
  have hsymp : pauliSymplectic (singlePauli i p) (singlePauli j q) = false := by
    unfold pauliSymplectic
    have hzero : ∀ k : Fin n, pauli1Symp (singlePauli i p k) (singlePauli j q k) = false := by
      intro k
      by_cases hk : k = i
      · subst hk; cases p <;> simp [singlePauli, hij, pauli1Symp]
      · simp [singlePauli, hk, pauli1Symp]
    have haux : ∀ xs : List (Fin n),
        xs.foldl (fun acc k => xor acc (pauli1Symp (singlePauli i p k) (singlePauli j q k))) false =
        false := by
      intro xs; induction xs with
      | nil => rfl
      | cons a rest ih => simp only [List.foldl_cons, hzero a, Bool.false_xor]; exact ih
    exact haux (List.finRange n)
  rw [basis_comm_symplectic, hsymp]; rfl

/-- Normalized tracial state `τ(f) = Re(coeff(f, I^{⊗ n})) : ℚ`. -/
def pauliTrace {n : Nat} (f : PauliAlg n) : ℚ :=
  (f.coeff (pauliId n)).re

/-- **Faithful Parseval Positivity (`pauliTrace_star_mul_self`):**
`τ(f^* f) = ∑_P |f_P|^2 ≥ 0`, with equality iff `f = 0`. -/
theorem pauliTrace_star_mul_self {n : Nat} (f : PauliAlg n) :
    pauliTrace (star f * f) = ∑ P : PauliString n, (f.coeff P).normSq := by
  unfold pauliTrace
  change (∑ P : PauliString n, (f.coeff P).conj * f.coeff (pauliStringOpMul P (pauliId n)) *
      (pauliStringPhase P (pauliStringOpMul P (pauliId n))).toGaussRat).re = _
  rw [GaussRat.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [pauliStringOpMul_id_right, pauliStringPhase_self]
  change ((f.coeff P).conj * f.coeff P * 1).re = (f.coeff P).normSq
  rw [mul_one, GaussRat.conj_mul_self, GaussRat.ofRat_re]

/-- Nonnegativity of `pauliTrace (star f * f)`. -/
theorem pauliTrace_star_mul_self_nonneg {n : Nat} (f : PauliAlg n) :
    0 ≤ pauliTrace (star f * f) := by
  rw [pauliTrace_star_mul_self]
  exact Finset.sum_nonneg fun P _ => GaussRat.normSq_nonneg _

/-- Faithfulness: `τ(f^* f) = 0 ↔ f = 0`. -/
theorem pauliTrace_star_mul_self_eq_zero_iff {n : Nat} (f : PauliAlg n) :
    pauliTrace (star f * f) = 0 ↔ f = 0 := by
  rw [pauliTrace_star_mul_self, Finset.sum_eq_zero_iff_of_nonneg (fun P _ => GaussRat.normSq_nonneg _)]
  constructor
  · intro h; ext P; exact (GaussRat.normSq_eq_zero_iff _).mp (h P (Finset.mem_univ P))
  · rintro rfl P _; simp [GaussRat.normSq]

/-- Traciality: `τ(f * g) = τ(g * f)`. -/
theorem pauliTrace_mul_comm {n : Nat} (f g : PauliAlg n) :
    pauliTrace (f * g) = pauliTrace (g * f) := by
  unfold pauliTrace
  change (∑ P : PauliString n, f.coeff P * g.coeff (pauliStringOpMul P (pauliId n)) *
      (pauliStringPhase P (pauliStringOpMul P (pauliId n))).toGaussRat).re =
    (∑ P : PauliString n, g.coeff P * f.coeff (pauliStringOpMul P (pauliId n)) *
      (pauliStringPhase P (pauliStringOpMul P (pauliId n))).toGaussRat).re
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [pauliStringOpMul_id_right, pauliStringPhase_self]
  ring

end PauliAlg

/-! ## Section 3: Pauli `ncSoS` Certificates, Duality, & Quantum Kikuchi Matrix (`arXiv:2511.02264`) -/

/-- Degree (locality) bound `pauliDegLe d f`: every Pauli string with nonzero coefficient in `f`
has weight `≤ d`. -/
def pauliDegLe {n : Nat} (d : Nat) (f : PauliAlg n) : Prop :=
  ∀ P : PauliString n, d < pauliWeight P → f.coeff P = 0

/-- `basis P` has degree `≤ d` whenever `pauliWeight P ≤ d`. -/
lemma pauliDegLe_basis {n : Nat} {d : Nat} {P : PauliString n} (h : pauliWeight P ≤ d) :
    pauliDegLe d (PauliAlg.basis P) := by
  intro Q hQ
  have hne : Q ≠ P := fun heq => by subst heq; omega
  simp [hne]

/-- `pauliDegLe` is preserved by addition. -/
lemma pauliDegLe_add {n : Nat} {d : Nat} {f g : PauliAlg n}
    (hf : pauliDegLe d f) (hg : pauliDegLe d g) : pauliDegLe d (f + g) := by
  intro P hP; simp [hf P hP, hg P hP]

/-- `pauliDegLe` is preserved by subtraction. -/
lemma pauliDegLe_sub {n : Nat} {d : Nat} {f g : PauliAlg n}
    (hf : pauliDegLe d f) (hg : pauliDegLe d g) : pauliDegLe d (f - g) := by
  intro P hP; simp [hf P hP, hg P hP]

/-- `pauliDegLe` is preserved by scalar multiplication. -/
lemma pauliDegLe_smul {n : Nat} {d : Nat} (c : GaussRat) {f : PauliAlg n}
    (hf : pauliDegLe d f) : pauliDegLe d (PauliAlg.smul c f) := by
  intro P hP; simp [hf P hP]

/-- `pauliDegLe` is preserved by finite sums. -/
lemma pauliDegLe_sum {n : Nat} {d : Nat} {ι : Type*} (s : Finset ι) (f : ι → PauliAlg n)
    (hf : ∀ i ∈ s, pauliDegLe d (f i)) : pauliDegLe d (∑ i ∈ s, f i) := by
  intro P hP
  rw [PauliAlg.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi P hP

/-- **Degree-`2d` Pauli `ncSoS` Upper-Bound Certificate (`PauliNCSosCert n d H lam`):**
certifies `H ⪯ lam • I` in the `n`-qubit Pauli `*-algebra` via weighted Hermitian squares
`lam • 1 - H = ∑_j c_j • (f_j^* * f_j)` with `c_j ≥ 0` and `deg(f_j) ≤ d`. -/
structure PauliNCSosCert (n d : Nat) (H : PauliAlg n) (lam : ℚ) where
  -- Weighted square terms `(c_j, f_j)`.
  terms : List (ℚ × PauliAlg n)
  -- Every weight `c_j` is nonnegative.
  weights_nonneg : ∀ t ∈ terms, 0 ≤ t.1
  -- Every polynomial `f_j` has Pauli locality/degree `≤ d`.
  deg_le : ∀ t ∈ terms, pauliDegLe d t.2
  -- Exact algebraic identity `lam • 1 - H = ∑ c_j • (f_j^* * f_j)` in `PauliAlg n`.
  cert_eq : PauliAlg.ratSmul lam 1 - H =
    (terms.map fun t => PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).sum

/-- **Degree-`2d` Pauli `ncSoS` Pseudo-Expectation (`PauliPseudoExpectation n d`):**
a normalized `ℚ`-linear functional on `PauliAlg n` nonnegative on all degree-`≤ d` squares `f^* f`. -/
structure PauliPseudoExpectation (n d : Nat) where
  -- Evaluation map `L : PauliAlg n → ℚ`.
  eval : PauliAlg n → ℚ
  -- Additivity `L(f + g) = L(f) + L(g)`.
  eval_add : ∀ f g, eval (f + g) = eval f + eval g
  -- Rational homogeneity `L(q • f) = q * L(f)`.
  eval_ratSmul : ∀ (q : ℚ) (f : PauliAlg n), eval (PauliAlg.ratSmul q f) = q * eval f
  -- Normalization `L(1) = 1`.
  eval_one : eval 1 = 1
  -- Positivity on all degree-`≤ d` Pauli Hermitian squares `L(f^* f) ≥ 0`.
  eval_sq_nonneg : ∀ f, pauliDegLe d f → 0 ≤ eval (PauliAlg.star f * f)

/-- Helper: `L(0) = 0` for any `PauliPseudoExpectation`. -/
lemma PauliPseudoExpectation.eval_zero {n d : Nat} (L : PauliPseudoExpectation n d) :
    L.eval 0 = 0 := by
  have h := L.eval_ratSmul 0 0
  have h0 : PauliAlg.ratSmul 0 (0 : PauliAlg n) = 0 := by ext P; simp
  rw [h0, zero_mul] at h
  exact h

/-- Helper: `L(f - g) = L(f) - L(g)` for any `PauliPseudoExpectation`. -/
lemma PauliPseudoExpectation.eval_sub {n d : Nat} (L : PauliPseudoExpectation n d)
    (f g : PauliAlg n) : L.eval (f - g) = L.eval f - L.eval g := by
  have h := L.eval_add (f - g) g
  rw [sub_add_cancel] at h
  linarith

/-- Helper: `L` commutes with `List.sum`. -/
lemma PauliPseudoExpectation.eval_list_sum {n d : Nat} (L : PauliPseudoExpectation n d) :
    ∀ xs : List (PauliAlg n), L.eval xs.sum = (xs.map L.eval).sum
  | [] => by simp [L.eval_zero]
  | x :: rest => by simp [L.eval_add, eval_list_sum L rest]

/-- **Unconditional Pauli `ncSoS` Soundness / Duality (`pauliNCSos_sound`):**
every degree-`2d` `PauliNCSosCert n d H lam` bounds `L.eval H ≤ lam` for every degree-`2d`
`PauliPseudoExpectation n d`. -/
theorem pauliNCSos_sound {n d : Nat} {H : PauliAlg n} {lam : ℚ}
    (cert : PauliNCSosCert n d H lam) (L : PauliPseudoExpectation n d) :
    L.eval H ≤ lam := by
  have hL := congrArg L.eval cert.cert_eq
  rw [L.eval_sub, L.eval_ratSmul, L.eval_one, mul_one, L.eval_list_sum] at hL
  have hnonneg : 0 ≤ ((cert.terms.map fun t =>
      PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).map L.eval).sum := by
    have haux : ∀ ts : List (ℚ × PauliAlg n),
        (∀ t ∈ ts, 0 ≤ t.1) → (∀ t ∈ ts, pauliDegLe d t.2) →
        0 ≤ ((ts.map fun t => PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).map L.eval).sum := by
      intro ts hnn hdg
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, L.eval_ratSmul]
        have h1 : 0 ≤ t.1 * L.eval (PauliAlg.star t.2 * t.2) :=
          mul_nonneg (hnn t List.mem_cons_self) (L.eval_sq_nonneg t.2 (hdg t List.mem_cons_self))
        have h2 := ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
          (fun x hx => hdg x (List.mem_cons_of_mem _ hx))
        linarith
    exact haux cert.terms cert.weights_nonneg cert.deg_le
  linarith

/-- **Pauli `ncSoS` Lower Bound from Pseudo-Expectation (`pauliNCSos_empty_of_pseudoExpectation`):**
if `lam < L.eval H` for a degree-`2d` `PauliPseudoExpectation`, then NO degree-`2d`
`PauliNCSosCert n d H lam` exists. -/
theorem pauliNCSos_empty_of_pseudoExpectation {n d : Nat} {H : PauliAlg n} {lam : ℚ}
    (L : PauliPseudoExpectation n d) (hgt : lam < L.eval H) :
    IsEmpty (PauliNCSosCert n d H lam) :=
  ⟨fun cert => not_le_of_gt hgt (pauliNCSos_sound cert L)⟩

/-! ### Quantum Kikuchi Matrix `K_ℓ(H)` & Exact Spectral-to-`ncSoS` Theorems (`arXiv:2511.02264`) -/

/-- Index set of the level-`ℓ` Quantum Kikuchi Matrix: weight-`ℓ` `n`-qubit Pauli strings. -/
abbrev KikuchiIdx (n ℓ : Nat) := { U : PauliString n // pauliWeight U = ℓ }

/-- **Quantum Kikuchi Matrix Entry (`kikuchiEntry H U V`):**
for an `n`-qubit Pauli Hamiltonian `H` and weight-`ℓ` Pauli strings `U, V`, defines
`K_ℓ(H)_{U, V} := H(U ∘ V) · φ(U, V) ∈ ℚ[i]`. -/
def kikuchiEntry {n ℓ : Nat} (H : PauliAlg n) (U V : KikuchiIdx n ℓ) : GaussRat :=
  H.coeff (pauliStringOpMul U.val V.val) * (pauliStringPhase U.val V.val).toGaussRat

/-- **Hermiticity of the Quantum Kikuchi Matrix (`kikuchiEntry_hermitian`):**
whenever `H` is Hermitian (`star H = H`), `K_ℓ(H)_{V, U}^* = K_ℓ(H)_{U, V}`. -/
theorem kikuchiEntry_hermitian {n ℓ : Nat} {H : PauliAlg n} (hH : PauliAlg.star H = H)
    (U V : KikuchiIdx n ℓ) :
    (kikuchiEntry H V U).conj = kikuchiEntry H U V := by
  unfold kikuchiEntry
  rw [GaussRat.conj_mul, ← Phase4.toGaussRat_conj, pauliStringPhase_conj_swap,
    pauliStringOpMul_comm V.val U.val]
  have hcoeff : (H.coeff (pauliStringOpMul U.val V.val)).conj = H.coeff (pauliStringOpMul U.val V.val) := by
    have := congrArg (fun f : PauliAlg n => f.coeff (pauliStringOpMul U.val V.val)) hH
    simpa using this
  rw [hcoeff]

/-- Exact Kikuchi multiplicity `N_ℓ(P) := #{ (U, V) ∈ KikuchiIdx n ℓ × KikuchiIdx n ℓ | U ∘ V = P }`. -/
def kikuchiMult (n ℓ : Nat) (P : PauliString n) : Nat :=
  (Finset.univ.filter fun p : KikuchiIdx n ℓ × KikuchiIdx n ℓ =>
    pauliStringOpMul p.1.val p.2.val = P).card

/-- Canonical Pauli string of weight `k` (`Z` on indices `< k`, `I` elsewhere). -/
def canonicalPauli (n k : Nat) : PauliString n :=
  fun i => if i.val < k then .Z else .I

/-- Uniform Kikuchi multiplicity `N(n, k, ℓ) := kikuchiMult n ℓ (canonicalPauli n k)`. -/
def kikuchiMultUniform (n k ℓ : Nat) : Nat :=
  kikuchiMult n ℓ (canonicalPauli n k)

/-- Weight of `canonicalPauli n k` is `k` whenever `k ≤ n`. -/
lemma pauliWeight_canonicalPauli {n k : Nat} (hk : k ≤ n) :
    pauliWeight (canonicalPauli n k) = k := by
  unfold pauliWeight canonicalPauli
  have hcard : (Finset.univ.filter fun i : Fin n => (if i.val < k then Pauli1.Z else .I) ≠ .I) =
      Finset.univ.filter fun i : Fin n => i.val < k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  rw [hcard]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < k).card = (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun (i : Fin n) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (Fin.mk.inj hab))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
  simpa using hbij

/-- Single-qubit Pauli swap automorphism fixing `.I` and swapping two non-identity Paulis `a ↔ b`. -/
private def pauli1Swap (a b : Pauli1) : Pauli1 → Pauli1 :=
  fun x => if x = a then b else if x = b then a else x

/-- `pauli1Swap a b` is an involution fixing `.I` and preserving `pauli1Mul.2` whenever `a, b ≠ .I`. -/
private lemma pauli1Swap_props {a b : Pauli1} (ha : a ≠ .I) (hb : b ≠ .I) :
    (∀ x, pauli1Swap a b (pauli1Swap a b x) = x) ∧
    (pauli1Swap a b .I = .I) ∧
    (pauli1Swap a b a = b) ∧
    (∀ x, pauli1Swap a b x = .I ↔ x = .I) ∧
    (∀ x y, pauli1Swap a b (pauli1Mul x y).2 = (pauli1Mul (pauli1Swap a b x) (pauli1Swap a b y)).2) := by
  cases a <;> cases b
  all_goals first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | refine ⟨fun x => by cases x <;> rfl, rfl, rfl, fun x => by cases x <;> decide,
        fun x y => by cases x <;> cases y <;> rfl⟩

/-- Auxiliary: construct an `Equiv.Perm (Fin n)` mapping the non-`I` support of `P` onto that of `Q`. -/
private lemma exists_support_perm {n : Nat} {P Q : PauliString n}
    (hwt : pauliWeight P = pauliWeight Q) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (P i ≠ .I ↔ Q (σ i) ≠ .I) := by
  classical
  let SP : Finset (Fin n) := Finset.univ.filter fun i => P i ≠ .I
  let SQ : Finset (Fin n) := Finset.univ.filter fun i => Q i ≠ .I
  have hcard : SP.card = SQ.card := hwt
  have hcardC : SPᶜ.card = SQᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 : SP ≃ SQ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let e2 : (SPᶜ : Finset (Fin n)) ≃ (SQᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcardC])
  let f : Fin n → Fin n := fun i =>
    if h : i ∈ SP then (e1 ⟨i, h⟩).val else (e2 ⟨i, Finset.mem_compl.mpr h⟩).val
  let g : Fin n → Fin n := fun j =>
    if h : j ∈ SQ then (e1.symm ⟨j, h⟩).val else (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).val
  have hfg : ∀ i, g (f i) = i := by
    intro i; dsimp only [f, g]
    split_ifs with h1 h2 h3
    · simp
    · exact absurd (e1 ⟨i, h1⟩).2 h2
    · exact absurd h3 (Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h1⟩).2)
    · simp
  have hgf : ∀ j, f (g j) = j := by
    intro j; dsimp only [f, g]
    split_ifs with h1 h2 h3
    · simp
    · exact absurd (e1.symm ⟨j, h1⟩).2 h2
    · exact absurd h3 (Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr h1⟩).2)
    · simp
  refine ⟨⟨f, g, hfg, hgf⟩, fun i => ?_⟩
  change P i ≠ .I ↔ Q (f i) ≠ .I
  have hP : P i ≠ .I ↔ i ∈ SP := by simp [SP]
  have hQ : Q (f i) ≠ .I ↔ f i ∈ SQ := by simp [SQ]
  rw [hP, hQ]
  dsimp only [f]
  split_ifs with h
  · exact ⟨fun _ => (e1 ⟨i, h⟩).2, fun _ => h⟩
  · exact ⟨fun hi => absurd hi h, fun hq => absurd hq (Finset.mem_compl.mp (e2 _).2)⟩

/-- **Weight-Uniformity of Quantum Kikuchi Multiplicity (`kikuchiMult_eq_of_weight_eq`):**
for any two `n`-qubit Pauli strings `P, Q` of identical weight, `kikuchiMult n ℓ P = kikuchiMult n ℓ Q`. -/
theorem kikuchiMult_eq_of_weight_eq {n ℓ : Nat} {P Q : PauliString n}
    (hwt : pauliWeight P = pauliWeight Q) :
    kikuchiMult n ℓ P = kikuchiMult n ℓ Q := by
  obtain ⟨σ, hσ⟩ := exists_support_perm hwt
  let τ : Fin n → Pauli1 → Pauli1 := fun i x =>
    if P i = .I then x else pauli1Swap (P i) (Q (σ i)) x
  have hτ : ∀ i,
      (∀ x, τ i (τ i x) = x) ∧
      (∀ x, τ i x = .I ↔ x = .I) ∧
      (τ i (P i) = Q (σ i)) ∧
      (∀ x y, τ i (pauli1Mul x y).2 = (pauli1Mul (τ i x) (τ i y)).2) := by
    intro i
    dsimp only [τ]
    by_cases hP : P i = .I
    · have hQ : Q (σ i) = .I := by
        by_contra hne
        exact ((hσ i).mpr hne) hP
      refine ⟨fun _ => by simp [hP], fun _ => by simp [hP], by simp [hP, hQ],
        fun _ _ => by simp [hP]⟩
    · have hQ : Q (σ i) ≠ .I := (hσ i).mp hP
      obtain ⟨hinv, _, hmap, hI, hmul⟩ := pauli1Swap_props hP hQ
      refine ⟨fun x => by simp [hP, hinv], fun x => by simp [hP, hI], by simp [hP, hmap],
        fun x y => by simp [hP, hmul]⟩
  let Φ : PauliString n → PauliString n := fun U j => τ (σ.symm j) (U (σ.symm j))
  let Ψ : PauliString n → PauliString n := fun V i => τ i (V (σ i))
  have hΦΨ : ∀ U, Ψ (Φ U) = U := by
    intro U; funext i; dsimp only [Φ, Ψ]; simp [(hτ i).1]
  have hΨΦ : ∀ V, Φ (Ψ V) = V := by
    intro V; funext j; dsimp only [Φ, Ψ]; simp [(hτ (σ.symm j)).1]
  have hΦ_wt : ∀ U, pauliWeight (Φ U) = pauliWeight U := by
    intro U
    unfold pauliWeight
    refine Finset.card_bij (fun (j : Fin n) _ => σ.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ] at hj ⊢
      exact fun h0 => hj (((hτ (σ.symm j)).2.1 _).mpr h0)
    · intro a _ b _ hab; exact σ.symm.injective hab
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply i⟩
      dsimp only [Φ]; rw [σ.symm_apply_apply]
      exact fun h0 => hi (((hτ i).2.1 _).mp h0)
  have hΦ_mul : ∀ U V, Φ (pauliStringOpMul U V) = pauliStringOpMul (Φ U) (Φ V) := by
    intro U V; funext j; exact (hτ (σ.symm j)).2.2.2 _ _
  have hΦ_P : Φ P = Q := by
    funext j; dsimp only [Φ]; rw [(hτ (σ.symm j)).2.2.1, σ.apply_symm_apply]
  unfold kikuchiMult
  refine Finset.card_bij
    (fun (p : KikuchiIdx n ℓ × KikuchiIdx n ℓ) _ =>
      (⟨Φ p.1.val, by rw [hΦ_wt, p.1.property]⟩, ⟨Φ p.2.val, by rw [hΦ_wt, p.2.property]⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hΦ_mul, hp, hΦ_P]
  · intro p₁ _ p₂ _ heq
    have h1 : Φ p₁.1.val = Φ p₂.1.val := congrArg (fun x => x.1.val) heq
    have h2 : Φ p₁.2.val = Φ p₂.2.val := congrArg (fun x => x.2.val) heq
    have h1' : p₁.1.val = p₂.1.val := by
      have := congrArg Ψ h1; rwa [hΦΨ, hΦΨ] at this
    have h2' : p₁.2.val = p₂.2.val := by
      have := congrArg Ψ h2; rwa [hΦΨ, hΦΨ] at this
    exact Prod.ext (Subtype.ext h1') (Subtype.ext h2')
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hΨ_wt : ∀ V, pauliWeight (Ψ V) = pauliWeight V := fun V => by
      rw [← hΦ_wt (Ψ V), hΨΦ]
    let p : KikuchiIdx n ℓ × KikuchiIdx n ℓ :=
      (⟨Ψ q.1.val, by rw [hΨ_wt, q.1.property]⟩, ⟨Ψ q.2.val, by rw [hΨ_wt, q.2.property]⟩)
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hmul : Φ (pauliStringOpMul (Ψ q.1.val) (Ψ q.2.val)) = Φ P := by
        rw [hΦ_mul, hΨΦ, hΨΦ, hq, hΦ_P]
      have := congrArg Ψ hmul; rwa [hΦΨ, hΦΨ] at this
    · exact Prod.ext (Subtype.ext (hΨΦ _)) (Subtype.ext (hΨΦ _))

/-- A Pauli Hamiltonian `H` is `k`-homogeneous if every nonzero term has weight exactly `k`. -/
def IsKHomogeneous {n : Nat} (k : Nat) (H : PauliAlg n) : Prop :=
  ∀ P : PauliString n, H.coeff P ≠ 0 → pauliWeight P = k

/-- **Exact Quantum Kikuchi Algebraic Identity (`kikuchi_sum_eq_mult_mul_H`):**
for every `k`-homogeneous Hermitian Pauli Hamiltonian `H` (`k ≤ n`) and every Kikuchi level `ℓ`,
`∑_{U, V ∈ KikuchiIdx n ℓ} K_ℓ(H)_{U, V}^* • (U * V) = N(n, k, ℓ) • H` holds identically in
`PauliAlg n`! -/
theorem kikuchi_sum_eq_mult_mul_H {n k ℓ : Nat} (hk : k ≤ n) {H : PauliAlg n}
    (hH : PauliAlg.star H = H) (hhom : IsKHomogeneous k H) :
    ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
        PauliAlg.smul (kikuchiEntry H U V).conj (PauliAlg.basis U.val * PauliAlg.basis V.val) =
      PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ) H := by
  ext P
  rw [PauliAlg.coeff_sum]
  have hinner : ∀ U : KikuchiIdx n ℓ,
      (∑ V : KikuchiIdx n ℓ,
        PauliAlg.smul (kikuchiEntry H U V).conj (PauliAlg.basis U.val * PauliAlg.basis V.val)).coeff P =
      ∑ V : KikuchiIdx n ℓ,
        if pauliStringOpMul U.val V.val = P then H.coeff P else 0 := by
    intro U
    rw [PauliAlg.coeff_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [PauliAlg.basis_mul_basis, PauliAlg.smul_smul, PauliAlg.smul_coeff, PauliAlg.basis_coeff]
    unfold kikuchiEntry
    rw [GaussRat.conj_mul, mul_assoc (H.coeff _).conj, Phase4.toGaussRat_conj_mul_self, mul_one]
    by_cases heq : pauliStringOpMul U.val V.val = P
    · have hcoeff : (H.coeff P).conj = H.coeff P := by
        have := congrArg (fun f : PauliAlg n => f.coeff P) hH
        simpa using this
      simp [heq, hcoeff]
    · simp [heq, Ne.symm heq]
  simp_rw [hinner]
  have hprod : (∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
      if pauliStringOpMul U.val V.val = P then H.coeff P else 0) =
    (kikuchiMult n ℓ P : GaussRat) * H.coeff P := by
    rw [← Fintype.sum_prod_type']
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hprod, PauliAlg.ratSmul_coeff, GaussRat.ofRat_natCast]
  by_cases h0 : H.coeff P = 0
  · simp [h0]
  · have hwt : pauliWeight P = pauliWeight (canonicalPauli n k) := by
      rw [hhom P h0, pauliWeight_canonicalPauli hk]
    rw [kikuchiMultUniform, kikuchiMult_eq_of_weight_eq hwt]

/-- **Kocurek–Nirkhe Quantum Kikuchi Spectral-Gram-to-`ncSoS` Theorem (`kikuchi_gram_to_ncSoS_cert`):**
if `B • I - K_ℓ(H)^*` admits a weighted Hermitian Gram factorization
`B δ_{U,V} - K_ℓ(H)_{U,V}^* = ∑_r c_r v_r(U)^* v_r(V)` (`c_r ≥ 0`) and `0 < N(n, k, ℓ)`, then
`H ⪯ (B · |KikuchiIdx n ℓ| / N(n, k, ℓ)) • I` is certified by an explicit degree-`2ℓ`
`PauliNCSosCert`! -/
def kikuchi_gram_to_ncSoS_cert {n k ℓ : Nat} (hk : k ≤ n) {H : PauliAlg n}
    (hH : PauliAlg.star H = H) (hhom : IsKHomogeneous k H)
    (hN : 0 < kikuchiMultUniform n k ℓ) (B : ℚ)
    (gram : List (ℚ × (KikuchiIdx n ℓ → GaussRat)))
    (hgram_nn : ∀ t ∈ gram, 0 ≤ t.1)
    (hgram_eq : ∀ U V : KikuchiIdx n ℓ,
      (if U = V then GaussRat.ofRat B else 0) - (kikuchiEntry H U V).conj =
        (gram.map fun t => GaussRat.ofRat t.1 * (t.2 U).conj * t.2 V).sum) :
    PauliNCSosCert n ℓ H
      (B * (Fintype.card (KikuchiIdx n ℓ) : ℚ) / (kikuchiMultUniform n k ℓ : ℚ)) where
  terms := gram.map fun t =>
    (t.1 / (kikuchiMultUniform n k ℓ : ℚ),
      ∑ U : KikuchiIdx n ℓ, PauliAlg.smul (t.2 U) (PauliAlg.basis U.val))
  weights_nonneg := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact div_nonneg (hgram_nn t ht) (Nat.cast_nonneg _)
  deg_le := fun s hs => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    exact pauliDegLe_sum Finset.univ _ fun U _ =>
      pauliDegLe_smul _ (pauliDegLe_basis (le_of_eq U.property))
  cert_eq := by
    have hNq : (kikuchiMultUniform n k ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hterm : ∀ v : KikuchiIdx n ℓ → GaussRat,
        PauliAlg.star (∑ U : KikuchiIdx n ℓ, PauliAlg.smul (v U) (PauliAlg.basis U.val)) *
          (∑ V : KikuchiIdx n ℓ, PauliAlg.smul (v V) (PauliAlg.basis V.val)) =
        ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
          PauliAlg.smul ((v U).conj * v V) (PauliAlg.basis U.val * PauliAlg.basis V.val) := by
      intro v
      rw [PauliAlg.star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [PauliAlg.star_smul, PauliAlg.star_basis, PauliAlg.smul_mul, PauliAlg.mul_smul,
        PauliAlg.smul_smul]
    have hsum_gram :
        (gram.map fun t =>
          PauliAlg.ratSmul t.1
            (PauliAlg.star (∑ U : KikuchiIdx n ℓ, PauliAlg.smul (t.2 U) (PauliAlg.basis U.val)) *
              (∑ V : KikuchiIdx n ℓ, PauliAlg.smul (t.2 V) (PauliAlg.basis V.val)))).sum =
        ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
          PauliAlg.smul ((gram.map fun t => GaussRat.ofRat t.1 * (t.2 U).conj * t.2 V).sum)
            (PauliAlg.basis U.val * PauliAlg.basis V.val) := by
      clear hgram_nn hgram_eq
      induction gram with
      | nil =>
        simp only [List.map_nil, List.sum_nil, PauliAlg.smul_zero_scalar, Finset.sum_const_zero]
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, hterm t.2, PauliAlg.ratSmul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun V _ => ?_
        rw [PauliAlg.ratSmul, PauliAlg.smul_smul]
        ext P; simp only [PauliAlg.add_coeff, PauliAlg.smul_coeff]; ring
    have hscaled_lhs :
        PauliAlg.ratSmul (B * (Fintype.card (KikuchiIdx n ℓ) : ℚ)) (1 : PauliAlg n) -
          PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ) H =
        ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
          PauliAlg.smul ((if U = V then GaussRat.ofRat B else 0) - (kikuchiEntry H U V).conj)
            (PauliAlg.basis U.val * PauliAlg.basis V.val) := by
      rw [← kikuchi_sum_eq_mult_mul_H hk hH hhom]
      have hdiag :
          ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
            PauliAlg.smul (if U = V then GaussRat.ofRat B else 0)
              (PauliAlg.basis U.val * PauliAlg.basis V.val) =
          PauliAlg.ratSmul (B * (Fintype.card (KikuchiIdx n ℓ) : ℚ)) (1 : PauliAlg n) := by
        have hrow : ∀ U : KikuchiIdx n ℓ,
            ∑ V : KikuchiIdx n ℓ,
              PauliAlg.smul (if U = V then GaussRat.ofRat B else 0)
                (PauliAlg.basis U.val * PauliAlg.basis V.val) =
            PauliAlg.ratSmul B (1 : PauliAlg n) := by
          intro U
          rw [Finset.sum_eq_single U]
          · simp [PauliAlg.ratSmul]
          · intro V _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hrow, Finset.sum_const, Finset.card_univ]
        ext P
        have hns : ∀ (m : Nat) (x : PauliAlg n), (m • x).coeff P = (m : GaussRat) * x.coeff P := by
          intro m x; induction m with
          | zero => simp
          | succ m ihm =>
            simp only [succ_nsmul, PauliAlg.add_coeff, ihm, Nat.cast_succ]
            ring
        rw [hns, PauliAlg.ratSmul_coeff, PauliAlg.ratSmul_coeff, GaussRat.ofRat_mul,
          GaussRat.ofRat_natCast]
        ring
      rw [← hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun V _ => ?_
      ext P; simp only [PauliAlg.sub_coeff, PauliAlg.smul_coeff]; ring
    have hmap_scale :
        ((gram.map fun t =>
          (t.1 / (kikuchiMultUniform n k ℓ : ℚ),
            ∑ U : KikuchiIdx n ℓ, PauliAlg.smul (t.2 U) (PauliAlg.basis U.val))).map
          fun t => PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).sum =
        PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ)⁻¹
          ((gram.map fun t =>
            PauliAlg.ratSmul t.1
              (PauliAlg.star (∑ U : KikuchiIdx n ℓ, PauliAlg.smul (t.2 U) (PauliAlg.basis U.val)) *
                (∑ V : KikuchiIdx n ℓ, PauliAlg.smul (t.2 V) (PauliAlg.basis V.val)))).sum) := by
      have haux : ∀ gs : List (ℚ × (KikuchiIdx n ℓ → GaussRat)),
          ((gs.map fun t =>
            (t.1 / (kikuchiMultUniform n k ℓ : ℚ),
              ∑ U : KikuchiIdx n ℓ, PauliAlg.smul (t.2 U) (PauliAlg.basis U.val))).map
            fun t => PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).sum =
          PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ)⁻¹
            ((gs.map fun t =>
              PauliAlg.ratSmul t.1
                (PauliAlg.star (∑ U : KikuchiIdx n ℓ, PauliAlg.smul (t.2 U) (PauliAlg.basis U.val)) *
                  (∑ V : KikuchiIdx n ℓ, PauliAlg.smul (t.2 V) (PauliAlg.basis V.val)))).sum) := by
        intro gs; induction gs with
        | nil => ext P; simp
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons, ih, PauliAlg.ratSmul_add,
            PauliAlg.ratSmul_ratSmul]
          congr 1; ext P; simp [div_eq_inv_mul]
      exact haux gram
    rw [hmap_scale, hsum_gram]
    have hcongr :
        (∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
          PauliAlg.smul ((gram.map fun t => GaussRat.ofRat t.1 * (t.2 U).conj * t.2 V).sum)
            (PauliAlg.basis U.val * PauliAlg.basis V.val)) =
        PauliAlg.ratSmul (B * (Fintype.card (KikuchiIdx n ℓ) : ℚ)) (1 : PauliAlg n) -
          PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ) H := by
      rw [hscaled_lhs]
      refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
      rw [hgram_eq U V]
    rw [hcongr]
    ext P
    simp only [PauliAlg.sub_coeff, PauliAlg.ratSmul_coeff]
    have h1 : (kikuchiMultUniform n k ℓ : ℚ)⁻¹ * (B * (Fintype.card (KikuchiIdx n ℓ) : ℚ)) =
        B * (Fintype.card (KikuchiIdx n ℓ) : ℚ) / (kikuchiMultUniform n k ℓ : ℚ) := by
      rw [div_eq_inv_mul]
    have h2 : (kikuchiMultUniform n k ℓ : ℚ)⁻¹ * (kikuchiMultUniform n k ℓ : ℚ) = 1 :=
      inv_mul_cancel₀ hNq
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← GaussRat.ofRat_mul, ← GaussRat.ofRat_mul, h1, h2]
    simp

/-- Exact 2-square Pauli `ncSoS` domination of any pair `(U, V)` with Gaussian-rational weight `z`:
`2 * z.l1Norm • 1 - z^* (U * V) - z (V * U) = |a| • (U - s_a V)^*(U - s_a V) + |b| • (U + i s_b V)^*(U + i s_b V)`. -/
lemma pauli_pair_l1_ncSoS_identity {n : Nat} (U V : PauliString n) (z : GaussRat) :
    PauliAlg.ratSmul (2 * z.l1Norm) (1 : PauliAlg n) -
      PauliAlg.smul z.conj (PauliAlg.basis U * PauliAlg.basis V) -
      PauliAlg.smul z (PauliAlg.basis V * PauliAlg.basis U) =
    PauliAlg.ratSmul (ratAbs z.re)
        (PauliAlg.star (PauliAlg.basis U - PauliAlg.ratSmul (ratSign z.re) (PauliAlg.basis V)) *
          (PauliAlg.basis U - PauliAlg.ratSmul (ratSign z.re) (PauliAlg.basis V))) +
      PauliAlg.ratSmul (ratAbs z.im)
        (PauliAlg.star (PauliAlg.basis U + PauliAlg.smul ⟨0, ratSign z.im⟩ (PauliAlg.basis V)) *
          (PauliAlg.basis U + PauliAlg.smul ⟨0, ratSign z.im⟩ (PauliAlg.basis V))) := by
  let bU := PauliAlg.basis U
  let bV := PauliAlg.basis V
  let sa := ratSign z.re
  let sb := ratSign z.im
  have hsa2 : sa * sa = 1 := ratSign_mul_self z.re
  have hsb2 : sb * sb = 1 := ratSign_mul_self z.im
  have ha : ratAbs z.re * sa = z.re := ratAbs_mul_ratSign z.re
  have hb : ratAbs z.im * sb = z.im := ratAbs_mul_ratSign z.im
  have h1 : PauliAlg.star (bU - PauliAlg.ratSmul sa bV) * (bU - PauliAlg.ratSmul sa bV) =
      PauliAlg.ratSmul 2 1 - PauliAlg.ratSmul sa (bU * bV) - PauliAlg.ratSmul sa (bV * bU) := by
    rw [PauliAlg.star_sub, PauliAlg.star_basis, PauliAlg.star_ratSmul, PauliAlg.star_basis,
      PauliAlg.ratSmul, sub_mul, mul_sub, mul_sub, PauliAlg.basis_mul_self, PauliAlg.mul_smul,
      PauliAlg.smul_mul, PauliAlg.mul_smul, PauliAlg.smul_mul, PauliAlg.smul_smul,
      PauliAlg.basis_mul_self]
    ext P
    simp only [PauliAlg.sub_coeff, PauliAlg.ratSmul_coeff, PauliAlg.smul_coeff, ← GaussRat.ofRat_mul,
      hsa2, GaussRat.ofRat_one, one_mul]
    have h2 : GaussRat.ofRat 2 = (1 : GaussRat) + 1 := by
      rw [← GaussRat.ofRat_one, ← GaussRat.ofRat_add]; norm_num
    rw [h2]; ring
  have h2 : PauliAlg.star (bU + PauliAlg.smul ⟨0, sb⟩ bV) * (bU + PauliAlg.smul ⟨0, sb⟩ bV) =
      PauliAlg.ratSmul 2 1 + PauliAlg.smul ⟨0, sb⟩ (bU * bV) + PauliAlg.smul ⟨0, -sb⟩ (bV * bU) := by
    rw [PauliAlg.star_add, PauliAlg.star_basis, PauliAlg.star_smul, PauliAlg.star_basis,
      add_mul, mul_add, mul_add, PauliAlg.basis_mul_self, PauliAlg.mul_smul, PauliAlg.smul_mul,
      PauliAlg.mul_smul, PauliAlg.smul_mul, PauliAlg.smul_smul, PauliAlg.basis_mul_self]
    have hc : (⟨0, sb⟩ : GaussRat).conj = ⟨0, -sb⟩ := rfl
    have hcs : (⟨0, sb⟩ : GaussRat) * ⟨0, -sb⟩ = 1 := by
      apply GaussRat.ext_mk <;> simp [hsb2]
    rw [hc, hcs, PauliAlg.smul_one]
    ext P
    simp only [PauliAlg.add_coeff, PauliAlg.ratSmul_coeff, PauliAlg.smul_coeff]
    have htwo : GaussRat.ofRat 2 = (1 : GaussRat) + 1 := by
      rw [← GaussRat.ofRat_one, ← GaussRat.ofRat_add]; norm_num
    rw [htwo]; ring
  rw [h1, h2]
  ext P
  simp only [PauliAlg.add_coeff, PauliAlg.sub_coeff, PauliAlg.ratSmul_coeff, PauliAlg.smul_coeff,
    GaussRat.l1Norm]
  have hre_g : GaussRat.ofRat (ratAbs z.re) * GaussRat.ofRat sa = GaussRat.ofRat z.re := by
    rw [← GaussRat.ofRat_mul, ha]
  have him_g1 : GaussRat.ofRat (ratAbs z.im) * ⟨0, sb⟩ = ⟨0, z.im⟩ := by
    apply GaussRat.ext_mk <;> simp [hb]
  have him_g2 : GaussRat.ofRat (ratAbs z.im) * ⟨0, -sb⟩ = ⟨0, -z.im⟩ := by
    apply GaussRat.ext_mk <;> simp [hb]
  have h2l : GaussRat.ofRat (2 * (ratAbs z.re + ratAbs z.im)) =
      GaussRat.ofRat (ratAbs z.re) * GaussRat.ofRat 2 +
      GaussRat.ofRat (ratAbs z.im) * GaussRat.ofRat 2 := by
    apply GaussRat.ext_mk
    · simp; ring
    · simp
  rw [h2l]
  simp only [mul_sub, mul_add, ← mul_assoc, hre_g, him_g1, him_g2]
  dsimp only [bU, bV]
  apply GaussRat.ext_mk <;> by_cases hP : P = pauliId n <;> simp [hP] <;> ring

/-- **Constructive Quantum Kikuchi `ℓ₁`/Row-Sum `ncSoS` Upper Bound (`kikuchi_rowsum_ncSoS_cert`):**
for ANY `k`-homogeneous Hermitian Pauli Hamiltonian `H` (`k ≤ n`) and ANY Kikuchi level `ℓ` with
`0 < N(n, k, ℓ)`, constructs an explicit degree-`2ℓ` `PauliNCSosCert` proving
`H ⪯ ((∑_{U,V} (|Re K_{U,V}| + |Im K_{U,V}|)) / N(n, k, ℓ)) • I` (zero eigenvalue solver needed!). -/
noncomputable def kikuchi_rowsum_ncSoS_cert {n k ℓ : Nat} (hk : k ≤ n) {H : PauliAlg n}
    (hH : PauliAlg.star H = H) (hhom : IsKHomogeneous k H)
    (hN : 0 < kikuchiMultUniform n k ℓ) :
    PauliNCSosCert n ℓ H
      ((∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm) /
        (kikuchiMultUniform n k ℓ : ℚ)) :=
  let pairs : List (KikuchiIdx n ℓ × KikuchiIdx n ℓ) := (Finset.univ : Finset _).toList
  let scale : ℚ := (2 * (kikuchiMultUniform n k ℓ : ℚ))⁻¹
  { terms := pairs.flatMap fun p =>
      let z := kikuchiEntry H p.1 p.2
      [(scale * ratAbs z.re,
          PauliAlg.basis p.1.val - PauliAlg.ratSmul (ratSign z.re) (PauliAlg.basis p.2.val)),
       (scale * ratAbs z.im,
          PauliAlg.basis p.1.val + PauliAlg.smul ⟨0, ratSign z.im⟩ (PauliAlg.basis p.2.val))]
    weights_nonneg := fun t ht => by
      rw [List.mem_flatMap] at ht
      obtain ⟨p, _, hp⟩ := ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hsc : 0 ≤ scale := inv_nonneg.mpr (by positivity)
      rcases hp with rfl | rfl
      · exact mul_nonneg hsc (ratAbs_nonneg _)
      · exact mul_nonneg hsc (ratAbs_nonneg _)
    deg_le := fun t ht => by
      rw [List.mem_flatMap] at ht
      obtain ⟨p, _, hp⟩ := ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact pauliDegLe_sub (pauliDegLe_basis (le_of_eq p.1.property))
          (pauliDegLe_smul _ (pauliDegLe_basis (le_of_eq p.2.property)))
      · exact pauliDegLe_add (pauliDegLe_basis (le_of_eq p.1.property))
          (pauliDegLe_smul _ (pauliDegLe_basis (le_of_eq p.2.property)))
    cert_eq := by
      have hNq : (kikuchiMultUniform n k ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      have hpair_sum :
          ((pairs.flatMap fun p =>
            let z := kikuchiEntry H p.1 p.2
            [(scale * ratAbs z.re,
                PauliAlg.basis p.1.val - PauliAlg.ratSmul (ratSign z.re) (PauliAlg.basis p.2.val)),
             (scale * ratAbs z.im,
                PauliAlg.basis p.1.val + PauliAlg.smul ⟨0, ratSign z.im⟩ (PauliAlg.basis p.2.val))]).map
            fun t => PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).sum =
          PauliAlg.ratSmul scale
            (∑ p : KikuchiIdx n ℓ × KikuchiIdx n ℓ,
              (PauliAlg.ratSmul (2 * (kikuchiEntry H p.1 p.2).l1Norm) (1 : PauliAlg n) -
                PauliAlg.smul (kikuchiEntry H p.1 p.2).conj
                  (PauliAlg.basis p.1.val * PauliAlg.basis p.2.val) -
                PauliAlg.smul (kikuchiEntry H p.1 p.2)
                  (PauliAlg.basis p.2.val * PauliAlg.basis p.1.val))) := by
        have hlist : ∀ ps : List (KikuchiIdx n ℓ × KikuchiIdx n ℓ),
            ((ps.flatMap fun p =>
              let z := kikuchiEntry H p.1 p.2
              [(scale * ratAbs z.re,
                  PauliAlg.basis p.1.val - PauliAlg.ratSmul (ratSign z.re) (PauliAlg.basis p.2.val)),
               (scale * ratAbs z.im,
                  PauliAlg.basis p.1.val + PauliAlg.smul ⟨0, ratSign z.im⟩ (PauliAlg.basis p.2.val))]).map
              fun t => PauliAlg.ratSmul t.1 (PauliAlg.star t.2 * t.2)).sum =
            PauliAlg.ratSmul scale
              ((ps.map fun p =>
                PauliAlg.ratSmul (2 * (kikuchiEntry H p.1 p.2).l1Norm) (1 : PauliAlg n) -
                  PauliAlg.smul (kikuchiEntry H p.1 p.2).conj
                    (PauliAlg.basis p.1.val * PauliAlg.basis p.2.val) -
                  PauliAlg.smul (kikuchiEntry H p.1 p.2)
                    (PauliAlg.basis p.2.val * PauliAlg.basis p.1.val)).sum) := by
          intro ps; induction ps with
          | nil => ext P; simp
          | cons p rest ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
            rw [← PauliAlg.ratSmul_ratSmul, ← PauliAlg.ratSmul_ratSmul, ← PauliAlg.ratSmul_add,
              ← pauli_pair_l1_ncSoS_identity p.1.val p.2.val (kikuchiEntry H p.1 p.2),
              ← PauliAlg.ratSmul_add]
        rw [hlist pairs]
        congr 1
        dsimp only [pairs]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hpair_sum]
      have hswap :
          (∑ p : KikuchiIdx n ℓ × KikuchiIdx n ℓ,
            PauliAlg.smul (kikuchiEntry H p.1 p.2)
              (PauliAlg.basis p.2.val * PauliAlg.basis p.1.val)) =
          ∑ p : KikuchiIdx n ℓ × KikuchiIdx n ℓ,
            PauliAlg.smul (kikuchiEntry H p.1 p.2).conj
              (PauliAlg.basis p.1.val * PauliAlg.basis p.2.val) := by
        refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
        dsimp only [Equiv.prodComm_apply, Prod.swap]
        rw [kikuchiEntry_hermitian hH]
      have hsum_split :
          (∑ p : KikuchiIdx n ℓ × KikuchiIdx n ℓ,
            (PauliAlg.ratSmul (2 * (kikuchiEntry H p.1 p.2).l1Norm) (1 : PauliAlg n) -
              PauliAlg.smul (kikuchiEntry H p.1 p.2).conj
                (PauliAlg.basis p.1.val * PauliAlg.basis p.2.val) -
              PauliAlg.smul (kikuchiEntry H p.1 p.2)
                (PauliAlg.basis p.2.val * PauliAlg.basis p.1.val))) =
          PauliAlg.ratSmul
            (2 * ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm) 1 -
          PauliAlg.ratSmul (2 * (kikuchiMultUniform n k ℓ : ℚ)) H := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswap]
        have h1 : (∑ p : KikuchiIdx n ℓ × KikuchiIdx n ℓ,
            PauliAlg.ratSmul (2 * (kikuchiEntry H p.1 p.2).l1Norm) (1 : PauliAlg n)) =
            PauliAlg.ratSmul
              (2 * ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm) 1 := by
          ext P
          rw [PauliAlg.coeff_sum, PauliAlg.ratSmul_coeff, Fintype.sum_prod_type,
            GaussRat.ofRat_mul, GaussRat.ofRat_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [GaussRat.ofRat_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun V _ => ?_
          rw [PauliAlg.ratSmul_coeff, GaussRat.ofRat_mul]
        have h2 : (∑ p : KikuchiIdx n ℓ × KikuchiIdx n ℓ,
            PauliAlg.smul (kikuchiEntry H p.1 p.2).conj
              (PauliAlg.basis p.1.val * PauliAlg.basis p.2.val)) =
            PauliAlg.ratSmul (kikuchiMultUniform n k ℓ : ℚ) H := by
          rw [Fintype.sum_prod_type]
          exact kikuchi_sum_eq_mult_mul_H hk hH hhom
        rw [h1, h2]
        ext P
        simp only [PauliAlg.sub_coeff, PauliAlg.ratSmul_coeff, GaussRat.ofRat_mul]
        have htwo : GaussRat.ofRat 2 = (1 : GaussRat) + 1 := by
          rw [← GaussRat.ofRat_one, ← GaussRat.ofRat_add]; norm_num
        rw [htwo]; ring
      rw [hsum_split]
      ext P
      simp only [PauliAlg.sub_coeff, PauliAlg.ratSmul_coeff]
      have hsc1 : scale * (2 * ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ,
          (kikuchiEntry H U V).l1Norm) =
          (∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm) /
            (kikuchiMultUniform n k ℓ : ℚ) := by
        dsimp only [scale]
        calc (2 * (kikuchiMultUniform n k ℓ : ℚ))⁻¹ *
              (2 * ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm)
            = ((2 : ℚ)⁻¹ * 2) * ((kikuchiMultUniform n k ℓ : ℚ)⁻¹ *
                ∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm) := by
              rw [mul_inv]; ring
          _ = (∑ U : KikuchiIdx n ℓ, ∑ V : KikuchiIdx n ℓ, (kikuchiEntry H U V).l1Norm) /
                (kikuchiMultUniform n k ℓ : ℚ) := by
              rw [inv_mul_cancel₀ (by norm_num), one_mul, div_eq_inv_mul]
      have hsc2 : scale * (2 * (kikuchiMultUniform n k ℓ : ℚ)) = 1 := by
        dsimp only [scale]
        exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) hNq)
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← GaussRat.ofRat_mul, ← GaussRat.ofRat_mul,
        hsc1, hsc2, GaussRat.ofRat_one, one_mul] }

/-! ### Section 4: Universal Lift `NCSosPseudoExpectation → PauliPseudoExpectation` & `Ω(m)` LB -/

/-- Single-qubit `X`-bit (`true` on `X` and `Y`). -/
private def pauli1XPat : Pauli1 → Bool
  | .X | .Y => true
  | _ => false

/-- Single-qubit `Z`-bit (`true` on `Z` and `Y`). -/
private def pauli1ZPat : Pauli1 → Bool
  | .Z | .Y => true
  | _ => false

/-- `x`-support pattern of an `n`-qubit Pauli string (`true` on `X` and `Y`). -/
def pauliXPat {n : Nat} (P : PauliString n) : Fin n → Bool :=
  fun i => pauli1XPat (P i)

/-- `z`-support pattern of an `n`-qubit Pauli string (`true` on `Z` and `Y`). -/
def pauliZPat {n : Nat} (P : PauliString n) : Fin n → Bool :=
  fun i => pauli1ZPat (P i)

/-- Pure-`{I, Z}` predicate: `true` iff `P` has empty `X`-support (`∀ i, pauliXPat P i = false`). -/
def isPureZPauli {n : Nat} (P : PauliString n) : Bool :=
  (List.finRange n).all fun i => !pauliXPat P i

/-- Canonical phase factor `η(P)` (`i` per `Y` site) such that `P = η(P) • X_{xPat P} Z_{zPat P}`. -/
def pauliYPhase {n : Nat} (P : PauliString n) : Phase4 :=
  (List.finRange n).foldl (fun acc i => acc.mul (if P i = .Y then .pi else .p1)) .p1

/-- Canonical sorted `NCMonomial n` of the `Z`-support of `P`. -/
def pauliZWord {n : Nat} (P : PauliString n) : NCMonomial n :=
  FreeMonoid.ofList ((List.finRange n).filter (pauliZPat P))

/-- Exact 1-qubit `X`-block factorization identity: whenever `pauli1XPat a = pauli1XPat b`,
`pauli1Mul a b` is pure `{I, Z}` with phase `(yPhase1 a)^* * yPhase1 b` and `z`-bit
`xor (pauli1ZPat a) (pauli1ZPat b)`. -/
private lemma pauli1_same_xPat_mul (a b : Pauli1) (hx : pauli1XPat a = pauli1XPat b) :
    (pauli1Mul a b).1 = (if a = .Y then Phase4.pi else .p1).conj.mul
      (if b = .Y then Phase4.pi else .p1) ∧
    pauli1XPat (pauli1Mul a b).2 = false ∧
    pauli1ZPat (pauli1Mul a b).2 = xor (pauli1ZPat a) (pauli1ZPat b) := by
  revert hx; cases a <;> cases b <;> decide

/-- `isPureZPauli (P ∘ Q) = true ↔ pauliXPat P = pauliXPat Q`. -/
lemma isPureZPauli_mul_iff {n : Nat} (P Q : PauliString n) :
    isPureZPauli (pauliStringOpMul P Q) = true ↔ pauliXPat P = pauliXPat Q := by
  unfold isPureZPauli
  rw [List.all_eq_true]
  constructor
  · intro h; funext i
    have hi := h i (List.mem_finRange i)
    dsimp only [pauliXPat, pauliStringOpMul] at hi ⊢
    cases hP : P i <;> cases hQ : Q i <;> simp [hP, hQ, pauli1Mul, pauli1XPat] at hi ⊢
  · intro h i _
    have hi := congrFun h i
    dsimp only [pauliXPat, pauliStringOpMul] at hi ⊢
    cases hP : P i <;> cases hQ : Q i <;> simp [hP, hQ, pauli1Mul, pauli1XPat] at hi ⊢

/-- Whenever `pauliXPat P = pauliXPat Q`, `pauliStringPhase P Q = (pauliYPhase P)^* * pauliYPhase Q`. -/
lemma pauliStringPhase_of_same_xPat {n : Nat} {P Q : PauliString n}
    (hx : pauliXPat P = pauliXPat Q) :
    pauliStringPhase P Q = (pauliYPhase P).conj.mul (pauliYPhase Q) := by
  unfold pauliStringPhase pauliYPhase
  rw [foldl_phase4_conj, ← foldl_phase4_mul]
  congr 1; funext acc i
  have h1 := (pauli1_same_xPat_mul (P i) (Q i) (congrFun hx i)).1
  rw [h1]

/-- Whenever `pauliXPat P = pauliXPat Q`, `pauliZPat (P ∘ Q) i = xor (pauliZPat P i) (pauliZPat Q i)`. -/
lemma pauliZPat_of_same_xPat {n : Nat} {P Q : PauliString n}
    (hx : pauliXPat P = pauliXPat Q) (i : Fin n) :
    pauliZPat (pauliStringOpMul P Q) i = xor (pauliZPat P i) (pauliZPat Q i) := by
  unfold pauliZPat pauliStringOpMul
  exact (pauli1_same_xPat_mul (P i) (Q i) (congrFun hx i)).2.2

/-- Length of `pauliZWord P` is at most `pauliWeight P`. -/
lemma length_pauliZWord_le {n : Nat} (P : PauliString n) :
    (pauliZWord P).toList.length ≤ pauliWeight P := by
  unfold pauliZWord pauliWeight
  rw [FreeMonoid.toList_ofList]
  have hnd : ((List.finRange n).filter (pauliZPat P)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro i hi
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_filter, Finset.mem_univ] at hi ⊢
  dsimp only [pauliZPat] at hi
  cases hP : P i <;> simp [hP, pauli1ZPat] at hi ⊢

/-- Helper: `ncPolyDeg` of a single monomial `MonoidAlgebra.single (ofList xs) 1` is at most `xs.length`. -/
private lemma ncPolyDeg_single_ofList_le {n : Nat} (xs : List (Fin n)) :
    ncPolyDeg (MonoidAlgebra.single (FreeMonoid.ofList xs) (1 : ℚ)) ≤ xs.length := by
  unfold ncPolyDeg
  refine Finset.sup_le fun w hw => ?_
  have hne : (MonoidAlgebra.single (FreeMonoid.ofList xs) (1 : ℚ)).coeff w ≠ 0 :=
    Finsupp.mem_support_iff.mp hw
  have heq : w = FreeMonoid.ofList xs := by
    by_contra h
    have h0 : (MonoidAlgebra.single (FreeMonoid.ofList xs) (1 : ℚ)).coeff w = 0 := by
      change Finsupp.single (FreeMonoid.ofList xs) (1 : ℚ) w = 0
      rw [Finsupp.single_apply]
      simp [Ne.symm h]
    exact hne h0
  rw [heq, FreeMonoid.toList_ofList]

/-- Helper: `E.eval` on a single word is invariant under adjacent swaps (within degree `2 * d`). -/
private lemma ncSos_eval_swap_adj {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (E : NCSosPseudoExpectation d G b) (pre suf : List (Fin n)) (i j : Fin n)
    (hlen : pre.length + suf.length + 2 ≤ 2 * d) :
    E.eval (MonoidAlgebra.single (FreeMonoid.ofList (pre ++ i :: j :: suf)) (1 : ℚ)) =
    E.eval (MonoidAlgebra.single (FreeMonoid.ofList (pre ++ j :: i :: suf)) (1 : ℚ)) := by
  let u : NCPoly ℚ n := MonoidAlgebra.single (FreeMonoid.ofList pre) 1
  let v : NCPoly ℚ n := MonoidAlgebra.single (FreeMonoid.ofList suf) 1
  have hu_deg : ncPolyDeg u ≤ pre.length := ncPolyDeg_single_ofList_le pre
  have hv_deg : ncPolyDeg v ≤ suf.length := ncPolyDeg_single_ofList_le suf
  have hz := E.comm_zero u v i j (by omega)
  have hexp : u * (ncX i * ncX j - ncX j * ncX i) * v =
      MonoidAlgebra.single (FreeMonoid.ofList (pre ++ i :: j :: suf)) 1 -
      MonoidAlgebra.single (FreeMonoid.ofList (pre ++ j :: i :: suf)) 1 := by
    simp only [u, v, mul_sub, sub_mul, ncX, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]
    rfl
  rw [hexp, map_sub] at hz
  linarith

/-- Helper: `E.eval` on a single word is invariant under deleting an adjacent duplicate `i :: i`. -/
private lemma ncSos_eval_cancel_adj {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (E : NCSosPseudoExpectation d G b) (pre suf : List (Fin n)) (i : Fin n)
    (hlen : pre.length + suf.length + 2 ≤ 2 * d) :
    E.eval (MonoidAlgebra.single (FreeMonoid.ofList (pre ++ i :: i :: suf)) (1 : ℚ)) =
    E.eval (MonoidAlgebra.single (FreeMonoid.ofList (pre ++ suf)) (1 : ℚ)) := by
  let u : NCPoly ℚ n := MonoidAlgebra.single (FreeMonoid.ofList pre) 1
  let v : NCPoly ℚ n := MonoidAlgebra.single (FreeMonoid.ofList suf) 1
  have hu_deg : ncPolyDeg u ≤ pre.length := ncPolyDeg_single_ofList_le pre
  have hv_deg : ncPolyDeg v ≤ suf.length := ncPolyDeg_single_ofList_le suf
  have hz := E.inv_zero u v i (by omega)
  have hexp : u * (ncX i * ncX i - 1) * v =
      MonoidAlgebra.single (FreeMonoid.ofList (pre ++ i :: i :: suf)) 1 -
      MonoidAlgebra.single (FreeMonoid.ofList (pre ++ suf)) 1 := by
    simp only [u, v, mul_sub, sub_mul, mul_one, ncX, MonoidAlgebra.single_mul_single, mul_assoc]
    rfl
  rw [hexp, map_sub] at hz
  linarith

/-- Helper: `E.eval` on a single word is invariant under any list permutation `List.Perm`. -/
private lemma ncSos_eval_perm {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (E : NCSosPseudoExpectation d G b) {xs ys : List (Fin n)} (hp : xs.Perm ys)
    (hlen : xs.length ≤ 2 * d) :
    E.eval (MonoidAlgebra.single (FreeMonoid.ofList xs) (1 : ℚ)) =
    E.eval (MonoidAlgebra.single (FreeMonoid.ofList ys) (1 : ℚ)) := by
  have hgen : ∀ (pre xs ys : List (Fin n)), xs.Perm ys → pre.length + xs.length ≤ 2 * d →
      E.eval (MonoidAlgebra.single (FreeMonoid.ofList (pre ++ xs)) (1 : ℚ)) =
      E.eval (MonoidAlgebra.single (FreeMonoid.ofList (pre ++ ys)) (1 : ℚ)) := by
    intro pre xs ys hperm
    induction hperm generalizing pre with
    | nil => intro _; rfl
    | cons a _ ih =>
      intro hl
      have h1 : ∀ l : List (Fin n), pre ++ a :: l = (pre ++ [a]) ++ l := fun l => by simp
      conv_lhs => rw [h1]
      conv_rhs => rw [h1]
      exact ih (pre ++ [a]) (by simp at hl ⊢; omega)
    | swap x y rest =>
      intro hl
      exact ncSos_eval_swap_adj E pre rest y x (by simp at hl; omega)
    | trans h1 _ ih1 ih2 =>
      intro hl
      have hl' := h1.length_eq ▸ hl
      exact (ih1 pre hl).trans (ih2 pre hl')
  simpa using hgen [] xs ys hp (by simpa using hlen)

/-- **Canonical Word Reduction (`ncSos_eval_eq_canon_parity`):**
for EVERY `E : NCSosPseudoExpectation d G b` and EVERY word `xs : List (Fin n)` of length `≤ 2 * d`,
`E.eval (single (ofList xs) 1)` depends ONLY on the mod-2 parity mask of `xs` and equals `E.eval`
on the canonical sorted parity word `(List.finRange n).filter (fun e => xs.count e % 2 == 1)`. -/
theorem ncSos_eval_eq_canon_parity {d n m : Nat} {G : ConstraintGraph n m} {b : Fin m → Bool}
    (E : NCSosPseudoExpectation d G b) :
    ∀ (xs : List (Fin n)), xs.length ≤ 2 * d →
      E.eval (MonoidAlgebra.single (FreeMonoid.ofList xs) (1 : ℚ)) =
      E.eval (MonoidAlgebra.single (FreeMonoid.ofList
        ((List.finRange n).filter fun e => decide (xs.count e % 2 = 1))) (1 : ℚ)) := by
  suffices ∀ L (xs : List (Fin n)), xs.length ≤ L → xs.length ≤ 2 * d →
      E.eval (MonoidAlgebra.single (FreeMonoid.ofList xs) (1 : ℚ)) =
      E.eval (MonoidAlgebra.single (FreeMonoid.ofList
        ((List.finRange n).filter fun e => decide (xs.count e % 2 = 1))) (1 : ℚ)) by
    intro xs hlen; exact this xs.length xs (le_refl _) hlen
  intro L
  induction L with
  | zero =>
    intro xs h0 _
    cases xs with
    | nil => simp
    | cons _ _ => simp at h0
  | succ L ih =>
    intro xs hL hlen
    by_cases hnd : xs.Nodup
    · -- No duplicates: `xs` is a permutation of `(List.finRange n).filter (fun e => xs.count e % 2 = 1)`.
      have hperm : xs.Perm ((List.finRange n).filter fun e => decide (xs.count e % 2 = 1)) := by
        refine (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange n).filter _)).mpr fun e => ?_
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        by_cases he : e ∈ xs
        · rw [List.Nodup.count hnd]; simp [he]
        · rw [List.count_eq_zero.mpr he]; simp [he]
      exact ncSos_eval_perm E hperm hlen
    · -- Has a duplicate `a`: permute to `a :: a :: rest` and cancel!
      have hex : ∃ a, 2 ≤ xs.count a := by
        by_contra hall
        push Not at hall
        apply hnd
        rw [List.nodup_iff_count_le_one]
        intro a; have := hall a; omega
      obtain ⟨a, ha2⟩ := hex
      have ha1 : a ∈ xs := List.count_pos_iff.mp (by omega)
      let rest1 := xs.erase a
      have hp1 : xs.Perm (a :: rest1) := List.perm_cons_erase ha1
      have ha_rest1 : a ∈ rest1 := by
        have hc := hp1.count_eq (a := a)
        rw [List.count_cons_self] at hc
        exact List.count_pos_iff.mp (by omega)
      let rest2 := rest1.erase a
      have hp2 : xs.Perm (a :: a :: rest2) := hp1.trans ((List.perm_cons_erase ha_rest1).cons a)
      have hlen2 : rest2.length + 2 = xs.length := by
        have := hp2.length_eq; simp at this; omega
      have hstep1 := ncSos_eval_perm E hp2 hlen
      have hstep2 : E.eval (MonoidAlgebra.single (FreeMonoid.ofList (a :: a :: rest2)) 1) =
          E.eval (MonoidAlgebra.single (FreeMonoid.ofList rest2) 1) :=
        ncSos_eval_cancel_adj E [] rest2 a (by simp; omega)
      have hstep3 := ih rest2 (by omega) (by omega)
      have hfilt : ((List.finRange n).filter fun e => decide (rest2.count e % 2 = 1)) =
          ((List.finRange n).filter fun e => decide (xs.count e % 2 = 1)) := by
        congr 1; funext e
        have hc := hp2.count_eq (a := e)
        rw [List.count_cons, List.count_cons] at hc
        by_cases h : a = e
        · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hc; congr 1; exact propext (by omega)
        · have hne : (a == e) = false := beq_false_of_ne h
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc; rw [hc]
      rw [hstep1, hstep2, hstep3, hfilt]

/-- Helper: coefficient of a sum in `NCPoly ℚ n`. -/
private lemma ncPoly_coeff_add {n : Nat} (p q : NCPoly ℚ n) (w : NCMonomial n) :
    (p + q).coeff w = p.coeff w + q.coeff w := rfl

/-- Helper: coefficient of a single monomial in `NCPoly ℚ n`. -/
private lemma ncPoly_coeff_single {n : Nat} (w u : NCMonomial n) (c : ℚ) :
    (MonoidAlgebra.single w c).coeff u = if w = u then c else 0 :=
  Finsupp.single_apply

/-- **Universal Lifting Theorem (`ncSosPseudo_to_pauliPseudo`):**
lifts ANY degree-`2d` `NCSosPseudoExpectation d G b` on `NCPoly ℚ n` to a genuine non-commutative
degree-`2d` `PauliPseudoExpectation n d` on the `n`-qubit Pauli `*-algebra` `PauliAlg n`! -/
noncomputable def ncSosPseudo_to_pauliPseudo {d n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (E : NCSosPseudoExpectation d G b) :
    PauliPseudoExpectation n d where
  eval := fun f =>
    ∑ P : PauliString n,
      if isPureZPauli P then
        (f.coeff P).re * E.eval (MonoidAlgebra.single (pauliZWord P) 1)
      else 0
  eval_add := fun f g => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp [add_mul]
  eval_ratSmul := fun q f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp [mul_assoc]
  eval_one := by
    rw [Finset.sum_eq_single (pauliId n)]
    · have hpz : isPureZPauli (pauliId n) = true := by
        unfold isPureZPauli; rw [List.all_eq_true]; intro i _; rfl
      have hzw : pauliZWord (pauliId n) = 1 := by
        unfold pauliZWord
        have hf : (List.finRange n).filter (pauliZPat (pauliId n)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro i _; simp [pauliZPat, pauliId, pauli1ZPat]
        rw [hf]; rfl
      simp [hpz, hzw]
      exact E.norm_one
    · intro P _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  eval_sq_nonneg := fun f hdeg => by
    -- Expand `L(f^* * f)` and block-diagonalize by `α = pauliXPat P : Fin n → Bool`!
    let g : PauliString n → GaussRat := fun P => f.coeff P * (pauliYPhase P).toGaussRat
    have hexp :
        (∑ R : PauliString n,
          if isPureZPauli R then
            ((PauliAlg.star f * f).coeff R).re * E.eval (MonoidAlgebra.single (pauliZWord R) 1)
          else 0) =
        ∑ α : Fin n → Bool,
          ∑ P ∈ Finset.univ.filter (fun P : PauliString n => pauliXPat P = α ∧ pauliWeight P ≤ d),
          ∑ Q ∈ Finset.univ.filter (fun Q : PauliString n => pauliXPat Q = α ∧ pauliWeight Q ≤ d),
            ((g P).conj * g Q).re *
              E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1) := by
      -- First expand `(star f * f).coeff R` and reindex `Q = P ∘ R`.
      have hstep1 :
          (∑ R : PauliString n,
            if isPureZPauli R then
              ((PauliAlg.star f * f).coeff R).re * E.eval (MonoidAlgebra.single (pauliZWord R) 1)
            else 0) =
          ∑ P : PauliString n, ∑ Q : PauliString n,
            if isPureZPauli (pauliStringOpMul P Q) then
              ((f.coeff P).conj * f.coeff Q * (pauliStringPhase P Q).toGaussRat).re *
                E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1)
            else 0 := by
        have hinner : ∀ R : PauliString n,
            (if isPureZPauli R then
              ((PauliAlg.star f * f).coeff R).re * E.eval (MonoidAlgebra.single (pauliZWord R) 1)
            else 0) =
            ∑ P : PauliString n,
              if isPureZPauli R then
                ((f.coeff P).conj * f.coeff (pauliStringOpMul P R) *
                  (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat).re *
                  E.eval (MonoidAlgebra.single (pauliZWord R) 1)
              else 0 := by
          intro R
          split_ifs with hR
          · change (∑ P : PauliString n, (f.coeff P).conj * f.coeff (pauliStringOpMul P R) *
                (pauliStringPhase P (pauliStringOpMul P R)).toGaussRat).re * _ = _
            rw [GaussRat.re_sum, Finset.sum_mul]
          · simp
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        let e : PauliString n ≃ PauliString n :=
          { toFun := fun R => pauliStringOpMul P R
            invFun := fun Q => pauliStringOpMul P Q
            left_inv := fun R => pauliStringOpMul_cancel_left P R
            right_inv := fun Q => pauliStringOpMul_cancel_left P Q }
        refine Fintype.sum_equiv e _ _ fun R => ?_
        dsimp only [e, Equiv.coe_fn_mk]
        rw [pauliStringOpMul_cancel_left]
      rw [hstep1]
      -- Restrict sums to `pauliWeight ≤ d` (since `hdeg : pauliDegLe d f`) and group by `pauliXPat`.
      have hzero_hi : ∀ P Q : PauliString n, (d < pauliWeight P ∨ d < pauliWeight Q) →
          (if isPureZPauli (pauliStringOpMul P Q) then
            ((f.coeff P).conj * f.coeff Q * (pauliStringPhase P Q).toGaussRat).re *
              E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1)
          else 0) = 0 := by
        intro P Q hor
        rcases hor with hP | hQ
        · simp [hdeg P hP]
        · simp [hdeg Q hQ]
      have hfiber : ∀ P : PauliString n,
          (∑ Q : PauliString n,
            if isPureZPauli (pauliStringOpMul P Q) then
              ((f.coeff P).conj * f.coeff Q * (pauliStringPhase P Q).toGaussRat).re *
                E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1)
            else 0) =
          ∑ α : Fin n → Bool,
            if pauliXPat P = α ∧ pauliWeight P ≤ d then
              ∑ Q ∈ Finset.univ.filter (fun Q : PauliString n => pauliXPat Q = α ∧ pauliWeight Q ≤ d),
                ((g P).conj * g Q).re *
                  E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1)
            else 0 := by
        intro P
        by_cases hPd : pauliWeight P ≤ d
        · rw [Finset.sum_eq_single (pauliXPat P)]
          · simp only [hPd, and_self, ↓reduceIte]
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun Q : PauliString n => pauliXPat Q = pauliXPat P ∧ pauliWeight Q ≤ d) Finset.univ)]
            · refine Finset.sum_congr rfl fun Q hQ => ?_
              have hQx := (Finset.mem_filter.mp hQ).2.1
              have hpz : isPureZPauli (pauliStringOpMul P Q) = true :=
                (isPureZPauli_mul_iff P Q).mpr hQx.symm
              simp only [hpz, ↓reduceIte]
              congr 2
              dsimp only [g]
              rw [pauliStringPhase_of_same_xPat hQx.symm, Phase4.toGaussRat_mul,
                Phase4.toGaussRat_conj, GaussRat.conj_mul]
              ring
            · intro Q _ hnot
              by_cases hQx : pauliXPat Q = pauliXPat P
              · have hQd : d < pauliWeight Q := by
                  by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQx, by omega⟩)
                exact hzero_hi P Q (Or.inr hQd)
              · have hnp : isPureZPauli (pauliStringOpMul P Q) = false :=
                  Bool.eq_false_iff.mpr fun ht => hQx ((isPureZPauli_mul_iff P Q).mp ht).symm
                simp [hnp]
          · intro α _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hgt : d < pauliWeight P := by omega
          rw [Finset.sum_eq_zero (fun Q _ => hzero_hi P Q (Or.inl hgt))]
          symm
          exact Finset.sum_eq_zero fun α _ => by simp [hPd]
      simp_rw [hfiber]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_filter]
    rw [hexp]
    refine Finset.sum_nonneg fun α _ => ?_
    let Sα := Finset.univ.filter fun P : PauliString n => pauliXPat P = α ∧ pauliWeight P ≤ d
    let pRe : NCPoly ℚ n := ∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (g P).re
    let pIm : NCPoly ℚ n := ∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (g P).im
    have hdeg_sum : ∀ (c : PauliString n → ℚ),
        ncPolyDeg (∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (c P)) ≤ d := by
      intro c
      unfold ncPolyDeg
      refine Finset.sup_le fun w hw => ?_
      have hne : (∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (c P)).coeff w ≠ 0 :=
        Finsupp.mem_support_iff.mp hw
      have hcoeff_sum : (∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (c P)).coeff w =
          ∑ P ∈ Sα, (MonoidAlgebra.single (pauliZWord P) (c P)).coeff w := by
        induction Sα using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ncPoly_coeff_add, ih]
      rw [hcoeff_sum] at hne
      obtain ⟨P, hP, hPne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [ncPoly_coeff_single] at hPne
      have hw_eq : pauliZWord P = w := by
        by_contra h; exact hPne (by simp [h])
      rw [← hw_eq]
      exact le_trans (length_pauliZWord_le P) (Finset.mem_filter.mp hP).2.2
    have hnn_re : 0 ≤ E.eval (ncStar pRe * pRe) := E.sq_nonneg pRe (hdeg_sum _)
    have hnn_im : 0 ≤ E.eval (ncStar pIm * pIm) := E.sq_nonneg pIm (hdeg_sum _)
    have hstar_single : ∀ (w : NCMonomial n) (c : ℚ),
        ncStar (MonoidAlgebra.single w c) = MonoidAlgebra.single (ncWordRev w) c := by
      intro w c
      unfold ncStar
      by_cases hc : c = 0
      · subst hc; simp
      · have hsupp : (MonoidAlgebra.single w c).coeff.support = {w} := by
          ext u
          simp only [Finsupp.mem_support_iff, ncPoly_coeff_single, Finset.mem_singleton]
          by_cases h : w = u
          · subst h; simp [hc]
          · simp [h, Ne.symm h]
        rw [Finsupp.sum, hsupp, Finset.sum_singleton, ncPoly_coeff_single]
        simp
    have hstar_add : ∀ (p q : NCPoly ℚ n), ncStar (p + q) = ncStar p + ncStar q := by
      intro p q
      have hadd : ∀ (u : NCMonomial n),
          (ncStar (p + q)).coeff u = (ncStar p + ncStar q).coeff u := by
        intro u
        have hst : ∀ (r : NCPoly ℚ n), (ncStar r).coeff u = r.coeff (ncWordRev u) := by
          intro r
          unfold ncStar
          have hcoeff : ∀ (s : Finset (NCMonomial n)),
              (∑ w ∈ s, MonoidAlgebra.single (ncWordRev w) (r.coeff w)).coeff u =
              ∑ w ∈ s, (MonoidAlgebra.single (ncWordRev w) (r.coeff w)).coeff u := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ncPoly_coeff_add, ih]
          rw [Finsupp.sum, hcoeff]
          have hrr : ∀ v : NCMonomial n, ncWordRev (ncWordRev v) = v := fun v => by
            unfold ncWordRev; simp
          by_cases hm : ncWordRev u ∈ r.coeff.support
          · rw [Finset.sum_eq_single (ncWordRev u)]
            · rw [hrr u, ncPoly_coeff_single]; simp
            · intro w _ hne
              rw [ncPoly_coeff_single]
              have hne' : ncWordRev w ≠ u := by
                intro heq; apply hne
                rw [← hrr w, heq]
              simp [hne']
            · intro h; exact absurd hm h
          · have h0 : r.coeff (ncWordRev u) = 0 := Finsupp.notMem_support_iff.mp hm
            rw [h0]
            refine Finset.sum_eq_zero fun w hw => ?_
            rw [ncPoly_coeff_single]
            have hne' : ncWordRev w ≠ u := by
              intro heq; apply hm
              have hw_eq : w = ncWordRev u := by rw [← hrr w, heq]
              rwa [← hw_eq]
            simp [hne']
        rw [hst (p + q), ncPoly_coeff_add, ncPoly_coeff_add, hst p, hst q]
      exact MonoidAlgebra.ext (Finsupp.ext hadd)
    have hstar_sum : ∀ (c : PauliString n → ℚ),
        ncStar (∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (c P)) =
          ∑ P ∈ Sα, MonoidAlgebra.single (ncWordRev (pauliZWord P)) (c P) := by
      intro c
      induction Sα using Finset.induction_on with
      | empty => unfold ncStar; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hstar_add, hstar_single, ih]
    have hpair_eval : ∀ P ∈ Sα, ∀ Q ∈ Sα,
        E.eval (MonoidAlgebra.single (ncWordRev (pauliZWord P) * pauliZWord Q) (1 : ℚ)) =
          E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) (1 : ℚ)) := by
      intro P hP Q hQ
      have hPx := (Finset.mem_filter.mp hP).2.1
      have hQx := (Finset.mem_filter.mp hQ).2.1
      have hPd := (Finset.mem_filter.mp hP).2.2
      have hQd := (Finset.mem_filter.mp hQ).2.2
      have hlen : ((pauliZWord P).toList.reverse ++ (pauliZWord Q).toList).length ≤ 2 * d := by
        have c1 := length_pauliZWord_le P
        have c2 := length_pauliZWord_le Q
        simp only [List.length_append, List.length_reverse]; omega
      have hmul_eq : ncWordRev (pauliZWord P) * pauliZWord Q =
          FreeMonoid.ofList ((pauliZWord P).toList.reverse ++ (pauliZWord Q).toList) := by
        unfold ncWordRev; rfl
      rw [hmul_eq, ncSos_eval_eq_canon_parity E _ hlen]
      congr 2; unfold pauliZWord; congr 1; congr 1; funext e
      have hcnt : ((pauliZWord P).toList.reverse ++ (pauliZWord Q).toList).count e =
          ((if pauliZPat P e then 1 else 0) + (if pauliZPat Q e then 1 else 0)) := by
        rw [List.count_append, List.count_reverse]
        unfold pauliZWord
        simp only [FreeMonoid.toList_ofList]
        have hndP : ((List.finRange n).filter (pauliZPat P)).Nodup := (List.nodup_finRange n).filter _
        have hndQ : ((List.finRange n).filter (pauliZPat Q)).Nodup := (List.nodup_finRange n).filter _
        have hP1 : ((List.finRange n).filter (pauliZPat P)).count e = if pauliZPat P e then 1 else 0 := by
          by_cases h : pauliZPat P e = true
          · rw [List.Nodup.count hndP]; simp [List.mem_filter, List.mem_finRange, h]
          · have hf : pauliZPat P e = false := Bool.eq_false_iff.mpr h
            rw [List.count_eq_zero.mpr (by simp [List.mem_filter, hf])]; simp [h]
        have hQ1 : ((List.finRange n).filter (pauliZPat Q)).count e = if pauliZPat Q e then 1 else 0 := by
          by_cases h : pauliZPat Q e = true
          · rw [List.Nodup.count hndQ]; simp [List.mem_filter, List.mem_finRange, h]
          · have hf : pauliZPat Q e = false := Bool.eq_false_iff.mpr h
            rw [List.count_eq_zero.mpr (by simp [List.mem_filter, hf])]; simp [h]
        rw [hP1, hQ1]
      dsimp only [pauliZWord] at hcnt
      rw [hcnt, pauliZPat_of_same_xPat (hPx.trans hQx.symm) e]
      cases pauliZPat P e <;> cases pauliZPat Q e <;> rfl
    have hquad_eval : ∀ (c : PauliString n → ℚ),
        E.eval (ncStar (∑ P ∈ Sα, MonoidAlgebra.single (pauliZWord P) (c P)) *
            (∑ Q ∈ Sα, MonoidAlgebra.single (pauliZWord Q) (c Q))) =
          ∑ P ∈ Sα, ∑ Q ∈ Sα, (c P * c Q) *
            E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1) := by
      intro c
      rw [hstar_sum c, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [MonoidAlgebra.single_mul_single]
      have hsc : MonoidAlgebra.single (ncWordRev (pauliZWord P) * pauliZWord Q) (c P * c Q) =
          (c P * c Q) • MonoidAlgebra.single (ncWordRev (pauliZWord P) * pauliZWord Q) (1 : ℚ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, LinearMap.map_smul, smul_eq_mul, hpair_eval P hP Q hQ]
    have hsum_eq :
        (∑ P ∈ Sα, ∑ Q ∈ Sα,
          ((g P).conj * g Q).re *
            E.eval (MonoidAlgebra.single (pauliZWord (pauliStringOpMul P Q)) 1)) =
        E.eval (ncStar pRe * pRe) + E.eval (ncStar pIm * pIm) := by
      rw [hquad_eval (fun P => (g P).re), hquad_eval (fun P => (g P).im), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q _ => ?_
      simp only [GaussRat.mul_re, GaussRat.conj_re, GaussRat.conj_im]
      ring
    rw [hsum_eq]
    linarith

/-- Vertex `Z`-stabilizer Pauli string `∏_{e ∈ inc v} Z_e` for a constraint graph `G`. -/
def graphVertexZPauli {n m : Nat} (G : ConstraintGraph n m) (v : Fin m) : PauliString n :=
  fun e => if e ∈ G.inc v then .Z else .I

/-- Local Pauli Hamiltonian `H(G, b) = ∑_{v : Fin m} chargeSign(b v) • ∏_{e ∈ inc v} Z_e`. -/
def graphTseitinPauliHamiltonian {n m : Nat} (G : ConstraintGraph n m) (b : Fin m → Bool) :
    PauliAlg n :=
  ∑ v : Fin m, PauliAlg.ratSmul (chargeSign ℚ (b v)) (PauliAlg.basis (graphVertexZPauli G v))

/-- `graphTseitinPauliHamiltonian G b` is Hermitian. -/
lemma graphTseitinPauliHamiltonian_hermitian {n m : Nat} (G : ConstraintGraph n m)
    (b : Fin m → Bool) :
    PauliAlg.star (graphTseitinPauliHamiltonian G b) = graphTseitinPauliHamiltonian G b := by
  unfold graphTseitinPauliHamiltonian
  rw [PauliAlg.star_sum]
  refine Finset.sum_congr rfl fun v _ => by simp

/-- Auxiliary: every vertex of `gridGraph m m` has degree at most `4`. -/
private lemma gridGraph_inc_length_le (m : Nat) (v : Fin (gridVertCount m m)) :
    ((gridGraph m m).inc v).length ≤ 4 := by
  let iv : Fin (m + 1) := ⟨v.val / (m + 1), by
    have hv := v.isLt; unfold gridVertCount at hv
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
  let jv : Fin (m + 1) := ⟨v.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hv_eq : gridVertIdx iv jv = v := by
    ext; dsimp [gridVertIdx, iv, jv]; rw [Nat.mul_comm]; exact Nat.div_add_mod v.val (m + 1)
  rw [← hv_eq, gridGraph_inc_vertIdx]
  unfold gridInEdges gridOutEdges
  split_ifs <;> simp

/-- Every term of the planar grid Pauli Hamiltonian has weight `≤ 4` (4-local Hamiltonian). -/
lemma gridPauliHamiltonian_four_local (m : Nat) (b : Fin (gridVertCount m m) → Bool) :
    pauliDegLe 4 (graphTseitinPauliHamiltonian (gridGraph m m) b) := by
  refine pauliDegLe_sum Finset.univ _ fun v _ => pauliDegLe_smul _ (pauliDegLe_basis ?_)
  unfold pauliWeight graphVertexZPauli
  have hsub : (Finset.univ.filter fun e : Fin (gridEdgeCount m m) =>
      (if e ∈ (gridGraph m m).inc v then Pauli1.Z else .I) ≠ .I) ⊆ ((gridGraph m m).inc v).toFinset := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at he ⊢
    by_contra hn; exact he (by simp [hn])
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (List.toFinset_card_le _) (gridGraph_inc_length_le m v))

/-- Auxiliary: every vertex incidence list of `gridGraph m m` is duplicate-free (`Nodup`). -/
private lemma gridGraph_inc_nodup (m : Nat) (v : Fin (gridVertCount m m)) :
    ((gridGraph m m).inc v).Nodup := by
  let iv : Fin (m + 1) := ⟨v.val / (m + 1), by
    have hv := v.isLt; unfold gridVertCount at hv
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)⟩
  let jv : Fin (m + 1) := ⟨v.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hv_eq : gridVertIdx iv jv = v := by
    ext; dsimp [gridVertIdx, iv, jv]; rw [Nat.mul_comm]; exact Nat.div_add_mod v.val (m + 1)
  rw [← hv_eq, gridGraph_inc_vertIdx]
  unfold gridInEdges gridOutEdges
  have hH_lt : ∀ (i0 : Fin (m + 1)) (j0 : Fin m), (gridHEdge i0 j0).val < (m + 1) * m := by
    intro i0 j0; dsimp [gridHEdge]
    have hi0 : i0.val + 1 ≤ m + 1 := i0.isLt
    calc i0.val * m + j0.val < i0.val * m + m := by omega
      _ = (i0.val + 1) * m := by ring
      _ ≤ (m + 1) * m := Nat.mul_le_mul_right m hi0
  have hV_ge : ∀ (i0 : Fin m) (j0 : Fin (m + 1)), (m + 1) * m ≤ (gridVEdge i0 j0).val := by
    intro i0 j0; dsimp [gridVEdge]; omega
  have hHV : ∀ i1 j1 i2 j2, gridHEdge (r := m) (c := m) i1 j1 ≠ gridVEdge i2 j2 := by
    intro i1 j1 i2 j2 heq
    have h1 := hH_lt i1 j1; have h2 := hV_ge i2 j2
    have hv' := congrArg Fin.val heq; omega
  have hVH : ∀ i1 j1 i2 j2, gridVEdge (r := m) (c := m) i1 j1 ≠ gridHEdge i2 j2 :=
    fun i1 j1 i2 j2 heq => hHV i2 j2 i1 j1 heq.symm
  have hHH : ∀ (h1 : 0 < jv.val) (h2 : jv.val < m),
      gridHEdge (r := m) (c := m) iv ⟨jv.val - 1, by omega⟩ ≠ gridHEdge iv ⟨jv.val, h2⟩ := by
    intro h1 h2 heq; have hv' := congrArg Fin.val heq; dsimp [gridHEdge] at hv'; omega
  have hVV : ∀ (h1 : 0 < iv.val) (h2 : iv.val < m),
      gridVEdge (r := m) (c := m) ⟨iv.val - 1, by omega⟩ jv ≠ gridVEdge ⟨iv.val, h2⟩ jv := by
    intro h1 h2 heq
    have hv' := congrArg Fin.val heq; dsimp [gridVEdge] at hv'
    have hmul : (iv.val - 1) * (m + 1) + (m + 1) = iv.val * (m + 1) := by
      calc (iv.val - 1) * (m + 1) + (m + 1) = (iv.val - 1 + 1) * (m + 1) := by ring
        _ = iv.val * (m + 1) := by rw [Nat.sub_add_cancel h1]
    omega
  split_ifs with h1 h2 h3 h4
  all_goals simp only [List.append_nil, List.nil_append, List.cons_append, List.nodup_cons,
    List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, and_true, ← ne_eq]
  all_goals repeat (first
    | constructor
    | exact hHV _ _ _ _
    | exact hVH _ _ _ _
    | exact hHH ‹_› ‹_›
    | exact hVV ‹_› ‹_›
    | trivial)

/-- Evaluating `ncSosPseudo_to_pauliPseudo E` on `graphTseitinPauliHamiltonian G b` equals `m`
(full pseudo-satisfaction of all `m` vertex terms!) whenever every vertex has `Nodup` incidence
of length `≤ 2 * d`. -/
theorem ncSosPseudo_to_pauliPseudo_eval_hamiltonian {d n m : Nat} {G : ConstraintGraph n m}
    {b : Fin m → Bool} (E : NCSosPseudoExpectation d G b)
    (hnodup : ∀ v : Fin m, (G.inc v).Nodup) (hdeg : ∀ v : Fin m, (G.inc v).length ≤ 2 * d) :
    (ncSosPseudo_to_pauliPseudo E).eval (graphTseitinPauliHamiltonian G b) = (m : ℚ) := by
  have hsum_eval : ∀ (s : Finset (Fin m)) (f : Fin m → PauliAlg n),
      (ncSosPseudo_to_pauliPseudo E).eval (∑ v ∈ s, f v) =
        ∑ v ∈ s, (ncSosPseudo_to_pauliPseudo E).eval (f v) := by
    intro s f; induction s using Finset.induction_on with
    | empty => exact (ncSosPseudo_to_pauliPseudo E).eval_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, (ncSosPseudo_to_pauliPseudo E).eval_add, ih]
  unfold graphTseitinPauliHamiltonian
  rw [hsum_eval]
  have hterm : ∀ v : Fin m,
      (ncSosPseudo_to_pauliPseudo E).eval
        (PauliAlg.ratSmul (chargeSign ℚ (b v)) (PauliAlg.basis (graphVertexZPauli G v))) = 1 := by
    intro v
    rw [(ncSosPseudo_to_pauliPseudo E).eval_ratSmul]
    change chargeSign ℚ (b v) *
      (∑ P : PauliString n, if isPureZPauli P then
        ((PauliAlg.basis (graphVertexZPauli G v)).coeff P).re *
          E.eval (MonoidAlgebra.single (pauliZWord P) 1) else 0) = 1
    rw [Finset.sum_eq_single (graphVertexZPauli G v)]
    · have hpz : isPureZPauli (graphVertexZPauli G v) = true := by
        unfold isPureZPauli graphVertexZPauli
        rw [List.all_eq_true]; intro e _
        by_cases h : e ∈ G.inc v <;> simp [pauliXPat, pauli1XPat, h]
      simp only [hpz, ↓reduceIte, PauliAlg.basis_coeff, GaussRat.one_re, one_mul]
      have hzw_eq : E.eval (MonoidAlgebra.single (pauliZWord (graphVertexZPauli G v)) 1) =
          E.eval (MonoidAlgebra.single (FreeMonoid.ofList (G.inc v)) 1) := by
        rw [ncSos_eval_eq_canon_parity E (G.inc v) (hdeg v)]
        congr 2; unfold pauliZWord; congr 1; congr 1; funext e
        unfold pauliZPat graphVertexZPauli
        by_cases he : e ∈ G.inc v
        · rw [List.Nodup.count (hnodup v)]; simp [he, pauli1ZPat]
        · rw [List.count_eq_zero.mpr he]; simp [he, pauli1ZPat]
      have hprod_eq : ((G.inc v).map (ncX (R := ℚ))).prod =
          MonoidAlgebra.single (FreeMonoid.ofList (G.inc v)) 1 := by
        have haux : ∀ es : List (Fin n),
            (es.map (ncX (R := ℚ))).prod = MonoidAlgebra.single (FreeMonoid.ofList es) 1 := by
          intro es; induction es with
          | nil => rfl
          | cons e rest ih =>
            have hof : FreeMonoid.ofList (e :: rest) = FreeMonoid.of e * FreeMonoid.ofList rest := rfl
            rw [List.map_cons, List.prod_cons, ih, ncX, MonoidAlgebra.single_mul_single,
              one_mul, hof]
        exact haux (G.inc v)
      have hv0 := E.vert_zero 1 1 v (by
        have h1 : ncPolyDeg (1 : NCPoly ℚ n) = 0 := by
          unfold ncPolyDeg
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun w hw => ?_)
          have hne : (1 : NCPoly ℚ n).coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
          have heq : w = 1 := by
            by_contra h
            have : (MonoidAlgebra.single (1 : NCMonomial n) (1 : ℚ)).coeff w = 0 := by
              rw [ncPoly_coeff_single]; simp [Ne.symm h]
            exact hne this
          subst heq; rfl
        have := hdeg v; omega)
      rw [one_mul, mul_one, map_sub, hprod_eq] at hv0
      have hncC : E.eval (ncC (chargeSign ℚ (b v))) = chargeSign ℚ (b v) := by
        have hsm : ncC (chargeSign ℚ (b v)) = (chargeSign ℚ (b v)) • (1 : NCPoly ℚ n) := by
          rw [Algebra.smul_def, mul_one]; rfl
        rw [hsm, LinearMap.map_smul, smul_eq_mul, E.norm_one, mul_one]
      rw [hncC] at hv0
      have hval : E.eval (MonoidAlgebra.single (FreeMonoid.ofList (G.inc v)) 1) =
          chargeSign ℚ (b v) := by linarith
      rw [hzw_eq, hval, chargeSign_mul_self]
    · intro P _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  simp

/-- **Unconditional `Ω(m)` Pauli `ncSoS` Degree Lower Bound on 4-Local Grid Hamiltonians
(`gridPauliHamiltonian_ncSoS_degree_lb`):**
for EVERY `m ≥ 11`, EVERY charge vector `b`, and EVERY `lam < (m + 1)^2` (in particular, `lam =
(m + 1)^2 - 1` or the true diagonal optimum `(m + 1)^2 - 2` when `totalCharge b = true`), NO
degree-`2 * ((m - 3) / 4)` Pauli `ncSoS` certificate `PauliNCSosCert` can prove
`H_{grid(m), b} ⪯ lam • I`! -/
theorem gridPauliHamiltonian_ncSoS_degree_lb (m : Nat) (hm : 11 ≤ m)
    (b : Fin (gridVertCount m m) → Bool) (lam : ℚ) (hlam : lam < (gridVertCount m m : ℚ)) :
    IsEmpty (PauliNCSosCert (gridEdgeCount m m) ((m - 3) / 4)
      (graphTseitinPauliHamiltonian (gridGraph m m) b) lam) := by
  let E := gridTseitin_ncSoS_pseudoExpectation m (by omega) b
  let L := ncSosPseudo_to_pauliPseudo E
  have hval : L.eval (graphTseitinPauliHamiltonian (gridGraph m m) b) = (gridVertCount m m : ℚ) :=
    ncSosPseudo_to_pauliPseudo_eval_hamiltonian E (gridGraph_inc_nodup m) fun v => by
      have := gridGraph_inc_length_le m v; omega
  exact pauliNCSos_empty_of_pseudoExpectation L (hval.symm ▸ hlam)

/-- **Concrete Single-Qubit Pauli Algebra & Anticommutation Witness (`pauli_xz_anticomm_decide`):**
verifies `X * Z = -(Z * X)`, `X^2 = Y^2 = Z^2 = 1`, `X * Y = i Z`, `Y * X = -i Z`, and
`X * Z ≠ Z * X` in `PauliAlg 1`. -/
theorem pauli_xz_anticomm_decide :
    let X : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .X)
    let Y : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Y)
    let Z : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Z)
    X * Z = -(Z * X) ∧ X * Z ≠ Z * X ∧
    X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 ∧
    X * Y = PauliAlg.smul GaussRat.imagUnit Z ∧
    Y * X = PauliAlg.smul (-GaussRat.imagUnit) Z := by
  let X : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .X)
  let Y : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Y)
  let Z : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Z)
  have hXZ : X * Z = -(Z * X) := PauliAlg.basis_single_XZ_anticomm (0 : Fin 1)
  have hXZ_val : X * Z = PauliAlg.smul (-GaussRat.imagUnit) Y := by
    dsimp only [X, Y, Z]
    rw [PauliAlg.basis_mul_basis]
    have hph : pauliStringPhase (singlePauli (0 : Fin 1) .X) (singlePauli 0 .Z) = .mi := by decide
    have hop : pauliStringOpMul (singlePauli (0 : Fin 1) .X) (singlePauli 0 .Z) = singlePauli 0 .Y := by
      decide
    rw [hph, hop]; rfl
  have hXZ_ne : X * Z ≠ Z * X := by
    intro heq
    have h0 : X * Z = -(X * Z) := hXZ.trans (congrArg Neg.neg heq.symm)
    have hc := congrArg (fun f : PauliAlg 1 => (f.coeff (singlePauli 0 .Y)).im) h0
    rw [hXZ_val] at hc
    dsimp only [Y] at hc
    simp only [PauliAlg.neg_coeff, PauliAlg.smul_coeff, PauliAlg.basis_coeff, GaussRat.neg_im,
      GaussRat.mul_im, GaussRat.imagUnit] at hc
    norm_num at hc
  have hXY : X * Y = PauliAlg.smul GaussRat.imagUnit Z := by
    dsimp only [X, Y, Z]
    rw [PauliAlg.basis_mul_basis]
    have hph : pauliStringPhase (singlePauli (0 : Fin 1) .X) (singlePauli 0 .Y) = .pi := by decide
    have hop : pauliStringOpMul (singlePauli (0 : Fin 1) .X) (singlePauli 0 .Y) = singlePauli 0 .Z := by
      decide
    rw [hph, hop]; rfl
  have hYX : Y * X = PauliAlg.smul (-GaussRat.imagUnit) Z := by
    dsimp only [X, Y, Z]
    rw [PauliAlg.basis_mul_basis]
    have hph : pauliStringPhase (singlePauli (0 : Fin 1) .Y) (singlePauli 0 .X) = .mi := by decide
    have hop : pauliStringOpMul (singlePauli (0 : Fin 1) .Y) (singlePauli 0 .X) = singlePauli 0 .Z := by
      decide
    rw [hph, hop]; rfl
  exact ⟨hXZ, hXZ_ne, PauliAlg.basis_mul_self _, PauliAlg.basis_mul_self _,
    PauliAlg.basis_mul_self _, hXY, hYX⟩

/-- **Concrete Pauli `ncSoS` Separation Witness (`pauli_xz_ncSoS_17_12_witness`):**
on `1` qubit, `H = X + Z` has classical/commutative maximum `2`, yet in non-commutative Pauli
`ncSoS` admits the explicit degree-`2` (`d = 1`) certificate
`(17 / 12) • 1 - (X + Z) = (1 / 3) • ((3 / 2) • 1 - X - Z)^* ((3 / 2) • 1 - X - Z)` (`17/12 < 2`),
whereas at degree `0` (`d = 0`), `IsEmpty (PauliNCSosCert 1 0 (X + Z) (17 / 12))`! -/
theorem pauli_xz_ncSoS_17_12_witness :
    let X : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .X)
    let Z : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Z)
    let H : PauliAlg 1 := X + Z
    let f : PauliAlg 1 := PauliAlg.ratSmul (3 / 2) 1 - X - Z
    (PauliAlg.ratSmul (17 / 12) 1 - H = PauliAlg.ratSmul (1 / 3) (PauliAlg.star f * f)) ∧
    Nonempty (PauliNCSosCert 1 1 H (17 / 12)) ∧
    IsEmpty (PauliNCSosCert 1 0 H (17 / 12)) := by
  let X : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .X)
  let Z : PauliAlg 1 := PauliAlg.basis (singlePauli 0 .Z)
  let H : PauliAlg 1 := X + Z
  let f : PauliAlg 1 := PauliAlg.ratSmul (3 / 2) 1 - X - Z
  have hstar_f : PauliAlg.star f = f := by
    dsimp only [f, X, Z]
    rw [PauliAlg.star_sub, PauliAlg.star_sub, PauliAlg.star_ratSmul, PauliAlg.star_one,
      PauliAlg.star_basis, PauliAlg.star_basis]
  have hid : PauliAlg.ratSmul (17 / 12) 1 - H = PauliAlg.ratSmul (1 / 3) (PauliAlg.star f * f) := by
    rw [hstar_f]
    have hXZ : X * Z = -(Z * X) := PauliAlg.basis_single_XZ_anticomm (0 : Fin 1)
    have hXX : X * X = 1 := PauliAlg.basis_mul_self _
    have hZZ : Z * Z = 1 := PauliAlg.basis_mul_self _
    have hsq : f * f = PauliAlg.ratSmul (17 / 4) 1 - PauliAlg.ratSmul 3 X - PauliAlg.ratSmul 3 Z := by
      dsimp only [f]
      rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub,
        PauliAlg.ratSmul, PauliAlg.smul_mul, PauliAlg.mul_smul, PauliAlg.smul_mul,
        PauliAlg.mul_smul, PauliAlg.smul_mul, PauliAlg.mul_smul, PauliAlg.smul_smul,
        one_mul, mul_one, hXX, hZZ, hXZ]
      ext P
      simp only [one_mul, mul_one, PauliAlg.sub_coeff, PauliAlg.neg_coeff, PauliAlg.ratSmul_coeff,
        PauliAlg.smul_coeff]
      have h17 : GaussRat.ofRat (17 / 4) =
          GaussRat.ofRat (3 / 2) * GaussRat.ofRat (3 / 2) + 1 + 1 := by
        rw [← GaussRat.ofRat_mul, ← GaussRat.ofRat_one, ← GaussRat.ofRat_add, ← GaussRat.ofRat_add]
        norm_num
      have h3 : GaussRat.ofRat 3 = GaussRat.ofRat (3 / 2) + GaussRat.ofRat (3 / 2) := by
        rw [← GaussRat.ofRat_add]; norm_num
      rw [h17, h3]; ring
    rw [hsq]
    dsimp only [H]
    ext P
    simp only [PauliAlg.add_coeff, PauliAlg.sub_coeff, PauliAlg.ratSmul_coeff]
    have h1712 : GaussRat.ofRat (17 / 12) = GaussRat.ofRat (1 / 3) * GaussRat.ofRat (17 / 4) := by
      rw [← GaussRat.ofRat_mul]; norm_num
    have h13 : GaussRat.ofRat (1 / 3) * GaussRat.ofRat 3 = 1 := by
      rw [← GaussRat.ofRat_mul]; norm_num
    rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← h1712, h13, one_mul]
    ring
  have hcert : PauliNCSosCert 1 1 H (17 / 12) :=
    { terms := [(1 / 3, f)]
      weights_nonneg := fun t ht => by
        simp only [List.mem_singleton] at ht; subst ht; norm_num
      deg_le := fun t ht => by
        simp only [List.mem_singleton] at ht; subst ht
        intro P hP
        have hle : pauliWeight P ≤ 1 := by
          unfold pauliWeight
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        omega
      cert_eq := by simpa using hid }
  have hXne : singlePauli (0 : Fin 1) .X ≠ pauliId 1 := by decide
  have hYne : singlePauli (0 : Fin 1) .Y ≠ pauliId 1 := by decide
  have hZne : singlePauli (0 : Fin 1) .Z ≠ pauliId 1 := by decide
  -- Degree-0 pseudo-expectation sending `1 ↦ 1, X ↦ 1, Z ↦ 1` (`L(H) = 2 > 17/12`).
  let L0 : PauliPseudoExpectation 1 0 :=
    { eval := fun g => (g.coeff (pauliId 1)).re + (g.coeff (singlePauli 0 .X)).re +
        (g.coeff (singlePauli 0 .Z)).re
      eval_add := fun a b => by simp; ring
      eval_ratSmul := fun q a => by simp; ring
      eval_one := by simp [hXne, hZne]
      eval_sq_nonneg := fun g hg => by
        have hX0 : g.coeff (singlePauli 0 .X) = 0 := hg _ (by decide)
        have hY0 : g.coeff (singlePauli 0 .Y) = 0 := hg _ (by decide)
        have hZ0 : g.coeff (singlePauli 0 .Z) = 0 := hg _ (by decide)
        have hg_eq : g = PauliAlg.smul (g.coeff (pauliId 1)) 1 := by
          ext P
          have hP : P = pauliId 1 ∨ P = singlePauli 0 .X ∨ P = singlePauli 0 .Y ∨
              P = singlePauli 0 .Z := by
            cases h0 : P 0
            · left; funext i; fin_cases i; exact h0
            · right; left; funext i; fin_cases i; exact h0
            · right; right; left; funext i; fin_cases i; exact h0
            · right; right; right; funext i; fin_cases i; exact h0
          rcases hP with rfl | rfl | rfl | rfl
          · simp
          · simp [hX0, hXne]
          · simp [hY0, hYne]
          · simp [hZ0, hZne]
        have hcs : (g.coeff (pauliId 1)).conj * g.coeff (pauliId 1) =
            GaussRat.ofRat (g.coeff (pauliId 1)).normSq := by
          apply GaussRat.ext_mk
          · simp [GaussRat.normSq]
          · simp [GaussRat.normSq]; ring
        rw [hg_eq, PauliAlg.star_smul, PauliAlg.star_one, PauliAlg.smul_mul, PauliAlg.mul_smul,
          PauliAlg.smul_smul, mul_one, hcs]
        have h1 : ((PauliAlg.smul (GaussRat.ofRat (g.coeff (pauliId 1)).normSq)
            (1 : PauliAlg 1)).coeff (pauliId 1)).re = (g.coeff (pauliId 1)).normSq := by
          simp
        have h2 : ((PauliAlg.smul (GaussRat.ofRat (g.coeff (pauliId 1)).normSq)
            (1 : PauliAlg 1)).coeff (singlePauli 0 .X)).re = 0 := by
          simp [hXne]
        have h3 : ((PauliAlg.smul (GaussRat.ofRat (g.coeff (pauliId 1)).normSq)
            (1 : PauliAlg 1)).coeff (singlePauli 0 .Z)).re = 0 := by
          simp [hZne]
        rw [h1, h2, h3, add_zero, add_zero]
        exact GaussRat.normSq_nonneg _ }
  have hL0H : L0.eval H = 2 := by
    have hXZne : singlePauli (0 : Fin 1) .X ≠ singlePauli 0 .Z := by decide
    dsimp only [L0, H, X, Z]
    simp [hXne.symm, hZne.symm, hXZne, hXZne.symm]
    norm_num
  exact ⟨hid, ⟨hcert⟩, pauliNCSos_empty_of_pseudoExpectation L0 (by rw [hL0H]; norm_num)⟩

/-! ## Section 5: Regev `LWE` Encryption & Post-Quantum Hardness of `TC⁰`-Frege Weak Automatability
(`doi:10.1007/s00037-025-00271-w`, `arXiv:2402.10351`) -/

/-- Parameters `(n, m, q, B)` for Regev `LWE` public-key bit encryption with exact decryption
correctness margin `4 * m * B + 2 < q`. -/
structure LWEParams where
  -- Secret dimension `n`.
  n : Nat
  -- Number of public-key samples `m`.
  m : Nat
  -- Ring modulus `q ≥ 2`.
  q : Nat
  -- Per-sample error bound `B`.
  B : Nat
  -- Modulus is at least `2`.
  hq : 2 ≤ q
  -- Total decryption error stays strictly below `q / 4` (`4 * m * B + 2 < q`).
  hNoise : 4 * m * B + 2 < q

/-- Centered modular magnitude `min(x.val, q - x.val) : Nat` of `x : ZMod q`. -/
def centeredAbs (q : Nat) (x : ZMod q) : Nat :=
  min x.val (q - x.val)

/-- `centeredAbs q 0 = 0`. -/
@[simp] lemma centeredAbs_zero (q : Nat) : centeredAbs q 0 = 0 := by
  simp [centeredAbs]

/-- `centeredAbs q (-x) = centeredAbs q x` for `q ≥ 2`. -/
lemma centeredAbs_neg {q : Nat} (hq : 2 ≤ q) (x : ZMod q) :
    centeredAbs q (-x) = centeredAbs q x := by
  have : NeZero q := ⟨by omega⟩
  unfold centeredAbs
  by_cases hx : x.val = 0
  · have hx0 : x = 0 := by
      have := ZMod.natCast_zmod_val x; rw [hx, Nat.cast_zero] at this; exact this.symm
    subst hx0; simp
  · have hlt : x.val < q := ZMod.val_lt x
    have hnv : (-x).val = q - x.val := by
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    rw [hnv]
    have hsub : q - (q - x.val) = x.val := by omega
    rw [hsub, min_comm]

/-- Subadditivity of `centeredAbs` under modular addition (`q ≥ 2`). -/
lemma centeredAbs_add_le {q : Nat} (hq : 2 ≤ q) (x y : ZMod q) :
    centeredAbs q (x + y) ≤ centeredAbs q x + centeredAbs q y := by
  have : NeZero q := ⟨by omega⟩
  have hx : x.val < q := ZMod.val_lt x
  have hy : y.val < q := ZMod.val_lt y
  have hadd : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
  unfold centeredAbs
  rw [hadd]
  by_cases hsum : x.val + y.val < q
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hmod : (x.val + y.val) % q = x.val + y.val - q := by
      have hlt2 : x.val + y.val - q < q := by omega
      have heq : x.val + y.val = (x.val + y.val - q) + q := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    omega

/-- Finite-sum triangle inequality for `centeredAbs`. -/
lemma centeredAbs_sum_le {q : Nat} (hq : 2 ≤ q) {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    centeredAbs q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, centeredAbs q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (centeredAbs_add_le hq _ _) (Nat.add_le_add_left ih _)

/-- Centered magnitude of `(q / 2 : ZMod q)` is exactly `q / 2`. -/
lemma centeredAbs_half {q : Nat} (hq : 2 ≤ q) :
    centeredAbs q ((q / 2 : Nat) : ZMod q) = q / 2 := by
  have : NeZero q := ⟨by omega⟩
  have hlt : q / 2 < q := by omega
  have hv : (((q / 2 : Nat) : ZMod q)).val = q / 2 := ZMod.val_natCast_of_lt hlt
  unfold centeredAbs
  rw [hv]
  omega

/-- Regev bit-decryption threshold function: returns `true` iff `4 * centeredAbs q z ≥ q`. -/
def regevDecryptBit (q : Nat) (z : ZMod q) : Bool :=
  decide (q ≤ 4 * centeredAbs q z)

/-- Exact threshold correctness for `0`-bit noise (`4 * centeredAbs q e + 2 < q`). -/
lemma regevDecryptBit_small {q : Nat} {e : ZMod q} (h : 4 * centeredAbs q e + 2 < q) :
    regevDecryptBit q e = false := by
  unfold regevDecryptBit
  exact decide_eq_false (by omega)

/-- Exact threshold correctness for `1`-bit shifted noise `e + ⌊q / 2⌋`. -/
lemma regevDecryptBit_shifted {q : Nat} (hq : 2 ≤ q) {e : ZMod q}
    (h : 4 * centeredAbs q e + 2 < q) :
    regevDecryptBit q (e + ((q / 2 : Nat) : ZMod q)) = true := by
  unfold regevDecryptBit
  apply decide_eq_true
  have htri := centeredAbs_add_le hq (e + ((q / 2 : Nat) : ZMod q)) (-e)
  have hcancel : e + ((q / 2 : Nat) : ZMod q) + -e = ((q / 2 : Nat) : ZMod q) := by ring
  rw [hcancel, centeredAbs_half hq, centeredAbs_neg hq] at htri
  omega

/-- Regev `LWE` public key `(A, b = A s + e)` together with its trapdoor secret `(s, e)`. -/
structure LWEPublicKey (p : LWEParams) where
  -- Public matrix `A ∈ (ZMod q)^{m × n}`.
  A : Fin p.m → Fin p.n → ZMod p.q
  -- Secret vector `s ∈ (ZMod q)^n`.
  s : Fin p.n → ZMod p.q
  -- Short error vector `e ∈ (ZMod q)^m`.
  e : Fin p.m → ZMod p.q
  -- Every error coordinate satisfies `centeredAbs q (e i) ≤ B`.
  e_small : ∀ i : Fin p.m, centeredAbs p.q (e i) ≤ p.B

/-- Public vector `b = A s + e ∈ (ZMod q)^m` of an `LWEPublicKey`. -/
def LWEPublicKey.b {p : LWEParams} (pk : LWEPublicKey p) (i : Fin p.m) : ZMod p.q :=
  (∑ j : Fin p.n, pk.A i j * pk.s j) + pk.e i

/-- Regev ciphertext `(u, v) ∈ (ZMod q)^n × ZMod q`. -/
abbrev LWECiphertext (p : LWEParams) := (Fin p.n → ZMod p.q) × ZMod p.q

/-- Regev subset-sum encryption of bit `μ : Bool` with randomness `r : Fin p.m → Bool`. -/
def regevEncrypt {p : LWEParams} (pk : LWEPublicKey p) (r : Fin p.m → Bool) (μ : Bool) :
    LWECiphertext p :=
  (fun j => ∑ i : Fin p.m, if r i then pk.A i j else 0,
   (∑ i : Fin p.m, if r i then pk.b i else 0) + if μ then ((p.q / 2 : Nat) : ZMod p.q) else 0)

/-- Regev decryption `v - ⟨u, s⟩` followed by threshold rounding. -/
def regevDecrypt {p : LWEParams} (pk : LWEPublicKey p) (ct : LWECiphertext p) : Bool :=
  regevDecryptBit p.q (ct.2 - ∑ j : Fin p.n, ct.1 j * pk.s j)

/-- Exact decryption residual algebra: `v - ⟨u, s⟩ = ∑_{r_i = 1} e_i + μ · ⌊q / 2⌋`. -/
lemma regev_decrypt_residual {p : LWEParams} (pk : LWEPublicKey p) (r : Fin p.m → Bool) (μ : Bool) :
    (regevEncrypt pk r μ).2 - ∑ j : Fin p.n, (regevEncrypt pk r μ).1 j * pk.s j =
      (∑ i : Fin p.m, if r i then pk.e i else 0) + if μ then ((p.q / 2 : Nat) : ZMod p.q) else 0 := by
  dsimp only [regevEncrypt, LWEPublicKey.b]
  have hswap : (∑ j : Fin p.n, (∑ i : Fin p.m, if r i then pk.A i j else 0) * pk.s j) =
      ∑ i : Fin p.m, if r i then ∑ j : Fin p.n, pk.A i j * pk.s j else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hsplit : (∑ i : Fin p.m, if r i then (∑ j : Fin p.n, pk.A i j * pk.s j) + pk.e i else 0) =
      (∑ i : Fin p.m, if r i then ∑ j : Fin p.n, pk.A i j * pk.s j else 0) +
      (∑ i : Fin p.m, if r i then pk.e i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hswap, hsplit]
  ring

/-- Total encryption noise is strictly bounded by `m * B`. -/
lemma regev_noise_bound {p : LWEParams} (pk : LWEPublicKey p) (r : Fin p.m → Bool) :
    centeredAbs p.q (∑ i : Fin p.m, if r i then pk.e i else 0) ≤ p.m * p.B := by
  refine le_trans (centeredAbs_sum_le p.hq Finset.univ _) ?_
  calc ∑ i : Fin p.m, centeredAbs p.q (if r i then pk.e i else 0)
      ≤ ∑ _i : Fin p.m, p.B := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact pk.e_small i
          · simp
    _ = p.m * p.B := by simp

/-- **Regev `0`-Bit Decryption Correctness (`regevDecrypt_encrypt_false`):**
for EVERY `r`, `regevDecrypt pk (regevEncrypt pk r false) = false`. -/
theorem regevDecrypt_encrypt_false {p : LWEParams} (pk : LWEPublicKey p) (r : Fin p.m → Bool) :
    regevDecrypt pk (regevEncrypt pk r false) = false := by
  unfold regevDecrypt
  rw [regev_decrypt_residual]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hb4 : 4 * centeredAbs p.q (∑ i : Fin p.m, if r i then pk.e i else 0) ≤ 4 * (p.m * p.B) :=
    Nat.mul_le_mul_left 4 (regev_noise_bound pk r)
  have hmul : 4 * (p.m * p.B) = 4 * p.m * p.B := (Nat.mul_assoc 4 p.m p.B).symm
  have hn := p.hNoise
  exact regevDecryptBit_small (by omega)

/-- **Regev `1`-Bit Decryption Correctness (`regevDecrypt_encrypt_true`):**
for EVERY `r`, `regevDecrypt pk (regevEncrypt pk r true) = true`. -/
theorem regevDecrypt_encrypt_true {p : LWEParams} (pk : LWEPublicKey p) (r : Fin p.m → Bool) :
    regevDecrypt pk (regevEncrypt pk r true) = true := by
  unfold regevDecrypt
  rw [regev_decrypt_residual]
  simp only [↓reduceIte]
  have hb4 : 4 * centeredAbs p.q (∑ i : Fin p.m, if r i then pk.e i else 0) ≤ 4 * (p.m * p.B) :=
    Nat.mul_le_mul_left 4 (regev_noise_bound pk r)
  have hmul : 4 * (p.m * p.B) = 4 * p.m * p.B := (Nat.mul_assoc 4 p.m p.B).symm
  have hn := p.hNoise
  exact regevDecryptBit_shifted p.hq (by omega)

/-- `NP` language `L₀(pk)` of valid Regev encryptions of `0`. -/
def InLWE0 {p : LWEParams} (pk : LWEPublicKey p) (ct : LWECiphertext p) : Prop :=
  ∃ r : Fin p.m → Bool, ct = regevEncrypt pk r false

/-- `NP` language `L₁(pk)` of valid Regev encryptions of `1`. -/
def InLWE1 {p : LWEParams} (pk : LWEPublicKey p) (ct : LWECiphertext p) : Prop :=
  ∃ r : Fin p.m → Bool, ct = regevEncrypt pk r true

/-- **Unconditional Regev `LWE` Disjoint-`NP`-Pair Theorem (`regev_ct0_ct1_disjoint`):**
the ciphertext languages `InLWE0 pk` and `InLWE1 pk` are strictly disjoint (`¬ (InLWE0 ∧ InLWE1)`). -/
theorem regev_ct0_ct1_disjoint {p : LWEParams} (pk : LWEPublicKey p) (ct : LWECiphertext p) :
    ¬ (InLWE0 pk ct ∧ InLWE1 pk ct) := by
  rintro ⟨⟨r0, rfl⟩, ⟨r1, heq⟩⟩
  have h0 := regevDecrypt_encrypt_false pk r0
  have h1 := regevDecrypt_encrypt_true pk r1
  rw [heq] at h0
  rw [h0] at h1
  cases h1

/-- **Propositional `TC⁰`-Frege Disjoint-Pair Compiler (`LWEDisjointCNFCompiler p pk d S`):**
compiles each candidate ciphertext `ct` into a propositional CNF `disjCNF ct` asserting
"`ct ∈ L₁(pk)`" such that:
1. Every `ct ∈ L₀(pk)` yields an unsatisfiable CNF with a depth-`d` `PNP.TC0Frege.PKTRefutation`
   of symbol size `≤ S` (using `TC⁰` iterated modular addition / threshold gates to verify
   decryption to `0`!), and
2. Every `ct ∈ L₁(pk)` yields a satisfiable CNF (`¬ (disjCNF ct).Unsatisfiable`). -/
structure LWEDisjointCNFCompiler (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat) where
  -- Number of propositional variables in the compiled CNF.
  varCount : Nat
  -- Compiled propositional CNF encoding "`ct ∈ L₁(pk)`".
  disjCNF : LWECiphertext p → CNF varCount
  -- Every `ct ∈ L₀(pk)` admits a depth-`d` `TC⁰`-Frege (`PKT`) refutation of size `≤ S`.
  refute_of_ct0 : ∀ ct, InLWE0 pk ct →
    ∃ π : PKTRefutation (disjCNF ct) d, π.symbolSize ≤ S
  -- Every `ct ∈ L₁(pk)` yields a satisfiable CNF (`¬ Unsatisfiable`).
  sat_of_ct1 : ∀ ct, InLWE1 pk ct → ¬ (disjCNF ct).Unsatisfiable

/-- **Classical or Quantum (`BQP`) Weak Automator for `TC⁰`-Frege (`IsWeakAutomatorForTC0Frege d`):**
a probabilistic (classical `BPP` or quantum `BQP`) procedure with rational acceptance probability
`accProb φ S ∈ [0, 1]` that accepts with probability `≥ 2/3` on every CNF having a depth-`d`
`PNP.TC0Frege.PKTRefutation` of symbol size `≤ S`, and accepts with probability `≤ 1/3` on every
satisfiable CNF (by soundness of the target proof system). -/
structure IsWeakAutomatorForTC0Frege (d : Nat)
    (accProb : ∀ {n : Nat}, CNF n → Nat → ℚ) : Prop where
  -- Probabilities lie in `[0, 1]`.
  prob_bounds : ∀ {n : Nat} (φ : CNF n) (S : Nat), 0 ≤ accProb φ S ∧ accProb φ S ≤ 1
  -- Completeness: accepts with probability `≥ 2/3` whenever a size-`≤ S` `TC⁰`-Frege refutation exists.
  complete_on_short_pkt : ∀ {n : Nat} (φ : CNF n) (S : Nat),
    (∃ π : PKTRefutation φ d, π.symbolSize ≤ S) → (2 : ℚ) / 3 ≤ accProb φ S
  -- Soundness: accepts with probability `≤ 1/3` on every satisfiable CNF.
  sound_on_sat : ∀ {n : Nat} (φ : CNF n) (S : Nat),
    ¬ φ.Unsatisfiable → accProb φ S ≤ (1 : ℚ) / 3

/-- Exact rational expectation of a function `D : LWECiphertext p → ℚ` over the uniform encryption
distribution `Enc(pk, μ)` (`2^m` equally likely subset vectors `r : Fin p.m → Bool`). -/
def regevEncExpectation {p : LWEParams} (pk : LWEPublicKey p) (μ : Bool)
    (D : LWECiphertext p → ℚ) : ℚ :=
  (∑ r : Fin p.m → Bool, D (regevEncrypt pk r μ)) / ((Fintype.card (Fin p.m → Bool) : ℚ))

/-- Exact rational expectation of `D : LWECiphertext p → ℚ` over the uniform ciphertext space
`(ZMod q)^n × ZMod q` (valid whenever `q ≥ 2`). -/
noncomputable def uniformCiphertextExpectation {p : LWEParams} (D : LWECiphertext p → ℚ) : ℚ :=
  haveI : NeZero p.q := ⟨by have := p.hq; omega⟩
  (∑ ct : LWECiphertext p, D ct) / ((Fintype.card (LWECiphertext p) : ℚ))

/-- **Post-Quantum Arteche–Carenini–Gray Reduction (`weak_automatable_tc0Frege_breaks_lwe_indcpa`,
`doi:10.1007/s00037-025-00271-w`, `arXiv:2402.10351`):**
given ANY `LWEDisjointCNFCompiler p pk d S` and ANY classical or quantum (`BQP`) weak automator
`accProb` for depth-`d` `TC⁰`-Frege (`tc0PKFregeSystem d`), the single-query black-box distinguisher
`D(ct) := accProb (C.disjCNF ct) S` separates `Enc(pk, 0)` from `Enc(pk, 1)` with exact IND-CPA
distinguishing advantage `≥ 1/3` (and pointwise separates EVERY `ct₀ ∈ L₀(pk)` from EVERY
`ct₁ ∈ L₁(pk)` by `≥ 1/3`)! -/
theorem weak_automatable_tc0Frege_breaks_lwe_indcpa {p : LWEParams} {pk : LWEPublicKey p}
    {d S : Nat} (C : LWEDisjointCNFCompiler p pk d S)
    (accProb : ∀ {n : Nat}, CNF n → Nat → ℚ)
    (hW : IsWeakAutomatorForTC0Frege d accProb) :
    let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
    (∀ ct0 ct1, InLWE0 pk ct0 → InLWE1 pk ct1 → (1 : ℚ) / 3 ≤ D ct0 - D ct1) ∧
    (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D := by
  intro D
  have h0 : ∀ ct, InLWE0 pk ct → (2 : ℚ) / 3 ≤ D ct :=
    fun ct hct => hW.complete_on_short_pkt (C.disjCNF ct) S (C.refute_of_ct0 ct hct)
  have h1 : ∀ ct, InLWE1 pk ct → D ct ≤ (1 : ℚ) / 3 :=
    fun ct hct => hW.sound_on_sat (C.disjCNF ct) S (C.sat_of_ct1 ct hct)
  refine ⟨fun ct0 ct1 hct0 hct1 => by have := h0 ct0 hct0; have := h1 ct1 hct1; linarith, ?_⟩
  unfold regevEncExpectation
  have hcard_pos : (0 : ℚ) < (Fintype.card (Fin p.m → Bool) : ℚ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum0 : (Fintype.card (Fin p.m → Bool) : ℚ) * ((2 : ℚ) / 3) ≤
      ∑ r : Fin p.m → Bool, D (regevEncrypt pk r false) := by
    calc (Fintype.card (Fin p.m → Bool) : ℚ) * ((2 : ℚ) / 3)
        = ∑ _r : Fin p.m → Bool, ((2 : ℚ) / 3) := by simp
      _ ≤ ∑ r : Fin p.m → Bool, D (regevEncrypt pk r false) :=
          Finset.sum_le_sum fun r _ => h0 _ ⟨r, rfl⟩
  have hsum1 : ∑ r : Fin p.m → Bool, D (regevEncrypt pk r true) ≤
      (Fintype.card (Fin p.m → Bool) : ℚ) * ((1 : ℚ) / 3) := by
    calc ∑ r : Fin p.m → Bool, D (regevEncrypt pk r true)
        ≤ ∑ _r : Fin p.m → Bool, ((1 : ℚ) / 3) :=
          Finset.sum_le_sum fun r _ => h1 _ ⟨r, rfl⟩
      _ = (Fintype.card (Fin p.m → Bool) : ℚ) * ((1 : ℚ) / 3) := by simp
  have hdiv0 : (2 : ℚ) / 3 ≤
      (∑ r : Fin p.m → Bool, D (regevEncrypt pk r false)) / (Fintype.card (Fin p.m → Bool) : ℚ) := by
    rw [le_div_iff₀ hcard_pos]; linarith
  have hdiv1 :
      (∑ r : Fin p.m → Bool, D (regevEncrypt pk r true)) / (Fintype.card (Fin p.m → Bool) : ℚ) ≤
      (1 : ℚ) / 3 := by
    rw [div_le_iff₀ hcard_pos]; linarith
  linarith

/-- **Hybrid Triangle Inequality (`indcpa_advantage_implies_decision_lwe_gap`):**
any distinguisher `D` achieving `≥ 1/3` IND-CPA advantage between `Enc(pk, 0)` and `Enc(pk, 1)`
necessarily distinguishes at least one of `Enc(pk, 0)` or `Enc(pk, 1)` from the uniform ciphertext
distribution with advantage `≥ 1/6` (breaking `Decision-LWE` / Regev pseudorandomness). -/
theorem indcpa_advantage_implies_decision_lwe_gap {p : LWEParams} (pk : LWEPublicKey p)
    (D : LWECiphertext p → ℚ)
    (hadv : (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D) :
    (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk false D - uniformCiphertextExpectation D) ∨
    (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk true D - uniformCiphertextExpectation D) := by
  let a := regevEncExpectation pk false D - uniformCiphertextExpectation D
  let b := regevEncExpectation pk true D - uniformCiphertextExpectation D
  have hab : (1 : ℚ) / 3 ≤ a - b := by dsimp [a, b]; linarith
  by_contra h
  push Not at h
  have ha : a < (1 : ℚ) / 6 := by
    have := h.1; unfold ratAbs at this; split_ifs at this <;> linarith
  have hb : -((1 : ℚ) / 6) < b := by
    have := h.2; unfold ratAbs at this; split_ifs at this <;> linarith
  linarith

/-! ### Section 6: Concrete Executable `q = 17` Regev `LWE` Witness & Depth-`1` `PKTRefutation` -/

/-- Concrete Regev `LWE` parameter set `n = 2, m = 2, q = 17, B = 1` (`4*2*1 + 2 = 10 < 17`). -/
def lweParams17 : LWEParams where
  n := 2
  m := 2
  q := 17
  B := 1
  hq := by decide
  hNoise := by decide

/-- Concrete Regev `LWE` public key over `ZMod 17` with `A = [[3, 5], [7, 11]]`, `s = [4, 9]`,
`e = [1, 16]` (`16 ≡ -1 mod 17`, so `centeredAbs 17 = 1 ≤ B`). -/
def lwePK17 : LWEPublicKey lweParams17 where
  A i j := match i.val, j.val with
    | 0, 0 => (3 : ZMod 17)
    | 0, 1 => (5 : ZMod 17)
    | 1, 0 => (7 : ZMod 17)
    | _, _ => (11 : ZMod 17)
  s j := match j.val with
    | 0 => (4 : ZMod 17)
    | _ => (9 : ZMod 17)
  e i := match i.val with
    | 0 => (1 : ZMod 17)
    | _ => (16 : ZMod 17)
  e_small i := by fin_cases i <;> decide

/-- Concrete Regev ciphertext encrypting `false` (`0`) under `lwePK17` with `r = (true, true)`. -/
def lweCT0_17 : LWECiphertext lweParams17 :=
  regevEncrypt lwePK17 (fun _ => true) false

/-- Concrete Regev ciphertext encrypting `true` (`1`) under `lwePK17` with `r = (true, true)`. -/
def lweCT1_17 : LWECiphertext lweParams17 :=
  regevEncrypt lwePK17 (fun _ => true) true

/-- **Concrete `decide` Witness — Regev `LWE` (`q = 17`) Encryption / Decryption / Disjointness
(`lwe17_concrete_witness`):**
verifies decryption on all `4` randomness vectors for both bits `0` and `1` by `decide`, and
certifies strict membership/non-membership `ct₀ ∈ L₀ \ L₁` and `ct₁ ∈ L₁ \ L₀`. -/
theorem lwe17_concrete_witness :
    (∀ r : Fin 2 → Bool, regevDecrypt lwePK17 (regevEncrypt lwePK17 r false) = false) ∧
    (∀ r : Fin 2 → Bool, regevDecrypt lwePK17 (regevEncrypt lwePK17 r true) = true) ∧
    InLWE0 lwePK17 lweCT0_17 ∧ ¬ InLWE1 lwePK17 lweCT0_17 ∧
    InLWE1 lwePK17 lweCT1_17 ∧ ¬ InLWE0 lwePK17 lweCT1_17 := by
  refine ⟨by decide, by decide, ⟨fun _ => true, rfl⟩,
    fun h1 => regev_ct0_ct1_disjoint lwePK17 lweCT0_17 ⟨⟨fun _ => true, rfl⟩, h1⟩,
    ⟨fun _ => true, rfl⟩,
    fun h0 => regev_ct0_ct1_disjoint lwePK17 lweCT1_17 ⟨h0, ⟨fun _ => true, rfl⟩⟩⟩

/-- Concrete 2-variable disjointness CNF for `lwePK17`: includes the 2-literal blocking clause
for each randomness vector `(b0, b1) ∈ {false, true}^2` whose `1`-encryption differs from `ct`. -/
def lweDisjCNF17 (ct : LWECiphertext lweParams17) : CNF 2 :=
  ([(false, false), (false, true), (true, false), (true, true)].filter fun p =>
    decide (regevEncrypt lwePK17 (fun i => if i.val = 0 then p.1 else p.2) true ≠ ct)).map
    fun p => [⟨0, !p.1⟩, ⟨1, !p.2⟩]

/-- Explicit 35-step depth-`1` `PNP.TC0Frege.PKTStep` trace refuting the 4 complete 2-clauses
`[x₀, x₁]`, `[x₀, ¬x₁]`, `[¬x₀, x₁]`, `[¬x₀, ¬x₁]`. -/
def pktAllFourClausesSteps2 : List (PKTStep 2) :=
  let c00 : Clause 2 := [⟨0, true⟩, ⟨1, true⟩]
  let c01 : Clause 2 := [⟨0, true⟩, ⟨1, false⟩]
  let c10 : Clause 2 := [⟨0, false⟩, ⟨1, true⟩]
  let c11 : Clause 2 := [⟨0, false⟩, ⟨1, false⟩]
  let v0 : PKTFormula 2 := .var 0
  let v1 : PKTFormula 2 := .var 1
  let nv0 : PKTFormula 2 := .neg v0
  let nv1 : PKTFormula 2 := .neg v1
  let o00 : PKTFormula 2 := .orList [v0, v1]
  let o01 : PKTFormula 2 := .orList [v0, nv1]
  let o10 : PKTFormula 2 := .orList [nv0, v1]
  let o11 : PKTFormula 2 := .orList [nv0, nv1]
  [ -- 0..3: hypotheses
    .hyp c00, .hyp c01, .hyp c10, .hyp c11,
    -- 4..5: axioms
    .ax v0, .ax v1,
    -- 6..10: derive `[] ⇒ [v0, v1]` from `c00`
    .struct 5 [v1] [v0, v1],
    .struct 4 [v0] [v0, v1],
    .orL [7, 6] [v0, v1] [] [v0, v1],
    .struct 0 [] [o00, v0, v1],
    .cut 9 8 o00 [] [v0, v1],
    -- 11..16: derive `[v1] ⇒ [v0]` from `c01`
    .struct 5 [v1] [v1, v0],
    .negL 11 v1 [v1] [v0],
    .struct 4 [v0, v1] [v0],
    .orL [13, 12] [v0, nv1] [v1] [v0],
    .struct 1 [v1] [o01, v0],
    .cut 15 14 o01 [v1] [v0],
    -- 17..18: derive `[] ⇒ [v0]`
    .struct 10 [] [v1, v0],
    .cut 17 16 v1 [] [v0],
    -- 19..24: derive `[v0] ⇒ [v1]` from `c10`
    .struct 4 [v0] [v0, v1],
    .negL 19 v0 [v0] [v1],
    .struct 5 [v1, v0] [v1],
    .orL [20, 21] [nv0, v1] [v0] [v1],
    .struct 2 [v0] [o10, v1],
    .cut 23 22 o10 [v0] [v1],
    -- 25..31: derive `[v0, v1] ⇒ []` from `c11`
    .struct 4 [v0, v1] [v0],
    .negL 25 v0 [v0, v1] [],
    .struct 5 [v0, v1] [v1],
    .negL 27 v1 [v0, v1] [],
    .orL [26, 28] [nv0, nv1] [v0, v1] [],
    .struct 3 [v0, v1] [o11],
    .cut 30 29 o11 [v0, v1] [],
    -- 32..34: derive `[v0] ⇒ []` and `[] ⇒ []`
    .struct 31 [v1, v0] [],
    .cut 24 32 v1 [v0] [],
    .cut 18 33 v0 [] [] ]

/-- Canonical full 4-clause unsatisfiable `CNF 2`. -/
def allFourClauses2 : CNF 2 :=
  [[⟨0, true⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨1, false⟩],
   [⟨0, false⟩, ⟨1, true⟩], [⟨0, false⟩, ⟨1, false⟩]]

/-- Explicit depth-`1` `PNP.TC0Frege.PKTRefutation` of `allFourClauses2` (verified by `decide`!). -/
def pktRefutationAllFour2 : PKTRefutation allFourClauses2 1 where
  steps := pktAllFourClausesSteps2
  valid := by decide
  nonempty := by decide
  last_eq := by decide
  depth_le := by decide

/-- **Concrete Instantiation of `LWEDisjointCNFCompiler` on `lwePK17` (`lweDisjCompiler17`):**
proves the `LWEDisjointCNFCompiler` interface is 100% inhabited by a live depth-`1`
`PNP.TC0Frege.PKTRefutation` of symbol size `≤ 300`! -/
def lweDisjCompiler17 : LWEDisjointCNFCompiler lweParams17 lwePK17 1 300 where
  varCount := 2
  disjCNF := lweDisjCNF17
  refute_of_ct0 := fun ct hct0 => by
    have hnot1 : ¬ InLWE1 lwePK17 ct := fun h1 => regev_ct0_ct1_disjoint lwePK17 ct ⟨hct0, h1⟩
    have hneq : ∀ p : Bool × Bool,
        regevEncrypt lwePK17 (fun i => if i.val = 0 then p.1 else p.2) true ≠ ct := by
      intro p heq; exact hnot1 ⟨fun i => if i.val = 0 then p.1 else p.2, heq.symm⟩
    have hcnf : lweDisjCNF17 ct = allFourClauses2 := by
      unfold lweDisjCNF17 allFourClauses2
      simp only [List.filter_cons, List.filter_nil,
        decide_eq_true (hneq (false, false)), decide_eq_true (hneq (false, true)),
        decide_eq_true (hneq (true, false)), decide_eq_true (hneq (true, true)),
        ↓reduceIte, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true]
    rw [hcnf]
    exact ⟨pktRefutationAllFour2, by decide⟩
  sat_of_ct1 := fun ct ⟨r, hr⟩ hunsat => by
    let a : Assignment 2 := r
    have hev : (lweDisjCNF17 ct).eval a = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      unfold lweDisjCNF17 at hc
      rw [List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      rw [List.mem_filter] at hp
      have hne : regevEncrypt lwePK17 (fun i => if i.val = 0 then p.1 else p.2) true ≠ ct :=
        of_decide_eq_true hp.2
      have hdiff : a 0 ≠ p.1 ∨ a 1 ≠ p.2 := by
        by_contra heq
        push Not at heq
        apply hne
        rw [hr]; congr 1; funext i
        fin_cases i
        · exact heq.1.symm
        · exact heq.2.symm
      rw [Clause.eval_eq_true_iff]
      rcases hdiff with h0 | h1
      · refine ⟨⟨0, !p.1⟩, List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval]
        cases hr0 : a 0 <;> cases hp1 : p.1 <;> simp [hr0, hp1] at h0 ⊢
      · refine ⟨⟨1, !p.2⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval]
        cases hr1 : a 1 <;> cases hp2 : p.2 <;> simp [hr1, hp2] at h1 ⊢
    have hfalse := hunsat a
    rw [hev] at hfalse
    cases hfalse

/-- **Capstone Theorem 3 (`quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone`):**
unites Kocurek–Nirkhe (`arXiv:2511.02264`) Pauli `ncSoS` / Quantum Kikuchi spectral bounds with
Arteche–Carenini–Gray (*Comput. Complex.* 2025, `doi:10.1007/s00037-025-00271-w`,
`arXiv:2402.10351`) post-quantum `LWE` hardness of `TC⁰`-Frege weak automatability:
1. Exact Pauli `X_i Z_i = -Z_i X_i` anticommutation and faithful Parseval traciality;
2. Exact Quantum Kikuchi algebraic decomposition `∑ K^* (U * V) = N(n, k, ℓ) • H` and
   degree-`Ω(m)` Pauli `ncSoS` lower bound on 4-local grid Hamiltonians;
3. Concrete `17/12 - (X + Z)` degree-`2` Pauli `ncSoS` witness vs degree-`0` impossibility;
4. Unconditional Regev `LWE` disjointness (`regev_ct0_ct1_disjoint`), post-quantum black-box
   reduction from `TC⁰`-Frege weak automatability to `≥ 1/3` IND-CPA / `≥ 1/6` Decision-`LWE`
   advantage, and concrete depth-`1` `PKTRefutation` witness over `ZMod 17`. -/
theorem quantum_kikuchi_pauli_ncsos_and_lwe_tc0_capstone :
    (∀ (n : Nat) (i : Fin n),
      PauliAlg.basis (singlePauli i .X) * PauliAlg.basis (singlePauli i .Z) =
        -(PauliAlg.basis (singlePauli i .Z) * PauliAlg.basis (singlePauli i .X))) ∧
    (∀ (m : Nat), 11 ≤ m → ∀ (b : Fin (gridVertCount m m) → Bool) (lam : ℚ),
      lam < (gridVertCount m m : ℚ) →
      IsEmpty (PauliNCSosCert (gridEdgeCount m m) ((m - 3) / 4)
        (graphTseitinPauliHamiltonian (gridGraph m m) b) lam)) ∧
    (∀ (p : LWEParams) (pk : LWEPublicKey p) (ct : LWECiphertext p),
      ¬ (InLWE0 pk ct ∧ InLWE1 pk ct)) ∧
    (∀ (p : LWEParams) (pk : LWEPublicKey p) (d S : Nat)
      (C : LWEDisjointCNFCompiler p pk d S)
      (accProb : ∀ {n : Nat}, CNF n → Nat → ℚ),
      IsWeakAutomatorForTC0Frege d accProb →
      let D : LWECiphertext p → ℚ := fun ct => accProb (C.disjCNF ct) S
      (1 : ℚ) / 3 ≤ regevEncExpectation pk false D - regevEncExpectation pk true D ∧
      ((1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk false D - uniformCiphertextExpectation D) ∨
       (1 : ℚ) / 6 ≤ ratAbs (regevEncExpectation pk true D - uniformCiphertextExpectation D))) ∧
    (Nonempty (LWEDisjointCNFCompiler lweParams17 lwePK17 1 300) ∧
      pktRefutationAllFour2.symbolSize ≤ 300) :=
  ⟨fun _ i => PauliAlg.basis_single_XZ_anticomm i,
   fun m hm b lam hlam => gridPauliHamiltonian_ncSoS_degree_lb m hm b lam hlam,
   fun _ pk ct => regev_ct0_ct1_disjoint pk ct,
   fun _ pk _ _ C accProb hW =>
     let h := weak_automatable_tc0Frege_breaks_lwe_indcpa C accProb hW
     ⟨h.2, indcpa_advantage_implies_decision_lwe_gap pk _ h.2⟩,
   ⟨⟨lweDisjCompiler17⟩, by decide⟩⟩

end PNP.QuantumKikuchiPauliNCSosCore
