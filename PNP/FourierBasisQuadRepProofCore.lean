/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrigorievPositivstellensatzAndCharSep
import PNP.BerkholzPCSoSSASeparationCore
import PNP.PCXORSubstitutionCore

/-!
# `{±1}` Fourier Quotients, Uncancelled Quadratic Representations, & Basis Switching

Foundational algebra and proof-representation machinery for Sokolov (*STOC* 2020, §3 & App. A.2,
`doi:10.1145/3357713.3384288`) over the `{±1}` Fourier quotient `F[Y_0, …, Y_{n-1}] / ⟨Y_i^2 - 1⟩`:

1. **Canonical `{±1}` Quotient Algebra (`§1`, `FourierMLPoly R n`):**
   - Represents `R[Y] / ⟨Y_i^2 - 1⟩` directly by coefficient maps `Finset (Fin n) → R` with
     symmetric-difference convolution `(S, T) ↦ S ∆ T`, full `CommRing` / `Algebra R` (`Y_i^2 = 1`),
     `mvToFourierML`, right-inverse `fourierMLToMv`, Boolean-ideal quotient characterization,
     `msize`, `deg`, `{±1}` CNF clauses `mlClause`, restrictions `restrictVarML` / `restrictListML`,
     and coordinate permutations `permuteML`.
2. **Static `FourierSoSProof` (`SOS_{±1}`) & `Lemma 3.3` (`§2`):**
   - Defines `FourierSoSProof F eqs ineqs` over ordered fields (`ℝ`, `ℚ`) with `size`, `deg`,
     `redDeg`, soundness, uncancelled quadratic representations (`sosQuadRepTerms`, `qSize`, `qDeg`),
     **Sokolov Lemma 3.3 (`sos_qDeg_le_implies_redDeg_le_two_mul`)**, and degree-`2` `PHP^3_2` (`ℚ`).
3. **Quotient `PCR` (`FourierPCRMLProof`), Lazy Sums, & `Lemma 3.6` (`§3`):**
   - Defines `FourierPCRMLProof F axioms` directly over `FourierMLPoly F n` (negated literals as
     `-y`), soundness, lazy formal sums `lazyLines` (`O(size^2)` `qSize`), **Sokolov Lemma 3.6
     (`pcr_qDeg_le_implies_deg_le_two_mul`)**, and `ZMod 3` / `ZMod 5` verification.
4. **Forward `{0,1} → {±1}` Basis Switching (`§4`, `Lemma 3.7`):**
   - Size-tracked `bool_to_fourier_sos_switch`, `bool_to_fourier_sos_cnf_switch`, and
     `pcr_to_fourierPCRML_switch` (`2^d · S` size blowup, degree preservation). Reverse switches
     and Berkholz `{±1}` simulation (Theorem 4.4) live in `PNP.SokolovGadgetSymmetrySoSLB`.

## Prior Art & References

Extends `PNP.AlgebraicProofCore`, `PNP.PCXORSubstitutionCore`,
`PNP.GrigorievTseitinFourierCosetCore`, `PNP.GrigorievPositivstellensatzAndCharSep`,
`PNP.BerkholzPCSoSSASeparationCore`, and `PNP.AtseriasHakoniemiSizeDegree`, while crediting
`google-deepmind/formal-papers` (`SumOfSquares/{SizeDegree,FourierSOS}.lean`), `complexitylib`,
`cslib-community/cslib-frontier`, and `raresbuhai/sos-lean`.
Refs: Sokolov (*STOC* '20, `doi:10.1145/3357713.3384288`); Berkholz (*STACS* '18,
`doi:10.4230/LIPIcs.STACS.2018.11`); Atserias–Hakoniemi (*SICOMP* '21).
-/

set_option autoImplicit false

namespace PNP.FourierBasisQuadRepProofCore

open Classical in
attribute [local instance] Classical.propDecidable

open Finset BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AlgebraicProofCore (polySize polyDeg litPoly clausePoly boolAssign
  AlgNSRefutation PCProof PCStep pcLinesAux pcLines PCRProof pcrAxioms pcrToPcHom
  pcrUnvar pcrPol)
open PNP.PCXORSubstitutionCore (FourierPCStep fourierPcEvalStep fourierPcLinesAux
  fourierPcLines FourierPCProof boolToFourierHom fourierToBoolHom fourierLitPoly
  fourierClausePoly fourierAssign polyDeg_boolToFourierHom_le polyDeg_fourierToBoolHom_le
  boolToFourierHom_clausePoly eval_boolToFourierHom eval_fourierToBoolHom)
open PNP.GrigorievPositivstellensatzAndCharSep (PsatzRefutation boolBools)
open PNP.GrigorievLinearNSAndPCLowerBound (fourierBools)
open PNP.BerkholzPCSoSSASeparationCore (RealSoSSqTerm RealSoSRefutation realSoS_sound)

/-! ## Section 1: Canonical `{±1}` Multilinear Quotient Algebra `FourierMLPoly R n` -/

/-- Canonical representation of an element of the `{±1}` multilinear quotient ring
`R[Y_0, …, Y_{n-1}] / ⟨Y_i^2 - 1⟩` via its coefficient function on squarefree monomials
indexed by subsets `S : Finset (Fin n)`. -/
@[ext]
structure FourierMLPoly (R : Type) (n : Nat) where
  -- Coefficient of the squarefree `{±1}` monomial `∏ i ∈ S, Y_i`.
  coeff : Finset (Fin n) → R

namespace FourierMLPoly

section AlgebraDefs

variable {R : Type} [CommRing R] {n : Nat}

/-- Zero element of `FourierMLPoly R n`. -/
def zero : FourierMLPoly R n := ⟨fun _ => 0⟩

/-- Constant scalar embedding `C r` in `FourierMLPoly R n`. -/
def C (r : R) : FourierMLPoly R n := ⟨fun S => if S = ∅ then r else 0⟩

/-- Single squarefree monomial `∏_{i ∈ T} Y_i` in `FourierMLPoly R n`. -/
def mono (T : Finset (Fin n)) : FourierMLPoly R n := ⟨fun S => if S = T then 1 else 0⟩

/-- Indeterminate `Y_v` in `FourierMLPoly R n`. -/
def var (v : Fin n) : FourierMLPoly R n := mono {v}

/-- Pointwise sum `p + q`. -/
def add (p q : FourierMLPoly R n) : FourierMLPoly R n := ⟨fun S => p.coeff S + q.coeff S⟩

/-- Pointwise negation `-p`. -/
def neg (p : FourierMLPoly R n) : FourierMLPoly R n := ⟨fun S => -p.coeff S⟩

/-- Scalar multiplication `r • p`. -/
def smul (r : R) (p : FourierMLPoly R n) : FourierMLPoly R n := ⟨fun S => r * p.coeff S⟩

/-- Convolution product in `R[Y] / ⟨Y_i^2 - 1⟩`: `(p * q)_U = ∑_S p_S q_{S ∆ U}`. -/
def mul (p q : FourierMLPoly R n) : FourierMLPoly R n :=
  ⟨fun U => ∑ S : Finset (Fin n), p.coeff S * q.coeff (symmDiff S U)⟩

private theorem symmDiff_empty_left' {α : Type} [DecidableEq α] (U : Finset α) :
    symmDiff (∅ : Finset α) U = U := bot_symmDiff U
private theorem symmDiff_empty_right' {α : Type} [DecidableEq α] (U : Finset α) :
    symmDiff U (∅ : Finset α) = U := symmDiff_bot U
private theorem symmDiff_self_empty' {α : Type} [DecidableEq α] (U : Finset α) :
    symmDiff U U = ∅ := symmDiff_self U

private theorem symmDiff_cancel_left' {α : Type} [DecidableEq α] (S U : Finset α) :
    symmDiff S (symmDiff S U) = U := by
  ext i
  by_cases hiS : i ∈ S <;> by_cases hiU : i ∈ U <;> simp [hiU]

private theorem symmDiff_cancel_right' {α : Type} [DecidableEq α] (S U : Finset α) :
    symmDiff (symmDiff S U) U = S := by
  ext i
  by_cases hiS : i ∈ S <;> by_cases hiU : i ∈ U <;> simp [hiS]

private theorem symmDiff_cancel_mid' {α : Type} [DecidableEq α] (S U : Finset α) :
    symmDiff (symmDiff S U) S = U := by
  ext i
  by_cases hiS : i ∈ S <;> by_cases hiU : i ∈ U <;> simp [hiU]

private theorem symmDiff_left_cancel_both' {α : Type} [DecidableEq α] (S W U : Finset α) :
    symmDiff (symmDiff S W) (symmDiff S U) = symmDiff W U := by
  ext i
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ W <;> by_cases h3 : i ∈ U <;>
    simp only [mem_symmDiff, h1, h2, h3] <;> decide

private theorem mul_comm_ml (p q : FourierMLPoly R n) : mul p q = mul q p := by
  ext U
  dsimp only [mul]
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => symmDiff S U
      invFun := fun T => symmDiff T U
      left_inv := fun S => symmDiff_cancel_right' S U
      right_inv := fun T => symmDiff_cancel_right' T U }
  rw [Fintype.sum_equiv e _ (fun T => q.coeff T * p.coeff (symmDiff T U))]
  intro S
  dsimp only [e, Equiv.coe_fn_mk]
  rw [mul_comm, symmDiff_cancel_right']

private theorem mul_assoc_ml (p q r : FourierMLPoly R n) : mul (mul p q) r = mul p (mul q r) := by
  ext U
  simp only [mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun W => symmDiff S W
      invFun := fun T => symmDiff S T
      left_inv := fun W => symmDiff_cancel_left' S W
      right_inv := fun T => symmDiff_cancel_left' S T }
  refine Fintype.sum_equiv e _ _ fun W => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [mul_assoc, symmDiff_left_cancel_both']

private theorem one_mul_ml (p : FourierMLPoly R n) : mul (mono ∅) p = p := by
  ext U
  simp only [mul, mono, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, symmDiff_empty_left']

private theorem left_distrib_ml (p q r : FourierMLPoly R n) :
    mul p (add q r) = add (mul p q) (mul p r) := by
  ext U
  simp only [mul, add, mul_add, Finset.sum_add_distrib]

private theorem right_distrib_ml (p q r : FourierMLPoly R n) :
    mul (add p q) r = add (mul p r) (mul q r) := by
  ext U
  simp only [mul, add, add_mul, Finset.sum_add_distrib]

private def nsmul_ml (k : Nat) (p : FourierMLPoly R n) : FourierMLPoly R n := smul (k : R) p
private def zsmul_ml (k : Int) (p : FourierMLPoly R n) : FourierMLPoly R n := smul (k : R) p
private theorem nsmul_zero_ml (p : FourierMLPoly R n) : nsmul_ml 0 p = zero := by ext S; simp [nsmul_ml, smul, zero]
private theorem nsmul_succ_ml (k : Nat) (p : FourierMLPoly R n) : nsmul_ml (k + 1) p = add (nsmul_ml k p) p := by
  ext S; dsimp only [nsmul_ml, add, smul]; push_cast; ring
private theorem zsmul_zero_ml (p : FourierMLPoly R n) : zsmul_ml 0 p = zero := by ext S; simp [zsmul_ml, smul, zero]
private theorem zsmul_succ_ml (k : Nat) (p : FourierMLPoly R n) :
    zsmul_ml (Int.ofNat k.succ) p = add (zsmul_ml (Int.ofNat k) p) p := by
  ext S; dsimp only [zsmul_ml, add, smul]
  rw [show ((Int.ofNat (k + 1) : Int) : R) = (k : R) + 1 by simp [Int.ofNat_eq_natCast],
    show ((Int.ofNat k : Int) : R) = (k : R) by simp [Int.ofNat_eq_natCast]]; ring
private theorem zsmul_neg_ml (k : Nat) (p : FourierMLPoly R n) :
    zsmul_ml (Int.negSucc k) p = neg (zsmul_ml (k.succ : Int) p) := by
  ext S; dsimp only [zsmul_ml, neg, smul]; rw [Int.cast_negSucc]; push_cast; ring
private theorem zero_mul_ml (p : FourierMLPoly R n) : mul zero p = zero := by ext U; simp [mul, zero]
private theorem mul_zero_ml (p : FourierMLPoly R n) : mul p zero = zero := by ext U; simp [mul, zero]
private theorem natCast_zero_ml (n : Nat) : (C (0 : R) : FourierMLPoly R n) = zero := by ext S; simp [C, zero]
private theorem natCast_succ_ml (n k : Nat) :
    (C ((k + 1 : Nat) : R) : FourierMLPoly R n) = add (C (k : R)) (mono ∅) := by
  ext S; dsimp only [C, add, mono]; split_ifs with h <;> [(push_cast; ring); simp]
private theorem intCast_negSucc_ml (n k : Nat) :
    (C ((Int.negSucc k : Int) : R) : FourierMLPoly R n) = neg (C ((k.succ : Nat) : R)) := by
  ext S; dsimp only [C, neg]; rw [Int.cast_negSucc]; split_ifs <;> simp
private theorem C_mul_C_ml (n : Nat) (x y : R) : (C (x * y) : FourierMLPoly R n) = mul (C x) (C y) := by
  ext U; simp only [C, mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    symmDiff_empty_left']; split_ifs <;> simp
private theorem C_add_C_ml (n : Nat) (x y : R) : (C (x + y) : FourierMLPoly R n) = add (C x) (C y) := by
  ext S; dsimp only [C, add]; split_ifs <;> simp
private theorem smul_eq_C_mul_ml (r : R) (p : FourierMLPoly R n) : smul r p = mul (C r) p := by
  ext U; simp only [smul, mul, C, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    symmDiff_empty_left']

instance : CommRing (FourierMLPoly R n) where
  add := add
  add_assoc p q r := by ext S; exact add_assoc _ _ _
  zero := zero
  zero_add p := by ext S; exact zero_add _
  add_zero p := by ext S; exact add_zero _
  nsmul := nsmul_ml
  nsmul_zero := nsmul_zero_ml
  nsmul_succ := nsmul_succ_ml
  zsmul := zsmul_ml
  zsmul_zero' := zsmul_zero_ml
  zsmul_succ' := zsmul_succ_ml
  zsmul_neg' := zsmul_neg_ml
  neg := neg
  sub p q := add p (neg q)
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel p := by ext S; exact neg_add_cancel _
  add_comm p q := by ext S; exact add_comm _ _
  mul := mul
  left_distrib := left_distrib_ml
  right_distrib := right_distrib_ml
  zero_mul := zero_mul_ml
  mul_zero := mul_zero_ml
  mul_assoc := mul_assoc_ml
  one := C 1
  one_mul p := by
    change mul (C 1) p = p; ext U
    simp only [mul, C, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      symmDiff_empty_left']
  mul_one p := by
    change mul p (C 1) = p; rw [mul_comm_ml]; ext U
    simp only [mul, C, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      symmDiff_empty_left']
  natCast k := C (k : R)
  natCast_zero := by ext S; change (C ((0 : Nat) : R) : FourierMLPoly R n).coeff S = 0; simp [C]
  natCast_succ := natCast_succ_ml n
  intCast k := C (k : R)
  intCast_ofNat k := by change (C ((k : Int) : R) : FourierMLPoly R n) = C (k : R); simp
  intCast_negSucc := intCast_negSucc_ml n
  mul_comm := mul_comm_ml

instance : Algebra R (FourierMLPoly R n) where
  smul := smul
  algebraMap :=
    { toFun := C
      map_one' := rfl
      map_mul' := fun x y => by change (C (x * y) : FourierMLPoly R n) = mul (C x) (C y); exact C_mul_C_ml n x y
      map_zero' := by change (C (0 : R) : FourierMLPoly R n) = zero; exact natCast_zero_ml n
      map_add' := fun x y => by change (C (x + y) : FourierMLPoly R n) = add (C x) (C y); exact C_add_C_ml n x y }
  commutes' r p := by change mul (C r) p = mul p (C r); exact mul_comm_ml (C r) p
  smul_def' r p := by change smul r p = mul (C r) p; exact smul_eq_C_mul_ml r p

/-- Every coefficient of `0` vanishes. -/
@[simp] theorem zero_coeff (S : Finset (Fin n)) : (0 : FourierMLPoly R n).coeff S = 0 := rfl
/-- Coefficients of `1`: `1` at the empty monomial and `0` elsewhere. -/
@[simp] theorem one_coeff (S : Finset (Fin n)) : (1 : FourierMLPoly R n).coeff S = if S = ∅ then 1 else 0 := rfl
/-- Coefficients of the constant `C r`: `r` at the empty monomial and `0` elsewhere. -/
@[simp] theorem C_coeff (r : R) (S : Finset (Fin n)) : (C r : FourierMLPoly R n).coeff S = if S = ∅ then r else 0 := rfl
/-- Coefficients of the basis monomial `mono T`: `1` at `T` and `0` elsewhere. -/
@[simp] theorem mono_coeff (T S : Finset (Fin n)) : (mono T : FourierMLPoly R n).coeff S = if S = T then 1 else 0 := rfl
/-- Coefficients of a sum are coefficientwise sums. -/
@[simp] theorem add_coeff (p q : FourierMLPoly R n) (S : Finset (Fin n)) :
    (p + q).coeff S = p.coeff S + q.coeff S := rfl
/-- Coefficients of a negation are coefficientwise negations. -/
@[simp] theorem neg_coeff (p : FourierMLPoly R n) (S : Finset (Fin n)) : (-p).coeff S = -p.coeff S := rfl
/-- Coefficients of a difference are coefficientwise differences. -/
@[simp] theorem sub_coeff (p q : FourierMLPoly R n) (S : Finset (Fin n)) : (p - q).coeff S = p.coeff S - q.coeff S := by
  change p.coeff S + -q.coeff S = p.coeff S - q.coeff S; ring
/-- Coefficients of `r • p` are `r` times the coefficients of `p`. -/
@[simp] theorem smul_coeff (r : R) (p : FourierMLPoly R n) (S : Finset (Fin n)) : (r • p).coeff S = r * p.coeff S := rfl
/-- Coefficient of `U` in `p * q` is the symmetric-difference convolution of coefficients. -/
@[simp] theorem mul_coeff (p q : FourierMLPoly R n) (U : Finset (Fin n)) :
    (p * q).coeff U = ∑ S : Finset (Fin n), p.coeff S * q.coeff (symmDiff S U) := rfl

/-- The scalar algebra map into `FourierMLPoly R n` is the constant embedding `C`. -/
@[simp] theorem algebraMap_eq_C (r : R) : algebraMap R (FourierMLPoly R n) r = C r := rfl

/-- Multiplying by a constant `C r` agrees with scalar multiplication by `r`. -/
@[simp] theorem C_mul_eq_smul (r : R) (p : FourierMLPoly R n) : C r * p = r • p := by
  ext U
  simp only [mul_coeff, C_coeff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    symmDiff_empty_left', smul_coeff]

/-- Product of two canonical basis monomials equals `mono (symmDiff S T)`. -/
@[simp] theorem mono_mul_mono (S T : Finset (Fin n)) :
    (mono S : FourierMLPoly R n) * mono T = mono (symmDiff S T) := by
  ext U
  simp only [mul_coeff, mono_coeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (by rw [← h1, symmDiff_cancel_left']) h2
  · exact absurd (by rw [h3, symmDiff_cancel_left']) h1
  · rfl

/-- Every squarefree monomial squares to `1` in `FourierMLPoly R n`. -/
@[simp] theorem mono_mul_self (S : Finset (Fin n)) :
    (mono S : FourierMLPoly R n) * mono S = 1 := by
  rw [mono_mul_mono, symmDiff_self_empty']
  ext T; rfl

/-- Every variable `Y_v` satisfies `Y_v^2 = 1` identically in `FourierMLPoly R n`. -/
@[simp] theorem var_sq (v : Fin n) : (var v : FourierMLPoly R n) ^ 2 = 1 := by
  rw [sq]; exact mono_mul_self {v}

/-- Canonical expansion `p = ∑ S, p.coeff S • mono S`. -/
theorem as_sum (p : FourierMLPoly R n) : p = ∑ S : Finset (Fin n), p.coeff S • mono S := by
  ext U
  rw [show (∑ S : Finset (Fin n), p.coeff S • (mono S : FourierMLPoly R n)).coeff U =
      ∑ S : Finset (Fin n), p.coeff S * (mono S : FourierMLPoly R n).coeff U by
    induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
    | empty => simp
    | @insert S rest hS ih =>
        rw [Finset.sum_insert hS, Finset.sum_insert hS, add_coeff, smul_coeff, ih]]
  simp only [mono_coeff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Basis monomial `mono S` equals `∏ i ∈ S, var i`. -/
theorem mono_eq_prod_var (S : Finset (Fin n)) :
    (mono S : FourierMLPoly R n) = ∏ i ∈ S, var i := by
  induction S using Finset.induction_on with
  | empty => simp; rfl
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, ← ih, var, mono_mul_mono]
      congr 1
      ext j
      by_cases hj : j = i <;> simp [mem_symmDiff, hj, hi]

end AlgebraDefs

section SupportMeasures

variable {R : Type} [CommRing R] {n : Nat}

/-- Nonzero monomial support `supp p` of `p : FourierMLPoly R n`. -/
noncomputable def supp (p : FourierMLPoly R n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => p.coeff S ≠ 0

/-- Monomial count `MSize(p) = |supp p|`. -/
noncomputable def msize (p : FourierMLPoly R n) : Nat :=
  (supp p).card

/-- Maximum monomial degree `deg(p)` in `FourierMLPoly R n`. -/
noncomputable def deg (p : FourierMLPoly R n) : Nat :=
  (supp p).sup Finset.card

/-- A monomial lies in `supp p` iff its coefficient in `p` is nonzero. -/
@[simp] theorem mem_supp_iff {p : FourierMLPoly R n} {S : Finset (Fin n)} : S ∈ p.supp ↔ p.coeff S ≠ 0 := by simp [supp]

/-- Canonical expansion over `supp p`: `p = ∑ S ∈ p.supp, p.coeff S • mono S`. -/
theorem as_sum_supp (p : FourierMLPoly R n) :
    p = ∑ S ∈ p.supp, p.coeff S • mono S := by
  conv_lhs => rw [as_sum p]
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  intro S _ hnin
  have hc : p.coeff S = 0 := by
    by_contra hnz
    exact hnin (mem_supp_iff.mpr hnz)
  simp [hc]

/-- `supp 0 = ∅`. -/
@[simp] theorem supp_zero : (0 : FourierMLPoly R n).supp = ∅ := by
  ext S; simp

/-- `msize 0 = 0` and `deg 0 = 0`. -/
@[simp] theorem msize_zero : (0 : FourierMLPoly R n).msize = 0 := by simp [msize]
/-- The zero polynomial has degree `0`. -/
@[simp] theorem deg_zero : (0 : FourierMLPoly R n).deg = 0 := by simp [deg]

/-- `deg (1 : FourierMLPoly R n) = 0`. -/
@[simp] theorem deg_one : (1 : FourierMLPoly R n).deg = 0 := by
  apply Nat.le_zero.mp
  apply Finset.sup_le
  intro S hS
  rw [mem_supp_iff, one_coeff] at hS
  split_ifs at hS with h0
  · subst h0; simp
  · exact absurd rfl hS

/-- `deg (C r) = 0`. -/
@[simp] theorem deg_C (r : R) : (C r : FourierMLPoly R n).deg = 0 := by
  apply Nat.le_zero.mp
  apply Finset.sup_le
  intro S hS
  rw [mem_supp_iff, C_coeff] at hS
  split_ifs at hS with h0
  · subst h0; simp
  · exact absurd rfl hS

/-- `deg (mono T) ≤ T.card`. -/
theorem deg_mono_le (T : Finset (Fin n)) : (mono T : FourierMLPoly R n).deg ≤ T.card := by
  apply Finset.sup_le
  intro S hS
  rw [mem_supp_iff, mono_coeff] at hS
  split_ifs at hS with h0
  · subst h0; exact le_rfl
  · exact absurd rfl hS

/-- `deg (var v) ≤ 1`. -/
theorem deg_var_le (v : Fin n) : (var v : FourierMLPoly R n).deg ≤ 1 := by
  dsimp only [var]
  exact deg_mono_le _

/-- Support inclusion for sums: `supp (p + q) ⊆ supp p ∪ supp q`. -/
theorem supp_add_subset (p q : FourierMLPoly R n) : (p + q).supp ⊆ p.supp ∪ q.supp := by
  intro S hS
  rw [mem_supp_iff, add_coeff] at hS
  rw [Finset.mem_union, mem_supp_iff, mem_supp_iff]
  by_contra hno
  push Not at hno
  exact hS (by rw [hno.1, hno.2, add_zero])

/-- `deg (p + q) ≤ max (deg p) (deg q)`. -/
theorem deg_add_le (p q : FourierMLPoly R n) : (p + q).deg ≤ max p.deg q.deg := by
  apply Finset.sup_le
  intro S hS
  rcases Finset.mem_union.mp (supp_add_subset p q hS) with hp | hq
  · exact le_trans (Finset.le_sup hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup hq) (le_max_right _ _)

/-- `supp (-p) = supp p`, preserving `deg` and `msize`. -/
@[simp] theorem supp_neg (p : FourierMLPoly R n) : (-p).supp = p.supp := by
  ext S; simp

/-- Negation preserves degree. -/
@[simp] theorem deg_neg (p : FourierMLPoly R n) : (-p).deg = p.deg := by simp [deg]
/-- Negation preserves monomial size. -/
@[simp] theorem msize_neg (p : FourierMLPoly R n) : (-p).msize = p.msize := by simp [msize]

/-- `supp (r • p) ⊆ supp p`. -/
theorem supp_smul_subset (r : R) (p : FourierMLPoly R n) : (r • p).supp ⊆ p.supp := by
  intro S hS
  rw [mem_supp_iff, smul_coeff] at hS
  rw [mem_supp_iff]
  exact fun hp => hS (by rw [hp, mul_zero])

/-- Scalar multiplication does not increase degree. -/
theorem deg_smul_le (r : R) (p : FourierMLPoly R n) : (r • p).deg ≤ p.deg := by
  apply Finset.sup_le
  intro S hS
  exact Finset.le_sup (supp_smul_subset r p hS)

/-- Scalar multiplication does not increase monomial size. -/
theorem msize_smul_le (r : R) (p : FourierMLPoly R n) : (r • p).msize ≤ p.msize :=
  Finset.card_le_card (supp_smul_subset r p)

/-- Monomial size is subadditive: `msize (p + q) ≤ msize p + msize q`. -/
theorem msize_add_le (p q : FourierMLPoly R n) : (p + q).msize ≤ p.msize + q.msize :=
  le_trans (Finset.card_le_card (supp_add_subset p q)) (Finset.card_union_le _ _)

/-- Support inclusion for products: every monomial in `p * q` is `S ∆ T` for `S ∈ p.supp` and
`T ∈ q.supp`. -/
theorem supp_mul_subset (p q : FourierMLPoly R n) :
    (p * q).supp ⊆ p.supp.biUnion fun S => q.supp.image (symmDiff S) := by
  intro U hU
  rw [mem_supp_iff, mul_coeff] at hU
  have hex : ∃ S : Finset (Fin n), p.coeff S * q.coeff (symmDiff S U) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hU (Finset.sum_eq_zero fun S _ => hno S)
  obtain ⟨S, hS⟩ := hex
  have hpS : p.coeff S ≠ 0 := fun h => hS (by rw [h, zero_mul])
  have hqT : q.coeff (symmDiff S U) ≠ 0 := fun h => hS (by rw [h, mul_zero])
  rw [Finset.mem_biUnion]
  refine ⟨S, mem_supp_iff.mpr hpS, Finset.mem_image.mpr ⟨symmDiff S U, mem_supp_iff.mpr hqT, ?_⟩⟩
  exact symmDiff_cancel_left' S U

/-- Subadditivity of degree: `deg (p * q) ≤ deg p + deg q`. -/
theorem deg_mul_le (p q : FourierMLPoly R n) : (p * q).deg ≤ p.deg + q.deg := by
  apply Finset.sup_le
  intro U hU
  obtain ⟨S, hS, hT⟩ := Finset.mem_biUnion.mp (supp_mul_subset p q hU)
  obtain ⟨T, hTm, rfl⟩ := Finset.mem_image.mp hT
  have hcard : (symmDiff S T).card ≤ S.card + T.card := by
    have hsub : symmDiff S T ⊆ S ∪ T := fun x hx => by
      rcases mem_symmDiff.mp hx with h | h
      · exact Finset.mem_union_left T h.1
      · exact Finset.mem_union_right S h.1
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le S T)
  exact le_trans hcard (Nat.add_le_add (Finset.le_sup hS) (Finset.le_sup hTm))

/-- Submultiplicativity of `msize`: `msize (p * q) ≤ msize p * msize q`. -/
theorem msize_mul_le (p q : FourierMLPoly R n) : (p * q).msize ≤ p.msize * q.msize := by
  calc (p * q).msize
      ≤ (p.supp.biUnion fun S => q.supp.image (symmDiff S)).card :=
        Finset.card_le_card (supp_mul_subset p q)
    _ ≤ ∑ S ∈ p.supp, (q.supp.image (symmDiff S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ p.supp, q.supp.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = p.msize * q.msize := by simp [msize]

/-- Multiplying `p` by a single basis monomial `mono T` shifts its support by `symmDiff T`. -/
theorem supp_mono_mul (T : Finset (Fin n)) (p : FourierMLPoly R n) :
    (mono T * p).supp = p.supp.image (symmDiff T) := by
  ext U
  simp only [mem_supp_iff, mul_coeff, mono_coeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mem_image]
  constructor
  · intro h
    refine ⟨symmDiff T U, h, ?_⟩
    rw [← symmDiff_assoc, symmDiff_self_empty', symmDiff_empty_left']
  · rintro ⟨S, hS, rfl⟩
    rw [← symmDiff_assoc, symmDiff_self_empty', symmDiff_empty_left']
    exact hS

/-- Exact size preservation `(mono T * p).msize = p.msize`. -/
@[simp] theorem msize_mono_mul (T : Finset (Fin n)) (p : FourierMLPoly R n) :
    (mono T * p).msize = p.msize := by
  dsimp only [msize]
  rw [supp_mono_mul, Finset.card_image_of_injective]
  intro S₁ S₂ h
  have h' := congrArg (symmDiff T) h
  simpa only [← symmDiff_assoc, symmDiff_self_empty', symmDiff_empty_left'] using h'

/-- Degree bound for monomial shifts: `(mono T * p).deg ≤ T.card + p.deg`. -/
theorem deg_mono_mul_le (T : Finset (Fin n)) (p : FourierMLPoly R n) :
    (mono T * p).deg ≤ T.card + p.deg :=
  le_trans (deg_mul_le _ _) (Nat.add_le_add (deg_mono_le T) le_rfl)

private theorem supp_toList_eq_nil_eq_zero {p : FourierMLPoly R n}
    (h : p.supp.toList = []) : p = 0 := by
  ext S; by_contra hnz
  have hm := Finset.mem_toList.mpr (mem_supp_iff.mpr hnz)
  rw [h] at hm; cases hm

private theorem toList_toFinset_eq {α : Type} [DecidableEq α] (S : Finset α) :
    S.toList.toFinset = S := by
  ext x; simp

private theorem symmDiff_card_le {α : Type} [DecidableEq α] (S T : Finset α) :
    (symmDiff S T).card ≤ S.card + T.card := by
  have hsub : symmDiff S T ⊆ S ∪ T := fun x hx => by
    rcases mem_symmDiff.mp hx with h | h
    · exact Finset.mem_union_left T h.1
    · exact Finset.mem_union_right S h.1
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le S T)

end SupportMeasures

section EvalAndMvBridge

variable {R : Type} [CommRing R] {n : Nat}

/-- Evaluation of `p : FourierMLPoly R n` at `y : Fin n → R`: `∑_S p.coeff S * ∏ i ∈ S, y i`. -/
def eval (y : Fin n → R) (p : FourierMLPoly R n) : R :=
  ∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, y i

/-- Evaluation sends `0` to `0`. -/
@[simp] theorem eval_zero (y : Fin n → R) : eval y (0 : FourierMLPoly R n) = 0 := by simp [eval]

/-- Evaluation sends the constant `C r` to `r`. -/
@[simp] theorem eval_C (y : Fin n → R) (r : R) : eval y (C r : FourierMLPoly R n) = r := by
  simp only [eval, C_coeff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.prod_empty, mul_one]

/-- Evaluation sends `1` to `1`. -/
@[simp] theorem eval_one (y : Fin n → R) : eval y (1 : FourierMLPoly R n) = 1 := eval_C y 1

/-- Evaluation is additive. -/
@[simp] theorem eval_add (y : Fin n → R) (p q : FourierMLPoly R n) : eval y (p + q) = eval y p + eval y q := by
  simp only [eval, add_coeff, add_mul, Finset.sum_add_distrib]

/-- Evaluation commutes with negation. -/
@[simp] theorem eval_neg (y : Fin n → R) (p : FourierMLPoly R n) : eval y (-p) = -eval y p := by
  simp only [eval, neg_coeff, neg_mul, Finset.sum_neg_distrib]

/-- Evaluation commutes with scalar multiplication. -/
@[simp] theorem eval_smul (y : Fin n → R) (r : R) (p : FourierMLPoly R n) : eval y (r • p) = r * eval y p := by
  simp only [eval, smul_coeff, mul_assoc, Finset.mul_sum]

/-- Evaluation sends `mono T` to the product `∏ i ∈ T, y i`. -/
@[simp] theorem eval_mono (y : Fin n → R) (T : Finset (Fin n)) :
    eval y (mono T : FourierMLPoly R n) = ∏ i ∈ T, y i := by simp [eval]

/-- Evaluation sends `var v` to `y v`. -/
@[simp] theorem eval_var (y : Fin n → R) (v : Fin n) : eval y (var v : FourierMLPoly R n) = y v := by simp [var]

private theorem prod_symmDiff_of_sq_one {y : Fin n → R} (hy : ∀ i, y i ^ 2 = 1)
    (S T : Finset (Fin n)) :
    (∏ i ∈ symmDiff S T, y i) = (∏ i ∈ S, y i) * (∏ i ∈ T, y i) := by
  have hS : S = (S \ T) ∪ (S ∩ T) := by ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hsq : (∏ i ∈ S ∩ T, y i) * (∏ i ∈ S ∩ T, y i) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by simpa [sq] using hy i
  conv_rhs => arg 1; rw [hS]
  conv_rhs => arg 2; rw [hT]
  rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.symmDiff_def, Finset.prod_union hd3]
  calc (∏ i ∈ S \ T, y i) * (∏ i ∈ T \ S, y i)
      = ((∏ i ∈ S \ T, y i) * (∏ i ∈ T \ S, y i)) * ((∏ i ∈ S ∩ T, y i) * (∏ i ∈ S ∩ T, y i)) := by rw [hsq, mul_one]
    _ = _ := by ring

/-- Multiplicativity of `eval y` at any `{±1}` assignment `y` satisfying `∀ i, y i ^ 2 = 1`. -/
theorem eval_mul_of_pm_one {y : Fin n → R} (hy : ∀ i, y i ^ 2 = 1) (p q : FourierMLPoly R n) :
    eval y (p * q) = eval y p * eval y q := by
  let e : Finset (Fin n) → Finset (Fin n) ≃ Finset (Fin n) := fun S =>
    { toFun := fun U => symmDiff S U, invFun := fun T => symmDiff S T
      left_inv := symmDiff_cancel_left' S, right_inv := symmDiff_cancel_left' S }
  calc eval y (p * q)
      = ∑ S : Finset (Fin n), ∑ U : Finset (Fin n),
          p.coeff S * q.coeff (symmDiff S U) * ∏ i ∈ U, y i := by
        dsimp only [eval, mul_coeff]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), (p.coeff S * ∏ i ∈ S, y i) * (q.coeff T * ∏ i ∈ T, y i) := by
        refine Finset.sum_congr rfl fun S _ => Fintype.sum_equiv (e S) _ _ fun U => ?_
        dsimp only [e, Equiv.coe_fn_mk]
        calc p.coeff S * q.coeff (symmDiff S U) * ∏ i ∈ U, y i
            = p.coeff S * q.coeff (symmDiff S U) * ∏ i ∈ symmDiff S (symmDiff S U), y i := by rw [symmDiff_cancel_left']
          _ = p.coeff S * q.coeff (symmDiff S U) * ((∏ i ∈ S, y i) * ∏ i ∈ symmDiff S U, y i) := by
              rw [prod_symmDiff_of_sq_one hy]
          _ = (p.coeff S * ∏ i ∈ S, y i) * (q.coeff (symmDiff S U) * ∏ i ∈ symmDiff S U, y i) := by ring
    _ = eval y p * eval y q := by
        dsimp only [eval]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm

/-- Canonical `R`-algebra quotient map `MvPolynomial (Fin n) R →ₐ[R] FourierMLPoly R n` sending
`X i ↦ var i` (annihilating `⟨Y_i^2 - 1⟩`). -/
noncomputable def mvToFourierML (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin n) R →ₐ[R] FourierMLPoly R n :=
  MvPolynomial.aeval (var (R := R) (n := n))

/-- The quotient map sends the variable `X v` to `var v`. -/
@[simp] theorem mvToFourierML_X (v : Fin n) : mvToFourierML R n (MvPolynomial.X v) = var v := by simp [mvToFourierML]

/-- The quotient map annihilates each `{±1}` axiom `X v ^ 2 - 1`. -/
@[simp] theorem mvToFourierML_fourierBool (v : Fin n) : mvToFourierML R n (MvPolynomial.X v ^ 2 - 1) = 0 := by
  rw [map_sub, map_pow, mvToFourierML_X, var_sq, map_one, sub_self]

/-- Canonical multilinear lifting `FourierMLPoly R n →ₗ[R] MvPolynomial (Fin n) R`. -/
noncomputable def fourierMLToMv (R : Type) [CommRing R] (n : Nat) :
    FourierMLPoly R n →ₗ[R] MvPolynomial (Fin n) R where
  toFun p := ∑ S : Finset (Fin n), MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i
  map_add' p q := by
    simp only [add_coeff, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [smul_coeff, RingHom.id_apply, map_mul, mul_assoc, Finset.mul_sum,
      MvPolynomial.smul_eq_C_mul]

/-- Lifting `fourierMLToMv` is a right inverse to `mvToFourierML`. -/
@[simp] theorem mvToFourierML_fourierMLToMv (p : FourierMLPoly R n) :
    mvToFourierML R n (fourierMLToMv R n p) = p := by
  dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  conv_rhs => rw [as_sum p]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, algebraMap_eq_C,
    C_mul_eq_smul, map_prod]
  congr 1
  rw [mono_eq_prod_var]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- Degree bound for `fourierMLToMv`: `polyDeg (fourierMLToMv R n p) ≤ p.deg`. -/
theorem polyDeg_fourierMLToMv_le (p : FourierMLPoly R n) :
    polyDeg (fourierMLToMv R n p) ≤ p.deg := by
  dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk, polyDeg]
  have hsum : (∑ S : Finset (Fin n), MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree ≤
      Finset.univ.sup fun S : Finset (Fin n) =>
        (MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree := by
    induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
    | empty => simp
    | @insert S rest hS ih =>
        rw [Finset.sum_insert hS, Finset.sup_insert]
        exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))
  refine le_trans hsum (Finset.sup_le fun S _ => ?_)
  by_cases hS : p.coeff S = 0
  · simp [hS]
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hprod : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)).totalDegree ≤ S.card := by
      clear * -
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
          have hx : (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
            simpa [polyDeg] using PNP.AlgebraicProofCore.polyDeg_X_le (R := R) i
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    exact le_trans hprod (Finset.le_sup (f := Finset.card) (mem_supp_iff.mpr hS))

/-- Size bound for `fourierMLToMv`: `polySize (fourierMLToMv R n p) ≤ p.msize`. -/
theorem polySize_fourierMLToMv_le (p : FourierMLPoly R n) :
    polySize (fourierMLToMv R n p) ≤ p.msize := by
  dsimp only [polySize, fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_subset (Finset.subset_univ p.supp) fun S _ hnin => by
    have hc : p.coeff S = 0 := by by_contra hnz; exact hnin (mem_supp_iff.mpr hnz)
    simp [hc]]
  have h1 : ∀ S : Finset (Fin n),
      (MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i).support.card ≤ 1 := fun S => by
    have hm : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
        MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (1 : R) := by
      clear * -; induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← pow_one (MvPolynomial.X i),
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hm, MvPolynomial.C_mul_monomial, mul_one]
    exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
  simpa [msize, polySize] using
    (PNP.AlgebraicProofCore.polySize_sum_le p.supp fun S =>
      MvPolynomial.C (p.coeff S) * ∏ i ∈ S, MvPolynomial.X i).trans
      (Finset.sum_le_sum fun S _ => h1 S)

/-- Degree bound for `mvToFourierML`: `(mvToFourierML R n p).deg ≤ polyDeg p`. -/
theorem deg_mvToFourierML_le (p : MvPolynomial (Fin n) R) :
    (mvToFourierML R n p).deg ≤ polyDeg p := by
  have hmon : ∀ (μ : Fin n →₀ Nat) (c : R),
      (mvToFourierML R n (MvPolynomial.monomial μ c)).deg ≤ μ.sum fun _ e => e := by
    intro μ c
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      algebraMap_eq_C, C_mul_eq_smul]
    refine le_trans (deg_smul_le _ _) ?_
    rw [Finsupp.prod, map_prod]
    have hprod : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, mvToFourierML R n (MvPolynomial.X i ^ μ i)).deg ≤ ∑ i ∈ s, μ i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          refine le_trans (deg_mul_le _ _) ?_
          have hpow : (mvToFourierML R n (MvPolynomial.X i ^ μ i)).deg ≤ μ i := by
            rw [map_pow, mvToFourierML_X]
            clear * -
            induction μ i with
            | zero => simp
            | succ k ihk =>
                rw [pow_succ]
                exact le_trans (deg_mul_le _ _) (Nat.add_le_add ihk (deg_var_le i))
          omega
    exact hprod μ.support
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  have hsum : ∀ (T : Finset (Fin n →₀ Nat)),
      (∑ μ ∈ T, mvToFourierML R n (MvPolynomial.monomial μ (p.coeff μ))).deg ≤
        T.sup fun μ => μ.sum fun _ e => e := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert μ rest hμ ih =>
        rw [Finset.sum_insert hμ, Finset.sup_insert]
        have hm := hmon μ (p.coeff μ)
        exact le_trans (deg_add_le _ _) (max_le (le_trans hm (le_max_left _ _)) (le_trans ih (le_max_right _ _)))
  exact hsum p.support

/-- Size bound for `mvToFourierML`: `(mvToFourierML R n p).msize ≤ polySize p`. -/
theorem msize_mvToFourierML_le (p : MvPolynomial (Fin n) R) :
    (mvToFourierML R n p).msize ≤ polySize p := by
  have hmon : ∀ (μ : Fin n →₀ Nat) (c : R),
      (mvToFourierML R n (MvPolynomial.monomial μ c)).msize ≤ 1 := by
    intro μ c
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      algebraMap_eq_C, C_mul_eq_smul]
    refine le_trans (msize_smul_le _ _) ?_
    rw [Finsupp.prod, map_prod]
    have hprod : ∀ (s : Finset (Fin n)), ∃ T : Finset (Fin n),
        mvToFourierML R n (∏ i ∈ s, MvPolynomial.X i ^ μ i) = mono T := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨∅, by simp; rfl⟩
      | @insert i s hi ih =>
          obtain ⟨T, hT⟩ := ih
          rw [Finset.prod_insert hi, map_mul, hT, map_pow, mvToFourierML_X]
          have hvarpow : ∃ U : Finset (Fin n), (var i : FourierMLPoly R n) ^ μ i = mono U := by
            clear * -
            induction μ i with
            | zero => exact ⟨∅, by simp; rfl⟩
            | succ k ihk =>
                obtain ⟨U, hU⟩ := ihk
                exact ⟨symmDiff U {i}, by rw [pow_succ, hU]; exact mono_mul_mono U {i}⟩
          obtain ⟨U, hU⟩ := hvarpow
          exact ⟨symmDiff U T, by rw [hU]; exact mono_mul_mono U T⟩
    obtain ⟨T, hT⟩ := hprod μ.support
    rw [← map_prod, hT]
    have hsub : (mono T : FourierMLPoly R n).supp ⊆ {T} := fun S hS => by
      rw [mem_supp_iff, mono_coeff] at hS
      split_ifs at hS with h0
      · exact Finset.mem_singleton.mpr h0
      · exact absurd rfl hS
    exact (Finset.card_le_card hsub).trans (by simp)
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  have hsum : ∀ (T : Finset (Fin n →₀ Nat)),
      (∑ μ ∈ T, mvToFourierML R n (MvPolynomial.monomial μ (p.coeff μ))).msize ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert μ rest hμ ih =>
        rw [Finset.sum_insert hμ, Finset.card_insert_of_notMem hμ]
        have hm := hmon μ (p.coeff μ)
        have hadd := Nat.add_le_add hm ih
        exact le_trans (msize_add_le _ _) (by omega)
  exact hsum p.support

/-- Every `MvPolynomial (Fin n) R` splits as `fourierMLToMv (mvToFourierML p) + ∑_i b_i (X_i^2 - 1)`
with `polyDeg (b_i) + 2 ≤ polyDeg p` (whenever nonzero). -/
theorem mvPolynomial_sub_fourierMLToMv_ideal (p : MvPolynomial (Fin n) R) :
    ∃ boolPolys : Fin n → MvPolynomial (Fin n) R,
      (∀ i, boolPolys i = 0 ∨ polyDeg (boolPolys i) + 2 ≤ polyDeg p) ∧
      p - fourierMLToMv R n (mvToFourierML R n p) =
        ∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - 1) := by
  have hmono_reduce : ∀ (e : Fin n →₀ Nat) (k : Nat), e.sum (fun _ v => v) = k →
      ∃ (S : Finset (Fin n)) (bs : Fin n → MvPolynomial (Fin n) R),
        (∀ i, bs i = 0 ∨ polyDeg (bs i) + 2 ≤ k) ∧
        MvPolynomial.monomial e (1 : R) - (∏ i ∈ S, MvPolynomial.X i) =
          ∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1) ∧
        mvToFourierML R n (MvPolynomial.monomial e (1 : R)) = mono S := by
    intro e k
    induction k using Nat.strong_induction_on generalizing e with
    | h k ih =>
        intro hk
        by_cases hle1 : ∀ i : Fin n, e i ≤ 1
        · let S := e.support
          have hS_eq : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
              MvPolynomial.monomial e (1 : R) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hpos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have h1 : e i = 1 := Nat.le_antisymm (hle1 i) hpos
            rw [h1, pow_one]
          refine ⟨S, fun _ => 0, fun _ => Or.inl rfl, by simp [hS_eq], ?_⟩
          rw [← hS_eq, map_prod, mono_eq_prod_var]
          refine Finset.prod_congr rfl fun i _ => mvToFourierML_X i
        · push Not at hle1
          obtain ⟨i₀, hi₀⟩ := hle1
          let e' := e - Finsupp.single i₀ 2
          have he_eq : e = e' + Finsupp.single i₀ 2 := by
            ext j
            by_cases hj : j = i₀
            · subst hj; simp [e']; omega
            · simp [e', hj]
          have hsum_e' : e'.sum (fun _ v => v) = k - 2 := by
            have hadd := congrArg (fun f : Fin n →₀ Nat => f.sum fun _ v => v) he_eq
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl, hk] at hadd
            omega
          have h2le : 2 ≤ k := by
            have := Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr (by omega : e i₀ ≠ 0))
            have hse : e.sum (fun _ v => v) = ∑ i ∈ e.support, e i := rfl
            omega
          obtain ⟨S, bs, hbs, hid, hml⟩ := ih (k - 2) (by omega) e' hsum_e'
          let q : MvPolynomial (Fin n) R := MvPolynomial.monomial e' 1
          have hq_deg : polyDeg q ≤ k - 2 := by
            dsimp only [q, polyDeg]
            exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (le_of_eq hsum_e')
          have hid_e : MvPolynomial.monomial e (1 : R) - ∏ i ∈ S, MvPolynomial.X i =
              ∑ i : Fin n, (bs i + if i = i₀ then q else 0) * (MvPolynomial.X i ^ 2 - 1) := by
            have hsplit_e : MvPolynomial.monomial e (1 : R) =
                q * (MvPolynomial.X i₀ ^ 2 - 1) + MvPolynomial.monomial e' (1 : R) := by
              have hmul_e : MvPolynomial.monomial e (1 : R) = q * MvPolynomial.X i₀ ^ 2 := by
                rw [he_eq, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
                  ← MvPolynomial.X_pow_eq_monomial]
              rw [hmul_e]
              change q * MvPolynomial.X i₀ ^ 2 = q * (MvPolynomial.X i₀ ^ 2 - 1) + q
              ring
            have hsum_add : ∑ i : Fin n, (bs i + if i = i₀ then q else 0) * (MvPolynomial.X i ^ 2 - 1) =
                (∑ i : Fin n, bs i * (MvPolynomial.X i ^ 2 - 1)) +
                  q * (MvPolynomial.X i₀ ^ 2 - 1) := by
              simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
            rw [hsum_add, ← hid, hsplit_e]
            ring
          refine ⟨S, fun i => bs i + if i = i₀ then q else 0, fun i => ?_, hid_e, ?_⟩
          · by_cases hi : i = i₀
            · subst hi
              dsimp only
              simp only [↓reduceIte]
              rcases hbs i with hb0 | hbd
              · right; simp [hb0]; dsimp only [polyDeg] at hq_deg ⊢; omega
              · right
                dsimp only [polyDeg] at hq_deg hbd ⊢
                have hta := MvPolynomial.totalDegree_add (bs i) q
                omega
            · simp only [hi, ↓reduceIte, add_zero]
              rcases hbs i with hb0 | hbd
              · exact Or.inl hb0
              · right; omega
          · rw [he_eq, ← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial, map_mul, hml,
              ← MvPolynomial.X_pow_eq_monomial, map_pow, mvToFourierML_X, var_sq, mul_one]
  have hsum_all : ∀ T : Finset (Fin n →₀ Nat),
      (∀ e ∈ T, e.sum (fun _ v => v) ≤ polyDeg p) →
      ∃ boolPolys : Fin n → MvPolynomial (Fin n) R,
        (∀ i, boolPolys i = 0 ∨ polyDeg (boolPolys i) + 2 ≤ polyDeg p) ∧
        (∑ e ∈ T, MvPolynomial.monomial e (p.coeff e)) -
          fourierMLToMv R n (mvToFourierML R n (∑ e ∈ T, MvPolynomial.monomial e (p.coeff e))) =
          ∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ 2 - 1) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simp⟩
    | @insert e rest he ih =>
        obtain ⟨bsR, hbsR, hidR⟩ := ih fun e' he' => hT e' (Finset.mem_insert_of_mem he')
        obtain ⟨S, bsE, hbsE, hidE, hmlE⟩ :=
          hmono_reduce e (e.sum fun _ v => v) rfl
        have hed : e.sum (fun _ v => v) ≤ polyDeg p := hT e (Finset.mem_insert_self e rest)
        have hce : MvPolynomial.monomial e (p.coeff e) -
            fourierMLToMv R n (mvToFourierML R n (MvPolynomial.monomial e (p.coeff e))) =
            MvPolynomial.C (p.coeff e) *
              (MvPolynomial.monomial e (1 : R) - ∏ i ∈ S, MvPolynomial.X i) := by
          have hm1 : MvPolynomial.monomial e (p.coeff e) =
              MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e (1 : R) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hm1, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, algebraMap_eq_C,
            C_mul_eq_smul, hmlE, map_smul, MvPolynomial.smul_eq_C_mul]
          dsimp only [fourierMLToMv, LinearMap.coe_mk, AddHom.coe_mk]
          have hmon : (∑ T : Finset (Fin n),
              MvPolynomial.C ((mono S : FourierMLPoly R n).coeff T) * ∏ i ∈ T, MvPolynomial.X i) =
              ∏ i ∈ S, MvPolynomial.X i := by
            simp [mono_coeff, ite_mul, one_mul, zero_mul]
          rw [hmon, MvPolynomial.algebraMap_eq]
          ring
        refine ⟨fun i => MvPolynomial.C (p.coeff e) * bsE i + bsR i, fun i => ?_, ?_⟩
        · dsimp only
          by_cases hc0 : MvPolynomial.C (p.coeff e) * bsE i = 0
          · rw [hc0, zero_add]; exact hbsR i
          · have hbd1 : polyDeg (MvPolynomial.C (p.coeff e) * bsE i) + 2 ≤ polyDeg p := by
              rcases hbsE i with h0 | hle
              · exact absurd (by simp [h0]) hc0
              · have hcm := MvPolynomial.totalDegree_mul (MvPolynomial.C (p.coeff e)) (bsE i)
                dsimp only [polyDeg] at hle ⊢
                rw [MvPolynomial.totalDegree_C, zero_add] at hcm
                dsimp only [polyDeg] at hed
                omega
            rcases hbsR i with hr0 | hrl
            · right; rw [hr0, add_zero]; exact hbd1
            · right
              have hta := MvPolynomial.totalDegree_add (MvPolynomial.C (p.coeff e) * bsE i) (bsR i)
              dsimp only [polyDeg] at hbd1 hrl ⊢
              omega
        · rw [Finset.sum_insert he, map_add, map_add]
          have hsum_split :
              (MvPolynomial.monomial e (p.coeff e) + ∑ x ∈ rest, MvPolynomial.monomial x (p.coeff x)) -
                (fourierMLToMv R n (mvToFourierML R n (MvPolynomial.monomial e (p.coeff e))) +
                  fourierMLToMv R n (mvToFourierML R n
                    (∑ x ∈ rest, MvPolynomial.monomial x (p.coeff x)))) =
              (MvPolynomial.monomial e (p.coeff e) -
                fourierMLToMv R n (mvToFourierML R n (MvPolynomial.monomial e (p.coeff e)))) +
              ((∑ x ∈ rest, MvPolynomial.monomial x (p.coeff x)) -
                fourierMLToMv R n (mvToFourierML R n
                  (∑ x ∈ rest, MvPolynomial.monomial x (p.coeff x)))) := by ring
          rw [hsum_split, hce, hidE, hidR, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hp_sum := MvPolynomial.as_sum p
  obtain ⟨bs, hbs, hid⟩ := hsum_all p.support fun e he =>
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) he
  refine ⟨bs, hbs, ?_⟩
  conv_lhs => rw [hp_sum]
  exact hid

/-- Evaluation of `mvToFourierML R n p` at any `{±1}` point `y` matches `MvPolynomial.eval y p`. -/
theorem eval_mvToFourierML_of_pm_one {y : Fin n → R} (hy : ∀ i, y i ^ 2 = 1)
    (p : MvPolynomial (Fin n) R) :
    eval y (mvToFourierML R n p) = MvPolynomial.eval y p := by
  let φ : FourierMLPoly R n →+* R :=
    { toFun := eval y
      map_one' := eval_one y
      map_mul' := eval_mul_of_pm_one hy
      map_zero' := eval_zero y
      map_add' := eval_add y }
  have heq : φ.comp (mvToFourierML R n).toRingHom =
      (MvPolynomial.eval₂Hom (RingHom.id R) y : MvPolynomial (Fin n) R →+* R) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ]
  exact RingHom.congr_fun heq p

/-- `{±1}` CNF clause polynomial in `FourierMLPoly F n`. -/
noncomputable def mlClause (F : Type) [Field F] {n : Nat} (c : Clause n) : FourierMLPoly F n :=
  mvToFourierML F n (fourierClausePoly F c)

/-- Evaluation of `mlClause F c` at `fourierAssign F α` over `(2 : F) ≠ 0` is `0` iff `c` is
satisfied by `α` (`1` otherwise). -/
theorem eval_mlClause {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (c : Clause n) (α : Fin n → Bool) :
    eval (fourierAssign F α) (mlClause F c) = if c.eval α then 0 else 1 := by
  have hy : ∀ i : Fin n, fourierAssign F α i ^ 2 = 1 := fun i => by
    dsimp only [fourierAssign]; cases α i <;> simp
  rw [mlClause, eval_mvToFourierML_of_pm_one hy, ← boolToFourierHom_clausePoly h2,
    eval_boolToFourierHom h2, PNP.AlgebraicProofCore.eval_clausePoly]

end EvalAndMvBridge

section RestrictionsAndPermutations

variable {R : Type} [CommRing R] {n : Nat}

/-- Single-variable `{±1}` restriction `Y_i ↦ α` (`α : R`) as an `R`-algebra endomorphism on
`FourierMLPoly R n`, assuming `α^2 = 1` when applied multiplicatively. Notice `restrictVarML`
literally sets `Y_i ↦ α` directly via coefficient folding `(coeff U + α * coeff (insert i U))`. -/
def restrictVarML (i : Fin n) (α : R) : FourierMLPoly R n →ₗ[R] FourierMLPoly R n where
  toFun p := ⟨fun U => if i ∈ U then 0 else p.coeff U + α * p.coeff (insert i U)⟩
  map_add' p q := by
    ext U; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : i ∈ U
    · simp [h]
    · simp [h]; ring
  map_smul' r p := by
    ext U; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    by_cases h : i ∈ U
    · simp [h]
    · simp [h]; ring

/-- Coefficient formula for the restriction `Y_i ↦ α`. -/
@[simp] theorem restrictVarML_coeff (i : Fin n) (α : R) (p : FourierMLPoly R n) (U : Finset (Fin n)) :
    (restrictVarML i α p).coeff U =
      if i ∈ U then 0 else p.coeff U + α * p.coeff (insert i U) := rfl

/-- Restriction fixes constants. -/
@[simp] theorem restrictVarML_C (i : Fin n) (α r : R) : restrictVarML i α (C r : FourierMLPoly R n) = C r := by
  ext U
  rw [restrictVarML_coeff, C_coeff]
  by_cases hU : i ∈ U
  · have hne0 : U ≠ ∅ := Finset.ne_empty_of_mem hU
    simp [hU, hne0]
  · have hne_ins : insert i U ≠ (∅ : Finset (Fin n)) := Finset.insert_ne_empty i U
    by_cases h0 : U = ∅
    · subst h0; simp [hU]
    · simp [hU, h0, hne_ins]

/-- Restriction fixes `1`. -/
@[simp] theorem restrictVarML_one (i : Fin n) (α : R) : restrictVarML i α (1 : FourierMLPoly R n) = 1 :=
  restrictVarML_C i α 1

/-- Restricting `Y_i ↦ α` sends `var i` to the constant `C α`. -/
@[simp] theorem restrictVarML_var_self (i : Fin n) (α : R) : restrictVarML i α (var i : FourierMLPoly R n) = C α := by
  ext U
  rw [restrictVarML_coeff, C_coeff]
  by_cases hU : i ∈ U
  · have hU0 : U ≠ ∅ := Finset.ne_empty_of_mem hU
    simp [hU, hU0]
  · by_cases h0 : U = ∅
    · subst h0; simp [var]
    · have hne : insert i U ≠ {i} := fun h => by
        have : U ⊆ {i} := by rw [← h]; exact Finset.subset_insert i U
        rcases Finset.subset_singleton_iff.mp this with rfl | rfl
        · exact h0 rfl
        · exact hU (Finset.mem_singleton_self i)
      have hne1 : U ≠ {i} := fun h => hU (h ▸ Finset.mem_singleton_self i)
      simp [hU, h0, var, hne, hne1]

/-- Restricting `Y_i ↦ α` fixes every other variable `var j` with `j ≠ i`. -/
@[simp] theorem restrictVarML_var_ne {i j : Fin n} (hne : j ≠ i) (α : R) :
    restrictVarML i α (var j : FourierMLPoly R n) = var j := by
  ext U
  rw [restrictVarML_coeff]
  by_cases hU : i ∈ U
  · have hneJ : U ≠ {j} := fun h => hne (Finset.mem_singleton.mp (h ▸ hU)).symm
    simp [var, hU, hneJ]
  · have hneIns : insert i U ≠ {j} := fun h =>
      hne (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self i U)).symm
    simp [var, hU, hneIns]

/-- Support of `restrictVarML i α p` lies inside `{S.erase i | S ∈ p.supp}`. -/
theorem supp_restrictVarML_subset (i : Fin n) (α : R) (p : FourierMLPoly R n) :
    (restrictVarML i α p).supp ⊆ p.supp.image (Finset.erase · i) := by
  intro U hU
  rw [mem_supp_iff, restrictVarML_coeff] at hU
  split_ifs at hU with hU_in
  · exact absurd rfl hU
  · rw [Finset.mem_image]
    by_cases hpU : p.coeff U ≠ 0
    · exact ⟨U, mem_supp_iff.mpr hpU, Finset.erase_eq_of_notMem hU_in⟩
    · have hpIns : p.coeff (insert i U) ≠ 0 := by
        intro h0
        apply hU
        have hpU0 : p.coeff U = 0 := not_not.mp hpU
        rw [hpU0, h0, mul_zero, add_zero]
      refine ⟨insert i U, mem_supp_iff.mpr hpIns, ?_⟩
      exact Finset.erase_insert hU_in

/-- Restricting one variable does not increase degree. -/
theorem deg_restrictVarML_le (i : Fin n) (α : R) (p : FourierMLPoly R n) : (restrictVarML i α p).deg ≤ p.deg := by
  apply Finset.sup_le
  intro U hU
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (supp_restrictVarML_subset i α p hU)
  exact le_trans (Finset.card_le_card (Finset.erase_subset i S)) (Finset.le_sup hS)

/-- Restricting one variable does not increase monomial size. -/
theorem msize_restrictVarML_le (i : Fin n) (α : R) (p : FourierMLPoly R n) : (restrictVarML i α p).msize ≤ p.msize :=
  le_trans (Finset.card_le_card (supp_restrictVarML_subset i α p)) Finset.card_image_le

/-- Multiplicativity of `restrictVarML i α` whenever `α ^ 2 = 1`: promotes `restrictVarML` to
an `R`-algebra endomorphism `restrictVarAlg`. -/
theorem restrictVarML_mul {i : Fin n} {α : R} (hα : α ^ 2 = 1) (p q : FourierMLPoly R n) :
    restrictVarML i α (p * q) = restrictVarML i α p * restrictVarML i α q := by
  have h1 : ∀ S : Finset (Fin n),
      restrictVarML i α (mono S) = if i ∈ S then α • mono (S.erase i) else mono S := by
    intro S
    ext U
    rw [restrictVarML_coeff]
    by_cases hiU : i ∈ U
    · simp only [hiU, ↓reduceIte]
      by_cases hiS : i ∈ S
      · have hne : U ≠ S.erase i := fun h => (Finset.notMem_erase i S) (h ▸ hiU)
        simp [hiS, hne]
      · have hne : U ≠ S := fun h => hiS (h ▸ hiU)
        simp [hiS, hne]
    · simp only [hiU, ↓reduceIte]
      by_cases hiS : i ∈ S
      · have hne1 : U ≠ S := fun h => hiU (h ▸ hiS)
        have hiff : insert i U = S ↔ U = S.erase i := by
          constructor
          · intro h; subst h; exact (Finset.erase_insert hiU).symm
          · intro h; subst h; exact Finset.insert_erase hiS
        simp only [hiS, ↓reduceIte, mono_coeff, hne1, zero_add, hiff, smul_coeff,
          mul_ite, mul_one, mul_zero]
      · have hne1 : insert i U ≠ S := fun h => hiS (h ▸ Finset.mem_insert_self i U)
        simp [hiS, hne1]
  have hmono : ∀ S T : Finset (Fin n),
      restrictVarML i α (mono S * mono T : FourierMLPoly R n) =
        restrictVarML i α (mono S) * restrictVarML i α (mono T) := by
    intro S T
    rw [mono_mul_mono, h1, h1, h1]
    have hα2 : α * α = 1 := by simpa [sq] using hα
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · have hiSD : i ∉ symmDiff S T := by simp [mem_symmDiff, hiS, hiT]
      have hsd : symmDiff (S.erase i) (T.erase i) = symmDiff S T := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hiS, hiT, mem_symmDiff]
        · simp [mem_symmDiff, hj]
      simp only [hiS, hiT, hiSD, ↓reduceIte, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        mono_mul_mono, hsd, smul_smul, hα2, one_smul]
    · have hiSD : i ∈ symmDiff S T := by simp [mem_symmDiff, hiS, hiT]
      have hsd : symmDiff (S.erase i) T = (symmDiff S T).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [mem_symmDiff, hiT]
        · simp [mem_symmDiff, hj]
      simp only [hiS, hiT, hiSD, ↓reduceIte, Algebra.smul_mul_assoc, mono_mul_mono, hsd]
    · have hiSD : i ∈ symmDiff S T := by simp [mem_symmDiff, hiS, hiT]
      have hsd : symmDiff S (T.erase i) = (symmDiff S T).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [mem_symmDiff, hiS]
        · simp [mem_symmDiff, hj]
      simp only [hiS, hiT, hiSD, ↓reduceIte, Algebra.mul_smul_comm, mono_mul_mono, hsd]
    · have hiSD : i ∉ symmDiff S T := by simp [mem_symmDiff, hiS, hiT]
      simp [hiS, hiT, hiSD]
  have hp : p * q = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      (p.coeff S * q.coeff T) • (mono S * mono T) := by
    nth_rw 1 [as_sum p, as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hrhs : restrictVarML i α p * restrictVarML i α q =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (p.coeff S * q.coeff T) • (restrictVarML i α (mono S) * restrictVarML i α (mono T)) := by
    nth_rw 1 [as_sum p, as_sum q]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [hp, hrhs, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_smul, hmono S T]

/-- `restrictVarAlg i α hα` as an `R`-algebra endomorphism when `α ^ 2 = 1`. -/
def restrictVarAlg (i : Fin n) (α : R) (hα : α ^ 2 = 1) :
    FourierMLPoly R n →ₐ[R] FourierMLPoly R n where
  toFun := restrictVarML i α
  map_one' := restrictVarML_one i α
  map_mul' := restrictVarML_mul hα
  map_zero' := (restrictVarML i α).map_zero
  map_add' := (restrictVarML i α).map_add
  commutes' := restrictVarML_C i α

/-- Sequential list restriction `restrictListML ρ p` applying `(i, α) ∈ ρ` in order. -/
def restrictListML : List (Fin n × R) → FourierMLPoly R n →ₗ[R] FourierMLPoly R n
  | [] => LinearMap.id
  | (i, α) :: rest => (restrictListML rest).comp (restrictVarML i α)

/-- Restricting a list of variables does not increase monomial size. -/
theorem msize_restrictListML_le (ρ : List (Fin n × R)) (p : FourierMLPoly R n) :
    (restrictListML ρ p).msize ≤ p.msize := by
  induction ρ generalizing p with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (ih _) (msize_restrictVarML_le x.1 x.2 p)

/-- Restricting a list of variables does not increase degree. -/
theorem deg_restrictListML_le (ρ : List (Fin n × R)) (p : FourierMLPoly R n) : (restrictListML ρ p).deg ≤ p.deg := by
  induction ρ generalizing p with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (ih _) (deg_restrictVarML_le x.1 x.2 p)

/-- Restriction by `{±1}` values is multiplicative. -/
theorem restrictListML_mul {ρ : List (Fin n × R)} (hρ : ∀ x ∈ ρ, x.2 ^ 2 = 1) (p q : FourierMLPoly R n) :
    restrictListML ρ (p * q) = restrictListML ρ p * restrictListML ρ q := by
  induction ρ generalizing p q with
  | nil => rfl
  | cons x xs ih =>
      simp only [restrictListML, LinearMap.comp_apply]
      rw [restrictVarML_mul (hρ x List.mem_cons_self)]
      exact ih (fun y hy => hρ y (List.mem_cons_of_mem _ hy)) _ _

/-- Restriction by a list fixes constants. -/
theorem restrictListML_C (ρ : List (Fin n × R)) (r : R) : restrictListML ρ (C r : FourierMLPoly R n) = C r := by
  induction ρ with
  | nil => rfl
  | cons x xs ih =>
      simp only [restrictListML, LinearMap.comp_apply, restrictVarML_C]
      exact ih

/-- Restriction by a list fixes `1`. -/
theorem restrictListML_one (ρ : List (Fin n × R)) : restrictListML ρ (1 : FourierMLPoly R n) = 1 := restrictListML_C ρ 1

/-- Variable permutation `σ : Equiv.Perm (Fin n)` lifted to an `R`-algebra automorphism of
`FourierMLPoly R n`. -/
def permuteML (σ : Equiv.Perm (Fin n)) : FourierMLPoly R n →ₐ[R] FourierMLPoly R n where
  toFun p := ⟨fun U => p.coeff (U.map σ.symm.toEmbedding)⟩
  map_one' := by
    ext U
    simp only [one_coeff, Finset.map_eq_empty]
  map_mul' p q := by
    ext U
    simp only [mul_coeff]
    let e : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun S => S.map σ.toEmbedding
        invFun := fun T => T.map σ.symm.toEmbedding
        left_inv := fun S => by ext i; simp
        right_inv := fun T => by ext i; simp }
    refine Fintype.sum_equiv e _ _ fun S => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    have hm_symm : ∀ (A : Finset (Fin n)) (i : Fin n),
        i ∈ A.map σ.symm.toEmbedding ↔ σ i ∈ A := fun A i => by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact ⟨σ i, h, Equiv.symm_apply_apply σ i⟩
    have hm_fwd : ∀ (A : Finset (Fin n)) (i : Fin n),
        σ i ∈ A.map σ.toEmbedding ↔ i ∈ A := fun A i => by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, h⟩; exact σ.injective h ▸ ha
      · intro h; exact ⟨i, h, rfl⟩
    have h1 : (S.map σ.toEmbedding).map σ.symm.toEmbedding = S := by ext i; simp
    have h2 : (symmDiff (S.map σ.toEmbedding) U).map σ.symm.toEmbedding =
        symmDiff S (U.map σ.symm.toEmbedding) := by
      ext i
      simp only [hm_symm, mem_symmDiff, hm_fwd]
    rw [h1, h2]
  map_zero' := by ext U; rfl
  map_add' p q := by ext U; rfl
  commutes' r := by ext U; simp only [algebraMap_eq_C, C_coeff, Finset.map_eq_empty]

/-- Coefficient formula for renaming variables along a permutation `σ`. -/
@[simp] theorem permuteML_coeff (σ : Equiv.Perm (Fin n)) (p : FourierMLPoly R n) (U : Finset (Fin n)) :
    (permuteML σ p).coeff U = p.coeff (U.map σ.symm.toEmbedding) := rfl

/-- Renaming along `σ` sends `var v` to `var (σ v)`. -/
@[simp] theorem permuteML_var (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    permuteML σ (var v : FourierMLPoly R n) = var (σ v) := by
  ext U
  simp only [permuteML_coeff, var, mono_coeff]
  have hiff : U.map σ.symm.toEmbedding = {v} ↔ U = {σ v} := by
    constructor
    · intro h
      ext j
      simp only [Finset.mem_singleton]
      have hj : j ∈ (U.map σ.symm.toEmbedding).map σ.toEmbedding ↔
          j ∈ ({v} : Finset (Fin n)).map σ.toEmbedding := by rw [h]
      simpa using hj
    · intro h; subst h; ext j; simp
  by_cases h2 : U = {σ v}
  · simp [h2]
  · have h1 : U.map σ.symm.toEmbedding ≠ {v} := fun h => h2 (hiff.mp h)
    simp [h1, h2]

/-- The support of `permuteML σ p` is the image of `supp p` under `σ`. -/
theorem supp_permuteML (σ : Equiv.Perm (Fin n)) (p : FourierMLPoly R n) :
    (permuteML σ p).supp = p.supp.image (Finset.map σ.toEmbedding) := by
  ext U
  simp only [mem_supp_iff, permuteML_coeff, Finset.mem_image]
  constructor
  · intro h
    refine ⟨U.map σ.symm.toEmbedding, h, ?_⟩
    ext i; simp
  · rintro ⟨S, hS, rfl⟩
    convert hS using 2
    ext i; simp

/-- Renaming variables preserves degree. -/
@[simp] theorem deg_permuteML (σ : Equiv.Perm (Fin n)) (p : FourierMLPoly R n) : (permuteML σ p).deg = p.deg := by
  dsimp only [deg]
  rw [supp_permuteML, Finset.sup_image]
  refine Finset.sup_congr rfl fun S _ => ?_
  simp

/-- Renaming variables preserves monomial size. -/
@[simp] theorem msize_permuteML (σ : Equiv.Perm (Fin n)) (p : FourierMLPoly R n) : (permuteML σ p).msize = p.msize := by
  dsimp only [msize]
  rw [supp_permuteML, Finset.card_image_of_injective]
  intro S₁ S₂ h
  ext i
  have hi : σ i ∈ S₁.map σ.toEmbedding ↔ σ i ∈ S₂.map σ.toEmbedding := by rw [h]
  simpa using hi

end RestrictionsAndPermutations

end FourierMLPoly

/-! ## Section 2: Static `FourierSoSProof` (`SOS_{±1}`) & Quadratic Representation `Lemma 3.3` -/

/-- A weighted square term `coeff • poly^2 * h` (`0 ≤ coeff`) inside a `{±1}` Sum-of-Squares
proof `SOS_{±1}`, where `ineqIdx = none` multiplies `1` and `ineqIdx = some v` multiplies
inequality constraint `ineqs[v]`. -/
structure FourierSoSSqTerm (F : Type) [Zero F] [LE F] (n : Nat) where
  -- Nonnegative scalar weight.
  coeff : F
  -- Proof of nonnegativity `0 ≤ coeff`.
  coeff_nonneg : 0 ≤ coeff
  -- Optional inequality index (`none ↦ 1`, `some v ↦ ineqs.getD v 0`).
  ineqIdx : Option Nat
  -- Polynomial factor `q_v`.
  poly : FourierMLPoly F n

/-- Static `{±1}` Sum-of-Squares / Positivstellensatz refutation of equality constraints `eqs = 0`
and inequality constraints `ineqs ≥ 0` over an ordered field `F`:
`∑ p_u * f_u + ∑ c_v • q_v^2 * h_v = -1` in `F[Y] / ⟨Y_i^2 - 1⟩`. -/
structure FourierSoSProof (F : Type) [CommRing F] [PartialOrder F] {n : Nat}
    (eqs ineqs : List (FourierMLPoly F n)) where
  -- Equality ideal terms `(u, p_u)` representing `p_u * eqs.getD u 0`.
  eqTerms : List (Nat × FourierMLPoly F n)
  -- Index validity for `eqTerms`.
  eqValid : ∀ t ∈ eqTerms, t.1 < eqs.length
  -- Sum-of-squares terms `c_v • q_v^2 * h_v`.
  sqTerms : List (FourierSoSSqTerm F n)
  -- Index validity for `sqTerms` when `ineqIdx = some v`.
  sqValid : ∀ t ∈ sqTerms, ∀ v, t.ineqIdx = some v → v < ineqs.length
  -- Static `{±1}` identity summing to `-1`.
  sum_eq_neg_one :
    (eqTerms.map fun t => t.2 * eqs.getD t.1 0).sum +
    (sqTerms.map fun t =>
      t.coeff • (t.poly ^ 2 * match t.ineqIdx with | none => 1 | some v => ineqs.getD v 0)).sum = -1

section FourierSoSOps

open FourierMLPoly

section FourierSoSDefs

variable {F : Type} [Field F] [LinearOrder F] {n : Nat}

/-- Unfold inequality multiplier at `Option Nat`: `none ↦ 1`, `some v ↦ ineqs.getD v 0`. -/
def ineqAt (ineqs : List (FourierMLPoly F n)) : Option Nat → FourierMLPoly F n
  | none => 1
  | some v => ineqs.getD v 0

/-- Total `{±1}` `SOS` degree `max (deg(p_u) + deg(f_u), 2 * deg(q_v) + deg(h_v))` (counting
`deg(0) = 0` consistently across terms). -/
noncomputable def FourierSoSProof.deg {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : Nat :=
  max
    ((π.eqTerms.map fun t => t.2.deg + (eqs.getD t.1 0).deg).foldl max 0)
    ((π.sqTerms.map fun t => 2 * t.poly.deg + (ineqAt ineqs t.ineqIdx).deg).foldl max 0)

/-- Reduced `{±1}` `SOS` degree `max (deg(p_u), 2 * deg(q_v))` (Sokolov Section 3.1). -/
noncomputable def FourierSoSProof.redDeg {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : Nat :=
  max
    ((π.eqTerms.map fun t => t.2.deg).foldl max 0)
    ((π.sqTerms.map fun t => 2 * t.poly.deg).foldl max 0)

/-- Monomial size of a `FourierSoSProof` (`∑ MSize(p_u) + ∑ MSize(q_v)`). -/
noncomputable def FourierSoSProof.size {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : Nat :=
  (π.eqTerms.map fun t => t.2.msize).sum + (π.sqTerms.map fun t => t.poly.msize).sum + 1

/-- Uncancelled quadratic size (`q`-size) of `FourierSoSProof` (`∑ MSize(p_u) + ∑ MSize(q_v)^2`). -/
noncomputable def FourierSoSProof.qSize {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : Nat :=
  (π.eqTerms.map fun t => t.2.msize).sum + (π.sqTerms.map fun t => t.poly.msize * t.poly.msize).sum

/-- Quadratic degree `qDeg` of `FourierSoSProof`: the maximum degree of any monomial appearing in
the uncancelled quadratic representation `(p_u; q_v × q_v)`. -/
noncomputable def FourierSoSProof.qDeg {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : Nat :=
  max
    ((π.eqTerms.map fun t => t.2.deg).foldl max 0)
    ((π.sqTerms.map fun t =>
      t.poly.supp.sup fun S₁ => t.poly.supp.sup fun S₂ => (symmDiff S₁ S₂).card).foldl max 0)

/-- Explicit uncancelled list of `(monomial, coeff)` terms in the quadratic representation of `π`
(where `q_v^2` is expanded over all pairs `S₁ ∈ q_v.supp, S₂ ∈ q_v.supp` without cancellations). -/
noncomputable def sosQuadRepTerms {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : List (Finset (Fin n) × F) :=
  (π.eqTerms.flatMap fun t =>
    t.2.supp.toList.map fun S => (S, t.2.coeff S)) ++
  (π.sqTerms.flatMap fun t =>
    t.poly.supp.toList.flatMap fun S₁ =>
      t.poly.supp.toList.map fun S₂ =>
        (symmDiff S₁ S₂, t.coeff * t.poly.coeff S₁ * t.poly.coeff S₂))

/-- Length of `sosQuadRepTerms π` equals `π.qSize`. -/
theorem sosQuadRepTerms_length {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) :
    (sosQuadRepTerms π).length = π.qSize := by
  dsimp only [sosQuadRepTerms, FourierSoSProof.qSize]
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  congr 1
  · congr 1
    refine List.map_congr_left fun t _ => ?_
    simp [msize]
  · congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [List.length_flatMap]
    simp only [List.length_map, Finset.length_toList]
    have hsum : ∀ (m : Nat) (xs : List (Finset (Fin n))),
        (xs.map fun _ => m).sum = xs.length * m := fun m xs => by
      induction xs with
      | nil => simp
      | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    exact (hsum t.poly.supp.card t.poly.supp.toList).trans (by simp [msize])

private theorem list_sum_sq_le_sq_sum (xs : List Nat) :
    (xs.map fun a => a * a).sum ≤ xs.sum * xs.sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : a * a + (rest.map fun x => x * x).sum ≤ a * a + rest.sum * rest.sum :=
        Nat.add_le_add_left ih _
      have h2 : a * a + rest.sum * rest.sum ≤ (a + rest.sum) * (a + rest.sum) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      exact le_trans h1 h2

/-- Quadratic size of `FourierSoSProof` is bounded by `π.size ^ 2`. -/
theorem FourierSoSProof.qSize_le_size_sq {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) : π.qSize ≤ π.size ^ 2 := by
  dsimp only [qSize, size]
  have hcomp : (π.sqTerms.map fun t => t.poly.msize * t.poly.msize) =
      (π.sqTerms.map fun t => t.poly.msize).map fun a => a * a := by
    rw [List.map_map]; rfl
  have h1 : (π.sqTerms.map fun t => t.poly.msize * t.poly.msize).sum ≤
      (π.sqTerms.map fun t => t.poly.msize).sum * (π.sqTerms.map fun t => t.poly.msize).sum := by
    rw [hcomp]; exact list_sum_sq_le_sq_sum _
  set a := (π.eqTerms.map fun t => t.2.msize).sum
  set b := (π.sqTerms.map fun t => t.poly.msize).sum
  rw [pow_two]
  nlinarith

private theorem foldl_max_le_iff' {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (xs.map f).foldl max 0 ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  suffices h : ∀ init : Nat, (xs.map f).foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B by
    simpa [Nat.zero_le] using h 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (f x)), Nat.max_le]
      tauto

/-- Characterization of `π.redDeg ≤ B`. -/
theorem FourierSoSProof.redDeg_le_iff {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) (B : Nat) :
    π.redDeg ≤ B ↔ (∀ t ∈ π.eqTerms, t.2.deg ≤ B) ∧ (∀ t ∈ π.sqTerms, 2 * t.poly.deg ≤ B) := by
  dsimp only [redDeg]
  rw [Nat.max_le, foldl_max_le_iff', foldl_max_le_iff']

/-- Characterization of `π.deg ≤ B`. -/
theorem FourierSoSProof.deg_le_iff {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) (B : Nat) :
    π.deg ≤ B ↔
      (∀ t ∈ π.eqTerms, t.2.deg + (eqs.getD t.1 0).deg ≤ B) ∧
      (∀ t ∈ π.sqTerms, 2 * t.poly.deg + (ineqAt ineqs t.ineqIdx).deg ≤ B) := by
  dsimp only [deg]
  rw [Nat.max_le, foldl_max_le_iff', foldl_max_le_iff']

/-- Relating `deg` and `redDeg`: `π.deg ≤ π.redDeg + max d_eq d_ineq`. -/
theorem FourierSoSProof.deg_le_redDeg_add {eqs ineqs : List (FourierMLPoly F n)} {d₀ : Nat}
    (heqs : ∀ f ∈ eqs, f.deg ≤ d₀) (hineqs : ∀ h ∈ ineqs, h.deg ≤ d₀)
    (π : FourierSoSProof F eqs ineqs) : π.deg ≤ π.redDeg + d₀ := by
  rw [π.deg_le_iff]
  have hr := (π.redDeg_le_iff π.redDeg).mp le_rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hlt := π.eqValid t ht
    have hf : eqs.getD t.1 0 ∈ eqs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact Nat.add_le_add (hr.1 t ht) (heqs _ hf)
  · have hi : (ineqAt ineqs t.ineqIdx).deg ≤ d₀ := by
      cases hidx : t.ineqIdx with
      | none => simp [ineqAt]
      | some v =>
          have hv := π.sqValid t ht v hidx
          have hm : ineqs.getD v 0 ∈ ineqs := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
            exact List.getElem_mem hv
          simpa [ineqAt] using hineqs _ hm
    exact Nat.add_le_add (hr.2 t ht) hi

/-- Characterization of `π.qDeg ≤ d`. -/
theorem FourierSoSProof.qDeg_le_iff {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) (d : Nat) :
    π.qDeg ≤ d ↔
      (∀ t ∈ π.eqTerms, t.2.deg ≤ d) ∧
      (∀ t ∈ π.sqTerms, ∀ S₁ ∈ t.poly.supp, ∀ S₂ ∈ t.poly.supp, (symmDiff S₁ S₂).card ≤ d) := by
  dsimp only [qDeg]
  rw [Nat.max_le, foldl_max_le_iff', foldl_max_le_iff']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht S₁ hS₁ S₂ hS₂ => ?_⟩
    exact le_trans (Finset.le_sup (f := fun S₂ => (symmDiff S₁ S₂).card) hS₂)
      (le_trans (Finset.le_sup (f := fun S₁ => t.poly.supp.sup fun S₂ => (symmDiff S₁ S₂).card) hS₁)
        (h2 t ht))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht => Finset.sup_le fun S₁ hS₁ => Finset.sup_le fun S₂ hS₂ => h2 t ht S₁ hS₁ S₂ hS₂⟩

/-- Every term `(S, c)` in `sosQuadRepTerms π` has `S.card ≤ π.qDeg`. -/
theorem card_le_qDeg_of_mem_sosQuadRep {eqs ineqs : List (FourierMLPoly F n)}
    {π : FourierSoSProof F eqs ineqs} {sc : Finset (Fin n) × F}
    (hsc : sc ∈ sosQuadRepTerms π) : sc.1.card ≤ π.qDeg := by
  have hq := (π.qDeg_le_iff π.qDeg).mp le_rfl
  dsimp only [sosQuadRepTerms] at hsc
  rcases List.mem_append.mp hsc with h1 | h2
  · obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp h1
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hmem
    exact le_trans (Finset.le_sup (Finset.mem_toList.mp hS)) (hq.1 t ht)
  · obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp h2
    obtain ⟨S₁, hS₁, hmem2⟩ := List.mem_flatMap.mp hmem
    obtain ⟨S₂, hS₂, rfl⟩ := List.mem_map.mp hmem2
    exact hq.2 t ht S₁ (Finset.mem_toList.mp hS₁) S₂ (Finset.mem_toList.mp hS₂)

/-- **Sokolov Lemma 3.3 (`sos_qDeg_le_implies_redDeg_le_two_mul`):**
If the uncancelled quadratic representation of `π : FourierSoSProof F eqs ineqs` has `qDeg ≤ d`,
then shifting each square factor `q_v` by multiplying by any nonzero monomial `S₁ ∈ q_v.supp`
(`q'_v := mono S₁ * q_v`) preserves `(q'_v)^2 = q_v^2` in `F[Y] / ⟨Y_i^2 - 1⟩` and yields a valid
`FourierSoSProof F eqs ineqs` of reduced degree `≤ 2 * d` and identical `qSize` / `size`. -/
theorem sos_qDeg_le_implies_redDeg_le_two_mul {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) {d : Nat} (hq : π.qDeg ≤ d) :
    ∃ π' : FourierSoSProof F eqs ineqs,
      π'.redDeg ≤ 2 * d ∧ π'.size = π.size ∧ π'.qSize = π.qSize := by
  let shiftSq (t : FourierSoSSqTerm F n) : FourierSoSSqTerm F n :=
    match t.poly.supp.toList with
    | [] => ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, 0⟩
    | S₁ :: _ => ⟨t.coeff, t.coeff_nonneg, t.ineqIdx, mono S₁ * t.poly⟩
  have hsq_eq : ∀ t : FourierSoSSqTerm F n, (shiftSq t).poly ^ 2 = t.poly ^ 2 := by
    intro t
    dsimp only [shiftSq]
    cases hl : t.poly.supp.toList with
    | nil => rw [supp_toList_eq_nil_eq_zero hl]
    | cons S₁ _ =>
        rw [sq, sq]
        calc (mono S₁ * t.poly) * (mono S₁ * t.poly)
            = (mono S₁ * mono S₁) * (t.poly * t.poly) := by ring
          _ = 1 * (t.poly * t.poly) := by rw [mono_mul_self]
          _ = t.poly * t.poly := one_mul _
  have hsq_msize : ∀ t : FourierSoSSqTerm F n, (shiftSq t).poly.msize = t.poly.msize := by
    intro t
    dsimp only [shiftSq]
    cases hl : t.poly.supp.toList with
    | nil => rw [supp_toList_eq_nil_eq_zero hl]
    | cons S₁ _ => exact msize_mono_mul S₁ t.poly
  let π' : FourierSoSProof F eqs ineqs :=
    { eqTerms := π.eqTerms
      eqValid := π.eqValid
      sqTerms := π.sqTerms.map shiftSq
      sqValid := fun t ht v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hidx : (shiftSq u).ineqIdx = u.ineqIdx := by
          dsimp only [shiftSq]; cases u.poly.supp.toList <;> rfl
        rw [hidx] at hv
        exact π.sqValid u hu v hv
      sum_eq_neg_one := by
        have hmap : (π.sqTerms.map shiftSq).map (fun t =>
              t.coeff • (t.poly ^ 2 * match t.ineqIdx with | none => 1 | some v => ineqs.getD v 0)) =
            π.sqTerms.map (fun t =>
              t.coeff • (t.poly ^ 2 * match t.ineqIdx with | none => 1 | some v => ineqs.getD v 0)) := by
          rw [List.map_map]
          refine List.map_congr_left fun t _ => ?_
          dsimp only [Function.comp_def]
          have hc : (shiftSq t).coeff = t.coeff := by
            dsimp only [shiftSq]; cases t.poly.supp.toList <;> rfl
          have hi : (shiftSq t).ineqIdx = t.ineqIdx := by
            dsimp only [shiftSq]; cases t.poly.supp.toList <;> rfl
          rw [hc, hi, hsq_eq t]
        rw [hmap]
        exact π.sum_eq_neg_one }
  have hq' := (π.qDeg_le_iff d).mp hq
  refine ⟨π', ?_, ?_, ?_⟩
  · rw [π'.redDeg_le_iff]
    refine ⟨fun t ht => le_trans (hq'.1 t ht) (by omega), fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hdeg_le : (shiftSq u).poly.deg ≤ d := by
      dsimp only [shiftSq]
      cases hl : u.poly.supp.toList with
      | nil => simp
      | cons S₁ _ =>
          have hS₁ : S₁ ∈ u.poly.supp := Finset.mem_toList.mp (by rw [hl]; exact List.mem_cons_self)
          apply Finset.sup_le
          intro U hU
          rw [supp_mono_mul] at hU
          obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hU
          exact hq'.2 u hu S₁ hS₁ S₂ hS₂
    omega
  · simp [π', FourierSoSProof.size, List.map_map, Function.comp_def, hsq_msize]
  · simp [π', FourierSoSProof.qSize, List.map_map, Function.comp_def, hsq_msize]

end FourierSoSDefs

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

/-- Unconditional soundness of `FourierSoSProof`: no `{±1}` point satisfies `eqs = 0` and
`ineqs ≥ 0`. -/
theorem FourierSoSProof.sound {eqs ineqs : List (FourierMLPoly F n)}
    (π : FourierSoSProof F eqs ineqs) (y : Fin n → F) (hy : ∀ i, y i ^ 2 = 1)
    (heq : ∀ f ∈ eqs, eval y f = 0) (hineq : ∀ h ∈ ineqs, 0 ≤ eval y h) : False := by
  have hid := congrArg (eval y) π.sum_eq_neg_one
  rw [eval_add, eval_neg, eval_one] at hid
  have heq_z : eval y (π.eqTerms.map fun t => t.2 * eqs.getD t.1 0).sum = 0 := by
    suffices hgo : ∀ ts : List (Nat × FourierMLPoly F n), (∀ t ∈ ts, t.1 < eqs.length) →
        eval y (ts.map fun t => t.2 * eqs.getD t.1 0).sum = 0 from hgo π.eqTerms π.eqValid
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
        rw [List.map_cons, List.sum_cons, eval_add, eval_mul_of_pm_one hy]
        have hlt := hts t List.mem_cons_self
        have hmem : eqs.getD t.1 0 ∈ eqs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        rw [heq _ hmem, mul_zero, zero_add]
        exact ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
  have hsq_nn : 0 ≤ eval y (π.sqTerms.map fun t =>
      t.coeff • (t.poly ^ 2 * match t.ineqIdx with | none => 1 | some v => ineqs.getD v 0)).sum := by
    suffices hgo : ∀ ts : List (FourierSoSSqTerm F n),
        (∀ t ∈ ts, ∀ v, t.ineqIdx = some v → v < ineqs.length) →
        0 ≤ eval y (ts.map fun t =>
          t.coeff • (t.poly ^ 2 * match t.ineqIdx with | none => 1 | some v => ineqs.getD v 0)).sum from
      hgo π.sqTerms π.sqValid
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
        rw [List.map_cons, List.sum_cons, eval_add, eval_smul, eval_mul_of_pm_one hy]
        refine add_nonneg (mul_nonneg t.coeff_nonneg (mul_nonneg ?_ ?_))
          (ih fun u hu => hts u (List.mem_cons_of_mem _ hu))
        · rw [sq, eval_mul_of_pm_one hy]; exact mul_self_nonneg _
        · cases hidx : t.ineqIdx with
          | none => simp
          | some v =>
              have hv := hts t List.mem_cons_self v hidx
              have hmem : ineqs.getD v 0 ∈ ineqs := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
                exact List.getElem_mem hv
              exact hineq _ hmem
  rw [heq_z, zero_add] at hid
  linarith

/-- CNF soundness of `FourierSoSProof` with `ineqs = []` when `2 ≠ 0`. -/
theorem FourierSoSProof.cnf_sound {cnf : CNF n} (π : FourierSoSProof F (cnf.map (mlClause F)) []) :
    cnf.Unsatisfiable := by
  have h2 : (2 : F) ≠ 0 := two_pos.ne'
  intro α
  by_contra hsat
  have ht : cnf.eval α = true := Bool.eq_true_of_not_eq_false hsat
  apply π.sound (fourierAssign F α) (fun i => by dsimp only [fourierAssign]; cases α i <;> simp)
  · intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hcev : c.eval α = true := (List.all_eq_true.mp ht) c hc
    rw [eval_mlClause h2 c α, hcev]
    simp
  · intro _ h; cases h

private theorem list_sum_flatMap {α β : Type} [AddCommMonoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_map_neg_sum {α : Type} [AddCommGroup α] (xs : List α) :
    ((List.finRange xs.length).map fun k => -xs[k.val]).sum = -xs.sum := by
  have hsum : ∀ ys : List α, (ys.map Neg.neg).sum = -ys.sum := fun ys => by
    induction ys with
    | nil => simp
    | cons x rest ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; abel
  have h : ((List.finRange xs.length).map fun k => -xs[k.val]) = xs.map Neg.neg := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [h, hsum xs]

private theorem filter_ne_map_sum {n : Nat} {α : Type} [AddCommMonoid α]
    (i₁ : Fin n) (f : Fin n → α) (xs : List (Fin n)) :
    ((xs.filter fun i₂ => decide (i₁ ≠ i₂)).map f).sum =
      (xs.map fun i₂ => if i₁ = i₂ then 0 else f i₂).sum := by
  induction xs with
  | nil => simp
  | cons i₂ rest ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases he : i₁ = i₂
      · rw [decide_eq_false (not_not.mpr he)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if i₁ = i₂ then (0 : α) else f i₂) = 0 from by simp [he], zero_add, ih]
      · rw [decide_eq_true he]
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        rw [show (if i₁ = i₂ then (0 : α) else f i₂) = f i₂ from by simp [he], ih]

/-- Explicit `{±1}` degree-`2` `FourierSoSProof ℚ` refutation of linear/quadratic `PHP^3_2`
(witnessing `-1 = ∑_{j < 2} (1 - ∑_{i < 3} (1 - Y_{i, j})/2)^2 - ∑_i p_i - ∑_{i1 ≠ i2, j} h_{i1,i2,j}`):
verifies concretely over `6` Boolean variables `Fin (3 * 2)` that `PHP^3_2` admits a degree-`2`
`SOS_{±1}` proof. -/
theorem php3_2_fourierSoS_deg2 :
    let xVar : Fin 3 → Fin 2 → FourierMLPoly ℚ 6 := fun i j =>
      ((2⁻¹ : ℚ) • (1 - var (⟨i.val * 2 + j.val, by omega⟩ : Fin 6)))
    let eqs : List (FourierMLPoly ℚ 6) :=
      ((List.finRange 3).map fun i => 1 - (xVar i 0 + xVar i 1)) ++
      ((List.finRange 3).flatMap fun i₁ =>
        ((List.finRange 3).filter fun i₂ => decide (i₁ ≠ i₂)).flatMap fun i₂ =>
          (List.finRange 2).map fun j => xVar i₁ j * xVar i₂ j)
    ∃ π : FourierSoSProof ℚ eqs [], π.deg ≤ 2 := by
  intro xVar eqs
  let pList := (List.finRange 3).map fun i => 1 - (xVar i 0 + xVar i 1)
  let holeList := (List.finRange 3).flatMap fun i₁ =>
    ((List.finRange 3).filter fun i₂ => decide (i₁ ≠ i₂)).flatMap fun i₂ =>
      (List.finRange 2).map fun j => xVar i₁ j * xVar i₂ j
  have heqs_split : eqs = pList ++ holeList := rfl
  have hplen : pList.length = 3 := by simp [pList]
  let hSum : Fin 2 → FourierMLPoly ℚ 6 := fun j => xVar 0 j + xVar 1 j + xVar 2 j
  let eqP : List (Nat × FourierMLPoly ℚ 6) :=
    ((List.finRange 3).map fun i => (i.val, -1)) ++
    ((List.finRange holeList.length).map fun k => (3 + k.val, -1))
  let sqP : List (FourierSoSSqTerm ℚ 6) :=
    (List.finRange 2).map fun j => ⟨1, zero_le_one, none, 1 - hSum j⟩
  have heqValid : ∀ t ∈ eqP, t.1 < eqs.length := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      rw [heqs_split, List.length_append, hplen]; omega
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
      rw [heqs_split, List.length_append, hplen]; omega
  have hidem : ∀ i : Fin 3, ∀ j : Fin 2, xVar i j * xVar i j = xVar i j := fun i j => by
    let v : Fin 6 := ⟨i.val * 2 + j.val, by omega⟩
    have hv : (var v : FourierMLPoly ℚ 6) * var v = 1 := by rw [← sq]; exact var_sq v
    have hsq1 : ((1 : FourierMLPoly ℚ 6) - var v) * (1 - var v) = (2 : ℚ) • (1 - var v) := by
      calc ((1 : FourierMLPoly ℚ 6) - var v) * (1 - var v)
          = 1 - (var v + var v) + var v * var v := by ring
        _ = 1 - (var v + var v) + 1 := by rw [hv]
        _ = (2 : ℚ) • (1 - var v) := by ext S; simp; ring
    dsimp only [xVar]
    change ((2⁻¹ : ℚ) • (1 - var v)) * ((2⁻¹ : ℚ) • (1 - var v)) = (2⁻¹ : ℚ) • (1 - var v)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq1, smul_smul]; norm_num
  have hsum : (eqP.map fun t => t.2 * eqs.getD t.1 0).sum +
      (sqP.map fun t => t.coeff • (t.poly ^ 2 *
        match t.ineqIdx with | none => 1 | some v => ([] : List (FourierMLPoly ℚ 6)).getD v 0)).sum = -1 := by
    have heq_p : (((List.finRange 3).map fun i : Fin 3 => (i.val, (-1 : FourierMLPoly ℚ 6))).map
        fun t => t.2 * eqs.getD t.1 0).sum = -(∑ i : Fin 3, (1 - (xVar i 0 + xVar i 1))) := by
      have hcongr : ((List.finRange 3).map fun i : Fin 3 => (i.val, (-1 : FourierMLPoly ℚ 6))).map
          (fun t => t.2 * eqs.getD t.1 0) =
          (List.finRange 3).map fun i : Fin 3 => -(1 - (xVar i 0 + xVar i 1)) := by
        rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
        have hi : i.val < pList.length := by rw [hplen]; exact i.isLt
        dsimp only [Function.comp_def]
        rw [heqs_split, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi, Option.getD_some]; simp [pList]
      rw [hcongr, ← Fin.sum_univ_def, Finset.sum_neg_distrib]
    have heq_h : (((List.finRange holeList.length).map fun k : Fin holeList.length =>
        (3 + k.val, (-1 : FourierMLPoly ℚ 6))).map fun t => t.2 * eqs.getD t.1 0).sum = -holeList.sum := by
      have hcongr : ((List.finRange holeList.length).map fun k => (3 + k.val, (-1 : FourierMLPoly ℚ 6))).map
          (fun t => t.2 * eqs.getD t.1 0) = (List.finRange holeList.length).map fun k => -holeList[k.val] := by
        rw [List.map_map]; refine List.map_congr_left fun k _ => ?_
        dsimp only [Function.comp_def]
        rw [heqs_split, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hplen]; omega),
          hplen, Nat.add_sub_cancel_left, List.getElem?_eq_getElem k.isLt, Option.getD_some,
          neg_mul, one_mul]
      rw [hcongr]; exact list_map_neg_sum holeList
    have hhole_eval : holeList.sum = ∑ j : Fin 2, ((hSum j) ^ 2 - (xVar 0 j + xVar 1 j + xVar 2 j)) := by
      have hhsum : holeList.sum = ∑ i₁ : Fin 3, ∑ i₂ : Fin 3,
          if i₁ = i₂ then 0 else (xVar i₁ 0 * xVar i₂ 0 + xVar i₁ 1 * xVar i₂ 1) := by
        dsimp only [holeList]; rw [list_sum_flatMap, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [list_sum_flatMap, filter_ne_map_sum, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        split_ifs
        · rfl
        · rw [← Fin.sum_univ_def, Fin.sum_univ_two]
      rw [hhsum]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, hSum, sq,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
        add_mul, mul_add, hidem]
      ring
    have hsq_eval : (sqP.map fun t => t.coeff • (t.poly ^ 2 *
        match t.ineqIdx with | none => 1 | some v => ([] : List (FourierMLPoly ℚ 6)).getD v 0)).sum =
        ∑ j : Fin 2, (1 - hSum j) ^ 2 := by
      simp only [sqP, List.map_map, Function.comp_def, one_smul, mul_one, ← Fin.sum_univ_def]
    rw [List.map_append, List.sum_append, heq_p, heq_h, hhole_eval, hsq_eval]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, hSum]; ring
  refine ⟨⟨eqP, heqValid, sqP, (fun t ht _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; cases h), hsum⟩, ?_⟩
  rw [FourierSoSProof.deg_le_iff]
  have hxeq : ∀ i : Fin 3, ∀ j : Fin 2, (xVar i j).deg ≤ 1 := fun i j =>
    le_trans (deg_smul_le _ _) (le_trans (deg_add_le _ _) (max_le (by simp)
      (le_trans (deg_neg _).le (deg_var_le _))))
  have hp_deg : ∀ i : Fin 3, (1 - (xVar i 0 + xVar i 1)).deg ≤ 1 := fun i =>
    le_trans (deg_add_le _ _) (max_le (by simp) (le_trans (deg_neg _).le
      (le_trans (deg_add_le _ _) (max_le (hxeq i 0) (hxeq i 1)))))
  have hneg1_deg : (-1 : FourierMLPoly ℚ 6).deg = 0 := by rw [deg_neg, deg_one]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.mp ht with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      have hi : i.val < pList.length := by rw [hplen]; exact i.isLt
      have hget : eqs.getD i.val 0 = 1 - (xVar i 0 + xVar i 1) := by
        rw [heqs_split, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi, Option.getD_some]; simp [pList]
      have hp := hp_deg i; rw [hget, hneg1_deg, zero_add]; omega
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
      have hget : eqs.getD (3 + k.val) 0 ∈ eqs := by
        have hlt : 3 + k.val < eqs.length := by rw [heqs_split, List.length_append, hplen]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rcases List.mem_append.mp hget with hp | hh
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp hp
        have hp' := hp_deg i; rw [← hi, hneg1_deg, zero_add]; omega
      · obtain ⟨i₁, _, hm1⟩ := List.mem_flatMap.mp hh
        obtain ⟨i₂, _, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hm2
        have h2' := le_trans (deg_mul_le _ _) (Nat.add_le_add (hxeq i₁ j) (hxeq i₂ j))
        rw [← hj, hneg1_deg, zero_add]; exact h2'
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    have hdeg1 : (1 - hSum j).deg ≤ 1 :=
      le_trans (deg_add_le _ _) (max_le (by simp) (le_trans (deg_neg _).le
        (le_trans (deg_add_le _ _) (max_le (le_trans (deg_add_le _ _) (max_le (hxeq 0 j) (hxeq 1 j)))
          (hxeq 2 j)))))
    simp only [ineqAt, deg_one, add_zero]; omega

end FourierSoSOps

/-! ## Section 3: `{±1}` Quotient `PCR` (`FourierPCRMLProof`), Lazy Rep, & `Lemma 3.6` -/

/-- A `{±1}` Polynomial Calculus step directly in `FourierMLPoly F n` (eliminating `Y_i^2 - 1`
implicitly and replacing twin variables `x̄_i` by `-y_i` over `{±1}` as in Sokolov Section 3.2). -/
inductive FourierMLPCStep (F : Type) (n : Nat) where
  -- Introduce axiom `axioms.getD j 0`.
  | axiomStep (j : Nat)
  -- Linear combination `α • p_{idx₁} + β • p_{idx₂}` of earlier lines.
  | lincomb (α : F) (idx₁ : Nat) (β : F) (idx₂ : Nat)
  -- Multiply an earlier line by `{±1}` variable `Y_v`.
  | mulVar (idx : Nat) (v : Fin n)

/-- Evaluate one `FourierMLPCStep` against `axioms` and `prev`. -/
def fourierMLPcEvalStep {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (prev : List (FourierMLPoly F n)) :
    FourierMLPCStep F n → FourierMLPoly F n
  | .axiomStep j => axioms.getD j 0
  | .lincomb α idx₁ β idx₂ => α • prev.getD idx₁ 0 + β • prev.getD idx₂ 0
  | .mulVar idx v => FourierMLPoly.var v * prev.getD idx 0

/-- Accumulate derived `FourierMLPoly F n` lines. -/
def fourierMLPcLinesAux {F : Type} [CommRing F] {n : Nat}
    (axioms acc : List (FourierMLPoly F n)) :
    List (FourierMLPCStep F n) → List (FourierMLPoly F n)
  | [] => acc
  | s :: ss => fourierMLPcLinesAux axioms (acc ++ [fourierMLPcEvalStep axioms acc s]) ss

/-- Full derived lines list for a `FourierMLPCStep` sequence. -/
def fourierMLPcLines {F : Type} [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) (steps : List (FourierMLPCStep F n)) :
    List (FourierMLPoly F n) :=
  fourierMLPcLinesAux axioms [] steps

/-- A `{±1}` quotient `PCR` refutation `FourierPCRMLProof F axioms` (`PCR^F_{±1}`). -/
structure FourierPCRMLProof (F : Type) [CommRing F] {n : Nat}
    (axioms : List (FourierMLPoly F n)) where
  -- Sequence of derivation steps.
  steps : List (FourierMLPCStep F n)
  -- Proof terminates at `1`.
  last_one : (fourierMLPcLines axioms steps).getLast? = some 1

section FourierPCRMLOps

open FourierMLPoly

section PCRMLCommRingDefs

variable {F : Type} [CommRing F] {n : Nat}

/-- Degree of a `FourierPCRMLProof`: maximum `deg` across all derived lines. -/
noncomputable def FourierPCRMLProof.deg {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : Nat :=
  ((fourierMLPcLines axioms π.steps).map FourierMLPoly.deg).foldl max 0

/-- Monomial size of a `FourierPCRMLProof`: sum of `msize` across derived lines plus `1`. -/
noncomputable def FourierPCRMLProof.size {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : Nat :=
  ((fourierMLPcLines axioms π.steps).map FourierMLPoly.msize).sum + 1

/-- Uncancelled lazy formal sum representation `(ℓπp)_i : List (Finset (Fin n) × F)` for
each line `i` of `FourierPCRMLProof` (Sokolov Section 3.2): omits identically zero lines, keeps
nonzero axioms and variable products as their canonical monomial lists, and expands nonzero
`α p_a + β p_b` as uncancelled concatenation. -/
noncomputable def pcrLazyLinesAux (axioms : List (FourierMLPoly F n)) :
    List (FourierMLPoly F n) → List (FourierMLPCStep F n) →
      List (List (Finset (Fin n) × F)) → List (List (Finset (Fin n) × F))
  | _, [], lacc => lacc
  | pacc, s :: ss, lacc =>
      let pnew := fourierMLPcEvalStep axioms pacc s
      let lnew : List (Finset (Fin n) × F) :=
        if pnew = 0 then []
        else
          match s with
          | .axiomStep _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .mulVar _ _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .lincomb α idx₁ β idx₂ =>
              let l₁ := pacc.getD idx₁ 0
              let l₂ := pacc.getD idx₂ 0
              (if α = 0 then [] else l₁.supp.toList.map fun S => (S, α * l₁.coeff S)) ++
              (if β = 0 then [] else l₂.supp.toList.map fun S => (S, β * l₂.coeff S))
      pcrLazyLinesAux axioms (pacc ++ [pnew]) ss (lacc ++ [lnew])

/-- Quadratic uncancelled representation `(ℓπp)_i^2` of `π : FourierPCRMLProof F axioms`
as a flat list of `(symmDiff S₁ S₂, c₁ * c₂)` terms. -/
noncomputable def pcrQuadRepTerms {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : List (Finset (Fin n) × F) :=
  (pcrLazyLinesAux axioms [] π.steps []).flatMap fun l =>
    l.flatMap fun (S₁, c₁) => l.map fun (S₂, c₂) => (symmDiff S₁ S₂, c₁ * c₂)

/-- Quadratic size (`q`-size) of `π : FourierPCRMLProof F axioms`: the number of terms in
`pcrQuadRepTerms π`. -/
noncomputable def FourierPCRMLProof.qSize {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : Nat :=
  (pcrQuadRepTerms π).length

/-- Quadratic degree `qDeg` of `π : FourierPCRMLProof F axioms`. -/
noncomputable def FourierPCRMLProof.qDeg {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : Nat :=
  (pcrQuadRepTerms π).foldl (fun acc t => max acc t.1.card) 0

end PCRMLCommRingDefs

variable {F : Type} [Field F] {n : Nat}

/-- Unconditional soundness of `FourierPCRMLProof` over any `[Field F]`. -/
theorem FourierPCRMLProof.sound {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) (y : Fin n → F) (hy : ∀ i, y i ^ 2 = 1)
    (hax : ∀ f ∈ axioms, eval y f = 0) : False := by
  have hgo : ∀ (ss : List (FourierMLPCStep F n)) (acc : List (FourierMLPoly F n)),
      (∀ p ∈ acc, eval y p = 0) →
      ∀ p ∈ fourierMLPcLinesAux axioms acc ss, eval y p = 0 := by
    intro ss; induction ss with
    | nil => intro acc ha p hp; exact ha p hp
    | cons s rest ih =>
        intro acc ha p hp
        apply ih _ (fun q hq => ?_) p hp
        rcases List.mem_append.mp hq with hqa | hqs
        · exact ha q hqa
        · rw [List.mem_singleton.mp hqs]
          have hget : ∀ idx, eval y (acc.getD idx 0) = 0 := fun idx => by
            by_cases hidx : idx < acc.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
              exact ha _ (List.getElem_mem hidx)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                Option.getD_none, eval_zero]
          cases s with
          | axiomStep j =>
              dsimp only [fourierMLPcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact hax _ (List.getElem_mem hj)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, eval_zero]
          | lincomb α idx₁ β idx₂ =>
              simp only [fourierMLPcEvalStep, eval_add, eval_smul, hget, mul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [fourierMLPcEvalStep]; rw [eval_mul_of_pm_one hy, hget, mul_zero]
  have hev := hgo π.steps [] (fun _ h => nomatch h) 1 (List.mem_of_getLast? π.last_one)
  rw [eval_one] at hev; exact one_ne_zero hev

private theorem supp_toList_sum_eq (q : FourierMLPoly F n) :
    ((q.supp.toList.map fun S => (S, q.coeff S)).map fun t => t.2 • mono t.1).sum = q := by
  rw [List.map_map]
  have heq : (q.supp.toList.map ((fun t : Finset (Fin n) × F => (t.2 • mono t.1 : FourierMLPoly F n)) ∘
      fun S => (S, q.coeff S))) = q.supp.toList.map fun S => q.coeff S • mono S := rfl
  rw [heq, ← List.sum_toFinset _ q.supp.nodup_toList]
  calc (q.supp.toList.toFinset).sum (fun S => q.coeff S • mono S)
      = ∑ S ∈ q.supp, q.coeff S • mono S := Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
    _ = q := (as_sum_supp q).symm

private theorem pcrLazyLinesAux_spec (axioms : List (FourierMLPoly F n)) :
    ∀ (pacc : List (FourierMLPoly F n)) (ss : List (FourierMLPCStep F n))
      (lacc : List (List (Finset (Fin n) × F))),
      lacc.length = pacc.length →
      (∀ k < lacc.length,
        ((lacc.getD k []).map fun t => t.2 • mono t.1).sum = pacc.getD k 0) →
      (∀ k < lacc.length, lacc.getD k [] ≠ [] → pacc.getD k 0 ≠ 0) →
      (∀ l ∈ lacc, l.length ≤ 2 * (pacc.map msize).sum) →
      let pOut := fourierMLPcLinesAux axioms pacc ss
      let lOut := pcrLazyLinesAux axioms pacc ss lacc
      lOut.length = pOut.length ∧
      (∀ k < lOut.length,
        ((lOut.getD k []).map fun t => t.2 • mono t.1).sum = pOut.getD k 0) ∧
      (∀ k < lOut.length, lOut.getD k [] ≠ [] → pOut.getD k 0 ≠ 0) ∧
      (∀ l ∈ lOut, l.length ≤ 2 * (pOut.map msize).sum) := by
  intro pacc ss
  induction ss generalizing pacc with
  | nil => intro lacc hl hk hnz hlen; exact ⟨hl, hk, hnz, hlen⟩
  | cons s rest ih =>
      intro lacc hl hk hnz hlen
      let pnew := fourierMLPcEvalStep axioms pacc s
      let lnew : List (Finset (Fin n) × F) :=
        if pnew = 0 then []
        else
          match s with
          | .axiomStep _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .mulVar _ _ => pnew.supp.toList.map fun S => (S, pnew.coeff S)
          | .lincomb α idx₁ β idx₂ =>
              let l₁ := pacc.getD idx₁ 0
              let l₂ := pacc.getD idx₂ 0
              (if α = 0 then [] else l₁.supp.toList.map fun S => (S, α * l₁.coeff S)) ++
              (if β = 0 then [] else l₂.supp.toList.map fun S => (S, β * l₂.coeff S))
      have hlnew_sum : (lnew.map fun t => t.2 • mono t.1).sum = pnew := by
        dsimp only [lnew]
        split_ifs with hpz
        · simp [hpz]
        · cases s with
          | axiomStep j => exact supp_toList_sum_eq pnew
          | mulVar idx v => exact supp_toList_sum_eq pnew
          | lincomb α idx₁ β idx₂ =>
              dsimp only [pnew, fourierMLPcEvalStep]
              rw [List.map_append, List.sum_append]
              have hscaled : ∀ (c : F) (q : FourierMLPoly F n),
                  ((if c = 0 then [] else q.supp.toList.map fun S => (S, c * q.coeff S)).map
                    fun t => t.2 • mono t.1).sum = c • q := fun c q => by
                by_cases hc : c = 0
                · subst hc; simp
                · simp only [hc, ↓reduceIte, List.map_map]
                  have hmul : (q.supp.toList.map fun S => (c * q.coeff S) • (mono S : FourierMLPoly F n)).sum =
                      c • (q.supp.toList.map fun S => q.coeff S • (mono S : FourierMLPoly F n)).sum := by
                    clear * -; induction q.supp.toList with
                    | nil => simp | cons _ _ ihx => simp [ihx, smul_smul, smul_add]
                  have hqs := supp_toList_sum_eq q; rw [List.map_map] at hqs
                  change (q.supp.toList.map fun S => (c * q.coeff S) • mono S).sum = c • q
                  rw [hmul]; exact congrArg (c • ·) hqs
              rw [hscaled, hscaled]
      have hlnew_nz : lnew ≠ [] → pnew ≠ 0 := fun hne hp0 => hne (by simp [lnew, hp0])
      have hm_getD : ∀ idx, (pacc.getD idx 0).msize ≤ (pacc.map msize).sum := fun idx => by
        by_cases hidx : idx < pacc.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hidx))
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
            Option.getD_none, msize_zero]; exact Nat.zero_le _
      have hlnew_len : lnew.length ≤ 2 * ((pacc ++ [pnew]).map msize).sum := by
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        dsimp only [lnew]
        split_ifs with hpz
        · simp
        · cases s with
          | axiomStep _ | mulVar _ _ =>
              simp only [List.length_map, Finset.length_toList]
              change pnew.msize ≤ 2 * ((pacc.map msize).sum + pnew.msize); omega
          | lincomb α idx₁ β idx₂ =>
              rw [List.length_append]
              have hsc : ∀ (c : F) (q : FourierMLPoly F n),
                  (if c = 0 then ([] : List (Finset (Fin n) × F)) else
                    q.supp.toList.map fun S => (S, c * q.coeff S)).length ≤ q.msize := fun c q => by
                split_ifs <;> simp [msize]
              have h1 := le_trans (hsc α (pacc.getD idx₁ 0)) (hm_getD idx₁)
              have h2 := le_trans (hsc β (pacc.getD idx₂ 0)) (hm_getD idx₂); omega
      have hstep_inv : ∀ k < (lacc ++ [lnew]).length,
          (((lacc ++ [lnew]).getD k []).map fun t => t.2 • mono t.1).sum = (pacc ++ [pnew]).getD k 0 ∧
          ((lacc ++ [lnew]).getD k [] ≠ [] → (pacc ++ [pnew]).getD k 0 ≠ 0) := fun k hklt => by
        rw [List.length_append, List.length_singleton] at hklt
        simp only [List.getD_eq_getElem?_getD]
        by_cases hk0 : k < lacc.length
        · rw [List.getElem?_append_left hk0, List.getElem?_append_left (hl ▸ hk0)]
          exact ⟨by simpa only [List.getD_eq_getElem?_getD] using hk k hk0,
            fun hne => hnz k hk0 (by simpa only [List.getD_eq_getElem?_getD] using hne)⟩
        · have heq : k = lacc.length := by omega
          subst heq
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
            hl, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact ⟨hlnew_sum, hlnew_nz⟩
      have hlen' : ∀ l ∈ lacc ++ [lnew], l.length ≤ 2 * ((pacc ++ [pnew]).map msize).sum := fun l hlmem => by
        rcases List.mem_append.mp hlmem with h1 | h2
        · have hle := hlen l h1
          have hsum_le : (pacc.map msize).sum ≤ ((pacc ++ [pnew]).map msize).sum := by simp
          omega
        · rw [List.mem_singleton.mp h2]; exact hlnew_len
      exact ih (pacc ++ [pnew]) (lacc ++ [lnew]) (by simp [hl])
        (fun k hklt => (hstep_inv k hklt).1) (fun k hklt => (hstep_inv k hklt).2) hlen'

private theorem list_sum_sq_nonempty_bound {α : Type} :
    ∀ (ls : List (List α)) (ms : List Nat) (B : Nat),
      ls.length = ms.length →
      (∀ k < ls.length, ls.getD k [] ≠ [] → 1 ≤ ms.getD k 0) →
      (∀ l ∈ ls, l.length ≤ B) →
      (ls.map fun l => l.length * l.length).sum ≤ ms.sum * (B * B)
  | [], [], _, _, _, _ => by simp
  | l :: ls, m :: ms, B, hlen, hnz, hBd => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hnz' : ∀ k < ls.length, ls.getD k [] ≠ [] → 1 ≤ ms.getD k 0 := by
        intro k hk hne
        exact hnz (k + 1) (by simp; omega) (by simpa using hne)
      have ih := list_sum_sq_nonempty_bound ls ms B hlen hnz' (fun x hx => hBd x (List.mem_cons_of_mem _ hx))
      have hlB : l.length ≤ B := hBd l List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      by_cases hle : l = []
      · subst hle; simp; exact le_trans ih (Nat.le_add_left _ _)
      · have hm1 : 1 ≤ m := hnz 0 (by simp) (by simpa using hle)
        have hsq : l.length * l.length ≤ B * B := Nat.mul_le_mul hlB hlB
        have hmB : B * B ≤ m * (B * B) := by simpa [one_mul] using Nat.mul_le_mul_right (B * B) hm1
        exact Nat.add_le_add (le_trans hsq hmB) ih

/-- Polynomial `q`-size bound (`O(size^3)` unconditionally, independent of redundant zero lines):
every `FourierPCRMLProof` has `π.qSize ≤ 4 * π.size ^ 3`. -/
theorem FourierPCRMLProof.qSize_le_size_cube {axioms : List (FourierMLPoly F n)}
    (π : FourierPCRMLProof F axioms) : π.qSize ≤ 4 * π.size ^ 3 := by
  have hsp := pcrLazyLinesAux_spec axioms [] π.steps [] rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by cases h)
  rcases hsp with ⟨hlen, _, hnz, hbd⟩
  dsimp only [FourierPCRMLProof.qSize, pcrQuadRepTerms]
  have hqlen : ((pcrLazyLinesAux axioms [] π.steps []).flatMap fun l =>
      l.flatMap fun (S₁, c₁) => l.map fun (S₂, c₂) => (symmDiff S₁ S₂, c₁ * c₂)).length =
      ((pcrLazyLinesAux axioms [] π.steps []).map fun l => l.length * l.length).sum := by
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [List.length_flatMap]
    have hconst : ∀ (xs : List (Finset (Fin n) × F)),
        (xs.map fun p => (l.map fun (S₂, c₂) => (symmDiff p.1 S₂, p.2 * c₂)).length).sum =
          xs.length * l.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ rest ihx =>
          rw [List.map_cons, List.sum_cons, List.length_cons, ihx, List.length_map]; ring
    exact hconst l
  rw [hqlen]
  let ms := (fourierMLPcLines axioms π.steps).map FourierMLPoly.msize
  have hmslen : (pcrLazyLinesAux axioms [] π.steps []).length = ms.length := by
    simpa [ms, fourierMLPcLines] using hlen
  have hnz' : ∀ k < (pcrLazyLinesAux axioms [] π.steps []).length,
      (pcrLazyLinesAux axioms [] π.steps []).getD k [] ≠ [] → 1 ≤ ms.getD k 0 := by
    intro k hk hne
    have hpk : (fourierMLPcLines axioms π.steps).getD k 0 ≠ 0 := by
      simpa [fourierMLPcLines] using hnz k hk hne
    have hk' : k < (fourierMLPcLines axioms π.steps).length := hlen ▸ hk
    let pk : FourierMLPoly F n := (fourierMLPcLines axioms π.steps).getD k 0
    have hsupp_ne : pk.supp.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hpk
      ext S
      by_contra hc
      have : S ∈ pk.supp := mem_supp_iff.mpr hc
      rw [h0] at this; cases this
    have hms_eq : ms.getD k 0 = pk.msize := by
      dsimp only [ms, pk]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
        Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
        Option.getD_some]
    rw [hms_eq]
    exact Finset.card_pos.mpr hsupp_ne
  have hB : 2 * ((fourierMLPcLines axioms π.steps).map msize).sum ≤ 2 * π.size := by
    dsimp only [FourierPCRMLProof.size]
    omega
  have hsq := list_sum_sq_nonempty_bound (pcrLazyLinesAux axioms [] π.steps []) ms
    (2 * π.size) hmslen hnz' (fun l hl => le_trans (hbd l hl) hB)
  have hsum_le : ms.sum ≤ π.size := by
    dsimp only [ms, FourierPCRMLProof.size]
    omega
  calc ((pcrLazyLinesAux axioms [] π.steps []).map fun l => l.length * l.length).sum
      ≤ ms.sum * ((2 * π.size) * (2 * π.size)) := hsq
    _ ≤ π.size * ((2 * π.size) * (2 * π.size)) := Nat.mul_le_mul_right _ hsum_le
    _ = 4 * π.size ^ 3 := by ring

/-- Every term in `pcrQuadRepTerms π` has monomial cardinality at most `π.qDeg`. -/
theorem card_le_qDeg_of_mem_pcrQuadRep {axioms : List (FourierMLPoly F n)}
    {π : FourierPCRMLProof F axioms} {sc : Finset (Fin n) × F}
    (hsc : sc ∈ pcrQuadRepTerms π) : sc.1.card ≤ π.qDeg := by
  have hfold : ∀ (xs : List (Finset (Fin n) × F)) (init : Nat) (x : Finset (Fin n) × F),
      x ∈ xs → x.1.card ≤ xs.foldl (fun acc t => max acc t.1.card) init := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
        intro init x hx
        rcases List.mem_cons.mp hx with rfl | hys
        · have hge : ∀ (zs : List (Finset (Fin n) × F)) (a : Nat),
              a ≤ zs.foldl (fun acc t => max acc t.1.card) a := by
            intro zs
            induction zs with
            | nil => intro a; exact le_rfl
            | cons z zs ihz => intro a; exact le_trans (le_max_left a z.1.card) (ihz _)
          exact le_trans (le_max_right init x.1.card) (hge ys (max init x.1.card))
        · exact ih (max init y.1.card) x hys
  exact hfold (pcrQuadRepTerms π) 0 sc hsc

/-- Every pair `(t₁, t₂)` inside any lazy line `l` of `π` yields `(symmDiff t₁.1 t₂.1).card ≤ π.qDeg`. -/
private theorem lazy_pair_symmDiff_le_qDeg {axioms : List (FourierMLPoly F n)}
    {π : FourierPCRMLProof F axioms} {l : List (Finset (Fin n) × F)}
    (hl : l ∈ pcrLazyLinesAux axioms [] π.steps [])
    {t₁ t₂ : Finset (Fin n) × F} (h₁ : t₁ ∈ l) (h₂ : t₂ ∈ l) :
    (symmDiff t₁.1 t₂.1).card ≤ π.qDeg := by
  exact card_le_qDeg_of_mem_pcrQuadRep (sc := (symmDiff t₁.1 t₂.1, t₁.2 * t₂.2))
    (List.mem_flatMap.mpr ⟨l, hl, List.mem_flatMap.mpr ⟨t₁, h₁, List.mem_map.mpr ⟨t₂, h₂, rfl⟩⟩⟩)

/-- Every nonzero monomial `U ∈ p.supp` of a sum `((l.map fun t => t.2 • mono t.1).sum)` appears
in `l` (`∃ c, (U, c) ∈ l`). -/
private theorem mem_supp_list_sum_exists {l : List (Finset (Fin n) × F)} {U : Finset (Fin n)}
    (hU : U ∈ ((l.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum).supp) :
    ∃ c : F, (U, c) ∈ l := by
  rw [mem_supp_iff] at hU
  induction l with
  | nil => simp at hU
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, add_coeff, smul_coeff, mono_coeff] at hU
      by_cases heq : U = t.1
      · refine ⟨t.2, ?_⟩
        subst heq; cases t; exact List.mem_cons_self
      · have h0 : t.2 * (if U = t.1 then (1 : F) else 0) = 0 := by simp [heq]
        rw [h0, zero_add] at hU
        obtain ⟨c, hc⟩ := ih hU
        exact ⟨c, List.mem_cons_of_mem _ hc⟩

-- Canonical head-monomial shift of `p : FourierMLPoly F n`: `0` if `p = 0`, else `mono S₁ * p`
-- where `S₁` is the head of `p.supp.toList`.
private noncomputable def shiftHead (p : FourierMLPoly F n) : FourierMLPoly F n :=
  match p.supp.toList with
  | [] => 0
  | S₁ :: _ => mono S₁ * p

private theorem shiftHead_one : shiftHead (1 : FourierMLPoly F n) = 1 := by
  dsimp only [shiftHead]
  have h1 : (1 : FourierMLPoly F n).supp = {∅} := by
    ext S; simp [mem_supp_iff]
  have hl : (1 : FourierMLPoly F n).supp.toList = [∅] := by
    rw [h1]; simp
  rw [hl]
  calc (mono (∅ : Finset (Fin n)) : FourierMLPoly F n) * 1
      = mono ∅ := mul_one _
    _ = 1 := by ext S; rfl

private theorem shiftHead_zero : shiftHead (0 : FourierMLPoly F n) = 0 := by
  dsimp only [shiftHead]
  have h0 : (0 : FourierMLPoly F n).supp = ∅ := by ext S; simp
  rw [h0]; simp

private theorem symmDiff_subset_left_eq {S₁ U S : Finset (Fin n)} (hU : U ⊆ S₁) :
    symmDiff U S = symmDiff (symmDiff S₁ S) (S₁ \ U) := by
  ext x
  by_cases hx1 : x ∈ S₁ <;> by_cases hxU : x ∈ U <;> by_cases hxS : x ∈ S <;>
    simp_all [mem_symmDiff]
  all_goals exact absurd (hU hxU) hx1

private noncomputable def appendMulVars (b c : Nat) : List (Fin n) → List (FourierMLPCStep F n)
  | [] => []
  | v :: rest => .mulVar b v :: appendMulVars c (c + 1) rest

private theorem appendMulVars_steps_spec (axioms : List (FourierMLPoly F n))
    (baseIdx : Nat) (acc : List (FourierMLPoly F n)) (vs : List (Fin n)) (q : FourierMLPoly F n)
    (hbq : baseIdx < acc.length) (hbase : acc.getD baseIdx 0 = q) :
    let recSteps := appendMulVars (F := F) baseIdx acc.length vs
    let outAcc := fourierMLPcLinesAux axioms acc recSteps
    (∀ r ∈ outAcc, r ∈ acc ∨ ∃ (ws : List (Fin n)), ws <+: vs ∧ r = (ws.map var).prod * q) ∧
    (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = (vs.map var).prod * q) := by
  have hgo : ∀ (vs : List (Fin n)) (b : Nat) (acc : List (FourierMLPoly F n)) (q : FourierMLPoly F n),
      b < acc.length →
      acc.getD b 0 = q →
      let outAcc := fourierMLPcLinesAux axioms acc (appendMulVars (F := F) b acc.length vs)
      (∀ r ∈ outAcc, r ∈ acc ∨ ∃ (ws : List (Fin n)), ws <+: vs ∧ r = (ws.map var).prod * q) ∧
      (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = (vs.map var).prod * q) := by
    intro vs
    induction vs with
    | nil =>
        intro b acc q hlt hbq'
        refine ⟨fun r hr => Or.inl hr, b, hlt, ?_⟩
        simpa [appendMulVars, fourierMLPcLinesAux] using hbq'
    | cons v rest ih =>
        intro b acc q hlt hbq'
        let pnext := fourierMLPcEvalStep axioms acc (.mulVar b v)
        have hpnext : pnext = var v * q := by
          dsimp only [pnext, fourierMLPcEvalStep]
          rw [hbq']
        let acc1 := acc ++ [pnext]
        have hlen1 : acc.length < acc1.length := by simp [acc1]
        have hlen1_eq : acc1.length = acc.length + 1 := by simp [acc1]
        have hget1 : acc1.getD acc.length 0 = var v * q := by simp [acc1, hpnext]
        have hrec := ih acc.length acc1 (var v * q) hlen1 hget1
        rcases hrec with ⟨hmem, ⟨resIdx, hresLt, hresVal⟩⟩
        change ∀ r ∈ fourierMLPcLinesAux axioms acc1 (appendMulVars acc.length acc1.length rest),
          r ∈ acc1 ∨ ∃ ws, ws <+: rest ∧ r = (ws.map var).prod * (var v * q) at hmem
        change resIdx < (fourierMLPcLinesAux axioms acc1 (appendMulVars acc.length acc1.length rest)).length at hresLt
        change (fourierMLPcLinesAux axioms acc1 (appendMulVars acc.length acc1.length rest)).getD resIdx 0 =
          (rest.map var).prod * (var v * q) at hresVal
        rw [hlen1_eq] at hmem hresLt hresVal
        refine ⟨fun r hr => ?_, resIdx, hresLt, ?_⟩
        · rcases hmem r hr with hr1 | ⟨ws, hws, rfl⟩
          · rcases List.mem_append.mp hr1 with ha | hs
            · exact Or.inl ha
            · rw [List.mem_singleton.mp hs, hpnext]
              exact Or.inr ⟨[v], by simp, by simp⟩
          · exact Or.inr ⟨v :: ws, List.cons_prefix_cons.mpr ⟨rfl, hws⟩, by
              calc (ws.map var).prod * (var v * q)
                  = ((ws.map var).prod * var v) * q := (mul_assoc _ _ _).symm
                _ = (var v * (ws.map var).prod) * q := by rw [mul_comm (ws.map var).prod (var v)]
                _ = ((v :: ws).map var).prod * q := by rw [List.map_cons, List.prod_cons]⟩
        · have hresVal' : (fourierMLPcLinesAux axioms (acc ++ [pnext])
              (appendMulVars acc.length (acc.length + 1) rest)).getD resIdx 0 =
              ((v :: rest).map var).prod * q := by
            rw [hresVal, List.map_cons, List.prod_cons]
            calc (rest.map var).prod * (var v * q)
                = ((rest.map var).prod * var v) * q := (mul_assoc _ _ _).symm
              _ = (var v * (rest.map var).prod) * q := by rw [mul_comm (rest.map var).prod (var v)]
          simpa [fourierMLPcLinesAux, appendMulVars] using hresVal'
  exact hgo vs baseIdx acc q hbq hbase

private theorem prod_map_var_of_nodup :
    ∀ (ws : List (Fin n)), ws.Nodup →
      (ws.map (var : Fin n → FourierMLPoly F n)).prod = mono ws.toFinset
  | [], _ => by simp; rfl
  | v :: ws, hnd => by
      have hnd' := List.nodup_cons.mp hnd
      have ih := prod_map_var_of_nodup ws hnd'.2
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      rw [ih]
      have hmem : v ∉ ws.toFinset := by simpa using hnd'.1
      have hsd : symmDiff {v} ws.toFinset = insert v ws.toFinset := by
        ext x
        by_cases hx : x = v <;> simp [mem_symmDiff, hx, hmem]
      rw [← hsd]
      exact mono_mul_mono {v} ws.toFinset

private theorem fourierMLPcLinesAux_append (axioms acc : List (FourierMLPoly F n))
    (s₁ s₂ : List (FourierMLPCStep F n)) :
    fourierMLPcLinesAux axioms acc (s₁ ++ s₂) =
      fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih => exact ih _

private theorem fourierMLPcLinesAux_length (axioms acc : List (FourierMLPoly F n))
    (s : List (FourierMLPCStep F n)) :
    (fourierMLPcLinesAux axioms acc s).length = acc.length + s.length := by
  induction s generalizing acc with
  | nil => simp [fourierMLPcLinesAux]
  | cons s rest ih =>
      dsimp only [fourierMLPcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem fourierMLPcLinesAux_getD_lt (axioms acc : List (FourierMLPoly F n))
    (s : List (FourierMLPCStep F n)) (k : Nat) (hk : k < acc.length) :
    (fourierMLPcLinesAux axioms acc s).getD k 0 = acc.getD k 0 := by
  induction s generalizing acc with
  | nil => rfl
  | cons a rest ih =>
      dsimp only [fourierMLPcLinesAux]
      have hk' : k < (acc ++ [fourierMLPcEvalStep axioms acc a]).length := by simp; omega
      rw [ih _ hk', List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
        ← List.getD_eq_getElem?_getD]

private theorem fourierMLPcLinesAux_length_ge (axioms acc : List (FourierMLPoly F n))
    (s : List (FourierMLPCStep F n)) :
    acc.length ≤ (fourierMLPcLinesAux axioms acc s).length := by
  rw [fourierMLPcLinesAux_length]; omega

private theorem list_getLast?_getElem' {α : Type} (xs : List α) (hne : xs ≠ []) (v : α)
    (hl : xs.getLast? = some v) :
    xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = v := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
      cases rest with
      | nil => simpa using hl
      | cons y ys => simpa using ih (List.cons_ne_nil _ _) (by simpa using hl)

private theorem pcrLazyLinesAux_getD_step (axioms : List (FourierMLPoly F n))
    (s : FourierMLPCStep F n) (ss₀ : List (FourierMLPCStep F n))
    (pa : List (FourierMLPoly F n)) (la : List (List (Finset (Fin n) × F)))
    (hla : la.length = pa.length) :
    (pcrLazyLinesAux axioms pa (s :: ss₀) la).getD pa.length [] =
      if fourierMLPcEvalStep axioms pa s = 0 then [] else
        match s with
        | .axiomStep _ => (fourierMLPcEvalStep axioms pa s).supp.toList.map
            fun S => (S, (fourierMLPcEvalStep axioms pa s).coeff S)
        | .mulVar _ _ => (fourierMLPcEvalStep axioms pa s).supp.toList.map
            fun S => (S, (fourierMLPcEvalStep axioms pa s).coeff S)
        | .lincomb α' i₁ β' i₂ =>
            let l₁ := pa.getD i₁ 0
            let l₂ := pa.getD i₂ 0
            (if α' = 0 then [] else l₁.supp.toList.map fun S => (S, α' * l₁.coeff S)) ++
            (if β' = 0 then [] else l₂.supp.toList.map fun S => (S, β' * l₂.coeff S)) := by
  dsimp only [pcrLazyLinesAux]
  have hget_lt : ∀ (pa' : List (FourierMLPoly F n)) (ss' : List (FourierMLPCStep F n))
      (la' : List (List (Finset (Fin n) × F))) (k : Nat),
      la'.length = pa'.length → k < la'.length →
      (pcrLazyLinesAux axioms pa' ss' la').getD k [] = la'.getD k [] := by
    intro pa' ss' la' k hla' hk'
    induction ss' generalizing pa' la' with
    | nil => rfl
    | cons _ _ ihr =>
        dsimp only [pcrLazyLinesAux]
        rw [ihr _ _ (by simp [hla']) (by simp; omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_left hk', ← List.getD_eq_getElem?_getD]
  rw [hget_lt _ _ _ pa.length (by simp [hla]) (by rw [← hla]; simp)]
  rw [List.getD_eq_getElem?_getD, ← hla, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem pcrLazyLinesAux_getD_append (axioms : List (FourierMLPoly F n))
    (pf rt : List (FourierMLPCStep F n)) (pa : List (FourierMLPoly F n))
    (la : List (List (Finset (Fin n) × F))) (hla : la.length = pa.length) :
    (pcrLazyLinesAux axioms pa (pf ++ rt) la).getD (pa.length + pf.length) [] =
      (pcrLazyLinesAux axioms (fourierMLPcLinesAux axioms pa pf) rt
        (pcrLazyLinesAux axioms pa pf la)).getD (pa.length + pf.length) [] := by
  induction pf generalizing pa la with
  | nil => simp [fourierMLPcLinesAux, pcrLazyLinesAux]
  | cons a as iha =>
      dsimp only [List.cons_append, fourierMLPcLinesAux, pcrLazyLinesAux]
      have hlen_eq : (pa ++ [fourierMLPcEvalStep axioms pa a]).length + as.length =
          pa.length + (a :: as).length := by simp; omega
      rw [← hlen_eq]
      exact iha _ _ (by simp [hla])

private theorem appendMulVars_deg_ok (axioms : List (FourierMLPoly F n))
    (b : Nat) (acc : List (FourierMLPoly F n)) (diff : Finset (Fin n))
    (q : FourierMLPoly F n) (hbq : b < acc.length) (hbase : acc.getD b 0 = q)
    {D d : Nat} (hacc : ∀ r ∈ acc, r.deg ≤ D) (hqdeg : q.deg ≤ d)
    (hdiff : diff.card ≤ d) (h2d : 2 * d ≤ D) :
    let recSteps := appendMulVars (F := F) b acc.length diff.toList
    let outAcc := fourierMLPcLinesAux axioms acc recSteps
    (∀ r ∈ outAcc, r.deg ≤ D) ∧
    (∃ resIdx < outAcc.length, outAcc.getD resIdx 0 = mono diff * q) := by
  have hmul := appendMulVars_steps_spec axioms b acc diff.toList q hbq hbase
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases hmul.1 r hr with ha | ⟨ws, hws, rfl⟩
    · exact hacc r ha
    · have hsub : ws.toFinset ⊆ diff := fun x hx =>
        Finset.mem_toList.mp (hws.subset (List.mem_toFinset.mp hx))
      have hnd : ws.Nodup := diff.nodup_toList.sublist hws.sublist
      rw [prod_map_var_of_nodup ws hnd]
      refine le_trans (deg_mono_mul_le _ _) ?_
      have hcw : ws.toFinset.card ≤ d := le_trans (Finset.card_le_card hsub) hdiff
      omega
  · obtain ⟨resIdx, hlt, hval⟩ := hmul.2
    refine ⟨resIdx, hlt, ?_⟩
    rwa [prod_map_var_of_nodup diff.toList diff.nodup_toList, toList_toFinset_eq] at hval

/-- **Sokolov Lemma 3.6 (`pcr_qDeg_le_implies_deg_le_two_mul`):**
Over every field `F`, if a `FourierPCRMLProof F axioms` refutation of degree-`≤ d₀` axioms has
lazy quadratic degree `π.qDeg ≤ d`, then multiplying each derived line `p_k` by its leading
monomial produces a valid `FourierPCRMLProof F axioms` of degree at most
`max (2 * d) (min (2 * d₀) (d + d₀))` (in particular, `≤ 2 * d` whenever `d₀ ≤ d`). -/
theorem pcr_qDeg_le_implies_deg_le_two_mul {axioms : List (FourierMLPoly F n)} {d₀ d : Nat}
    (hax : ∀ f ∈ axioms, f.deg ≤ d₀) (π : FourierPCRMLProof F axioms) (hq : π.qDeg ≤ d) :
    ∃ π' : FourierPCRMLProof F axioms,
      π'.deg ≤ max (2 * d) (min (2 * d₀) (d + d₀)) ∧ (d₀ ≤ d → π'.deg ≤ 2 * d) := by
  let D := max (2 * d) (min (2 * d₀) (d + d₀))
  let allLines := fourierMLPcLines axioms π.steps
  let lazyLines := pcrLazyLinesAux axioms [] π.steps []
  have hlz := pcrLazyLinesAux_spec axioms [] π.steps [] rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by cases h)
  rcases hlz with ⟨hlen_lz, hsum_lz, _, _⟩
  have hD_2d : 2 * d ≤ D := le_max_left _ _
  have hshift_deg : ∀ k < allLines.length, (shiftHead (allLines.getD k 0)).deg ≤ d := by
    intro k hk
    let p := allLines.getD k 0
    dsimp only [shiftHead]
    cases hpl : p.supp.toList with
    | nil => simp
    | cons S₁ _ =>
        have hS₁ : S₁ ∈ p.supp := Finset.mem_toList.mp (by rw [hpl]; exact List.mem_cons_self)
        have hklz : k < lazyLines.length := by
          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
        let lk := lazyLines.getD k []
        have hlk_mem : lk ∈ lazyLines := by
          dsimp only [lk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklz, Option.getD_some]
          exact List.getElem_mem hklz
        have hlk_sum : (lk.map fun t => (t.2 • mono t.1 : FourierMLPoly F n)).sum = p :=
          hsum_lz k hklz
        have hS₁' : S₁ ∈ p.supp := hS₁
        obtain ⟨c₁, hc₁⟩ := mem_supp_list_sum_exists (hlk_sum ▸ hS₁')
        apply Finset.sup_le
        intro U hU
        rw [supp_mono_mul] at hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
        have hT' : T ∈ p.supp := hT
        obtain ⟨c₂, hc₂⟩ := mem_supp_list_sum_exists (hlk_sum ▸ hT')
        exact le_trans (lazy_pair_symmDiff_le_qDeg hlk_mem hc₁ hc₂) hq
  -- Induct along suffixes `ss` of `π.steps = pref ++ ss`.
  have hsim : ∀ (ss : List (FourierMLPCStep F n)) (pacc acc : List (FourierMLPoly F n))
      (posMap : List Nat),
      (∃ pref, π.steps = pref ++ ss ∧ pacc = fourierMLPcLines axioms pref) →
      posMap.length = pacc.length →
      (∀ k < pacc.length, posMap.getD k 0 < acc.length ∧
        acc.getD (posMap.getD k 0) 0 = shiftHead (pacc.getD k 0)) →
      (∀ r ∈ acc, r.deg ≤ D) →
      ∃ outSteps : List (FourierMLPCStep F n),
        let accOut := fourierMLPcLinesAux axioms acc outSteps
        (∀ r ∈ accOut, r.deg ≤ D) ∧
        (∃ outPos : List Nat, outPos.length = (fourierMLPcLinesAux axioms pacc ss).length ∧
          ∀ k < (fourierMLPcLinesAux axioms pacc ss).length,
            outPos.getD k 0 < accOut.length ∧
            accOut.getD (outPos.getD k 0) 0 =
              shiftHead ((fourierMLPcLinesAux axioms pacc ss).getD k 0)) := by
    intro ss
    induction ss with
    | nil =>
        intro pacc acc posMap _ hlen hpos hacc
        exact ⟨[], hacc, posMap, hlen, hpos⟩
    | cons s rest ih =>
        intro pacc acc posMap ⟨pref, hpref, hpacc_eq⟩ hlen hpos hacc
        let pnew := fourierMLPcEvalStep axioms pacc s
        let pacc' := pacc ++ [pnew]
        have hpacc'_eq : pacc' = fourierMLPcLines axioms (pref ++ [s]) := by
          dsimp only [pacc', pnew]
          rw [fourierMLPcLines, fourierMLPcLinesAux_append, fourierMLPcLinesAux,
            ← fourierMLPcLines, ← hpacc_eq]
          rfl
        have hpref' : π.steps = (pref ++ [s]) ++ rest := by simpa [List.append_assoc] using hpref
        have hk_lt : pacc.length < allLines.length := by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, fourierMLPcLinesAux_append, ← fourierMLPcLines, ← hpacc_eq,
            fourierMLPcLinesAux_length, List.length_cons]
          omega
        have hpnew_eq_all : pnew = allLines.getD pacc.length 0 := by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, fourierMLPcLinesAux_append, ← fourierMLPcLines, ← hpacc_eq]
          dsimp only [fourierMLPcLinesAux]
          rw [fourierMLPcLinesAux_getD_lt _ _ _ _ (by simp)]
          simp [pnew]
        have hp_prev_eq : ∀ j < pacc.length, pacc.getD j 0 = allLines.getD j 0 := fun j hj => by
          dsimp only [allLines, fourierMLPcLines]
          rw [hpref, fourierMLPcLinesAux_append, ← fourierMLPcLines, ← hpacc_eq]
          exact (fourierMLPcLinesAux_getD_lt axioms pacc (s :: rest) j hj).symm
        have hdeg_sh_new : (shiftHead pnew).deg ≤ d := by
          rw [hpnew_eq_all]; exact hshift_deg pacc.length hk_lt
        have hk_lz : pacc.length < lazyLines.length := by
          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
        have hlk_sum : (lazyLines.getD pacc.length [] |>.map fun t =>
            (t.2 • mono t.1 : FourierMLPoly F n)).sum = pnew := by
          rw [hpnew_eq_all]; exact hsum_lz pacc.length hk_lz
        have hmem_lz : lazyLines.getD pacc.length [] ∈ lazyLines := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lz, Option.getD_some]
          exact List.getElem_mem hk_lz
        have hstep_chunk : ∃ chunk : List (FourierMLPCStep F n),
            let acc1 := fourierMLPcLinesAux axioms acc chunk
            (∀ r ∈ acc1, r.deg ≤ D) ∧
            ∃ newPos < acc1.length, acc1.getD newPos 0 = shiftHead pnew := by
          by_cases hp0 : pnew = 0
          · refine ⟨[.lincomb 0 0 0 0], fun r hr => ?_, acc.length, by simp [fourierMLPcLinesAux],
                by simp [fourierMLPcLinesAux, fourierMLPcEvalStep, hp0, shiftHead_zero]⟩
            rcases List.mem_append.mp hr with ha | hs
            · exact hacc r ha
            · rw [List.mem_singleton.mp hs]; simp [fourierMLPcEvalStep]
          · cases hst : s with
            | axiomStep j =>
                have hj : j < axioms.length := by
                  by_contra hjge; apply hp0
                  have hge := Nat.le_of_not_lt hjge
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none hge, Option.getD_none]
                have hpnew_deg : pnew.deg ≤ d₀ := by
                  apply hax
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
                let accA := acc ++ [pnew]
                have hpnew_step : fourierMLPcEvalStep axioms acc (.axiomStep j) = pnew := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                have haccA_deg : ∀ r ∈ accA, r.deg ≤ D := fun r hr => by
                  rcases List.mem_append.mp hr with ha | hs
                  · exact hacc r ha
                  · rw [List.mem_singleton.mp hs]; dsimp only [D]; omega
                cases hpl : pnew.supp.toList with
                | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl) hp0
                | cons S₁ _ =>
                    have hS₁ : S₁ ∈ pnew.supp := Finset.mem_toList.mp (by rw [hpl]; exact List.mem_cons_self)
                    have hmulSpec := appendMulVars_steps_spec axioms acc.length accA S₁.toList pnew
                      (by simp [accA]) (by simp [accA])
                    let mulSteps := appendMulVars (F := F) acc.length accA.length S₁.toList
                    have hstep1 : fourierMLPcLinesAux axioms acc (.axiomStep j :: mulSteps) =
                        fourierMLPcLinesAux axioms accA mulSteps := by
                      dsimp only [fourierMLPcLinesAux]; rw [hpnew_step]
                    refine ⟨.axiomStep j :: mulSteps, ?_, ?_⟩
                    · rw [hstep1]
                      intro r hr
                      rcases hmulSpec.1 r hr with ha | ⟨ws, hws, rfl⟩
                      · exact haccA_deg r ha
                      · have hsub : ws.toFinset ⊆ S₁ := fun x hx =>
                          Finset.mem_toList.mp (hws.subset (List.mem_toFinset.mp hx))
                        have hnd : ws.Nodup := S₁.nodup_toList.sublist hws.sublist
                        rw [prod_map_var_of_nodup ws hnd]
                        apply Finset.sup_le; intro V hV
                        rw [supp_mono_mul] at hV
                        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hV
                        have hb1 : (symmDiff ws.toFinset T).card ≤ 2 * d₀ := by
                          have h1 : ws.toFinset.card ≤ d₀ :=
                            le_trans (Finset.card_le_card hsub) (le_trans (Finset.le_sup hS₁) hpnew_deg)
                          have h2 : T.card ≤ d₀ := le_trans (Finset.le_sup hT) hpnew_deg
                          exact le_trans (symmDiff_card_le _ _) (by omega)
                        have hb2 : (symmDiff ws.toFinset T).card ≤ d + d₀ := by
                          rw [symmDiff_subset_left_eq hsub]
                          obtain ⟨c1, hc1⟩ := mem_supp_list_sum_exists (hlk_sum ▸ hS₁)
                          obtain ⟨c2, hc2⟩ := mem_supp_list_sum_exists (hlk_sum ▸ hT)
                          have hS₁T : (symmDiff S₁ T).card ≤ d :=
                            le_trans (lazy_pair_symmDiff_le_qDeg hmem_lz hc1 hc2) hq
                          have hdiff : (S₁ \ ws.toFinset).card ≤ d₀ :=
                            le_trans (Finset.card_le_card Finset.sdiff_subset)
                              (le_trans (Finset.le_sup hS₁) hpnew_deg)
                          exact le_trans (symmDiff_card_le _ _) (by omega)
                        dsimp only [D]; omega
                    · rw [hstep1]
                      obtain ⟨resIdx, hresLt, hresVal⟩ := hmulSpec.2
                      refine ⟨resIdx, hresLt, ?_⟩
                      rw [hresVal, prod_map_var_of_nodup S₁.toList S₁.nodup_toList, toList_toFinset_eq]
                      dsimp only [shiftHead]; rw [hpl]
            | mulVar idx v =>
                have hidx : idx < pacc.length := by
                  by_contra hge; apply hp0
                  have h0 : pacc.getD idx 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                      Option.getD_none]
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, h0, mul_zero]
                have hpidx_nz : pacc.getD idx 0 ≠ 0 := fun h0 => hp0 <| by
                  dsimp only [pnew]; rw [hst, fourierMLPcEvalStep, h0, mul_zero]
                have hp_eq : pnew = var v * pacc.getD idx 0 := by simp [pnew, hst, fourierMLPcEvalStep]
                cases hpl_new : pnew.supp.toList with
                | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_new) hp0
                | cons S₁ _ =>
                    have hS₁ : S₁ ∈ pnew.supp := Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                    rw [hp_eq, var, supp_mono_mul] at hS₁
                    obtain ⟨T, hT, hTS₁⟩ := Finset.mem_image.mp hS₁
                    cases hpl_idx : (pacc.getD idx 0).supp.toList with
                    | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_idx) hpidx_nz
                    | cons S_idx _ =>
                        have hSidx : S_idx ∈ (pacc.getD idx 0).supp :=
                          Finset.mem_toList.mp (by rw [hpl_idx]; exact List.mem_cons_self)
                        have hidx_lz : idx < lazyLines.length := by
                          dsimp only [allLines, lazyLines, fourierMLPcLines] at *; omega
                        have hlk_idx : (lazyLines.getD idx [] |>.map fun t =>
                            (t.2 • mono t.1 : FourierMLPoly F n)).sum = pacc.getD idx 0 := by
                          rw [hp_prev_eq idx hidx]; exact hsum_lz idx hidx_lz
                        have hmem_idx : lazyLines.getD idx [] ∈ lazyLines := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lz, Option.getD_some]
                          exact List.getElem_mem hidx_lz
                        obtain ⟨c1, hc1⟩ := mem_supp_list_sum_exists (hlk_idx ▸ hT)
                        obtain ⟨c2, hc2⟩ := mem_supp_list_sum_exists (hlk_idx ▸ hSidx)
                        have hcard_td : (symmDiff T S_idx).card ≤ d :=
                          le_trans (lazy_pair_symmDiff_le_qDeg hmem_idx hc1 hc2) hq
                        have hdeg_sh_idx : (shiftHead (pacc.getD idx 0)).deg ≤ d := by
                          rw [hp_prev_eq idx hidx]; exact hshift_deg idx (lt_trans hidx hk_lt)
                        have hpos_idx := hpos idx hidx
                        have hok := appendMulVars_deg_ok axioms (posMap.getD idx 0) acc (symmDiff T S_idx)
                          (shiftHead (pacc.getD idx 0)) hpos_idx.1 hpos_idx.2 hacc hdeg_sh_idx
                          hcard_td hD_2d
                        obtain ⟨resIdx, hresLt, hresVal⟩ := hok.2
                        refine ⟨_, hok.1, resIdx, hresLt, ?_⟩
                        rw [hresVal]
                        have hsh_idx : shiftHead (pacc.getD idx 0) = mono S_idx * pacc.getD idx 0 := by
                          dsimp only [shiftHead]; rw [hpl_idx]
                        have hsh_new : shiftHead pnew = mono S₁ * pnew := by
                          dsimp only [shiftHead]; rw [hpl_new]
                        rw [hsh_idx, hsh_new, ← hTS₁, hp_eq, var]
                        calc mono (symmDiff T S_idx) * (mono S_idx * pacc.getD idx 0)
                            = (mono T * mono S_idx) * (mono S_idx * pacc.getD idx 0) := by rw [mono_mul_mono]
                          _ = mono T * ((mono S_idx * mono S_idx) * pacc.getD idx 0) := by ring
                          _ = mono T * pacc.getD idx 0 := by rw [mono_mul_self, one_mul]
                          _ = (mono T * (mono {v} * mono {v})) * pacc.getD idx 0 := by
                                rw [mono_mul_self, mul_one]
                          _ = mono (symmDiff {v} T) * (mono {v} * pacc.getD idx 0) := by
                                rw [← mono_mul_mono]; ring
            | lincomb α idx₁ β idx₂ =>
                have hget_none : ∀ idx, ¬idx < pacc.length → pacc.getD idx 0 = 0 := fun idx hge => by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
                    Option.getD_none]
                have hpnew_eq : pnew = α • pacc.getD idx₁ 0 + β • pacc.getD idx₂ 0 := by
                  simp [pnew, hst, fourierMLPcEvalStep]
                have hOneSide : ∀ (c : F) (idx : Nat),
                    c ≠ 0 → idx < pacc.length → pacc.getD idx 0 ≠ 0 → pnew = c • pacc.getD idx 0 →
                    ∃ chunk : List (FourierMLPCStep F n),
                      let acc1 := fourierMLPcLinesAux axioms acc chunk
                      (∀ r ∈ acc1, r.deg ≤ D) ∧
                      ∃ newPos < acc1.length, acc1.getD newPos 0 = shiftHead pnew := by
                  intro c idx hc hidx hpnz hpeq
                  cases hpl_new : pnew.supp.toList with
                  | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_new) hp0
                  | cons S₁ _ =>
                      have hS₁ : S₁ ∈ pnew.supp := Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                      cases hpl_idx : (pacc.getD idx 0).supp.toList with
                      | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_idx) hpnz
                      | cons S_idx _ =>
                          have hSidx : S_idx ∈ (pacc.getD idx 0).supp :=
                            Finset.mem_toList.mp (by rw [hpl_idx]; exact List.mem_cons_self)
                          have hSidx_new : S_idx ∈ pnew.supp := by
                            rw [hpeq, mem_supp_iff, smul_coeff]; exact mul_ne_zero hc (mem_supp_iff.mp hSidx)
                          obtain ⟨c1, hc1⟩ := mem_supp_list_sum_exists (hlk_sum ▸ hS₁)
                          obtain ⟨c2, hc2⟩ := mem_supp_list_sum_exists (hlk_sum ▸ hSidx_new)
                          have hcard_sd := le_trans (lazy_pair_symmDiff_le_qDeg hmem_lz hc1 hc2) hq
                          have hdeg_idx : (shiftHead (pacc.getD idx 0)).deg ≤ d := by
                            rw [hp_prev_eq idx hidx]; exact hshift_deg idx (lt_trans hidx hk_lt)
                          have hpos_idx := hpos idx hidx
                          let mulS := appendMulVars (F := F) (posMap.getD idx 0) acc.length (symmDiff S₁ S_idx).toList
                          let accM := fourierMLPcLinesAux axioms acc mulS
                          have hok := appendMulVars_deg_ok axioms (posMap.getD idx 0) acc (symmDiff S₁ S_idx)
                            (shiftHead (pacc.getD idx 0)) hpos_idx.1 hpos_idx.2 hacc hdeg_idx hcard_sd hD_2d
                          obtain ⟨resIdx, hresLt, hresVal⟩ := hok.2
                          have hscaled_val : accM.getD resIdx 0 = mono S₁ * pacc.getD idx 0 := by
                            change (fourierMLPcLinesAux axioms acc mulS).getD resIdx 0 = _
                            have hsh_idx : shiftHead (pacc.getD idx 0) = mono S_idx * pacc.getD idx 0 := by
                              dsimp only [shiftHead]; rw [hpl_idx]
                            rw [hresVal, hsh_idx, ← mul_assoc, mono_mul_mono, symmDiff_cancel_right']
                          have hsh_eq : c • (mono S₁ * pacc.getD idx 0) = shiftHead pnew := by
                            dsimp only [shiftHead]; rw [hpl_new]; dsimp only
                            rw [hpeq, Algebra.mul_smul_comm]
                          have hstepM : fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] =
                              accM ++ [shiftHead pnew] := by
                            simp only [fourierMLPcLinesAux, fourierMLPcEvalStep,
                              zero_smul, add_zero, hscaled_val, hsh_eq]
                          refine ⟨mulS ++ [.lincomb c resIdx 0 0], fun r hr => ?_, accM.length, ?_, ?_⟩
                          · rw [fourierMLPcLinesAux_append] at hr
                            change r ∈ fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0] at hr
                            rw [hstepM] at hr
                            rcases List.mem_append.mp hr with ha | hs
                            · exact hok.1 r ha
                            · rw [List.mem_singleton.mp hs]; omega
                          · rw [fourierMLPcLinesAux_append]
                            change accM.length < (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0]).length
                            rw [hstepM]; simp
                          · rw [fourierMLPcLinesAux_append]
                            change (fourierMLPcLinesAux axioms accM [.lincomb c resIdx 0 0]).getD accM.length 0 = _
                            rw [hstepM]; simp
                have hzl : α = 0 ∨ pacc.getD idx₁ 0 = 0 → α • pacc.getD idx₁ 0 = 0 := by
                  rintro (rfl | h); · simp
                  · rw [h, smul_zero]
                have hzr : β = 0 ∨ pacc.getD idx₂ 0 = 0 → β • pacc.getD idx₂ 0 = 0 := by
                  rintro (rfl | h); · simp
                  · rw [h, smul_zero]
                by_cases ha0 : α = 0 ∨ pacc.getD idx₁ 0 = 0
                · have hpeq : pnew = β • pacc.getD idx₂ 0 := by rw [hpnew_eq, hzl ha0, zero_add]
                  have hidx₂ : idx₂ < pacc.length := by
                    by_contra hge; exact hp0 (by rw [hpeq, hget_none idx₂ hge, smul_zero])
                  have hpb_nz : pacc.getD idx₂ 0 ≠ 0 := fun h0 => hp0 (by rw [hpeq, h0, smul_zero])
                  have hb_nz : β ≠ 0 := fun h0 => hp0 (by rw [hpeq, h0, zero_smul])
                  exact hOneSide β idx₂ hb_nz hidx₂ hpb_nz hpeq
                · by_cases hb0 : β = 0 ∨ pacc.getD idx₂ 0 = 0
                  · push Not at ha0
                    have hpeq : pnew = α • pacc.getD idx₁ 0 := by rw [hpnew_eq, hzr hb0, add_zero]
                    have hidx₁ : idx₁ < pacc.length := by_contra fun hge => ha0.2 (hget_none idx₁ hge)
                    exact hOneSide α idx₁ ha0.1 hidx₁ ha0.2 hpeq
                  · push Not at ha0 hb0
                    obtain ⟨⟨hanz, hpanz⟩, ⟨hbnz, hpbnz⟩⟩ := And.intro ha0 hb0
                    have hidx₁ : idx₁ < pacc.length := by_contra fun hge => hpanz (hget_none idx₁ hge)
                    have hidx₂ : idx₂ < pacc.length := by_contra fun hge => hpbnz (hget_none idx₂ hge)
                    cases hpl_a : (pacc.getD idx₁ 0).supp.toList with
                    | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_a) hpanz
                    | cons S_a _ =>
                    cases hpl_b : (pacc.getD idx₂ 0).supp.toList with
                    | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_b) hpbnz
                    | cons S_b _ =>
                    cases hpl_new : pnew.supp.toList with
                    | nil => exact absurd (supp_toList_eq_nil_eq_zero hpl_new) hp0
                    | cons S₁ _ =>
                    have hSa : S_a ∈ (pacc.getD idx₁ 0).supp :=
                      Finset.mem_toList.mp (by rw [hpl_a]; exact List.mem_cons_self)
                    have hSb : S_b ∈ (pacc.getD idx₂ 0).supp :=
                      Finset.mem_toList.mp (by rw [hpl_b]; exact List.mem_cons_self)
                    have hS₁ : S₁ ∈ pnew.supp :=
                      Finset.mem_toList.mp (by rw [hpl_new]; exact List.mem_cons_self)
                    have hlk_eq : lazyLines.getD pacc.length [] =
                        ((pacc.getD idx₁ 0).supp.toList.map fun S => (S, α * (pacc.getD idx₁ 0).coeff S)) ++
                        ((pacc.getD idx₂ 0).supp.toList.map fun S => (S, β * (pacc.getD idx₂ 0).coeff S)) := by
                      have h1 := pcrLazyLinesAux_getD_append axioms pref (s :: rest) [] [] rfl
                      simp only [List.length_nil, Nat.zero_add] at h1
                      have hpacc_eq' : fourierMLPcLinesAux axioms [] pref = pacc := hpacc_eq.symm
                      have hlen_pf : (pcrLazyLinesAux axioms [] pref []).length = pacc.length := by
                        rw [hpacc_eq]
                        exact (pcrLazyLinesAux_spec axioms [] pref [] rfl
                          (fun _ h => by simp at h) (fun _ h => by simp at h)
                          (fun _ h => by cases h)).1
                      have hpref_len : pref.length = pacc.length := by
                        rw [hpacc_eq, fourierMLPcLines, fourierMLPcLinesAux_length]; simp
                      dsimp only [lazyLines]
                      rw [hpref, ← hpref_len, h1, hpacc_eq', hpref_len,
                        pcrLazyLinesAux_getD_step axioms s rest pacc _ hlen_pf]
                      split_ifs
                      · exact absurd ‹_› hp0
                      · rw [hst]; dsimp only
                        split_ifs <;> first | exact absurd ‹_› hanz | exact absurd ‹_› hbnz | rfl
                    have hSa_lk : (S_a, α * (pacc.getD idx₁ 0).coeff S_a) ∈ lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨S_a, Finset.mem_toList.mpr hSa, rfl⟩)
                    have hSb_lk : (S_b, β * (pacc.getD idx₂ 0).coeff S_b) ∈ lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]
                      exact List.mem_append_right _ (List.mem_map.mpr ⟨S_b, Finset.mem_toList.mpr hSb, rfl⟩)
                    have hS₁_supp_ab : S₁ ∈ (pacc.getD idx₁ 0).supp ∨ S₁ ∈ (pacc.getD idx₂ 0).supp := by
                      rw [mem_supp_iff, hpnew_eq, add_coeff, smul_coeff, smul_coeff] at hS₁
                      by_contra hneither; push Not at hneither
                      have hc10 : (pacc.getD idx₁ 0).coeff S₁ = 0 := by
                        by_contra hnz; exact hneither.1 (mem_supp_iff.mpr hnz)
                      have hc20 : (pacc.getD idx₂ 0).coeff S₁ = 0 := by
                        by_contra hnz; exact hneither.2 (mem_supp_iff.mpr hnz)
                      rw [hc10, hc20, mul_zero, mul_zero, add_zero] at hS₁; exact hS₁ rfl
                    have hS₁_lk : ∃ c₁ : F, (S₁, c₁) ∈ lazyLines.getD pacc.length [] := by
                      rw [hlk_eq]
                      rcases hS₁_supp_ab with h1 | h2
                      · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨S₁, Finset.mem_toList.mpr h1, rfl⟩)⟩
                      · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨S₁, Finset.mem_toList.mpr h2, rfl⟩)⟩
                    obtain ⟨c₁, hS₁_mem⟩ := hS₁_lk
                    have hsd_ab : (symmDiff S_a S_b).card ≤ d :=
                      le_trans (lazy_pair_symmDiff_le_qDeg hmem_lz hSa_lk hSb_lk) hq
                    have hsd_1a : (symmDiff S₁ S_a).card ≤ d :=
                      le_trans (lazy_pair_symmDiff_le_qDeg hmem_lz hS₁_mem hSa_lk) hq
                    have hdeg_b : (shiftHead (pacc.getD idx₂ 0)).deg ≤ d := by
                      rw [hp_prev_eq idx₂ hidx₂]; exact hshift_deg idx₂ (lt_trans hidx₂ hk_lt)
                    have hpos_a := hpos idx₁ hidx₁
                    have hpos_b := hpos idx₂ hidx₂
                    let s1 := appendMulVars (F := F) (posMap.getD idx₂ 0) acc.length (symmDiff S_a S_b).toList
                    let acc1 := fourierMLPcLinesAux axioms acc s1
                    have hok1 := appendMulVars_deg_ok axioms (posMap.getD idx₂ 0) acc (symmDiff S_a S_b)
                      (shiftHead (pacc.getD idx₂ 0)) hpos_b.1 hpos_b.2 hacc hdeg_b hsd_ab hD_2d
                    obtain ⟨idx_r, hidx_r_lt, hidx_r_val⟩ := hok1.2
                    have hr_val : acc1.getD idx_r 0 =
                        mono (symmDiff S_a S_b) * shiftHead (pacc.getD idx₂ 0) := hidx_r_val
                    let pos_a := posMap.getD idx₁ 0
                    have hpos_a_lt1 : pos_a < acc1.length :=
                      lt_of_lt_of_le hpos_a.1 (fourierMLPcLinesAux_length_ge axioms acc s1)
                    have hpos_a_val1 : acc1.getD pos_a 0 = shiftHead (pacc.getD idx₁ 0) := by
                      rw [fourierMLPcLinesAux_getD_lt axioms acc s1 pos_a hpos_a.1]; exact hpos_a.2
                    let qPoly := α • shiftHead (pacc.getD idx₁ 0) +
                      β • (mono (symmDiff S_a S_b) * shiftHead (pacc.getD idx₂ 0))
                    have hqPoly_eq : qPoly = mono S_a * pnew := by
                      have hsh_a : shiftHead (pacc.getD idx₁ 0) = mono S_a * pacc.getD idx₁ 0 := by
                        dsimp only [shiftHead]; rw [hpl_a]
                      have hsh_b : shiftHead (pacc.getD idx₂ 0) = mono S_b * pacc.getD idx₂ 0 := by
                        dsimp only [shiftHead]; rw [hpl_b]
                      dsimp only [qPoly]
                      rw [hsh_a, hsh_b, hpnew_eq, ← mono_mul_mono, mul_assoc (mono S_a) (mono S_b),
                        ← mul_assoc (mono S_b) (mono S_b), mono_mul_self, one_mul]
                      simp only [mul_add, Algebra.mul_smul_comm]
                    have hqPoly_deg : qPoly.deg ≤ d := by
                      rw [hqPoly_eq]
                      apply Finset.sup_le; intro U hU
                      rw [supp_mono_mul] at hU
                      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
                      have hT_ab : T ∈ (pacc.getD idx₁ 0).supp ∨ T ∈ (pacc.getD idx₂ 0).supp := by
                        rw [mem_supp_iff, hpnew_eq, add_coeff, smul_coeff, smul_coeff] at hT
                        by_contra hnt; push Not at hnt
                        have hc10 : (pacc.getD idx₁ 0).coeff T = 0 := by
                          by_contra hnz; exact hnt.1 (mem_supp_iff.mpr hnz)
                        have hc20 : (pacc.getD idx₂ 0).coeff T = 0 := by
                          by_contra hnz; exact hnt.2 (mem_supp_iff.mpr hnz)
                        rw [hc10, hc20, mul_zero, mul_zero, add_zero] at hT; exact hT rfl
                      have hT_lk : ∃ cT : F, (T, cT) ∈ lazyLines.getD pacc.length [] := by
                        rw [hlk_eq]
                        rcases hT_ab with h1 | h2
                        · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨T, Finset.mem_toList.mpr h1, rfl⟩)⟩
                        · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨T, Finset.mem_toList.mpr h2, rfl⟩)⟩
                      obtain ⟨cT, hT_mem⟩ := hT_lk
                      exact le_trans (lazy_pair_symmDiff_le_qDeg hmem_lz hSa_lk hT_mem) hq
                    let s2 : FourierMLPCStep F n := .lincomb α pos_a β idx_r
                    let acc2 := acc1 ++ [qPoly]
                    have hacc2_eq : fourierMLPcLinesAux axioms acc1 [s2] = acc2 := by
                      dsimp only [acc2, s2, fourierMLPcLinesAux, fourierMLPcEvalStep]
                      rw [hpos_a_val1, hr_val]
                    have hacc2_deg : ∀ r ∈ acc2, r.deg ≤ D := fun r hr => by
                      rcases List.mem_append.mp hr with ha | hs
                      · exact hok1.1 r ha
                      · rw [List.mem_singleton.mp hs]; omega
                    let idx_q := acc1.length
                    let s3 := appendMulVars (F := F) idx_q acc2.length (symmDiff S₁ S_a).toList
                    have hok3 := appendMulVars_deg_ok axioms idx_q acc2 (symmDiff S₁ S_a) qPoly
                      (by simp [acc2, idx_q]) (by simp [acc2, idx_q]) hacc2_deg hqPoly_deg hsd_1a hD_2d
                    refine ⟨s1 ++ [s2] ++ s3, ?_, ?_⟩
                    · rw [fourierMLPcLinesAux_append, fourierMLPcLinesAux_append]
                      change ∀ r ∈ fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc1 [s2]) s3, r.deg ≤ D
                      rw [hacc2_eq]; exact hok3.1
                    · obtain ⟨resIdx, hresLt, hresVal⟩ := hok3.2
                      rw [fourierMLPcLinesAux_append, fourierMLPcLinesAux_append]
                      change ∃ newPos < (fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc1 [s2]) s3).length,
                        (fourierMLPcLinesAux axioms (fourierMLPcLinesAux axioms acc1 [s2]) s3).getD newPos 0 =
                          shiftHead pnew
                      rw [hacc2_eq]
                      refine ⟨resIdx, hresLt, ?_⟩
                      rw [hresVal, hqPoly_eq, ← mono_mul_mono, mul_assoc (mono S₁),
                        ← mul_assoc (mono S_a) (mono S_a), mono_mul_self, one_mul]
                      dsimp only [shiftHead]; rw [hpl_new]
        obtain ⟨chunk, hchunk_deg, newPos, hnewPos_lt, hnewPos_val⟩ := hstep_chunk
        let acc1 := fourierMLPcLinesAux axioms acc chunk
        let posMap' := posMap ++ [newPos]
        have hlen' : posMap'.length = pacc'.length := by simp [posMap', pacc', hlen]
        have hpos' : ∀ k < pacc'.length, posMap'.getD k 0 < acc1.length ∧
            acc1.getD (posMap'.getD k 0) 0 = shiftHead (pacc'.getD k 0) := by
          intro k hk
          dsimp only [posMap', pacc']
          rw [List.length_append, List.length_singleton] at hk
          simp only [List.getD_eq_getElem?_getD]
          by_cases hk0 : k < pacc.length
          · rw [List.getElem?_append_left (hlen ▸ hk0), List.getElem?_append_left hk0]
            have hp0' := hpos k hk0
            simp only [List.getD_eq_getElem?_getD] at hp0'
            refine ⟨lt_of_lt_of_le hp0'.1 (fourierMLPcLinesAux_length_ge axioms acc chunk), ?_⟩
            have hg := fourierMLPcLinesAux_getD_lt axioms acc chunk (posMap[k]?.getD 0) hp0'.1
            simp only [List.getD_eq_getElem?_getD] at hg
            rw [hg, hp0'.2]
          · have heq : k = pacc.length := by omega
            subst heq
            rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact ⟨hnewPos_lt, hnewPos_val⟩
        obtain ⟨restOut, hrest_deg, outPos, houtPos_len, houtPos_val⟩ :=
          ih pacc' acc1 posMap' ⟨pref ++ [s], hpref', hpacc'_eq⟩ hlen' hpos' hchunk_deg
        refine ⟨chunk ++ restOut, ?_, outPos, ?_, ?_⟩
        · rwa [fourierMLPcLinesAux_append]
        · simpa [pacc', fourierMLPcLinesAux] using houtPos_len
        · rw [fourierMLPcLinesAux_append]
          simpa [pacc', fourierMLPcLinesAux] using houtPos_val
  obtain ⟨outSteps, hout_deg, outPos, houtPos_len, houtPos_val⟩ :=
    hsim π.steps [] [] [] ⟨[], rfl, rfl⟩ rfl (fun _ h => by simp at h) (fun _ h => by cases h)
  have hall_ne : allLines ≠ [] := fun h0 => by
    have hl := π.last_one; dsimp only [allLines] at h0; rw [h0] at hl; simp at hl
  have hlast_idx : allLines.length - 1 < allLines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hall_ne) Nat.zero_lt_one
  have hlast_one : allLines.getD (allLines.length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx, Option.getD_some]
    exact list_getLast?_getElem' allLines hall_ne 1 π.last_one
  have hfinPos := houtPos_val (allLines.length - 1) (by simpa [allLines, fourierMLPcLines] using hlast_idx)
  let accOut := fourierMLPcLines axioms outSteps
  have hfin_val : accOut.getD (outPos.getD (allLines.length - 1) 0) 0 = 1 := by
    have h2 := hfinPos.2
    dsimp only [allLines, fourierMLPcLines] at hlast_one h2 ⊢
    rw [hlast_one, shiftHead_one] at h2
    exact h2
  let finalSteps := outSteps ++ [.lincomb 1 (outPos.getD (allLines.length - 1) 0) 0 0]
  let π' : FourierPCRMLProof F axioms :=
    { steps := finalSteps
      last_one := by
        dsimp only [fourierMLPcLines, finalSteps]
        rw [fourierMLPcLinesAux_append]
        dsimp only [fourierMLPcLinesAux]
        rw [List.getLast?_concat]
        simp only [fourierMLPcEvalStep, one_smul, zero_smul, add_zero]
        exact congrArg some (by simpa [accOut, fourierMLPcLines] using hfin_val) }
  have hdeg' : π'.deg ≤ D := by
    dsimp only [FourierPCRMLProof.deg, π', finalSteps, fourierMLPcLines]
    rw [foldl_max_le_iff', fourierMLPcLinesAux_append, fourierMLPcLinesAux]
    intro r hr
    rcases List.mem_append.mp hr with ha | hs
    · exact hout_deg r ha
    · rw [List.mem_singleton.mp hs]
      have h1 : fourierMLPcEvalStep axioms (fourierMLPcLinesAux axioms [] outSteps)
          (.lincomb 1 (outPos.getD (allLines.length - 1) 0) 0 0) = 1 := by
        simp only [fourierMLPcEvalStep, one_smul, zero_smul, add_zero]
        simpa [accOut, fourierMLPcLines] using hfin_val
      rw [h1, deg_one]
      exact Nat.zero_le D
  refine ⟨π', hdeg', fun hd => ?_⟩
  have hD_eq : D = 2 * d := by dsimp only [D]; omega
  rwa [← hD_eq]

/-- Explicit tiny `{±1}` `FourierPCRMLProof` over any field `[Field F]` with `(2 : F) ≠ 0`
on `[Y_0 - Y_1, Y_0 + Y_1]`: witnesses Lemma 3.6 and finite-field verification over `ZMod 3`
and `ZMod 5`. -/
noncomputable def twoVarXorCancelProof (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    FourierPCRMLProof F ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly F 2)) where
  steps := [.axiomStep 0, .axiomStep 1, .lincomb 1 0 1 1, .mulVar 2 0, .lincomb (2⁻¹) 3 0 0]
  last_one := by
    have hlines : fourierMLPcLines
        ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly F 2))
        [ .axiomStep 0, .axiomStep 1, .lincomb 1 0 1 1, .mulVar 2 0, .lincomb (2⁻¹) 3 0 0 ] =
        [ var 0 - var 1, var 0 + var 1
        , (1 : F) • (var 0 - var 1) + (1 : F) • (var 0 + var 1)
        , var 0 * ((1 : F) • (var 0 - var 1) + (1 : F) • (var 0 + var 1))
        , (2⁻¹ : F) • (var 0 * ((1 : F) • (var 0 - var 1) + (1 : F) • (var 0 + var 1))) +
            (0 : F) • (var 0 - var 1) ] := by
      simp [fourierMLPcLines, fourierMLPcLinesAux, fourierMLPcEvalStep]
    rw [hlines, List.getLast?_cons, List.getLast?_cons, List.getLast?_cons, List.getLast?_cons,
      List.getLast?_singleton]
    congr 1
    calc (2⁻¹ : F) • (var 0 * ((1 : F) • (var 0 - var 1) + (1 : F) • (var 0 + var 1))) +
          (0 : F) • (var 0 - var 1)
        = (2⁻¹ : F) • (var 0 * ((2 : F) • var 0)) := by
            rw [zero_smul, add_zero, one_smul, one_smul]
            congr 1; congr 1; rw [sub_add_add_cancel, two_smul]
      _ = (2⁻¹ * 2 : F) • (1 : FourierMLPoly F 2) := by
            rw [Algebra.mul_smul_comm, ← sq, var_sq, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ h2, one_smul]

private theorem twoVarXorCancelProof_lemma36 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ π : FourierPCRMLProof F ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly F 2)),
      π.qDeg ≤ 2 ∧
      ∃ π' : FourierPCRMLProof F ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly F 2)),
        π'.deg ≤ 4 := by
  let π := twoVarXorCancelProof F h2
  have hdeg0 : ∀ f ∈ ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly F 2)), f.deg ≤ 1 := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact le_trans (deg_add_le _ _) (max_le (deg_var_le _) (le_trans (deg_neg _).le (deg_var_le _)))
    · rw [List.mem_singleton.mp hf1]
      exact le_trans (deg_add_le _ _) (max_le (deg_var_le _) (deg_var_le _))
  have hq : π.qDeg ≤ 2 := by
    dsimp only [FourierPCRMLProof.qDeg]
    suffices h : ∀ (xs : List (Finset (Fin 2) × F)) (init : Nat),
        init ≤ 2 → xs.foldl (fun acc t => max acc t.1.card) init ≤ 2 from h _ 0 (Nat.zero_le 2)
    intro xs
    induction xs with
    | nil => intro init hi; exact hi
    | cons t rest ih =>
        intro init hi
        exact ih (max init t.1.card) (max_le hi (le_trans (Finset.card_le_univ t.1) (by simp)))
  obtain ⟨π', hπ', _⟩ := pcr_qDeg_le_implies_deg_le_two_mul hdeg0 π hq
  exact ⟨π, hq, π', le_trans hπ' (by decide)⟩

/-- Concrete finite-field Lemma 3.6 check over `ZMod 3` (`char = 3 ≠ 2`). -/
theorem zmod3_fourierPCR_lemma36_verified :
    ∃ π : FourierPCRMLProof (ZMod 3) ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly (ZMod 3) 2)),
      π.qDeg ≤ 2 ∧
      ∃ π' : FourierPCRMLProof (ZMod 3) ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly (ZMod 3) 2)),
        π'.deg ≤ 4 :=
  twoVarXorCancelProof_lemma36 (ZMod 3) (by decide)

/-- Concrete finite-field Lemma 3.6 check over `ZMod 5` (`char = 5 ≠ 2`). -/
theorem zmod5_fourierPCR_lemma36_verified :
    ∃ π : FourierPCRMLProof (ZMod 5) ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly (ZMod 5) 2)),
      π.qDeg ≤ 2 ∧
      ∃ π' : FourierPCRMLProof (ZMod 5) ([var 0 - var 1, var 0 + var 1] : List (FourierMLPoly (ZMod 5) 2)),
        π'.deg ≤ 4 := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact twoVarXorCancelProof_lemma36 (ZMod 5) (by simpa using h2)

end FourierPCRMLOps

/-! ## Section 4: Forward Basis Switching (`Lemma 3.7`) -/

section BasisSwitchAndBerkholz

open FourierMLPoly
open PNP.AlgebraicProofCore (polySize polyDeg litPoly clausePoly boolAssign
  PCProof PCStep pcEvalStep pcLinesAux pcLines pcLinesAux_append pcLinesAux_length_eq
  pcLinesAux_length_ge pcLinesAux_getD_lt PCRProof pcrAxioms pcrToPcHom pcrUnvar pcrPol
  pcrVar pcrClausePoly twinBoolAx polyDeg_pcrToPcHom_le pcrToPcHom_pcrClausePoly
  pcrToPcHom_twinBoolAx polySize_mul_le polySize_add_le polySize_sum_le polySize_smul_le
  polySize_C_le polySize_X_le polySize_neg)
open PNP.PCXORSubstitutionCore (boolToFourierHom boolToFourierHom_boolAx
  polyDeg_boolToFourierHom_le boolToFourierHom_clausePoly)
open PNP.BerkholzPCSoSSASeparationCore (RealSoSSqTerm RealSoSRefutation)

/-- Monomial size of a `{0, 1}` `RealSoSRefutation` proof. -/
noncomputable def realSoSSize {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)}
    (π : RealSoSRefutation axioms) : Nat :=
  (π.axTerms.map fun t => polySize t.2).sum +
  (π.sqTerms.map fun t => polySize t.poly).sum +
  (π.boolTerms.map fun t => polySize t.2).sum + 1

private theorem realSoS_deg_le_iff' {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)}
    (π : RealSoSRefutation axioms) (B : Nat) :
    π.deg ≤ B ↔
      (∀ t ∈ π.sqTerms, 2 * polyDeg t.poly ≤ B) ∧
      (∀ t ∈ π.axTerms, polyDeg t.2 + polyDeg (axioms.getD t.1 0) ≤ B) ∧
      (∀ t ∈ π.boolTerms, polyDeg t.2 + 2 ≤ B) := by
  dsimp only [RealSoSRefutation.deg]
  rw [Nat.max_le, Nat.max_le, foldl_max_le_iff', foldl_max_le_iff', foldl_max_le_iff']

private theorem msize_one_eq' {R : Type} [CommRing R] [Nontrivial R] {n : Nat} :
    (1 : FourierMLPoly R n).msize = 1 := by
  have hs : (1 : FourierMLPoly R n).supp = {∅} := by
    ext S; simp [mem_supp_iff, one_coeff]
  simp [msize, hs]

private theorem mvPoly_deg_X_mul_eq' {F : Type} [Field F] {n : Nat} (k : Fin n)
    (q : MvPolynomial (Fin n) F) (hq : q ≠ 0) :
    polyDeg (MvPolynomial.X k * q) = 1 + polyDeg q := by
  apply le_antisymm
  · exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (Nat.add_le_add_right (PNP.AlgebraicProofCore.polyDeg_X_le k) _)
  · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_mem_eq_sup q.support
      (MvPolynomial.support_nonempty.mpr hq) (fun s => s.sum fun _ e => e)
    let m' : Fin n →₀ Nat := Finsupp.single k 1 + m
    have hm'_mem : m' ∈ (MvPolynomial.X k * q).support := by
      rw [MvPolynomial.mem_support_iff, ← pow_one (MvPolynomial.X k), MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial_mul]
      simpa [m'] using MvPolynomial.mem_support_iff.mp hm_mem
    have hle := Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm'_mem
    have hsum : m'.sum (fun _ e => e) = 1 + m.sum (fun _ e => e) := by
      dsimp only [m']; rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    change polyDeg q = m.sum (fun _ e => e) at hm_max
    change m'.sum (fun _ e => e) ≤ polyDeg (MvPolynomial.X k * q) at hle; omega

/-- Any algebra map sending every generator to a polynomial of `polySize ≤ 2` blows up
`polySize p` by at most `2 ^ polyDeg p`. -/
theorem polySize_aeval_le_of_size_two {R : Type} [CommRing R] {m n : Nat}
    (φ : Fin m → MvPolynomial (Fin n) R) (hφ : ∀ i, polySize (φ i) ≤ 2)
    (p : MvPolynomial (Fin m) R) :
    polySize (MvPolynomial.aeval φ p) ≤ polySize p * 2 ^ polyDeg p := by
  have h1 : polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
    rw [← MvPolynomial.C_1]; exact polySize_C_le 1
  have hpow : ∀ (i : Fin m) (k : Nat), polySize (φ i ^ k) ≤ 2 ^ k := fun i k => by
    induction k with
    | zero => simpa only [pow_zero, Nat.pow_zero] using h1
    | succ k ih => rw [pow_succ, Nat.pow_succ]; exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul ih (hφ i))
  have hmono : ∀ (μ : Fin m →₀ Nat) (r : R),
      polySize (MvPolynomial.aeval φ (MvPolynomial.monomial μ r)) ≤ 2 ^ (μ.sum fun _ e => e) := fun μ r => by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      Finsupp.prod, map_prod]
    refine le_trans (polySize_mul_le _ _) (le_trans (Nat.mul_le_mul_right _ (polySize_C_le r)) ?_)
    rw [one_mul, Finsupp.sum]; clear * - hpow h1
    induction μ.support using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty, Nat.pow_zero] using h1
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.pow_add, map_pow, MvPolynomial.aeval_X]
        exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul (hpow i (μ i)) ih)
  nth_rw 1 [MvPolynomial.as_sum p, map_sum]
  refine le_trans (polySize_sum_le p.support _) ?_
  calc ∑ μ ∈ p.support, polySize (MvPolynomial.aeval φ (MvPolynomial.monomial μ (p.coeff μ)))
      ≤ ∑ μ ∈ p.support, 2 ^ (μ.sum fun _ e => e) := Finset.sum_le_sum fun μ _ => hmono μ (p.coeff μ)
    _ ≤ ∑ _μ ∈ p.support, 2 ^ polyDeg p := Finset.sum_le_sum fun μ hμ =>
          Nat.pow_le_pow_right (by decide) (Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ e => e) hμ)
    _ = polySize p * 2 ^ polyDeg p := by simp [polySize]

/-- `{0, 1} → {±1}` quotient algebra morphism `MvPolynomial (Fin n) F →ₐ[F] FourierMLPoly F n`. -/
noncomputable def boolToFourierML (F : Type) [Field F] (n : Nat) :
    MvPolynomial (Fin n) F →ₐ[F] FourierMLPoly F n :=
  (mvToFourierML F n).comp (boolToFourierHom F n)

private theorem polySize_boolToFourierHom_le {F : Type} [Field F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    polySize (boolToFourierHom F n p) ≤ polySize p * 2 ^ polyDeg p := by
  refine polySize_aeval_le_of_size_two _ (fun i => ?_) p
  have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by rw [← MvPolynomial.C_1]; exact polySize_C_le 1
  rw [sub_eq_add_neg]
  exact le_trans (polySize_smul_le _ _)
    (le_trans (polySize_add_le _ _) (by rw [polySize_neg]; exact Nat.add_le_add h1 (polySize_X_le i)))

/-- `boolToFourierML` maps `{0, 1}` clauses directly to `{±1}` `mlClause F c` when `2 ≠ 0`. -/
theorem mlClause_eq_boolToFourierML {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (c : Clause n) :
    mlClause F c = boolToFourierML F n (clausePoly F c) := by
  rw [boolToFourierML, AlgHom.comp_apply, boolToFourierHom_clausePoly h2, mlClause]

private theorem algHom_to_fourier_sos_switch {n : Nat}
    (φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] FourierMLPoly ℝ n)
    (hbool0 : ∀ i : Fin n, φ (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0)
    (hdeg_φ : ∀ p, (φ p).deg ≤ polyDeg p)
    (hms_φ : ∀ p, (φ p).msize ≤ polySize p * 2 ^ polyDeg p)
    {axioms : List (MvPolynomial (Fin n) ℝ)} (π : RealSoSRefutation axioms) :
    ∃ π' : FourierSoSProof ℝ (axioms.map φ) [],
      π'.deg ≤ π.deg ∧ π'.redDeg ≤ π.deg ∧ π'.size ≤ realSoSSize π * 2 ^ π.deg := by
  have hmap_sum : ((π.axTerms.map fun t => (t.1, φ t.2)).map fun t => t.2 * (axioms.map φ).getD t.1 0).sum =
      φ (π.axTerms.map fun t => t.2 * axioms.getD t.1 0).sum := by
    suffices hgo : ∀ ts : List (Nat × MvPolynomial (Fin n) ℝ), (∀ t ∈ ts, t.1 < axioms.length) →
        ((ts.map fun t => (t.1, φ t.2)).map fun t => t.2 * (axioms.map φ).getD t.1 0).sum =
          φ (ts.map fun t => t.2 * axioms.getD t.1 0).sum from hgo π.axTerms π.axValid
    intro ts hts; induction ts with
    | nil => simp
    | cons t rest ih =>
        have hlt := hts t List.mem_cons_self
        have hget : (axioms.map φ).getD t.1 0 = φ (axioms.getD t.1 0) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        simp only [List.map_cons, List.sum_cons, map_add, map_mul, hget]
        rw [ih fun u hu => hts u (List.mem_cons_of_mem _ hu)]
  have hsq_sum : ((π.sqTerms.map fun t => (⟨t.coeff, t.coeff_nonneg, none, φ t.poly⟩ : FourierSoSSqTerm ℝ n)).map
        fun t => t.coeff • (t.poly ^ 2 * match t.ineqIdx with
          | none => (1 : FourierMLPoly ℝ n) | some v => ([] : List (FourierMLPoly ℝ n)).getD v 0)).sum =
      φ (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2)).sum := by
    induction π.sqTerms with
    | nil => simp | cons t rest ih => simp only [List.map_cons, List.sum_cons, mul_one, map_add, map_smul, map_pow, ih]
  have hbool_z : φ (π.boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = 0 := by
    induction π.boolTerms with
    | nil => simp
    | cons t rest ih => simp only [List.map_cons, List.sum_cons, map_add, map_mul, hbool0, mul_zero, zero_add, ih]
  let π' : FourierSoSProof ℝ (axioms.map φ) [] :=
    { eqTerms := π.axTerms.map fun t => (t.1, φ t.2)
      eqValid := fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; rw [List.length_map]; exact π.axValid u hu
      sqTerms := π.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, none, φ t.poly⟩
      sqValid := fun t ht _ hv => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; cases hv
      sum_eq_neg_one := by
        rw [hmap_sum, hsq_sum, add_comm (φ _), ← map_add]
        have hsum := congrArg φ π.sum_eq_neg_one
        rw [map_add, hbool_z, add_zero, map_neg, map_one] at hsum; exact hsum }
  have hdeg := (realSoS_deg_le_iff' π π.deg).mp le_rfl
  refine ⟨π', ?_, ?_, ?_⟩
  · rw [π'.deg_le_iff]; refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; have hlt := π.axValid u hu
      have hget : (axioms.map φ).getD u.1 0 = φ (axioms.getD u.1 0) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      rw [hget]; exact le_trans (Nat.add_le_add (hdeg_φ u.2) (hdeg_φ (axioms.getD u.1 0))) (hdeg.2.1 u hu)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; simp only [ineqAt, deg_one, add_zero]
      exact le_trans (Nat.mul_le_mul_left 2 (hdeg_φ u.poly)) (hdeg.1 u hu)
  · rw [π'.redDeg_le_iff]; refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact le_trans (hdeg_φ u.2) (le_trans (Nat.le_add_right _ _) (hdeg.2.1 u hu))
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact le_trans (Nat.mul_le_mul_left 2 (hdeg_φ u.poly)) (hdeg.1 u hu)
  · dsimp only [FourierSoSProof.size, realSoSSize, π']
    have hsum_ms : ∀ {α : Type} (xs : List α) (f : α → MvPolynomial (Fin n) ℝ),
        (∀ x ∈ xs, polyDeg (f x) ≤ π.deg) →
        (xs.map fun x => (φ (f x)).msize).sum ≤ (xs.map fun x => polySize (f x)).sum * 2 ^ π.deg := by
      intro α xs f hx; induction xs with
      | nil => simp
      | cons u rest ih =>
          have h1 := ih fun t ht => hx t (List.mem_cons_of_mem _ ht)
          have h2 := le_trans (hms_φ (f u)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
            (hx u List.mem_cons_self)))
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]; omega
    have h1 := hsum_ms π.axTerms Prod.snd fun u hu => le_trans (Nat.le_add_right _ _) (hdeg.2.1 u hu)
    have h2 := hsum_ms π.sqTerms RealSoSSqTerm.poly fun u hu => by have := hdeg.1 u hu; omega
    have hpow : 1 ≤ 2 ^ π.deg := Nat.one_le_two_pow; simp only [List.map_map, Function.comp_def]
    calc (π.axTerms.map fun t => (φ t.2).msize).sum + (π.sqTerms.map fun t => (φ t.poly).msize).sum + 1
        ≤ (π.axTerms.map fun t => polySize t.2).sum * 2 ^ π.deg +
            (π.sqTerms.map fun t => polySize t.poly).sum * 2 ^ π.deg + 2 ^ π.deg := by omega
      _ ≤ _ := by simp only [Nat.add_mul, one_mul]; omega

/-- `{0, 1} → {±1}` `SoS` basis switch (**Sokolov Lemma 3.7**): translates `RealSoSRefutation axioms`
into `FourierSoSProof ℝ (axioms.map (boolToFourierML ℝ n)) []` with degree `≤ π.deg` and size
`≤ realSoSSize π * 2 ^ π.deg`. -/
theorem bool_to_fourier_sos_switch {n : Nat} {axioms : List (MvPolynomial (Fin n) ℝ)}
    (π : RealSoSRefutation axioms) :
    ∃ π' : FourierSoSProof ℝ (axioms.map (boolToFourierML ℝ n)) [],
      π'.deg ≤ π.deg ∧ π'.redDeg ≤ π.deg ∧ π'.size ≤ realSoSSize π * 2 ^ π.deg :=
  algHom_to_fourier_sos_switch (boolToFourierML ℝ n)
    (fun i => by dsimp only [boolToFourierML, AlgHom.comp_apply]
                 rw [boolToFourierHom_boolAx two_ne_zero, map_smul, mvToFourierML_fourierBool, smul_zero])
    (fun p => le_trans (deg_mvToFourierML_le _) (polyDeg_boolToFourierHom_le ℝ p))
    (fun p => le_trans (msize_mvToFourierML_le _) (polySize_boolToFourierHom_le p)) π

/-- CNF specialization of `bool_to_fourier_sos_switch` (`mlClause ℝ`). -/
theorem bool_to_fourier_sos_cnf_switch {n : Nat} {cnf : CNF n}
    (π : RealSoSRefutation (cnf.map (clausePoly ℝ))) :
    ∃ π' : FourierSoSProof ℝ (cnf.map (mlClause ℝ)) [],
      π'.deg ≤ π.deg ∧ π'.redDeg ≤ π.deg ∧ π'.size ≤ realSoSSize π * 2 ^ π.deg := by
  have hmap : (cnf.map (clausePoly ℝ)).map (boolToFourierML ℝ n) = cnf.map (mlClause ℝ) := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => (mlClause_eq_boolToFourierML two_ne_zero c).symm
  rw [← hmap]; exact bool_to_fourier_sos_switch π

/-- `{0, 1} → {±1}` `PCR` basis switch (**Sokolov Lemma 3.7**): translates `PCRProof F cnf` over
any field with `2 ≠ 0` into `FourierPCRMLProof F (cnf.map (mlClause F))` of degree `≤ π.deg` and
size `≤ 3 * π.size * 2 ^ π.deg`. -/
theorem pcr_to_fourierPCRML_switch {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} {cnf : CNF n}
    (π : PCRProof F cnf) :
    ∃ π' : FourierPCRMLProof F (cnf.map (mlClause F)),
      π'.deg ≤ π.deg ∧ π'.size ≤ 3 * π.size * 2 ^ π.deg := by
  let fAx := cnf.map (mlClause F)
  let φ : MvPolynomial (Fin (2 * n)) F →ₐ[F] FourierMLPoly F n :=
    (mvToFourierML F n).comp ((boolToFourierHom F n).comp (pcrToPcHom F n))
  have hφ_mv_eq : ((boolToFourierHom F n).comp (pcrToPcHom F n)) =
      MvPolynomial.aeval (fun idx : Fin (2 * n) =>
        if pcrPol idx then (2⁻¹ : F) • (1 - MvPolynomial.X (pcrUnvar idx))
        else (2⁻¹ : F) • (1 + MvPolynomial.X (pcrUnvar idx))) := by
    apply MvPolynomial.algHom_ext; intro idx
    dsimp only [AlgHom.comp_apply, pcrToPcHom, MvPolynomial.aeval_X]
    by_cases hp : pcrPol idx
    · simp [hp, boolToFourierHom]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, map_sub, map_one, boolToFourierHom, MvPolynomial.aeval_X]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      have h2inv : (MvPolynomial.C (2⁻¹ : F) * 2 : MvPolynomial (Fin n) F) = 1 := by
        rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
      calc 1 - MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X (pcrUnvar idx))
          = (MvPolynomial.C (2⁻¹ : F) * 2) - MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X (pcrUnvar idx)) := by
              rw [h2inv]
        _ = MvPolynomial.C (2⁻¹ : F) * (1 + MvPolynomial.X (pcrUnvar idx)) := by ring
  have hφ_msize : ∀ p : MvPolynomial (Fin (2 * n)) F, (φ p).msize ≤ polySize p * 2 ^ polyDeg p := fun p => by
    dsimp only [φ, AlgHom.comp_apply]; refine le_trans (msize_mvToFourierML_le _) ?_
    rw [← AlgHom.comp_apply, hφ_mv_eq]; refine polySize_aeval_le_of_size_two _ (fun idx => ?_) p
    have h1 : polySize (1 : MvPolynomial (Fin n) F) ≤ 1 := by rw [← MvPolynomial.C_1]; exact polySize_C_le 1
    split_ifs
    · rw [sub_eq_add_neg]; exact le_trans (polySize_smul_le _ _)
        (le_trans (polySize_add_le _ _) (by rw [polySize_neg]; exact Nat.add_le_add h1 (polySize_X_le _)))
    · exact le_trans (polySize_smul_le _ _) (le_trans (polySize_add_le _ _) (Nat.add_le_add h1 (polySize_X_le _)))
  have hφ_deg : ∀ p : MvPolynomial (Fin (2 * n)) F, (φ p).deg ≤ polyDeg p := fun p =>
    le_trans (deg_mvToFourierML_le _) (le_trans (polyDeg_boolToFourierHom_le F _) (polyDeg_pcrToPcHom_le F p))
  have hφ_var : ∀ idx : Fin (2 * n), φ (MvPolynomial.X idx) =
      if pcrPol idx then (2⁻¹ : F) • (1 - var (pcrUnvar idx))
      else (2⁻¹ : F) • (1 + var (pcrUnvar idx)) := fun idx => by
    dsimp only [φ]; rw [AlgHom.comp_apply, hφ_mv_eq, MvPolynomial.aeval_X]
    by_cases hp : pcrPol idx <;> simp [hp, mvToFourierML]
  let D := π.deg
  have hstep_sim : ∀ (ss : List (PCStep F (2 * n))) (pacc : List (MvPolynomial (Fin (2 * n)) F))
      (facc : List (FourierMLPoly F n)) (imap : List Nat),
      imap.length = pacc.length →
      (∀ i < pacc.length, imap.getD i 0 < facc.length ∧ facc.getD (imap.getD i 0) 0 = φ (pacc.getD i 0)) →
      (∀ p ∈ pcLinesAux (pcrAxioms F cnf) pacc ss, polyDeg p ≤ D) →
      (∀ q ∈ facc, q.deg ≤ D) → (facc.map msize).sum ≤ 2 * (pacc.map polySize).sum * 2 ^ D →
      ∃ out : List (FourierMLPCStep F n) × List Nat,
        let fOut := fourierMLPcLinesAux fAx facc out.1
        out.2.length = (pcLinesAux (pcrAxioms F cnf) pacc ss).length ∧
        (∀ i < (pcLinesAux (pcrAxioms F cnf) pacc ss).length, out.2.getD i 0 < fOut.length ∧
          fOut.getD (out.2.getD i 0) 0 = φ ((pcLinesAux (pcrAxioms F cnf) pacc ss).getD i 0)) ∧
        (∀ q ∈ fOut, q.deg ≤ D) ∧
        (fOut.map msize).sum ≤ 2 * ((pcLinesAux (pcrAxioms F cnf) pacc ss).map polySize).sum * 2 ^ D := by
    intro ss; induction ss with
    | nil => intro pacc facc imap hl hinv _ hfd hfs; exact ⟨([], imap), hl, hinv, hfd, hfs⟩
    | cons s rest ih =>
        intro pacc facc imap hl hinv hpd hfd hfs
        let p_new := pcEvalStep (pcrAxioms F cnf) pacc s
        let pacc' := pacc ++ [p_new]
        have hp_deg : polyDeg p_new ≤ D := hpd p_new
          (PNP.AlgebraicProofCore.pcLinesAux_prefix_mem (pcrAxioms F cnf) pacc' rest p_new (by simp [pacc']))
        have hp_msize : (φ p_new).msize ≤ polySize p_new * 2 ^ D :=
          le_trans (hφ_msize p_new) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp_deg))
        have hzero_chunk : φ p_new = 0 → ∃ (chunk : List (FourierMLPCStep F n)) (newIdx : Nat),
            let facc' := fourierMLPcLinesAux fAx facc chunk
            newIdx < facc'.length ∧ facc'.getD newIdx 0 = φ p_new ∧ (∀ q ∈ facc', q.deg ≤ D) ∧
            (facc'.map msize).sum ≤ (facc.map msize).sum + 2 * (polySize p_new * 2 ^ D) := fun hz =>
          ⟨[.lincomb 0 0 0 0], facc.length, by simp [fourierMLPcLinesAux],
            by simp [fourierMLPcLinesAux, fourierMLPcEvalStep, hz], fun q hq => by
              rcases List.mem_append.mp hq with h0 | hs; exact hfd q h0
              rw [List.mem_singleton.mp hs]; simp [fourierMLPcEvalStep],
            by simp [fourierMLPcLinesAux, fourierMLPcEvalStep]⟩
        have hchunk : ∃ (chunk : List (FourierMLPCStep F n)) (newIdx : Nat),
            let facc' := fourierMLPcLinesAux fAx facc chunk
            newIdx < facc'.length ∧ facc'.getD newIdx 0 = φ p_new ∧ (∀ q ∈ facc', q.deg ≤ D) ∧
            (facc'.map msize).sum ≤ (facc.map msize).sum + 2 * (polySize p_new * 2 ^ D) := by
          cases s with
          | axiomStep j =>
              by_cases hj : j < cnf.length
              · have heq : fAx.getD j 0 = φ p_new := by
                  have hc : (pcrAxioms F cnf).getD j 0 = pcrClausePoly F cnf[j] := by
                    dsimp only [pcrAxioms]; have hj' : j < (cnf.map (pcrClausePoly F)).length := by simp [hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj',
                      List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]
                  have hf : fAx.getD j 0 = mlClause F cnf[j] := by
                    dsimp only [fAx]; have hj' : j < (cnf.map (mlClause F)).length := by simp [hj]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map]
                  dsimp only [p_new, pcEvalStep]; rw [hc, hf]
                  dsimp only [φ]; rw [AlgHom.comp_apply, AlgHom.comp_apply, pcrToPcHom_pcrClausePoly]
                  exact mlClause_eq_boolToFourierML h2 cnf[j]
                have hv : (fourierMLPcLinesAux fAx facc [.axiomStep j]).getD facc.length 0 = φ p_new := by
                  dsimp only [fourierMLPcLinesAux, fourierMLPcEvalStep]; rw [heq]; simp
                refine ⟨[.axiomStep j], facc.length, by simp [fourierMLPcLinesAux], hv, fun q hq => ?_, ?_⟩
                · rcases List.mem_append.mp hq with h0 | hs; exact hfd q h0
                  rw [List.mem_singleton.mp hs]; simp only [fourierMLPcEvalStep, heq]
                  exact le_trans (hφ_deg p_new) hp_deg
                · simp only [fourierMLPcLinesAux, fourierMLPcEvalStep, List.map_append, List.sum_append,
                    List.map_singleton, List.sum_singleton, heq]; omega
              · apply hzero_chunk; dsimp only [p_new, pcEvalStep, pcrAxioms]
                by_cases hj' : j < (cnf.map (pcrClausePoly F) ++ (List.finRange n).map (twinBoolAx F)).length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
                    List.getElem_append_right (by simp; omega)]
                  simp only [List.length_map, List.getElem_map, List.getElem_finRange]
                  dsimp only [φ]; rw [AlgHom.comp_apply, AlgHom.comp_apply, pcrToPcHom_twinBoolAx, map_zero, map_zero]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj'),
                    Option.getD_none, map_zero]
          | boolStep idx =>
              apply hzero_chunk; dsimp only [p_new, pcEvalStep, φ, AlgHom.comp_apply]
              have hb : pcrToPcHom F n (MvPolynomial.X idx ^ 2 - MvPolynomial.X idx) =
                  MvPolynomial.X (pcrUnvar idx) ^ 2 - MvPolynomial.X (pcrUnvar idx) := by
                simp only [map_sub, map_pow, pcrToPcHom, MvPolynomial.aeval_X]
                by_cases hp : pcrPol idx
                · simp [hp]
                · simp [hp]; ring
              rw [hb, boolToFourierHom_boolAx h2, map_smul, mvToFourierML_fourierBool, smul_zero]
          | lincomb a idx₁ b idx₂ =>
              let j₁ := if idx₁ < pacc.length then imap.getD idx₁ 0 else facc.length
              let j₂ := if idx₂ < pacc.length then imap.getD idx₂ 0 else facc.length
              have hval : ∀ idx, facc.getD (if idx < pacc.length then imap.getD idx 0 else facc.length) 0 =
                  φ (pacc.getD idx 0) := fun idx => by
                by_cases hi : idx < pacc.length
                · simp only [hi, ↓reduceIte]; exact (hinv idx hi).2
                · simp only [hi, ↓reduceIte]; rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_refl _), Option.getD_none, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, map_zero]
              have heq : fourierMLPcEvalStep fAx facc (.lincomb a j₁ b j₂) = φ p_new := by
                simp only [fourierMLPcEvalStep, j₁, j₂, hval, p_new, pcEvalStep, map_add, map_smul]
              refine ⟨[.lincomb a j₁ b j₂], facc.length, by simp [fourierMLPcLinesAux],
                by simp [fourierMLPcLinesAux, heq], fun q hq => ?_, ?_⟩
              · rcases List.mem_append.mp hq with h0 | hs; exact hfd q h0
                rw [List.mem_singleton.mp hs, heq]; exact le_trans (hφ_deg p_new) hp_deg
              · simp only [fourierMLPcLinesAux, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, heq]; omega
          | mulVar idx k =>
              by_cases hi : idx < pacc.length
              · let j := imap.getD idx 0; let v := pcrUnvar k; let q := pacc.getD idx 0
                have hj_lt : j < facc.length := (hinv idx hi).1
                have hj_val : facc.getD j 0 = φ q := (hinv idx hi).2
                let c' : F := if pcrPol k then -(2⁻¹ : F) else 2⁻¹
                let s1 : FourierMLPCStep F n := .mulVar j v
                let s2 : FourierMLPCStep F n := .lincomb (2⁻¹ : F) j c' facc.length
                let acc1 := facc ++ [var v * φ q]
                have hget_j : acc1.getD j 0 = φ q := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt, ← List.getD_eq_getElem?_getD, hj_val]
                have hget_f : acc1.getD facc.length 0 = var v * φ q := by simp [acc1]
                have hl2 : (2⁻¹ : F) • φ q + c' • (var v * φ q) = φ p_new := by
                  dsimp only [p_new, pcEvalStep, q, c', v]; rw [map_mul, hφ_var k]
                  by_cases hpol : pcrPol k <;> simp only [hpol, ↓reduceIte, Bool.false_eq_true]
                  · rw [Algebra.smul_mul_assoc, sub_mul, one_mul, neg_smul, smul_sub, sub_eq_add_neg]
                  · rw [Algebra.smul_mul_assoc, add_mul, one_mul, smul_add]
                have hmul_deg : q ≠ 0 → polyDeg q + 1 ≤ D := fun hq0 => by
                  have hd := mvPoly_deg_X_mul_eq' k q hq0
                  have hpd' : polyDeg (MvPolynomial.X k * q) ≤ D := hp_deg; omega
                have hmdeg : (var v * φ q).deg ≤ D := by
                  by_cases hq0 : q = 0; simp [hq0]
                  have h1 := deg_var_le (R := F) v; have h2' := hφ_deg q; have hd := hmul_deg hq0
                  exact le_trans (deg_mul_le _ _) (by omega)
                have hvar_ms : (var v * φ q).msize ≤ polySize p_new * 2 ^ D := by
                  rw [var, msize_mono_mul]; by_cases hq0 : q = 0; simp [hq0]
                  have hsub : q.support.image (· + Finsupp.single k 1) ⊆ (MvPolynomial.X k * q).support := by
                    intro ν hν; obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hν
                    rw [MvPolynomial.mem_support_iff, ← pow_one (MvPolynomial.X k), MvPolynomial.X_pow_eq_monomial,
                      add_comm μ (Finsupp.single k 1), MvPolynomial.coeff_monomial_mul]
                    simpa using MvPolynomial.mem_support_iff.mp hμ
                  have hsz_q : polySize q ≤ polySize p_new := by
                    change q.support.card ≤ (MvPolynomial.X k * q).support.card
                    rw [← Finset.card_image_of_injective q.support fun _ _ => add_right_cancel]
                    exact Finset.card_le_card hsub
                  have hd := hmul_deg hq0
                  exact le_trans (hφ_msize q) (Nat.mul_le_mul hsz_q (Nat.pow_le_pow_right (by decide) (by omega)))
                have haux : fourierMLPcLinesAux fAx facc [s1, s2] = acc1 ++ [φ p_new] := by
                  simp only [fourierMLPcLinesAux, fourierMLPcEvalStep, s1, s2, hj_val, acc1]; rw [hget_j, hget_f, hl2]
                refine ⟨[s1, s2], facc.length + 1, by rw [haux]; simp [acc1],
                  by rw [haux, show facc.length + 1 = acc1.length by simp [acc1]]; simp, fun r hr => ?_, ?_⟩
                · rw [haux] at hr; rcases List.mem_append.mp hr with h1 | h2'
                  · rcases List.mem_append.mp h1 with h0 | h1'; exact hfd r h0
                    rw [List.mem_singleton.mp h1']; exact hmdeg
                  · rw [List.mem_singleton.mp h2']; exact le_trans (hφ_deg p_new) hp_deg
                · rw [haux]; simp only [acc1, List.map_append, List.sum_append, List.map_singleton,
                    List.sum_singleton]; omega
              · apply hzero_chunk; dsimp only [p_new, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero]
        obtain ⟨chunk, newIdx, hnewLt, hnewVal, hnewDeg, hnewSum⟩ := hchunk
        let facc' := fourierMLPcLinesAux fAx facc chunk
        let imap' := imap ++ [newIdx]
        have hinv' : ∀ i < pacc'.length, imap'.getD i 0 < facc'.length ∧
            facc'.getD (imap'.getD i 0) 0 = φ (pacc'.getD i 0) := fun i hi => by
          rw [List.length_append, List.length_singleton] at hi; simp only [imap', pacc', List.getD_eq_getElem?_getD]
          by_cases hilt : i < pacc.length
          · rw [List.getElem?_append_left (hl ▸ hilt), List.getElem?_append_left hilt]
            have h1 := hinv i hilt; simp only [List.getD_eq_getElem?_getD] at h1
            have hg := fourierMLPcLinesAux_getD_lt fAx facc chunk (imap[i]?.getD 0) h1.1
            simp only [List.getD_eq_getElem?_getD] at hg
            exact ⟨lt_of_lt_of_le h1.1 (fourierMLPcLinesAux_length_ge fAx facc chunk), by rw [hg, h1.2]⟩
          · obtain rfl : i = pacc.length := by omega
            rw [List.getElem?_append_right (Nat.le_of_eq hl), hl, Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact ⟨hnewLt, hnewVal⟩
        have hfs' : (facc'.map msize).sum ≤ 2 * (pacc'.map polySize).sum * 2 ^ D := by
          simp only [pacc', List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          calc (facc'.map msize).sum ≤ (facc.map msize).sum + 2 * (polySize p_new * 2 ^ D) := hnewSum
            _ ≤ 2 * (pacc.map polySize).sum * 2 ^ D + 2 * (polySize p_new * 2 ^ D) := Nat.add_le_add_right hfs _
            _ = _ := by ring
        obtain ⟨⟨restOut, outMap⟩, houtL, houtI, houtD, houtS⟩ :=
          ih pacc' facc' imap' (by simp [imap', pacc', hl]) hinv' hpd hnewDeg hfs'
        exact ⟨(chunk ++ restOut, outMap), by simpa [pacc', pcLinesAux] using houtL,
          by simpa [facc', pacc', fourierMLPcLinesAux_append, pcLinesAux] using houtI,
          by simpa [facc', fourierMLPcLinesAux_append] using houtD,
          by simpa [facc', pacc', fourierMLPcLinesAux_append, pcLinesAux] using houtS⟩
  have hpd : ∀ p ∈ pcLines (pcrAxioms F cnf) π.steps, polyDeg p ≤ D :=
    (foldl_max_le_iff' (pcLines (pcrAxioms F cnf) π.steps) polyDeg D).mp le_rfl
  obtain ⟨⟨steps', outMap⟩, _, houtI, houtD, houtS⟩ :=
    hstep_sim π.steps [] [] [] rfl (fun _ h => by simp at h) hpd (fun _ h => by cases h) (by simp)
  have hne : pcLines (pcrAxioms F cnf) π.steps ≠ [] := fun h0 => by have hl := π.last_one; rw [h0] at hl; simp at hl
  have hlast_idx : (pcLines (pcrAxioms F cnf) π.steps).length - 1 <
      (pcLines (pcrAxioms F cnf) π.steps).length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlast_one : (pcLines (pcrAxioms F cnf) π.steps).getD
      ((pcLines (pcrAxioms F cnf) π.steps).length - 1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx, Option.getD_some]
    exact list_getLast?_getElem' _ hne 1 π.last_one
  let jOne := outMap.getD ((pcLines (pcrAxioms F cnf) π.steps).length - 1) 0
  have hfin_val : (fourierMLPcLines fAx steps').getD jOne 0 = 1 := by
    have h2' := (houtI ((pcLines (pcrAxioms F cnf) π.steps).length - 1) hlast_idx).2
    change _ = φ ((pcLines (pcrAxioms F cnf) π.steps).getD _ 0) at h2'; rw [hlast_one, map_one] at h2'; exact h2'
  let finalSteps := steps' ++ [.lincomb 1 jOne 0 0]
  have hfl : fourierMLPcLines fAx finalSteps = fourierMLPcLines fAx steps' ++ [1] := by
    dsimp only [fourierMLPcLines, finalSteps]; rw [fourierMLPcLinesAux_append, fourierMLPcLinesAux]
    dsimp only [fourierMLPcEvalStep]; rw [one_smul, zero_smul, add_zero]
    exact congrArg (fourierMLPcLinesAux fAx [] steps' ++ [·]) hfin_val
  let π' : FourierPCRMLProof F fAx := { steps := finalSteps, last_one := by rw [hfl, List.getLast?_concat] }
  refine ⟨π', ?_, ?_⟩
  · dsimp only [FourierPCRMLProof.deg, π']; rw [foldl_max_le_iff', hfl]
    intro r hr; rcases List.mem_append.mp hr with ha | hs
    · exact houtD r ha
    · rw [List.mem_singleton.mp hs, deg_one]; exact Nat.zero_le D
  · dsimp only [FourierPCRMLProof.size, PNP.AlgebraicProofCore.PCProof.size, π']
    rw [hfl, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, msize_one_eq']
    set S_p := ((pcLines (pcrAxioms F cnf) π.steps).map polySize).sum
    change ((fourierMLPcLines fAx steps').map msize).sum ≤ 2 * S_p * 2 ^ D at houtS
    have h1pow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have hsplit : 3 * (S_p + 1) * 2 ^ D = 2 * S_p * 2 ^ D + 2 * 2 ^ D + (S_p + 1) * 2 ^ D := by ring
    change ((fourierMLPcLines fAx steps').map msize).sum + 1 + 1 ≤ 3 * (S_p + 1) * 2 ^ D
    rw [hsplit]; omega

end BasisSwitchAndBerkholz

end PNP.FourierBasisQuadRepProofCore
