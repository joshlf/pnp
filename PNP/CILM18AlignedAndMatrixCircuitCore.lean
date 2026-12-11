/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import PNP.CILM18NonCommPinningAndDivCore
import PNP.CILM18SimpleMonotoneAlignmentCore
import PNP.HK71StrassenRank7UpperCore
import PNP.HK71BilinearTensorRankCore

/-!
# CILM '18 Aligned Circuits, 10-Type Matrix Homomorphism, and Single-Step Decoding (`Lemmas 12, 13, 11, 4`)

This module builds the matrix-circuit alignment and single-step circuit-decoding core for Marco L.
Carmosino, Russell Impagliazzo, Shachar Lovett, and Ivan Mihajlin, *Hardness Amplification for
Non-Commutative Arithmetic Circuits*, *33rd Computational Complexity Conference (CCC 2018)*,
LIPIcs Vol. 102, pp. 12:1–12:16 (`doi:10.4230/LIPIcs.CCC.2018.12`; ECCC `TR18-095`,
`https://eccc.weizmann.ac.il/report/2018/095/`).

All constructions work over arbitrary commutative semirings, commutative rings, and fields of
every characteristic (`char(F) = 0, 2, 3, 5, p`).

## Main Components

1. **Repaired 10-Type Matrix Homomorphism `phiMat` (`Lemma 12`) and Counterexample `[CILM18-E2]`
   (`Section 1`):**
   - Defines `phiMat hm t g : Matrix (Fin m) (Fin m) (NCPoly F (3 * m))` with dedicated scalar wire
     `phiMat hm .empty g = ncConst (ncCoeff [] g) • 1` (repairing `[CILM18-E2]`).
   - Proves that every entry of `phiMat hm t g` is 3-aligned, exact leaf formulas under
     `decodeMat m`, exact recovery on 3-aligned polynomials, and the full 10-type homomorphism
     identities `phiMat_add` and `phiMat_mul` over any `[CommSemiring F]`.
   - Proves `cilm18_E2_lemma12_constant_left_pinning_counterexample`, refuting left-pinning
     commutativity on polynomials with nonzero constant terms.
2. **Atomic Matrix-Ring Circuits `MatCircuit` and `Lemma 13` (`Section 2`):**
   - Defines `MatCircuit F m n` (matrix-ring DAGs whose leaf matrices have entries `ncConst c` or
     `ncVar F x`) and compiles any `PinnedCircuit3 F m` of size `s` into a `MatCircuit F m (m ^ 3)`
     of size `s + 1` whose `(0, 0)` entry equals `decodePoly3 m P.evalOut`.
3. **Order-Preserving `BilinMatMulScheme`, Counterexample `[CILM18-E4]`, Naive (`R = 8`), and
   Non-Power-of-2 Zero-Padded Recursive Strassen (`R = 7`) (`Section 3`):**
   - Defines `BilinMatMulScheme F b R`, proves exact equivalence with
     `HK71BilinearTensorRankCore.HasBilinearDecomp (matMulTensor F b b b) R`, and proves exact
     correctness over every non-commutative `F`-algebra (never commuting ring elements).
   - Proves `cilm18_E4_noncomm_swap_counterexample`, refuting non-order-preserving swaps on
     `NCPoly F 2`.
   - Instantiates both `naiveMatMulScheme F` (`R = 8`, `[CommSemiring F]`) and
     `strassenMatMulScheme F` (`R = 7`, `[CommRing F]`), and constructs recursive zero-padded
     `NCTape` matrix-multiplication compilers reusing
     `HK71StrassenRank7UpperCore.strassenPow2_eq_mul` (`≤ 9 * 7 ^ (Nat.clog 2 m)` binary gates,
     `≤ 7 * 7 ^ (Nat.clog 2 m)` algebraic ops via `strassenPow2_totalOps_le`) as well as arbitrary
     `BilinMatMulScheme F b R` (`O(m ^ log_b R)`).
4. **Efficient Alignment (`Lemma 11`) and Single-Step Decoding (`Lemma 4`) (`Section 4`):**
   - Proves `cilm18_lemma11_efficient_alignment_strassen`,
     `cilm18_lemma11_efficient_alignment_bilinear`, `cilm18_lemma4_circuit_decoding_naive`,
     `cilm18_lemma4_circuit_decoding_strassen` (unconditional over every `[CommRing F]` and field
     of any characteristic, exponent `log_2 7`), and `cilm18_lemma4_circuit_decoding_bilinear`
     (exponent `log_b R`).
-/

set_option autoImplicit false

namespace PNP.CILM18AlignedAndMatrixCircuitCore

open scoped BigOperators Matrix
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.CILM18NonCommPinningAndDivCore
open PNP.CILM18SimpleMonotoneAlignmentCore
open PNP.HK71StrassenRank7UpperCore
open PNP.HK71BilinearTensorRankCore

/-! ## Section 1: Repaired 10-Type Matrix Homomorphism `phiMat` (`Lemma 12`) & `[CILM18-E2]` -/

/-- Repaired 10-type matrix homomorphism `Φ_t(g) : Matrix (Fin m) (Fin m) (NCPoly F (3 * m))`
(`Lemma 12`):
- On `.empty`, maps scalar `g` to the scalar matrix `ncConst (ncCoeff [] g) • I_m` (`[CILM18-E2]`).
- On `.span a b`, maps `(a, b)`-pinned `g` to `(λ_{a, i}(ρ_{b, j}(g)))_{i, j}`. -/
noncomputable def phiMat {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (t : PinType) (g : NCPoly F (3 * m)) : Matrix (Fin m) (Fin m) (NCPoly F (3 * m)) :=
  match t with
  | .empty => Matrix.of fun i j => if i = j then ncConst (ncCoeff [] g) else 0
  | .span a b => Matrix.of fun i j => lambdaOp hm a i (rhoOp hm b j g)

/-- Entrywise application of `decodePoly3 m` to a matrix of lifted polynomials. -/
noncomputable def decodeMat {F : Type*} [Semiring F] (m : Nat) {d : Nat}
    (M : Matrix (Fin d) (Fin d) (NCPoly F (3 * m))) :
    Matrix (Fin d) (Fin d) (NCPoly F (m ^ 3)) :=
  Matrix.of fun i j => decodePoly3 m (M i j)

/-- `decodeMat m` preserves matrix addition. -/
theorem decodeMat_add {F : Type*} [Semiring F] (m : Nat) {d : Nat}
    (A B : Matrix (Fin d) (Fin d) (NCPoly F (3 * m))) :
    decodeMat m (A + B) = decodeMat m A + decodeMat m B := by
  ext i j; simp [decodeMat, decodePoly3_add]

/-- `decodeMat m` preserves matrix multiplication whenever every entry of `A` and `B` is
3-aligned (`IsAligned3Poly`). -/
theorem decodeMat_mul_of_isAligned3 {F : Type*} [CommSemiring F] (m : Nat) {d : Nat}
    {A B : Matrix (Fin d) (Fin d) (NCPoly F (3 * m))}
    (hA : ∀ i j, IsAligned3Poly (A i j)) (hB : ∀ i j, IsAligned3Poly (B i j)) :
    decodeMat m (A * B) = decodeMat m A * decodeMat m B := by
  funext i j
  simp only [decodeMat, Matrix.of_apply, Matrix.mul_apply]
  rw [decodePoly3_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact decodePoly3_mul_of_isAligned3 (hA i k) (hB k j)

/-- Every entry of `phiMat hm t g` is 3-aligned whenever `g` has pin type `t`. -/
theorem phiMat_isAligned3 {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    {t : PinType} {g : NCPoly F (3 * m)} (hg : IsPinned3Poly t g) (i j : Fin m) :
    IsAligned3Poly (phiMat hm t g i j) := by
  cases t with
  | empty =>
      dsimp only [phiMat, Matrix.of_apply]
      split_ifs
      · intro w hw
        rw [ncCoeff_ncConst] at hw
        by_cases h0 : w = []
        · subst h0; rfl
        · simp [h0] at hw
      · exact isAligned3Poly_zero
  | span a b =>
      dsimp only [phiMat, Matrix.of_apply]
      exact lambdaOp_rhoOp_isAligned3 hm i j hg

/-- `phiMat` preserves addition on every pin type `t`. -/
theorem phiMat_add {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (t : PinType) (u v : NCPoly F (3 * m)) :
    phiMat hm t (u + v) = phiMat hm t u + phiMat hm t v := by
  cases t with
  | empty =>
      funext i j
      simp only [phiMat, Matrix.of_apply, Matrix.add_apply, ncCoeff_add]
      split_ifs
      · apply ncCoeff_ext; intro w
        by_cases h0 : w = [] <;> simp [h0]
      · simp
  | span a b =>
      funext i j
      simp only [phiMat, Matrix.of_apply, Matrix.add_apply, rhoOp_add, lambdaOp_add]

/-- Helper: `ncConst c * f = c • f` in `NCPoly F n` over `[CommSemiring F]`. -/
private theorem ncConst_mul_eq_smul {F : Type*} [CommSemiring F] {n : Nat}
    (c : F) (f : NCPoly F n) : ncConst c * f = c • f := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_mul, ncCoeff_smul]
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ w.length⟩]
  · simp [ncCoeff_ncConst]
  · intro k _ hne
    have htk : w.take k.val ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [List.length_take, List.length_nil] at hl
      have hlt := k.isLt
      have hk0 : k.val = 0 := by omega
      exact hne (Fin.ext hk0)
    simp [ncCoeff_ncConst, htk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `f * ncConst c = c • f` in `NCPoly F n` over `[CommSemiring F]`. -/
private theorem mul_ncConst_eq_smul {F : Type*} [CommSemiring F] {n : Nat}
    (f : NCPoly F n) (c : F) : f * ncConst c = c • f := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_mul, ncCoeff_smul]
  rw [Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self w.length⟩]
  · simp [ncCoeff_ncConst, mul_comm]
  · intro k _ hne
    have hdp : w.drop k.val ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [List.length_drop, List.length_nil] at hl
      have hlt := k.isLt
      have hkw : k.val = w.length := by omega
      exact hne (Fin.ext hkw)
    simp [ncCoeff_ncConst, hdp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: any `.empty`-pinned polynomial equals `ncConst (ncCoeff [] u)`. -/
private theorem eq_ncConst_of_isPinned3_empty {F : Type*} [Semiring F] {m : Nat}
    {u : NCPoly F (3 * m)} (hu : IsPinned3Poly .empty u) :
    u = ncConst (ncCoeff [] u) := by
  apply ncCoeff_ext; intro w
  cases w with
  | nil => simp
  | cons v rest =>
      simp only [ncCoeff_ncConst, reduceCtorEq, ↓reduceIte]
      by_contra hne
      have hp := hu (v :: rest) hne
      simp [isPinTypeWord] at hp

/-- Helper: `lambdaOp` commutes with scalar multiplication over `[CommSemiring F]`. -/
private theorem lambdaOp_smul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (a : Fin 3) (i : Fin m) (c : F) (f : NCPoly F (3 * m)) :
    lambdaOp hm a i (c • f) = c • lambdaOp hm a i f := by
  match a with
  | ⟨0, _⟩ => dsimp only [lambdaOp]; exact smul_comm _ _ _
  | ⟨1, _⟩ => simp only [lambdaOp, Algebra.mul_smul_comm]
  | ⟨2, _⟩ =>
      apply ncCoeff_ext; intro w
      simp [lambdaOp, ncCoeff_divLeft, ncCoeff_smul]

/-- Helper: `rhoOp` commutes with scalar multiplication over `[CommSemiring F]`. -/
private theorem rhoOp_smul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    (b : Fin 3) (j : Fin m) (c : F) (f : NCPoly F (3 * m)) :
    rhoOp hm b j (c • f) = c • rhoOp hm b j f := by
  match b with
  | ⟨0, _⟩ =>
      apply ncCoeff_ext; intro w
      simp [rhoOp, ncCoeff_divRight, ncCoeff_smul]
  | ⟨1, _⟩ => simp only [rhoOp, Algebra.smul_mul_assoc]
  | ⟨2, _⟩ => dsimp only [rhoOp]; exact smul_comm _ _ _

/-- Helper: `lambdaOp hm a i (p * q) = lambdaOp hm a i p * q` whenever `a ≠ 2` (without `hp0`). -/
private theorem lambdaOp_mul_of_ne_two {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    {a : Fin 3} (ha : a ≠ 2) (i : Fin m) (p q : NCPoly F (3 * m)) :
    lambdaOp hm a i (p * q) = lambdaOp hm a i p * q := by
  match a with
  | ⟨0, _⟩ => simp only [lambdaOp, Algebra.smul_mul_assoc]
  | ⟨1, _⟩ => simp only [lambdaOp, mul_assoc]
  | ⟨2, _⟩ => exact absurd rfl ha

/-- Helper: `rhoOp hm b j (p * q) = p * rhoOp hm b j q` whenever `b ≠ 0` (without `hq0`). -/
private theorem rhoOp_mul_of_ne_zero {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    {b : Fin 3} (hb : b ≠ 0) (j : Fin m) (p q : NCPoly F (3 * m)) :
    rhoOp hm b j (p * q) = p * rhoOp hm b j q := by
  match b with
  | ⟨0, _⟩ => exact absurd rfl hb
  | ⟨1, _⟩ => simp only [rhoOp, mul_assoc]
  | ⟨2, _⟩ => simp only [rhoOp, Algebra.mul_smul_comm]

/-- Helper: when `u` is `IsPinned3Poly (.span 2 b)`, `ncCoeff [] (rhoOp hm b k u) = 0`. -/
private theorem ncCoeff_nil_rhoOp_of_span_two {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    {b : Fin 3} (k : Fin m) {u : NCPoly F (3 * m)} (hu : IsPinned3Poly (.span 2 b) u) :
    ncCoeff [] (rhoOp hm b k u) = 0 := by
  match b with
  | ⟨0, _⟩ =>
      simp only [rhoOp, ncCoeff_divRight, List.nil_append]
      by_contra hne
      have hp := hu [yIdx m 0 k] hne
      simp [isPinTypeWord, isPinned3Word] at hp
  | ⟨1, _⟩ =>
      simp only [rhoOp, ncCoeff_mul_ncVar]
  | ⟨2, _⟩ =>
      simp only [rhoOp, ncCoeff_smul, ncCoeff_nil_eq_zero_of_isPinned3_span hu, mul_zero]

/-- Helper: when `v` is `IsPinned3Poly (.span c 0)`, `ncCoeff [] (lambdaOp hm c k v) = 0`. -/
private theorem ncCoeff_nil_lambdaOp_of_span_zero {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    {c : Fin 3} (k : Fin m) {v : NCPoly F (3 * m)} (hv : IsPinned3Poly (.span c 0) v) :
    ncCoeff [] (lambdaOp hm c k v) = 0 := by
  match c with
  | ⟨0, _⟩ =>
      simp only [lambdaOp, ncCoeff_smul, ncCoeff_nil_eq_zero_of_isPinned3_span hv, mul_zero]
  | ⟨1, _⟩ =>
      simp only [lambdaOp, ncCoeff_ncVar_mul]
  | ⟨2, _⟩ =>
      simp only [lambdaOp, ncCoeff_divLeft]
      by_contra hne
      have hp := hv [yIdx m 2 k] hne
      simp [isPinTypeWord, isPinned3Word] at hp

/-- Helper: any `.span a b` polynomial with `a ≠ b` has zero coefficients on length-1 words. -/
private theorem ncCoeff_singleton_eq_zero_of_span_ne {F : Type*} [Semiring F] {m : Nat}
    {a b : Fin 3} (hab : a ≠ b) {f : NCPoly F (3 * m)} (hf : IsPinned3Poly (.span a b) f)
    (v : Fin (3 * m)) : ncCoeff [v] f = 0 := by
  by_contra hne
  have hp := hf [v] hne
  simp only [isPinTypeWord, isPinned3Word, List.getLast_singleton, Bool.and_eq_true,
    beq_iff_eq] at hp
  exact hab (hp.1.1.symm.trans hp.1.2)

/-- Helper: the product of two nonempty `.span` polynomials has zero constant and length-1 terms. -/
private theorem ncCoeff_nil_and_singleton_mul_span {F : Type*} [Semiring F] {m : Nat}
    {a b c d : Fin 3} {u v : NCPoly F (3 * m)}
    (hu : IsPinned3Poly (.span a b) u) (hv : IsPinned3Poly (.span c d) v) :
    ncCoeff [] (u * v) = 0 ∧ ∀ w : Fin (3 * m), ncCoeff [w] (u * v) = 0 := by
  have hu0 := ncCoeff_nil_eq_zero_of_isPinned3_span hu
  have hv0 := ncCoeff_nil_eq_zero_of_isPinned3_span hv
  constructor
  · rw [ncCoeff_mul]; simp [hu0]
  · intro w
    rw [ncCoeff_mul]
    apply Finset.sum_eq_zero; intro k _
    have hlt := k.isLt; simp only [List.length_singleton] at hlt
    have hk01 : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk01 with hk0 | hk1
    · simp [hk0, hu0]
    · simp [hk1, hv0]

/-- **Repaired 10-Type Matrix Homomorphism Product Law (`Lemma 12`, `phiMat_mul`):**
Over EVERY `[CommSemiring F]` (all characteristics `0, 2, 3, 5, p`), whenever
`PinMulCompat t₁ t₂ t` holds and `u, v` have pin types `t₁, t₂`,
`phiMat hm t (u * v) = phiMat hm t₁ u * phiMat hm t₂ v`. -/
theorem phiMat_mul {F : Type*} [CommSemiring F] {m : Nat} (hm : 0 < m)
    {t₁ t₂ t : PinType} (hc : PinMulCompat t₁ t₂ t)
    {u v : NCPoly F (3 * m)} (hu : IsPinned3Poly t₁ u) (hv : IsPinned3Poly t₂ v) :
    phiMat hm t (u * v) = phiMat hm t₁ u * phiMat hm t₂ v := by
  cases t₁ with
  | empty =>
      dsimp only [PinMulCompat] at hc; subst hc
      cases t with
      | empty =>
          have hu_eq := eq_ncConst_of_isPinned3_empty hu
          have hv_eq := eq_ncConst_of_isPinned3_empty hv
          funext i j
          simp only [phiMat, Matrix.of_apply, Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            split_ifs with hij
            · subst hij
              rw [hu_eq, hv_eq]
              simp only [ncConst_mul_eq_smul, ncCoeff_smul, ncCoeff_ncConst, ↓reduceIte]
              apply ncCoeff_ext; intro w
              by_cases hw : w = [] <;> simp [hw, ncCoeff_smul, ncCoeff_ncConst]
            · simp
          · intro k _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      | span a b =>
          have hu_eq := eq_ncConst_of_isPinned3_empty hu
          funext i j
          simp only [phiMat, Matrix.of_apply, Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, ncConst_mul_eq_smul]
            conv_lhs => rw [hu_eq, ncConst_mul_eq_smul, rhoOp_smul, lambdaOp_smul]
          · intro k _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  | span a b =>
      cases t₂ with
      | empty =>
          dsimp only [PinMulCompat] at hc; subst hc
          have hv_eq := eq_ncConst_of_isPinned3_empty hv
          funext i j
          simp only [phiMat, Matrix.of_apply, Matrix.mul_apply]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_ncConst_eq_smul]
            conv_lhs => rw [hv_eq, mul_ncConst_eq_smul, rhoOp_smul, lambdaOp_smul]
          · intro k _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      | span c d =>
          dsimp only [PinMulCompat] at hc
          rcases hc with ⟨rfl, rfl⟩
          funext i j
          simp only [phiMat, Matrix.of_apply, Matrix.mul_apply]
          have hterm : ∀ k : Fin m,
              lambdaOp hm a i (rhoOp hm b k u) * lambdaOp hm (nextLayer b) k (rhoOp hm d j v) =
                rhoOp hm d j (lambdaOp hm a i (rhoOp hm b k u * lambdaOp hm (nextLayer b) k v)) := by
            intro k
            have hv_comm : lambdaOp hm (nextLayer b) k (rhoOp hm d j v) =
                rhoOp hm d j (lambdaOp hm (nextLayer b) k v) :=
              lambdaOp_rhoOp_comm hm (nextLayer b) d k j
                (ncCoeff_nil_eq_zero_of_isPinned3_span hv)
            rw [hv_comm]
            have hrho_pull : lambdaOp hm a i (rhoOp hm b k u) *
                  rhoOp hm d j (lambdaOp hm (nextLayer b) k v) =
                rhoOp hm d j (lambdaOp hm a i (rhoOp hm b k u) * lambdaOp hm (nextLayer b) k v) := by
              by_cases hd0 : d = 0
              · subst hd0
                exact (rhoOp_mul hm 0 j
                  (ncCoeff_nil_lambdaOp_of_span_zero hm k hv)).symm
              · exact (rhoOp_mul_of_ne_zero hm hd0 j _ _).symm
            rw [hrho_pull]
            have hlam_pull : lambdaOp hm a i (rhoOp hm b k u) * lambdaOp hm (nextLayer b) k v =
                lambdaOp hm a i (rhoOp hm b k u * lambdaOp hm (nextLayer b) k v) := by
              by_cases ha2 : a = 2
              · subst ha2
                exact (lambdaOp_mul hm 2 i (ncCoeff_nil_rhoOp_of_span_two hm k hu)).symm
              · exact (lambdaOp_mul_of_ne_two hm ha2 i _ _).symm
            rw [hlam_pull]
          simp_rw [hterm]
          rw [← rhoOp_sum, ← lambdaOp_sum, sum_rhoOp_mul_lambdaOp_eq hm hu hv]
          have h01 := ncCoeff_nil_and_singleton_mul_span hu hv
          exact lambdaOp_rhoOp_comm hm a d i j h01.1

/-- Exact recovery on 3-aligned polynomials (`Lemma 12`): the `(0, 0)` entry of
`phiMat hm .empty (deltaPin .empty f) + phiMat hm (.span 0 2) (deltaPin (.span 0 2) f)` equals `f`. -/
theorem phiMat_recover_aligned {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    {f : NCPoly F (3 * m)} (hf : IsAligned3Poly f) :
    (phiMat hm .empty (deltaPin .empty f) + phiMat hm (.span 0 2) (deltaPin (.span 0 2) f))
      ⟨0, hm⟩ ⟨0, hm⟩ = f := by
  simp only [Matrix.add_apply, phiMat, Matrix.of_apply, ↓reduceIte, lambdaOp, rhoOp, deltaZero,
    one_smul]
  have h1 : ncConst (ncCoeff [] (deltaPin .empty f)) = deltaPin .empty f := by
    symm; exact eq_ncConst_of_isPinned3_empty (deltaPin_isPinned3 .empty f)
  rw [h1]
  exact isAligned3Poly_eq_deltaPin_add hf

/-- Exact decoded leaf matrix for a constant `ncConst c` (`PinType.empty`). -/
theorem decodeMat_phiMat_const {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m) (c : F)
    (i j : Fin m) :
    decodeMat m (phiMat hm .empty (ncConst c)) i j =
      if i = j then ncConst c else 0 := by
  simp only [decodeMat, Matrix.of_apply, phiMat, ncCoeff_ncConst, ↓reduceIte]
  split_ifs
  · exact decodePoly3_ncConst m c
  · exact decodePoly3_zero m

/-- Exact decoded leaf matrix for a layer-0 variable `y_{0, r}` (`PinType.span 0 0`). -/
theorem decodeMat_phiMat_var0 {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m) (r i j : Fin m) :
    decodeMat m (phiMat hm (.span 0 0) (ncVar F (yIdx m 0 r))) i j =
      if i.val = 0 ∧ j = r then ncConst 1 else 0 := by
  simp only [decodeMat, Matrix.of_apply, phiMat, lambdaOp, rhoOp, deltaZero]
  have hdiv : divRight (ncVar F (yIdx m 0 r)) (yIdx m 0 j) =
      if j = r then ncConst 1 else 0 := by
    apply ncCoeff_ext; intro w
    rw [ncCoeff_divRight]
    cases w with
    | nil =>
        simp only [List.nil_append, ncVar, ncCoeff_ncMonomial]
        by_cases hjr : j = r
        · subst hjr; simp
        · have hne : [yIdx m 0 r] ≠ [yIdx m 0 j] := fun h =>
            hjr (yIdx_injective (List.cons.inj h).1).2.symm
          simp only [hjr, hne, ↓reduceIte, ncCoeff_zero]
    | cons a as =>
        have hne : [yIdx m 0 r] ≠ (a :: as) ++ [yIdx m 0 j] := by
          intro h; have hl := congrArg List.length h
          simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
        simp only [ncVar, ncCoeff_ncMonomial, hne, ↓reduceIte]
        split_ifs <;> simp
  rw [hdiv]
  by_cases hi0 : i = ⟨0, hm⟩
  · by_cases hjr : j = r
    · simp only [hi0, hjr, and_self, ↓reduceIte, one_smul, decodePoly3_ncConst]
    · simp only [hi0, hjr, and_false, ↓reduceIte, one_smul, decodePoly3_zero]
  · have hiv : ¬ i.val = 0 := fun h => hi0 (Fin.ext h)
    simp only [hi0, hiv, false_and, ↓reduceIte, zero_smul, decodePoly3_zero]

/-- Exact decoded leaf matrix for a layer-1 variable `y_{1, r}` (`PinType.span 1 1`):
entry `(i, j)` is the SINGLE base variable `x_{digitsToX (i, r, j)}`! -/
theorem decodeMat_phiMat_var1 {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m) (r i j : Fin m) :
    decodeMat m (phiMat hm (.span 1 1) (ncVar F (yIdx m 1 r))) i j =
      ncVar F (digitsToX (i, r, j)) := by
  simp only [decodeMat, Matrix.of_apply, phiMat, lambdaOp, rhoOp, ← mul_assoc]
  exact decodePoly3_triple m i r j

/-- Exact decoded leaf matrix for a layer-2 variable `y_{2, r}` (`PinType.span 2 2`). -/
theorem decodeMat_phiMat_var2 {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m) (r i j : Fin m) :
    decodeMat m (phiMat hm (.span 2 2) (ncVar F (yIdx m 2 r))) i j =
      if i = r ∧ j.val = 0 then ncConst 1 else 0 := by
  simp only [decodeMat, Matrix.of_apply, phiMat, lambdaOp, rhoOp, deltaZero]
  have hdiv : divLeft (yIdx m 2 i) (ncVar F (yIdx m 2 r)) =
      if i = r then ncConst 1 else 0 := by
    apply ncCoeff_ext; intro w
    rw [ncCoeff_divLeft]
    cases w with
    | nil =>
        simp only [ncVar, ncCoeff_ncMonomial]
        by_cases hir : i = r
        · subst hir; simp
        · have hne : [yIdx m 2 r] ≠ [yIdx m 2 i] := fun h =>
            hir (yIdx_injective (List.cons.inj h).1).2.symm
          simp only [hir, hne, ↓reduceIte, ncCoeff_zero]
    | cons a as =>
        have hne : [yIdx m 2 r] ≠ yIdx m 2 i :: a :: as := by
          intro h; have hl := congrArg List.length h
          simp only [List.length_cons, List.length_nil] at hl; omega
        simp only [ncVar, ncCoeff_ncMonomial, hne, ↓reduceIte]
        split_ifs <;> simp
  by_cases hj0 : j = ⟨0, hm⟩
  · simp only [hj0, ↓reduceIte, one_smul, hdiv, and_true]
    split_ifs
    · exact decodePoly3_ncConst m 1
    · exact decodePoly3_zero m
  · have hjv : ¬ j.val = 0 := fun h => hj0 (Fin.ext h)
    simp only [hj0, hjv, and_false, ↓reduceIte, zero_smul, divLeft_zero, decodePoly3_zero]

/-- **Counterexample `[CILM18-E2]` (`cilm18_E2_lemma12_constant_left_pinning_counterexample`):**
Over EVERY nontrivial commutative semiring `F` (`char(F) = 0, 2, 3, 5, p` and `Nat`) and `0 < m`,
left layer-pinning `lambdaOp hm 2 j0` fails to satisfy `λ(u * v) = λ(u) * v` when `u` carries a
nonzero constant term: for `u = 1` and `v = y_{2, 0}`, `λ_{2, 0}(u * v) = 1 ≠ 0 = λ_{2, 0}(u) * v`.
This necessitates the dedicated 10th wire `Φ_ε(c) = c • I_m`. -/
theorem cilm18_E2_lemma12_constant_left_pinning_counterexample {F : Type*} [CommSemiring F]
    [Nontrivial F] {m : Nat} (hm : 0 < m) :
    let j0 : Fin m := ⟨0, hm⟩
    let u : NCPoly F (3 * m) := ncConst 1
    let v : NCPoly F (3 * m) := ncVar F (yIdx m 2 j0)
    lambdaOp hm 2 j0 (u * v) ≠ lambdaOp hm 2 j0 u * v := by
  intro j0 u v heq
  have hc := congrArg (ncCoeff []) heq
  have hl : ncCoeff [] (lambdaOp hm 2 j0 (u * v)) = (1 : F) := by
    have huv : u * v = ncVar F (yIdx m 2 j0) := by
      rw [ncConst_mul_eq_smul, one_smul]
    rw [huv]; simp [lambdaOp, ncCoeff_divLeft, ncVar]
  have hr : ncCoeff [] (lambdaOp hm 2 j0 u * v) = (0 : F) := by
    have hlu : lambdaOp hm 2 j0 u = 0 := by
      apply ncCoeff_ext; intro w
      simp [lambdaOp, ncCoeff_divLeft, u, ncCoeff_ncConst]
    rw [hlu, zero_mul, ncCoeff_zero]
  rw [hl, hr] at hc
  exact one_ne_zero hc

/-! ## Section 2: Atomic Matrix-Ring Circuits `MatCircuit` and `Lemma 13` -/

/-- Atomic scalar/variable entry for a leaf matrix of a `MatCircuit F m n`. -/
inductive AtomEntry (F : Type*) (n : Nat) : Type _ where
  /- Constant polynomial `ncConst c`. -/
  | const (c : F) : AtomEntry F n
  /- Single variable `ncVar F x`. -/
  | var (x : Fin n) : AtomEntry F n

/-- Evaluates an `AtomEntry` to a polynomial in `NCPoly F n`. -/
noncomputable def evalAtomEntry {F : Type*} [Semiring F] {n : Nat} : AtomEntry F n → NCPoly F n
  | .const c => ncConst c
  | .var x => ncVar F x

/-- Gate of an `m × m` matrix-ring arithmetic circuit over `NCPoly F n`. -/
inductive MatGate (F : Type*) (m n k : Nat) : Type _ where
  /- Leaf `m × m` matrix whose entries are constants or single variables. -/
  | leaf (M : Fin m → Fin m → AtomEntry F n) : MatGate F m n k
  /- Matrix addition `M_a + M_b`. -/
  | add (a b : Fin k) : MatGate F m n k
  /- Matrix multiplication `M_a * M_b`. -/
  | mul (a b : Fin k) : MatGate F m n k

/-- An `m × m` matrix-ring DAG circuit over `NCPoly F n`. -/
structure MatCircuit (F : Type*) (m n : Nat) : Type _ where
  /- Number of matrix gates. -/
  size : Nat
  /- Gate at each wire `k : Fin size`. -/
  gates : ∀ k : Fin size, MatGate F m n k.val
  /- Designated output matrix gate. -/
  out : Fin size

/-- Evaluates matrix gate `k < M.size` of a `MatCircuit`. -/
noncomputable def MatCircuit.evalGateAux {F : Type*} [Semiring F] {m n : Nat}
    (M : MatCircuit F m n) : ∀ (k : Nat), k < M.size → Matrix (Fin m) (Fin m) (NCPoly F n) :=
  fun k hk =>
    match M.gates ⟨k, hk⟩ with
    | .leaf A => Matrix.of fun i j => evalAtomEntry (A i j)
    | .add a b =>
        M.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
        M.evalGateAux b.val (Nat.lt_trans b.isLt hk)
    | .mul a b =>
        M.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
        M.evalGateAux b.val (Nat.lt_trans b.isLt hk)
termination_by k => k

/-- Evaluates matrix gate `v : Fin M.size`. -/
noncomputable def MatCircuit.evalGate {F : Type*} [Semiring F] {m n : Nat}
    (M : MatCircuit F m n) (v : Fin M.size) : Matrix (Fin m) (Fin m) (NCPoly F n) :=
  M.evalGateAux v.val v.isLt

/-- Output matrix of a `MatCircuit`. -/
noncomputable def MatCircuit.evalOut {F : Type*} [Semiring F] {m n : Nat}
    (M : MatCircuit F m n) : Matrix (Fin m) (Fin m) (NCPoly F n) :=
  M.evalGate M.out

/-- One-step unfolding equation for `MatCircuit.evalGateAux`. -/
private theorem MatCircuit.evalGateAux_unfold {F : Type*} [Semiring F] {m n : Nat}
    (M : MatCircuit F m n) (k : Nat) (hk : k < M.size) :
    M.evalGateAux k hk =
      match M.gates ⟨k, hk⟩ with
      | .leaf A => Matrix.of fun i j => evalAtomEntry (A i j)
      | .add a b =>
          M.evalGateAux a.val (Nat.lt_trans a.isLt hk) +
          M.evalGateAux b.val (Nat.lt_trans b.isLt hk)
      | .mul a b =>
          M.evalGateAux a.val (Nat.lt_trans a.isLt hk) *
          M.evalGateAux b.val (Nat.lt_trans b.isLt hk) := by
  rw [MatCircuit.evalGateAux]

/-- Atomic leaf matrix corresponding to `decodeMat m (phiMat hm _ (ncVar F v))`. -/
def varLeafMat {F : Type*} [Semiring F] (m : Nat) (v : Fin (3 * m)) :
    Fin m → Fin m → AtomEntry F (m ^ 3) :=
  match (yLayer v).val with
  | 0 => fun i j => if i.val = 0 ∧ j = yDigit v then .const 1 else .const 0
  | 1 => fun i j => .var (digitsToX (i, yDigit v, j))
  | _ => fun i j => if i = yDigit v ∧ j.val = 0 then .const 1 else .const 0

/-- Exact evaluation of `varLeafMat m v` equals `decodeMat m (phiMat hm _ (ncVar F v))`. -/
private theorem eval_varLeafMat {F : Type*} [Semiring F] {m : Nat} (hm : 0 < m)
    (v : Fin (3 * m)) :
    (Matrix.of fun i j => evalAtomEntry (varLeafMat (F := F) m v i j)) =
      decodeMat m (phiMat hm (.span (yLayer v) (yLayer v)) (ncVar F v)) := by
  have hv : v = yIdx m (yLayer v) (yDigit v) := (yIdx_yLayer_yDigit v).symm
  have hl : yLayer v = 0 ∨ yLayer v = 1 ∨ yLayer v = 2 := by
    have := (yLayer v).isLt; omega
  rcases hl with h0 | h1 | h2
  · funext i j
    conv_rhs => rw [hv, h0]; simp only [yLayer_yIdx]
    rw [decodeMat_phiMat_var0 hm]
    simp only [Matrix.of_apply, varLeafMat, h0, Fin.val_zero]
    split_ifs <;> simp [evalAtomEntry, ncConst]
  · funext i j
    conv_rhs => rw [hv, h1]; simp only [yLayer_yIdx]
    rw [decodeMat_phiMat_var1 hm]
    simp only [Matrix.of_apply, varLeafMat, h1, Fin.val_one, evalAtomEntry]
  · funext i j
    conv_rhs => rw [hv, h2]; simp only [yLayer_yIdx]
    rw [decodeMat_phiMat_var2 hm]
    simp only [Matrix.of_apply, varLeafMat, h2, Fin.val_two]
    split_ifs <;> simp [evalAtomEntry, ncConst]

/-- **Constructive `Lemma 13` Compiler (`cilm18_lemma13_pinned_to_matCircuit_build`):**
Translates every `PinnedCircuit3 F m` of size `s` into an `m × m` matrix-ring circuit
`MatCircuit F m (m ^ 3)` of size `s + 1` (one matrix gate per pinned gate plus one final sum). -/
def cilm18_lemma13_pinned_to_matCircuit_build {F : Type*} [Semiring F] {m : Nat}
    (P : PinnedCircuit3 F m) : MatCircuit F m (m ^ 3) where
  size := P.size + 1
  gates k :=
    if hk : k.val < P.size then
      match P.gate ⟨k.val, hk⟩ with
      | .const c => .leaf (fun i j => if i = j then .const c else .const 0)
      | .zero _ => .leaf (fun _ _ => .const 0)
      | .var a j => .leaf (varLeafMat m (yIdx m a j))
      | .add _ a b => .add a b
      | .mul _ a b => .mul a b
    else
      .add ⟨P.outEmpty.val, by have := k.isLt; have := P.outEmpty.isLt; omega⟩
           ⟨P.outSpan.val, by have := k.isLt; have := P.outSpan.isLt; omega⟩
  out := ⟨P.size, Nat.lt_succ_self P.size⟩

/-- **`Lemma 13` (`cilm18_lemma13_pinned_to_matCircuit`):**
Over EVERY `[CommSemiring F]` and `0 < m`, `cilm18_lemma13_pinned_to_matCircuit_build P` has size
`P.size + 1`, its `k`-th gate evaluates to `decodeMat m (phiMat hm (P.gtype k) (P.evalGate k))`,
and whenever `P.evalOut` is 3-aligned, its `(0, 0)` output entry equals `decodePoly3 m P.evalOut`. -/
theorem cilm18_lemma13_pinned_to_matCircuit {F : Type*} [CommSemiring F] {m : Nat}
    (hm : 0 < m) (P : PinnedCircuit3 F m) (_hf : IsAligned3Poly P.evalOut) :
    let M := cilm18_lemma13_pinned_to_matCircuit_build P
    M.size = P.size + 1 ∧
    M.evalOut ⟨0, hm⟩ ⟨0, hm⟩ = decodePoly3 m P.evalOut := by
  set M := cilm18_lemma13_pinned_to_matCircuit_build P
  have hgate_eval : ∀ (k : Nat) (hk : k < P.size),
      M.evalGate ⟨k, Nat.lt_succ_of_lt hk⟩ =
        decodeMat m (phiMat hm (P.gtype ⟨k, hk⟩) (P.evalGate ⟨k, hk⟩)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        unfold MatCircuit.evalGate
        rw [MatCircuit.evalGateAux_unfold M k (Nat.lt_succ_of_lt hk)]
        have hmg : M.gates ⟨k, Nat.lt_succ_of_lt hk⟩ =
            match P.gate ⟨k, hk⟩ with
            | .const c => .leaf (fun i j => if i = j then .const c else .const 0)
            | .zero _ => .leaf (fun _ _ => .const 0)
            | .var a j => .leaf (varLeafMat m (yIdx m a j))
            | .add _ a b => .add a b
            | .mul _ a b => .mul a b := by
          dsimp only [M, cilm18_lemma13_pinned_to_matCircuit_build]
          simp only [hk, ↓reduceDIte]
          cases P.gate ⟨k, hk⟩ <;> rfl
        rw [hmg]
        cases hpg : P.gate ⟨k, hk⟩ with
        | const c =>
            dsimp only
            have hpt : P.gtype ⟨k, hk⟩ = .empty := by
              simp [PinnedTape3.gtype, hpg, PinnedGate3.pinType]
            have hpe : P.evalGate ⟨k, hk⟩ = ncConst c := by
              unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hpg]
            rw [hpt, hpe]
            funext i j
            rw [decodeMat_phiMat_const hm c i j]
            simp only [Matrix.of_apply]
            split_ifs <;> simp [evalAtomEntry, ncConst]
        | zero t =>
            dsimp only
            have hpt : P.gtype ⟨k, hk⟩ = t := by
              simp [PinnedTape3.gtype, hpg, PinnedGate3.pinType]
            have hpe : P.evalGate ⟨k, hk⟩ = 0 := by
              unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hpg]
            rw [hpt, hpe]
            funext i j
            cases t with
            | empty =>
                simp only [Matrix.of_apply, evalAtomEntry, decodeMat, phiMat, ncCoeff_zero]
                split_ifs <;> simp [ncConst]
            | span a b =>
                simp [Matrix.of_apply, evalAtomEntry, decodeMat, phiMat, ncConst]
        | var a j =>
            dsimp only
            have hpt : P.gtype ⟨k, hk⟩ = .span a a := by
              simp [PinnedTape3.gtype, hpg, PinnedGate3.pinType]
            have hpe : P.evalGate ⟨k, hk⟩ = ncVar F (yIdx m a j) := by
              unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hpg]
            rw [hpt, hpe]
            simpa [yLayer_yIdx] using eval_varLeafMat (F := F) hm (yIdx m a j)
        | add t a b =>
            dsimp only
            have hwt := P.wellTyped ⟨k, hk⟩
            rw [hpg] at hwt
            have hta : P.gtype ⟨a.val, Nat.lt_trans a.isLt hk⟩ = P.gtype ⟨k, hk⟩ := by
              simp only [PinnedTape3.gtype, hpg, PinnedGate3.pinType]; exact hwt.1
            have htb : P.gtype ⟨b.val, Nat.lt_trans b.isLt hk⟩ = P.gtype ⟨k, hk⟩ := by
              simp only [PinnedTape3.gtype, hpg, PinnedGate3.pinType]; exact hwt.2
            have hpe : P.evalGate ⟨k, hk⟩ =
                P.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ +
                  P.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by
              unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hpg]
            have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
            have ihb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
            change M.evalGate ⟨a.val, Nat.lt_succ_of_lt (Nat.lt_trans a.isLt hk)⟩ +
                M.evalGate ⟨b.val, Nat.lt_succ_of_lt (Nat.lt_trans b.isLt hk)⟩ = _
            rw [iha, ihb, hta, htb, ← decodeMat_add, ← phiMat_add, hpe]
        | mul t a b =>
            dsimp only
            have hcompat : PinMulCompat (P.gtype ⟨a.val, Nat.lt_trans a.isLt hk⟩)
                (P.gtype ⟨b.val, Nat.lt_trans b.isLt hk⟩) t := by
              have hwt := P.wellTyped ⟨k, hk⟩
              rw [hpg] at hwt; exact hwt
            have hpt : P.gtype ⟨k, hk⟩ = t := by
              simp [PinnedTape3.gtype, hpg, PinnedGate3.pinType]
            have hpe : P.evalGate ⟨k, hk⟩ =
                P.evalGate ⟨a.val, Nat.lt_trans a.isLt hk⟩ *
                  P.evalGate ⟨b.val, Nat.lt_trans b.isLt hk⟩ := by
              unfold PinnedTape3.evalGate; rw [PinnedTape3.evalGateAux]; simp [hpg]
            have iha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
            have ihb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
            change M.evalGate ⟨a.val, Nat.lt_succ_of_lt (Nat.lt_trans a.isLt hk)⟩ *
                M.evalGate ⟨b.val, Nat.lt_succ_of_lt (Nat.lt_trans b.isLt hk)⟩ = _
            rw [iha, ihb, ← decodeMat_mul_of_isAligned3 m
              (phiMat_isAligned3 hm (P.toPinnedTape3.evalGate_isPinned3 _))
              (phiMat_isAligned3 hm (P.toPinnedTape3.evalGate_isPinned3 _))]
            rw [← phiMat_mul hm hcompat (P.toPinnedTape3.evalGate_isPinned3 _)
              (P.toPinnedTape3.evalGate_isPinned3 _), hpt, hpe]
  refine ⟨rfl, ?_⟩
  unfold MatCircuit.evalOut MatCircuit.evalGate
  have hout : M.out = ⟨P.size, Nat.lt_succ_self P.size⟩ := rfl
  rw [hout, MatCircuit.evalGateAux_unfold M P.size (Nat.lt_succ_self P.size)]
  have hmg : M.gates ⟨P.size, Nat.lt_succ_self P.size⟩ =
      .add ⟨P.outEmpty.val, P.outEmpty.isLt⟩ ⟨P.outSpan.val, P.outSpan.isLt⟩ := by
    simp [M, cilm18_lemma13_pinned_to_matCircuit_build]
  rw [hmg]
  dsimp only
  change (M.evalGate ⟨P.outEmpty.val, Nat.lt_succ_of_lt P.outEmpty.isLt⟩ +
      M.evalGate ⟨P.outSpan.val, Nat.lt_succ_of_lt P.outSpan.isLt⟩) ⟨0, hm⟩ ⟨0, hm⟩ = _
  rw [hgate_eval P.outEmpty.val P.outEmpty.isLt, hgate_eval P.outSpan.val P.outSpan.isLt]
  change (decodeMat m (phiMat hm (P.gtype P.outEmpty) (P.evalGate P.outEmpty)) +
      decodeMat m (phiMat hm (P.gtype P.outSpan) (P.evalGate P.outSpan))) ⟨0, hm⟩ ⟨0, hm⟩ = _
  simp only [PinnedTape3.gtype]
  rw [P.outEmpty_type, P.outSpan_type, ← decodeMat_add]
  simp only [decodeMat, Matrix.of_apply, Matrix.add_apply, phiMat, ↓reduceIte, lambdaOp, rhoOp,
    deltaZero, one_smul]
  have h1 : ncConst (ncCoeff [] (P.evalGate P.outEmpty)) = P.evalGate P.outEmpty := by
    symm
    have hp := P.toPinnedTape3.evalGate_isPinned3 P.outEmpty
    simp only [PinnedTape3.gtype] at hp
    rw [P.outEmpty_type] at hp
    exact eq_ncConst_of_isPinned3_empty hp
  rw [h1]
  rfl

/-! ## Section 3: Order-Preserving `BilinMatMulScheme`, `[CILM18-E4]`, Naive & Zero-Padded Strassen -/

/-- An order-preserving rank-`R` bilinear algorithm for `b × b` matrix multiplication over a
commutative semiring `F`:
`(X * Y)_{i, j} = ∑_{t : Fin R} W t i j • ((∑_{p, q} U t p q • X p q) * (∑_{r, s} V t r s • Y r s))`
holds over EVERY non-commutative `F`-algebra `A` because elements of `X` always stay strictly to
the left of elements of `Y` (repairing `[CILM18-E4]`). -/
structure BilinMatMulScheme (F : Type*) [CommSemiring F] (b R : Nat) : Type _ where
  /- Left linear-form scalar coefficients `U_t(p, q)`. -/
  U : Fin R → Matrix (Fin b) (Fin b) F
  /- Right linear-form scalar coefficients `V_t(r, s)`. -/
  V : Fin R → Matrix (Fin b) (Fin b) F
  /- Output recombination scalar coefficients `W_t(i, j)`. -/
  W : Fin R → Matrix (Fin b) (Fin b) F
  /- Pure scalar tensor identity guaranteeing correctness over every non-commutative `F`-algebra. -/
  coeff_eq : ∀ (i j p q r s : Fin b),
    ∑ t : Fin R, W t i j * U t p q * V t r s =
      if p = i ∧ q = r ∧ s = j then 1 else 0

/-- Evaluates a `BilinMatMulScheme F b R` on `b × b` matrices over ANY (possibly non-commutative)
`F`-algebra `A`. -/
def BilinMatMulScheme.evalAlg {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {b R : Nat} (S : BilinMatMulScheme F b R)
    (X Y : Matrix (Fin b) (Fin b) A) : Matrix (Fin b) (Fin b) A :=
  Matrix.of fun i j =>
    ∑ t : Fin R, (S.W t i j) •
      ((∑ p : Fin b, ∑ q : Fin b, (S.U t p q) • X p q) *
       (∑ r : Fin b, ∑ s : Fin b, (S.V t r s) • Y r s))

/-- **Order-Preserving Bilinear Matrix-Multiplication Correctness (`BilinMatMulScheme.evalAlg_eq_mul`):**
Over EVERY non-commutative `F`-algebra `A` (in particular `NCPoly F n` and block matrices over
`NCPoly F n`), `S.evalAlg X Y = X * Y` without ever commuting elements of `A`. -/
theorem BilinMatMulScheme.evalAlg_eq_mul {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    {b R : Nat} (S : BilinMatMulScheme F b R) (X Y : Matrix (Fin b) (Fin b) A) :
    S.evalAlg X Y = X * Y := by
  ext i j
  simp only [BilinMatMulScheme.evalAlg, Matrix.of_apply, Matrix.mul_apply]
  have hexpand : ∀ t : Fin R,
      (S.W t i j) • ((∑ p : Fin b, ∑ q : Fin b, (S.U t p q) • X p q) *
        (∑ r : Fin b, ∑ s : Fin b, (S.V t r s) • Y r s)) =
      ∑ p : Fin b, ∑ q : Fin b, ∑ r : Fin b, ∑ s : Fin b,
        (S.W t i j * S.U t p q * S.V t r s) • (X p q * Y r s) := by
    intro t
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_assoc]
  simp_rw [hexpand]
  -- Move `∑ t` inside all four matrix-index sums:
  rw [Finset.sum_comm]
  have hswap1 : ∀ p : Fin b,
      (∑ t : Fin R, ∑ q : Fin b, ∑ r : Fin b, ∑ s : Fin b,
          (S.W t i j * S.U t p q * S.V t r s) • (X p q * Y r s)) =
        ∑ q : Fin b, ∑ r : Fin b, ∑ s : Fin b,
          (∑ t : Fin R, S.W t i j * S.U t p q * S.V t r s) • (X p q * Y r s) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_smul]
  simp_rw [hswap1, S.coeff_eq]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hne
      apply Finset.sum_eq_zero; intro s _; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p _ hne
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro s _
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact equivalence between `BilinMatMulScheme F b R` and
`HK71BilinearTensorRankCore.HasBilinearDecomp (matMulTensor F b b b) R`. -/
theorem bilinMatMulScheme_iff_hasBilinearDecomp {F : Type*} [CommSemiring F] (b R : Nat) :
    Nonempty (BilinMatMulScheme F b R) ↔ HasBilinearDecomp (matMulTensor F b b b) R := by
  constructor
  · rintro ⟨S⟩
    refine ⟨fun t idx => S.U t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
      fun t idx => S.V t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
      fun t idx => S.W t (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_⟩
    intro idxA idxB idxC
    set pA := finProdFinEquiv.symm idxA
    set pB := finProdFinEquiv.symm idxB
    set pC := finProdFinEquiv.symm idxC
    have hcoeff := S.coeff_eq pC.1 pC.2 pA.1 pA.2 pB.1 pB.2
    simp only [matMulTensor]
    have hcomm : (∑ t : Fin R, S.U t pA.1 pA.2 * S.V t pB.1 pB.2 * S.W t pC.1 pC.2) =
        ∑ t : Fin R, S.W t pC.1 pC.2 * S.U t pA.1 pA.2 * S.V t pB.1 pB.2 := by
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hcomm, hcoeff]
  · rintro ⟨u, v, w, hdecomp⟩
    refine ⟨⟨fun t p q => u t (finProdFinEquiv (p, q)),
      fun t r s => v t (finProdFinEquiv (r, s)),
      fun t i j => w t (finProdFinEquiv (i, j)), fun i j p q r s => ?_⟩⟩
    have h := hdecomp (finProdFinEquiv (p, q)) (finProdFinEquiv (r, s)) (finProdFinEquiv (i, j))
    simp only [matMulTensor, Equiv.symm_apply_apply] at h
    have hcomm : (∑ t : Fin R, w t (finProdFinEquiv (i, j)) *
          u t (finProdFinEquiv (p, q)) * v t (finProdFinEquiv (r, s))) =
        ∑ t : Fin R, u t (finProdFinEquiv (p, q)) *
          v t (finProdFinEquiv (r, s)) * w t (finProdFinEquiv (i, j)) := by
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hcomm, ← h]

/-- **Counterexample `[CILM18-E4]` (`cilm18_E4_noncomm_swap_counterexample`):**
Over EVERY nontrivial commutative semiring `F`, a non-order-preserving `2 × 2` multiplication
algorithm that swaps even a single product `A 0 1 * B 1 0 ↦ B 1 0 * A 0 1` agrees with `A * B`
over commutative rings yet FAILS on `NCPoly F 2`. -/
theorem cilm18_E4_noncomm_swap_counterexample {F : Type*} [CommSemiring F] [Nontrivial F] :
    let x0 : NCPoly F 2 := ncVar F 0
    let x1 : NCPoly F 2 := ncVar F 1
    let A : Matrix (Fin 2) (Fin 2) (NCPoly F 2) := !![0, x0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) (NCPoly F 2) := !![0, 0; x1, 0]
    (A * B) 0 0 ≠ A 0 0 * B 0 0 + B 1 0 * A 0 1 := by
  intro x0 x1 A B heq
  have hc := congrArg (ncCoeff [0, 1]) heq
  have hl : ncCoeff [0, 1] ((A * B) 0 0) = (1 : F) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, A, B, x0, x1, ncVar,
      Nisan91NonCommABPCore.ncMonomial_mul_ncMonomial]
  have hr : ncCoeff [0, 1] (A 0 0 * B 0 0 + B 1 0 * A 0 1) = (0 : F) := by
    have hne : ([1, 0] : List (Fin 2)) ≠ [0, 1] := by decide
    simp [A, B, x0, x1, ncVar, Nisan91NonCommABPCore.ncMonomial_mul_ncMonomial, hne]
  rw [hl, hr] at hc
  exact one_ne_zero hc

/-- Unconditional naive `2 × 2` bilinear matrix-multiplication scheme (`R = 8`) over ANY
`[CommSemiring F]` (including `F = Nat`). -/
def naiveMatMulScheme (F : Type*) [CommSemiring F] : BilinMatMulScheme F 2 8 where
  U t p q := if t.val = 4 * p.val + 2 * q.val ∨ t.val = 4 * p.val + 2 * q.val + 1 then 1 else 0
  V t r s := if (t.val / 2) % 2 = r.val ∧ t.val % 2 = s.val then 1 else 0
  W t i j := if t.val / 4 = i.val ∧ t.val % 2 = j.val then 1 else 0
  coeff_eq i j p q r s := by
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
      simp [Fin.sum_univ_eight]

/-- Unconditional Strassen `2 × 2` rank-7 bilinear matrix-multiplication scheme (`R = 7`) over ANY
`[CommRing F]` (every field of characteristic `0, 2, 3, 5, p`), directly reusing
`HK71StrassenRank7UpperCore.strassenLeftMat`, `strassenMidMat`, `strassenRightMat`. -/
def strassenMatMulScheme (F : Type*) [CommRing F] : BilinMatMulScheme F 2 7 where
  U := strassenLeftMat F
  V := strassenMidMat F
  W := strassenRightMat F
  coeff_eq i j p q r s := by
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
      simp [strassenLeftMat, strassenMidMat, strassenRightMat, Fin.sum_univ_seven]

/-- Specialized `NCTape.push` evaluation for a `.const` gate at index `⟨T.size, _⟩`. -/
private theorem ncTape_push_const {F : Type*} [Semiring F] {n : Nat} (T : NCTape F n) (c : F) :
    (T.push (.const c)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ = ncConst c :=
  T.push_evalGate_last (.const c)

/-- Specialized `NCTape.push` evaluation for a `.var` gate at index `⟨T.size, _⟩`. -/
private theorem ncTape_push_var {F : Type*} [Semiring F] {n : Nat} (T : NCTape F n) (x : Fin n) :
    (T.push (.var x)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ = ncVar F x :=
  T.push_evalGate_last (.var x)

/-- Specialized `NCTape.push` evaluation for an `.add` gate at index `⟨T.size, _⟩`. -/
private theorem ncTape_push_add {F : Type*} [Semiring F] {n : Nat} (T : NCTape F n)
    (a b : Fin T.size) :
    (T.push (.add a b)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ =
      T.evalGate a + T.evalGate b :=
  T.push_evalGate_last (.add a b)

/-- Specialized `NCTape.push` evaluation for a `.mul` gate at index `⟨T.size, _⟩`. -/
private theorem ncTape_push_mul {F : Type*} [Semiring F] {n : Nat} (T : NCTape F n)
    (a b : Fin T.size) :
    (T.push (.mul a b)).evalGate ⟨T.size, Nat.lt_succ_self T.size⟩ =
      T.evalGate a * T.evalGate b :=
  T.push_evalGate_last (.mul a b)

/- Generic finite-table emitter on `NCTape F n`: pushes wires for all `idx : Fin N` using at most
`N * K` gates while preserving all earlier wires of `T_base`. -/
private noncomputable def pushNCTable {F : Type*} [Semiring F] {n : Nat}
    (T_base : NCTape F n) (N K : Nat) (val : Fin N → NCPoly F n)
    (emit : ∀ (T0 : NCTape F n) (hble : T_base.size ≤ T0.size)
        (_hbpres : ∀ x : Fin T_base.size,
          T0.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble⟩ = T_base.evalGate x)
        (idx : Fin N),
      Σ' (T' : NCTape F n) (w : Fin T'.size) (_hsz : T'.size ≤ T0.size + K)
        (hle : T0.size ≤ T'.size),
        (∀ v : Fin T0.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T0.evalGate v) ∧
        T'.evalGate w = val idx)
    (T : NCTape F n) (hbleT : T_base.size ≤ T.size)
    (hbpresT : ∀ x : Fin T_base.size,
      T.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hbleT⟩ = T_base.evalGate x) :
    ∀ (k : Nat) (_hk : k ≤ N),
      Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + k * K) (hle : T.size ≤ T'.size)
        (wire : Fin k → Fin T'.size),
        (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
        (∀ idx : Fin k, T'.evalGate (wire idx) = val ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt _hk⟩)
  | 0, _ => ⟨T, by simp, le_rfl, fun idx => Fin.elim0 idx, fun _ => rfl, fun idx => Fin.elim0 idx⟩
  | k + 1, hk => by
      have hk_lt : k < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨T1, hsz1, hle1, wire1, hpres1, hev1⟩ :=
        pushNCTable T_base N K val emit T hbleT hbpresT k (Nat.le_of_lt hk_lt)
      have hble1 : T_base.size ≤ T1.size := le_trans hbleT hle1
      have hbpres1 : ∀ x : Fin T_base.size,
          T1.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble1⟩ = T_base.evalGate x := fun x =>
        (hpres1 ⟨x.val, Nat.lt_of_lt_of_le x.isLt hbleT⟩).trans (hbpresT x)
      obtain ⟨T2, wk, hsz2, hle2, hpres2, hevk⟩ := emit T1 hble1 hbpres1 ⟨k, hk_lt⟩
      have hsz_out : T2.size ≤ T.size + (k + 1) * K := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hle_out : T.size ≤ T2.size := le_trans hle1 hle2
      let wire2 : Fin (k + 1) → Fin T2.size := fun idx =>
        if hi : idx.val < k then
          ⟨(wire1 ⟨idx.val, hi⟩).val, Nat.lt_of_lt_of_le (wire1 ⟨idx.val, hi⟩).isLt hle2⟩
        else wk
      refine ⟨T2, hsz_out, hle_out, wire2, ?_, ?_⟩
      · intro v
        exact (hpres2 ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1⟩).trans (hpres1 v)
      · intro idx
        dsimp only [wire2]
        by_cases hi : idx.val < k
        · simp only [hi, ↓reduceDIte]
          exact (hpres2 (wire1 ⟨idx.val, hi⟩)).trans (hev1 ⟨idx.val, hi⟩)
        · have hik : idx.val = k := by omega
          simp only [hi, ↓reduceDIte]
          have hfeq : (⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hk⟩ : Fin N) = ⟨k, hk_lt⟩ :=
            Fin.ext hik
          rw [hfeq]; exact hevk

/-- Evaluates a `d × d` wire grid on `T : NCTape F n` to a `Matrix (Fin d) (Fin d) (NCPoly F n)`. -/
noncomputable def evalWireMat {F : Type*} [Semiring F] {n d : Nat}
    (T : NCTape F n) (W : Fin d → Fin d → Fin T.size) :
    Matrix (Fin d) (Fin d) (NCPoly F n) :=
  Matrix.of fun i j => T.evalGate (W i j)

/-- Lifts a wire grid from `T` to any larger tape `T'`. -/
def liftWireMat {F : Type*} {n d : Nat} {T T' : NCTape F n} (hle : T.size ≤ T'.size)
    (W : Fin d → Fin d → Fin T.size) : Fin d → Fin d → Fin T'.size :=
  fun i j => ⟨(W i j).val, Nat.lt_of_lt_of_le (W i j).isLt hle⟩

/-- `evalWireMat` is invariant under tape extensions preserving earlier gates. -/
private theorem evalWireMat_lift {F : Type*} [Semiring F] {n d : Nat} {T T' : NCTape F n}
    (hle : T.size ≤ T'.size)
    (hpres : ∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v)
    (W : Fin d → Fin d → Fin T.size) :
    evalWireMat T' (liftWireMat hle W) = evalWireMat T W := by
  funext i j; exact hpres (W i j)

/- Pushes a `d × d` wire matrix onto `T` given an entrywise emitter using at most `K` gates/entry. -/
private noncomputable def pushMatGrid {F : Type*} [Semiring F] {n d : Nat}
    (T : NCTape F n) (K : Nat) (val : Matrix (Fin d) (Fin d) (NCPoly F n))
    (emit : ∀ (T0 : NCTape F n) (hble : T.size ≤ T0.size)
        (_hbpres : ∀ x : Fin T.size,
          T0.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble⟩ = T.evalGate x)
        (i j : Fin d),
      Σ' (T' : NCTape F n) (w : Fin T'.size) (_hsz : T'.size ≤ T0.size + K)
        (hle : T0.size ≤ T'.size),
        (∀ v : Fin T0.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T0.evalGate v) ∧
        T'.evalGate w = val i j) :
    Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + d * d * K) (hle : T.size ≤ T'.size)
      (W : Fin d → Fin d → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = val := by
  let val1 : Fin (d * d) → NCPoly F n := fun idx =>
    val (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  obtain ⟨T', hsz, hle, wire, hpres, hev⟩ :=
    pushNCTable T (d * d) K val1
      (fun T0 hble hbpres idx =>
        emit T0 hble hbpres (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
      T le_rfl (fun _ => rfl) (d * d) le_rfl
  refine ⟨T', hsz, hle, fun i j => wire (finProdFinEquiv (i, j)), hpres, ?_⟩
  funext i j
  have h := hev (finProdFinEquiv (i, j))
  dsimp only [evalWireMat, Matrix.of_apply, val1] at h ⊢
  rw [Equiv.symm_apply_apply] at h
  exact h

/- Pushes an atomic `d × d` leaf matrix onto `NCTape F n` in at most `d * d` gates. -/
private noncomputable def pushMatLeaf {F : Type*} [Semiring F] {n d : Nat}
    (T : NCTape F n) (A : Fin d → Fin d → AtomEntry F n) :
    Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + d * d) (hle : T.size ≤ T'.size)
      (W : Fin d → Fin d → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = Matrix.of fun i j => evalAtomEntry (A i j) := by
  have res := pushMatGrid T 1 (Matrix.of fun i j => evalAtomEntry (A i j)) (fun T0 _ _ i j =>
    match hA : A i j with
    | .const c =>
        ⟨T0.push (.const c), ⟨T0.size, Nat.lt_succ_self T0.size⟩, le_rfl, Nat.le_succ T0.size,
          fun v => T0.push_evalGate_castSucc _ v,
          by rw [ncTape_push_const]; simp [evalAtomEntry, hA]⟩
    | .var x =>
        ⟨T0.push (.var x), ⟨T0.size, Nat.lt_succ_self T0.size⟩, le_rfl, Nat.le_succ T0.size,
          fun v => T0.push_evalGate_castSucc _ v,
          by rw [ncTape_push_var]; simp [evalAtomEntry, hA]⟩)
  obtain ⟨T', hsz, hle, W, hpres, hev⟩ := res
  exact ⟨T', by simpa using hsz, hle, W, hpres, hev⟩

/- Pushes `A + B` for two `d × d` wire matrices onto `NCTape F n` in at most `d * d` gates. -/
private noncomputable def pushMatAdd {F : Type*} [Semiring F] {n d : Nat}
    (T : NCTape F n) (A B : Fin d → Fin d → Fin T.size) :
    Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + d * d) (hle : T.size ≤ T'.size)
      (W : Fin d → Fin d → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = evalWireMat T A + evalWireMat T B := by
  have res := pushMatGrid T 1 (evalWireMat T A + evalWireMat T B) (fun T0 hble hbpres i j => by
    let wa : Fin T0.size := ⟨(A i j).val, Nat.lt_of_lt_of_le (A i j).isLt hble⟩
    let wb : Fin T0.size := ⟨(B i j).val, Nat.lt_of_lt_of_le (B i j).isLt hble⟩
    refine ⟨T0.push (.add wa wb), ⟨T0.size, Nat.lt_succ_self T0.size⟩, le_rfl, Nat.le_succ T0.size,
      fun v => T0.push_evalGate_castSucc _ v, ?_⟩
    rw [ncTape_push_add, hbpres (A i j), hbpres (B i j)]
    rfl)
  obtain ⟨T', hsz, hle, W, hpres, hev⟩ := res
  exact ⟨T', by simpa using hsz, hle, W, hpres, hev⟩

/- Pushes `A - B` for two `d × d` wire matrices onto `NCTape F n` over `[Ring F]` using a shared
`negOne` wire (`T.evalGate negOne = ncConst (-1)`) in at most `2 * d * d` gates. -/
private noncomputable def pushMatSub {F : Type*} [Ring F] {n d : Nat}
    (T : NCTape F n) (negOne : Fin T.size) (hneg : T.evalGate negOne = ncConst (-1))
    (A B : Fin d → Fin d → Fin T.size) :
    Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + 2 * (d * d)) (hle : T.size ≤ T'.size)
      (W : Fin d → Fin d → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = evalWireMat T A - evalWireMat T B := by
  have res := pushMatGrid T 2 (evalWireMat T A - evalWireMat T B) (fun T0 hble hbpres i j => by
    let wn : Fin T0.size := ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hble⟩
    let wb : Fin T0.size := ⟨(B i j).val, Nat.lt_of_lt_of_le (B i j).isLt hble⟩
    let T1 := T0.push (.mul wn wb)
    let wnb : Fin T1.size := ⟨T0.size, Nat.lt_succ_self T0.size⟩
    let wa1 : Fin T1.size := ⟨(A i j).val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (A i j).isLt hble)⟩
    let T2 := T1.push (.add wa1 wnb)
    refine ⟨T2, ⟨T1.size, Nat.lt_succ_self T1.size⟩,
      by simp only [T2, T1, NCTape.push]; omega, by simp only [T2, T1, NCTape.push]; omega, ?_, ?_⟩
    · intro v
      exact (T1.push_evalGate_castSucc _ ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩).trans
        (T0.push_evalGate_castSucc _ v)
    · dsimp only [T2]
      rw [ncTape_push_add]
      have ha : T1.evalGate wa1 = T.evalGate (A i j) :=
        (T0.push_evalGate_castSucc _ ⟨(A i j).val, Nat.lt_of_lt_of_le (A i j).isLt hble⟩).trans
          (hbpres (A i j))
      have hnb : T1.evalGate wnb = -T.evalGate (B i j) := by
        dsimp only [T1, wnb]
        rw [ncTape_push_mul, hbpres negOne, hneg, hbpres (B i j)]
        have h1 : ncConst (-1 : F) * T.evalGate (B i j) = -(T.evalGate (B i j)) := by
          apply ncCoeff_ext; intro w
          rw [ncCoeff_mul, ncCoeff_neg]
          rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ w.length⟩]
          · simp [ncCoeff_ncConst]
          · intro k _ hne
            have htk : w.take k.val ≠ [] := by
              intro h; have hl := congrArg List.length h
              rw [List.length_take, List.length_nil] at hl
              have hlt := k.isLt; have hk0 : k.val = 0 := by omega
              exact hne (Fin.ext hk0)
            simp [ncCoeff_ncConst, htk]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact h1
      rw [ha, hnb, ← sub_eq_add_neg]; rfl)
  obtain ⟨T', hsz, hle, W, hpres, hev⟩ := res
  exact ⟨T', by rw [Nat.mul_comm 2]; exact hsz, hle, W, hpres, hev⟩

/-- Exact gate-count recurrence for `pushStrassenPow2`:
`strassenGateCount 0 = 1`, `strassenGateCount (k + 1) = 7 * strassenGateCount k + 24 * (2 ^ k) ^ 2`. -/
def strassenGateCount : Nat → Nat
  | 0 => 1
  | k + 1 => 7 * strassenGateCount k + 24 * (2 ^ k) ^ 2

/-- Closed-form binary `NCGate` bound for recursive Strassen:
`strassenGateCount k + 8 * 4 ^ k = 9 * 7 ^ k` (so `strassenGateCount k ≤ 9 * 7 ^ k`),
matching `HK71StrassenRank7UpperCore.strassenPow2_totalOps_le` (`≤ 7 * 7 ^ k` algebraic ops). -/
theorem strassenGateCount_closed (k : Nat) :
    strassenGateCount k + 8 * 4 ^ k = 9 * 7 ^ k := by
  induction k with
  | zero => simp [strassenGateCount]
  | succ k ih =>
      simp only [strassenGateCount]
      have h4 : (2 ^ k) ^ 2 = 4 ^ k := by
        rw [← Nat.pow_mul, Nat.mul_comm k 2, Nat.pow_mul]
      rw [h4]
      have hp4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hp7 : 7 ^ (k + 1) = 7 * 7 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp4, hp7]; omega

/- Helper emitting the 10 Strassen input sums/differences (`S1..S10`) on `NCTape F n` in at most
`14 * (2 ^ k * 2 ^ k)` gates. -/
private noncomputable def pushStrassenInputs {F : Type*} [Ring F] {n k : Nat}
    (T : NCTape F n) (negOne : Fin T.size) (hneg : T.evalGate negOne = ncConst (-1))
    (a b : Fin 2 → Fin 2 → Fin (2 ^ k) → Fin (2 ^ k) → Fin T.size) :
    Σ' (T10 : NCTape F n) (_hsz : T10.size ≤ T.size + 14 * (2 ^ k * 2 ^ k))
      (hle : T.size ≤ T10.size)
      (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : Fin (2 ^ k) → Fin (2 ^ k) → Fin T10.size),
      (∀ v : Fin T.size, T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T10 S1 = evalWireMat T (a 0 0) + evalWireMat T (a 1 1) ∧
      evalWireMat T10 S2 = evalWireMat T (b 0 0) + evalWireMat T (b 1 1) ∧
      evalWireMat T10 S3 = evalWireMat T (a 1 0) + evalWireMat T (a 1 1) ∧
      evalWireMat T10 S4 = evalWireMat T (b 0 1) - evalWireMat T (b 1 1) ∧
      evalWireMat T10 S5 = evalWireMat T (b 1 0) - evalWireMat T (b 0 0) ∧
      evalWireMat T10 S6 = evalWireMat T (a 0 0) + evalWireMat T (a 0 1) ∧
      evalWireMat T10 S7 = evalWireMat T (a 1 0) - evalWireMat T (a 0 0) ∧
      evalWireMat T10 S8 = evalWireMat T (b 0 0) + evalWireMat T (b 0 1) ∧
      evalWireMat T10 S9 = evalWireMat T (a 0 1) - evalWireMat T (a 1 1) ∧
      evalWireMat T10 S10 = evalWireMat T (b 1 0) + evalWireMat T (b 1 1) := by
  obtain ⟨T1, hsz1, hle1, S1, hp1, evS1⟩ := pushMatAdd T (a 0 0) (a 1 1)
  obtain ⟨T2, hsz2, hle2, S2, hp2, evS2⟩ :=
    pushMatAdd T1 (liftWireMat hle1 (b 0 0)) (liftWireMat hle1 (b 1 1))
  have hle02 := le_trans hle1 hle2
  have hp02 : ∀ v : Fin T.size,
      T2.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle02⟩ = T.evalGate v :=
    fun v => (hp2 _).trans (hp1 v)
  obtain ⟨T3, hsz3, hle3, S3, hp3, evS3⟩ :=
    pushMatAdd T2 (liftWireMat hle02 (a 1 0)) (liftWireMat hle02 (a 1 1))
  have hle03 := le_trans hle02 hle3
  have hp03 : ∀ v : Fin T.size,
      T3.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle03⟩ = T.evalGate v :=
    fun v => (hp3 _).trans (hp02 v)
  obtain ⟨T4, hsz4, hle4, S4, hp4, evS4⟩ :=
    pushMatSub T3 ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle03⟩
      ((hp03 negOne).trans hneg)
      (liftWireMat hle03 (b 0 1)) (liftWireMat hle03 (b 1 1))
  have hle04 := le_trans hle03 hle4
  have hp04 : ∀ v : Fin T.size,
      T4.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle04⟩ = T.evalGate v :=
    fun v => (hp4 _).trans (hp03 v)
  obtain ⟨T5, hsz5, hle5, S5, hp5, evS5⟩ :=
    pushMatSub T4 ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle04⟩
      ((hp04 negOne).trans hneg)
      (liftWireMat hle04 (b 1 0)) (liftWireMat hle04 (b 0 0))
  have hle05 := le_trans hle04 hle5
  have hp05 : ∀ v : Fin T.size,
      T5.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle05⟩ = T.evalGate v :=
    fun v => (hp5 _).trans (hp04 v)
  obtain ⟨T6, hsz6, hle6, S6, hp6, evS6⟩ :=
    pushMatAdd T5 (liftWireMat hle05 (a 0 0)) (liftWireMat hle05 (a 0 1))
  have hle06 := le_trans hle05 hle6
  have hp06 : ∀ v : Fin T.size,
      T6.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle06⟩ = T.evalGate v :=
    fun v => (hp6 _).trans (hp05 v)
  obtain ⟨T7, hsz7, hle7, S7, hp7, evS7⟩ :=
    pushMatSub T6 ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle06⟩
      ((hp06 negOne).trans hneg)
      (liftWireMat hle06 (a 1 0)) (liftWireMat hle06 (a 0 0))
  have hle07 := le_trans hle06 hle7
  have hp07 : ∀ v : Fin T.size,
      T7.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle07⟩ = T.evalGate v :=
    fun v => (hp7 _).trans (hp06 v)
  obtain ⟨T8, hsz8, hle8, S8, hp8, evS8⟩ :=
    pushMatAdd T7 (liftWireMat hle07 (b 0 0)) (liftWireMat hle07 (b 0 1))
  have hle08 := le_trans hle07 hle8
  have hp08 : ∀ v : Fin T.size,
      T8.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle08⟩ = T.evalGate v :=
    fun v => (hp8 _).trans (hp07 v)
  obtain ⟨T9, hsz9, hle9, S9, hp9, evS9⟩ :=
    pushMatSub T8 ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle08⟩
      ((hp08 negOne).trans hneg)
      (liftWireMat hle08 (a 0 1)) (liftWireMat hle08 (a 1 1))
  have hle09 := le_trans hle08 hle9
  have hp09 : ∀ v : Fin T.size,
      T9.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle09⟩ = T.evalGate v :=
    fun v => (hp9 _).trans (hp08 v)
  obtain ⟨T10, hsz10, hle10, S10, hp10, evS10⟩ :=
    pushMatAdd T9 (liftWireMat hle09 (b 1 0)) (liftWireMat hle09 (b 1 1))
  have hle010 := le_trans hle09 hle10
  have hp010 : ∀ v : Fin T.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle010⟩ = T.evalGate v :=
    fun v => (hp10 _).trans (hp09 v)
  have hle8_10 : T8.size ≤ T10.size := le_trans hle9 hle10
  have hle7_10 : T7.size ≤ T10.size := le_trans hle8 hle8_10
  have hle6_10 : T6.size ≤ T10.size := le_trans hle7 hle7_10
  have hle5_10 : T5.size ≤ T10.size := le_trans hle6 hle6_10
  have hle4_10 : T4.size ≤ T10.size := le_trans hle5 hle5_10
  have hle3_10 : T3.size ≤ T10.size := le_trans hle4 hle4_10
  have hle2_10 : T2.size ≤ T10.size := le_trans hle3 hle3_10
  have hle1_10 : T1.size ≤ T10.size := le_trans hle2 hle2_10
  have hp8_10 : ∀ v : Fin T8.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle8_10⟩ = T8.evalGate v :=
    fun v => (hp10 _).trans (hp9 v)
  have hp7_10 : ∀ v : Fin T7.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle7_10⟩ = T7.evalGate v :=
    fun v => (hp8_10 _).trans (hp8 v)
  have hp6_10 : ∀ v : Fin T6.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle6_10⟩ = T6.evalGate v :=
    fun v => (hp7_10 _).trans (hp7 v)
  have hp5_10 : ∀ v : Fin T5.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle5_10⟩ = T5.evalGate v :=
    fun v => (hp6_10 _).trans (hp6 v)
  have hp4_10 : ∀ v : Fin T4.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle4_10⟩ = T4.evalGate v :=
    fun v => (hp5_10 _).trans (hp5 v)
  have hp3_10 : ∀ v : Fin T3.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle3_10⟩ = T3.evalGate v :=
    fun v => (hp4_10 _).trans (hp4 v)
  have hp2_10 : ∀ v : Fin T2.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle2_10⟩ = T2.evalGate v :=
    fun v => (hp3_10 _).trans (hp3 v)
  have hp1_10 : ∀ v : Fin T1.size,
      T10.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1_10⟩ = T1.evalGate v :=
    fun v => (hp2_10 _).trans (hp2 v)
  refine ⟨T10, by omega, hle010,
    liftWireMat hle1_10 S1, liftWireMat hle2_10 S2, liftWireMat hle3_10 S3,
    liftWireMat hle4_10 S4, liftWireMat hle5_10 S5, liftWireMat hle6_10 S6,
    liftWireMat hle7_10 S7, liftWireMat hle8_10 S8, liftWireMat hle10 S9, S10,
    hp010, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalWireMat_lift hle1_10 hp1_10, evS1]
  · rw [evalWireMat_lift hle2_10 hp2_10, evS2, evalWireMat_lift hle1 hp1, evalWireMat_lift hle1 hp1]
  · rw [evalWireMat_lift hle3_10 hp3_10, evS3,
      evalWireMat_lift hle02 hp02, evalWireMat_lift hle02 hp02]
  · rw [evalWireMat_lift hle4_10 hp4_10, evS4,
      evalWireMat_lift hle03 hp03, evalWireMat_lift hle03 hp03]
  · rw [evalWireMat_lift hle5_10 hp5_10, evS5,
      evalWireMat_lift hle04 hp04, evalWireMat_lift hle04 hp04]
  · rw [evalWireMat_lift hle6_10 hp6_10, evS6,
      evalWireMat_lift hle05 hp05, evalWireMat_lift hle05 hp05]
  · rw [evalWireMat_lift hle7_10 hp7_10, evS7,
      evalWireMat_lift hle06 hp06, evalWireMat_lift hle06 hp06]
  · rw [evalWireMat_lift hle8_10 hp8_10, evS8,
      evalWireMat_lift hle07 hp07, evalWireMat_lift hle07 hp07]
  · rw [evalWireMat_lift hle10 hp10, evS9,
      evalWireMat_lift hle08 hp08, evalWireMat_lift hle08 hp08]
  · rw [evS10, evalWireMat_lift hle09 hp09, evalWireMat_lift hle09 hp09]

/- Helper combining the 7 Strassen products (`M0..M6`) into the `2^{k+1} × 2^{k+1}` output wire
matrix on `NCTape F n` in at most `10 * (2 ^ k * 2 ^ k)` gates. -/
private noncomputable def pushStrassenCombine {F : Type*} [Ring F] {n k : Nat}
    (T : NCTape F n) (negOne : Fin T.size) (hneg : T.evalGate negOne = ncConst (-1))
    (M0 M1 M2 M3 M4 M5 M6 : Fin (2 ^ k) → Fin (2 ^ k) → Fin T.size) :
    Σ' (C8T : NCTape F n) (_hsz : C8T.size ≤ T.size + 10 * (2 ^ k * 2 ^ k))
      (hle : T.size ≤ C8T.size)
      (W : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → Fin C8T.size),
      (∀ v : Fin T.size, C8T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat C8T W = joinBlockPow2 (Matrix.of fun bi bj =>
        match bi.val, bj.val with
        | 0, 0 => evalWireMat T M0 + evalWireMat T M3 - evalWireMat T M4 + evalWireMat T M6
        | 0, 1 => evalWireMat T M2 + evalWireMat T M4
        | 1, 0 => evalWireMat T M1 + evalWireMat T M3
        | _, _ => evalWireMat T M0 - evalWireMat T M1 + evalWireMat T M2 + evalWireMat T M5) := by
  obtain ⟨C1T, hszC1, hleC1, C00a, hpC1, evC00a⟩ := pushMatAdd T M0 M3
  obtain ⟨C2T, hszC2, hleC2, C00b, hpC2, evC00b⟩ :=
    pushMatSub C1T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hleC1⟩
      ((hpC1 negOne).trans hneg) C00a (liftWireMat hleC1 M4)
  have hle0_C2 := le_trans hleC1 hleC2
  have hp0_C2 : ∀ v : Fin T.size,
      C2T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C2⟩ = T.evalGate v :=
    fun v => (hpC2 _).trans (hpC1 v)
  obtain ⟨C3T, hszC3, hleC3, C00, hpC3, evC00⟩ := pushMatAdd C2T C00b (liftWireMat hle0_C2 M6)
  have hle0_C3 := le_trans hle0_C2 hleC3
  have hp0_C3 : ∀ v : Fin T.size,
      C3T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C3⟩ = T.evalGate v :=
    fun v => (hpC3 _).trans (hp0_C2 v)
  obtain ⟨C4T, hszC4, hleC4, C01, hpC4, evC01⟩ :=
    pushMatAdd C3T (liftWireMat hle0_C3 M2) (liftWireMat hle0_C3 M4)
  have hle0_C4 := le_trans hle0_C3 hleC4
  have hp0_C4 : ∀ v : Fin T.size,
      C4T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C4⟩ = T.evalGate v :=
    fun v => (hpC4 _).trans (hp0_C3 v)
  obtain ⟨C5T, hszC5, hleC5, C10, hpC5, evC10⟩ :=
    pushMatAdd C4T (liftWireMat hle0_C4 M1) (liftWireMat hle0_C4 M3)
  have hle0_C5 := le_trans hle0_C4 hleC5
  have hp0_C5 : ∀ v : Fin T.size,
      C5T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C5⟩ = T.evalGate v :=
    fun v => (hpC5 _).trans (hp0_C4 v)
  obtain ⟨C6T, hszC6, hleC6, C11a, hpC6, evC11a⟩ :=
    pushMatSub C5T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_C5⟩
      ((hp0_C5 negOne).trans hneg) (liftWireMat hle0_C5 M0) (liftWireMat hle0_C5 M1)
  have hle0_C6 := le_trans hle0_C5 hleC6
  have hp0_C6 : ∀ v : Fin T.size,
      C6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C6⟩ = T.evalGate v :=
    fun v => (hpC6 _).trans (hp0_C5 v)
  obtain ⟨C7T, hszC7, hleC7, C11b, hpC7, evC11b⟩ := pushMatAdd C6T C11a (liftWireMat hle0_C6 M2)
  have hle0_C7 := le_trans hle0_C6 hleC7
  have hp0_C7 : ∀ v : Fin T.size,
      C7T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C7⟩ = T.evalGate v :=
    fun v => (hpC7 _).trans (hp0_C6 v)
  obtain ⟨C8T, hszC8, hleC8, C11, hpC8, evC11⟩ := pushMatAdd C7T C11b (liftWireMat hle0_C7 M5)
  have hle0_C8 := le_trans hle0_C7 hleC8
  have hp0_C8 : ∀ v : Fin T.size,
      C8T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_C8⟩ = T.evalGate v :=
    fun v => (hpC8 _).trans (hp0_C7 v)
  have hleC5_8 : C5T.size ≤ C8T.size := le_trans hleC6 (le_trans hleC7 hleC8)
  have hleC4_8 : C4T.size ≤ C8T.size := le_trans hleC5 hleC5_8
  have hleC3_8 : C3T.size ≤ C8T.size := le_trans hleC4 hleC4_8
  have hpC5_8 : ∀ v : Fin C5T.size,
      C8T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleC5_8⟩ = C5T.evalGate v :=
    fun v => (hpC8 _).trans ((hpC7 _).trans (hpC6 v))
  have hpC4_8 : ∀ v : Fin C4T.size,
      C8T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleC4_8⟩ = C4T.evalGate v :=
    fun v => (hpC5_8 _).trans (hpC5 v)
  have hpC3_8 : ∀ v : Fin C3T.size,
      C8T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleC3_8⟩ = C3T.evalGate v :=
    fun v => (hpC4_8 _).trans (hpC4 v)
  let W : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → Fin C8T.size := fun x y =>
    let px := pow2BlockEquiv k x
    let py := pow2BlockEquiv k y
    match px.1, py.1 with
    | 0, 0 => liftWireMat hleC3_8 C00 px.2 py.2
    | 0, 1 => liftWireMat hleC4_8 C01 px.2 py.2
    | 1, 0 => liftWireMat hleC5_8 C10 px.2 py.2
    | 1, 1 => C11 px.2 py.2
  have hC00_val : evalWireMat C3T C00 =
      evalWireMat T M0 + evalWireMat T M3 - evalWireMat T M4 + evalWireMat T M6 := by
    rw [evC00, evC00b, evC00a, evalWireMat_lift hleC1 hpC1, evalWireMat_lift hle0_C2 hp0_C2]
  have hC01_val : evalWireMat C4T C01 = evalWireMat T M2 + evalWireMat T M4 := by
    rw [evC01, evalWireMat_lift hle0_C3 hp0_C3, evalWireMat_lift hle0_C3 hp0_C3]
  have hC10_val : evalWireMat C5T C10 = evalWireMat T M1 + evalWireMat T M3 := by
    rw [evC10, evalWireMat_lift hle0_C4 hp0_C4, evalWireMat_lift hle0_C4 hp0_C4]
  have hC11_val : evalWireMat C8T C11 =
      evalWireMat T M0 - evalWireMat T M1 + evalWireMat T M2 + evalWireMat T M5 := by
    rw [evC11, evC11b, evC11a, evalWireMat_lift hle0_C5 hp0_C5, evalWireMat_lift hle0_C5 hp0_C5,
      evalWireMat_lift hle0_C6 hp0_C6, evalWireMat_lift hle0_C7 hp0_C7]
  refine ⟨C8T, by omega, hle0_C8, W, hp0_C8, ?_⟩
  funext x y
  simp only [evalWireMat, Matrix.of_apply, W, joinBlockPow2]
  set px := pow2BlockEquiv k x
  set py := pow2BlockEquiv k y
  have hpx : px.1 = 0 ∨ px.1 = 1 := by have := px.1.isLt; omega
  have hpy : py.1 = 0 ∨ py.1 = 1 := by have := py.1.isLt; omega
  rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy
  · simp only [hpx, hpy, Fin.val_zero, liftWireMat]
    rw [hpC3_8 (C00 px.2 py.2)]; exact congrFun (congrFun hC00_val px.2) py.2
  · simp only [hpx, hpy, Fin.val_zero, Fin.val_one, liftWireMat]
    rw [hpC4_8 (C01 px.2 py.2)]; exact congrFun (congrFun hC01_val px.2) py.2
  · simp only [hpx, hpy, Fin.val_zero, Fin.val_one, liftWireMat]
    rw [hpC5_8 (C10 px.2 py.2)]; exact congrFun (congrFun hC10_val px.2) py.2
  · simp only [hpx, hpy, Fin.val_one]
    exact congrFun (congrFun hC11_val px.2) py.2

/- Recursive block Strassen compiler on `NCTape F n` for `2^k × 2^k` wire matrices over ANY
`[Ring F]`, directly verified via `HK71StrassenRank7UpperCore.strassen2x2_eq_mul`. -/
private noncomputable def pushStrassenPow2 {F : Type*} [Ring F] {n : Nat} :
    ∀ (k : Nat) (T : NCTape F n) (negOne : Fin T.size) (_hneg : T.evalGate negOne = ncConst (-1))
      (A B : Fin (2 ^ k) → Fin (2 ^ k) → Fin T.size),
      Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + strassenGateCount k) (hle : T.size ≤ T'.size)
        (W : Fin (2 ^ k) → Fin (2 ^ k) → Fin T'.size),
        (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
        evalWireMat T' W = evalWireMat T A * evalWireMat T B
  | 0, T, _, _, A, B => by
      let T1 := T.push (.mul (A 0 0) (B 0 0))
      refine ⟨T1, by simp [T1, NCTape.push, strassenGateCount], Nat.le_succ T.size,
        fun _ _ => ⟨T.size, Nat.lt_succ_self T.size⟩,
        fun v => T.push_evalGate_castSucc _ v, ?_⟩
      funext i j
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hi; subst hj
      simp only [evalWireMat, Matrix.of_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ 0))]
      · exact ncTape_push_mul T (A 0 0) (B 0 0)
      · intro r _ hne; exact absurd (Fin.ext (Nat.lt_one_iff.mp r.isLt)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, T, negOne, hneg, A, B => by
      let a (bi bj : Fin 2) : Fin (2 ^ k) → Fin (2 ^ k) → Fin T.size :=
        fun i j => A ((pow2BlockEquiv k).symm (bi, i)) ((pow2BlockEquiv k).symm (bj, j))
      let b (bi bj : Fin 2) : Fin (2 ^ k) → Fin (2 ^ k) → Fin T.size :=
        fun i j => B ((pow2BlockEquiv k).symm (bi, i)) ((pow2BlockEquiv k).symm (bj, j))
      have ha_ev : ∀ bi bj, evalWireMat T (a bi bj) = splitBlockPow2 (evalWireMat T A) bi bj :=
        fun _ _ => rfl
      have hb_ev : ∀ bi bj, evalWireMat T (b bi bj) = splitBlockPow2 (evalWireMat T B) bi bj :=
        fun _ _ => rfl
      obtain ⟨T10, hsz10, hle010, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, hp010,
        evS1, evS2, evS3, evS4, evS5, evS6, evS7, evS8, evS9, evS10⟩ :=
        pushStrassenInputs T negOne hneg a b
      obtain ⟨M0T, hszM0, hleM0, M0, hpM0, evM0⟩ :=
        pushStrassenPow2 k T10 ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle010⟩
          ((hp010 negOne).trans hneg) S1 S2
      have hle0_M0 := le_trans hle010 hleM0
      have hp0_M0 : ∀ v : Fin T.size,
          M0T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M0⟩ = T.evalGate v :=
        fun v => (hpM0 _).trans (hp010 v)
      obtain ⟨M1T, hszM1, hleM1, M1, hpM1, evM1⟩ :=
        pushStrassenPow2 k M0T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M0⟩
          ((hp0_M0 negOne).trans hneg) (liftWireMat hleM0 S3) (liftWireMat hle0_M0 (b 0 0))
      have hle10_M1 := le_trans hleM0 hleM1
      have hle0_M1 := le_trans hle010 hle10_M1
      have hp10_M1 : ∀ v : Fin T10.size,
          M1T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle10_M1⟩ = T10.evalGate v :=
        fun v => (hpM1 _).trans (hpM0 v)
      have hp0_M1 : ∀ v : Fin T.size,
          M1T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M1⟩ = T.evalGate v :=
        fun v => (hp10_M1 _).trans (hp010 v)
      obtain ⟨M2T, hszM2, hleM2, M2, hpM2, evM2⟩ :=
        pushStrassenPow2 k M1T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M1⟩
          ((hp0_M1 negOne).trans hneg) (liftWireMat hle0_M1 (a 0 0)) (liftWireMat hle10_M1 S4)
      have hle10_M2 := le_trans hle10_M1 hleM2
      have hle0_M2 := le_trans hle010 hle10_M2
      have hp10_M2 : ∀ v : Fin T10.size,
          M2T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle10_M2⟩ = T10.evalGate v :=
        fun v => (hpM2 _).trans (hp10_M1 v)
      have hp0_M2 : ∀ v : Fin T.size,
          M2T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M2⟩ = T.evalGate v :=
        fun v => (hp10_M2 _).trans (hp010 v)
      obtain ⟨M3T, hszM3, hleM3, M3, hpM3, evM3⟩ :=
        pushStrassenPow2 k M2T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M2⟩
          ((hp0_M2 negOne).trans hneg) (liftWireMat hle0_M2 (a 1 1)) (liftWireMat hle10_M2 S5)
      have hle10_M3 := le_trans hle10_M2 hleM3
      have hle0_M3 := le_trans hle010 hle10_M3
      have hp10_M3 : ∀ v : Fin T10.size,
          M3T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle10_M3⟩ = T10.evalGate v :=
        fun v => (hpM3 _).trans (hp10_M2 v)
      have hp0_M3 : ∀ v : Fin T.size,
          M3T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M3⟩ = T.evalGate v :=
        fun v => (hp10_M3 _).trans (hp010 v)
      obtain ⟨M4T, hszM4, hleM4, M4, hpM4, evM4⟩ :=
        pushStrassenPow2 k M3T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M3⟩
          ((hp0_M3 negOne).trans hneg) (liftWireMat hle10_M3 S6) (liftWireMat hle0_M3 (b 1 1))
      have hle10_M4 := le_trans hle10_M3 hleM4
      have hle0_M4 := le_trans hle010 hle10_M4
      have hp10_M4 : ∀ v : Fin T10.size,
          M4T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle10_M4⟩ = T10.evalGate v :=
        fun v => (hpM4 _).trans (hp10_M3 v)
      have hp0_M4 : ∀ v : Fin T.size,
          M4T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M4⟩ = T.evalGate v :=
        fun v => (hp10_M4 _).trans (hp010 v)
      obtain ⟨M5T, hszM5, hleM5, M5, hpM5, evM5⟩ :=
        pushStrassenPow2 k M4T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M4⟩
          ((hp0_M4 negOne).trans hneg) (liftWireMat hle10_M4 S7) (liftWireMat hle10_M4 S8)
      have hle10_M5 := le_trans hle10_M4 hleM5
      have hle0_M5 := le_trans hle010 hle10_M5
      have hp10_M5 : ∀ v : Fin T10.size,
          M5T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle10_M5⟩ = T10.evalGate v :=
        fun v => (hpM5 _).trans (hp10_M4 v)
      have hp0_M5 : ∀ v : Fin T.size,
          M5T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M5⟩ = T.evalGate v :=
        fun v => (hp10_M5 _).trans (hp010 v)
      obtain ⟨M6T, hszM6, hleM6, M6, hpM6, evM6⟩ :=
        pushStrassenPow2 k M5T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M5⟩
          ((hp0_M5 negOne).trans hneg) (liftWireMat hle10_M5 S9) (liftWireMat hle10_M5 S10)
      have hle0_M6 := le_trans hle0_M5 hleM6
      have hp0_M6 : ∀ v : Fin T.size,
          M6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle0_M6⟩ = T.evalGate v :=
        fun v => (hpM6 _).trans (hp0_M5 v)
      have hleM4_6 : M4T.size ≤ M6T.size := le_trans hleM5 hleM6
      have hleM3_6 : M3T.size ≤ M6T.size := le_trans hleM4 hleM4_6
      have hleM2_6 : M2T.size ≤ M6T.size := le_trans hleM3 hleM3_6
      have hleM1_6 : M1T.size ≤ M6T.size := le_trans hleM2 hleM2_6
      have hleM0_6 : M0T.size ≤ M6T.size := le_trans hleM1 hleM1_6
      have hpM4_6 : ∀ v : Fin M4T.size,
          M6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleM4_6⟩ = M4T.evalGate v :=
        fun v => (hpM6 _).trans (hpM5 v)
      have hpM3_6 : ∀ v : Fin M3T.size,
          M6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleM3_6⟩ = M3T.evalGate v :=
        fun v => (hpM4_6 _).trans (hpM4 v)
      have hpM2_6 : ∀ v : Fin M2T.size,
          M6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleM2_6⟩ = M2T.evalGate v :=
        fun v => (hpM3_6 _).trans (hpM3 v)
      have hpM1_6 : ∀ v : Fin M1T.size,
          M6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleM1_6⟩ = M1T.evalGate v :=
        fun v => (hpM2_6 _).trans (hpM2 v)
      have hpM0_6 : ∀ v : Fin M0T.size,
          M6T.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hleM0_6⟩ = M0T.evalGate v :=
        fun v => (hpM1_6 _).trans (hpM1 v)
      obtain ⟨C8T, hszC8, hleC8, W, hpC8, evW⟩ :=
        pushStrassenCombine M6T ⟨negOne.val, Nat.lt_of_lt_of_le negOne.isLt hle0_M6⟩
          ((hp0_M6 negOne).trans hneg)
          (liftWireMat hleM0_6 M0) (liftWireMat hleM1_6 M1) (liftWireMat hleM2_6 M2)
          (liftWireMat hleM3_6 M3) (liftWireMat hleM4_6 M4) (liftWireMat hleM6 M5) M6
      have hsz_all : C8T.size ≤ T.size + strassenGateCount (k + 1) := by
        simp only [strassenGateCount, Nat.pow_two]; omega
      refine ⟨C8T, hsz_all, le_trans hle0_M6 hleC8, W, fun v => (hpC8 _).trans (hp0_M6 v), ?_⟩
      set MA := splitBlockPow2 (evalWireMat T A)
      set MB := splitBlockPow2 (evalWireMat T B)
      have hM0_val : evalWireMat M6T (liftWireMat hleM0_6 M0) =
          (MA 0 0 + MA 1 1) * (MB 0 0 + MB 1 1) := by
        rw [evalWireMat_lift hleM0_6 hpM0_6, evM0, evS1, evS2, ha_ev, ha_ev, hb_ev, hb_ev]
      have hM1_val : evalWireMat M6T (liftWireMat hleM1_6 M1) = (MA 1 0 + MA 1 1) * MB 0 0 := by
        rw [evalWireMat_lift hleM1_6 hpM1_6, evM1, evalWireMat_lift hleM0 hpM0, evS3,
          evalWireMat_lift hle0_M0 hp0_M0, ha_ev, ha_ev, hb_ev]
      have hM2_val : evalWireMat M6T (liftWireMat hleM2_6 M2) = MA 0 0 * (MB 0 1 - MB 1 1) := by
        rw [evalWireMat_lift hleM2_6 hpM2_6, evM2, evalWireMat_lift hle0_M1 hp0_M1,
          evalWireMat_lift hle10_M1 hp10_M1, evS4, ha_ev, hb_ev, hb_ev]
      have hM3_val : evalWireMat M6T (liftWireMat hleM3_6 M3) = MA 1 1 * (MB 1 0 - MB 0 0) := by
        rw [evalWireMat_lift hleM3_6 hpM3_6, evM3, evalWireMat_lift hle0_M2 hp0_M2,
          evalWireMat_lift hle10_M2 hp10_M2, evS5, ha_ev, hb_ev, hb_ev]
      have hM4_val : evalWireMat M6T (liftWireMat hleM4_6 M4) = (MA 0 0 + MA 0 1) * MB 1 1 := by
        rw [evalWireMat_lift hleM4_6 hpM4_6, evM4, evalWireMat_lift hle10_M3 hp10_M3, evS6,
          evalWireMat_lift hle0_M3 hp0_M3, ha_ev, ha_ev, hb_ev]
      have hM5_val : evalWireMat M6T (liftWireMat hleM6 M5) =
          (MA 1 0 - MA 0 0) * (MB 0 0 + MB 0 1) := by
        rw [evalWireMat_lift hleM6 hpM6, evM5, evalWireMat_lift hle10_M4 hp10_M4, evS7,
          evalWireMat_lift hle10_M4 hp10_M4, evS8, ha_ev, ha_ev, hb_ev, hb_ev]
      have hM6_val : evalWireMat M6T M6 = (MA 0 1 - MA 1 1) * (MB 1 0 + MB 1 1) := by
        rw [evM6, evalWireMat_lift hle10_M5 hp10_M5, evS9, evalWireMat_lift hle10_M5 hp10_M5, evS10,
          ha_ev, ha_ev, hb_ev, hb_ev]
      have hmat : (Matrix.of fun bi bj : Fin 2 =>
          match bi.val, bj.val with
          | 0, 0 => evalWireMat M6T (liftWireMat hleM0_6 M0) +
              evalWireMat M6T (liftWireMat hleM3_6 M3) -
              evalWireMat M6T (liftWireMat hleM4_6 M4) + evalWireMat M6T M6
          | 0, 1 => evalWireMat M6T (liftWireMat hleM2_6 M2) +
              evalWireMat M6T (liftWireMat hleM4_6 M4)
          | 1, 0 => evalWireMat M6T (liftWireMat hleM1_6 M1) +
              evalWireMat M6T (liftWireMat hleM3_6 M3)
          | _, _ => evalWireMat M6T (liftWireMat hleM0_6 M0) -
              evalWireMat M6T (liftWireMat hleM1_6 M1) +
              evalWireMat M6T (liftWireMat hleM2_6 M2) +
              evalWireMat M6T (liftWireMat hleM6 M5)) =
          strassen2x2 MA MB := by
        funext bi bj
        rw [hM0_val, hM1_val, hM2_val, hM3_val, hM4_val, hM5_val, hM6_val]
        fin_cases bi <;> fin_cases bj <;> rfl
      rw [evW, hmat, strassen2x2_eq_mul, ← splitBlockPow2_mul, joinBlockPow2_splitBlockPow2]

/-- Zero-padding an `m × m` wire matrix to a `d × d` wire matrix (`m ≤ d`) using a shared `zeroWire`
(`0` gates). -/
def zeroPadWireMat {F : Type*} {n m d : Nat} {T : NCTape F n} (_hm : m ≤ d)
    (zeroWire : Fin T.size) (A : Fin m → Fin m → Fin T.size) :
    Fin d → Fin d → Fin T.size :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else zeroWire
    else zeroWire

/-- Slicing the top-left `m × m` submatrix of a `d × d` wire matrix (`m ≤ d`, `0` gates). -/
def sliceWireMat {F : Type*} {n m d : Nat} {T : NCTape F n} (hm : m ≤ d)
    (W : Fin d → Fin d → Fin T.size) : Fin m → Fin m → Fin T.size :=
  fun i j => W ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩

/-- Multiplying zero-padded `m × m` matrices inside `d × d` and slicing back to `m × m` yields the
exact `m × m` product `A * B`. -/
private theorem slice_zeroPad_mul' {F : Type*} [Semiring F] {n m d : Nat} {T : NCTape F n}
    (hm : m ≤ d) (zeroWire : Fin T.size) (hz : T.evalGate zeroWire = 0)
    (A B : Fin m → Fin m → Fin T.size) (i j : Fin m) :
    (evalWireMat T (zeroPadWireMat hm zeroWire A) * evalWireMat T (zeroPadWireMat hm zeroWire B))
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
      (evalWireMat T A * evalWireMat T B) i j := by
  simp only [Matrix.mul_apply, evalWireMat, Matrix.of_apply, zeroPadWireMat, i.isLt, j.isLt,
    ↓reduceDIte]
  have hzero : ∀ k : Fin d, ¬ (k.val < m) →
      T.evalGate (if hk : k.val < m then A i ⟨k.val, hk⟩ else zeroWire) *
        T.evalGate (if hk : k.val < m then B ⟨k.val, hk⟩ j else zeroWire) = 0 := by
    intro k hk; simp [hk, hz]
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin d => k.val < m) (fun k _ hne => by
    by_contra hnot; exact hne (hzero k hnot))]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro k _
    refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
      Fin.ext rfl⟩
  · intro k hk
    have hlt : k.val < m := (Finset.mem_filter.mp hk).2
    simp [hlt]

/- **Non-Power-of-2 Zero-Padded Strassen Compiler (`pushStrassenGeneral`):**
For ANY `m : Nat` (not necessarily a power of 2!) and ANY `[Ring F]`, multiplies two `m × m`
wire matrices on `NCTape F n` in at most `9 * 7 ^ (Nat.clog 2 m)` gates! -/
private noncomputable def pushStrassenGeneral {F : Type*} [Ring F] {n m : Nat}
    (T : NCTape F n) (zeroWire negOne : Fin T.size)
    (hz : T.evalGate zeroWire = 0) (hneg : T.evalGate negOne = ncConst (-1))
    (A B : Fin m → Fin m → Fin T.size) :
    Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + 9 * 7 ^ (Nat.clog 2 m)) (hle : T.size ≤ T'.size)
      (W : Fin m → Fin m → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = evalWireMat T A * evalWireMat T B := by
  let r := Nat.clog 2 m
  have hm_le : m ≤ 2 ^ r := Nat.le_pow_clog (by decide) m
  obtain ⟨T', hsz', hle', Wpad, hpres', hev'⟩ :=
    pushStrassenPow2 r T negOne hneg
      (zeroPadWireMat hm_le zeroWire A) (zeroPadWireMat hm_le zeroWire B)
  have hbound : strassenGateCount r ≤ 9 * 7 ^ r := by
    have hc := strassenGateCount_closed r; omega
  refine ⟨T', le_trans hsz' (Nat.add_le_add_left hbound T.size), hle',
    sliceWireMat hm_le Wpad, hpres', ?_⟩
  funext i j
  have h1 : evalWireMat T' (sliceWireMat hm_le Wpad) i j =
      evalWireMat T' Wpad ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm_le⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm_le⟩ := rfl
  rw [h1, hev']
  exact slice_zeroPad_mul' hm_le zeroWire hz A B i j

/- Pushes a dot product `∑ k : Fin m, T.evalGate (a k) * T.evalGate (b k)` using at most
`1 + 2 * m` gates. -/
private noncomputable def pushDotProd {F : Type*} [Semiring F] {n m : Nat}
    (T : NCTape F n) (a b : Fin m → Fin T.size) :
    ∀ (k : Nat) (_hk : k ≤ m),
      Σ' (T' : NCTape F n) (w : Fin T'.size) (_hsz : T'.size ≤ T.size + (1 + 2 * k))
        (hle : T.size ≤ T'.size),
        (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
        T'.evalGate w =
          ∑ t : Fin k,
            T.evalGate (a ⟨t.val, Nat.lt_of_lt_of_le t.isLt _hk⟩) *
              T.evalGate (b ⟨t.val, Nat.lt_of_lt_of_le t.isLt _hk⟩)
  | 0, _ =>
      ⟨T.push (.const 0), ⟨T.size, Nat.lt_succ_self T.size⟩, by simp [NCTape.push],
        Nat.le_succ T.size, fun v => T.push_evalGate_castSucc _ v,
        by rw [ncTape_push_const]; simp [ncConst]⟩
  | k + 1, hk => by
      have hk_lt : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨T1, w1, hsz1, hle1, hp1, ev1⟩ := pushDotProd T a b k (Nat.le_of_lt hk_lt)
      let wa : Fin T1.size := ⟨(a ⟨k, hk_lt⟩).val, Nat.lt_of_lt_of_le (a ⟨k, hk_lt⟩).isLt hle1⟩
      let wb : Fin T1.size := ⟨(b ⟨k, hk_lt⟩).val, Nat.lt_of_lt_of_le (b ⟨k, hk_lt⟩).isLt hle1⟩
      let T2 := T1.push (.mul wa wb)
      let wmul : Fin T2.size := ⟨T1.size, Nat.lt_succ_self T1.size⟩
      let w1_2 : Fin T2.size := ⟨w1.val, Nat.lt_succ_of_lt w1.isLt⟩
      let T3 := T2.push (.add w1_2 wmul)
      have hsz3 : T3.size ≤ T.size + (1 + 2 * (k + 1)) := by
        simp only [T3, T2, NCTape.push]; omega
      have hle3 : T.size ≤ T3.size := le_trans hle1 (by simp only [T3, T2, NCTape.push]; omega)
      refine ⟨T3, ⟨T2.size, Nat.lt_succ_self T2.size⟩, hsz3, hle3, ?_, ?_⟩
      · intro v
        exact (T2.push_evalGate_castSucc _ ⟨v.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le v.isLt hle1)⟩).trans
          ((T1.push_evalGate_castSucc _ ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1⟩).trans (hp1 v))
      · dsimp only [T3]
        rw [ncTape_push_add, Fin.sum_univ_castSucc]
        have e1 : T2.evalGate w1_2 = T1.evalGate w1 := T1.push_evalGate_castSucc _ w1
        have e2 : T2.evalGate wmul = T.evalGate (a ⟨k, hk_lt⟩) * T.evalGate (b ⟨k, hk_lt⟩) := by
          dsimp only [T2, wmul]; rw [ncTape_push_mul, hp1, hp1]
        rw [e1, ev1, e2]; rfl

/- Naive `m × m` matrix-multiplication compiler on `NCTape F n` over ANY `[Semiring F]`
using at most `m * m * (1 + 2 * m)` gates. -/
private noncomputable def pushNaiveMatMul {F : Type*} [Semiring F] {n m : Nat}
    (T : NCTape F n) (A B : Fin m → Fin m → Fin T.size) :
    Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + m * m * (1 + 2 * m)) (hle : T.size ≤ T'.size)
      (W : Fin m → Fin m → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = evalWireMat T A * evalWireMat T B := by
  exact pushMatGrid T (1 + 2 * m) (evalWireMat T A * evalWireMat T B) (fun T0 hble hbpres i j => by
    let rowA : Fin m → Fin T0.size := fun k => ⟨(A i k).val, Nat.lt_of_lt_of_le (A i k).isLt hble⟩
    let colB : Fin m → Fin T0.size := fun k => ⟨(B k j).val, Nat.lt_of_lt_of_le (B k j).isLt hble⟩
    obtain ⟨T1, w, hsz1, hle1, hp1, ev1⟩ := pushDotProd T0 rowA colB m le_rfl
    refine ⟨T1, w, hsz1, hle1, hp1, ?_⟩
    rw [ev1]
    simp only [Matrix.mul_apply, evalWireMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbpres (A i k), hbpres (B k j)])

/- Pushes a scalar-weighted sum `∑ t : Fin N, coeff t • T.evalGate (wire t)` over `[CommSemiring F]`
using at most `1 + 3 * N` gates. -/
private noncomputable def pushScalarLinComb {F : Type*} [CommSemiring F] {n N : Nat}
    (T : NCTape F n) (coeff : Fin N → F) (wire : Fin N → Fin T.size) :
    ∀ (k : Nat) (_hk : k ≤ N),
      Σ' (T' : NCTape F n) (w : Fin T'.size) (_hsz : T'.size ≤ T.size + (1 + 3 * k))
        (hle : T.size ≤ T'.size),
        (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
        T'.evalGate w =
          ∑ t : Fin k,
            coeff ⟨t.val, Nat.lt_of_lt_of_le t.isLt _hk⟩ •
              T.evalGate (wire ⟨t.val, Nat.lt_of_lt_of_le t.isLt _hk⟩)
  | 0, _ =>
      ⟨T.push (.const 0), ⟨T.size, Nat.lt_succ_self T.size⟩, by simp [NCTape.push],
        Nat.le_succ T.size, fun v => T.push_evalGate_castSucc _ v,
        by rw [ncTape_push_const]; simp [ncConst]⟩
  | k + 1, hk => by
      have hk_lt : k < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨T1, w1, hsz1, hle1, hp1, ev1⟩ := pushScalarLinComb T coeff wire k (Nat.le_of_lt hk_lt)
      let T2 := T1.push (.const (coeff ⟨k, hk_lt⟩))
      let wc : Fin T2.size := ⟨T1.size, Nat.lt_succ_self T1.size⟩
      let wv : Fin T2.size :=
        ⟨(wire ⟨k, hk_lt⟩).val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (wire ⟨k, hk_lt⟩).isLt hle1)⟩
      let T3 := T2.push (.mul wc wv)
      let wmul : Fin T3.size := ⟨T2.size, Nat.lt_succ_self T2.size⟩
      let w1_3 : Fin T3.size := ⟨w1.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt w1.isLt)⟩
      let T4 := T3.push (.add w1_3 wmul)
      have hsz4 : T4.size ≤ T.size + (1 + 3 * (k + 1)) := by
        simp only [T4, T3, T2, NCTape.push]; omega
      have hle4 : T.size ≤ T4.size :=
        le_trans hle1 (by simp only [T4, T3, T2, NCTape.push]; omega)
      refine ⟨T4, ⟨T3.size, Nat.lt_succ_self T3.size⟩, hsz4, hle4, ?_, ?_⟩
      · intro v
        have e4 := T3.push_evalGate_castSucc (.add w1_3 wmul)
          ⟨v.val, by simp [T3, T2, NCTape.push]; omega⟩
        have e3 := T2.push_evalGate_castSucc (.mul wc wv)
          ⟨v.val, by simp [T2, NCTape.push]; omega⟩
        have e2 := T1.push_evalGate_castSucc (.const (coeff ⟨k, hk_lt⟩))
          ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1⟩
        exact e4.trans (e3.trans (e2.trans (hp1 v)))
      · dsimp only [T4]
        rw [ncTape_push_add, Fin.sum_univ_castSucc]
        have e1 : T3.evalGate w1_3 = T1.evalGate w1 :=
          (T2.push_evalGate_castSucc _ ⟨w1.val, Nat.lt_succ_of_lt w1.isLt⟩).trans
            (T1.push_evalGate_castSucc _ w1)
        have e2 : T3.evalGate wmul = coeff ⟨k, hk_lt⟩ • T.evalGate (wire ⟨k, hk_lt⟩) := by
          dsimp only [T3, wmul]
          rw [ncTape_push_mul]
          have evc : T2.evalGate wc = ncConst (coeff ⟨k, hk_lt⟩) := ncTape_push_const T1 _
          have evv : T2.evalGate wv = T.evalGate (wire ⟨k, hk_lt⟩) :=
            (T1.push_evalGate_castSucc _ ⟨(wire ⟨k, hk_lt⟩).val,
              Nat.lt_of_lt_of_le (wire ⟨k, hk_lt⟩).isLt hle1⟩).trans (hp1 _)
          rw [evc, evv, ncConst_mul_eq_smul]
        rw [e1, ev1, e2]; rfl

/-- Block-splitting equivalence `Fin (b ^ (k + 1)) ≃ Fin b × Fin (b ^ k)`. -/
def powBlockEquiv (b k : Nat) : Fin (b ^ (k + 1)) ≃ Fin b × Fin (b ^ k) :=
  (finCongr (by rw [Nat.pow_succ, Nat.mul_comm])).trans finProdFinEquiv.symm

/-- View a `b^{k+1} × b^{k+1}` matrix as a `b × b` block matrix of `b^k × b^k` matrices. -/
def splitBlockPow {R : Type*} {b k : Nat}
    (A : Matrix (Fin (b ^ (k + 1))) (Fin (b ^ (k + 1))) R) :
    Matrix (Fin b) (Fin b) (Matrix (Fin (b ^ k)) (Fin (b ^ k)) R) :=
  fun bi bj i j => A ((powBlockEquiv b k).symm (bi, i)) ((powBlockEquiv b k).symm (bj, j))

/-- Reassemble a `b × b` matrix of `b^k × b^k` blocks into a `b^{k+1} × b^{k+1}` matrix. -/
def joinBlockPow {R : Type*} {b k : Nat}
    (M : Matrix (Fin b) (Fin b) (Matrix (Fin (b ^ k)) (Fin (b ^ k)) R)) :
    Matrix (Fin (b ^ (k + 1))) (Fin (b ^ (k + 1))) R :=
  fun x y => M (powBlockEquiv b k x).1 (powBlockEquiv b k y).1
    (powBlockEquiv b k x).2 (powBlockEquiv b k y).2

/-- Exact block multiplication compatibility for arbitrary base `b`. -/
private theorem splitBlockPow_mul {R : Type*} [Semiring R] {b k : Nat}
    (A B : Matrix (Fin (b ^ (k + 1))) (Fin (b ^ (k + 1))) R) :
    splitBlockPow (A * B) = splitBlockPow A * splitBlockPow B := by
  ext bi bj i j
  simp only [splitBlockPow, Matrix.mul_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp (powBlockEquiv b k).symm, Fintype.sum_prod_type]

/-- `joinBlockPow (splitBlockPow A) = A`. -/
private theorem joinBlockPow_splitBlockPow {R : Type*} {b k : Nat}
    (A : Matrix (Fin (b ^ (k + 1))) (Fin (b ^ (k + 1))) R) :
    joinBlockPow (splitBlockPow A) = A := by
  ext x y; simp [joinBlockPow, splitBlockPow]

/-- Linear-combination gate overhead per block level for `BilinMatMulScheme F b R`. -/
def bilinLevelConst (b R : Nat) : Nat :=
  2 * R * (1 + 3 * (b * b)) + b * b * (1 + 3 * R)

/-- Exact gate-count recurrence for recursive `BilinMatMulScheme F b R` multiplication on `b^k × b^k`. -/
def bilinGateCount (b R : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => R * bilinGateCount b R k + bilinLevelConst b R * (b ^ k * b ^ k)

/-- Exact closed-form upper bound when `b ^ 2 < R`:
`bilinGateCount b R k ≤ (R + bilinLevelConst b R) * R ^ k`. -/
theorem bilinGateCount_le {b R : Nat} (hR : b ^ 2 < R) (k : Nat) :
    bilinGateCount b R k ≤ (R + bilinLevelConst b R) * R ^ k := by
  have haux : (R - b ^ 2) * bilinGateCount b R k + bilinLevelConst b R * (b ^ 2) ^ k ≤
      (R - b ^ 2 + bilinLevelConst b R) * R ^ k := by
    induction k with
    | zero => simp [bilinGateCount]
    | succ k ih =>
        simp only [bilinGateCount]
        have hsq : b ^ k * b ^ k = (b ^ 2) ^ k := by
          rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm k 2, Nat.pow_mul]
        rw [hsq]
        have hstep : (R - b ^ 2) * (R * bilinGateCount b R k +
              bilinLevelConst b R * (b ^ 2) ^ k) + bilinLevelConst b R * (b ^ 2) ^ (k + 1) =
            R * ((R - b ^ 2) * bilinGateCount b R k + bilinLevelConst b R * (b ^ 2) ^ k) := by
          have hb_le : b ^ 2 ≤ R := Nat.le_of_lt hR
          have hpow : (b ^ 2) ^ (k + 1) = (b ^ 2) ^ k * b ^ 2 := Nat.pow_succ _ _
          rw [hpow]
          have hsub : (R - b ^ 2) + b ^ 2 = R := Nat.sub_add_cancel hb_le
          calc (R - b ^ 2) * (R * bilinGateCount b R k + bilinLevelConst b R * (b ^ 2) ^ k) +
                bilinLevelConst b R * ((b ^ 2) ^ k * b ^ 2)
              = R * ((R - b ^ 2) * bilinGateCount b R k) +
                ((R - b ^ 2) + b ^ 2) * (bilinLevelConst b R * (b ^ 2) ^ k) := by ring
            _ = R * ((R - b ^ 2) * bilinGateCount b R k) +
                R * (bilinLevelConst b R * (b ^ 2) ^ k) := by rw [hsub]
            _ = R * ((R - b ^ 2) * bilinGateCount b R k +
                bilinLevelConst b R * (b ^ 2) ^ k) := by ring
        rw [hstep]
        calc R * ((R - b ^ 2) * bilinGateCount b R k + bilinLevelConst b R * (b ^ 2) ^ k)
            ≤ R * ((R - b ^ 2 + bilinLevelConst b R) * R ^ k) := Nat.mul_le_mul_left R ih
          _ = (R - b ^ 2 + bilinLevelConst b R) * R ^ (k + 1) := by
                rw [Nat.pow_succ]; ring
  have hpos : 1 ≤ R - b ^ 2 := by omega
  have h1 : bilinGateCount b R k ≤ (R - b ^ 2) * bilinGateCount b R k :=
    Nat.le_mul_of_pos_left _ hpos
  have h2 : (R - b ^ 2 + bilinLevelConst b R) * R ^ k ≤ (R + bilinLevelConst b R) * R ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/- Recursive compiler for ANY `S : BilinMatMulScheme F b R` multiplying `b^k × b^k` wire matrices
on `NCTape F n` over ANY `[CommSemiring F]`, using at most `bilinGateCount b R k` gates. -/
private noncomputable def pushBilinSchemePow {F : Type*} [CommSemiring F] {n b R : Nat}
    (S : BilinMatMulScheme F b R) :
    ∀ (k : Nat) (T : NCTape F n) (A B : Fin (b ^ k) → Fin (b ^ k) → Fin T.size),
      Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T.size + bilinGateCount b R k) (hle : T.size ≤ T'.size)
        (W : Fin (b ^ k) → Fin (b ^ k) → Fin T'.size),
        (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
        evalWireMat T' W = evalWireMat T A * evalWireMat T B
  | 0, T, A, B => by
      let T1 := T.push (.mul (A 0 0) (B 0 0))
      refine ⟨T1, by simp [T1, NCTape.push, bilinGateCount], Nat.le_succ T.size,
        fun _ _ => ⟨T.size, Nat.lt_succ_self T.size⟩,
        fun v => T.push_evalGate_castSucc _ v, ?_⟩
      funext i j
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hi; subst hj
      simp only [evalWireMat, Matrix.of_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin (b ^ 0))]
      · exact ncTape_push_mul T (A 0 0) (B 0 0)
      · intro r _ hne; exact absurd (Fin.ext (Nat.lt_one_iff.mp r.isLt)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, T, A, B => by
      -- Split `A, B` into `b × b` blocks of `b^k × b^k` wires (`0` gates):
      let blkA (p q : Fin b) : Fin (b ^ k) → Fin (b ^ k) → Fin T.size :=
        fun i j => A ((powBlockEquiv b k).symm (p, i)) ((powBlockEquiv b k).symm (q, j))
      let blkB (r s : Fin b) : Fin (b ^ k) → Fin (b ^ k) → Fin T.size :=
        fun i j => B ((powBlockEquiv b k).symm (r, i)) ((powBlockEquiv b k).symm (s, j))
      set MA := splitBlockPow (evalWireMat T A)
      set MB := splitBlockPow (evalWireMat T B)
      -- Emit all `R` products `P_t = (∑ p q, U t p q • MA p q) * (∑ r s, V t r s • MB r s)`!
      let prodVal (t : Fin R) : Matrix (Fin (b ^ k)) (Fin (b ^ k)) (NCPoly F n) :=
        (∑ p : Fin b, ∑ q : Fin b, S.U t p q • MA p q) *
        (∑ r : Fin b, ∑ s : Fin b, S.V t r s • MB r s)
      -- Push all `R` product wire matrices sequentially via induction on `t ≤ R`:
      let emitProd : ∀ (c : Nat) (_hc : c ≤ R),
          Σ' (Tc : NCTape F n)
            (hsz : Tc.size ≤ T.size + c * (2 * (b ^ k * b ^ k * (1 + 3 * (b * b))) +
              bilinGateCount b R k))
            (hle : T.size ≤ Tc.size)
            (P : Fin c → Fin (b ^ k) → Fin (b ^ k) → Fin Tc.size),
            (∀ v : Fin T.size, Tc.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
            ∀ t : Fin c, evalWireMat Tc (P t) = prodVal ⟨t.val, Nat.lt_of_lt_of_le t.isLt _hc⟩ := by
        intro c
        induction c with
        | zero =>
            intro _
            exact ⟨T, by simp, le_rfl, fun t => Fin.elim0 t, fun _ => rfl, fun t => Fin.elim0 t⟩
        | succ c ih =>
            intro hc
            have hc_lt : c < R := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) hc
            obtain ⟨T1, hsz1, hle1, P1, hp1, ev1⟩ := ih (Nat.le_of_lt hc_lt)
            -- Push left linear combination `L_c = ∑ p q, U c p q • MA p q`:
            obtain ⟨T2, hsz2, hle2, Lc, hp2, evL⟩ :=
              pushMatGrid T1 (1 + 3 * (b * b))
                (∑ p : Fin b, ∑ q : Fin b, S.U ⟨c, hc_lt⟩ p q • MA p q)
                (fun T0 hble0 hbpres0 i j => by
                  let cf : Fin (b * b) → F := fun idx =>
                    S.U ⟨c, hc_lt⟩ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
                  let wr : Fin (b * b) → Fin T0.size := fun idx =>
                    ⟨(blkA (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 i j).val,
                      Nat.lt_of_lt_of_le (blkA _ _ i j).isLt (le_trans hle1 hble0)⟩
                  obtain ⟨Ta, w, hsza, hlea, hpa, eva⟩ := pushScalarLinComb T0 cf wr (b * b) le_rfl
                  refine ⟨Ta, w, hsza, hlea, hpa, ?_⟩
                  rw [eva]
                  simp only [Matrix.sum_apply, Matrix.smul_apply]
                  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  have htr : T0.evalGate (wr (finProdFinEquiv (p, q))) = MA p q i j := by
                    have h1 := hbpres0 ⟨(blkA p q i j).val, Nat.lt_of_lt_of_le (blkA p q i j).isLt hle1⟩
                    have h2 := hp1 (blkA p q i j)
                    dsimp only [wr]; rw [Equiv.symm_apply_apply]
                    exact h1.trans h2
                  have hcf : cf (finProdFinEquiv (p, q)) = S.U ⟨c, hc_lt⟩ p q := by
                    dsimp only [cf]; rw [Equiv.symm_apply_apply]
                  rw [hcf, htr])
            have hle12 := le_trans hle1 hle2
            have hp12 : ∀ v : Fin T.size,
                T2.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle12⟩ = T.evalGate v :=
              fun v => (hp2 _).trans (hp1 v)
            -- Push right linear combination `R_c = ∑ r s, V c r s • MB r s`:
            obtain ⟨T3, hsz3, hle3, Rc, hp3, evR⟩ :=
              pushMatGrid T2 (1 + 3 * (b * b))
                (∑ r : Fin b, ∑ s : Fin b, S.V ⟨c, hc_lt⟩ r s • MB r s)
                (fun T0 hble0 hbpres0 i j => by
                  let cf : Fin (b * b) → F := fun idx =>
                    S.V ⟨c, hc_lt⟩ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
                  let wr : Fin (b * b) → Fin T0.size := fun idx =>
                    ⟨(blkB (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 i j).val,
                      Nat.lt_of_lt_of_le (blkB _ _ i j).isLt (le_trans hle12 hble0)⟩
                  obtain ⟨Ta, w, hsza, hlea, hpa, eva⟩ := pushScalarLinComb T0 cf wr (b * b) le_rfl
                  refine ⟨Ta, w, hsza, hlea, hpa, ?_⟩
                  rw [eva]
                  simp only [Matrix.sum_apply, Matrix.smul_apply]
                  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
                  have htr : T0.evalGate (wr (finProdFinEquiv (r, s))) = MB r s i j := by
                    have h1 := hbpres0 ⟨(blkB r s i j).val, Nat.lt_of_lt_of_le (blkB r s i j).isLt hle12⟩
                    have h2 := hp12 (blkB r s i j)
                    dsimp only [wr]; rw [Equiv.symm_apply_apply]
                    exact h1.trans h2
                  have hcf : cf (finProdFinEquiv (r, s)) = S.V ⟨c, hc_lt⟩ r s := by
                    dsimp only [cf]; rw [Equiv.symm_apply_apply]
                  rw [hcf, htr])
            -- Recursive multiplication `P_c = L_c * R_c`:
            obtain ⟨T4, hsz4, hle4, Pc, hp4, evPc⟩ :=
              pushBilinSchemePow S k T3 (liftWireMat hle3 Lc) Rc
            have hle1_4 : T1.size ≤ T4.size := le_trans hle2 (le_trans hle3 hle4)
            have hle0_4 : T.size ≤ T4.size := le_trans hle1 hle1_4
            have hp1_4 : ∀ v : Fin T1.size,
                T4.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle1_4⟩ = T1.evalGate v :=
              fun v => (hp4 _).trans ((hp3 _).trans (hp2 v))
            have hsz_c : T4.size ≤ T.size + (c + 1) *
                (2 * (b ^ k * b ^ k * (1 + 3 * (b * b))) + bilinGateCount b R k) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            let P2 : Fin (c + 1) → Fin (b ^ k) → Fin (b ^ k) → Fin T4.size := fun t =>
              if ht : t.val < c then liftWireMat hle1_4 (P1 ⟨t.val, ht⟩) else Pc
            refine ⟨T4, hsz_c, hle0_4, P2, fun v => (hp1_4 _).trans (hp1 v), fun t => ?_⟩
            dsimp only [P2]
            by_cases ht : t.val < c
            · simp only [ht, ↓reduceDIte]
              rw [evalWireMat_lift hle1_4 hp1_4, ev1 ⟨t.val, ht⟩]
            · have htc : t.val = c := by omega
              simp only [ht, ↓reduceDIte]
              have hfeq : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hc⟩ : Fin R) = ⟨c, hc_lt⟩ :=
                Fin.ext htc
              rw [hfeq, evPc, evalWireMat_lift hle3 hp3, evL, evR]
      obtain ⟨TP, hszP, hleP, P, hpP, evP⟩ := emitProd R le_rfl
      -- Recombine the `b × b` output blocks `C_{bi, bj} = ∑ t : Fin R, W t bi bj • P_t`:
      obtain ⟨TC, hszC, hleC, Wflat, hpC, evC⟩ :=
        pushMatGrid TP (1 + 3 * R) (evalWireMat T A * evalWireMat T B)
          (fun T0 hble0 hbpres0 x y => by
            let px := powBlockEquiv b k x
            let py := powBlockEquiv b k y
            let cf : Fin R → F := fun t => S.W t px.1 py.1
            let wr : Fin R → Fin T0.size := fun t =>
              ⟨(P t px.2 py.2).val, Nat.lt_of_lt_of_le (P t px.2 py.2).isLt hble0⟩
            obtain ⟨Ta, w, hsza, hlea, hpa, eva⟩ := pushScalarLinComb T0 cf wr R le_rfl
            refine ⟨Ta, w, hsza, hlea, hpa, ?_⟩
            rw [eva]
            have halg := S.evalAlg_eq_mul MA MB
            have hmul : evalWireMat T A * evalWireMat T B = joinBlockPow (MA * MB) := by
              rw [← splitBlockPow_mul, joinBlockPow_splitBlockPow]
            rw [hmul, ← halg]
            simp only [joinBlockPow, BilinMatMulScheme.evalAlg, Matrix.of_apply,
              Matrix.sum_apply, Matrix.smul_apply]
            refine Finset.sum_congr rfl fun t _ => ?_
            have ht : T0.evalGate (wr t) = prodVal t px.2 py.2 := by
              have h1 := hbpres0 (P t px.2 py.2)
              have h2 := congrFun (congrFun (evP t) px.2) py.2
              simpa [wr, evalWireMat] using h1.trans h2
            rw [ht])
      have hsz_final : TC.size ≤ T.size + bilinGateCount b R (k + 1) := by
        simp only [bilinGateCount, bilinLevelConst]
        have hpow : b ^ (k + 1) * b ^ (k + 1) = (b * b) * (b ^ k * b ^ k) := by
          rw [Nat.pow_succ]; ring
        rw [hpow] at hszC
        have hrearr :
            R * (2 * (b ^ k * b ^ k * (1 + 3 * (b * b))) + bilinGateCount b R k) +
              b * b * (b ^ k * b ^ k) * (1 + 3 * R) =
            R * bilinGateCount b R k +
              (2 * R * (1 + 3 * (b * b)) + b * b * (1 + 3 * R)) * (b ^ k * b ^ k) := by ring
        omega
      exact ⟨TC, hsz_final, le_trans hleP hleC, Wflat, fun v => (hpC _).trans (hpP v), evC⟩

/- **General Zero-Padded `BilinMatMulScheme` Compiler (`pushBilinSchemeGeneral`):**
For ANY `S : BilinMatMulScheme F b R` with `2 ≤ b` and `b ^ 2 < R`, multiplies arbitrary `m × m`
wire matrices on `NCTape F n` in at most `(R + bilinLevelConst b R) * R ^ (Nat.clog b m)` gates. -/
private noncomputable def pushBilinSchemeGeneral {F : Type*} [CommSemiring F] {n m b R : Nat}
    (S : BilinMatMulScheme F b R) (hb : 2 ≤ b) (hR : b ^ 2 < R)
    (T : NCTape F n) (zeroWire : Fin T.size) (hz : T.evalGate zeroWire = 0)
    (A B : Fin m → Fin m → Fin T.size) :
    Σ' (T' : NCTape F n)
      (_hsz : T'.size ≤ T.size + (R + bilinLevelConst b R) * R ^ (Nat.clog b m))
      (hle : T.size ≤ T'.size)
      (W : Fin m → Fin m → Fin T'.size),
      (∀ v : Fin T.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T.evalGate v) ∧
      evalWireMat T' W = evalWireMat T A * evalWireMat T B := by
  let r := Nat.clog b m
  have hm_le : m ≤ b ^ r := Nat.le_pow_clog (by omega) m
  obtain ⟨T', hsz', hle', Wpad, hpres', hev'⟩ :=
    pushBilinSchemePow S r T (zeroPadWireMat hm_le zeroWire A) (zeroPadWireMat hm_le zeroWire B)
  have hbound := bilinGateCount_le hR r
  refine ⟨T', le_trans hsz' (Nat.add_le_add_left hbound T.size), hle',
    sliceWireMat hm_le Wpad, hpres', ?_⟩
  funext i j
  have h1 : evalWireMat T' (sliceWireMat hm_le Wpad) i j =
      evalWireMat T' Wpad ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm_le⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm_le⟩ := rfl
  rw [h1, hev']
  exact slice_zeroPad_mul' hm_le zeroWire hz A B i j

/-! ## Section 4: Efficient Alignment (`Lemma 11`) & Single-Step Decoding (`Lemma 4`) -/

/-- Exact size-preserving lifter from `NCCircuit F (m ^ 3)` to `AlignedCircuit3 F m`, mapping each
variable `x_i` to the aligned triple `y_{0, d₀} y_{1, d₁} y_{2, d₂}`. -/
def ncCircuitToAligned3 {F : Type*} {m : Nat} (D : NCCircuit F (m ^ 3)) : AlignedCircuit3 F m where
  size := D.size
  gates k :=
    match D.gate k with
    | .const c => .const c
    | .var x =>
        let d := xToDigits x
        .triple d.1 d.2.1 d.2.2
    | .add a b => .add a b
    | .mul a b => .mul a b
  out := D.out

/-- `ncCircuitToAligned3 D` has identical size `D.size` and evaluates to `liftPoly3 m D.evalOut`. -/
theorem ncCircuitToAligned3_evalOut {F : Type*} [CommSemiring F] {m : Nat}
    (D : NCCircuit F (m ^ 3)) :
    (ncCircuitToAligned3 D).evalOut = liftPoly3 m D.evalOut := by
  have aux : ∀ k (hk : k < D.size),
      (ncCircuitToAligned3 D).toAlignedTape3.evalGate ⟨k, hk⟩ =
        liftPoly3 m (D.evalGate ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        unfold AlignedTape3.evalGate
        rw [AlignedTape3.evalGateAux]
        cases hg : D.gate ⟨k, hk⟩ with
        | const c =>
            have h1 : (ncCircuitToAligned3 D).gates ⟨k, hk⟩ = .const c := by
              simp [ncCircuitToAligned3, hg]
            rw [h1, D.evalGate_const ⟨k, hk⟩ c hg, liftPoly3_ncConst]
        | var x =>
            have h1 : (ncCircuitToAligned3 D).gates ⟨k, hk⟩ =
                .triple (xToDigits x).1 (xToDigits x).2.1 (xToDigits x).2.2 := by
              simp [ncCircuitToAligned3, hg]
            rw [h1, D.evalGate_var ⟨k, hk⟩ x hg, liftPoly3_ncVar]; rfl
        | add a b =>
            have h1 : (ncCircuitToAligned3 D).gates ⟨k, hk⟩ = .add a b := by
              simp [ncCircuitToAligned3, hg]
            rw [h1, D.evalGate_add ⟨k, hk⟩ a b hg, map_add]
            exact congrArg₂ (· + ·) (ih a.val a.isLt _) (ih b.val b.isLt _)
        | mul a b =>
            have h1 : (ncCircuitToAligned3 D).gates ⟨k, hk⟩ = .mul a b := by
              simp [ncCircuitToAligned3, hg]
            rw [h1, D.evalGate_mul ⟨k, hk⟩ a b hg, map_mul]
            exact congrArg₂ (· * ·) (ih a.val a.isLt _) (ih b.val b.isLt _)
  exact aux D.out.val D.out.isLt

/- Generic lowering of a `MatCircuit F m n` to an `NCTape F n` parameterized by a single-step
`m × m` matrix-multiplication emitter with gate budget `Mcost`. -/
private noncomputable def compileMatCircuitPrefix {F : Type*} [Semiring F] {m n : Nat}
    (M : MatCircuit F m n) (Mcost : Nat) (hMge : m * m ≤ Mcost)
    (T_init : NCTape F n)
    (mulEmit : ∀ (T0 : NCTape F n) (hble : T_init.size ≤ T0.size)
        (_hbpres : ∀ x : Fin T_init.size,
          T0.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hble⟩ = T_init.evalGate x)
        (A B : Fin m → Fin m → Fin T0.size),
      Σ' (T' : NCTape F n) (_hsz : T'.size ≤ T0.size + Mcost) (hle : T0.size ≤ T'.size)
        (W : Fin m → Fin m → Fin T'.size),
        (∀ v : Fin T0.size, T'.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt hle⟩ = T0.evalGate v) ∧
        evalWireMat T' W = evalWireMat T0 A * evalWireMat T0 B) :
    ∀ (k : Nat) (_hk : k ≤ M.size),
      Σ' (T : NCTape F n)
        (_hsz : T.size ≤ T_init.size + k * Mcost) (hle : T_init.size ≤ T.size)
        (wire : Fin k → Fin m → Fin m → Fin T.size),
        (∀ x : Fin T_init.size,
          T.evalGate ⟨x.val, Nat.lt_of_lt_of_le x.isLt hle⟩ = T_init.evalGate x) ∧
        ∀ v : Fin k, evalWireMat T (wire v) = M.evalGate ⟨v.val, Nat.lt_of_lt_of_le v.isLt _hk⟩
  | 0, _ =>
      ⟨T_init, by simp, le_rfl, fun v => Fin.elim0 v, fun _ => rfl, fun v => Fin.elim0 v⟩
  | k + 1, hk => by
      have hk_lt : k < M.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨T0, hsz0, hle0, wire0, hp0, ev0⟩ :=
        compileMatCircuitPrefix M Mcost hMge T_init mulEmit k (Nat.le_of_lt hk_lt)
      cases hmg : M.gates ⟨k, hk_lt⟩ with
      | leaf A =>
          obtain ⟨T1, hsz1, hle1, Wk, hp1, evk⟩ := pushMatLeaf T0 A
          have hsz_out : T1.size ≤ T_init.size + (k + 1) * Mcost := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Fin m → Fin m → Fin T1.size := fun v =>
            if hv : v.val < k then liftWireMat hle1 (wire0 ⟨v.val, hv⟩) else Wk
          refine ⟨T1, hsz_out, le_trans hle0 hle1, wire1, fun x => (hp1 _).trans (hp0 x), fun v => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            rw [evalWireMat_lift hle1 hp1, ev0 ⟨v.val, hv⟩]
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin M.size) = ⟨k, hk_lt⟩ :=
              Fin.ext hvk
            rw [hfeq, evk]; unfold MatCircuit.evalGate
            rw [MatCircuit.evalGateAux_unfold M k hk_lt, hmg]
      | add a b =>
          obtain ⟨T1, hsz1, hle1, Wk, hp1, evk⟩ := pushMatAdd T0 (wire0 a) (wire0 b)
          have hsz_out : T1.size ≤ T_init.size + (k + 1) * Mcost := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Fin m → Fin m → Fin T1.size := fun v =>
            if hv : v.val < k then liftWireMat hle1 (wire0 ⟨v.val, hv⟩) else Wk
          refine ⟨T1, hsz_out, le_trans hle0 hle1, wire1, fun x => (hp1 _).trans (hp0 x), fun v => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            rw [evalWireMat_lift hle1 hp1, ev0 ⟨v.val, hv⟩]
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin M.size) = ⟨k, hk_lt⟩ :=
              Fin.ext hvk
            rw [hfeq, evk, ev0 a, ev0 b]; unfold MatCircuit.evalGate
            rw [MatCircuit.evalGateAux_unfold M k hk_lt, hmg]
      | mul a b =>
          obtain ⟨T1, hsz1, hle1, Wk, hp1, evk⟩ := mulEmit T0 hle0 hp0 (wire0 a) (wire0 b)
          have hsz_out : T1.size ≤ T_init.size + (k + 1) * Mcost := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          let wire1 : Fin (k + 1) → Fin m → Fin m → Fin T1.size := fun v =>
            if hv : v.val < k then liftWireMat hle1 (wire0 ⟨v.val, hv⟩) else Wk
          refine ⟨T1, hsz_out, le_trans hle0 hle1, wire1, fun x => (hp1 _).trans (hp0 x), fun v => ?_⟩
          dsimp only [wire1]
          by_cases hv : v.val < k
          · simp only [hv, ↓reduceDIte]
            rw [evalWireMat_lift hle1 hp1, ev0 ⟨v.val, hv⟩]
          · have hvk : v.val = k := by omega
            simp only [hv, ↓reduceDIte]
            have hfeq : (⟨v.val, Nat.lt_of_lt_of_le v.isLt hk⟩ : Fin M.size) = ⟨k, hk_lt⟩ :=
              Fin.ext hvk
            rw [hfeq, evk, ev0 a, ev0 b]; unfold MatCircuit.evalGate
            rw [MatCircuit.evalGateAux_unfold M k hk_lt, hmg]

/-- Helper: `m * m ≤ 9 * 7 ^ (Nat.clog 2 m)` for all `m : Nat`. -/
private theorem sq_le_nine_mul_seven_pow_clog (m : Nat) :
    m * m ≤ 9 * 7 ^ (Nat.clog 2 m) := by
  have hm : m ≤ 2 ^ (Nat.clog 2 m) := Nat.le_pow_clog (by decide) m
  have hsq : m * m ≤ 4 ^ (Nat.clog 2 m) := by
    calc m * m ≤ 2 ^ (Nat.clog 2 m) * 2 ^ (Nat.clog 2 m) := Nat.mul_le_mul hm hm
      _ = (2 * 2) ^ (Nat.clog 2 m) := (Nat.mul_pow 2 2 _).symm
      _ = 4 ^ (Nat.clog 2 m) := rfl
  have h47 : 4 ^ (Nat.clog 2 m) ≤ 7 ^ (Nat.clog 2 m) := Nat.pow_le_pow_left (by decide) _
  omega

/-- Helper: for any `b ≥ 2`, `R ≥ 1`, and `m ≥ 1`, `(R : ℝ) ^ (Nat.clog b m) ≤ R * (m : ℝ) ^ (Real.logb b R)`. -/
theorem pow_clog_le_mul_rpow_logb {b R m : Nat} (hb : 2 ≤ b) (hR : 1 ≤ R) (hm : 1 ≤ m) :
    ((R : ℝ) ^ (Nat.clog b m)) ≤ (R : ℝ) * (m : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ)) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog_nonneg : 0 ≤ Real.logb (b : ℝ) (R : ℝ) :=
    Real.logb_nonneg hb_gt1 (by exact_mod_cast hR)
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.clog_one_right, pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
    exact_mod_cast hR
  · have hm_ge2 : 2 ≤ m := by omega
    have hr_pos : 1 ≤ Nat.clog b m := by
      have h0 : Nat.clog b m ≠ 0 := by
        intro h; have := Nat.le_pow_clog (by omega : 1 < b) m; rw [h, pow_zero] at this; omega
      omega
    have hlt : b ^ (Nat.clog b m - 1) < m := by
      have h := Nat.pow_pred_clog_lt_self (by omega : 1 < b) (by omega : 1 < m)
      exact h
    have hlt_real : ((b : ℝ) ^ (Nat.clog b m - 1)) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt hlt
    have hpow_eq : (R : ℝ) ^ (Nat.clog b m) = (R : ℝ) * (R : ℝ) ^ (Nat.clog b m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ, mul_comm]
    rw [hpow_eq]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR_pos)
    have hbase : (b : ℝ) ^ Real.logb (b : ℝ) (R : ℝ) = (R : ℝ) :=
      Real.rpow_logb hb_pos (ne_of_gt hb_gt1) hR_pos
    have hrew : (R : ℝ) ^ (Nat.clog b m - 1) =
        ((b : ℝ) ^ (Nat.clog b m - 1)) ^ Real.logb (b : ℝ) (R : ℝ) := by
      rw [← Real.rpow_natCast (b : ℝ), ← Real.rpow_mul (le_of_lt hb_pos),
        mul_comm ((Nat.clog b m - 1 : Nat) : ℝ), Real.rpow_mul (le_of_lt hb_pos),
        hbase, Real.rpow_natCast]
    rw [hrew]
    exact Real.rpow_le_rpow (by positivity) hlt_real hlog_nonneg

/-- **Unconditional Strassen `Lemma 11` (`cilm18_lemma11_efficient_alignment_strassen`):**
Over EVERY `[CommRing F]` (every field of characteristic `0, 2, 3, 5, p`) and `0 < m`, any
`PinnedCircuit3 F m` computing a 3-aligned polynomial compiles into an `AlignedCircuit3 F m`
of size at most `2 + (P.size + 1) * (9 * 7 ^ (Nat.clog 2 m))` (which is `O(P.size · m^{\log_2 7})`). -/
theorem cilm18_lemma11_efficient_alignment_strassen {F : Type*} [CommRing F] {m : Nat}
    (hm : 0 < m) (P : PinnedCircuit3 F m) (hf : IsAligned3Poly P.evalOut) :
    ∃ A : AlignedCircuit3 F m,
      A.size ≤ 2 + (P.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) ∧
      A.evalOut = P.evalOut ∧
      A.toDecodedCircuit.evalOut = decodePoly3 m P.evalOut := by
  let M := cilm18_lemma13_pinned_to_matCircuit_build P
  have ⟨hMsz, hMout⟩ := cilm18_lemma13_pinned_to_matCircuit hm P hf
  let T_empty : NCTape F (m ^ 3) := ⟨0, fun k => Fin.elim0 k⟩
  let T_z := T_empty.push (.const 0)
  let T_init := T_z.push (.const (-1))
  let zeroW : Fin T_init.size := ⟨0, by simp [T_init, T_z, T_empty, NCTape.push]⟩
  let negOneW : Fin T_init.size := ⟨1, by simp [T_init, T_z, T_empty, NCTape.push]⟩
  have hz : T_init.evalGate zeroW = 0 := by
    have e1 := T_z.push_evalGate_castSucc (.const (-1)) ⟨0, by simp [T_z, T_empty, NCTape.push]⟩
    have e2 := ncTape_push_const T_empty (0 : F)
    simpa [T_init, T_z, zeroW, ncConst] using e1.trans e2
  have hneg : T_init.evalGate negOneW = ncConst (-1) := by
    have e := ncTape_push_const T_z (-1 : F)
    have hidx : (⟨T_z.size, Nat.lt_succ_self T_z.size⟩ : Fin T_init.size) = negOneW :=
      Fin.ext (by simp [T_z, T_empty, NCTape.push, negOneW])
    rw [hidx] at e; exact e
  obtain ⟨Tf, hszf, hlef, wire, hpf, evf⟩ :=
    compileMatCircuitPrefix M (9 * 7 ^ (Nat.clog 2 m)) (sq_le_nine_mul_seven_pow_clog m) T_init
      (fun T0 hble0 hbpres0 A B =>
        pushStrassenGeneral T0 ⟨zeroW.val, Nat.lt_of_lt_of_le zeroW.isLt hble0⟩
          ⟨negOneW.val, Nat.lt_of_lt_of_le negOneW.isLt hble0⟩
          ((hbpres0 zeroW).trans hz) ((hbpres0 negOneW).trans hneg) A B)
      M.size le_rfl
  let D : NCCircuit F (m ^ 3) := Tf.toCircuit (wire M.out ⟨0, hm⟩ ⟨0, hm⟩)
  have hDev : D.evalOut = decodePoly3 m P.evalOut := by
    rw [Tf.toCircuit_evalOut]
    have h1 := congrFun (congrFun (evf M.out) ⟨0, hm⟩) ⟨0, hm⟩
    exact h1.trans hMout
  refine ⟨ncCircuitToAligned3 D, ?_, ?_, ?_⟩
  · change Tf.size ≤ _
    rw [hMsz] at hszf; exact hszf
  · rw [ncCircuitToAligned3_evalOut, hDev]
    exact liftPoly3_decodePoly3_of_isAligned3 hf
  · rw [AlignedCircuit3.toDecodedCircuit_evalOut, ncCircuitToAligned3_evalOut, hDev,
      liftPoly3_decodePoly3_of_isAligned3 hf]

/-- **General Bilinear `Lemma 11` (`cilm18_lemma11_efficient_alignment_bilinear`):**
For ANY `S : BilinMatMulScheme F b R` (`2 ≤ b`, `b ^ 2 < R`) over ANY `[CommSemiring F]`, any
`PinnedCircuit3 F m` (`0 < m`) compiles into an `AlignedCircuit3 F m` of size at most
`1 + (P.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m))`. -/
theorem cilm18_lemma11_efficient_alignment_bilinear {F : Type*} [CommSemiring F] {m b R : Nat}
    (hm : 0 < m) (S : BilinMatMulScheme F b R) (hb : 2 ≤ b) (hR : b ^ 2 < R)
    (P : PinnedCircuit3 F m) (hf : IsAligned3Poly P.evalOut) :
    ∃ A : AlignedCircuit3 F m,
      A.size ≤ 1 + (P.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) ∧
      A.evalOut = P.evalOut ∧
      A.toDecodedCircuit.evalOut = decodePoly3 m P.evalOut := by
  let M := cilm18_lemma13_pinned_to_matCircuit_build P
  have ⟨hMsz, hMout⟩ := cilm18_lemma13_pinned_to_matCircuit hm P hf
  let T_empty : NCTape F (m ^ 3) := ⟨0, fun k => Fin.elim0 k⟩
  let T_init := T_empty.push (.const 0)
  let zeroW : Fin T_init.size := ⟨0, by simp [T_init, T_empty, NCTape.push]⟩
  have hz : T_init.evalGate zeroW = 0 := by
    have e := ncTape_push_const T_empty (0 : F)
    have hidx : (⟨T_empty.size, Nat.lt_succ_self T_empty.size⟩ : Fin T_init.size) = zeroW :=
      Fin.ext (by simp [T_empty, zeroW])
    rw [hidx] at e; simpa [ncConst] using e
  have hMge : m * m ≤ (R + bilinLevelConst b R) * R ^ (Nat.clog b m) := by
    have hm_le : m ≤ b ^ (Nat.clog b m) := Nat.le_pow_clog (by omega) m
    have hsq : m * m ≤ (b ^ 2) ^ (Nat.clog b m) := by
      calc m * m ≤ b ^ (Nat.clog b m) * b ^ (Nat.clog b m) := Nat.mul_le_mul hm_le hm_le
        _ = (b * b) ^ (Nat.clog b m) := (Nat.mul_pow b b _).symm
        _ = (b ^ 2) ^ (Nat.clog b m) := by rw [Nat.pow_two]
    have hleR : (b ^ 2) ^ (Nat.clog b m) ≤ R ^ (Nat.clog b m) :=
      Nat.pow_le_pow_left (Nat.le_of_lt hR) _
    have hR1 : 1 ≤ R + bilinLevelConst b R := by omega
    exact le_trans (le_trans hsq hleR) (Nat.le_mul_of_pos_left _ hR1)
  obtain ⟨Tf, hszf, hlef, wire, hpf, evf⟩ :=
    compileMatCircuitPrefix M ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) hMge T_init
      (fun T0 hble0 hbpres0 A B =>
        pushBilinSchemeGeneral S hb hR T0 ⟨zeroW.val, Nat.lt_of_lt_of_le zeroW.isLt hble0⟩
          ((hbpres0 zeroW).trans hz) A B)
      M.size le_rfl
  let D : NCCircuit F (m ^ 3) := Tf.toCircuit (wire M.out ⟨0, hm⟩ ⟨0, hm⟩)
  have hDev : D.evalOut = decodePoly3 m P.evalOut := by
    rw [Tf.toCircuit_evalOut]
    have h1 := congrFun (congrFun (evf M.out) ⟨0, hm⟩) ⟨0, hm⟩
    exact h1.trans hMout
  refine ⟨ncCircuitToAligned3 D, ?_, ?_, ?_⟩
  · change Tf.size ≤ _
    rw [hMsz] at hszf; exact hszf
  · rw [ncCircuitToAligned3_evalOut, hDev]
    exact liftPoly3_decodePoly3_of_isAligned3 hf
  · rw [AlignedCircuit3.toDecodedCircuit_evalOut, ncCircuitToAligned3_evalOut, hDev,
      liftPoly3_decodePoly3_of_isAligned3 hf]

/-- **Single-Step Naive Circuit Decoding (`Lemma 4`, `cilm18_lemma4_circuit_decoding_naive`):**
Over EVERY `[CommSemiring F]` (including `F = Nat`), if `C : NCCircuit F (3 * m)` computes
`liftPoly3 m f` (`0 < m`), then there exists `D : NCCircuit F (m ^ 3)` computing `f` of size
at most `(82 * C.size + 1) * (m * m * (1 + 2 * m))`. -/
theorem cilm18_lemma4_circuit_decoding_naive {F : Type*} [CommSemiring F] {m : Nat}
    (hm : 0 < m) (f : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m))
    (hC : C.evalOut = liftPoly3 m f) :
    ∃ D : NCCircuit F (m ^ 3),
      D.size ≤ (82 * C.size + 1) * (m * m * (1 + 2 * m)) ∧
      D.evalOut = f := by
  have haligned : IsAligned3Poly C.evalOut := hC ▸ liftPoly3_isAligned3 m f
  set P := cilm18_lemma9_general_to_pinned_build C
  have ⟨hPsz, hPev⟩ := cilm18_lemma9_general_to_pinned C haligned
  change P.size ≤ 82 * C.size at hPsz
  change P.evalOut = C.evalOut at hPev
  set M := cilm18_lemma13_pinned_to_matCircuit_build P
  have ⟨hMsz, hMout⟩ := cilm18_lemma13_pinned_to_matCircuit hm P (hPev ▸ haligned)
  change M.size = P.size + 1 at hMsz
  change M.evalOut ⟨0, hm⟩ ⟨0, hm⟩ = decodePoly3 m P.evalOut at hMout
  let T_init : NCTape F (m ^ 3) := ⟨0, fun k => Fin.elim0 k⟩
  have hMge : m * m ≤ m * m * (1 + 2 * m) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨Tf, hszf, _, wire, _, evf⟩ :=
    compileMatCircuitPrefix M (m * m * (1 + 2 * m)) hMge T_init
      (fun T0 _ _ A B => pushNaiveMatMul T0 A B) M.size le_rfl
  let D : NCCircuit F (m ^ 3) := Tf.toCircuit (wire M.out ⟨0, hm⟩ ⟨0, hm⟩)
  refine ⟨D, ?_, ?_⟩
  · change Tf.size ≤ _
    have h1 : M.size ≤ 82 * C.size + 1 := by omega
    have h2 : M.size * (m * m * (1 + 2 * m)) ≤ (82 * C.size + 1) * (m * m * (1 + 2 * m)) :=
      Nat.mul_le_mul_right _ h1
    have hsz0 : Tf.size ≤ M.size * (m * m * (1 + 2 * m)) := by simpa [T_init] using hszf
    exact le_trans hsz0 h2
  · rw [Tf.toCircuit_evalOut]
    have h1 := congrFun (congrFun (evf M.out) ⟨0, hm⟩) ⟨0, hm⟩
    change evalWireMat Tf (wire M.out) ⟨0, hm⟩ ⟨0, hm⟩ = f
    rw [h1]
    change M.evalOut ⟨0, hm⟩ ⟨0, hm⟩ = f
    rw [hMout, hPev, hC, decodePoly3_liftPoly3]

/-- **Single-Step Strassen Circuit Decoding (`Lemma 4`, `cilm18_lemma4_circuit_decoding_strassen`):**
Over EVERY `[CommRing F]` (hence EVERY field of characteristic `0, 2, 3, 5, p`) and `0 < m`,
if `C : NCCircuit F (3 * m)` computes `liftPoly3 m f`, then there exists `D : NCCircuit F (m ^ 3)`
computing `f` with BOTH:
1. Exact `Nat` gate bound `D.size ≤ 2 + (82 * C.size + 1) * (9 * 7 ^ (Nat.clog 2 m))`, AND
2. Real exponent bound `(D.size : ℝ) ≤ 5355 * (C.size : ℝ) * (m : ℝ) ^ (Real.logb 2 7)`
   (since `C.size ≥ 1` whenever `C` has an output wire `C.out : Fin C.size`). -/
theorem cilm18_lemma4_circuit_decoding_strassen {F : Type*} [CommRing F] {m : Nat}
    (hm : 0 < m) (f : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m))
    (hC : C.evalOut = liftPoly3 m f) :
    ∃ D : NCCircuit F (m ^ 3),
      D.size ≤ 2 + (82 * C.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) ∧
      ((D.size : ℝ) ≤ 5355 * (C.size : ℝ) * (m : ℝ) ^ (Real.logb 2 7)) ∧
      D.evalOut = f := by
  have haligned : IsAligned3Poly C.evalOut := hC ▸ liftPoly3_isAligned3 m f
  set P := cilm18_lemma9_general_to_pinned_build C
  have ⟨hPsz, hPev⟩ := cilm18_lemma9_general_to_pinned C haligned
  change P.size ≤ 82 * C.size at hPsz
  change P.evalOut = C.evalOut at hPev
  obtain ⟨A, hAsz, _, hAdec⟩ :=
    cilm18_lemma11_efficient_alignment_strassen hm P (hPev ▸ haligned)
  refine ⟨A.toDecodedCircuit, ?_, ?_, ?_⟩
  · change A.size ≤ _
    have h1 : P.size + 1 ≤ 82 * C.size + 1 := by omega
    have h2 : (P.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) ≤
        (82 * C.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) := Nat.mul_le_mul_right _ h1
    omega
  · have hCpos : 1 ≤ C.size := C.one_le_size
    have hnat : A.size ≤ 2 + (82 * C.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) := by
      have h1 : P.size + 1 ≤ 82 * C.size + 1 := by omega
      have h2 := Nat.mul_le_mul_right (9 * 7 ^ (Nat.clog 2 m)) h1
      omega
    have h7pos : 1 ≤ 7 ^ (Nat.clog 2 m) := Nat.one_le_pow _ 7 (by decide)
    have hnat2 : A.size ≤ 765 * C.size * 7 ^ (Nat.clog 2 m) := by
      have h83 : 82 * C.size + 1 ≤ 83 * C.size := by omega
      have h2 : 2 ≤ 18 * C.size * 7 ^ (Nat.clog 2 m) := by nlinarith
      have hmul : (82 * C.size + 1) * (9 * 7 ^ (Nat.clog 2 m)) ≤
          747 * C.size * 7 ^ (Nat.clog 2 m) := by nlinarith
      have hsum : 18 * C.size * 7 ^ (Nat.clog 2 m) + 747 * C.size * 7 ^ (Nat.clog 2 m) =
          765 * C.size * 7 ^ (Nat.clog 2 m) := by ring
      omega
    have hreal : (A.size : ℝ) ≤ 765 * (C.size : ℝ) * (7 : ℝ) ^ (Nat.clog 2 m) := by
      exact_mod_cast hnat2
    have hpow := pow_clog_le_mul_rpow_logb (b := 2) (R := 7) (m := m) (by decide) (by decide) hm
    have hCnn : (0 : ℝ) ≤ 765 * (C.size : ℝ) := by positivity
    calc (A.toDecodedCircuit.size : ℝ) = (A.size : ℝ) := rfl
      _ ≤ 765 * (C.size : ℝ) * (7 : ℝ) ^ (Nat.clog 2 m) := hreal
      _ ≤ 765 * (C.size : ℝ) * ((7 : ℝ) * (m : ℝ) ^ (Real.logb 2 7)) := by
            have := mul_le_mul_of_nonneg_left hpow hCnn
            simpa [Nat.cast_ofNat] using this
      _ = 5355 * (C.size : ℝ) * (m : ℝ) ^ (Real.logb 2 7) := by ring
  · rw [hAdec, hPev, hC, decodePoly3_liftPoly3]

/-- Explicit real overhead constant for general bilinear `Lemma 4`:
`84 * R * (R + bilinLevelConst b R)`. -/
def bilinDecodingConst (b R : Nat) : Nat :=
  84 * R * (R + bilinLevelConst b R)

/-- **Single-Step General Bilinear Circuit Decoding (`Lemma 4`,
`cilm18_lemma4_circuit_decoding_bilinear`):**
For ANY order-preserving `S : BilinMatMulScheme F b R` (`2 ≤ b`, `b ^ 2 < R`) over ANY
`[CommSemiring F]`, if `C : NCCircuit F (3 * m)` (`0 < m`) computes `liftPoly3 m f`, then there
exists `D : NCCircuit F (m ^ 3)` computing `f` with
`(D.size : ℝ) ≤ (bilinDecodingConst b R : ℝ) * (C.size : ℝ) * (m : ℝ) ^ (Real.logb b R)`. -/
theorem cilm18_lemma4_circuit_decoding_bilinear {F : Type*} [CommSemiring F] {m b R : Nat}
    (hm : 0 < m) (S : BilinMatMulScheme F b R) (hb : 2 ≤ b) (hR : b ^ 2 < R)
    (f : NCPoly F (m ^ 3)) (C : NCCircuit F (3 * m))
    (hC : C.evalOut = liftPoly3 m f) :
    ∃ D : NCCircuit F (m ^ 3),
      D.size ≤ 1 + (82 * C.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) ∧
      ((D.size : ℝ) ≤ (bilinDecodingConst b R : ℝ) * (C.size : ℝ) *
        (m : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ))) ∧
      D.evalOut = f := by
  have haligned : IsAligned3Poly C.evalOut := hC ▸ liftPoly3_isAligned3 m f
  set P := cilm18_lemma9_general_to_pinned_build C
  have ⟨hPsz, hPev⟩ := cilm18_lemma9_general_to_pinned C haligned
  change P.size ≤ 82 * C.size at hPsz
  change P.evalOut = C.evalOut at hPev
  obtain ⟨A, hAsz, _, hAdec⟩ :=
    cilm18_lemma11_efficient_alignment_bilinear hm S hb hR P (hPev ▸ haligned)
  refine ⟨A.toDecodedCircuit, ?_, ?_, ?_⟩
  · change A.size ≤ _
    have h1 : P.size + 1 ≤ 82 * C.size + 1 := by omega
    have h2 := Nat.mul_le_mul_right ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) h1
    omega
  · have hCpos : 1 ≤ C.size := C.one_le_size
    have hRpos : 1 ≤ R := by nlinarith
    have hRpow : 1 ≤ R ^ (Nat.clog b m) := Nat.one_le_pow _ R hRpos
    have hKpos : 1 ≤ R + bilinLevelConst b R := by omega
    have hnat : A.size ≤ 1 + (82 * C.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) := by
      have h1 : P.size + 1 ≤ 82 * C.size + 1 := by omega
      have h2 := Nat.mul_le_mul_right ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) h1
      omega
    have hnat2 : A.size ≤ 84 * (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) := by
      have h83 : 82 * C.size + 1 ≤ 83 * C.size := by omega
      have h1le : 1 ≤ (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) := by
        have h1 : 1 ≤ (R + bilinLevelConst b R) * C.size := Nat.mul_le_mul hKpos hCpos
        exact Nat.mul_le_mul h1 hRpow
      have hmul : (82 * C.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) ≤
          83 * (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) := by
        calc (82 * C.size + 1) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m))
            ≤ (83 * C.size) * ((R + bilinLevelConst b R) * R ^ (Nat.clog b m)) :=
                Nat.mul_le_mul_right _ h83
          _ = 83 * (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) := by ring
      have hsum : (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) +
            83 * (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) =
          84 * (R + bilinLevelConst b R) * C.size * R ^ (Nat.clog b m) := by ring
      omega
    have hreal : (A.size : ℝ) ≤
        (84 * (R + bilinLevelConst b R) : Nat) * (C.size : ℝ) * (R : ℝ) ^ (Nat.clog b m) := by
      exact_mod_cast hnat2
    have hpow := pow_clog_le_mul_rpow_logb hb hRpos hm
    have hnn : (0 : ℝ) ≤ (84 * (R + bilinLevelConst b R) : Nat) * (C.size : ℝ) := by positivity
    calc (A.toDecodedCircuit.size : ℝ) = (A.size : ℝ) := rfl
      _ ≤ (84 * (R + bilinLevelConst b R) : Nat) * (C.size : ℝ) * (R : ℝ) ^ (Nat.clog b m) := hreal
      _ ≤ (84 * (R + bilinLevelConst b R) : Nat) * (C.size : ℝ) *
            ((R : ℝ) * (m : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow hnn
      _ = (bilinDecodingConst b R : ℝ) * (C.size : ℝ) *
            (m : ℝ) ^ (Real.logb (b : ℝ) (R : ℝ)) := by
            unfold bilinDecodingConst; push_cast; ring
  · rw [hAdec, hPev, hC, decodePoly3_liftPoly3]

end PNP.CILM18AlignedAndMatrixCircuitCore
