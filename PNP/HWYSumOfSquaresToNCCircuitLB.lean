/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.Nisan91ExpDetPermLowerBoundTheorem
import PNP.HWYNCStructureAndTensorDecompCore

/-!
# Hrubeš–Wigderson–Yehudayoff Sum-of-Squares to Non-Commutative Circuit Lower Bounds

This module formalizes the central conditional lower-bound reduction of Pavel Hrubeš, Avi
Wigderson, and Amir Yehudayoff linking the classical Hurwitz sum-of-squares problem `SoS(N, N)`
to exponential non-commutative algebraic circuit lower bounds:

- P. Hrubeš, A. Wigderson, and A. Yehudayoff, *Non-commutative circuits and the sum-of-squares
  problem*, *Journal of the American Mathematical Society* 24(3):871–898, 2011
  (`doi:10.1090/S0894-0347-2011-00694-2`; preliminary version in *STOC '10*,
  `doi:10.1145/1806689.1806781`).

## Main Results

1. **Hurwitz Sum-of-Squares Identities and Characteristic Guard (`Section 1`):**
   - Formalizes the biquadratic polynomial `(∑ x_i^2)(∑ y_j^2)` (`biquadPoly F N`), bilinear forms
     `bilinearForm A`, sum-of-squares identities `HasSoSIdentity F N m`, signed sum-of-squares
     identities `HasSignedSoSIdentity F N m`, and bilinear product decompositions
     `HasBilinearProdDecomp F N m`.
   - Proves exact polarization equivalences under `(2 : F) ≠ 0` (and in particular `[CharZero F]`):
     `hasSignedSoSIdentity_of_hasBilinearProdDecomp` and (when `∃ I : F, I ^ 2 = -1`, e.g. `ℂ`)
     `hasSoSIdentity_of_hasBilinearProdDecomp_of_sq_neg_one`.
   - Verifies concrete classical identities (`brahmagupta_fibonacci_sos` for `N = 2, m = 2`,
     `euler_four_square_sos` for `N = 4, m = 4`, and `trivial_sos_upper_bound` for `m = N * N`)
     together with the characteristic-`≠ 2` linear rank lower bound `sos_ge_n_of_two_ne_zero`
     (`HasSoSIdentity F N m → N ≤ m` over any field with `(2 : F) ≠ 0`, and hence `[CharZero F]`).
2. **Characteristic-2 Collapse Witness (`Section 2`):**
   - Explicitly demonstrates why the `[CharZero F]` / `(2 : F) ≠ 0` hypothesis on `HWY '11` is
     strictly necessary: over `ZMod 2`, Frobenius linearity yields
     `(∑ x_i^2)(∑ y_j^2) = (∑_{i,j} x_i y_j)^2` identically for **every** `n : Nat`
     (`zmod2_sos_collapse_all_n`), giving `SoS_{𝔽₂}(n, n) = 1`!
   - Certifies concrete finite-field evaluation witnesses on `Fin 2`, `Fin 3`, and `Fin 4`
     choice-freely by `decide` (`zmod2_sos_collapse_witness_decide`), refuting `N ≤ m` for every
     `N ≥ 2` in characteristic `2` (`zmod2_refutes_sos_linear_lb`).
3. **Cut-Alignment and Quadratic Contraction of Balanced `WrapTerm`s (`Section 3`):**
   - Formalizes the degree-`4k` twin-word polynomial `ncSquare F n (2 * k)` and the linear
     quadratic-contraction operator `quadContract F n k : NCPoly F n → MvPolynomial (Fin (n^k) ⊕ Fin (n^k)) F`,
     proving `quadContract_ncSquare_eq_biquadPoly`.
   - Proves the exact interval cut-alignment theorem (`hwy_interval_alignment_le_k`): every
     balanced interval `[a, a + m) ⊆ [0, 4k)` with `k ≤ m ≤ 3k` has symmetric difference of size
     `≤ k` with one of the three aligned windows `[0, 2k)`, `[k, 3k)`, or `[2k, 4k)`.
   - Deduces `wrapTerm_quadContract_decomp`: the quadratic contraction of every balanced
     `WrapTerm F n (4 * k)` decomposes into at most `n ^ k` bilinear products
     `bilinearForm A * bilinearForm B`.
4. **HWY '11 Conditional Superpolynomial / Exponential NC-Circuit Lower Bounds (`Section 4`):**
   - Combines Module 1's `hwy11_balanced_structure_decomp` and Strassen homogenization with
     `wrapTerm_quadContract_decomp` to prove `hwy11_homogCircuit_to_bilinProd` and
     `hwy11_generalCircuit_to_sos`.
   - Constructs the explicit `{0, x_0, x_1}` matrix projection `permToSquareMap k` proving
     `ncSubstOpt_ncPerm_eq_ncSquare`: substituting into `ncPerm F (4 * k)` recovers
     `ncSquare F 2 (2 * k)` identically without increasing circuit size.
   - Concludes the master conditional lower-bound theorem
     `hwy11_sos_superlinear_implies_exp_ncPerm_lb` (strictly guarded by `[CharZero F]`): a
     superlinear lower bound `SoS_F(2^k, 2^k) ≥ 2^k · g(k)` (in particular `2^{k(1 + ε)}`) forces
     corresponding superpolynomial / exponential non-commutative circuit lower bounds for both
     `ncSquare F 2 (2 * k)` and `ncPerm F (4 * k)`.

## Prior Art and Credits

This formalization extends `PNP.HWYNCStructureAndTensorDecompCore` and
`PNP.Nisan91ExpDetPermLowerBoundTheorem` (`ncPerm`, `ncPal`), and is cleanly partitioned from the
matrix-identity and non-commutative rank libraries in
`https://github.com/google-deepmind/formal-papers` (`AmitsurLevitzki*.lean`, `NoncommRank.lean`)
and `https://github.com/cslib-community/cslib-frontier` (`HittingSet/NoncommABP.lean`,
`GeneralABP.lean`).
-/

set_option autoImplicit false

namespace PNP.HWYSumOfSquaresToNCCircuitLB

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.HWYNCStructureAndTensorDecompCore

/-! ## Section 1: Hurwitz Sum-of-Squares Identities and Characteristic Guard -/

/-- Left-block commutative variable `X_i` in `MvPolynomial (Fin N ⊕ Fin N) R`. -/
noncomputable def xVar {R : Type*} [CommSemiring R] {N : Nat} (i : Fin N) :
    MvPolynomial (Fin N ⊕ Fin N) R :=
  MvPolynomial.X (Sum.inl i)

/-- Right-block commutative variable `Y_j` in `MvPolynomial (Fin N ⊕ Fin N) R`. -/
noncomputable def yVar {R : Type*} [CommSemiring R] {N : Nat} (j : Fin N) :
    MvPolynomial (Fin N ⊕ Fin N) R :=
  MvPolynomial.X (Sum.inr j)

/-- Classical Hurwitz biquadratic sum-of-squares polynomial
`(∑_{i : Fin N} X_i^2) * (∑_{j : Fin N} Y_j^2)`. -/
noncomputable def biquadPoly (R : Type*) [CommSemiring R] (N : Nat) :
    MvPolynomial (Fin N ⊕ Fin N) R :=
  (∑ i : Fin N, xVar i ^ 2) * (∑ j : Fin N, yVar j ^ 2)

/-- Bilinear form `∑_{i, j} A_{i, j} X_i Y_j` determined by an `N × N` matrix `A`. -/
noncomputable def bilinearForm {R : Type*} [CommSemiring R] {N : Nat}
    (A : Matrix (Fin N) (Fin N) R) : MvPolynomial (Fin N ⊕ Fin N) R :=
  ∑ i : Fin N, ∑ j : Fin N, MvPolynomial.C (A i j) * xVar i * yVar j

/-- Classical Hurwitz `SoS(N, N) ≤ m` identity over a commutative ring `R`:
`(∑ X_i^2)(∑ Y_j^2) = ∑_{r : Fin m} z_r(X, Y)^2` for `m` bilinear forms `z_r`. -/
def HasSoSIdentity (R : Type*) [CommSemiring R] (N m : Nat) : Prop :=
  ∃ A : Fin m → Matrix (Fin N) (Fin N) R,
    biquadPoly R N = ∑ r : Fin m, (bilinearForm (A r)) ^ 2

/-- Signed Hurwitz sum-of-squares identity `∑_{r : Fin m} ε_r z_r(X, Y)^2` with `ε_r ∈ {1, -1}`,
meaningful over arbitrary characteristic-`≠ 2` fields (without requiring `√(-1)`). -/
def HasSignedSoSIdentity (R : Type*) [CommRing R] (N m : Nat) : Prop :=
  ∃ (ε : Fin m → R) (A : Fin m → Matrix (Fin N) (Fin N) R),
    (∀ r : Fin m, ε r = 1 ∨ ε r = -1) ∧
    biquadPoly R N = ∑ r : Fin m, MvPolynomial.C (ε r) * (bilinearForm (A r)) ^ 2

/-- Bilinear product decomposition `(∑ X_i^2)(∑ Y_j^2) = ∑_{r : Fin m} g_r(X, Y) * h_r(X, Y)`
with `m` pairs of bilinear forms `(g_r, h_r)`. -/
def HasBilinearProdDecomp (R : Type*) [CommSemiring R] (N m : Nat) : Prop :=
  ∃ A B : Fin m → Matrix (Fin N) (Fin N) R,
    biquadPoly R N = ∑ r : Fin m, bilinearForm (A r) * bilinearForm (B r)

/-- Monotonicity of `HasBilinearProdDecomp` in the term count `m`. -/
theorem hasBilinearProdDecomp_mono {R : Type*} [CommSemiring R] {N m₁ m₂ : Nat}
    (h : HasBilinearProdDecomp R N m₁) (hle : m₁ ≤ m₂) :
    HasBilinearProdDecomp R N m₂ := by
  rcases h with ⟨A, B, hEq⟩
  refine ⟨fun r => if hr : r.val < m₁ then A ⟨r.val, hr⟩ else 0,
          fun r => if hr : r.val < m₁ then B ⟨r.val, hr⟩ else 0, ?_⟩
  rw [hEq]
  have hzero : bilinearForm (0 : Matrix (Fin N) (Fin N) R) = 0 := by
    simp [bilinearForm]
  let s : Finset (Fin m₂) := Finset.univ.filter fun r => r.val < m₁
  symm
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_bij (fun (r : Fin m₂) (hr : r ∈ s) => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin m₁))
      ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ heq
      have hval := congrArg Fin.val heq
      exact Fin.ext hval
    · intro r _
      refine ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
    · intro r hr
      have hlt : r.val < m₁ := (Finset.mem_filter.mp hr).2
      simp [hlt]
  · intro r _ hr
    have hnot : ¬ (r.val < m₁) := by simpa [s] using hr
    simp [hnot, hzero]

/-- Every `HasSoSIdentity R N m` is a `HasBilinearProdDecomp R N m`. -/
theorem hasBilinearProdDecomp_of_hasSoSIdentity {R : Type*} [CommSemiring R] {N m : Nat}
    (h : HasSoSIdentity R N m) : HasBilinearProdDecomp R N m := by
  rcases h with ⟨A, hEq⟩
  refine ⟨A, A, ?_⟩
  simpa [sq] using hEq

/-- Linearity of `bilinearForm` in addition. -/
theorem bilinearForm_add {R : Type*} [CommSemiring R] {N : Nat}
    (A B : Matrix (Fin N) (Fin N) R) :
    bilinearForm (A + B) = bilinearForm A + bilinearForm B := by
  unfold bilinearForm
  simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Linearity of `bilinearForm` in subtraction. -/
theorem bilinearForm_sub {R : Type*} [CommRing R] {N : Nat}
    (A B : Matrix (Fin N) (Fin N) R) :
    bilinearForm (A - B) = bilinearForm A - bilinearForm B := by
  unfold bilinearForm
  simp only [Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- Linearity of `bilinearForm` in scalar multiplication. -/
theorem bilinearForm_smul {R : Type*} [CommSemiring R] {N : Nat}
    (c : R) (A : Matrix (Fin N) (Fin N) R) :
    bilinearForm (c • A) = MvPolynomial.C c * bilinearForm A := by
  unfold bilinearForm
  rw [Finset.mul_sum]
  congr 1; funext i
  rw [Finset.mul_sum]
  congr 1; funext j
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
  ring

/-- **Polarization Lemma (`hasSignedSoSIdentity_of_hasBilinearProdDecomp`):**
Over any field `F` with `(2 : F) ≠ 0` (in particular `[CharZero F]`), every `m`-term bilinear
product decomposition yields a `2 * m`-term signed sum-of-squares identity via
`g * h = ((g + h) / 2)^2 - ((g - h) / 2)^2`. -/
theorem hasSignedSoSIdentity_of_hasBilinearProdDecomp {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {N m : Nat} (h : HasBilinearProdDecomp F N m) :
    HasSignedSoSIdentity F N (2 * m) := by
  rcases h with ⟨A, B, hEq⟩
  let inv2 : F := (2 : F)⁻¹
  let e : (Fin 2 × Fin m) ≃ Fin (2 * m) := finProdFinEquiv
  let ε : Fin (2 * m) → F := fun idx => if (e.symm idx).1 = 0 then 1 else -1
  let M : Fin (2 * m) → Matrix (Fin N) (Fin N) F := fun idx =>
    let p := e.symm idx
    if p.1 = 0 then inv2 • (A p.2 + B p.2) else inv2 • (A p.2 - B p.2)
  refine ⟨ε, M, ?_, ?_⟩
  · intro idx; dsimp only [ε]; split_ifs <;> simp
  · rw [hEq, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    congr 1; funext r
    have h0 : e.symm (e (0, r)) = (0, r) := e.symm_apply_apply (0, r)
    have h1 : e.symm (e (1, r)) = (1, r) := e.symm_apply_apply (1, r)
    simp only [ε, M, h0, h1, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      map_one, one_mul, map_neg, neg_mul, bilinearForm_smul, bilinearForm_add, bilinearForm_sub]
    have hC2 : MvPolynomial.C inv2 * (2 : MvPolynomial (Fin N ⊕ Fin N) F) = 1 := by
      have : (2 : MvPolynomial (Fin N ⊕ Fin N) F) = MvPolynomial.C (2 : F) :=
        (map_ofNat MvPolynomial.C 2).symm
      rw [this, ← map_mul]
      simp [inv2, inv_mul_cancel₀ h2]
    have hC4 : (MvPolynomial.C inv2) ^ 2 * (4 : MvPolynomial (Fin N ⊕ Fin N) F) = 1 := by
      calc
        (MvPolynomial.C inv2) ^ 2 * (4 : MvPolynomial (Fin N ⊕ Fin N) F) =
            (MvPolynomial.C inv2 * 2) * (MvPolynomial.C inv2 * 2) := by ring
        _ = 1 * 1 := by rw [hC2]
        _ = 1 := one_mul 1
    set g := bilinearForm (A r)
    set k := bilinearForm (B r)
    calc
      g * k = 1 * (g * k) := (one_mul _).symm
      _ = ((MvPolynomial.C inv2) ^ 2 * 4) * (g * k) := by rw [hC4]
      _ = (MvPolynomial.C inv2 * (g + k)) ^ 2 + -((MvPolynomial.C inv2 * (g - k)) ^ 2) := by ring

/-- **Complex Polarization Lemma (`hasSoSIdentity_of_hasBilinearProdDecomp_of_sq_neg_one`):**
Over any field `F` with `(2 : F) ≠ 0` and an element `I : F` satisfying `I ^ 2 = -1` (for
instance `ℂ`), every `m`-term bilinear product decomposition yields an unsigned `2 * m`-term
Hurwitz sum-of-squares identity `HasSoSIdentity F N (2 * m)`. -/
theorem hasSoSIdentity_of_hasBilinearProdDecomp_of_sq_neg_one {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {I : F} (hI : I ^ 2 = -1) {N m : Nat}
    (h : HasBilinearProdDecomp F N m) :
    HasSoSIdentity F N (2 * m) := by
  classical
  obtain ⟨ε, A, hε, hEq⟩ := hasSignedSoSIdentity_of_hasBilinearProdDecomp h2 h
  refine ⟨fun r => if ε r = 1 then A r else I • A r, ?_⟩
  rw [hEq]
  congr 1; funext r
  rcases hε r with hpos | hneg
  · simp [hpos]
  · have hne : ε r ≠ 1 := by
      rw [hneg]
      intro heq
      have h10 : (1 : F) + (-1 : F) = 0 := add_neg_cancel 1
      rw [heq] at h10
      have h2eq : (2 : F) = 1 + 1 := by ring
      rw [h2eq] at h2
      exact h2 h10
    simp only [hne, ↓reduceIte, bilinearForm_smul]
    rw [hneg, mul_pow, ← map_pow, hI, map_neg, map_one]

/-- Classical Brahmagupta–Fibonacci two-square identity: `HasSoSIdentity R 2 2` over every
commutative ring `R`. -/
theorem brahmagupta_fibonacci_sos (R : Type*) [CommRing R] : HasSoSIdentity R 2 2 := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) R := fun r =>
    if r = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]
  refine ⟨A, ?_⟩
  simp only [biquadPoly, bilinearForm, Fin.sum_univ_two, A, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one, map_zero, map_neg, one_mul, zero_mul,
    add_zero, zero_add, neg_mul]
  ring

/-- Pure ring-algebraic Euler four-square identity over arbitrary `[CommRing S]`, separated from
`MvPolynomial` elaboration so `ring` closes instantaneously. -/
private theorem euler_four_square_ring {S : Type*} [CommRing S]
    (a0 a1 a2 a3 b0 b1 b2 b3 : S) :
    (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) =
      (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) ^ 2 +
      (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) ^ 2 +
      (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) ^ 2 +
      (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) ^ 2 := by
  ring

/-- Integer entry table for Euler's four-square matrices so every entry reduces by `rfl`. -/
private def eulerEntry (r i j : Fin 4) : ℤ :=
  match r.val, i.val, j.val with
  | 0, 0, 0 => 1 | 0, 1, 1 => -1 | 0, 2, 2 => -1 | 0, 3, 3 => -1
  | 1, 0, 1 => 1 | 1, 1, 0 => 1  | 1, 2, 3 => 1  | 1, 3, 2 => -1
  | 2, 0, 2 => 1 | 2, 1, 3 => -1 | 2, 2, 0 => 1  | 2, 3, 1 => 1
  | 3, 0, 3 => 1 | 3, 1, 2 => 1  | 3, 2, 1 => -1 | 3, 3, 0 => 1
  | _, _, _ => 0

/-- Classical Euler four-square identity: `HasSoSIdentity R 4 4` over every commutative ring `R`. -/
theorem euler_four_square_sos (R : Type*) [CommRing R] : HasSoSIdentity R 4 4 := by
  let A : Fin 4 → Matrix (Fin 4) (Fin 4) R := fun r => Matrix.of fun i j => (eulerEntry r i j : R)
  refine ⟨A, ?_⟩
  have hA0 : bilinearForm (A 0) =
      xVar 0 * yVar 0 - xVar 1 * yVar 1 - xVar 2 * yVar 2 - xVar 3 * yVar 3 := by
    rw [bilinearForm, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, A, Matrix.of_apply]
    have e00 : (eulerEntry 0 0 0 : R) = 1 := by simp [eulerEntry]
    have e01 : (eulerEntry 0 0 1 : R) = 0 := by simp [eulerEntry]
    have e02 : (eulerEntry 0 0 2 : R) = 0 := by simp [eulerEntry]
    have e03 : (eulerEntry 0 0 3 : R) = 0 := by simp [eulerEntry]
    have e10 : (eulerEntry 0 1 0 : R) = 0 := by simp [eulerEntry]
    have e11 : (eulerEntry 0 1 1 : R) = -1 := by simp [eulerEntry]
    have e12 : (eulerEntry 0 1 2 : R) = 0 := by simp [eulerEntry]
    have e13 : (eulerEntry 0 1 3 : R) = 0 := by simp [eulerEntry]
    have e20 : (eulerEntry 0 2 0 : R) = 0 := by simp [eulerEntry]
    have e21 : (eulerEntry 0 2 1 : R) = 0 := by simp [eulerEntry]
    have e22 : (eulerEntry 0 2 2 : R) = -1 := by simp [eulerEntry]
    have e23 : (eulerEntry 0 2 3 : R) = 0 := by simp [eulerEntry]
    have e30 : (eulerEntry 0 3 0 : R) = 0 := by simp [eulerEntry]
    have e31 : (eulerEntry 0 3 1 : R) = 0 := by simp [eulerEntry]
    have e32 : (eulerEntry 0 3 2 : R) = 0 := by simp [eulerEntry]
    have e33 : (eulerEntry 0 3 3 : R) = -1 := by simp [eulerEntry]
    rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
    simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, add_zero, zero_add]
    abel
  have hA1 : bilinearForm (A 1) =
      xVar 0 * yVar 1 + xVar 1 * yVar 0 + xVar 2 * yVar 3 - xVar 3 * yVar 2 := by
    rw [bilinearForm, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, A, Matrix.of_apply]
    have e00 : (eulerEntry 1 0 0 : R) = 0 := by simp [eulerEntry]
    have e01 : (eulerEntry 1 0 1 : R) = 1 := by simp [eulerEntry]
    have e02 : (eulerEntry 1 0 2 : R) = 0 := by simp [eulerEntry]
    have e03 : (eulerEntry 1 0 3 : R) = 0 := by simp [eulerEntry]
    have e10 : (eulerEntry 1 1 0 : R) = 1 := by simp [eulerEntry]
    have e11 : (eulerEntry 1 1 1 : R) = 0 := by simp [eulerEntry]
    have e12 : (eulerEntry 1 1 2 : R) = 0 := by simp [eulerEntry]
    have e13 : (eulerEntry 1 1 3 : R) = 0 := by simp [eulerEntry]
    have e20 : (eulerEntry 1 2 0 : R) = 0 := by simp [eulerEntry]
    have e21 : (eulerEntry 1 2 1 : R) = 0 := by simp [eulerEntry]
    have e22 : (eulerEntry 1 2 2 : R) = 0 := by simp [eulerEntry]
    have e23 : (eulerEntry 1 2 3 : R) = 1 := by simp [eulerEntry]
    have e30 : (eulerEntry 1 3 0 : R) = 0 := by simp [eulerEntry]
    have e31 : (eulerEntry 1 3 1 : R) = 0 := by simp [eulerEntry]
    have e32 : (eulerEntry 1 3 2 : R) = -1 := by simp [eulerEntry]
    have e33 : (eulerEntry 1 3 3 : R) = 0 := by simp [eulerEntry]
    rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
    simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, add_zero, zero_add]
    abel
  have hA2 : bilinearForm (A 2) =
      xVar 0 * yVar 2 - xVar 1 * yVar 3 + xVar 2 * yVar 0 + xVar 3 * yVar 1 := by
    rw [bilinearForm, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, A, Matrix.of_apply]
    have e00 : (eulerEntry 2 0 0 : R) = 0 := by simp [eulerEntry]
    have e01 : (eulerEntry 2 0 1 : R) = 0 := by simp [eulerEntry]
    have e02 : (eulerEntry 2 0 2 : R) = 1 := by simp [eulerEntry]
    have e03 : (eulerEntry 2 0 3 : R) = 0 := by simp [eulerEntry]
    have e10 : (eulerEntry 2 1 0 : R) = 0 := by simp [eulerEntry]
    have e11 : (eulerEntry 2 1 1 : R) = 0 := by simp [eulerEntry]
    have e12 : (eulerEntry 2 1 2 : R) = 0 := by simp [eulerEntry]
    have e13 : (eulerEntry 2 1 3 : R) = -1 := by simp [eulerEntry]
    have e20 : (eulerEntry 2 2 0 : R) = 1 := by simp [eulerEntry]
    have e21 : (eulerEntry 2 2 1 : R) = 0 := by simp [eulerEntry]
    have e22 : (eulerEntry 2 2 2 : R) = 0 := by simp [eulerEntry]
    have e23 : (eulerEntry 2 2 3 : R) = 0 := by simp [eulerEntry]
    have e30 : (eulerEntry 2 3 0 : R) = 0 := by simp [eulerEntry]
    have e31 : (eulerEntry 2 3 1 : R) = 1 := by simp [eulerEntry]
    have e32 : (eulerEntry 2 3 2 : R) = 0 := by simp [eulerEntry]
    have e33 : (eulerEntry 2 3 3 : R) = 0 := by simp [eulerEntry]
    rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
    simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, add_zero, zero_add]
    abel
  have hA3 : bilinearForm (A 3) =
      xVar 0 * yVar 3 + xVar 1 * yVar 2 - xVar 2 * yVar 1 + xVar 3 * yVar 0 := by
    rw [bilinearForm, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, A, Matrix.of_apply]
    have e00 : (eulerEntry 3 0 0 : R) = 0 := by simp [eulerEntry]
    have e01 : (eulerEntry 3 0 1 : R) = 0 := by simp [eulerEntry]
    have e02 : (eulerEntry 3 0 2 : R) = 0 := by simp [eulerEntry]
    have e03 : (eulerEntry 3 0 3 : R) = 1 := by simp [eulerEntry]
    have e10 : (eulerEntry 3 1 0 : R) = 0 := by simp [eulerEntry]
    have e11 : (eulerEntry 3 1 1 : R) = 0 := by simp [eulerEntry]
    have e12 : (eulerEntry 3 1 2 : R) = 1 := by simp [eulerEntry]
    have e13 : (eulerEntry 3 1 3 : R) = 0 := by simp [eulerEntry]
    have e20 : (eulerEntry 3 2 0 : R) = 0 := by simp [eulerEntry]
    have e21 : (eulerEntry 3 2 1 : R) = -1 := by simp [eulerEntry]
    have e22 : (eulerEntry 3 2 2 : R) = 0 := by simp [eulerEntry]
    have e23 : (eulerEntry 3 2 3 : R) = 0 := by simp [eulerEntry]
    have e30 : (eulerEntry 3 3 0 : R) = 1 := by simp [eulerEntry]
    have e31 : (eulerEntry 3 3 1 : R) = 0 := by simp [eulerEntry]
    have e32 : (eulerEntry 3 3 2 : R) = 0 := by simp [eulerEntry]
    have e33 : (eulerEntry 3 3 3 : R) = 0 := by simp [eulerEntry]
    rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
    simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_mul, add_zero, zero_add]
    abel
  rw [biquadPoly, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, hA0, hA1, hA2, hA3]
  exact euler_four_square_ring (xVar 0) (xVar 1) (xVar 2) (xVar 3)
    (yVar 0) (yVar 1) (yVar 2) (yVar 3)

/-- Trivial `N^2`-square upper bound `HasSoSIdentity R N (N * N)` over every commutative ring `R`,
using single-entry matrices `E_{i, j}`. -/
theorem trivial_sos_upper_bound (R : Type*) [CommSemiring R] (N : Nat) :
    HasSoSIdentity R N (N * N) := by
  let e : (Fin N × Fin N) ≃ Fin (N * N) := finProdFinEquiv
  let A : Fin (N * N) → Matrix (Fin N) (Fin N) R := fun idx =>
    let p := e.symm idx
    Matrix.of fun i j => if i = p.1 ∧ j = p.2 then 1 else 0
  refine ⟨A, ?_⟩
  rw [biquadPoly, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨i, j⟩
  have hbil : bilinearForm (A (e (i, j))) = xVar i * yVar j := by
    unfold bilinearForm
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [A, e.symm_apply_apply]
      · intro j' _ hj'; simp [A, e.symm_apply_apply, hj']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j' _
      simp [A, e.symm_apply_apply, hi']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hbil, mul_pow]

/-- Evaluation homomorphism specializing `X_i ↦ X_i` and `Y_j ↦ δ_{j, 0}` into `MvPolynomial (Fin N) R`. -/
noncomputable def specializeY0 (R : Type*) [CommSemiring R] {N : Nat} (hN : 0 < N) :
    MvPolynomial (Fin N ⊕ Fin N) R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.aeval fun s =>
    match s with
    | Sum.inl i => MvPolynomial.X i
    | Sum.inr j => if j = ⟨0, hN⟩ then 1 else 0

/-- Helper: `specializeY0` preserves constants `MvPolynomial.C c`. -/
private theorem specializeY0_C {R : Type*} [CommSemiring R] {N : Nat} (hN : 0 < N) (c : R) :
    specializeY0 R hN (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [specializeY0]

/-- Helper: `specializeY0` maps `biquadPoly R N` to `∑ i : Fin N, X_i ^ 2`. -/
private theorem specializeY0_biquadPoly {R : Type*} [CommSemiring R] {N : Nat} (hN : 0 < N) :
    specializeY0 R hN (biquadPoly R N) =
      ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ 2 := by
  unfold biquadPoly xVar yVar
  rw [map_mul, map_sum, map_sum]
  have hY : (∑ j : Fin N, specializeY0 R hN (MvPolynomial.X (Sum.inr j) ^ 2)) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp [specializeY0]
    · intro j _ hj; simp [specializeY0, hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hY, mul_one]
  congr 1; funext i; simp [specializeY0]

/-- Helper: `specializeY0` maps `bilinearForm A` to the linear form `∑ i, C (A i 0) * X_i`. -/
private theorem specializeY0_bilinearForm {R : Type*} [CommSemiring R] {N : Nat} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) R) :
    specializeY0 R hN (bilinearForm A) =
      ∑ i : Fin N, MvPolynomial.C (A i ⟨0, hN⟩) * MvPolynomial.X i := by
  unfold bilinearForm specializeY0 xVar yVar
  rw [map_sum]
  congr 1; funext i
  rw [map_sum, Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Extract the symmetric quadratic Hessian entry `(i, j)` of a polynomial `p : MvPolynomial (Fin N) R`
as the coefficient of `X_i * X_j` (scaled by `2` on the diagonal when `i = j`). -/
noncomputable def quadHessian {R : Type*} [CommSemiring R] {N : Nat}
    (p : MvPolynomial (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j =>
    (if i = j then (2 : R) else 1) *
      p.coeff (Finsupp.single i 1 + Finsupp.single j 1)

/-- `quadHessian` of `∑ i, X_i ^ 2` equals `2 • 1` (`2 * I_N`). -/
private theorem quadHessian_sum_sq {R : Type*} [CommSemiring R] (N : Nat) :
    quadHessian (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ 2) =
      (2 : R) • (1 : Matrix (Fin N) (Fin N) R) := by
  ext i j
  simp only [quadHessian, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    MvPolynomial.coeff_sum]
  have hsq : ∀ k : Fin N, (MvPolynomial.X k : MvPolynomial (Fin N) R) ^ 2 =
      MvPolynomial.monomial (Finsupp.single k 2) 1 := by
    intro k
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  simp_rw [hsq, MvPolynomial.coeff_monomial]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · have heq : Finsupp.single i (2 : ℕ) = Finsupp.single i 1 + Finsupp.single i 1 := by
        rw [← Finsupp.single_add]
      simp [heq]
    · intro k _ hki
      have hne : Finsupp.single k (2 : ℕ) ≠ Finsupp.single i 1 + Finsupp.single i 1 := by
        intro heq
        have hk := congrArg (fun f => f k) heq
        simp [hki] at hk
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hij, ↓reduceIte, one_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro k _
    have hne : Finsupp.single k (2 : ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
      intro heq
      have hi := congrArg (fun f => f i) heq
      have hj := congrArg (fun f => f j) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hi hj
      have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, add_zero, zero_add] at hi hj
      by_cases hki : k = i <;> simp [hki] at hi
    simp [hne]

/-- `quadHessian` of a product of two linear forms `(∑ a_k X_k)(∑ b_l X_l)` equals the symmetric
rank-`≤ 2` matrix `(a ⊗ b + b ⊗ a)`. -/
private theorem quadHessian_linear_mul {R : Type*} [CommSemiring R] {N : Nat}
    (a b : Fin N → R) :
    quadHessian ((∑ k : Fin N, MvPolynomial.C (a k) * MvPolynomial.X k) *
        (∑ l : Fin N, MvPolynomial.C (b l) * MvPolynomial.X l)) =
      Matrix.of fun i j => a i * b j + b i * a j := by
  ext i j
  simp only [quadHessian, Matrix.of_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  have hterm : ∀ k l : Fin N,
      (MvPolynomial.C (a k) * MvPolynomial.X k * (MvPolynomial.C (b l) * MvPolynomial.X l)).coeff
        (Finsupp.single i 1 + Finsupp.single j 1) =
      if Finsupp.single k 1 + Finsupp.single l 1 = Finsupp.single i 1 + Finsupp.single j 1 then
        a k * b l
      else 0 := by
    intro k l
    have hmul : MvPolynomial.C (a k) * MvPolynomial.X k *
        (MvPolynomial.C (b l) * MvPolynomial.X l) =
        MvPolynomial.monomial (Finsupp.single k 1 + Finsupp.single l 1) (a k * b l) := by
      rw [MvPolynomial.X, MvPolynomial.X]
      calc
        MvPolynomial.C (a k) * MvPolynomial.monomial (Finsupp.single k 1) 1 *
            (MvPolynomial.C (b l) * MvPolynomial.monomial (Finsupp.single l 1) 1)
          = MvPolynomial.monomial (Finsupp.single k 1) (a k) *
              MvPolynomial.monomial (Finsupp.single l 1) (b l) := by
              simp [MvPolynomial.C_mul_monomial]
        _ = MvPolynomial.monomial (Finsupp.single k 1 + Finsupp.single l 1) (a k * b l) := by
              rw [MvPolynomial.monomial_mul_monomial]
    rw [hmul, MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum : (∑ k : Fin N, ∑ l : Fin N,
        if Finsupp.single k 1 + Finsupp.single l 1 = Finsupp.single i 1 + Finsupp.single i 1 then
          a k * b l else 0) = a i * b i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli
          have hne : Finsupp.single i 1 + Finsupp.single l 1 ≠
              Finsupp.single i 1 + Finsupp.single i 1 := by
            intro heq
            have hl := congrArg (fun f => f l) heq
            simp [hli] at hl
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hki
        apply Finset.sum_eq_zero
        intro l _
        have hne : Finsupp.single k 1 + Finsupp.single l 1 ≠
            Finsupp.single i 1 + Finsupp.single i 1 := by
          intro heq
          have hk := congrArg (fun f => f k) heq
          simp [hki] at hk
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]; ring
  · simp only [hij, ↓reduceIte, one_mul]
    have hji : j ≠ i := Ne.symm hij
    have hinner : ∀ k : Fin N,
        (∑ l : Fin N,
          if Finsupp.single k 1 + Finsupp.single l 1 = Finsupp.single i 1 + Finsupp.single j 1 then
            a k * b l else 0) =
        if k = i then a i * b j else if k = j then a j * b i else 0 := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          have hne : Finsupp.single k 1 + Finsupp.single l 1 ≠
              Finsupp.single k 1 + Finsupp.single j 1 := by
            intro heq
            have hl := congrArg (fun f => f l) heq
            by_cases hlk : l = k
            · subst hlk; simp [hij] at hl
            · simp [hlk, hlj] at hl
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases hkj : k = j
        · subst hkj
          simp only [hki, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp [add_comm]
          · intro l _ hli
            have hne : Finsupp.single k 1 + Finsupp.single l 1 ≠
                Finsupp.single i 1 + Finsupp.single k 1 := by
              intro heq
              have hl := congrArg (fun f => f l) heq
              by_cases hlk : l = k
              · subst hlk; simp [hji] at hl
              · simp [hlk, hli] at hl
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hki, hkj, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro l _
          have hne : Finsupp.single k 1 + Finsupp.single l 1 ≠
              Finsupp.single i 1 + Finsupp.single j 1 := by
            intro heq
            have hk := congrArg (fun f => f k) heq
            simp [hki, hkj] at hk
          simp [hne]
    simp_rw [hinner]
    rw [Finset.sum_eq_add i j hij]
    · simp [hji, mul_comm]
    · intro k _ hk; simp [hk.1, hk.2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Linearity of `quadHessian` on finite sums and scalar multiples. -/
private theorem quadHessian_sum {R : Type*} [CommSemiring R] {N : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) R) :
    quadHessian (∑ r ∈ s, f r) = ∑ r ∈ s, quadHessian (f r) := by
  ext i j
  simp only [quadHessian, Matrix.of_apply, Matrix.sum_apply, MvPolynomial.coeff_sum, Finset.mul_sum]

/-- Scalar homogeneity of `quadHessian`. -/
private theorem quadHessian_C_mul {R : Type*} [CommSemiring R] {N : Nat}
    (c : R) (p : MvPolynomial (Fin N) R) :
    quadHessian (MvPolynomial.C c * p) = c • quadHessian p := by
  ext i j
  simp only [quadHessian, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, MvPolynomial.coeff_C_mul]
  ring

/-- **Linear Sum-of-Squares Lower Bound under `char ≠ 2` (`signed_sos_ge_n_of_two_ne_zero`):**
Over every field `F` with `(2 : F) ≠ 0` (in particular `[CharZero F]`), every signed sum-of-squares
identity `HasSignedSoSIdentity F N m` requires `N ≤ m`. -/
theorem signed_sos_ge_n_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {N m : Nat} (h : HasSignedSoSIdentity F N m) : N ≤ m := by
  by_cases hN : N = 0
  · subst hN; exact Nat.zero_le m
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    rcases h with ⟨ε, A, _, hEq⟩
    have hspec := congrArg (specializeY0 F hpos) hEq
    rw [specializeY0_biquadPoly, map_sum] at hspec
    have hhess := congrArg quadHessian hspec
    rw [quadHessian_sum_sq, quadHessian_sum] at hhess
    let U : Matrix (Fin N) (Fin m) F := Matrix.of fun i r => (2 : F) * ε r * A r i ⟨0, hpos⟩
    let V : Matrix (Fin m) (Fin N) F := Matrix.of fun r j => A r j ⟨0, hpos⟩
    have hfac : (2 : F) • (1 : Matrix (Fin N) (Fin N) F) = U * V := by
      rw [hhess]
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, U, V, Matrix.of_apply]
      congr 1; funext r
      rw [map_mul, specializeY0_C, map_pow, specializeY0_bilinearForm, sq,
        quadHessian_C_mul, quadHessian_linear_mul]
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      ring
    have hrank_lhs : ((2 : F) • (1 : Matrix (Fin N) (Fin N) F)).rank = N := by
      have h1 : (1 : Matrix (Fin N) (Fin N) F) = ((2 : F)⁻¹ • ((2 : F) • (1 : Matrix (Fin N) (Fin N) F))) := by
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
      have hle1 : ((2 : F) • (1 : Matrix (Fin N) (Fin N) F)).rank ≤ N := by
        simpa using Matrix.rank_le_card_width ((2 : F) • (1 : Matrix (Fin N) (Fin N) F))
      have hge1 : N ≤ ((2 : F) • (1 : Matrix (Fin N) (Fin N) F)).rank := by
        calc
          N = (1 : Matrix (Fin N) (Fin N) F).rank := by simp [Matrix.rank_one]
          _ = ((2 : F)⁻¹ • ((2 : F) • (1 : Matrix (Fin N) (Fin N) F))).rank := by rw [← h1]
          _ = (((2 : F)⁻¹ • (1 : Matrix (Fin N) (Fin N) F)) *
                ((2 : F) • (1 : Matrix (Fin N) (Fin N) F))).rank := by
                rw [Matrix.smul_mul, Matrix.one_mul]
          _ ≤ ((2 : F) • (1 : Matrix (Fin N) (Fin N) F)).rank := Matrix.rank_mul_le_right _ _
      exact le_antisymm hle1 hge1
    have hrank_rhs : (U * V).rank ≤ m := by
      calc
        (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
        _ ≤ Fintype.card (Fin m) := Matrix.rank_le_card_width U
        _ = m := Fintype.card_fin m
    rw [hfac] at hrank_lhs
    omega

/-- Over every field `F` with `(2 : F) ≠ 0`, every unsigned sum-of-squares identity
`HasSoSIdentity F N m` requires `N ≤ m`. -/
theorem sos_ge_n_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {N m : Nat} (h : HasSoSIdentity F N m) : N ≤ m := by
  apply signed_sos_ge_n_of_two_ne_zero h2
  rcases h with ⟨A, hEq⟩
  refine ⟨fun _ => 1, A, fun _ => Or.inl rfl, ?_⟩
  simpa using hEq

/-- Over every characteristic-zero field `[Field F] [CharZero F]`, `HasSoSIdentity F N m`
forces `N ≤ m`. -/
theorem sos_ge_n_of_charZero {F : Type*} [Field F] [CharZero F]
    {N m : Nat} (h : HasSoSIdentity F N m) : N ≤ m :=
  sos_ge_n_of_two_ne_zero (by norm_num) h

/-! ## Section 2: Characteristic-2 Collapse Witness (`ZMod 2`, Mandatory Falsifier Fix) -/

/-- Frobenius squaring of a finite sum in `MvPolynomial σ (ZMod 2)`: `(∑ a_i)^2 = ∑ a_i^2`. -/
theorem zmod2_sum_sq {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, ih]
      have h2 : (2 : MvPolynomial σ (ZMod 2)) = 0 := by
        have hchar : (2 : ZMod 2) = 0 := by decide
        calc
          (2 : MvPolynomial σ (ZMod 2)) = MvPolynomial.C (2 : ZMod 2) :=
            (map_ofNat MvPolynomial.C 2).symm
          _ = MvPolynomial.C 0 := by rw [hchar]
          _ = 0 := map_zero _
      rw [h2, zero_mul, zero_mul, add_zero]

/-- **Characteristic-2 Sum-of-Squares Collapse (`zmod2_sos_collapse_all_n`):**
Over `ZMod 2`, for **every** `n : Nat`, `(∑ x_i^2)(∑ y_j^2) = (∑_{i, j} x_i y_j)^2`, so
`HasSoSIdentity (ZMod 2) n 1` holds unconditionally (`SoS_{𝔽₂}(n, n) = 1`). This proves that the
`[CharZero F]` / `(2 : F) ≠ 0` guard on `HWY '11` is mathematically mandatory. -/
theorem zmod2_sos_collapse_all_n (n : Nat) : HasSoSIdentity (ZMod 2) n 1 := by
  refine ⟨fun _ => Matrix.of fun _ _ => 1, ?_⟩
  rw [Fin.sum_univ_one]
  unfold biquadPoly bilinearForm
  simp only [Matrix.of_apply, map_one, one_mul]
  rw [zmod2_sum_sq]
  simp_rw [zmod2_sum_sq, mul_pow]
  rw [Finset.sum_mul]
  congr 1; funext i
  rw [Finset.mul_sum]

/-- Concrete choice-free `decide` witnesses certifying the `ZMod 2` collapse
`(∑ x_i^2)(∑ y_j^2) = (∑_{i,j} x_i y_j)^2` on all vectors over `Fin 2`, `Fin 3`, and `Fin 4`. -/
theorem zmod2_sos_collapse_witness_decide :
    (∀ x y : Fin 2 → ZMod 2,
      (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) ∧
    (∀ x y : Fin 3 → ZMod 2,
      (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) ∧
    (∀ x y : Fin 4 → ZMod 2,
      (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = (∑ i, ∑ j, x i * y j) ^ 2) := by
  decide

/-- Refutation of the `SoS(n, n) ≥ n` lower bound in characteristic `2` for every `n ≥ 2`. -/
theorem zmod2_refutes_sos_linear_lb {n : Nat} (hn : 2 ≤ n) :
    HasSoSIdentity (ZMod 2) n 1 ∧ ¬ (n ≤ 1) :=
  ⟨zmod2_sos_collapse_all_n n, by omega⟩

/-! ## Section 3: Degree-`4k` Twin Polynomial, Cut Alignment, and Quadratic Contraction -/

/-- The degree-`2m` non-commutative twin-word polynomial
`ncSquare F n m = ∑_{w : Fin m → Fin n} w ++ w`. -/
noncomputable def ncSquare (F : Type*) [Semiring F] (n m : Nat) : NCPoly F n :=
  ∑ w : Fin m → Fin n, ncMonomial (List.ofFn w ++ List.ofFn w) 1

/-- `ncSquare F n m` is homogeneous of degree `2 * m`. -/
theorem ncSquare_isHomog (F : Type*) [Semiring F] (n m : Nat) :
    IsHomogNCPoly (2 * m) (ncSquare F n m) := by
  apply isHomogNCPoly_sum
  intro w _
  have h := isHomogNCPoly_ncMonomial (List.ofFn w ++ List.ofFn w) (1 : F)
  have hlen : (List.ofFn w ++ List.ofFn w).length = 2 * m := by simp; omega
  rwa [hlen] at h

/-- Exact coefficient of a 4-block word `u ++ v ++ u' ++ v'` in `ncSquare F n (2 * k)`:
equals `1` if `u = u' ∧ v = v'` and `0` otherwise. -/
theorem ncCoeff_ncSquare_fourBlocks (F : Type*) [Semiring F] (n k : Nat)
    (u v u' v' : Fin k → Fin n) :
    ncCoeff (List.ofFn u ++ List.ofFn v ++ List.ofFn u' ++ List.ofFn v')
      (ncSquare F n (2 * k)) =
      if u = u' ∧ v = v' then 1 else 0 := by
  classical
  let joinUV (a b : Fin k → Fin n) : Fin (2 * k) → Fin n := fun i =>
    if h : i.val < k then a ⟨i.val, h⟩ else b ⟨i.val - k, by omega⟩
  have hjoin : ∀ a b : Fin k → Fin n,
      List.ofFn (joinUV a b) = List.ofFn a ++ List.ofFn b := by
    intro a b
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn, joinUV]
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simp; omega)]
        simp [hi]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [hi]
  rw [ncSquare, ncCoeff_sum]
  by_cases huv : u = u' ∧ v = v'
  · rcases huv with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (joinUV u v)]
    · rw [hjoin, List.append_assoc, List.append_assoc, ncCoeff_ncMonomial]
      simp
    · intro w _ hne
      rw [ncCoeff_ncMonomial]
      have hneL : List.ofFn w ++ List.ofFn w ≠
          List.ofFn u ++ List.ofFn v ++ List.ofFn u ++ List.ofFn v := by
        intro heq
        apply hne
        have hlen : (List.ofFn w).length = (List.ofFn u ++ List.ofFn v).length := by
          simp; omega
        rw [List.append_assoc (List.ofFn u ++ List.ofFn v)] at heq
        have hl := (List.append_inj heq hlen).1
        rw [← hjoin u v] at hl
        funext i
        have hget := congrArg (fun l => l[i.val]?) hl
        simpa using hget
      simp only [List.append_assoc] at hneL ⊢
      simp [hneL]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [huv, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro w _
    rw [ncCoeff_ncMonomial]
    have hneL : List.ofFn w ++ List.ofFn w ≠
        List.ofFn u ++ List.ofFn v ++ List.ofFn u' ++ List.ofFn v' := by
      intro heq
      apply huv
      have hlen1 : (List.ofFn w).length = (List.ofFn u ++ List.ofFn v).length := by
        simp; omega
      rw [List.append_assoc (List.ofFn u ++ List.ofFn v)] at heq
      have hpair := List.append_inj heq hlen1
      have hsame : List.ofFn u ++ List.ofFn v = List.ofFn u' ++ List.ofFn v' :=
        hpair.1.symm.trans hpair.2
      have hpair2 := List.append_inj hsame (by simp)
      constructor
      · funext i
        have hget := congrArg (fun l => l[i.val]?) hpair2.1
        simpa using hget
      · funext i
        have hget := congrArg (fun l => l[i.val]?) hpair2.2
        simpa using hget
    simp only [List.append_assoc] at hneL ⊢
    simp [hneL]

/-- Canonical equivalence indexing length-`k` words over `Fin n` by `Fin (n ^ k)`. -/
noncomputable def wordIndexEquiv (n k : Nat) : (Fin k → Fin n) ≃ Fin (n ^ k) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])

/-- Assemble four length-`k` blocks `(u, v, u', v')` into a single length-`4k` word function. -/
def packFourWords {n k : Nat} (u v u' v' : Fin k → Fin n) : Fin (4 * k) → Fin n := fun p =>
  if h1 : p.val < k then u ⟨p.val, h1⟩
  else if h2 : p.val < 2 * k then v ⟨p.val - k, by omega⟩
  else if h3 : p.val < 3 * k then u' ⟨p.val - 2 * k, by omega⟩
  else v' ⟨p.val - 3 * k, by omega⟩

/-- `List.ofFn (packFourWords u v u' v') = List.ofFn u ++ List.ofFn v ++ List.ofFn u' ++ List.ofFn v'`. -/
theorem list_ofFn_packFourWords {n k : Nat} (u v u' v' : Fin k → Fin n) :
    List.ofFn (packFourWords u v u' v') =
      List.ofFn u ++ List.ofFn v ++ List.ofFn u' ++ List.ofFn v' := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, packFourWords]
    by_cases hi1 : i < k
    · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)]
      simp [hi1]
    · by_cases hi2 : i < 2 * k
      · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp [hi1, hi2]
      · by_cases hi3 : i < 3 * k
        · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp only [hi1, hi2, hi3, ↓reduceDIte, List.getElem_ofFn, List.length_append,
            List.length_ofFn]
          congr 1; apply Fin.ext; dsimp only; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [hi1, hi2, hi3, ↓reduceDIte, List.getElem_ofFn, List.length_append,
            List.length_ofFn]
          congr 1; apply Fin.ext; dsimp only; omega

/-- Linear quadratic contraction operator mapping any degree-`4k` non-commutative polynomial `f`
to a biquadratic polynomial in `MvPolynomial (Fin (n^k) ⊕ Fin (n^k)) F`. -/
noncomputable def quadContract (F : Type*) [CommSemiring F] (n k : Nat) (f : NCPoly F n) :
    MvPolynomial (Fin (n ^ k) ⊕ Fin (n ^ k)) F :=
  let e := wordIndexEquiv n k
  ∑ u : Fin k → Fin n, ∑ v : Fin k → Fin n, ∑ u' : Fin k → Fin n, ∑ v' : Fin k → Fin n,
    MvPolynomial.C (ncCoeff (List.ofFn (packFourWords u v u' v')) f) *
      xVar (e u) * yVar (e v) * xVar (e u') * yVar (e v')

/-- `quadContract` preserves addition. -/
theorem quadContract_add {F : Type*} [CommSemiring F] (n k : Nat) (f g : NCPoly F n) :
    quadContract F n k (f + g) = quadContract F n k f + quadContract F n k g := by
  unfold quadContract
  simp only [ncCoeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- `quadContract` maps `0` to `0`. -/
theorem quadContract_zero {F : Type*} [CommSemiring F] (n k : Nat) :
    quadContract F n k 0 = 0 := by
  unfold quadContract
  simp

/-- `quadContract` distributes over list sums. -/
theorem quadContract_list_sum {F : Type*} [CommSemiring F] (n k : Nat) (L : List (NCPoly F n)) :
    quadContract F n k L.sum = (L.map (quadContract F n k)).sum := by
  induction L with
  | nil => simp [quadContract_zero]
  | cons a t ih => simp [quadContract_add, ih]

/-- **Exact Biquadratic Contraction of `ncSquare` (`quadContract_ncSquare_eq_biquadPoly`):**
Applying `quadContract F n k` to `ncSquare F n (2 * k)` yields `biquadPoly F (n ^ k)` identically. -/
theorem quadContract_ncSquare_eq_biquadPoly (F : Type*) [CommSemiring F] (n k : Nat) :
    quadContract F n k (ncSquare F n (2 * k)) = biquadPoly F (n ^ k) := by
  let e := wordIndexEquiv n k
  unfold quadContract biquadPoly
  simp_rw [list_ofFn_packFourWords, ncCoeff_ncSquare_fourBlocks]
  have hinner : ∀ u v : Fin k → Fin n,
      (∑ u' : Fin k → Fin n, ∑ v' : Fin k → Fin n,
        MvPolynomial.C (if u = u' ∧ v = v' then (1 : F) else 0) *
          xVar (e u) * yVar (e v) * xVar (e u') * yVar (e v')) =
      xVar (e u) ^ 2 * yVar (e v) ^ 2 := by
    intro u v
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp; ring
      · intro v' _ hv'
        simp only [hv'.symm, and_false, ↓reduceIte, map_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro v' _
      simp only [hu'.symm, false_and, ↓reduceIte, map_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  dsimp only [e] at hinner
  simp_rw [hinner]
  rw [Finset.sum_mul]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.mul_sum]
  exact Fintype.sum_equiv e _ _ fun u => Fintype.sum_equiv e _ _ fun v => rfl

/-- Interval membership predicate for `[a, a + m)` inside `Fin (4 * k)`. -/
def inInterval (a m : Nat) {k : Nat} (p : Fin (4 * k)) : Bool :=
  decide (a ≤ p.val ∧ p.val < a + m)

/-- The three aligned half-windows inside `Fin (4 * k)`:
- `mode = 0`: `[0, 2k)` (`U_1 ∪ V_1` vs `U_2 ∪ V_2`)
- `mode = 1`: `[k, 3k)` (`V_1 ∪ U_2` vs `U_1 ∪ V_2`)
- `mode = 2`: `[2k, 4k)` (`U_2 ∪ V_2` vs `U_1 ∪ V_1`). -/
def inAlignedWindow (k : Nat) (mode : Fin 3) (p : Fin (4 * k)) : Bool :=
  match mode with
  | ⟨0, _⟩ => decide (p.val < 2 * k)
  | ⟨1, _⟩ => decide (k ≤ p.val ∧ p.val < 3 * k)
  | ⟨2, _⟩ => decide (2 * k ≤ p.val)

/-- Set of misplaced positions `M = I ∆ S_mode` between interval `[a, a + m)` and window `mode`. -/
def misplacedSet (k a m : Nat) (mode : Fin 3) : Finset (Fin (4 * k)) :=
  Finset.univ.filter fun p => inInterval a m p ≠ inAlignedWindow k mode p

/-- Helper: cardinality of `{p : Fin N | lo ≤ p.val ∧ p.val < hi}` equals `hi - lo` when
`lo ≤ hi ≤ N`. -/
private theorem card_fin_interval {N lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ N) :
    (Finset.univ.filter fun p : Fin N => lo ≤ p.val ∧ p.val < hi).card = hi - lo := by
  have hbij : (Finset.univ.filter fun p : Fin N => lo ≤ p.val ∧ p.val < hi).card =
      (Finset.range (hi - lo)).card := by
    refine Finset.card_bij (fun p _ => p.val - lo) ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Fin.ext (by omega)
    · intro x hx
      have hxlt := Finset.mem_range.mp hx
      refine ⟨⟨lo + x, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

/-- Helper: cardinality of `misplacedSet k a m mode` for two intervals `[a, b)` and `[c, d)` in
`Fin (4 * k)` equals `|a - c| + |b - d|` when they overlap or `(b - a) + (d - c)` when disjoint;
more directly, `|I ∆ S| = |I| + |S| - 2 * |I ∩ S|`. -/
private theorem card_misplaced_eq (k a m c d : Nat) (hb : a + m ≤ 4 * k)
    (hc : c ≤ d) (hd : d ≤ 4 * k) (mode : Fin 3)
    (hwin : ∀ p : Fin (4 * k), inAlignedWindow k mode p = decide (c ≤ p.val ∧ p.val < d)) :
    (misplacedSet k a m mode).card =
      m + (d - c) - 2 * (min (a + m) d - max a c) := by
  let I : Finset (Fin (4 * k)) := Finset.univ.filter fun p => a ≤ p.val ∧ p.val < a + m
  let S : Finset (Fin (4 * k)) := Finset.univ.filter fun p => c ≤ p.val ∧ p.val < d
  have hI : I.card = m := by
    have := card_fin_interval (N := 4 * k) (lo := a) (hi := a + m) (by omega) hb
    simpa [I] using this
  have hS : S.card = d - c := card_fin_interval hc hd
  have hIS_eq : I ∩ S = Finset.univ.filter fun p : Fin (4 * k) =>
      max a c ≤ p.val ∧ p.val < min (a + m) d := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, I, S]
    omega
  have hIS : (I ∩ S).card = min (a + m) d - max a c := by
    rw [hIS_eq]
    by_cases hle : max a c ≤ min (a + m) d
    · exact card_fin_interval hle (by omega)
    · have hemp : (Finset.univ.filter fun p : Fin (4 * k) =>
          max a c ≤ p.val ∧ p.val < min (a + m) d) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp, Finset.card_empty]; omega
  have hM_eq : misplacedSet k a m mode = (I \ S) ∪ (S \ I) := by
    ext p
    simp only [misplacedSet, inInterval, hwin, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, I, S]
    by_cases hpI : a ≤ p.val ∧ p.val < a + m <;>
    by_cases hpS : c ≤ p.val ∧ p.val < d <;>
      simp [hpI, hpS]
  have hdisj : Disjoint (I \ S) (S \ I) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hM_eq, Finset.card_union_of_disjoint hdisj]
  have h1 : (I \ S).card + (I ∩ S).card = I.card := Finset.card_sdiff_add_card_inter I S
  have h2 : (S \ I).card + (S ∩ I).card = S.card := Finset.card_sdiff_add_card_inter S I
  rw [Finset.inter_comm] at h2
  omega

/-- **Exact Cut-Alignment Theorem (`hwy_interval_alignment_le_k`):**
For every `k ≥ 1` and every balanced interval `[a, a + m) ⊆ [0, 4k)` with `k ≤ m ≤ 3 * k`
(in particular every HWY '11 balanced `WrapTerm` with `(4k)/3 < m ≤ (8k)/3`), there exists an
aligned window `mode : Fin 3` such that `(misplacedSet k a m mode).card ≤ k`. -/
theorem hwy_interval_alignment_le_k {k a m : Nat} (ha : a + m ≤ 4 * k)
    (hm_lo : k ≤ m) (hm_hi : m ≤ 3 * k) :
    ∃ mode : Fin 3, (misplacedSet k a m mode).card ≤ k := by
  have hc0 : (misplacedSet k a m 0).card = m + 2 * k - 2 * (min (a + m) (2 * k) - a) := by
    have h := card_misplaced_eq k a m 0 (2 * k) ha (by omega) (by omega) 0 (by
      intro p; simp [inAlignedWindow])
    simpa [Nat.sub_zero, Nat.max_eq_left (Nat.zero_le a)] using h
  have hc1 : (misplacedSet k a m 1).card = m + 2 * k - 2 * (min (a + m) (3 * k) - max a k) := by
    have h := card_misplaced_eq k a m k (3 * k) ha (by omega) (by omega) 1 (by
      intro p; simp [inAlignedWindow])
    have hsub : 3 * k - k = 2 * k := by omega
    rwa [hsub] at h
  have hc2 : (misplacedSet k a m 2).card = m + 2 * k - 2 * (a + m - max a (2 * k)) := by
    have h := card_misplaced_eq k a m (2 * k) (4 * k) ha (by omega) (by omega) 2 (by
      intro p
      simp only [inAlignedWindow]
      have hp := p.isLt
      by_cases hge : 2 * k ≤ p.val <;> simp [hge, hp])
    have hsub : 4 * k - 2 * k = 2 * k := by omega
    have hmin : min (a + m) (4 * k) = a + m := Nat.min_eq_left ha
    rwa [hsub, hmin] at h
  by_cases h0 : (misplacedSet k a m 0).card ≤ k
  · exact ⟨0, h0⟩
  · by_cases h1 : (misplacedSet k a m 1).card ≤ k
    · exact ⟨1, h1⟩
    · refine ⟨2, ?_⟩
      omega

/-- Every HWY '11 balanced `WrapTerm` of degree `4 * k` satisfies `k ≤ T.midDeg ≤ 3 * k`. -/
theorem isBalancedWrapTerm_bounds_fourK {F : Type*} [Semiring F] {n k : Nat}
    {T : WrapTerm F n (4 * k)} (hbal : IsBalancedWrapTerm T) :
    k ≤ T.midDeg ∧ T.midDeg ≤ 3 * k := by
  unfold IsBalancedWrapTerm hwyThresh at hbal
  omega

/-- Helper: reconstruct a `Fin (4 * k) → Fin n` word from two `(X, Y)` pairs according to
alignment mode `mode : Fin 3`:
- `mode = 0`: `p1 = (u, v)` at `[0, 2k)`, `p2 = (u', v')` at `[2k, 4k)`
- `mode = 1`: `p1 = (u', v)` at `[k, 3k)`, `p2 = (u, v')` at `[0, k) ∪ [3k, 4k)`
- `mode = 2`: `p1 = (u', v')` at `[2k, 4k)`, `p2 = (u, v)` at `[0, 2k)`. -/
def packByMode {n k : Nat} (mode : Fin 3)
    (u1 v1 u2 v2 : Fin k → Fin n) : Fin (4 * k) → Fin n :=
  match mode with
  | ⟨0, _⟩ => packFourWords u1 v1 u2 v2
  | ⟨1, _⟩ => packFourWords u2 v1 u1 v2
  | ⟨2, _⟩ => packFourWords u2 v2 u1 v1

/-- Key structural property of `packByMode`: at every position `p : Fin (4 * k)`, the letter
`packByMode mode u1 v1 u2 v2 p` depends ONLY on `(u1, v1)` when `inAlignedWindow k mode p = true`,
and ONLY on `(u2, v2)` when `inAlignedWindow k mode p = false`! -/
theorem packByMode_depends_left {n k : Nat} (mode : Fin 3)
    (u1 v1 u2 v2 u2' v2' : Fin k → Fin n) (p : Fin (4 * k))
    (hp : inAlignedWindow k mode p = true) :
    packByMode mode u1 v1 u2 v2 p = packByMode mode u1 v1 u2' v2' p := by
  fin_cases mode <;> simp only [inAlignedWindow, decide_eq_true_eq] at hp <;>
    simp only [packByMode, packFourWords] <;> split_ifs <;> (try rfl) <;> omega

/-- Right-side independence of `packByMode` outside `inAlignedWindow k mode`. -/
theorem packByMode_depends_right {n k : Nat} (mode : Fin 3)
    (u1 v1 u1' v1' u2 v2 : Fin k → Fin n) (p : Fin (4 * k))
    (hp : inAlignedWindow k mode p = false) :
    packByMode mode u1 v1 u2 v2 p = packByMode mode u1' v1' u2 v2 p := by
  fin_cases mode <;> simp only [inAlignedWindow, decide_eq_false_iff_not] at hp <;>
    simp only [packByMode, packFourWords]
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- Re-indexing `quadContract` by `packByMode mode`: because `X_u Y_v X_{u'} Y_{v'}` is invariant
under swapping `u ↔ u'` and/or `v ↔ v'`, `quadContract` equals the exact same sum over
`(u1, v1, u2, v2)` with `packByMode mode u1 v1 u2 v2`. -/
theorem quadContract_eq_sum_packByMode {F : Type*} [CommSemiring F] (n k : Nat)
    (mode : Fin 3) (f : NCPoly F n) :
    quadContract F n k f =
      let e := wordIndexEquiv n k
      ∑ u1 : Fin k → Fin n, ∑ v1 : Fin k → Fin n, ∑ u2 : Fin k → Fin n, ∑ v2 : Fin k → Fin n,
        MvPolynomial.C (ncCoeff (List.ofFn (packByMode mode u1 v1 u2 v2)) f) *
          xVar (e u1) * yVar (e v1) * xVar (e u2) * yVar (e v2) := by
  unfold quadContract
  fin_cases mode
  · rfl
  · -- mode = 1 swaps `u1 ↔ u2`
    simp only [packByMode]
    let e := wordIndexEquiv n k
    let swapU : (((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n)) ≃
        (((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n)) :=
      { toFun := fun ⟨⟨u, v⟩, ⟨u', v'⟩⟩ => ⟨⟨u', v⟩, ⟨u, v'⟩⟩
        invFun := fun ⟨⟨u', v⟩, ⟨u, v'⟩⟩ => ⟨⟨u, v⟩, ⟨u', v'⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : (∑ u : Fin k → Fin n, ∑ v : Fin k → Fin n, ∑ u' : Fin k → Fin n, ∑ v' : Fin k → Fin n,
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords u v u' v')) f) *
            xVar (e u) * yVar (e v) * xVar (e u') * yVar (e v')) =
        ∑ q : ((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n),
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords q.1.1 q.1.2 q.2.1 q.2.2)) f) *
            xVar (e q.1.1) * yVar (e q.1.2) * xVar (e q.2.1) * yVar (e q.2.2) := by
      simp [Fintype.sum_prod_type]
    have h2 : (∑ u1 : Fin k → Fin n, ∑ v1 : Fin k → Fin n, ∑ u2 : Fin k → Fin n, ∑ v2 : Fin k → Fin n,
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords u2 v1 u1 v2)) f) *
            xVar (e u1) * yVar (e v1) * xVar (e u2) * yVar (e v2)) =
        ∑ q : ((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n),
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords q.2.1 q.1.2 q.1.1 q.2.2)) f) *
            xVar (e q.1.1) * yVar (e q.1.2) * xVar (e q.2.1) * yVar (e q.2.2) := by
      simp [Fintype.sum_prod_type]
    change (∑ u, ∑ v, ∑ u', ∑ v', _) = (∑ u1, ∑ v1, ∑ u2, ∑ v2, _)
    rw [h1, h2]
    refine Fintype.sum_equiv swapU _ _ ?_
    rintro ⟨⟨u, v⟩, ⟨u', v'⟩⟩
    dsimp only [swapU, Equiv.coe_fn_mk]
    ac_rfl
  · -- mode = 2 swaps `(u1, v1) ↔ (u2, v2)`
    simp only [packByMode]
    let e := wordIndexEquiv n k
    let swapUV : (((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n)) ≃
        (((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n)) :=
      { toFun := fun ⟨⟨u, v⟩, ⟨u', v'⟩⟩ => ⟨⟨u', v'⟩, ⟨u, v⟩⟩
        invFun := fun ⟨⟨u', v'⟩, ⟨u, v⟩⟩ => ⟨⟨u, v⟩, ⟨u', v'⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 : (∑ u : Fin k → Fin n, ∑ v : Fin k → Fin n, ∑ u' : Fin k → Fin n, ∑ v' : Fin k → Fin n,
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords u v u' v')) f) *
            xVar (e u) * yVar (e v) * xVar (e u') * yVar (e v')) =
        ∑ q : ((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n),
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords q.1.1 q.1.2 q.2.1 q.2.2)) f) *
            xVar (e q.1.1) * yVar (e q.1.2) * xVar (e q.2.1) * yVar (e q.2.2) := by
      simp [Fintype.sum_prod_type]
    have h2 : (∑ u1 : Fin k → Fin n, ∑ v1 : Fin k → Fin n, ∑ u2 : Fin k → Fin n, ∑ v2 : Fin k → Fin n,
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords u2 v2 u1 v1)) f) *
            xVar (e u1) * yVar (e v1) * xVar (e u2) * yVar (e v2)) =
        ∑ q : ((Fin k → Fin n) × (Fin k → Fin n)) × (Fin k → Fin n) × (Fin k → Fin n),
          MvPolynomial.C (ncCoeff (List.ofFn (packFourWords q.2.1 q.2.2 q.1.1 q.1.2)) f) *
            xVar (e q.1.1) * yVar (e q.1.2) * xVar (e q.2.1) * yVar (e q.2.2) := by
      simp [Fintype.sum_prod_type]
    change (∑ u, ∑ v, ∑ u', ∑ v', _) = (∑ u1, ∑ v1, ∑ u2, ∑ v2, _)
    rw [h1, h2]
    refine Fintype.sum_equiv swapUV _ _ ?_
    rintro ⟨⟨u, v⟩, ⟨u', v'⟩⟩
    dsimp only [swapUV, Equiv.coe_fn_mk]
    ac_rfl

/-- **Core HWY '11 Term-Factorization Lemma (`wrapTerm_quadContract_decomp`):**
For every balanced `WrapTerm F n (4 * k)` `T` (with `n ≥ 1` and `k ≥ 1`), the quadratic
contraction `quadContract F n k T.eval` decomposes as a sum of at most `n ^ k` bilinear products
`bilinearForm (A r) * bilinearForm (B r)` over `Fin (n ^ k)`. -/
theorem wrapTerm_quadContract_decomp {F : Type*} [CommSemiring F] {n k : Nat}
    (hn : 0 < n) (T : WrapTerm F n (4 * k)) (hbal : IsBalancedWrapTerm T) :
    ∃ (A B : Fin (n ^ k) → Matrix (Fin (n ^ k)) (Fin (n ^ k)) F),
      quadContract F n k T.eval =
        ∑ r : Fin (n ^ k), bilinearForm (A r) * bilinearForm (B r) := by
  classical
  have hbounds := isBalancedWrapTerm_bounds_fourK hbal
  obtain ⟨mode, hM_le⟩ := hwy_interval_alignment_le_k T.hfit hbounds.1 hbounds.2
  set M := misplacedSet k T.offset T.midDeg mode
  let z : Fin k → Fin n := fun _ => ⟨0, hn⟩
  -- For any fixed assignment `c : M → Fin n` to the misplaced positions `M`:
  -- build `w_L(u1, v1, c)` (for inside `I`, substituting `c` on `I ∩ Sᶜ`) and
  -- `w_R(u2, v2, c)` (for outside `I`, substituting `c` on `O ∩ S`).
  let fillIn (u1 v1 : Fin k → Fin n) (c : M → Fin n) : Fin (4 * k) → Fin n := fun p =>
    if hp : p ∈ M then c ⟨p, hp⟩ else packByMode mode u1 v1 z z p
  let fillOut (u2 v2 : Fin k → Fin n) (c : M → Fin n) : Fin (4 * k) → Fin n := fun p =>
    if hp : p ∈ M then c ⟨p, hp⟩ else packByMode mode z z u2 v2 p
  -- Indicator checks for matching `c` on the misplaced positions belonging to `S` (checked on `(u1, v1)`)
  -- and to `Sᶜ` (checked on `(u2, v2)`).
  let matchLeft (u1 v1 : Fin k → Fin n) (c : M → Fin n) : Prop :=
    ∀ p : M, inAlignedWindow k mode p.val = true → packByMode mode u1 v1 z z p.val = c p
  let matchRight (u2 v2 : Fin k → Fin n) (c : M → Fin n) : Prop :=
    ∀ p : M, inAlignedWindow k mode p.val = false → packByMode mode z z u2 v2 p.val = c p
  let e := wordIndexEquiv n k
  let matA (c : M → Fin n) : Matrix (Fin (n ^ k)) (Fin (n ^ k)) F :=
    Matrix.of fun i j =>
      let u1 := e.symm i
      let v1 := e.symm j
      if matchLeft u1 v1 c then
        ncCoeff (((List.ofFn (fillIn u1 v1 c)).drop T.offset).take T.midDeg) T.inner
      else 0
  let matB (c : M → Fin n) : Matrix (Fin (n ^ k)) (Fin (n ^ k)) F :=
    Matrix.of fun i j =>
      let u2 := e.symm i
      let v2 := e.symm j
      if matchRight u2 v2 c then
        T.ctx ((List.ofFn (fillOut u2 v2 c)).take T.offset)
          ((List.ofFn (fillOut u2 v2 c)).drop (T.offset + T.midDeg))
      else 0
  -- First show `quadContract F n k T.eval = ∑ c : M → Fin n, bilinearForm (matA c) * bilinearForm (matB c)`.
  have hsum_c :
      quadContract F n k T.eval =
        ∑ c : M → Fin n, bilinearForm (matA c) * bilinearForm (matB c) := by
    rw [quadContract_eq_sum_packByMode n k mode T.eval]
    -- Expand RHS `bilinearForm (matA c) * bilinearForm (matB c)` and swap `∑ c` inside
    have hrhs_term : ∀ c : M → Fin n,
        bilinearForm (matA c) * bilinearForm (matB c) =
          ∑ u1 : Fin k → Fin n, ∑ v1 : Fin k → Fin n, ∑ u2 : Fin k → Fin n, ∑ v2 : Fin k → Fin n,
            MvPolynomial.C (matA c (e u1) (e v1) * matB c (e u2) (e v2)) *
              xVar (e u1) * yVar (e v1) * xVar (e u2) * yVar (e v2) := by
      intro c
      unfold bilinearForm
      rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
      simp_rw [← Equiv.sum_comp e]
      rw [Finset.sum_mul]
      congr 1; funext u1
      rw [Finset.sum_mul]
      congr 1; funext v1
      rw [Finset.mul_sum]
      congr 1; funext u2
      rw [Finset.mul_sum]
      congr 1; funext v2
      rw [map_mul]; ring
    simp_rw [hrhs_term]
    conv_rhs => rw [Finset.sum_comm]
    congr 1; funext u1
    conv_rhs => rw [Finset.sum_comm]
    congr 1; funext v1
    conv_rhs => rw [Finset.sum_comm]
    congr 1; funext u2
    conv_rhs => rw [Finset.sum_comm]
    congr 1; funext v2
    -- Now compare the coefficient of `xVar (e u1) * yVar (e v1) * xVar (e u2) * yVar (e v2)`
    -- for fixed `(u1, v1, u2, v2)`.
    let w := packByMode mode u1 v1 u2 v2
    let c0 : M → Fin n := fun p => w p.val
    rw [Finset.sum_eq_single c0]
    · -- At `c = c0`, both `matchLeft` and `matchRight` hold, and `fillIn`/`fillOut` agree with `w`
      -- on the inside/outside segments respectively!
      have hml : matchLeft u1 v1 c0 := by
        intro p hp
        dsimp only [c0, w]
        exact (packByMode_depends_left mode u1 v1 u2 v2 z z p.val hp).symm
      have hmr : matchRight u2 v2 c0 := by
        intro p hp
        dsimp only [c0, w]
        exact (packByMode_depends_right mode u1 v1 z z u2 v2 p.val hp).symm
      have hin_eq : ((List.ofFn (fillIn u1 v1 c0)).drop T.offset).take T.midDeg =
          ((List.ofFn w).drop T.offset).take T.midDeg := by
        have hlen1 : (((List.ofFn (fillIn u1 v1 c0)).drop T.offset).take T.midDeg).length =
            T.midDeg := by
          rw [List.length_take, List.length_drop, List.length_ofFn]; have := T.hfit; omega
        have hlen2 : (((List.ofFn w).drop T.offset).take T.midDeg).length = T.midDeg := by
          rw [List.length_take, List.length_drop, List.length_ofFn]; have := T.hfit; omega
        apply List.ext_getElem (hlen1.trans hlen2.symm)
        intro idx h1 h2
        rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
            List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        let p : Fin (4 * k) := ⟨T.offset + idx, by have := T.hfit; omega⟩
        change fillIn u1 v1 c0 p = w p
        dsimp only [fillIn]
        by_cases hpM : p ∈ M
        · simp [hpM, c0]
        · simp only [hpM, ↓reduceDIte]
          have hpI : inInterval T.offset T.midDeg p = true := by
            simp only [inInterval, decide_eq_true_eq, p]; omega
          have hpS : inAlignedWindow k mode p = true := by
            have hnot : ¬ (inInterval T.offset T.midDeg p ≠ inAlignedWindow k mode p) := by
              simpa [M, misplacedSet] using hpM
            push Not at hnot
            rw [← hnot, hpI]
          exact (packByMode_depends_left mode u1 v1 u2 v2 z z p hpS).symm
      have hpre_eq : (List.ofFn (fillOut u2 v2 c0)).take T.offset =
          (List.ofFn w).take T.offset := by
        have hlen1 : ((List.ofFn (fillOut u2 v2 c0)).take T.offset).length = T.offset := by
          rw [List.length_take, List.length_ofFn]; have := T.hfit; omega
        have hlen2 : ((List.ofFn w).take T.offset).length = T.offset := by
          rw [List.length_take, List.length_ofFn]; have := T.hfit; omega
        apply List.ext_getElem (hlen1.trans hlen2.symm)
        intro idx h1 h2
        rw [List.getElem_take, List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]
        let p : Fin (4 * k) := ⟨idx, by have := T.hfit; omega⟩
        change fillOut u2 v2 c0 p = w p
        dsimp only [fillOut]
        by_cases hpM : p ∈ M
        · simp [hpM, c0]
        · simp only [hpM, ↓reduceDIte]
          have hpI : inInterval T.offset T.midDeg p = false := by
            simp only [inInterval, decide_eq_false_iff_not, p]; omega
          have hpS : inAlignedWindow k mode p = false := by
            have hnot : ¬ (inInterval T.offset T.midDeg p ≠ inAlignedWindow k mode p) := by
              simpa [M, misplacedSet] using hpM
            push Not at hnot
            rw [← hnot, hpI]
          exact (packByMode_depends_right mode u1 v1 z z u2 v2 p hpS).symm
      have hsuf_eq : (List.ofFn (fillOut u2 v2 c0)).drop (T.offset + T.midDeg) =
          (List.ofFn w).drop (T.offset + T.midDeg) := by
        have hlen1 : ((List.ofFn (fillOut u2 v2 c0)).drop (T.offset + T.midDeg)).length =
            4 * k - (T.offset + T.midDeg) := by
          rw [List.length_drop, List.length_ofFn]
        have hlen2 : ((List.ofFn w).drop (T.offset + T.midDeg)).length =
            4 * k - (T.offset + T.midDeg) := by
          rw [List.length_drop, List.length_ofFn]
        apply List.ext_getElem (hlen1.trans hlen2.symm)
        intro idx h1 h2
        rw [List.getElem_drop, List.getElem_ofFn, List.getElem_drop, List.getElem_ofFn]
        let p : Fin (4 * k) := ⟨T.offset + T.midDeg + idx, by omega⟩
        change fillOut u2 v2 c0 p = w p
        dsimp only [fillOut]
        by_cases hpM : p ∈ M
        · simp [hpM, c0]
        · simp only [hpM, ↓reduceDIte]
          have hpI : inInterval T.offset T.midDeg p = false := by
            simp only [inInterval, decide_eq_false_iff_not, p]; omega
          have hpS : inAlignedWindow k mode p = false := by
            have hnot : ¬ (inInterval T.offset T.midDeg p ≠ inAlignedWindow k mode p) := by
              simpa [M, misplacedSet] using hpM
            push Not at hnot
            rw [← hnot, hpI]
          exact (packByMode_depends_right mode u1 v1 z z u2 v2 p hpS).symm
      rw [T.ncCoeff_eval (by simp)]
      simp only [matA, matB, Matrix.of_apply, e.symm_apply_apply, hml, hmr, ↓reduceIte,
        hin_eq, hpre_eq, hsuf_eq]
      rw [mul_comm (ncCoeff _ _)]
    · -- For any `c ≠ c0`, either `matchLeft` or `matchRight` fails!
      intro c _ hcne
      have hfail : ¬ (matchLeft u1 v1 c ∧ matchRight u2 v2 c) := by
        rintro ⟨hml, hmr⟩
        apply hcne
        funext p
        cases hwin : inAlignedWindow k mode p.val with
        | true =>
            have h1 := hml p hwin
            have h2 := packByMode_depends_left mode u1 v1 u2 v2 z z p.val hwin
            exact h1.symm.trans h2.symm
        | false =>
            have h1 := hmr p hwin
            have h2 := packByMode_depends_right mode u1 v1 z z u2 v2 p.val hwin
            exact h1.symm.trans h2.symm
      have hprod0 : matA c (e u1) (e v1) * matB c (e u2) (e v2) = 0 := by
        by_cases hml : matchLeft u1 v1 c
        · have hmr : ¬ matchRight u2 v2 c := fun h => hfail ⟨hml, h⟩
          simp [matA, matB, e.symm_apply_apply, hml, hmr]
        · simp [matA, matB, e.symm_apply_apply, hml]
      simp [hprod0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Re-index `c : M → Fin n` into `Fin (n ^ M.card)` and pad up to `Fin (n ^ k)`.
  have hcard : Fintype.card (M → Fin n) = n ^ M.card := by
    simp [Fintype.card_pi]
  let ec : (M → Fin n) ≃ Fin (n ^ M.card) := Fintype.equivFinOfCardEq hcard
  have hpow_le : n ^ M.card ≤ n ^ k := Nat.pow_le_pow_right hn hM_le
  have hzero : bilinearForm (0 : Matrix (Fin (n ^ k)) (Fin (n ^ k)) F) = 0 := by
    simp [bilinearForm]
  refine ⟨fun r => if hr : r.val < n ^ M.card then matA (ec.symm ⟨r.val, hr⟩) else 0,
          fun r => if hr : r.val < n ^ M.card then matB (ec.symm ⟨r.val, hr⟩) else 0, ?_⟩
  rw [hsum_c]
  let s : Finset (Fin (n ^ k)) := Finset.univ.filter fun r => r.val < n ^ M.card
  symm
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_bij
      (fun (r : Fin (n ^ k)) (hr : r ∈ s) => ec.symm ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := ec.symm.injective heq
      have hval := congrArg Fin.val h1
      exact Fin.ext hval
    · intro c _
      refine ⟨⟨(ec c).val, Nat.lt_of_lt_of_le (ec c).isLt hpow_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ec c).isLt⟩, ?_⟩
      simp
    · intro r hr
      have hlt : r.val < n ^ M.card := (Finset.mem_filter.mp hr).2
      simp [hlt]
  · intro r _ hr
    have hnot : ¬ (r.val < n ^ M.card) := by simpa [s] using hr
    simp [hnot, hzero]

/-! ## Section 4: HWY '11 Conditional Superpolynomial & Exponential NC-Circuit Lower Bounds -/

/-- Helper: concatenate a list of `M`-term bilinear product decompositions into a single
`L.length * M`-term bilinear product decomposition. -/
private theorem bilinearProd_list_sum {F : Type*} [CommSemiring F] {N M : Nat}
    (L : List (MvPolynomial (Fin N ⊕ Fin N) F))
    (hL : ∀ p ∈ L, ∃ A B : Fin M → Matrix (Fin N) (Fin N) F,
      p = ∑ r : Fin M, bilinearForm (A r) * bilinearForm (B r)) :
    ∃ A B : Fin (L.length * M) → Matrix (Fin N) (Fin N) F,
      L.sum = ∑ r : Fin (L.length * M), bilinearForm (A r) * bilinearForm (B r) := by
  induction L with
  | nil =>
      refine ⟨fun r => Fin.elim0 (by simpa using r), fun r => Fin.elim0 (by simpa using r), ?_⟩
      simp
  | cons p t ih =>
      obtain ⟨Ap, Bp, hp⟩ := hL p List.mem_cons_self
      obtain ⟨At, Bt, ht⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      have hlen : (p :: t).length * M = M + t.length * M := by
        simp [Nat.succ_mul, Nat.add_comm]
      let e : Fin M ⊕ Fin (t.length * M) ≃ Fin ((p :: t).length * M) :=
        finSumFinEquiv.trans (finCongr hlen.symm)
      refine ⟨fun r => Sum.elim Ap At (e.symm r), fun r => Sum.elim Bp Bt (e.symm r), ?_⟩
      have hsum : (∑ x : Fin M ⊕ Fin (t.length * M),
            bilinearForm (Sum.elim Ap At x) * bilinearForm (Sum.elim Bp Bt x)) =
          ∑ r : Fin ((p :: t).length * M),
            bilinearForm (Sum.elim Ap At (e.symm r)) * bilinearForm (Sum.elim Bp Bt (e.symm r)) :=
        Fintype.sum_equiv e _ _ (fun x => by simp)
      rw [List.sum_cons, hp, ht]
      exact (Fintype.sum_sum_type (fun x =>
        bilinearForm (Sum.elim Ap At x) * bilinearForm (Sum.elim Bp Bt x))).symm.trans hsum

/-- **HWY '11 Homogeneous NC-Circuit to Bilinear-Product Reduction
(`hwy11_homogCircuit_to_bilinProd`):**
Every homogeneous non-commutative circuit `C : HomogNCCircuit F n (4 * k)` (`n ≥ 1, k ≥ 1`) of
size `s` computing `ncSquare F n (2 * k)` produces a bilinear-product decomposition of
`biquadPoly F (n ^ k)` with at most `s * (4 * k + 1) * n ^ k` terms. -/
theorem hwy11_homogCircuit_to_bilinProd {F : Type*} [CommSemiring F] {n k : Nat}
    (hn : 0 < n) (hk : 1 ≤ k) (C : HomogNCCircuit F n (4 * k))
    (hC : C.toNCCircuit.evalOut = ncSquare F n (2 * k)) :
    HasBilinearProdDecomp F (n ^ k) (C.size * (4 * k + 1) * n ^ k) := by
  obtain ⟨terms, hlen, hbal, hsum⟩ := hwy11_balanced_structure_decomp (by omega : 2 ≤ 4 * k) C
  have hq : biquadPoly F (n ^ k) = (terms.map (fun T => quadContract F n k T.eval)).sum := by
    rw [← quadContract_ncSquare_eq_biquadPoly, ← hC, ← hsum, quadContract_list_sum, List.map_map]
    rfl
  obtain ⟨A, B, hAB⟩ := bilinearProd_list_sum (terms.map fun T => quadContract F n k T.eval) (by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨T, hT, rfl⟩
    exact wrapTerm_quadContract_decomp hn T (hbal T hT))
  have hbd : HasBilinearProdDecomp F (n ^ k) ((terms.map fun T => quadContract F n k T.eval).length * n ^ k) :=
    ⟨A, B, hq.trans hAB⟩
  rw [List.length_map] at hbd
  exact hasBilinearProdDecomp_mono hbd (Nat.mul_le_mul_right (n ^ k) hlen)

/-- **HWY '11 General NC-Circuit to Sum-of-Squares Reduction (`hwy11_generalCircuit_to_sos`):**
Over any `[Field F]` with `[CharZero F]`, every arbitrary (not necessarily homogeneous)
non-commutative circuit `C : NCCircuit F n` (`n ≥ 1, k ≥ 1`) computing `ncSquare F n (2 * k)`
produces:
1. a signed sum-of-squares identity `HasSignedSoSIdentity F (n ^ k) M`, and
2. whenever `∃ I : F, I ^ 2 = -1` (e.g. `ℂ`), an unsigned `HasSoSIdentity F (n ^ k) M`,
where `M = 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1) * n ^ k`. -/
theorem hwy11_generalCircuit_to_sos {F : Type*} [Field F] [CharZero F] {n k : Nat}
    (hn : 0 < n) (hk : 1 ≤ k) (C : NCCircuit F n)
    (hC : C.evalOut = ncSquare F n (2 * k)) :
    let M := 2 * (((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1) * n ^ k)
    HasSignedSoSIdentity F (n ^ k) M ∧
    (∀ I : F, I ^ 2 = -1 → HasSoSIdentity F (n ^ k) M) := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  let Ch := C.homogenize hn (4 * k) (by omega)
  have hspec := C.homogenize_spec hn (4 * k) (by omega)
  have hCh_eval : Ch.toNCCircuit.evalOut = ncSquare F n (2 * k) := by
    rw [hspec.1, hC, homogPart_eq_self_of_isHomog]
    have h := ncSquare_isHomog F n (2 * k)
    have h4k : 2 * (2 * k) = 4 * k := by omega
    rwa [h4k] at h
  have hbil := hwy11_homogCircuit_to_bilinProd hn hk Ch hCh_eval
  have hsize : Ch.size = (4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1) := by
    simpa [Ch, show 2 * (4 * k) + 1 = 8 * k + 1 by omega] using hspec.2
  rw [hsize] at hbil
  exact ⟨hasSignedSoSIdentity_of_hasBilinearProdDecomp h2 hbil,
    fun I hI => hasSoSIdentity_of_hasBilinearProdDecomp_of_sq_neg_one h2 hI hbil⟩

/-- Explicit `{0, x_0, x_1}` matrix variable substitution mapping the `(4k) × (4k)` permanent
`ncPerm F (4 * k)` identically onto `ncSquare F 2 (2 * k)`:
for each `0 ≤ j < 2k`, row `j` places `x_0` in col `2j` and `x_1` in col `2j + 1`, while row
`j + 2k` places `x_1` in col `2j` and `x_0` in col `2j + 1`; all other entries are set to `0`. -/
def permToSquareMap (k : Nat) (idx : Fin ((4 * k) * (4 * k))) : Option (Fin 2) :=
  let r := idx.val / (4 * k)
  let c := idx.val % (4 * k)
  if r < 2 * k then
    if c = 2 * r then some 0
    else if c = 2 * r + 1 then some 1
    else none
  else
    let j := r - 2 * k
    if c = 2 * j then some 1
    else if c = 2 * j + 1 then some 0
    else none

/-- Helper: `permToSquareMap k (matVarIdx (4 * k) r c)` recovers the block-entry rule directly. -/
private theorem permToSquareMap_matVarIdx (k : Nat) (r c : Fin (4 * k)) :
    permToSquareMap k (matVarIdx (4 * k) r c) =
      if r.val < 2 * k then
        if c.val = 2 * r.val then some 0
        else if c.val = 2 * r.val + 1 then some 1
        else none
      else
        let j := r.val - 2 * k
        if c.val = 2 * j then some 1
        else if c.val = 2 * j + 1 then some 0
        else none := by
  have hpos : 0 < 4 * k := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  unfold permToSquareMap matVarIdx
  have hdiv : (r.val * (4 * k) + c.val) / (4 * k) = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (r.val * (4 * k) + c.val) % (4 * k) = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [hdiv, hmod]

/-- Permutation `wordToPerm k w : Equiv.Perm (Fin (4 * k))` associated with a binary word
`w : Fin (2 * k) → Fin 2`: swaps columns `2j` and `2j + 1` between rows `j` and `j + 2k`
according to `w j`. -/
def wordToPerm (k : Nat) (w : Fin (2 * k) → Fin 2) : Equiv.Perm (Fin (4 * k)) where
  toFun r :=
    if hr : r.val < 2 * k then
      ⟨2 * r.val + (w ⟨r.val, hr⟩).val, by have := (w ⟨r.val, hr⟩).isLt; omega⟩
    else
      ⟨2 * (r.val - 2 * k) + (1 - (w ⟨r.val - 2 * k, by omega⟩).val), by
        have := (w ⟨r.val - 2 * k, by omega⟩).isLt; omega⟩
  invFun c :=
    let j := c.val / 2
    let b := c.val % 2
    have hj : j < 2 * k := by have := c.isLt; omega
    if b = (w ⟨j, hj⟩).val then ⟨j, by omega⟩ else ⟨j + 2 * k, by omega⟩
  left_inv r := by
    by_cases hr : r.val < 2 * k
    · simp only [hr, ↓reduceDIte]
      have hw := (w ⟨r.val, hr⟩).isLt
      have hdiv : (2 * r.val + (w ⟨r.val, hr⟩).val) / 2 = r.val := by omega
      have hmod : (2 * r.val + (w ⟨r.val, hr⟩).val) % 2 = (w ⟨r.val, hr⟩).val := by omega
      have hfin : (⟨(2 * r.val + (w ⟨r.val, hr⟩).val) / 2, by omega⟩ : Fin (2 * k)) =
          ⟨r.val, hr⟩ := Fin.ext hdiv
      simp only [hmod, hfin, ↓reduceIte]
      exact Fin.ext hdiv
    · simp only [hr, ↓reduceDIte]
      have hw := (w ⟨r.val - 2 * k, by omega⟩).isLt
      have hdiv : (2 * (r.val - 2 * k) + (1 - (w ⟨r.val - 2 * k, by omega⟩).val)) / 2 =
          r.val - 2 * k := by omega
      have hmod : (2 * (r.val - 2 * k) + (1 - (w ⟨r.val - 2 * k, by omega⟩).val)) % 2 =
          1 - (w ⟨r.val - 2 * k, by omega⟩).val := by omega
      have hfin : (⟨(2 * (r.val - 2 * k) + (1 - (w ⟨r.val - 2 * k, by omega⟩).val)) / 2,
          by omega⟩ : Fin (2 * k)) = ⟨r.val - 2 * k, by omega⟩ := Fin.ext hdiv
      have hne : 1 - (w ⟨r.val - 2 * k, by omega⟩).val ≠ (w ⟨r.val - 2 * k, by omega⟩).val := by
        omega
      simp only [hmod, hfin, hne, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)
  right_inv c := by
    dsimp only
    have hc := c.isLt
    have hj : c.val / 2 < 2 * k := by omega
    have hw := (w ⟨c.val / 2, hj⟩).isLt
    by_cases hb : c.val % 2 = (w ⟨c.val / 2, hj⟩).val
    · simp only [hb, ↓reduceIte, hj, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · have hnot : ¬ (c.val / 2 + 2 * k < 2 * k) := by omega
      simp only [hb, ↓reduceIte, hnot, ↓reduceDIte]
      have hsub : c.val / 2 + 2 * k - 2 * k = c.val / 2 := by omega
      have hfin : (⟨c.val / 2 + 2 * k - 2 * k, by omega⟩ : Fin (2 * k)) = ⟨c.val / 2, hj⟩ :=
        Fin.ext hsub
      have hval : (w ⟨c.val / 2 + 2 * k - 2 * k, by omega⟩).val = (w ⟨c.val / 2, hj⟩).val :=
        congrArg (fun x => (w x).val) hfin
      exact Fin.ext (by dsimp only; omega)

/-- **Exact Projection from `ncPerm F (4 * k)` to `ncSquare F 2 (2 * k)`
(`ncSubstOpt_ncPerm_eq_ncSquare`):**
Under the `{0, x_0, x_1}` variable substitution `permToSquareMap k`, the non-commutative
permanent `ncPerm F (4 * k)` evaluates identically to `ncSquare F 2 (2 * k)` over every
commutative semiring `F`. -/
theorem ncSubstOpt_ncPerm_eq_ncSquare (F : Type*) [CommSemiring F] (k : Nat) :
    ncSubstOpt (permToSquareMap k) (ncPerm F (4 * k)) = ncSquare F 2 (2 * k) := by
  classical
  rw [ncPerm, map_sum, ncSquare]
  -- Helper: list product of `ncVar`s equals `ncMonomial`.
  have hprod_var : ∀ l : List (Fin 2),
      (l.map (ncVar F)).prod = ncMonomial l (1 : F) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
        rw [List.map_cons, List.prod_cons, ih, ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
  -- Helper: list product containing `0` equals `0`.
  have hprod_zero : ∀ l : List (NCPoly F 2), (0 : NCPoly F 2) ∈ l → l.prod = 0 := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a t ih =>
        rw [List.prod_cons]
        rcases List.mem_cons.mp hl with rfl | ht
        · exact zero_mul _
        · rw [ih ht, mul_zero]
  -- Evaluate `ncSubstOpt (permToSquareMap k)` on each permutation `σ`.
  let validPerms : Finset (Equiv.Perm (Fin (4 * k))) :=
    Finset.univ.filter fun σ =>
      ∀ r : Fin (4 * k), (permToSquareMap k (matVarIdx (4 * k) r (σ r))).isSome = true
  rw [← Finset.sum_subset (Finset.subset_univ validPerms)]
  · -- Bijection between `validPerms` and `Fin (2 * k) → Fin 2` via `wordToPerm k`.
    refine Finset.sum_bij
      (fun (σ : Equiv.Perm (Fin (4 * k))) (hσ : σ ∈ validPerms) =>
        fun j : Fin (2 * k) =>
          if (σ ⟨j.val, by omega⟩).val = 2 * j.val then (0 : Fin 2) else 1)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · -- Injectivity on `validPerms`: knowing `σ(j)` for `j < 2k` forces `σ(j + 2k)` by injectivity of `σ`!
      intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hv1 := (Finset.mem_filter.mp hσ₁).2
      have hv2 := (Finset.mem_filter.mp hσ₂).2
      have hpair : ∀ (σ : Equiv.Perm (Fin (4 * k))),
          (∀ r, (permToSquareMap k (matVarIdx (4 * k) r (σ r))).isSome = true) →
          ∀ j : Fin (2 * k),
            ((σ ⟨j.val, by omega⟩).val = 2 * j.val ∧
              (σ ⟨j.val + 2 * k, by omega⟩).val = 2 * j.val + 1) ∨
            ((σ ⟨j.val, by omega⟩).val = 2 * j.val + 1 ∧
              (σ ⟨j.val + 2 * k, by omega⟩).val = 2 * j.val) := by
        intro σ hv j
        have h1 := hv ⟨j.val, by omega⟩
        have h2 := hv ⟨j.val + 2 * k, by omega⟩
        rw [permToSquareMap_matVarIdx] at h1 h2
        have hlt : j.val < 2 * k := j.isLt
        have hge : ¬ (j.val + 2 * k < 2 * k) := by omega
        have hsub : j.val + 2 * k - 2 * k = j.val := by omega
        simp only [hlt, hge, hsub, ↓reduceIte] at h1 h2
        have hne : σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 2 * k, by omega⟩ := by
          intro h; have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        have hne_val : (σ ⟨j.val, by omega⟩).val ≠ (σ ⟨j.val + 2 * k, by omega⟩).val :=
          fun h => hne (Fin.ext h)
        by_cases ha : (σ ⟨j.val, by omega⟩).val = 2 * j.val
        · by_cases hb : (σ ⟨j.val + 2 * k, by omega⟩).val = 2 * j.val
          · exfalso; exact hne_val (ha.trans hb.symm)
          · by_cases hc : (σ ⟨j.val + 2 * k, by omega⟩).val = 2 * j.val + 1
            · exact Or.inl ⟨ha, hc⟩
            · simp [hb, hc] at h2
        · by_cases ha' : (σ ⟨j.val, by omega⟩).val = 2 * j.val + 1
          · by_cases hb : (σ ⟨j.val + 2 * k, by omega⟩).val = 2 * j.val
            · exact Or.inr ⟨ha', hb⟩
            · by_cases hc : (σ ⟨j.val + 2 * k, by omega⟩).val = 2 * j.val + 1
              · exfalso; exact hne_val (ha'.trans hc.symm)
              · simp [hb, hc] at h2
          · simp [ha, ha'] at h1
      ext r
      by_cases hr : r.val < 2 * k
      · let j : Fin (2 * k) := ⟨r.val, hr⟩
        have hj := congrFun heq j
        have hp1 := hpair σ₁ hv1 j
        have hp2 := hpair σ₂ hv2 j
        rcases hp1 with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;> rcases hp2 with ⟨h2a, _⟩ | ⟨h2a, _⟩
        · exact h1a.trans h2a.symm
        · exfalso; simp [j, h1a, h2a] at hj
        · exfalso; simp [j, h1a, h2a] at hj
        · exact h1a.trans h2a.symm
      · let j : Fin (2 * k) := ⟨r.val - 2 * k, by omega⟩
        have hj := congrFun heq j
        have hp1 := hpair σ₁ hv1 j
        have hp2 := hpair σ₂ hv2 j
        have hr_eq : (⟨j.val + 2 * k, by omega⟩ : Fin (4 * k)) = r := Fin.ext (by dsimp [j]; omega)
        rw [hr_eq] at hp1 hp2
        rcases hp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact h1b.trans h2b.symm
        · exfalso; simp [j, h1a, h2a] at hj
        · exfalso; simp [j, h1a, h2a] at hj
        · exact h1b.trans h2b.symm
    · -- Surjectivity: `wordToPerm k w ∈ validPerms` maps back to `w`.
      intro w _
      refine ⟨wordToPerm k w, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
        rw [permToSquareMap_matVarIdx]
        by_cases hr : r.val < 2 * k
        · simp only [hr, ↓reduceIte, wordToPerm, Equiv.coe_fn_mk, ↓reduceDIte]
          have hw := (w ⟨r.val, hr⟩).isLt
          interval_cases (w ⟨r.val, hr⟩).val <;> simp
        · simp only [hr, ↓reduceIte, wordToPerm, Equiv.coe_fn_mk, ↓reduceDIte]
          have hw := (w ⟨r.val - 2 * k, by omega⟩).isLt
          interval_cases (w ⟨r.val - 2 * k, by omega⟩).val <;> simp
      · funext j
        simp only [wordToPerm, Equiv.coe_fn_mk, j.isLt, ↓reduceDIte]
        have hw := (w j).isLt
        have h01 : (w j).val = 0 ∨ (w j).val = 1 := by omega
        rcases h01 with h0 | h1
        · have hj0 : w j = 0 := Fin.ext h0
          simp [hj0]
        · have hj1 : w j = 1 := Fin.ext h1
          simp [hj1]
    · -- Value agreement on `validPerms`: `ncSubstOpt (permToSquareMap k)` yields `w ++ w`.
      intro σ hσ
      have hv := (Finset.mem_filter.mp hσ).2
      rw [ncSubstOpt_ncMonomial, one_smul]
      let w : Fin (2 * k) → Fin 2 := fun j =>
        if (σ ⟨j.val, by omega⟩).val = 2 * j.val then 0 else 1
      have hw_eq : (fun j : Fin (2 * k) =>
          if (σ ⟨j.val, by omega⟩).val = 2 * j.val then (0 : Fin 2) else 1) = w := rfl
      rw [hw_eq, ← hprod_var (List.ofFn w ++ List.ofFn w)]
      apply congrArg List.prod
      rw [List.map_append]
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_ofFn, permWord]
        let r : Fin (4 * k) := ⟨idx, by simp at h1; exact h1⟩
        have hr_ok := hv r
        rw [permToSquareMap_matVarIdx] at hr_ok ⊢
        dsimp only [r] at hr_ok ⊢
        by_cases hlt : idx < 2 * k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_ofFn]
          simp only [hlt, ↓reduceIte] at hr_ok ⊢
          by_cases hc0 : (σ ⟨idx, by simp at h1; exact h1⟩).val = 2 * idx
          · simp only [w, hc0, ↓reduceIte]
          · by_cases hc1 : (σ ⟨idx, by simp at h1; exact h1⟩).val = 2 * idx + 1
            · simp only [w, hc0, ↓reduceIte]
              simp only [hc1, ↓reduceIte]
            · simp only [hc0, hc1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hr_ok
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_ofFn]
          simp only [hlt, ↓reduceIte, List.length_map, List.length_ofFn] at hr_ok ⊢
          let j : Fin (2 * k) := ⟨idx - 2 * k, by simp at h1; omega⟩
          have hj_ok := hv ⟨j.val, by omega⟩
          rw [permToSquareMap_matVarIdx] at hj_ok
          simp only [j.isLt, ↓reduceIte] at hj_ok
          have hne_val : (σ ⟨j.val, by omega⟩).val ≠ (σ ⟨idx, by simp at h1; exact h1⟩).val := by
            intro h
            have := congrArg Fin.val (σ.injective (Fin.ext h))
            dsimp [j] at this; omega
          by_cases hc0 : (σ ⟨idx, by simp at h1; exact h1⟩).val = 2 * (idx - 2 * k)
          · have hne0 : (σ ⟨j.val, by omega⟩).val ≠ 2 * j.val := by
              intro h; exact hne_val (h.trans hc0.symm)
            simp only [w, j, hc0, hne0, ↓reduceIte]
          · by_cases hc1 : (σ ⟨idx, by simp at h1; exact h1⟩).val = 2 * (idx - 2 * k) + 1
            · have heq0 : (σ ⟨j.val, by omega⟩).val = 2 * j.val := by
                by_cases ha : (σ ⟨j.val, by omega⟩).val = 2 * j.val
                · exact ha
                · by_cases hb : (σ ⟨j.val, by omega⟩).val = 2 * j.val + 1
                  · exfalso; exact hne_val (hb.trans hc1.symm)
                  · simp only [ha, hb, ↓reduceIte, Option.isSome_none,
                      Bool.false_eq_true] at hj_ok
              simp only [w, j, hc0, heq0, ↓reduceIte]
              simp only [hc1, ↓reduceIte]
            · simp only [hc0, hc1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hr_ok
  · -- Non-valid permutations evaluate to `0`.
    intro σ _ hnot
    have hfail : ¬ ∀ r : Fin (4 * k),
        (permToSquareMap k (matVarIdx (4 * k) r (σ r))).isSome = true := by
      simpa [validPerms] using hnot
    push Not at hfail
    rcases hfail with ⟨r, hr⟩
    have hnone : permToSquareMap k (matVarIdx (4 * k) r (σ r)) = none := by
      cases h : permToSquareMap k (matVarIdx (4 * k) r (σ r)) with
      | none => rfl
      | some _ => simp [h] at hr
    rw [ncSubstOpt_ncMonomial, one_smul]
    apply hprod_zero
    rw [List.mem_map]
    refine ⟨matVarIdx (4 * k) r (σ r), ?_, by simp [hnone]⟩
    rw [List.mem_ofFn]
    exact ⟨r, rfl⟩

/-- **HWY '11 Master Conditional Lower Bound Theorem (`hwy11_sos_superlinear_implies_exp_ncPerm_lb`):**
Over every characteristic-zero field `[Field F] [CharZero F]` (strictly excluding characteristic `2`,
where `zmod2_sos_collapse_all_n` gives `SoS_{𝔽₂}(N, N) = 1`):
1. Any signed sum-of-squares lower bound `∀ m, HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m`
   forces every `NCCircuit F ((4 * k) * (4 * k))` computing `ncPerm F (4 * k)` (and every
   `NCCircuit F 2` computing `ncSquare F 2 (2 * k)`) to satisfy
   `g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)`.
2. Whenever `∃ I : F, I ^ 2 = -1` (e.g. `ℂ`), the exact same circuit lower bound follows from an
   unsigned classical Hurwitz lower bound `∀ m, HasSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m`.
In particular, a superlinear Hurwitz bound `SoS_ℂ(N, N) ≥ N^{1 + ε}` (`g = 2^{ε k}`) implies an
exponential `2^{Ω(k)}` lower bound on general non-commutative circuits for the permanent! -/
theorem hwy11_sos_superlinear_implies_exp_ncPerm_lb {F : Type*} [Field F] [CharZero F]
    {k g : Nat} (hk : 1 ≤ k) :
    ((∀ m, HasSignedSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
      (∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)) ∧
      (∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1))) ∧
    (∀ I : F, I ^ 2 = -1 →
      (∀ m, HasSoSIdentity F (2 ^ k) m → 2 ^ k * g ≤ m) →
      (∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1)) ∧
      (∀ C : NCCircuit F ((4 * k) * (4 * k)), C.evalOut = ncPerm F (4 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1))) := by
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hcancel : ∀ A : Nat, 2 ^ k * g ≤ 2 * (A * (4 * k + 1) * 2 ^ k) →
      g ≤ 2 * A * (4 * k + 1) := by
    intro A hle
    have hrew : 2 * (A * (4 * k + 1) * 2 ^ k) = 2 ^ k * (2 * A * (4 * k + 1)) := by ring
    rw [hrew] at hle
    exact Nat.le_of_mul_le_mul_left hle h2k_pos
  constructor
  · intro hlb
    have hsq : ∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1) := by
      intro C hC
      have hsos := (hwy11_generalCircuit_to_sos (by omega : 0 < 2) hk C hC).1
      exact hcancel _ (hlb _ hsos)
    refine ⟨hsq, ?_⟩
    intro C hC
    let C' := C.mapVars (permToSquareMap k)
    have hC' : C'.evalOut = ncSquare F 2 (2 * k) := by
      rw [NCCircuit.mapVars_evalOut, hC, ncSubstOpt_ncPerm_eq_ncSquare]
    exact hsq C' hC'
  · intro I hI hlb
    have hsq : ∀ C : NCCircuit F 2, C.evalOut = ncSquare F 2 (2 * k) →
        g ≤ 2 * ((4 * k + 2) + C.size * (4 * k + 1) * (8 * k + 1)) * (4 * k + 1) := by
      intro C hC
      have hsos := (hwy11_generalCircuit_to_sos (by omega : 0 < 2) hk C hC).2 I hI
      exact hcancel _ (hlb _ hsos)
    refine ⟨hsq, ?_⟩
    intro C hC
    let C' := C.mapVars (permToSquareMap k)
    have hC' : C'.evalOut = ncSquare F 2 (2 * k) := by
      rw [NCCircuit.mapVars_evalOut, hC, ncSubstOpt_ncPerm_eq_ncSquare]
    exact hsq C' hC'

end PNP.HWYSumOfSquaresToNCCircuitLB
