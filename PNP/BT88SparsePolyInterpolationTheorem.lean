/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88PrimeEvaluationCore
import PNP.BT88HankelLocatorCore
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ben-Or–Tiwari (STOC 1988) Deterministic Sparse Interpolation Theorem & Sharpness Witnesses

This module assembles the full deterministic black-box sparse multivariate polynomial interpolation
and identity-testing theorems of Michael Ben-Or and Prasoon Tiwari (*STOC 1988*, pp. 301–309,
`doi:10.1145/62212.62241`), together with concrete non-vacuity and sharpness witnesses:

1. **Vandermonde Coefficient Recovery (`Section 1`):**
   - Defines the computable Vandermonde linear-system solver `solveVandermondeCoeffs v a` using
     adjugate inversion of `(Matrix.vandermonde v)ᵀ`.
   - Proves **Vandermonde Coefficient Recovery (`bt88_vandermonde_coeff_unique`)**: once the `t`
     distinct monomial values `v_0, …, v_{t-1}` are recovered, the `t × t` transposed Vandermonde
     system `∑_j c_j v_j^k = a_k` (`0 ≤ k < t`) is nonsingular and uniquely recovers `(c_0, …, c_{t-1})`.

2. **Flagship Deterministic Sparse Interpolation & Sharp `T`-Query PIT (`Section 2`):**
   - Constructs the black-box reconstruction algorithm `bt88Interpolate p T seq` taking ONLY the
     `2 T` prime-power evaluations `seq : Fin (2 * T) → F` (combining Hankel sparsity recovery,
     Prony locator polynomial solution, root extraction, prime-exponent decoding, and Vandermonde
     coefficient solving).
   - Proves `bt88Interpolate_eq_self` and `bt88_deterministic_sparse_interpolation`: every
     `T`-sparse polynomial `P : MvPolynomial (Fin n) F` over ANY characteristic-zero field `F` is
     uniquely and identically reconstructed from `evalSeq p P (2 * T)`.
   - Proves **Sharp `T`-Query Deterministic Sparse PIT (`bt88_deterministic_sparse_pit_T`)**, its
     `2T`-query corollary (`bt88_deterministic_sparse_pit_2T`), and the computable boolean oracle
     tester `bt88BlackBoxPIT` (`bt88_blackBoxPIT_iff`): `T` prime-power evaluations strictly suffice
     for zero-testing, with ZERO randomness and ZERO dependence on degree `d` or dimension `n`.

3. **Concrete 3-Variable, 3-Sparse Witness over `ℚ` (`Section 3`):**
   - Exhibits `P(x, y, z) = 5 x² y - 3 y z³ + 7` over `ℚ` with canonical primes `(2, 3, 5)`,
     explicitly verifying monomial values `(1, 12, 375)`, computable decoding, exact `3 × 3` Hankel
     determinant `-234169928782020 ≠ 0`, exact locator polynomial `(Z - 1)(Z - 12)(Z - 375)`,
     exact Vandermonde coefficients `(7, 5, -3)`, and end-to-end `bt88Interpolate` reconstruction.

4. **Unconditional Query-Count & Characteristic-Zero Sharpness (`Section 4`):**
   - Proves `T - 1` prime-power queries fail for PIT for EVERY `T ≥ 1` (`bt88_pit_query_count_sharp`),
     and `2T - 1` queries fail to determine a `T`-sparse polynomial uniquely for EVERY `T ≥ 1`
     (`bt88_interp_query_count_sharp`).
   - Proves that over EVERY prime field `ZMod q`, `monValCast (ZMod q) p` collides and an explicit
     nonzero `2`-sparse polynomial vanishes at ALL prime-power points `k : ℕ`
     (`bt88_char_pos_pit_failure`), plus an explicit `ZMod 7` witness `X_0^4 - X_1^2` under `(2, 3)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BT88SparsePolyInterpolationTheorem

open scoped BigOperators Polynomial Matrix
open PNP.BT88PrimeEvaluationCore
open PNP.BT88HankelLocatorCore

/-! ## Section 1: Vandermonde Coefficient Recovery -/

section VandermondeRecovery

/-- Transposed Vandermonde linear system action: `((Matrix.vandermonde v)ᵀ *ᵥ c) k = ∑_j c_j v_j^k`. -/
theorem vandermonde_transpose_mulVec_apply {F : Type*} [CommRing F] {t : ℕ}
    (v c : Fin t → F) (k : Fin t) :
    ((Matrix.vandermonde v)ᵀ.mulVec c) k = powerSumSeq c v k.val := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    powerSumSeq]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The transposed square Vandermonde matrix is nonsingular whenever `v` is injective. -/
theorem vandermonde_transpose_det_ne_zero {F : Type*} [CommRing F] [IsDomain F] {t : ℕ}
    {v : Fin t → F} (hv : Function.Injective v) :
    ((Matrix.vandermonde v)ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv

/-- Explicit computable Vandermonde coefficient solver via adjugate inversion of
`(Matrix.vandermonde v)ᵀ`, reading only the first `t` evaluations `a 0, …, a (t - 1)`. -/
def solveVandermondeCoeffs {F : Type*} [Field F] [DecidableEq F] {t : ℕ}
    (v : Fin t → F) (a : ℕ → F) : Fin t → F :=
  ((Matrix.vandermonde v)ᵀ).det⁻¹ •
    ((Matrix.vandermonde v)ᵀ).adjugate.mulVec (fun k : Fin t => a k.val)

/-- Congruence lemma: `solveVandermondeCoeffs v a` depends only on `a k` for `k < t`. -/
theorem solveVandermondeCoeffs_congr {F : Type*} [Field F] [DecidableEq F] {t : ℕ}
    (v : Fin t → F) {a b : ℕ → F} (h : ∀ k < t, a k = b k) :
    solveVandermondeCoeffs v a = solveVandermondeCoeffs v b := by
  unfold solveVandermondeCoeffs
  have hvec : (fun k : Fin t => a k.val) = (fun k : Fin t => b k.val) := by
    ext k
    exact h k.val k.isLt
  rw [hvec]

/-- **Vandermonde Coefficient Recovery Theorem (`bt88_vandermonde_coeff_unique`):**
For any injective tuple `v : Fin t → F`, coefficient vector `c : Fin t → F`, and evaluation
sequence `a : ℕ → F` agreeing with `powerSumSeq c v` on `0 ≤ k < t`:
1. `(Matrix.vandermonde v)ᵀ` has nonzero determinant;
2. `c` is the unique solution of `(Matrix.vandermonde v)ᵀ *ᵥ c' = (a_0, …, a_{t-1})^T`;
3. `solveVandermondeCoeffs v a = c`. -/
theorem bt88_vandermonde_coeff_unique {F : Type*} [Field F] [DecidableEq F] {t : ℕ}
    {v c : Fin t → F} {a : ℕ → F}
    (hv : Function.Injective v)
    (ha : ∀ k : Fin t, powerSumSeq c v k.val = a k.val) :
    ((Matrix.vandermonde v)ᵀ).det ≠ 0 ∧
    (∀ c' : Fin t → F,
      (Matrix.vandermonde v)ᵀ.mulVec c' = (fun k : Fin t => a k.val) ↔ c' = c) ∧
    solveVandermondeCoeffs v a = c := by
  have hdet : ((Matrix.vandermonde v)ᵀ).det ≠ 0 := vandermonde_transpose_det_ne_zero hv
  have hmul : (Matrix.vandermonde v)ᵀ.mulVec c = fun k : Fin t => a k.val := by
    ext k
    rw [vandermonde_transpose_mulVec_apply, ha k]
  have hsolve : solveVandermondeCoeffs v a = c := by
    unfold solveVandermondeCoeffs
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  refine ⟨hdet, ?_, hsolve⟩
  intro c'
  constructor
  · intro hc'
    have h1 := congrArg
      (fun u => ((Matrix.vandermonde v)ᵀ).det⁻¹ • ((Matrix.vandermonde v)ᵀ).adjugate.mulVec u) hc'
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, inv_mul_cancel₀ hdet, one_smul] at h1
    exact h1.trans hsolve
  · rintro rfl
    exact hmul

end VandermondeRecovery

/-! ## Section 2: Flagship Ben-Or–Tiwari Deterministic Sparse Interpolation & Sharp `T`-Query PIT -/

section DeterministicInterpolationAndPIT

/-- Zero-padded extension of a finite black-box trace `seq : Fin m → F` to `ℕ → F`. -/
def extendSeq {F : Type*} [Zero F] {m : ℕ} (seq : Fin m → F) (k : ℕ) : F :=
  if h : k < m then seq ⟨k, h⟩ else 0

/-- For every `k < m`, `extendSeq seq k` equals `seq ⟨k, hk⟩`. -/
@[simp] theorem extendSeq_of_lt {F : Type*} [Zero F] {m : ℕ} (seq : Fin m → F)
    {k : ℕ} (hk : k < m) : extendSeq seq k = seq ⟨k, hk⟩ := by
  unfold extendSeq
  simp only [hk, ↓reduceDIte]

/-- Natural-number preimage extractor over an arbitrary semiring `F` (exact left-inverse of
`Nat.cast` whenever `[CharZero F]`). -/
noncomputable def natPreimage (F : Type*) [Semiring F] (x : F) : ℕ := by
  classical
  exact if h : ∃ w : ℕ, (w : F) = x then Classical.choose h else 0

/-- Over any characteristic-zero semiring `F`, `natPreimage F (w : F) = w`. -/
@[simp] theorem natPreimage_natCast {F : Type*} [Semiring F] [CharZero F] (w : ℕ) :
    natPreimage F (w : F) = w := by
  classical
  unfold natPreimage
  have hex : ∃ u : ℕ, (u : F) = (w : F) := ⟨w, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact Nat.cast_injective (Classical.choose_spec hex)

/-- Computable natural-number extractor for rational numbers `q : ℚ`. -/
def ratToNat (q : ℚ) : ℕ :=
  if q.den = 1 ∧ 0 ≤ q.num then q.num.toNat else 0

/-- For every `w : ℕ`, `ratToNat (w : ℚ) = w`. -/
@[simp] theorem ratToNat_natCast (w : ℕ) : ratToNat (w : ℚ) = w := by
  simp [ratToNat]

/-- **Ben-Or–Tiwari Black-Box Sparse Interpolation Algorithm (`bt88Interpolate`):**
Given a prime tuple `p : Fin n → ℕ`, a sparsity bound `T : ℕ`, and ONLY the `2 * T` black-box
prime-power evaluations `seq : Fin (2 * T) → F`:
1. recovers exact sparsity `t := recoverSparsity a T` from leading Hankel minors;
2. solves the `t × t` Hankel system to reconstruct Prony's locator polynomial `Λ`;
3. extracts the distinct root set `R := Λ.roots.toFinset`;
4. solves the `|R| × |R|` transposed Vandermonde system for exact coefficients `c`;
5. decodes each root back to its exponent vector via `decodeMonomial p` and sums `c_j · X^{m_j}`. -/
noncomputable def bt88Interpolate {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (p : Fin n → ℕ) (T : ℕ) (seq : Fin (2 * T) → F) : MvPolynomial (Fin n) F :=
  let a : ℕ → F := extendSeq seq
  let t : ℕ := recoverSparsity a T
  let Λ : Polynomial F := recoveredLocatorPoly a t
  let R : Finset F := Λ.roots.toFinset
  let e : Fin R.card ≃ R := R.equivFin.symm
  let v : Fin R.card → F := fun j => (e j).val
  let c : Fin R.card → F := solveVandermondeCoeffs v a
  ∑ j : Fin R.card, MvPolynomial.monomial (decodeMonomial p (natPreimage F (v j))) (c j)

/-- **Exact End-to-End Reconstruction Theorem (`bt88Interpolate_eq_self`):**
For every `T`-sparse multivariate polynomial `P : MvPolynomial (Fin n) F` over a characteristic-zero
field `F` and every distinct prime tuple `p : Fin n → ℕ`, running `bt88Interpolate p T` on the
`2 * T` prime-power evaluations `evalSeq p P (2 * T)` reconstructs `P` identically. -/
theorem bt88Interpolate_eq_self {F : Type*} [Field F] [CharZero F] [DecidableEq F] {n : ℕ}
    {p : Fin n → ℕ} (hp : IsPrimeTuple p) {T : ℕ} {P : MvPolynomial (Fin n) F}
    (hT : IsSparse P T) :
    bt88Interpolate p T (evalSeq p P (2 * T)) = P := by
  let t₀ : ℕ := sparsity P
  obtain ⟨e₀, hc₀, hv₀, _, heval₀⟩ := bt88_eval_prime_powers_fin hp P
  let c₀ : Fin t₀ → F := fun j => P.coeff (e₀ j).val
  let v₀ : Fin t₀ → F := fun j => monValCast F p (e₀ j).val
  let a₀ : ℕ → F := powerSumSeq c₀ v₀
  let a : ℕ → F := extendSeq (evalSeq p P (2 * T))
  have ha_agree : ∀ k < 2 * T, a k = a₀ k := by
    intro k hk
    simp only [a, extendSeq_of_lt _ hk, evalSeq, a₀, powerSumSeq]
    exact heval₀ k
  have ht_le : t₀ ≤ T := hT
  have ht_rec : recoverSparsity a T = t₀ := by
    rw [recoverSparsity_congr T ha_agree]
    exact bt88_recoverSparsity_eq hc₀ hv₀ T ht_le
  have hΛ_rec : recoveredLocatorPoly a (recoverSparsity a T) = locatorPoly v₀ := by
    rw [ht_rec, recoveredLocatorPoly_congr (fun k hk => ha_agree k (by omega))]
    exact bt88_recoveredLocatorPoly_eq hc₀ hv₀
  have hR_eq : (recoveredLocatorPoly a (recoverSparsity a T)).roots.toFinset =
      Finset.univ.image v₀ := by
    rw [hΛ_rec]
    exact locatorPoly_roots_toFinset v₀
  -- Unfold `bt88Interpolate` and transport the root enumeration via an explicit permutation `σ`.
  dsimp only [bt88Interpolate]
  set R : Finset F := (recoveredLocatorPoly a (recoverSparsity a T)).roots.toFinset
  let e : Fin R.card ≃ R := R.equivFin.symm
  let v : Fin R.card → F := fun j => (e j).val
  have hv_inj : Function.Injective v := by
    intro j₁ j₂ h
    exact e.injective (Subtype.ext h)
  have hR_card : R.card = t₀ := by
    rw [hR_eq, Finset.card_image_of_injective _ hv₀, Finset.card_fin]
  -- Build the exact bijection `σ : Fin R.card ≃ Fin t₀` satisfying `v j = v₀ (σ j)`.
  have hex_mem : ∀ j : Fin R.card, ∃ i : Fin t₀, v₀ i = v j := by
    intro j
    have hj : v j ∈ Finset.univ.image v₀ := by
      rw [← hR_eq]
      exact (e j).property
    rcases Finset.mem_image.mp hj with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let σFun : Fin R.card → Fin t₀ := fun j => Classical.choose (hex_mem j)
  have hσ_spec : ∀ j : Fin R.card, v₀ (σFun j) = v j :=
    fun j => Classical.choose_spec (hex_mem j)
  have hσ_inj : Function.Injective σFun := by
    intro j₁ j₂ h
    apply hv_inj
    rw [← hσ_spec j₁, ← hσ_spec j₂, h]
  have hσ_bij : Function.Bijective σFun := by
    refine ⟨hσ_inj, ?_⟩
    have hcard_eq : Fintype.card (Fin R.card) = Fintype.card (Fin t₀) := by
      simp [hR_card]
    exact (Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, hcard_eq⟩ |>.2
  let σ : Fin R.card ≃ Fin t₀ := Equiv.ofBijective σFun hσ_bij
  have hσ_eq : ∀ j : Fin R.card, v j = v₀ (σ j) := fun j => (hσ_spec j).symm
  let cPerm : Fin R.card → F := fun j => c₀ (σ j)
  have hpower_eq : ∀ k : Fin R.card, powerSumSeq cPerm v k.val = a k.val := by
    intro k
    have hk_lt : k.val < 2 * T := by omega
    rw [ha_agree k.val hk_lt]
    unfold powerSumSeq a₀
    simp only [cPerm, hσ_eq]
    exact Equiv.sum_comp σ (fun i : Fin t₀ => c₀ i * v₀ i ^ k.val)
  have hc_rec : solveVandermondeCoeffs v a = cPerm :=
    (bt88_vandermonde_coeff_unique hv_inj hpower_eq).2.2
  rw [hc_rec]
  have hterm : ∀ j : Fin R.card,
      MvPolynomial.monomial (decodeMonomial p (natPreimage F (v j))) (cPerm j) =
        MvPolynomial.monomial (e₀ (σ j)).val (P.coeff (e₀ (σ j)).val) := by
    intro j
    rw [hσ_eq j]
    simp only [v₀, monValCast, natPreimage_natCast, decodeMonomial_monVal hp, cPerm, c₀]
  calc
    (∑ j : Fin R.card,
        MvPolynomial.monomial (decodeMonomial p (natPreimage F (v j))) (cPerm j))
        = ∑ j : Fin R.card, MvPolynomial.monomial (e₀ (σ j)).val (P.coeff (e₀ (σ j)).val) := by
          refine Finset.sum_congr rfl fun j _ => hterm j
    _ = ∑ i : Fin t₀, MvPolynomial.monomial (e₀ i).val (P.coeff (e₀ i).val) :=
          Equiv.sum_comp σ (fun i : Fin t₀ => MvPolynomial.monomial (e₀ i).val (P.coeff (e₀ i).val))
    _ = ∑ x : P.support, MvPolynomial.monomial x.val (P.coeff x.val) :=
          Equiv.sum_comp e₀ (fun x : P.support => MvPolynomial.monomial x.val (P.coeff x.val))
    _ = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
          Finset.sum_attach P.support (fun m => MvPolynomial.monomial m (P.coeff m))
    _ = P := P.as_sum.symm

/-- **Flagship Ben-Or–Tiwari (1988) Deterministic Sparse Interpolation Theorem
(`bt88_deterministic_sparse_interpolation`):**
Over any characteristic-zero field `F`, from ONLY `2 * T` prime-power evaluations
`(a_0, …, a_{2T-1})` at `(p_0^k, …, p_{n-1}^k)`:
1. `bt88Interpolate p T (evalSeq p P (2 * T)) = P`;
2. `P` is uniquely determined among all `T`-sparse polynomials by `evalSeq p P (2 * T)`;
3. `recoverSparsity (extendSeq (evalSeq p P (2 * T))) T = sparsity P`. -/
theorem bt88_deterministic_sparse_interpolation {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) {T : ℕ} {P : MvPolynomial (Fin n) F}
    (hT : IsSparse P T) :
    bt88Interpolate p T (evalSeq p P (2 * T)) = P ∧
    (∀ Q : MvPolynomial (Fin n) F, IsSparse Q T →
      evalSeq p Q (2 * T) = evalSeq p P (2 * T) → Q = P) ∧
    recoverSparsity (extendSeq (evalSeq p P (2 * T))) T = sparsity P := by
  have hrec := bt88Interpolate_eq_self hp hT
  refine ⟨hrec, ?_, ?_⟩
  · intro Q hQT hseq
    rw [← bt88Interpolate_eq_self hp hQT, hseq, hrec]
  · obtain ⟨e₀, hc₀, hv₀, _, heval₀⟩ := bt88_eval_prime_powers_fin hp P
    have ha_agree : ∀ k < 2 * T,
        extendSeq (evalSeq p P (2 * T)) k =
          powerSumSeq (fun j => P.coeff (e₀ j).val) (fun j => monValCast F p (e₀ j).val) k := by
      intro k hk
      simp only [extendSeq_of_lt _ hk, evalSeq, powerSumSeq]
      exact heval₀ k
    rw [recoverSparsity_congr T ha_agree]
    exact bt88_recoverSparsity_eq hc₀ hv₀ T hT

/-- **Sharp `T`-Query Deterministic Sparse PIT Theorem (`bt88_deterministic_sparse_pit_T`):**
Over any characteristic-zero integral domain `F`, a `T`-sparse polynomial `P` is identically zero
if and only if it vanishes at the first `T` prime-power points `(p_0^k, …, p_{n-1}^k)`
(`0 ≤ k < T`) — completely independent of degree `d` and number of variables `n`. -/
theorem bt88_deterministic_sparse_pit_T {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) {T : ℕ} {P : MvPolynomial (Fin n) F}
    (hT : IsSparse P T) :
    P = 0 ↔ ∀ k < T, evalPrimePow p P k = 0 := by
  constructor
  · rintro rfl k _
    exact evalPrimePow_zero p k
  · intro hall
    obtain ⟨e₀, hc₀, hv₀, _, heval₀⟩ := bt88_eval_prime_powers_fin hp P
    have hvan : ∀ k : Fin (sparsity P),
        (∑ j : Fin (sparsity P), P.coeff (e₀ j).val * (monValCast F p (e₀ j).val) ^ k.val) = 0 := by
      intro k
      rw [← heval₀ k.val]
      exact hall k.val (lt_of_lt_of_le k.isLt hT)
    have hzero_vec : (fun j : Fin (sparsity P) => P.coeff (e₀ j).val) = 0 :=
      Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv₀ hvan
    have hsp0 : sparsity P = 0 := by
      by_contra hne
      have hpos : 0 < sparsity P := Nat.pos_of_ne_zero hne
      have h0 := congrFun hzero_vec ⟨0, hpos⟩
      exact hc₀ ⟨0, hpos⟩ h0
    exact sparsity_eq_zero_iff.mp hsp0

/-- **`2T`-Query Deterministic Sparse PIT Corollary (`bt88_deterministic_sparse_pit_2T`):**
Immediate `2T`-query corollary matching the interpolation sample budget `evalSeq p P (2 * T)`. -/
theorem bt88_deterministic_sparse_pit_2T {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) {T : ℕ} {P : MvPolynomial (Fin n) F}
    (hT : IsSparse P T) :
    P = 0 ↔ ∀ k < 2 * T, evalPrimePow p P k = 0 := by
  constructor
  · rintro rfl k _
    exact evalPrimePow_zero p k
  · intro hall
    exact (bt88_deterministic_sparse_pit_T hp hT).mpr (fun k hk => hall k (by omega))

/-- Computable `T`-query black-box PIT oracle tester using the prime-power evaluation points
`primePowPoint F p k` for `k = 0, …, T - 1`. -/
def bt88BlackBoxPIT {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (p : Fin n → ℕ) (T : ℕ) (oracle : (Fin n → F) → F) : Bool :=
  (List.range T).all fun k => decide (oracle (primePowPoint F p k) = 0)

/-- Exact decision equivalence for `bt88BlackBoxPIT`: queries only `T` points and returns `true`
if and only if `P = 0`. -/
theorem bt88_blackBoxPIT_iff {F : Type*} [CommRing F] [IsDomain F] [CharZero F] [DecidableEq F]
    {n : ℕ} {p : Fin n → ℕ} (hp : IsPrimeTuple p) {T : ℕ} {P : MvPolynomial (Fin n) F}
    (hT : IsSparse P T) :
    bt88BlackBoxPIT p T (fun a => MvPolynomial.eval a P) = true ↔ P = 0 := by
  unfold bt88BlackBoxPIT
  rw [List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  exact (bt88_deterministic_sparse_pit_T hp hT).symm

end DeterministicInterpolationAndPIT

/-! ## Section 3: Concrete 3-Variable, 3-Sparse Witness over `ℚ` -/

section ConcreteWitness

/-- Constant monomial `(0, 0, 0)` of the concrete witness polynomial `5 x² y - 3 y z³ + 7`. -/
def witnessM0 : Fin 3 →₀ ℕ := 0

/-- Monomial `(2, 1, 0)` (`x² y`) of the concrete witness polynomial `5 x² y - 3 y z³ + 7`. -/
noncomputable def witnessM1 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1

/-- Monomial `(0, 1, 3)` (`y z³`) of the concrete witness polynomial `5 x² y - 3 y z³ + 7`. -/
noncomputable def witnessM2 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 3

/-- Concrete 3-variable, 3-sparse rational polynomial `P(x, y, z) = 5 x² y - 3 y z³ + 7`. -/
noncomputable def witnessPoly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.monomial witnessM0 7 +
  MvPolynomial.monomial witnessM1 5 +
  MvPolynomial.monomial witnessM2 (-3)

/-- Algebraic formula verification: `witnessPoly = 5 X₀² X₁ - 3 X₁ X₂³ + 7`. -/
theorem witnessPoly_eq_formula :
    witnessPoly =
      5 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
      3 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 + 7 := by
  unfold witnessPoly witnessM0 witnessM1 witnessM2
  have h0 : MvPolynomial.monomial (0 : Fin 3 →₀ ℕ) (7 : ℚ) = (7 : MvPolynomial (Fin 3) ℚ) := by
    rw [← MvPolynomial.C_apply]
    exact map_ofNat MvPolynomial.C 7
  have h1 : MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1) (5 : ℚ) =
      5 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
    have h5 : (5 : MvPolynomial (Fin 3) ℚ) = MvPolynomial.C (5 : ℚ) :=
      (map_ofNat MvPolynomial.C 5).symm
    rw [h5, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial]
    simp [Finsupp.smul_single]
  have h2 : MvPolynomial.monomial (Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 3) (-3 : ℚ) =
      -(3 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3) := by
    have h3 : (3 : MvPolynomial (Fin 3) ℚ) = MvPolynomial.C (3 : ℚ) :=
      (map_ofNat MvPolynomial.C 3).symm
    rw [h3, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      ← map_neg (MvPolynomial.monomial _)]
    simp [Finsupp.smul_single]
  rw [h0, h1, h2]
  ring

/-- The three canonical primes `(bt88Primes 3 0, bt88Primes 3 1, bt88Primes 3 2)` equal `(2, 3, 5)`. -/
theorem witness_primes_eq :
    bt88Primes 3 0 = 2 ∧ bt88Primes 3 1 = 3 ∧ bt88Primes 3 2 = 5 := by
  exact ⟨bt88Prime_zero, bt88Prime_one, bt88Prime_two⟩

/-- Exact monomial values `(v_0, v_1, v_2) = (1, 12, 375)` under primes `(2, 3, 5)`. -/
theorem witness_monVals :
    monVal (bt88Primes 3) witnessM0 = 1 ∧
    monVal (bt88Primes 3) witnessM1 = 12 ∧
    monVal (bt88Primes 3) witnessM2 = 375 := by
  refine ⟨monVal_zero _, ?_, ?_⟩
  · unfold witnessM1
    rw [monVal_add, monVal_single, monVal_single]
    simp [bt88Primes]
  · unfold witnessM2
    rw [monVal_add, monVal_single, monVal_single]
    simp [bt88Primes]

/-- Exact computable prime-factorization decoding of `(1, 12, 375)` back to `(m_0, m_1, m_2)`. -/
theorem witness_decodeMonomials :
    decodeMonomial (bt88Primes 3) 1 = witnessM0 ∧
    decodeMonomial (bt88Primes 3) 12 = witnessM1 ∧
    decodeMonomial (bt88Primes 3) 375 = witnessM2 := by
  have ⟨h0, h1, h2⟩ := witness_monVals
  have hp := bt88Primes_isPrimeTuple 3
  exact ⟨h0 ▸ decodeMonomial_monVal hp witnessM0,
    h1 ▸ decodeMonomial_monVal hp witnessM1,
    h2 ▸ decodeMonomial_monVal hp witnessM2⟩

/-- Pairwise distinctness of the three witness monomials `m_0, m_1, m_2`. -/
theorem witness_monomials_ne :
    witnessM0 ≠ witnessM1 ∧ witnessM0 ≠ witnessM2 ∧ witnessM1 ≠ witnessM2 := by
  have hp := bt88Primes_isPrimeTuple 3
  have ⟨h0, h1, h2⟩ := witness_monVals
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hm := congrArg (monVal (bt88Primes 3)) h <;> omega

/-- Exact closed-form evaluation of `witnessPoly` at the `k`-th prime-power point `(2^k, 3^k, 5^k)`. -/
theorem witnessPoly_evalPrimePow (k : ℕ) :
    evalPrimePow (bt88Primes 3) witnessPoly k =
      (7 : ℚ) * (1 : ℚ) ^ k + 5 * (12 : ℚ) ^ k + (-3) * (375 : ℚ) ^ k := by
  unfold witnessPoly
  rw [evalPrimePow_add, evalPrimePow_add,
    evalPrimePow_monomial, evalPrimePow_monomial, evalPrimePow_monomial]
  have ⟨h0, h1, h2⟩ := witness_monVals
  rw [h0, h1, h2]
  norm_num

/-- Power-sum representation of `witnessPoly` with `c = ![7, 5, -3]` and `v = ![1, 12, 375]`. -/
theorem witnessPoly_eval_eq_powerSum (k : ℕ) :
    evalPrimePow (bt88Primes 3) witnessPoly k =
      powerSumSeq (![(7 : ℚ), 5, -3]) (![(1 : ℚ), 12, 375]) k := by
  rw [witnessPoly_evalPrimePow]
  simp [powerSumSeq, Fin.sum_univ_three]

/-- Exact sparsity of `witnessPoly`: `sparsity witnessPoly = 3` (hence `IsSparse witnessPoly 3`). -/
theorem witnessPoly_sparsity :
    sparsity witnessPoly = 3 ∧ IsSparse witnessPoly 3 := by
  have ⟨h01, h02, h12⟩ := witness_monomials_ne
  have hsupp : witnessPoly.support = ({witnessM0, witnessM1, witnessM2} : Finset (Fin 3 →₀ ℕ)) := by
    ext m
    simp only [MvPolynomial.mem_support_iff, witnessPoly, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    by_cases hm0 : m = witnessM0
    · subst hm0
      simp [h01.symm, h02.symm]
    · by_cases hm1 : m = witnessM1
      · subst hm1
        simp [h01, h12.symm]
      · by_cases hm2 : m = witnessM2
        · subst hm2
          simp [h02, h12]
        · have hn0 : witnessM0 ≠ m := Ne.symm hm0
          have hn1 : witnessM1 ≠ m := Ne.symm hm1
          have hn2 : witnessM2 ≠ m := Ne.symm hm2
          simp [hm0, hm1, hm2, hn0, hn1, hn2]
  have hcard : sparsity witnessPoly = 3 := by
    unfold sparsity
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  exact ⟨hcard, le_of_eq hcard⟩

/-- **Concrete End-to-End Ben-Or–Tiwari Witness (`bt88_concrete_witness_end_to_end`):**
For `P(x, y, z) = 5 x² y - 3 y z³ + 7` over `ℚ` with canonical primes `(2, 3, 5)`:
1. The exact `3 × 3` Hankel determinant is `-234169928782020 ≠ 0`;
2. `recoverSparsity` returns `3`;
3. Prony's recovered locator polynomial is identically `(Z - 1)(Z - 12)(Z - 375)`;
4. The Vandermonde solver recovers exact coefficients `![7, 5, -3]`;
5. `bt88Interpolate (bt88Primes 3) 3 (evalSeq (bt88Primes 3) witnessPoly 6) = witnessPoly`. -/
theorem bt88_concrete_witness_end_to_end :
    let a := evalPrimePow (bt88Primes 3) witnessPoly
    (hankelMat a 3).det = -234169928782020 ∧
    (hankelMat a 3).det ≠ 0 ∧
    recoverSparsity a 3 = 3 ∧
    recoveredLocatorPoly a 3 =
      (Polynomial.X - Polynomial.C (1 : ℚ)) *
      (Polynomial.X - Polynomial.C (12 : ℚ)) *
      (Polynomial.X - Polynomial.C (375 : ℚ)) ∧
    solveVandermondeCoeffs (![(1 : ℚ), 12, 375]) a = ![(7 : ℚ), 5, -3] ∧
    bt88Interpolate (bt88Primes 3) 3 (evalSeq (bt88Primes 3) witnessPoly 6) = witnessPoly := by
  let c : Fin 3 → ℚ := ![7, 5, -3]
  let v : Fin 3 → ℚ := ![1, 12, 375]
  have ha_eq : evalPrimePow (bt88Primes 3) witnessPoly = powerSumSeq c v :=
    funext witnessPoly_eval_eq_powerSum
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := by
    intro j
    fin_cases j <;> norm_num [c]
  have hv_inj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢
  have hdet : (hankelMat (evalPrimePow (bt88Primes 3) witnessPoly) 3).det = -234169928782020 := by
    rw [ha_eq, bt88_hankel_det_explicit]
    have hI0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
    have hI1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
    have hI2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
    rw [Fin.prod_univ_three, Fin.prod_univ_three, hI0, hI1, hI2]
    norm_num [c, v]
  refine ⟨hdet, by rw [hdet]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [ha_eq]
    exact bt88_recoverSparsity_eq hc_ne hv_inj 3 (le_refl 3)
  · rw [ha_eq, bt88_recoveredLocatorPoly_eq hc_ne hv_inj]
    unfold locatorPoly
    rw [Fin.prod_univ_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [ha_eq]
    exact (bt88_vandermonde_coeff_unique hv_inj (fun _ => rfl)).2.2
  · exact bt88Interpolate_eq_self (bt88Primes_isPrimeTuple 3) witnessPoly_sparsity.2

end ConcreteWitness

/-! ## Section 4: Query-Count & Characteristic-Zero Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Helper univariate embedding `p(X_0)` of `∏_{r < m} (Z - q^r)` into `MvPolynomial (Fin n) F`. -/
noncomputable def primePowAnnihilator {F : Type*} [CommRing F] {n : ℕ}
    (hn : 0 < n) (q : ℕ) (m : ℕ) : MvPolynomial (Fin n) F :=
  ∏ r ∈ Finset.range m, (MvPolynomial.X ⟨0, hn⟩ - MvPolynomial.C ((q : F) ^ r))

/-- Evaluating `primePowAnnihilator` at `(p_0^k, …, p_{n-1}^k)` yields `∏_{r < m} (p_0^k - p_0^r)`. -/
theorem evalPrimePow_primePowAnnihilator {F : Type*} [CommRing F] {n : ℕ}
    (hn : 0 < n) (p : Fin n → ℕ) (m k : ℕ) :
    evalPrimePow p (primePowAnnihilator hn (p ⟨0, hn⟩) m) k =
      ∏ r ∈ Finset.range m, ((p ⟨0, hn⟩ : F) ^ k - (p ⟨0, hn⟩ : F) ^ r) := by
  unfold evalPrimePow primePowAnnihilator primePowPoint
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp

/-- `primePowAnnihilator hn (p 0) m` vanishes at every prime-power index `k < m`. -/
theorem evalPrimePow_primePowAnnihilator_eq_zero {F : Type*} [CommRing F] {n : ℕ}
    (hn : 0 < n) (p : Fin n → ℕ) {m k : ℕ} (hk : k < m) :
    evalPrimePow p (primePowAnnihilator (F := F) hn (p ⟨0, hn⟩) m) k = 0 := by
  rw [evalPrimePow_primePowAnnihilator]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) (sub_self _)

/-- Over a characteristic-zero integral domain, `primePowAnnihilator hn (p 0) m` is nonzero at
`k = m` whenever `2 ≤ p 0`, hence is a nonzero polynomial. -/
theorem primePowAnnihilator_ne_zero {F : Type*} [CommRing F] [IsDomain F] [CharZero F] {n : ℕ}
    (hn : 0 < n) {p : Fin n → ℕ} (hp2 : 2 ≤ p ⟨0, hn⟩) (m : ℕ) :
    (primePowAnnihilator hn (p ⟨0, hn⟩) m : MvPolynomial (Fin n) F) ≠ 0 := by
  intro h0
  have hev := evalPrimePow_primePowAnnihilator (F := F) hn p m m
  rw [h0, evalPrimePow_zero] at hev
  have hprod_ne :
      (∏ r ∈ Finset.range m, ((p ⟨0, hn⟩ : F) ^ m - (p ⟨0, hn⟩ : F) ^ r)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    apply sub_ne_zero.mpr
    intro heq
    have hnat : (p ⟨0, hn⟩) ^ m = (p ⟨0, hn⟩) ^ r := by
      apply Nat.cast_injective (R := F)
      simpa [Nat.cast_pow] using heq
    have hlt : (p ⟨0, hn⟩) ^ r < (p ⟨0, hn⟩) ^ m :=
      Nat.pow_lt_pow_right (lt_of_lt_of_le (by norm_num) hp2) hr
    omega
  exact hprod_ne hev.symm

/-- Support bound: `primePowAnnihilator hn q m` is supported inside
`{Finsupp.single ⟨0, hn⟩ j | j ≤ m}` (at most `m + 1` monomials). -/
theorem primePowAnnihilator_support_subset {F : Type*} [CommRing F] {n : ℕ}
    (hn : 0 < n) (q : ℕ) :
    ∀ m : ℕ, (primePowAnnihilator (F := F) hn q m).support ⊆
      (Finset.range (m + 1)).image (Finsupp.single ⟨0, hn⟩)
  | 0 => by
      classical
      intro s hs
      have h1 : (primePowAnnihilator (F := F) hn q 0) = MvPolynomial.monomial 0 1 := by
        simp [primePowAnnihilator, MvPolynomial.monomial_zero']
      rw [h1] at hs
      have hs0 : s = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
      subst hs0
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_one), Finsupp.single_zero _⟩
  | m + 1 => by
      classical
      intro s hs
      have hrec : primePowAnnihilator (F := F) hn q (m + 1) =
          primePowAnnihilator hn q m * MvPolynomial.X ⟨0, hn⟩ +
          primePowAnnihilator hn q m * (-MvPolynomial.C ((q : F) ^ m)) := by
        unfold primePowAnnihilator
        rw [Finset.prod_range_succ]
        ring
      rw [hrec] at hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs1) with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp (primePowAnnihilator_support_subset hn q m ha) with ⟨j, hj, rfl⟩
        have hb0 : b = Finsupp.single ⟨0, hn⟩ 1 := by
          have hX : (MvPolynomial.X (⟨0, hn⟩ : Fin n) : MvPolynomial (Fin n) F).support ⊆
              {Finsupp.single ⟨0, hn⟩ 1} := MvPolynomial.support_monomial_subset
          exact Finset.mem_singleton.mp (hX hb)
        subst hb0
        rw [← Finsupp.single_add]
        exact Finset.mem_image.mpr ⟨j + 1,
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), rfl⟩
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs2) with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp (primePowAnnihilator_support_subset hn q m ha) with ⟨j, hj, rfl⟩
        have hb0 : b = 0 := by
          have hC : (-MvPolynomial.C ((q : F) ^ m) : MvPolynomial (Fin n) F) =
              MvPolynomial.monomial 0 (-((q : F) ^ m)) := by
            rw [← MvPolynomial.C_apply, map_neg]
          rw [hC] at hb
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
        subst hb0
        rw [add_zero]
        exact Finset.mem_image.mpr ⟨j,
          Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), rfl⟩

/-- **PIT Query-Count Sharpness (`bt88_pit_query_count_sharp`):**
For EVERY `n ≥ 1`, EVERY `T ≥ 1`, and ANY prime tuple `p : Fin n → ℕ`, `T - 1` prime-power
evaluations strictly do NOT suffice even for zero-testing: there exists an explicit nonzero
`T`-sparse polynomial vanishing on `k = 0, …, T - 2`. -/
theorem bt88_pit_query_count_sharp {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {p : Fin n → ℕ} (hp : IsPrimeTuple p) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ IsSparse P T ∧ ∀ k < T - 1, evalPrimePow p P k = 0 := by
  refine ⟨primePowAnnihilator (F := F) hn (p ⟨0, hn⟩) (T - 1), ?_, ?_, ?_⟩
  · exact primePowAnnihilator_ne_zero (F := F) hn (hp.two_le ⟨0, hn⟩) (T - 1)
  · apply isSparse_of_support_subset (primePowAnnihilator_support_subset hn (p ⟨0, hn⟩) (T - 1))
    calc
      ((Finset.range (T - 1 + 1)).image (Finsupp.single (⟨0, hn⟩ : Fin n))).card
          ≤ (Finset.range (T - 1 + 1)).card := Finset.card_image_le
      _ = T - 1 + 1 := Finset.card_range _
      _ = T := by omega
  · intro k hk
    exact evalPrimePow_primePowAnnihilator_eq_zero (F := F) hn p hk

/-- **Interpolation Query-Count Sharpness (`bt88_interp_query_count_sharp`):**
For EVERY `n ≥ 1`, EVERY `T ≥ 1`, and ANY prime tuple `p : Fin n → ℕ`, `2 * T - 1` prime-power
evaluations strictly do NOT uniquely determine a `T`-sparse polynomial: there exist distinct
`T`-sparse polynomials `P₁ ≠ P₂` agreeing at every `k < 2 * T - 1`. -/
theorem bt88_interp_query_count_sharp {F : Type*} [CommRing F] [IsDomain F] [CharZero F]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {p : Fin n → ℕ} (hp : IsPrimeTuple p) :
    ∃ P₁ P₂ : MvPolynomial (Fin n) F,
      P₁ ≠ P₂ ∧ IsSparse P₁ T ∧ IsSparse P₂ T ∧
      ∀ k < 2 * T - 1, evalPrimePow p P₁ k = evalPrimePow p P₂ k := by
  classical
  let Q : MvPolynomial (Fin n) F := primePowAnnihilator hn (p ⟨0, hn⟩) (2 * T - 1)
  let S₁ : Finset (Fin n →₀ ℕ) := (Finset.range T).image (Finsupp.single ⟨0, hn⟩)
  let S₂ : Finset (Fin n →₀ ℕ) := (Finset.Ico T (2 * T)).image (Finsupp.single ⟨0, hn⟩)
  let P₁ : MvPolynomial (Fin n) F := ∑ m ∈ S₁, MvPolynomial.monomial m (Q.coeff m)
  let P₂ : MvPolynomial (Fin n) F := - ∑ m ∈ S₂, MvPolynomial.monomial m (Q.coeff m)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, heq⟩
    have hj_eq : j₁ = j₂ := by
      have := congrFun (congrArg DFunLike.coe heq) ⟨0, hn⟩
      simpa using this.symm
    rw [Finset.mem_range] at hj₁
    rw [Finset.mem_Ico] at hj₂
    omega
  have hunion : S₁ ∪ S₂ = (Finset.range (2 * T - 1 + 1)).image (Finsupp.single ⟨0, hn⟩) := by
    rw [← Finset.image_union]
    congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hQ_sub : Q.support ⊆ S₁ ∪ S₂ := by
    rw [hunion]
    exact primePowAnnihilator_support_subset hn (p ⟨0, hn⟩) (2 * T - 1)
  have hdiff : P₁ - P₂ = Q := by
    unfold P₁ P₂
    rw [sub_neg_eq_add, ← Finset.sum_union hdisj]
    have hsum :
        (∑ m ∈ S₁ ∪ S₂, MvPolynomial.monomial m (Q.coeff m)) =
          ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m) := by
      symm
      refine Finset.sum_subset hQ_sub fun m _ hm => ?_
      have hc0 : Q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [hc0]
    rw [hsum, ← Q.as_sum]
  have hP1_supp : P₁.support ⊆ S₁ := by
    intro m hm
    by_contra hnot
    have hc : P₁.coeff m = 0 := by
      unfold P₁
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxm : x ≠ m := fun heq => hnot (heq ▸ hx)
      simp only [MvPolynomial.coeff_monomial, hxm, ↓reduceIte]
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hP2_supp : P₂.support ⊆ S₂ := by
    intro m hm
    by_contra hnot
    have hc : P₂.coeff m = 0 := by
      unfold P₂
      rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxm : x ≠ m := fun heq => hnot (heq ▸ hx)
      simp only [MvPolynomial.coeff_monomial, hxm, ↓reduceIte]
    exact MvPolynomial.mem_support_iff.mp hm hc
  refine ⟨P₁, P₂, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hQ0 : Q = 0 := by
      rw [← hdiff, heq, sub_self]
    exact primePowAnnihilator_ne_zero (F := F) hn (hp.two_le ⟨0, hn⟩) (2 * T - 1) hQ0
  · apply isSparse_of_support_subset hP1_supp
    exact le_trans Finset.card_image_le (by simp)
  · apply isSparse_of_support_subset hP2_supp
    exact le_trans Finset.card_image_le (by simp; omega)
  · intro k hk
    apply sub_eq_zero.mp
    rw [← evalPrimePow_sub, hdiff]
    exact evalPrimePow_primePowAnnihilator_eq_zero (F := F) hn p hk

/-- General finite-characteristic monomial-collision lemma: whenever two distinct monomials
`m₁ ≠ m₂` collide modulo `q` (`(monVal p m₁ : ZMod q) = (monVal p m₂ : ZMod q)`), the `2`-sparse
difference `X^{m₁} - X^{m₂}` is nonzero (for `2 ≤ q`) yet vanishes at ALL prime-power points `k`. -/
theorem bt88_zmod_collision_implies_pit_failure {n q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (p : Fin n → ℕ) {m₁ m₂ : Fin n →₀ ℕ} (hne : m₁ ≠ m₂)
    (hcoll : monValCast (ZMod q) p m₁ = monValCast (ZMod q) p m₂) :
    let P : MvPolynomial (Fin n) (ZMod q) :=
      MvPolynomial.monomial m₁ 1 - MvPolynomial.monomial m₂ 1
    P ≠ 0 ∧ IsSparse P 2 ∧ ∀ k : ℕ, evalPrimePow p P k = 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  intro P
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun R : MvPolynomial (Fin n) (ZMod q) => R.coeff m₁) h0
    simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ↓reduceIte,
      hne.symm, sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  · exact isSparse_sub (isSparse_monomial m₁ 1) (isSparse_monomial m₂ 1)
  · intro k
    unfold P
    rw [evalPrimePow_sub, evalPrimePow_monomial, evalPrimePow_monomial]
    simp only [one_mul]
    exact sub_eq_zero.mpr (congrArg (· ^ k) hcoll)

/-- **Characteristic-Zero Necessity Theorem (`bt88_char_pos_pit_failure`):**
Over EVERY prime field `ZMod q` (`[Fact q.Prime]`), for EVERY `n ≥ 1` and ANY prime tuple `p`,
Fermat's Little Theorem (`a^q = a` in `ZMod q`) produces distinct monomials `X_0^q` and `X_0`
with colliding `monValCast (ZMod q) p` values, yielding a nonzero `2`-sparse polynomial vanishing
at ALL prime-power evaluation points `k : ℕ`! -/
theorem bt88_char_pos_pit_failure {n q : ℕ} [Fact q.Prime] (hn : 0 < n) (p : Fin n → ℕ) :
    ∃ (m₁ m₂ : Fin n →₀ ℕ),
      m₁ ≠ m₂ ∧
      monValCast (ZMod q) p m₁ = monValCast (ZMod q) p m₂ ∧
      let P : MvPolynomial (Fin n) (ZMod q) :=
        MvPolynomial.monomial m₁ 1 - MvPolynomial.monomial m₂ 1
      P ≠ 0 ∧ IsSparse P 2 ∧ ∀ k : ℕ, evalPrimePow p P k = 0 := by
  have hqp : q.Prime := Fact.out
  let m₁ : Fin n →₀ ℕ := Finsupp.single ⟨0, hn⟩ q
  let m₂ : Fin n →₀ ℕ := Finsupp.single ⟨0, hn⟩ 1
  have hne : m₁ ≠ m₂ := by
    intro h
    have hval := congrFun (congrArg DFunLike.coe h) ⟨0, hn⟩
    simp only [m₁, m₂, Finsupp.single_eq_same] at hval
    have := hqp.two_le
    omega
  have hcoll : monValCast (ZMod q) p m₁ = monValCast (ZMod q) p m₂ := by
    unfold monValCast m₁ m₂
    rw [monVal_single, monVal_single, Nat.cast_pow, Nat.cast_pow, pow_one]
    exact ZMod.pow_card (p ⟨0, hn⟩ : ZMod q)
  exact ⟨m₁, m₂, hne, hcoll, bt88_zmod_collision_implies_pit_failure hqp.two_le p hne hcoll⟩

/-- Explicit cross-variable `ZMod 7` collision witness with canonical primes `(2, 3)`:
`X_0^4` (`monVal = 16`) and `X_1^2` (`monVal = 9`) satisfy `16 ≡ 9 (mod 7)`, so the `2`-sparse
polynomial `X_0^4 - X_1^2` is nonzero over `ZMod 7` yet vanishes at `(2^k, 3^k)` for ALL `k : ℕ`. -/
theorem bt88_zmod7_concrete_collision :
    let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 4
    let m₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2
    let P : MvPolynomial (Fin 2) (ZMod 7) :=
      MvPolynomial.monomial m₁ 1 - MvPolynomial.monomial m₂ 1
    m₁ ≠ m₂ ∧
    monVal (bt88Primes 2) m₁ = 16 ∧
    monVal (bt88Primes 2) m₂ = 9 ∧
    monValCast (ZMod 7) (bt88Primes 2) m₁ = monValCast (ZMod 7) (bt88Primes 2) m₂ ∧
    P ≠ 0 ∧ IsSparse P 2 ∧ ∀ k : ℕ, evalPrimePow (bt88Primes 2) P k = 0 := by
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 4
  let m₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hne : m₁ ≠ m₂ := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp [m₁, m₂] at h0
  have hv1 : monVal (bt88Primes 2) m₁ = 16 := by
    simp [m₁, monVal_single, bt88Primes]
  have hv2 : monVal (bt88Primes 2) m₂ = 9 := by
    simp [m₂, monVal_single, bt88Primes]
  have hcoll : monValCast (ZMod 7) (bt88Primes 2) m₁ = monValCast (ZMod 7) (bt88Primes 2) m₂ := by
    unfold monValCast
    rw [hv1, hv2]
    decide
  have hfail := bt88_zmod_collision_implies_pit_failure (q := 7) (by norm_num) (bt88Primes 2) hne hcoll
  exact ⟨hne, hv1, hv2, hcoll, hfail⟩

end SharpnessCounterexamples

end PNP.BT88SparsePolyInterpolationTheorem
