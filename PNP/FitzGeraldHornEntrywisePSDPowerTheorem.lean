/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# FitzGerald–Horn Entrywise PSD Power Threshold (`[W51-A7]`, Module 3)

This module formalizes the complete sharp threshold for entrywise (Hadamard) real powers preserving
positive semidefiniteness on `n × n` entrywise-nonnegative matrices:

1. **Schur Product Theorem & Integer Powers (`Schur '11`, `doi:10.1515/crll.1911.140.1`)**:
   explicit deduction of `A ⊙ B` preserving `Matrix.PosSemidef`, every natural-number Hadamard
   power `A^{\circ k}` (`k ∈ ℕ`) preserving `PosSemidef`, and the entrywise exponential
   `exp^{\circ}(A)` preserving `PosSemidef` via closedness of the PSD cone.
2. **FitzGerald–Horn Sufficiency (`FitzGerald–Horn '77`, `doi:10.1016/0022-247X(77)90167-6`,
   Theorem 2.2)**: for every dimension `n ≥ 1`, every entrywise-nonnegative PSD matrix
   `A : Matrix (Fin n) (Fin n) ℝ`, and every real exponent `α ≥ max(0, n - 2)`, the entrywise
   power `A^{\circ α}` is positive semidefinite. Proved in full generality by induction on `n`
   using the rank-1 Schur-complement decomposition `A = u uᵀ + B`, the Fundamental Theorem of
   Calculus identity `A_{ij}^α - (u_i u_j)^α = α ∫_0^1 (t A_{ij} + (1 - t) u_i u_j)^{α - 1} B_{ij} dt`,
   and Schur's product theorem.
3. **Horn Necessary Derivative Condition (`Horn '69`, `doi:10.1090/S0002-9947-1969-0264736-5`,
   Theorem 1.2) & FitzGerald–Horn Sharp Necessity (`FitzGerald–Horn '77`, Theorem 2.2)**:
   via binomial finite-difference moment annihilation `∑_{i=0}^k (-1)^{k-i} C(k, i) i^r = 0`
   (`r < k`) and `= k!` (`r = k`) applied to the entrywise-positive rank-2 PSD family
   `A(t)_{ij} = 1 + t i j`, we prove that any `k`-th order Taylor coefficient `c_k` of a
   PSD-preserving entrywise function at `1` must satisfy `c_k ≥ 0` (`k < n`). For `f(x) = x^α`
   with non-integer `0 < α < n - 2`, taking `k = ⌊α⌋ + 2 ≤ n - 1` yields a strictly negative
   falling-factorial Taylor coefficient `c_k < 0`, proving `¬ (A(t)^{\circ α}).PosSemidef` for all
   sufficiently small `t > 0`, together with the concrete `3 × 3` witness `A = [[1,1,1],[1,2,3],[1,3,5]]`.
4. **Complete FitzGerald–Horn Characterization & Schoenberg Dimension-Free Corollary
   (`Schoenberg '42`, `doi:10.1215/S0012-7094-42-00908-6`)**:
   - Fixed dimension `n`: `PreservesPSD n α ↔ (∃ m : ℕ, α = m) ∨ (n : ℝ) - 2 ≤ α` (for `α ≥ 0`);
   - All dimensions: `(∀ n : ℕ, PreservesPSD n α) ↔ ∃ m : ℕ, α = m` (for `α ≥ 0`).
-/

set_option autoImplicit false

namespace PNP.FitzGeraldHornEntrywisePSDPowerTheorem

open scoped BigOperators Matrix MatrixOrder
open Filter Topology

/-! ## Section 1: Entrywise Powers, Schur Product Theorem, and Entrywise Exponential -/

section EntrywiseBasics

/-- Entrywise nonnegativity predicate `∀ i j, 0 ≤ A i j`. -/
def EntrywiseNonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 ≤ A i j

/-- Entrywise strict positivity predicate `∀ i j, 0 < A i j`. -/
def EntrywisePos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, 0 < A i j

/-- Entrywise (Hadamard) real power `(A^{\circ α})_{ij} = (A_{ij})^α`. -/
noncomputable def hadamardPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j) ^ α

/-- Entrywise (Hadamard) natural-number power `(A^{\circ k})_{ij} = (A_{ij})^k`. -/
def hadamardNatPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j) ^ k

/-- Entrywise exponential `(exp^{\circ} A)_{ij} = exp(A_{ij})`. -/
noncomputable def hadamardExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (A i j)

/-- A real exponent `α` preserves positive semidefiniteness in dimension `n` if `A^{\circ α}` is
PSD for every `n × n` entrywise-nonnegative PSD matrix `A`. -/
def PreservesPSD (n : ℕ) (α : ℝ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosSemidef → EntrywiseNonneg A → (hadamardPow A α).PosSemidef

/-- A real symmetric rank-1 outer product `u uᵀ` is positive semidefinite. -/
theorem posSemidef_outer_self {n : ℕ} (u : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => u i * u j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  · have hquad : star x ⬝ᵥ ((Matrix.of fun i j : Fin n => u i * u j) *ᵥ x) =
        (∑ i : Fin n, x i * u i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, sq,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hquad]
    exact sq_nonneg _

/-- **Schur Product Theorem (`Schur '11`, `doi:10.1515/crll.1911.140.1`):**
The entrywise (Hadamard) product `A ⊙ B` of two positive semidefinite matrices is PSD. -/
theorem schur_product_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef :=
  hA.hadamard hB

/-- Every natural-number Hadamard power `A^{\circ k}` of a PSD matrix is PSD (`Schur '11`). -/
theorem hadamardNatPow_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (k : ℕ) : (hadamardNatPow A k).PosSemidef := by
  induction k with
  | zero =>
    have h1 : hadamardNatPow A 0 = Matrix.of fun (_ _ : Fin n) => (1 : ℝ) * 1 := by
      ext i j; simp [hadamardNatPow]
    rw [h1]
    exact posSemidef_outer_self (fun _ => 1)
  | succ m ih =>
    have hmul : hadamardNatPow A (m + 1) = hadamardNatPow A m ⊙ A := by
      ext i j; simp [hadamardNatPow, Matrix.hadamard_apply, pow_succ]
    rw [hmul]
    exact schur_product_posSemidef ih hA

/-- Every nonnegative integer real power `(k : ℝ)` preserves PSD on all matrices. -/
theorem hadamardPow_nat_posSemidef {n : ℕ} (k : ℕ) : PreservesPSD n (k : ℝ) := by
  intro A hA _
  have heq : hadamardPow A (k : ℝ) = hadamardNatPow A k := by
    ext i j; simp [hadamardPow, hadamardNatPow, Real.rpow_natCast]
  rw [heq]
  exact hadamardNatPow_posSemidef hA k

/-- **Entrywise Exponential Preserves PSD (Deduction via Schur '11 & Closedness):**
For every real PSD matrix `A`, the entrywise exponential `fun i j => Real.exp (A i j)` is PSD. -/
theorem hadamardExp_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (hadamardExp A).PosSemidef := by
  let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N =>
    ∑ k ∈ Finset.range N, ((Nat.factorial k : ℝ)⁻¹) • hadamardNatPow A k
  have hS_psd : ∀ N : ℕ, (S N).PosSemidef := by
    intro N
    induction N with
    | zero => simpa [S] using Matrix.PosSemidef.zero
    | succ m ih =>
      have hsucc : S (m + 1) = S m + ((Nat.factorial m : ℝ)⁻¹) • hadamardNatPow A m := by
        simp [S, Finset.sum_range_succ]
      rw [hsucc]
      exact ih.add ((hadamardNatPow_posSemidef hA m).smul (by positivity))
  have hlim : Tendsto S atTop (nhds (hadamardExp A)) := by
    change Tendsto (fun N i j => S N i j) atTop (nhds (fun i j => hadamardExp A i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hexp : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (A i j) ^ k / (Nat.factorial k : ℝ))
        atTop (nhds (Real.exp (A i j))) := by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
      have h2 : NormedSpace.exp (A i j) = Real.exp (A i j) := by
        simpa using (congr_fun Real.exp_eq_exp_ℝ (A i j)).symm
      rw [h2] at h1
      exact h1
    have hterm : ∀ N : ℕ, S N i j =
        ∑ k ∈ Finset.range N, (A i j) ^ k / (Nat.factorial k : ℝ) := by
      intro N
      simp only [S, Matrix.sum_apply, Matrix.smul_apply, hadamardNatPow, smul_eq_mul,
        div_eq_inv_mul]
    simpa [hterm, hadamardExp] using hexp
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hlim (Eventually.of_forall hS_psd)

end EntrywiseBasics

/-! ## Section 2: FitzGerald–Horn (1977) Sufficiency Theorem (`α ≥ n - 2`) -/

section FitzGeraldHornSufficiency

/-- If a real PSD matrix has a zero diagonal entry `A k k = 0`, then row `k` and column `k` are
identically zero. -/
theorem posSemidef_row_col_zero_of_diag_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {k : Fin n} (hkk : A k k = 0) :
    ∀ i : Fin n, A i k = 0 ∧ A k i = 0 := by
  have hsym : ∀ i j : Fin n, A j i = A i j := fun i j => by
    have h := congr_fun (congr_fun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  intro i
  have hki : A k i = A i k := hsym i k
  suffices hik : A i k = 0 by exact ⟨hik, by rw [hki, hik]⟩
  by_contra hne
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  -- Test `x = t • e_k + e_i`: quadratic form is `A i i + 2 t A i k ≥ 0` for all `t : ℝ`.
  let t : ℝ := -(A i i + 1) / (2 * A i k)
  let x : Fin n → ℝ := fun j => (if j = k then t else 0) + (if j = i then 1 else 0)
  have hx : 0 ≤ star x ⬝ᵥ (A *ᵥ x) := hquad x
  have hcalc : star x ⬝ᵥ (A *ᵥ x) =
      t ^ 2 * A k k + 2 * t * A i k + A i i := by
    simp only [dotProduct, Matrix.mulVec, x, star_trivial, add_mul, mul_add,
      Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hki]
    ring
  rw [hcalc, hkk] at hx
  have ht2 : 2 * t * A i k = -(A i i + 1) := by
    dsimp only [t]
    field_simp [hne]
  linarith

/-- **Rank-1 Schur-Complement Decomposition on the Last Coordinate:**
For an `(n + 1) × (n + 1)` PSD matrix `A` with `A (Fin.last n) (Fin.last n) > 0`, letting
`u i := A i (Fin.last n) / √(A (Fin.last n) (Fin.last n))` and `U i j := u i * u j`,
the Schur complement `B := A - U` is PSD and vanishes identically on row and column `Fin.last n`. -/
theorem posSemidef_rank1_schur_last {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.PosSemidef) (hpos : 0 < A (Fin.last n) (Fin.last n)) :
    let s := Real.sqrt (A (Fin.last n) (Fin.last n))
    let u : Fin (n + 1) → ℝ := fun i => A i (Fin.last n) / s
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => u i * u j
    U.PosSemidef ∧ (A - U).PosSemidef ∧
    (∀ i : Fin (n + 1), (A - U) i (Fin.last n) = 0 ∧ (A - U) (Fin.last n) i = 0) := by
  intro s u U
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s * s = A (Fin.last n) (Fin.last n) := Real.mul_self_sqrt hpos.le
  have hsym : ∀ i j : Fin (n + 1), A j i = A i j := fun i j => by
    have h := congr_fun (congr_fun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hU_psd : U.PosSemidef := posSemidef_outer_self u
  have hU_last : ∀ i : Fin (n + 1), U i (Fin.last n) = A i (Fin.last n) := by
    intro i
    dsimp only [U, u, Matrix.of_apply]
    field_simp [hs_pos.ne']
    rw [sq, hs_sq]
  have hB_last : ∀ i : Fin (n + 1),
      (A - U) i (Fin.last n) = 0 ∧ (A - U) (Fin.last n) i = 0 := by
    intro i
    constructor
    · simp [hU_last i]
    · have h1 : U (Fin.last n) i = U i (Fin.last n) := by
        dsimp only [U, Matrix.of_apply]; ring
      simp [h1, hU_last i, hsym i (Fin.last n)]
  have hB_psd : (A - U).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian.sub hU_psd.isHermitian, fun x => ?_⟩
    -- Set `c = (∑ i, x i * u i) / s` and `y = x - c • e_{last}`. Then `yᵀ A y = xᵀ (A - U) x`!
    let c : ℝ := (∑ i : Fin (n + 1), x i * u i) / s
    let y : Fin (n + 1) → ℝ := fun i => x i - if i = Fin.last n then c else 0
    have hyA : 0 ≤ star y ⬝ᵥ (A *ᵥ y) := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 y
    have heq : star y ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ ((A - U) *ᵥ x) := by
      have h1 : star y ⬝ᵥ (A *ᵥ y) =
          star x ⬝ᵥ (A *ᵥ x) - 2 * c * (∑ i : Fin (n + 1), x i * A i (Fin.last n)) +
          c ^ 2 * A (Fin.last n) (Fin.last n) := by
        simp only [dotProduct, Matrix.mulVec, y, star_trivial, sub_mul, mul_sub,
          Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hcross : ∑ i : Fin (n + 1), A (Fin.last n) i * x i =
            ∑ i : Fin (n + 1), x i * A i (Fin.last n) :=
          Finset.sum_congr rfl fun i _ => by rw [hsym i (Fin.last n)]; ring
        have hcross2 : ∑ i : Fin (n + 1), x i * (A i (Fin.last n) * c) =
            c * ∑ i : Fin (n + 1), x i * A i (Fin.last n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hcross, hcross2]
        ring
      have h2 : ∑ i : Fin (n + 1), x i * A i (Fin.last n) =
          s * ∑ i : Fin (n + 1), x i * u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [u]; field_simp [hs_pos.ne']
      have h3 : star x ⬝ᵥ (U *ᵥ x) = (∑ i : Fin (n + 1), x i * u i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, U, Matrix.of_apply, star_trivial, sq,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h4 : star x ⬝ᵥ ((A - U) *ᵥ x) = star x ⬝ᵥ (A *ᵥ x) - star x ⬝ᵥ (U *ᵥ x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      rw [h1, h2, h4, h3]
      dsimp only [c]
      rw [← hs_sq]
      field_simp [hs_pos.ne']
      ring
    linarith
  exact ⟨hU_psd, hB_psd, hB_last⟩

/-- Fundamental Theorem of Calculus identity for `x ↦ x^α` with `α > 1` on `[0, ∞)`:
`a^α - b^α = ∫ t in 0..1, α * (t * a + (1 - t) * b)^(α - 1) * (a - b)`. -/
theorem rpow_sub_rpow_eq_integral {α a b : ℝ} (hα : 1 < α) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    a ^ α - b ^ α =
      ∫ t in (0 : ℝ)..1, α * (t * a + (1 - t) * b) ^ (α - 1) * (a - b) := by
  let g : ℝ → ℝ := fun t => t * a + (1 - t) * b
  let F : ℝ → ℝ := fun t => (g t) ^ α
  let f : ℝ → ℝ := fun t => α * (g t) ^ (α - 1) * (a - b)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f t) t := by
    intro t _
    have hg : HasDerivAt g (a - b) t := by
      have h1 : HasDerivAt (fun s : ℝ => s * a) (1 * a) t := (hasDerivAt_id t).mul_const a
      have h2 : HasDerivAt (fun s : ℝ => (1 - s) * b) ((-1) * b) t := by
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact hsub.mul_const b
      convert h1.fun_add h2 using 1
      ring
    have hrpow : HasDerivAt (fun y : ℝ => y ^ α) (α * (g t) ^ (α - 1)) (g t) :=
      Real.hasDerivAt_rpow_const (Or.inr hα.le)
    exact hrpow.comp t hg
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
    have hα1 : 0 < α - 1 := by linarith
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
    exact (Real.continuous_rpow_const hα1.le).continuousOn.comp
      (by fun_prop : Continuous g).continuousOn (fun _ _ => Set.mem_univ _)
  have hint : IntervalIntegrable f MeasureTheory.volume 0 1 := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF1 : F 1 = a ^ α := by simp [F, g]
  have hF0 : F 0 = b ^ α := by simp [F, g]
  rw [hF1, hF0] at hftc
  exact hftc.symm

/-- Base case `n = 2` of FitzGerald–Horn: every real exponent `α ≥ 0` preserves PSD on `2 × 2`
entrywise-nonnegative PSD matrices. -/
theorem fitzGeraldHorn_dim2 {α : ℝ} (hα : 0 ≤ α) : PreservesPSD 2 α := by
  intro A hA hnn
  have hsym : A 1 0 = A 0 1 := by
    have h := congr_fun (congr_fun hA.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2
  have ha : 0 ≤ A 0 0 := hnn 0 0
  have hb : 0 ≤ A 0 1 := hnn 0 1
  have hc : 0 ≤ A 1 1 := hnn 1 1
  have hdet : (A 0 1) ^ 2 ≤ A 0 0 * A 1 1 := by
    by_cases ha0 : A 0 0 = 0
    · have h0 := (posSemidef_row_col_zero_of_diag_zero hA ha0 1).2
      rw [h0, ha0]; norm_num
    · have ha_pos : 0 < A 0 0 := lt_of_le_of_ne ha (Ne.symm ha0)
      let x : Fin 2 → ℝ := ![-A 0 1, A 0 0]
      have hx := hquad x
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, x,
        Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at hx
      nlinarith
  have hdet_pow : ((A 0 1) ^ α) ^ 2 ≤ (A 0 0) ^ α * (A 1 1) ^ α := by
    have h1 : ((A 0 1) ^ α) ^ 2 = ((A 0 1) ^ 2) ^ α := by
      rw [← Real.rpow_natCast ((A 0 1) ^ α) 2, ← Real.rpow_natCast (A 0 1) 2,
        ← Real.rpow_mul hb, ← Real.rpow_mul hb, mul_comm]
    have h2 : (A 0 0) ^ α * (A 1 1) ^ α = (A 0 0 * A 1 1) ^ α :=
      (Real.mul_rpow ha hc).symm
    rw [h1, h2]
    exact Real.rpow_le_rpow (sq_nonneg _) hdet hα
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardPow, hsym]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hadamardPow, hsym]
    have ha' : 0 ≤ (A 0 0) ^ α := Real.rpow_nonneg ha α
    have hc' : 0 ≤ (A 1 1) ^ α := Real.rpow_nonneg hc α
    have hdisc : 0 ≤ (A 0 0) ^ α * (A 1 1) ^ α - ((A 0 1) ^ α) ^ 2 := by linarith
    by_cases ha'0 : (A 0 0) ^ α = 0
    · have hb'0 : (A 0 1) ^ α = 0 := by nlinarith [sq_nonneg ((A 0 1) ^ α)]
      rw [ha'0, hb'0]
      nlinarith [sq_nonneg (x 1)]
    · have ha'_pos : 0 < (A 0 0) ^ α := lt_of_le_of_ne ha' (Ne.symm ha'0)
      have hcomp : (A 0 0) ^ α * (x 0 * ((A 0 0) ^ α * x 0 + (A 0 1) ^ α * x 1) +
          x 1 * ((A 0 1) ^ α * x 0 + (A 1 1) ^ α * x 1)) =
          ((A 0 0) ^ α * x 0 + (A 0 1) ^ α * x 1) ^ 2 +
          ((A 0 0) ^ α * (A 1 1) ^ α - ((A 0 1) ^ α) ^ 2) * (x 1) ^ 2 := by ring
      nlinarith [sq_nonneg ((A 0 0) ^ α * x 0 + (A 0 1) ^ α * x 1), sq_nonneg (x 1)]

/-- Helper: padding an `n × n` PSD matrix with a zero last row and column yields an
`(n + 1) × (n + 1)` PSD matrix. -/
private lemma posSemidef_of_last_row_col_zero {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hlast : ∀ i : Fin (n + 1), M i (Fin.last n) = 0 ∧ M (Fin.last n) i = 0)
    (hsub : (M.submatrix Fin.castSucc Fin.castSucc).PosSemidef) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [(hlast j).1, (hlast j).2]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [(hlast i'.castSucc).1, (hlast i'.castSucc).2]
      · have h := congr_fun (congr_fun hsub.isHermitian.eq i') j'
        simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  · let y : Fin n → ℝ := fun i => x i.castSucc
    have hy : 0 ≤ star y ⬝ᵥ ((M.submatrix Fin.castSucc Fin.castSucc) *ᵥ y) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 y
    have heq : star x ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ ((M.submatrix Fin.castSucc Fin.castSucc) *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_castSucc,
        Matrix.submatrix_apply, y]
      have h1 : ∀ i : Fin n, M i.castSucc (Fin.last n) * x (Fin.last n) = 0 := fun i => by
        rw [(hlast i.castSucc).1, zero_mul]
      have h2 : ∑ j : Fin n, M (Fin.last n) j.castSucc * x j.castSucc +
          M (Fin.last n) (Fin.last n) * x (Fin.last n) = 0 := by
        simp [(hlast _).2]
      simp [h1, h2]
    rw [heq]
    exact hy

/-- **FitzGerald–Horn Sufficiency Theorem (`FitzGerald–Horn '77`, `doi:10.1016/0022-247X(77)90167-6`,
Theorem 2.2):**
For every dimension `n : ℕ` and every real exponent `α ≥ 0` satisfying `(n : ℝ) - 2 ≤ α`,
the entrywise power `A ↦ A^{\circ α}` preserves positive semidefiniteness on all `n × n`
entrywise-nonnegative PSD matrices. -/
theorem fitzGeraldHorn_sufficiency (n : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hαn : (n : ℝ) - 2 ≤ α) :
    PreservesPSD n α := by
  induction n generalizing α with
  | zero =>
    intro A _ _
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact Fin.elim0 i, fun x => by simp⟩
  | succ m ih =>
    cases m with
    | zero =>
      intro A _ hnn
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x => ?_⟩
      simp only [dotProduct, Matrix.mulVec, star_trivial, hadamardPow, Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hsq : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
      have hpow : 0 ≤ (A 0 0) ^ α := Real.rpow_nonneg (hnn 0 0) α
      nlinarith
    | succ k =>
      cases k with
      | zero => exact fitzGeraldHorn_dim2 hα0
      | succ d =>
        -- Here `n = d + 3 ≥ 3`, so `α ≥ d + 1 ≥ 1`.
        have hα1 : 1 ≤ α := by push_cast at hαn; linarith
        by_cases hα_eq1 : α = 1
        · subst hα_eq1
          intro A hA _
          have heq : hadamardPow A 1 = A := by ext i j; simp [hadamardPow]
          rw [heq]; exact hA
        · have hα_gt1 : 1 < α := lt_of_le_of_ne hα1 (Ne.symm hα_eq1)
          have hα_sub : ((d + 2 : ℕ) : ℝ) - 2 ≤ α - 1 := by push_cast at hαn ⊢; linarith
          have hα_sub0 : 0 ≤ α - 1 := by linarith
          intro A hA hnn
          by_cases hdiag0 : A (Fin.last (d + 2)) (Fin.last (d + 2)) = 0
          · -- Degenerate case: last row and column are identically zero.
            have hzero := posSemidef_row_col_zero_of_diag_zero hA hdiag0
            have hlast_pow : ∀ i : Fin (d + 3),
                hadamardPow A α i (Fin.last (d + 2)) = 0 ∧
                hadamardPow A α (Fin.last (d + 2)) i = 0 := by
              intro i
              simp [hadamardPow, (hzero i).1, (hzero i).2, Real.zero_rpow (by linarith : α ≠ 0)]
            have hsub_ih : ((hadamardPow A α).submatrix Fin.castSucc Fin.castSucc).PosSemidef := by
              have hsub_eq : (hadamardPow A α).submatrix Fin.castSucc Fin.castSucc =
                  hadamardPow (A.submatrix Fin.castSucc Fin.castSucc) α := rfl
              rw [hsub_eq]
              exact ih hα0 (by push_cast at hαn ⊢; linarith)
                (A.submatrix Fin.castSucc Fin.castSucc)
                (hA.submatrix Fin.castSucc)
                (fun i j => hnn i.castSucc j.castSucc)
            exact posSemidef_of_last_row_col_zero hlast_pow hsub_ih
          · -- Generic case: `A_{nn} > 0`; decompose `A = U + B` via rank-1 Schur complement.
            have hpos : 0 < A (Fin.last (d + 2)) (Fin.last (d + 2)) :=
              lt_of_le_of_ne (hnn _ _) (Ne.symm hdiag0)
            let s := Real.sqrt (A (Fin.last (d + 2)) (Fin.last (d + 2)))
            let u : Fin (d + 3) → ℝ := fun i => A i (Fin.last (d + 2)) / s
            let U : Matrix (Fin (d + 3)) (Fin (d + 3)) ℝ := Matrix.of fun i j => u i * u j
            let B : Matrix (Fin (d + 3)) (Fin (d + 3)) ℝ := A - U
            have ⟨hU_psd, hB_psd, hB_last⟩ := posSemidef_rank1_schur_last hA hpos
            have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
            have hu_nn : ∀ i : Fin (d + 3), 0 ≤ u i := fun i =>
              div_nonneg (hnn i (Fin.last (d + 2))) hs_pos.le
            have hU_nn : EntrywiseNonneg U := fun i j => mul_nonneg (hu_nn i) (hu_nn j)
            -- `U^{\circ α}` is rank-1 PSD: `(u_i u_j)^α = u_i^α u_j^α`.
            have hUpow_psd : (hadamardPow U α).PosSemidef := by
              have heq : hadamardPow U α = Matrix.of fun i j => (u i) ^ α * (u j) ^ α := by
                ext i j; simp [hadamardPow, U, Real.mul_rpow (hu_nn i) (hu_nn j)]
              rw [heq]
              exact posSemidef_outer_self (fun i => (u i) ^ α)
            -- Prove `hadamardPow A α - hadamardPow U α` is PSD by integrating
            -- `t ↦ α * (M(t)^{\circ (α - 1)} ⊙ B)` over `[0, 1]`.
            have hdiff_psd : (hadamardPow A α - hadamardPow U α).PosSemidef := by
              rw [Matrix.posSemidef_iff_dotProduct_mulVec]
              refine ⟨?_, fun x => ?_⟩
              · ext i j
                have hsymA := congr_fun (congr_fun hA.isHermitian.eq i) j
                have hsymU := congr_fun (congr_fun hU_psd.isHermitian.eq i) j
                simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, hadamardPow, star_trivial]
                  at hsymA hsymU ⊢
                rw [hsymA]
                have hUji : U j i = U i j := hsymU
                rw [hUji]
              · let M : ℝ → Matrix (Fin (d + 3)) (Fin (d + 3)) ℝ :=
                  fun t => t • A + (1 - t) • U
                let q : ℝ → ℝ := fun t =>
                  star x ⬝ᵥ ((hadamardPow (M t) (α - 1) ⊙ B) *ᵥ x)
                have hq_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q t := by
                  intro t ht
                  have hMt_psd : (M t).PosSemidef :=
                    (hA.smul ht.1).add (hU_psd.smul (sub_nonneg.mpr ht.2))
                  have hMt_nn : EntrywiseNonneg (M t) := fun i j =>
                    add_nonneg (mul_nonneg ht.1 (hnn i j))
                      (mul_nonneg (sub_nonneg.mpr ht.2) (hU_nn i j))
                  -- Leading `(d + 2) × (d + 2)` block of `M(t)^{\circ (α - 1)}` is PSD by IH!
                  have hMsub_pow : ((hadamardPow (M t) (α - 1)).submatrix
                      Fin.castSucc Fin.castSucc).PosSemidef :=
                    ih hα_sub0 hα_sub ((M t).submatrix Fin.castSucc Fin.castSucc)
                      (hMt_psd.submatrix Fin.castSucc)
                      (fun i j => hMt_nn i.castSucc j.castSucc)
                  have hBsub_psd : (B.submatrix Fin.castSucc Fin.castSucc).PosSemidef :=
                    hB_psd.submatrix Fin.castSucc
                  have hprod_sub : ((hadamardPow (M t) (α - 1) ⊙ B).submatrix
                      Fin.castSucc Fin.castSucc).PosSemidef :=
                    schur_product_posSemidef hMsub_pow hBsub_psd
                  have hprod_last : ∀ i : Fin (d + 3),
                      (hadamardPow (M t) (α - 1) ⊙ B) i (Fin.last (d + 2)) = 0 ∧
                      (hadamardPow (M t) (α - 1) ⊙ B) (Fin.last (d + 2)) i = 0 := by
                    intro i
                    have h1 : B i (Fin.last (d + 2)) = 0 := (hB_last i).1
                    have h2 : B (Fin.last (d + 2)) i = 0 := (hB_last i).2
                    exact ⟨by simp [Matrix.hadamard_apply, h1],
                           by simp [Matrix.hadamard_apply, h2]⟩
                  have hprod_psd : (hadamardPow (M t) (α - 1) ⊙ B).PosSemidef :=
                    posSemidef_of_last_row_col_zero hprod_last hprod_sub
                  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hprod_psd).2 x
                have hftc_quad : star x ⬝ᵥ ((hadamardPow A α - hadamardPow U α) *ᵥ x) =
                    α * ∫ t in (0 : ℝ)..1, q t := by
                  have hentry : ∀ i j : Fin (d + 3),
                      x i * ((hadamardPow A α - hadamardPow U α) i j * x j) =
                      ∫ t in (0 : ℝ)..1,
                        α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j)) := by
                    intro i j
                    simp only [Matrix.sub_apply, hadamardPow, Matrix.hadamard_apply, M, B,
                      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                    rw [rpow_sub_rpow_eq_integral hα_gt1 (hnn i j) (hU_nn i j)]
                    have hmul1 : x i * ((∫ t in (0 : ℝ)..1,
                          α * (t * A i j + (1 - t) * U i j) ^ (α - 1) * (A i j - U i j)) * x j) =
                        (x i * x j) * ∫ t in (0 : ℝ)..1,
                          α * (t * A i j + (1 - t) * U i j) ^ (α - 1) * (A i j - U i j) := by
                      ring
                    rw [hmul1, ← intervalIntegral.integral_const_mul]
                    refine intervalIntegral.integral_congr fun t _ => ?_
                    ring
                  have hint_ij : ∀ i j : Fin (d + 3),
                      IntervalIntegrable
                        (fun t : ℝ => α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j)))
                        MeasureTheory.volume 0 1 := by
                    intro i j
                    have hcont_ij : Continuous (fun t : ℝ =>
                        α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j))) := by
                      simp only [hadamardPow, Matrix.hadamard_apply, M, Matrix.add_apply,
                        Matrix.smul_apply, smul_eq_mul]
                      refine Continuous.mul continuous_const (Continuous.mul continuous_const
                        (Continuous.mul (Continuous.mul ?_ continuous_const) continuous_const))
                      exact (Real.continuous_rpow_const hα_sub0).comp (by fun_prop)
                    exact hcont_ij.intervalIntegrable 0 1
                  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
                  calc ∑ i : Fin (d + 3), ∑ j : Fin (d + 3),
                        x i * ((hadamardPow A α - hadamardPow U α) i j * x j)
                      = ∑ i : Fin (d + 3), ∑ j : Fin (d + 3),
                          ∫ t in (0 : ℝ)..1,
                            α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j)) := by
                          refine Finset.sum_congr rfl fun i _ =>
                            Finset.sum_congr rfl fun j _ => hentry i j
                    _ = ∑ i : Fin (d + 3), ∫ t in (0 : ℝ)..1,
                          ∑ j : Fin (d + 3),
                            α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j)) := by
                          refine Finset.sum_congr rfl fun i _ =>
                            (intervalIntegral.integral_finsetSum fun j _ => hint_ij i j).symm
                    _ = ∫ t in (0 : ℝ)..1,
                          ∑ i : Fin (d + 3), ∑ j : Fin (d + 3),
                            α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j)) := by
                          refine (intervalIntegral.integral_finsetSum fun i _ => ?_).symm
                          have h := IntervalIntegrable.sum Finset.univ fun j _ => hint_ij i j
                          have heq : (fun t : ℝ => ∑ j : Fin (d + 3),
                              α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j))) =
                              ∑ j : Fin (d + 3), fun t : ℝ =>
                                α * (x i * ((hadamardPow (M t) (α - 1) ⊙ B) i j * x j)) := by
                            funext t; simp
                          rw [heq]; exact h
                    _ = ∫ t in (0 : ℝ)..1, α * q t := by
                          refine intervalIntegral.integral_congr fun t _ => ?_
                          dsimp only [q]
                          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
                    _ = α * ∫ t in (0 : ℝ)..1, q t := intervalIntegral.integral_const_mul α q
                rw [hftc_quad]
                have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, q t :=
                  intervalIntegral.integral_nonneg (by norm_num) hq_nn
                exact mul_nonneg (by linarith) hint_nn
            have hdecomp : hadamardPow A α =
                hadamardPow U α + (hadamardPow A α - hadamardPow U α) := by abel
            rw [hdecomp]
            exact hUpow_psd.add hdiff_psd

end FitzGeraldHornSufficiency

/-! ## Section 3: Horn (1969) & FitzGerald–Horn (1977) Necessity & Sharp Counterexamples -/

section HornAndFitzGeraldHornNecessity

/-- Forward-difference operator `(Δ f)(x) = f(x + 1) - f(x)`. -/
def fwdDiff (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + 1) - f x

/-- Iterated forward difference `Δ^k f(x) = ∑_{i=0}^k (-1)^{k - i} C(k, i) f(x + i)`. -/
theorem iterate_fwdDiff_eq_binom_sum (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (fwdDiff^[k] f) x =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * f (x + (i : ℝ)) := by
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (x + 1), ih x]
    have hsplit1 : ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - i) * (Nat.choose m i : ℝ) * f (x + 1 + (i : ℝ)) =
        ∑ j ∈ Finset.Ico 1 (m + 2),
          (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ) * f (x + (j : ℝ)) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hi; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : m + 1 - (i + 1) = m - i := by omega
        rw [hsub]
        push_cast
        ring_nf
    have hrhs_split : ∑ j ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ) * f (x + (j : ℝ)) =
        (-1 : ℝ) ^ (m + 1) * f x +
        (∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ) * f (x + (j : ℝ))) +
        f (x + ((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hico : ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ) *
            f (x + ((j + 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico 1 (m + 1),
            (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ) * f (x + (j : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hj; omega
        · intro a _ b _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hico]
      simp [Nat.choose_self]
      ring
    rw [hsplit1, hrhs_split]
    have hico_top : ∑ j ∈ Finset.Ico 1 (m + 2),
        (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ) * f (x + (j : ℝ)) =
        (∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ) * f (x + (j : ℝ))) +
        f (x + ((m + 1 : ℕ) : ℝ)) := by
      have h1 : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      simp [Nat.choose_self]
      ring
    have hrange_bot : ∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - i) * (Nat.choose m i : ℝ) * f (x + (i : ℝ)) =
        (-1 : ℝ) ^ m * f x +
        ∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) * f (x + (j : ℝ)) := by
      rw [Finset.sum_range_succ']
      have hico : ∑ j ∈ Finset.range m,
          (-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ) * f (x + ((j + 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico 1 (m + 1),
            (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) * f (x + (j : ℝ)) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hj; omega
        · intro a _ b _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hico]
      simp
      ring
    rw [hico_top, hrange_bot]
    have hmid : (∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose m (j - 1) : ℝ) * f (x + (j : ℝ))) -
        (∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) * f (x + (j : ℝ))) =
        ∑ j ∈ Finset.Ico 1 (m + 1),
          (-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ) * f (x + (j : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hpow : (-1 : ℝ) ^ (m + 1 - j) = -(-1 : ℝ) ^ (m - j) := by
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hpas : (Nat.choose (m + 1) j : ℝ) =
          (Nat.choose m (j - 1) : ℝ) + (Nat.choose m j : ℝ) := by
        have h1 : j = (j - 1) + 1 := by omega
        have hnat : Nat.choose (m + 1) j = Nat.choose m (j - 1) + Nat.choose m j := by
          conv_lhs => rw [h1]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h1]
        exact_mod_cast hnat
      rw [hpas, hpow]
      ring
    have hpow0 : -(-1 : ℝ) ^ m * f x = (-1 : ℝ) ^ (m + 1) * f x := by rw [pow_succ]; ring
    linarith

/-- Forward difference of a monomial `x ↦ x^r` decomposes as `r * x^{r-1} +` lower-degree terms. -/
theorem fwdDiff_pow_eq (r : ℕ) (x : ℝ) :
    fwdDiff (fun t : ℝ => t ^ r) x =
      ∑ s ∈ Finset.range r, (Nat.choose r s : ℝ) * x ^ s := by
  dsimp only [fwdDiff]
  rw [add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Binomial Finite-Difference Moment Annihilation:**
For every `k : ℕ`:
1. If `r < k`, then `∑_{i=0}^k (-1)^{k - i} C(k, i) i^r = 0`;
2. If `r = k`, then `∑_{i=0}^k (-1)^{k - i} C(k, i) i^k = k!`. -/
theorem finDiff_moment_identity :
    (∀ k r : ℕ, r < k → ∀ x : ℝ, (fwdDiff^[k] (fun t : ℝ => t ^ r)) x = 0) ∧
    (∀ k : ℕ, ∀ x : ℝ, (fwdDiff^[k] (fun t : ℝ => t ^ k)) x = (Nat.factorial k : ℝ)) := by
  have hlin : ∀ (k : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (x : ℝ),
      (fwdDiff^[k] (fun t => ∑ s ∈ S, c s * g s t)) x =
        ∑ s ∈ S, c s * (fwdDiff^[k] (g s)) x := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro S c g x
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Function.iterate_succ_apply', fwdDiff, mul_sub]
  have hzero : ∀ k r : ℕ, r < k → ∀ x : ℝ, (fwdDiff^[k] (fun t : ℝ => t ^ r)) x = 0 := by
    intro k
    induction k with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr x
      rw [Function.iterate_succ_apply]
      have h1 : fwdDiff (fun t : ℝ => t ^ r) =
          fun t : ℝ => ∑ s ∈ Finset.range r, (Nat.choose r s : ℝ) * t ^ s := by
        funext t; exact fwdDiff_pow_eq r t
      rw [h1, hlin m (Finset.range r) (fun s => (Nat.choose r s : ℝ)) (fun s t => t ^ s) x]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsm : s < m := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.lt_succ_iff.mp hr)
      rw [ih s hsm x, mul_zero]
  have hdiag : ∀ k : ℕ, ∀ x : ℝ, (fwdDiff^[k] (fun t : ℝ => t ^ k)) x = (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply]
      have h1 : fwdDiff (fun t : ℝ => t ^ (m + 1)) =
          fun t : ℝ => ∑ s ∈ Finset.range (m + 1), (Nat.choose (m + 1) s : ℝ) * t ^ s := by
        funext t; exact fwdDiff_pow_eq (m + 1) t
      rw [h1, hlin m (Finset.range (m + 1)) (fun s => (Nat.choose (m + 1) s : ℝ)) (fun s t => t ^ s) x,
        Finset.sum_range_succ]
      have hlow : ∑ s ∈ Finset.range m,
          (Nat.choose (m + 1) s : ℝ) * (fwdDiff^[m] (fun t : ℝ => t ^ s)) x = 0 :=
        Finset.sum_eq_zero fun s hs => by rw [hzero m s (Finset.mem_range.mp hs) x, mul_zero]
      rw [hlow, zero_add, ih x, Nat.choose_succ_self_right, Nat.factorial_succ]
      push_cast; ring
  exact ⟨hzero, hdiag⟩

/-- Binomial finite-difference moment sums evaluated at `x = 0`. -/
theorem finDiff_moment_sum_zero (k : ℕ) :
    (∀ r : ℕ, r < k →
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * (i : ℝ) ^ r = 0) ∧
    (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * (i : ℝ) ^ k =
      (Nat.factorial k : ℝ)) := by
  refine ⟨fun r hr => ?_, ?_⟩
  · have h := finDiff_moment_identity.1 k r hr 0
    rw [iterate_fwdDiff_eq_binom_sum] at h
    simpa using h
  · have h := finDiff_moment_identity.2 k 0
    rw [iterate_fwdDiff_eq_binom_sum] at h
    simpa using h

/-- Falling factorial `∏_{s=0}^{k-1} (α - s)`. -/
def fallingFact (α : ℝ) (k : ℕ) : ℝ :=
  ∏ s ∈ Finset.range k, (α - (s : ℝ))

/-- Generalized binomial coefficient `c_k(α) = fallingFact α k / k!`. -/
noncomputable def genBinomCoeff (α : ℝ) (k : ℕ) : ℝ :=
  fallingFact α k / (Nat.factorial k : ℝ)

/-- Iterated derivative of `x ↦ x^α` at `x > 0` equals `fallingFact α k * x^(α - k)`. -/
theorem iteratedDeriv_rpow_const_of_pos (α : ℝ) (k : ℕ) :
    ∀ x : ℝ, 0 < x → iteratedDeriv k (fun t : ℝ => t ^ α) x = fallingFact α k * x ^ (α - (k : ℝ)) := by
  induction k with
  | zero =>
    intro x _
    simp [fallingFact]
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun t : ℝ => t ^ α) =ᶠ[nhds x]
        fun t : ℝ => fallingFact α m * t ^ (α - (m : ℝ)) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ => fallingFact α m * t ^ (α - (m : ℝ)))
        (fallingFact α m * ((α - (m : ℝ)) * x ^ (α - (m : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (fallingFact α m)
    rw [hd.deriv]
    have hff_succ : fallingFact α (m + 1) = fallingFact α m * (α - (m : ℝ)) :=
      Finset.prod_range_succ (fun s : ℕ => α - (s : ℝ)) m
    rw [hff_succ]
    push_cast
    have hexp : α - ((m : ℝ) + 1) = α - (m : ℝ) - 1 := by ring
    rw [hexp]
    ring

/-- **Taylor Expansion of `(1 + h)^α` to Order `k` (`o(h^k)` Remainder):**
For any `α : ℝ` and `k : ℕ`,
`((1 + h)^α - ∑_{r=0}^k genBinomCoeff α r * h^r) / h^k → 0` as `h → 0`. -/
theorem rpow_one_add_taylor_littleO (α : ℝ) (k : ℕ) :
    Tendsto (fun h : ℝ =>
      ((1 + h) ^ α - ∑ r ∈ Finset.range (k + 1), genBinomCoeff α r * h ^ r) / h ^ k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let f : ℝ → ℝ := fun x => x ^ α
  have hsmooth : ContDiffOn ℝ k f (Set.Ioi (0 : ℝ)) := fun x hx =>
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have htend := taylor_tendsto (convex_Ioi (0 : ℝ)) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hsmooth
  have hiter_eq : ∀ r : ℕ, iteratedDerivWithin r f (Set.Ioi (0 : ℝ)) 1 = fallingFact α r := by
    intro r
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (by norm_num : (1 : ℝ) ∈ Set.Ioi 0),
      iteratedDeriv_rpow_const_of_pos α r 1 one_pos]
    simp
  have htaylor_eq : ∀ h : ℝ,
      taylorWithinEval f k (Set.Ioi (0 : ℝ)) 1 (1 + h) =
        ∑ r ∈ Finset.range (k + 1), genBinomCoeff α r * h ^ r := by
    intro h
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hiter_eq r]
    simp only [add_sub_cancel_left, smul_eq_mul, genBinomCoeff]
    ring
  have hmap : Tendsto (fun h : ℝ => 1 + h) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 1 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun h : ℝ => 1 + h) := continuous_const.add continuous_id
      have h0 : Tendsto (fun h : ℝ => 1 + h) (nhds 0) (nhds 1) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      show 0 < 1 + h; linarith
  have hcomp := htend.comp hmap
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [Function.comp_apply, f, htaylor_eq, add_sub_cancel_left, smul_eq_mul, div_eq_inv_mul]

/-- The rank-2 entrywise-positive PSD Horn test matrix `A(t)_{ij} = 1 + t · i · j` (`t > 0`). -/
def hornTestMatrix (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 + t * (i.val : ℝ) * (j.val : ℝ)

/-- For every `t ≥ 0`, `hornTestMatrix n t` is PSD and entrywise positive (`≥ 1`). -/
theorem hornTestMatrix_posSemidef_and_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (hornTestMatrix n t).PosSemidef ∧ EntrywisePos (hornTestMatrix n t) := by
  have hdecomp : hornTestMatrix n t =
      (Matrix.of fun (_ _ : Fin n) => (1 : ℝ) * 1) +
      t • (Matrix.of fun i j : Fin n => (i.val : ℝ) * (j.val : ℝ)) := by
    ext i j; simp [hornTestMatrix, mul_assoc]
  refine ⟨?_, fun i j => ?_⟩
  · rw [hdecomp]
    exact (posSemidef_outer_self (fun _ => 1)).add
      ((posSemidef_outer_self (fun i : Fin n => (i.val : ℝ))).smul ht)
  · simp only [hornTestMatrix, Matrix.of_apply]
    have hnn : 0 ≤ t * (i.val : ℝ) * (j.val : ℝ) := by positivity
    linarith

/-- **Horn Necessary Taylor-Coefficient Condition (`Horn '69`, `doi:10.1090/S0002-9947-1969-0264736-5`,
Theorem 1.2):**
If `PreservesPSD n α`, then for EVERY `k < n`, the `k`-th generalized binomial coefficient
`genBinomCoeff α k = (∏_{s=0}^{k-1} (α - s)) / k!` is nonnegative! -/
theorem horn_necessary_genBinomCoeff_nonneg {n k : ℕ} (hkn : k < n) {α : ℝ}
    (hpres : PreservesPSD n α) :
    0 ≤ genBinomCoeff α k := by
  -- Define finite-difference test vector `v : Fin n → ℝ`: `(-1)^{k-i} C(k, i)` for `i ≤ k`, else `0`.
  let v : Fin n → ℝ := fun i =>
    if i.val ≤ k then (-1 : ℝ) ^ (k - i.val) * (Nat.choose k i.val : ℝ) else 0
  have hv_mom : ∀ r : ℕ, ∑ i : Fin n, v i * (i.val : ℝ) ^ r =
      ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) * (i : ℝ) ^ r := by
    intro r
    have hsplit : ∑ i : Fin n, v i * (i.val : ℝ) ^ r =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k),
          (-1 : ℝ) ^ (k - i.val) * (Nat.choose k i.val : ℝ) * (i.val : ℝ) ^ r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val ≤ k)]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val ≤ k),
          v i * (i.val : ℝ) ^ r = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot : ¬ i.val ≤ k := (Finset.mem_filter.mp hi).2
          simp [v, hnot]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i.val ≤ k := (Finset.mem_filter.mp hi).2
      simp [v, hle]
    rw [hsplit]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ⟨⟨j, lt_of_le_of_lt hjk hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    · intro i _; rfl
  have hv_zero : ∀ r : ℕ, r < k → ∑ i : Fin n, v i * (i.val : ℝ) ^ r = 0 := fun r hr => by
    rw [hv_mom r]; exact (finDiff_moment_sum_zero k).1 r hr
  have hv_k : ∑ i : Fin n, v i * (i.val : ℝ) ^ k = (Nat.factorial k : ℝ) := by
    rw [hv_mom k]; exact (finDiff_moment_sum_zero k).2
  -- For any `t > 0`, decompose `vᵀ (hornTestMatrix n t)^{\circ α} v / t^k`.
  let R : Fin n → Fin n → ℝ → ℝ := fun i j t =>
    ((1 + t * (i.val : ℝ) * (j.val : ℝ)) ^ α -
      ∑ r ∈ Finset.range (k + 1), genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r)
  have hquad_eq : ∀ t : ℝ, 0 < t →
      star v ⬝ᵥ ((hadamardPow (hornTestMatrix n t) α) *ᵥ v) / t ^ k =
        genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, v i * v j * (R i j t / t ^ k) := by
    intro t ht
    have htk : t ^ k ≠ 0 := (pow_pos ht k).ne'
    have hpoly : ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * (∑ r ∈ Finset.range (k + 1),
          genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r) =
        genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2) * t ^ k := by
      have hswap : ∑ i : Fin n, ∑ j : Fin n,
          v i * v j * (∑ r ∈ Finset.range (k + 1),
            genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r) =
          ∑ r ∈ Finset.range (k + 1), genBinomCoeff α r * t ^ r *
            ((∑ i : Fin n, v i * (i.val : ℝ) ^ r) * (∑ j : Fin n, v j * (j.val : ℝ) ^ r)) := by
        calc ∑ i : Fin n, ∑ j : Fin n,
              v i * v j * (∑ r ∈ Finset.range (k + 1),
                genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r)
            = ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.range (k + 1),
                v i * v j * (genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
          _ = ∑ i : Fin n, ∑ r ∈ Finset.range (k + 1), ∑ j : Fin n,
                v i * v j * (genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ r ∈ Finset.range (k + 1), ∑ i : Fin n, ∑ j : Fin n,
                v i * v j * (genBinomCoeff α r * (t * (i.val : ℝ) * (j.val : ℝ)) ^ r) :=
              Finset.sum_comm
          _ = ∑ r ∈ Finset.range (k + 1), genBinomCoeff α r * t ^ r *
                ((∑ i : Fin n, v i * (i.val : ℝ) ^ r) * (∑ j : Fin n, v j * (j.val : ℝ) ^ r)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [mul_pow, mul_pow]
              ring
      rw [hswap, Finset.sum_range_succ]
      have hlow : ∑ r ∈ Finset.range k, genBinomCoeff α r * t ^ r *
          ((∑ i : Fin n, v i * (i.val : ℝ) ^ r) * (∑ j : Fin n, v j * (j.val : ℝ) ^ r)) = 0 :=
        Finset.sum_eq_zero fun r hr => by rw [hv_zero r (Finset.mem_range.mp hr)]; ring
      rw [hlow, zero_add, hv_k]
      ring
    have hexpand : star v ⬝ᵥ ((hadamardPow (hornTestMatrix n t) α) *ᵥ v) =
        genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2) * t ^ k +
        ∑ i : Fin n, ∑ j : Fin n, v i * v j * R i j t := by
      have h1 : star v ⬝ᵥ ((hadamardPow (hornTestMatrix n t) α) *ᵥ v) =
          ∑ i : Fin n, ∑ j : Fin n,
            v i * v j * (1 + t * (i.val : ℝ) * (j.val : ℝ)) ^ α := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, hadamardPow, hornTestMatrix,
          Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← hpoly, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [R]; ring
    rw [hexpand, add_div, mul_div_cancel_right₀ _ htk, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Each remainder term `R i j t / t^k → 0` as `t → 0^+`.
  have hrem_lim : ∀ i j : Fin n,
      Tendsto (fun t : ℝ => R i j t / t ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro i j
    set c : ℝ := (i.val : ℝ) * (j.val : ℝ)
    by_cases hc : c = 0
    · have hzero : ∀ t : ℝ, R i j t = 0 := by
        intro t
        dsimp only [R]
        have hmul0 : t * (i.val : ℝ) * (j.val : ℝ) = 0 := by
          have : t * (i.val : ℝ) * (j.val : ℝ) = t * c := by dsimp only [c]; ring
          rw [this, hc, mul_zero]
        rw [hmul0, add_zero, Real.one_rpow, Finset.sum_range_succ']
        have hsum0 : ∑ r ∈ Finset.range k, genBinomCoeff α (r + 1) * (0 : ℝ) ^ (r + 1) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp
        rw [hsum0, zero_add]
        simp [genBinomCoeff, fallingFact]
      simp_rw [hzero, zero_div]
      exact tendsto_const_nhds
    · have hc_pos : 0 < c := lt_of_le_of_ne (by positivity) (Ne.symm hc)
      have hscale : Tendsto (fun t : ℝ => t * c) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc_cont : Continuous (fun t : ℝ => t * c) := continuous_id.mul continuous_const
          have h0 : Tendsto (fun t : ℝ => t * c) (nhds 0) (nhds 0) := by
            simpa using hc_cont.tendsto 0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_pos ht hc_pos
      have hlo := (rpow_one_add_taylor_littleO α k).comp hscale
      have hmul : Tendsto (fun t : ℝ =>
          (((1 + t * c) ^ α - ∑ r ∈ Finset.range (k + 1), genBinomCoeff α r * (t * c) ^ r) /
            (t * c) ^ k) * c ^ k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * c ^ k)) :=
        hlo.mul tendsto_const_nhds
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hrew : t * (i.val : ℝ) * (j.val : ℝ) = t * c := by dsimp only [c]; ring
      dsimp only [R]
      rw [hrew, mul_pow]
      have hck : c ^ k ≠ 0 := (pow_pos hc_pos k).ne'
      field_simp [hck]
  have hsum_lim : Tendsto (fun t : ℝ =>
      genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2) +
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * (R i j t / t ^ k))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2))) := by
    have h0 : Tendsto (fun t : ℝ =>
        ∑ i : Fin n, ∑ j : Fin n, v i * v j * (R i j t / t ^ k))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => by
          simpa using tendsto_const_nhds.mul (hrem_lim i j)
    simpa using tendsto_const_nhds.add h0
  have hquad_lim : Tendsto (fun t : ℝ =>
      star v ⬝ᵥ ((hadamardPow (hornTestMatrix n t) α) *ᵥ v) / t ^ k)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2))) := by
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hquad_eq t ht).symm
  have hquad_nn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ star v ⬝ᵥ ((hadamardPow (hornTestMatrix n t) α) *ᵥ v) / t ^ k := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ⟨hpsd, hpos⟩ := hornTestMatrix_posSemidef_and_pos n ht.le
    have hpow_psd := hpres (hornTestMatrix n t) hpsd (fun i j => (hpos i j).le)
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpow_psd).2 v
    exact div_nonneg hq (pow_nonneg ht.le k)
  have hlim_nn : 0 ≤ genBinomCoeff α k * ((Nat.factorial k : ℝ) ^ 2) :=
    ge_of_tendsto hquad_lim hquad_nn
  have hfact_pos : 0 < (Nat.factorial k : ℝ) ^ 2 := by positivity
  exact nonneg_of_mul_nonneg_left hlim_nn hfact_pos

/-- **FitzGerald–Horn Sharp Necessity Theorem (`FitzGerald–Horn '77`, Theorem 2.2):**
For every `n ≥ 3` and every non-integer real exponent `0 < α < n - 2`, the entrywise power
`A ↦ A^{\circ α}` FAILS to preserve positive semidefiniteness on `n × n` entrywise-positive
rank-2 PSD matrices. -/
theorem fitzGeraldHorn_necessity {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ) - 2) (hnotnat : ∀ m : ℕ, α ≠ (m : ℝ)) :
    ¬ PreservesPSD n α := by
  intro hpres
  let m : ℕ := Nat.floor α
  have hm_le : (m : ℝ) ≤ α := Nat.floor_le hα0.le
  have hm_lt : (m : ℝ) < α := lt_of_le_of_ne hm_le (Ne.symm (hnotnat m))
  have hα_lt : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
  let k : ℕ := m + 2
  have hkn : k < n := by
    have h1 : (m : ℝ) < (n : ℝ) - 2 := lt_trans hm_lt hαn
    have h2 : ((m + 2 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hcoeff_nn : 0 ≤ genBinomCoeff α k := horn_necessary_genBinomCoeff_nonneg hkn hpres
  -- Show `fallingFact α (m + 2) < 0`!
  have hff_neg : fallingFact α k < 0 := by
    unfold fallingFact
    have hsplit : ∏ s ∈ Finset.range (m + 2), (α - (s : ℝ)) =
        (∏ s ∈ Finset.range (m + 1), (α - (s : ℝ))) * (α - ((m + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_succ _ (m + 1)
    rw [hsplit]
    have hpos_prefix : 0 < ∏ s ∈ Finset.range (m + 1), (α - (s : ℝ)) := by
      refine Finset.prod_pos fun s hs => ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsmR : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
      linarith
    have hneg_last : α - ((m + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
    exact mul_neg_of_pos_of_neg hpos_prefix hneg_last
  have hcoeff_neg : genBinomCoeff α k < 0 := by
    unfold genBinomCoeff
    exact div_neg_of_neg_of_pos hff_neg (by positivity)
  linarith

/-- **Concrete `3 × 3` FitzGerald–Horn Counterexample at `α = 1 / 2`:**
The entrywise-positive rank-2 PSD matrix `A = [[1, 1, 1], [1, 2, 3], [1, 3, 5]]` fails to remain
PSD under entrywise square root `α = 1 / 2`, witnessed explicitly by `v = (1, -2, 1)` giving
`vᵀ A^{\circ 1/2} v = √5 - 4 √3 + 4 √2 - 1 < 0`. -/
theorem fitzGeraldHorn_concrete_3x3_sqrt_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 1, 1], ![1, 2, 3], ![1, 3, 5]]
    A.PosSemidef ∧ EntrywisePos A ∧ ¬ (hadamardPow A (1 / 2)).PosSemidef := by
  intro A
  have hA_eq : A = hornTestMatrix 3 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, hornTestMatrix] <;> norm_num
  have ⟨hpsd, hpos⟩ := hornTestMatrix_posSemidef_and_pos 3 (by norm_num : (0 : ℝ) ≤ 1)
  rw [← hA_eq] at hpsd hpos
  refine ⟨hpsd, hpos, fun hpow => ?_⟩
  let v : Fin 3 → ℝ := ![1, -2, 1]
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpow).2 v
  have hval : star v ⬝ᵥ ((hadamardPow A (1 / 2)) *ᵥ v) =
      Real.sqrt 5 - 4 * Real.sqrt 3 + 4 * Real.sqrt 2 - 1 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial, hadamardPow, A, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ← Real.sqrt_eq_rpow]
    norm_num
    ring
  rw [hval] at hq
  -- Rational brackets: `√2 < 1415 / 1000`, `√5 < 2237 / 1000`, `1732 / 1000 < √3`
  -- => `√5 + 4 √2 < 2.237 + 5.660 = 7.897 < 7.928 = 4 * 1.732 + 1 < 4 √3 + 1`!
  have hs2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5 : Real.sqrt 5 < 2237 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3 : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end HornAndFitzGeraldHornNecessity

/-! ## Section 4: Complete Characterization & Schoenberg Dimension-Free Theorem -/

section CompleteCharacterization

/-- **Complete FitzGerald–Horn Sharp Threshold Theorem (`FitzGerald–Horn '77`,
`doi:10.1016/0022-247X(77)90167-6`, Theorem 2.2):**
For EVERY dimension `n : ℕ` and EVERY nonnegative real exponent `α ≥ 0`:
`PreservesPSD n α ↔ (∃ m : ℕ, α = (m : ℝ)) ∨ (n : ℝ) - 2 ≤ α`. -/
theorem fitzGeraldHorn_complete_threshold (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    PreservesPSD n α ↔ (∃ m : ℕ, α = (m : ℝ)) ∨ (n : ℝ) - 2 ≤ α := by
  constructor
  · intro hpres
    by_cases hge : (n : ℝ) - 2 ≤ α
    · exact Or.inr hge
    · push Not at hge
      by_cases hnat : ∃ m : ℕ, α = (m : ℝ)
      · exact Or.inl hnat
      · push Not at hnat
        have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm (by simpa using hnat 0))
        exact absurd hpres (fitzGeraldHorn_necessity hα_pos hge hnat)
  · rintro (⟨m, rfl⟩ | hge)
    · exact hadamardPow_nat_posSemidef m
    · exact fitzGeraldHorn_sufficiency n hα hge

/-- **Schoenberg All-Dimension Entrywise Power Theorem (`Schoenberg '42`,
`doi:10.1215/S0012-7094-42-00908-6`):**
A nonnegative real power `x ↦ x^α` preserves positive semidefiniteness in EVERY matrix dimension
`n : ℕ` if and only if `α` is a natural number (`∃ m : ℕ, α = m`). -/
theorem schoenberg_all_dim_power_preserver {α : ℝ} (hα : 0 ≤ α) :
    (∀ n : ℕ, PreservesPSD n α) ↔ ∃ m : ℕ, α = (m : ℝ) := by
  constructor
  · intro hall
    let N : ℕ := Nat.floor α + 3
    have hlt : α < (N : ℝ) - 2 := by
      have h1 : α < (Nat.floor α : ℝ) + 1 := Nat.lt_floor_add_one α
      dsimp only [N]
      push_cast
      linarith
    rcases (fitzGeraldHorn_complete_threshold N hα).mp (hall N) with hnat | hge
    · exact hnat
    · linarith
  · rintro ⟨m, rfl⟩ n
    exact hadamardPow_nat_posSemidef m

end CompleteCharacterization

end PNP.FitzGeraldHornEntrywisePSDPowerTheorem
