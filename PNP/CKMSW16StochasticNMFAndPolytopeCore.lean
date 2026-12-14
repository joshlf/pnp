/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.RationalPolyhedronBitSizeCore

/-!
# Stochastic NMF, Explicit `ℚ(√2)` Factorization, and Polytope Parameterization (CKMSW 2017)

This module formalizes the foundational definitions, explicit matrices, affine polytope
parameterization, and column-support type classification from Dmitry Chistikov, Stefan Kiefer,
Ines Marušić, Mahsa Shirmohammadi, and James Worrell, *"Nonnegative Matrix Factorization Requires
Irrationality"* (*SIAGA* **1**(1):285–307, 2017, `doi:10.1137/16M1078835`; conf. *SODA* 2017,
`doi:10.1137/1.9781611974782.84`, and *ICALP* 2016, `doi:10.4230/LIPIcs.ICALP.2016.103`;
`arXiv:1605.06848v2`):

1. **Ordered-Field Nonnegative Rank & Stochastic Normalization (`Section 1`, §2.1):**
   - Defines `IsNonnegMat`, `IsStochasticVec`, `IsStochasticMat`, `HasNMF`, `HasStochasticNMF`,
     `HasRestrictedNMF`, `nonnegRank`, and `restrictedNonnegRank` over any linearly ordered field `F`.
   - Proves `F`-preserving stochastic normalization (`hasStochasticNMF_of_hasNMF`): discarding zero
     columns and rescaling positive-sum columns reduces any `d`-dimensional NMF of a stochastic
     matrix to a `d'`-dimensional stochastic NMF with `d' ≤ d` over the same field `F`
     (Cohen–Rothblum 1993, Theorem 3.2).
   - Proves elementary irrationality of `√2` inline (`irrational_sqrt_two_direct`).
2. **Exact `6 × 11` Matrix `M = [M' | W_ε]` and `ℚ(√2)` Factorization (`Section 2`, §3):**
   - Defines exact rational matrices `matM' : Matrix (Fin 6) (Fin 6) ℚ`,
     `matWeps : Matrix (Fin 6) (Fin 5) ℚ`, and `matM : Matrix (Fin 6) (Fin 11) ℚ`, together with the
     exact `ℚ(√2)` factors `matW`, `matH'`, `matHeps`, and `matH = [H' | H_ε]`.
   - Verifies exact stochasticity, entrywise nonnegativity, and `matW * matH = matM` over `ℝ`,
     proving `HasStochasticNMF ℝ matMReal 5`, `HasNMF ℝ matMReal 5`, and `HasNMF ℚ matM 6`.
   - Exhibits an explicit nonzero kernel vector `kerVecW` with `matW *ᵥ kerVecW = 0`, establishing
     that `W` is not left-invertible (`rank(W) ≤ 4 < 5`) so right-factor uniqueness in Proposition 16
     must route through row-1/row-2 support restriction rather than left-cancellation.
3. **Affine Parameterization `f(x) = Cx + d`, Polytopes `P, P₀, P₁`, and Rational Restricted NMF
   (`Section 3`, §4.1 & Remark 3):**
   - Defines `affC`, `affD`, `affF`, left inverse `invF`, the 3D polytope `polyP` and planar faces
     `polyP0`, `polyP1`, proving `IsRationalPolyhedron` via `PNP.RationalPolyhedronBitSizeCore`.
   - Proves non-degeneracy `det3(r₁, r₂, r₃) = 63 / 352 ≠ 0` and `det3(r₄, r₅, r₆) = 1 / 3 ≠ 0`,
     and derives the affine-span inversion lemmas placing any 3-column covering of `M'_{:,0..2}`
     (resp. `M'_{:,3..5}`) inside `polyP0` (resp. `polyP1`).
   - Constructs an explicit 6-column rational stochastic restricted NMF `M = L₆ · R₆` from the 6
     rational vertices of `polyP`, witnessing `HasRestrictedNMF ℚ matM 6` for Remark 3.
4. **Exhaustive `(k, k₁, k₂, k₁₂)` Type Classification (`Section 4`, §3.1):**
   - Partitions the columns of any `d ≤ 5` stochastic NMF `M = L · R` into the four disjoint
     sign classes `(S₀, S₁, S₂, S₁₂)`, proves `S₁₂` receives zero weight in `R`, and establishes
     that every `d ≤ 5` stochastic NMF falls into one of Types 1–4 (with `k₁ ≥ 1` and `k₂ ≥ 1`),
     while every `d ≤ 4` stochastic NMF falls strictly into Type 2 or Type 3.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace PNP.CKMSW16StochasticNMFAndPolytopeCore

/-! ## Section 1: Nonnegative Rank, Stochastic Normalization, and Irrationality of `√2` -/

/-- A matrix over an ordered ring `F` is nonnegative when every entry is `≥ 0`. -/
def IsNonnegMat {m n : ℕ} {F : Type*} [Zero F] [LE F] (A : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, (0 : F) ≤ A i j

/-- A vector over an ordered semiring `F` is pseudo-stochastic when its entries sum to `1`. -/
def IsPseudoStochasticVec {m : ℕ} {F : Type*} [AddCommMonoid F] [One F] (v : Fin m → F) : Prop :=
  (∑ i : Fin m, v i) = 1

/-- A vector over an ordered semiring `F` is stochastic when it is nonnegative and sums to `1`. -/
def IsStochasticVec {m : ℕ} {F : Type*} [AddCommMonoid F] [One F] [LE F] (v : Fin m → F) : Prop :=
  (∀ i, (0 : F) ≤ v i) ∧ (∑ i : Fin m, v i) = 1

/-- A matrix is stochastic when every column is a stochastic vector. -/
def IsStochasticMat {m n : ℕ} {F : Type*} [AddCommMonoid F] [One F] [LE F]
    (A : Matrix (Fin m) (Fin n) F) : Prop :=
  IsNonnegMat A ∧ ∀ j, (∑ i : Fin m, A i j) = 1

/-- Existence of a `d`-dimensional nonnegative matrix factorization `M = W * H` over `F`. -/
def HasNMF (F : Type*) [Semiring F] [LE F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (d : ℕ) : Prop :=
  ∃ (W : Matrix (Fin m) (Fin d) F) (H : Matrix (Fin d) (Fin n) F),
    IsNonnegMat W ∧ IsNonnegMat H ∧ W * H = M

/-- Existence of a `d`-dimensional stochastic NMF `M = W * H` over `F`. -/
def HasStochasticNMF (F : Type*) [Semiring F] [LE F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (d : ℕ) : Prop :=
  ∃ (W : Matrix (Fin m) (Fin d) F) (H : Matrix (Fin d) (Fin n) F),
    IsStochasticMat W ∧ IsStochasticMat H ∧ W * H = M

/-- Existence of a `d`-dimensional restricted NMF `M = W * H` over `F`, where every column of `W`
lies in the column span of `M` (so `colSpan(W) = colSpan(M)`). -/
def HasRestrictedNMF (F : Type*) [CommRing F] [LE F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (d : ℕ) : Prop :=
  ∃ (W : Matrix (Fin m) (Fin d) F) (H : Matrix (Fin d) (Fin n) F),
    IsNonnegMat W ∧ IsNonnegMat H ∧ W * H = M ∧
    ∀ k : Fin d, ∃ c : Fin n → F, (fun i => W i k) = M *ᵥ c

/-- Nonnegative rank of `M` over `F`: the minimum inner dimension `d` admitting a `d`-dimensional
NMF over `F`. -/
noncomputable def nonnegRank (F : Type*) [Semiring F] [LE F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) : ℕ :=
  sInf { d : ℕ | HasNMF F M d }

/-- Restricted nonnegative rank of `M` over `F`: the minimum inner dimension `d` admitting a
`d`-dimensional restricted NMF over `F`. -/
noncomputable def restrictedNonnegRank (F : Type*) [CommRing F] [LE F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) : ℕ :=
  sInf { d : ℕ | HasRestrictedNMF F M d }

/-- Every restricted NMF is in particular an unrestricted NMF. -/
theorem hasNMF_of_hasRestrictedNMF {F : Type*} [CommRing F] [LE F] {m n d : ℕ}
    {M : Matrix (Fin m) (Fin n) F} (h : HasRestrictedNMF F M d) : HasNMF F M d := by
  rcases h with ⟨W, H, hW, hH, hmul, _⟩
  exact ⟨W, H, hW, hH, hmul⟩

/-- In a restricted NMF `M = W * H`, the column spaces of `W` and `M` coincide. -/
theorem restrictedNMF_same_colSpan {F : Type*} [CommRing F] [LE F] {m n d : ℕ}
    {M : Matrix (Fin m) (Fin n) F} {W : Matrix (Fin m) (Fin d) F}
    {H : Matrix (Fin d) (Fin n) F} (hmul : W * H = M)
    (hspan : ∀ k : Fin d, ∃ c : Fin n → F, (fun i => W i k) = M *ᵥ c) (v : Fin m → F) :
    (∃ x : Fin d → F, W *ᵥ x = v) ↔ (∃ y : Fin n → F, M *ᵥ y = v) := by
  constructor
  · rintro ⟨x, rfl⟩
    choose c hc using hspan
    refine ⟨fun j => ∑ k : Fin d, x k * c k j, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct]
    have hstep : ∀ k : Fin d, W i k = ∑ j : Fin n, M i j * c k j := fun k => by
      have hk := congrFun (hc k) i
      simpa [Matrix.mulVec, dotProduct] using hk
    calc
      ∑ j : Fin n, M i j * (∑ k : Fin d, x k * c k j)
          = ∑ j : Fin n, ∑ k : Fin d, x k * (M i j * c k j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin d, ∑ j : Fin n, x k * (M i j * c k j) := Finset.sum_comm
      _ = ∑ k : Fin d, x k * (∑ j : Fin n, M i j * c k j) := by
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin d, W i k * x k := by
              refine Finset.sum_congr rfl fun k _ => by rw [← hstep k]; ring
  · rintro ⟨y, rfl⟩
    exact ⟨H *ᵥ y, by rw [Matrix.mulVec_mulVec, hmul]⟩

/-- Any nonnegative `m × n` matrix admits a trivial `m`-dimensional NMF `M = I * M`. -/
theorem hasNMF_self_rows {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : ℕ} {M : Matrix (Fin m) (Fin n) F} (hM : IsNonnegMat M) : HasNMF F M m := by
  refine ⟨(1 : Matrix (Fin m) (Fin m) F), M, ?_, hM, Matrix.one_mul M⟩
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- Exact characterization of `nonnegRank F M = r` from an upper witness and lower bound. -/
theorem nonnegRank_eq_of_bounds {F : Type*} [Semiring F] [LE F] {m n r : ℕ}
    {M : Matrix (Fin m) (Fin n) F} (hup : HasNMF F M r) (hlo : ∀ d < r, ¬ HasNMF F M d) :
    nonnegRank F M = r := by
  unfold nonnegRank
  apply le_antisymm
  · exact Nat.sInf_le hup
  · exact le_csInf ⟨r, hup⟩ fun d hd => by
      by_contra hlt
      exact hlo d (Nat.lt_of_not_ge hlt) hd

/-- Exact characterization of `restrictedNonnegRank F M = r`. -/
theorem restrictedNonnegRank_eq_of_bounds {F : Type*} [CommRing F] [LE F] {m n r : ℕ}
    {M : Matrix (Fin m) (Fin n) F} (hup : HasRestrictedNMF F M r)
    (hlo : ∀ d < r, ¬ HasRestrictedNMF F M d) :
    restrictedNonnegRank F M = r := by
  unfold restrictedNonnegRank
  apply le_antisymm
  · exact Nat.sInf_le hup
  · exact le_csInf ⟨r, hup⟩ fun d hd => by
      by_contra hlt
      exact hlo d (Nat.lt_of_not_ge hlt) hd

/-- **Field-preserving stochastic normalization (Section 2.1; Cohen–Rothblum 1993, Thm. 3.2).**
Every `d`-dimensional NMF `M = W * H` over an ordered field `F` of a stochastic matrix `M`
normalizes to a `d'`-dimensional stochastic NMF over the same field `F` with `d' ≤ d` by
discarding zero columns of `W` and rescaling each positive-sum column to sum `1`. -/
theorem hasStochasticNMF_of_hasNMF {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n d : ℕ} {M : Matrix (Fin m) (Fin n) F}
    (hM : IsStochasticMat M) (hnmf : HasNMF F M d) :
    ∃ d' ≤ d, HasStochasticNMF F M d' := by
  rcases hnmf with ⟨W, H, hW, hH, hmul⟩
  classical
  let s : Fin d → F := fun k => ∑ i : Fin m, W i k
  let S : Finset (Fin d) := Finset.univ.filter fun k => s k ≠ 0
  let d' : ℕ := S.card
  have hd' : d' ≤ d := by
    calc d' = S.card := rfl
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = d := Fintype.card_fin d
  let e : Fin d' ≃ { k : Fin d // k ∈ S } := (Fintype.equivFinOfCardEq (by simp [d'])).symm
  let idx : Fin d' → Fin d := fun k => (e k).1
  have hs_pos : ∀ k : Fin d', (0 : F) < s (idx k) := fun k => by
    have hmem : idx k ∈ S := (e k).2
    have hne : s (idx k) ≠ 0 := (Finset.mem_filter.mp hmem).2
    have hnn : (0 : F) ≤ s (idx k) := Finset.sum_nonneg fun i _ => hW i (idx k)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hzero_col : ∀ k : Fin d, k ∉ S → ∀ i : Fin m, W i k = 0 := fun k hk i => by
    have hs0 : s k = 0 := by
      by_contra hne
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    have hnn : ∀ i' ∈ (Finset.univ : Finset (Fin m)), (0 : F) ≤ W i' k := fun i' _ => hW i' k
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs0 i (Finset.mem_univ i)
  let W' : Matrix (Fin m) (Fin d') F := fun i k => W i (idx k) / s (idx k)
  let H' : Matrix (Fin d') (Fin n) F := fun k j => s (idx k) * H (idx k) j
  have hW'_nn : IsNonnegMat W' := fun i k => div_nonneg (hW i (idx k)) (hs_pos k).le
  have hH'_nn : IsNonnegMat H' := fun k j => mul_nonneg (hs_pos k).le (hH (idx k) j)
  have hW'_sum : ∀ k : Fin d', (∑ i : Fin m, W' i k) = 1 := fun k => by
    simp only [W', div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hs_pos k).ne'
  have hmul' : W' * H' = M := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin d', W' i k * H' k j = W i (idx k) * H (idx k) j := fun k => by
      dsimp only [W', H']
      have hne : s (idx k) ≠ 0 := (hs_pos k).ne'
      rw [div_mul_eq_mul_div, mul_comm (s (idx k)), ← mul_assoc, mul_div_cancel_right₀ _ hne]
    simp_rw [hterm]
    have hsum_e : (∑ k : Fin d', W i (idx k) * H (idx k) j) =
        ∑ k ∈ S, W i k * H k j := by
      rw [← Finset.sum_attach S (fun k => W i k * H k j)]
      exact Fintype.sum_equiv e (fun k => W i (idx k) * H (idx k) j)
        (fun k => W i k.1 * H k.1 j) (fun _ => rfl)
    rw [hsum_e]
    have hsum_full : (∑ k ∈ S, W i k * H k j) = ∑ k : Fin d, W i k * H k j := by
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
      rw [hzero_col k hk i, zero_mul]
    rw [hsum_full, ← Matrix.mul_apply, hmul]
  have hH'_sum : ∀ j : Fin n, (∑ k : Fin d', H' k j) = 1 := fun j => by
    calc
      ∑ k : Fin d', H' k j
          = ∑ k : Fin d', (∑ i : Fin m, W' i k) * H' k j := by
              refine Finset.sum_congr rfl fun k _ => by rw [hW'_sum k, one_mul]
      _ = ∑ k : Fin d', ∑ i : Fin m, W' i k * H' k j := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin m, ∑ k : Fin d', W' i k * H' k j := Finset.sum_comm
      _ = ∑ i : Fin m, (W' * H') i j := by
              refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_apply]
      _ = ∑ i : Fin m, M i j := by rw [hmul']
      _ = 1 := hM.2 j
  exact ⟨d', hd', W', H', ⟨hW'_nn, hW'_sum⟩, ⟨hH'_nn, hH'_sum⟩, hmul'⟩

/-- Lifting a matrix over `ℚ` entrywise to `ℝ`. -/
def ratMatToReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (A i j : ℝ)

/-- Entrywise rationality predicate for a real matrix. -/
def IsRatMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ q : ℚ, A i j = (q : ℝ)

/-- Lifting a stochastic NMF over `ℚ` to `ℝ` preserves stochasticity, multiplication, and
entrywise rationality of both factors. -/
theorem lift_rat_stochasticNMF {m n d : ℕ} {M : Matrix (Fin m) (Fin n) ℚ}
    (h : HasStochasticNMF ℚ M d) :
    ∃ (L : Matrix (Fin m) (Fin d) ℝ) (R : Matrix (Fin d) (Fin n) ℝ),
      IsStochasticMat L ∧ IsStochasticMat R ∧ L * R = ratMatToReal M ∧ IsRatMat L ∧ IsRatMat R := by
  rcases h with ⟨W, H, ⟨hWnn, hWsum⟩, ⟨hHnn, hHsum⟩, hmul⟩
  refine ⟨ratMatToReal W, ratMatToReal H, ?_, ?_, ?_,
    fun i j => ⟨W i j, rfl⟩, fun i j => ⟨H i j, rfl⟩⟩
  · refine ⟨fun i j => Rat.cast_nonneg.mpr (hWnn i j), fun j => ?_⟩
    simp only [ratMatToReal, ← Rat.cast_sum, hWsum j, Rat.cast_one]
  · refine ⟨fun i j => Rat.cast_nonneg.mpr (hHnn i j), fun j => ?_⟩
    simp only [ratMatToReal, ← Rat.cast_sum, hHsum j, Rat.cast_one]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [ratMatToReal, ← Rat.cast_mul, ← Rat.cast_sum]
    have hmul_ij := congrFun (congrFun hmul i) j
    rw [Matrix.mul_apply] at hmul_ij
    rw [hmul_ij]

/-- Elementary inline proof that `√2` is irrational (`∀ q : ℚ, (q : ℝ) ≠ √2`). -/
theorem irrational_sqrt_two_direct (q : ℚ) : (q : ℝ) ≠ Real.sqrt 2 := by
  intro hq
  have hsqR : ((q : ℝ) ^ 2) = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqQ : q ^ 2 = 2 := by exact_mod_cast hsqR
  have hnum_den : (q.num : ℚ) = q * (q.den : ℚ) := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    field_simp [hden0] at hnd
    linarith
  have hnum_sqQ : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [hnum_den]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = 2 * (q.den : ℚ) ^ 2 := by rw [hsqQ]
  have hnum_sqZ : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum_sqQ
  have hnum_sqN : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h := congrArg Int.natAbs hnum_sqZ
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  have h2_dvd_num2 : 2 ∣ q.num.natAbs ^ 2 := ⟨q.den ^ 2, hnum_sqN⟩
  have h2_dvd_num : 2 ∣ q.num.natAbs := by
    rcases Nat.even_or_odd q.num.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      rcases h2_dvd_num2 with ⟨m, hm⟩
      rw [hk] at hm
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      omega
  rcases h2_dvd_num with ⟨a, ha⟩
  have hden2 : q.den ^ 2 = 2 * a ^ 2 := by
    rw [ha] at hnum_sqN
    have : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    omega
  have h2_dvd_den : 2 ∣ q.den := by
    rcases Nat.even_or_odd q.den with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      rw [hk] at hden2
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      omega
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd1 : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨a, ha⟩ h2_dvd_den
  rw [hcop.gcd_eq_one] at hdvd1
  omega

/-- Elementary rational bounds `141 / 100 < √2` and `√2 < 142 / 100` (and sharper `57 / 40 > √2`,
`7 / 5 < √2`) used throughout the geometric proofs. -/
theorem sqrt_two_bounds :
    (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (57 / 40 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-! ## Section 2: Exact Matrices `M'`, `W_ε`, `M`, `W`, `H'`, `H_ε` and Exact `ℚ(√2)` Arithmetic -/

/-- Exact element `a + b * √2` of `ℚ(√2)` for exact symbolic verification of `W`, `H'`, `H_ε`. -/
structure Q2 where
  -- Rational part `a`.
  a : ℚ
  -- Coefficient `b` of `√2`.
  b : ℚ
  deriving DecidableEq

/-- Real evaluation `a + b * √2` of a `Q2` element. -/
noncomputable def Q2.eval (x : Q2) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

/-- Addition in `ℚ(√2)`. -/
def Q2.add (x y : Q2) : Q2 := ⟨x.a + y.a, x.b + y.b⟩

/-- Multiplication in `ℚ(√2)`. -/
def Q2.mul (x y : Q2) : Q2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Embedding of `ℚ` into `Q2`. -/
def Q2.ofRat (q : ℚ) : Q2 := ⟨q, 0⟩

/-- `Q2.eval` preserves addition. -/
theorem Q2.eval_add (x y : Q2) : (Q2.add x y).eval = x.eval + y.eval := by
  simp only [Q2.eval, Q2.add, Rat.cast_add]; ring

/-- `Q2.eval` preserves multiplication using `(√2)^2 = 2`. -/
theorem Q2.eval_mul (x y : Q2) : (Q2.mul x y).eval = x.eval * y.eval := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Q2.eval, Q2.mul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  calc
    ((x.a : ℝ) * (y.a : ℝ) + 2 * (x.b : ℝ) * (y.b : ℝ)) +
        ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt 2
        = ((x.a : ℝ) * (y.a : ℝ) + (x.b : ℝ) * (y.b : ℝ) * (Real.sqrt 2 * Real.sqrt 2)) +
            ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt 2 := by rw [hsq]; ring
    _ = ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2) := by ring

/-- `Q2.eval` of a rational embedding is the rational cast. -/
theorem Q2.eval_ofRat (q : ℚ) : (Q2.ofRat q).eval = (q : ℝ) := by
  simp [Q2.eval, Q2.ofRat]

/-- Nonnegativity criterion in `ℚ(√2)`: `a + b√2 ≥ 0` holds whenever either both `a, b ≥ 0`,
or `a ≥ 0 ∧ 2 b^2 ≤ a^2`, or `b ≥ 0 ∧ a^2 ≤ 2 b^2`. -/
theorem Q2.eval_nonneg_of_cases (x : Q2)
    (h : (0 ≤ x.a ∧ 0 ≤ x.b) ∨ (0 ≤ x.a ∧ 2 * x.b ^ 2 ≤ x.a ^ 2) ∨
      (0 ≤ x.b ∧ x.a ^ 2 ≤ 2 * x.b ^ 2)) :
    0 ≤ x.eval := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold Q2.eval
  rcases h with ⟨ha, hb⟩ | ⟨ha, hle⟩ | ⟨hb, hle⟩
  · have haR : (0 : ℝ) ≤ (x.a : ℝ) := Rat.cast_nonneg.mpr ha
    have hbR : (0 : ℝ) ≤ (x.b : ℝ) := Rat.cast_nonneg.mpr hb
    nlinarith
  · have haR : (0 : ℝ) ≤ (x.a : ℝ) := Rat.cast_nonneg.mpr ha
    have hleR : 2 * (x.b : ℝ) ^ 2 ≤ (x.a : ℝ) ^ 2 := by exact_mod_cast hle
    nlinarith
  · have hbR : (0 : ℝ) ≤ (x.b : ℝ) := Rat.cast_nonneg.mpr hb
    have hleR : (x.a : ℝ) ^ 2 ≤ 2 * (x.b : ℝ) ^ 2 := by exact_mod_cast hle
    have hprod_nn : 0 ≤ (x.b : ℝ) * Real.sqrt 2 := mul_nonneg hbR hs0
    have hsq_b : ((x.b : ℝ) * Real.sqrt 2) ^ 2 = 2 * (x.b : ℝ) ^ 2 := by
      rw [mul_pow, hsq]; ring
    nlinarith

/-- The `6 × 6` rational stochastic matrix `M'` from Theorem 2 of CKMSW (2017). -/
def matM' : Matrix (Fin 6) (Fin 6) ℚ :=
  !![5 / 44, 5 / 11, 85 / 121, 0,      0,       0;
     0,      0,      0,        2 / 11, 3 / 11,  7 / 33;
     1 / 11, 1 / 44, 2 / 121,  1 / 44, 15 / 88, 17 / 88;
     1 / 44, 1 / 44, 8 / 121,  1 / 44, 19 / 88, 5 / 24;
     3 / 11, 3 / 11, 12 / 121, 8 / 11, 2 / 11,  2 / 33;
     1 / 2,  5 / 22, 14 / 121, 1 / 22, 7 / 44,  43 / 132]

/-- The `6 × 5` rational stochastic perturbation matrix `W_ε` from Theorem 2 of CKMSW (2017). -/
def matWeps : Matrix (Fin 6) (Fin 5) ℚ :=
  !![0,              133 / 165,    640 / 2233,    0,              0;
     1 / 111540,     0,            0,             17209 / 58047,  997 / 5082;
     114721 / 892320, 1 / 146850,  17 / 506,      385 / 1759,     2921 / 203280;
     47 / 1248,      413 / 5874,   1 / 102718,    2915 / 10554,   4381 / 203280;
     36 / 169,       22 / 267,     18674 / 51359, 1 / 116094,     3252 / 4235;
     276953 / 446160, 1009 / 24475, 16239 / 51359, 1100 / 5277,   1 / 101640]

/-- The `6 × 11` rational stochastic matrix `M = [M' | W_ε]` from Theorem 2 of CKMSW (2017). -/
def matM : Matrix (Fin 6) (Fin 11) ℚ :=
  fun i j =>
    if h : j.val < 6 then matM' i ⟨j.val, h⟩
    else matWeps i ⟨j.val - 6, by omega⟩

/-- Real lift `matMReal : Matrix (Fin 6) (Fin 11) ℝ` of `matM`. -/
def matMReal : Matrix (Fin 6) (Fin 11) ℝ := ratMatToReal matM

/-- Real lift `matM'Real : Matrix (Fin 6) (Fin 6) ℝ` of `matM'`. -/
def matM'Real : Matrix (Fin 6) (Fin 6) ℝ := ratMatToReal matM'

/-- Real lift `matWepsReal : Matrix (Fin 6) (Fin 5) ℝ` of `matWeps`. -/
def matWepsReal : Matrix (Fin 6) (Fin 5) ℝ := ratMatToReal matWeps

/-- Exact `ℚ(√2)` representation of the `6 × 5` left factor `W` from Equation (1). -/
def matWQ2 : Matrix (Fin 6) (Fin 5) Q2 :=
  !![⟨0, 0⟩,        ⟨5 / 7, 5 / 77⟩,    ⟨15 / 77, 5 / 77⟩,  ⟨0, 0⟩,            ⟨0, 0⟩;
     ⟨0, 0⟩,        ⟨0, 0⟩,             ⟨0, 0⟩,             ⟨20 / 77, 2 / 77⟩, ⟨48 / 187, -8 / 187⟩;
     ⟨0, 1 / 11⟩,   ⟨0, 0⟩,             ⟨4 / 77, -1 / 77⟩,  ⟨3 / 14, 1 / 308⟩, ⟨14 / 187, -8 / 187⟩;
     ⟨-1 / 11, 1 / 11⟩, ⟨4 / 77, 1 / 77⟩, ⟨0, 0⟩,           ⟨39 / 154, 5 / 308⟩, ⟨21 / 187, -12 / 187⟩;
     ⟨8 / 11, -4 / 11⟩, ⟨12 / 77, -4 / 77⟩, ⟨4 / 11, 0⟩,    ⟨0, 0⟩,            ⟨104 / 187, 28 / 187⟩;
     ⟨4 / 11, 2 / 11⟩,  ⟨6 / 77, -2 / 77⟩,  ⟨30 / 77, -4 / 77⟩, ⟨3 / 11, -1 / 22⟩, ⟨0, 0⟩]

/-- Exact `ℚ(√2)` representation of the `5 × 6` right factor `H'` for `M' = W * H'`. -/
def matH'Q2 : Matrix (Fin 5) (Fin 6) Q2 :=
  !![⟨1 / 4, 1 / 4⟩, ⟨0, 0⟩,           ⟨0, 1 / 11⟩,     ⟨1 / 4, -1 / 8⟩, ⟨0, 0⟩,          ⟨1 / 6, 1 / 12⟩;
     ⟨0, 0⟩,         ⟨1 / 2, -1 / 8⟩,  ⟨1, -1 / 11⟩,    ⟨0, 0⟩,          ⟨0, 0⟩,          ⟨0, 0⟩;
     ⟨3 / 4, -1 / 4⟩, ⟨1 / 2, 1 / 8⟩,  ⟨0, 0⟩,          ⟨0, 0⟩,          ⟨0, 0⟩,          ⟨0, 0⟩;
     ⟨0, 0⟩,         ⟨0, 0⟩,           ⟨0, 0⟩,          ⟨0, 0⟩,          ⟨21 / 34, 7 / 68⟩, ⟨5 / 6, -1 / 12⟩;
     ⟨0, 0⟩,         ⟨0, 0⟩,           ⟨0, 0⟩,          ⟨3 / 4, 1 / 8⟩,  ⟨13 / 34, -7 / 68⟩, ⟨0, 0⟩]

/-- Exact `ℚ(√2)` representation of the `5 × 5` right factor `H_ε` for `W_ε = W * H_ε`. -/
def matHepsQ2 : Matrix (Fin 5) (Fin 5) Q2 :=
  !![⟨30419 / 40560, 28679 / 162240⟩,
       ⟨-2728 / 46725, 5791 / 140175⟩,
       ⟨2741 / 98049, -642 / 32683⟩,
       ⟨-689 / 10554, 15595 / 337728⟩,
       ⟨389 / 1848, -5501 / 36960⟩;
     ⟨0, 0⟩,
       ⟨163318 / 140175, -7277 / 62300⟩,
       ⟨5958 / 32683, -50543 / 392196⟩,
       ⟨0, 0⟩,
       ⟨0, 0⟩;
     ⟨0, 0⟩,
       ⟨-2137 / 20025, 6047 / 80100⟩,
       ⟨11062 / 14007, 8321 / 56028⟩,
       ⟨0, 0⟩,
       ⟨0, 0⟩;
     ⟨7443 / 8840, -51313 / 86190⟩,
       ⟨0, 0⟩,
       ⟨0, 0⟩,
       ⟨148897 / 179418, 172627 / 1435344⟩,
       ⟨-1741 / 26180, 1847 / 39270⟩;
     ⟨-408157 / 689520, 1154473 / 2758080⟩,
       ⟨0, 0⟩,
       ⟨0, 0⟩,
       ⟨7039 / 29903, -318541 / 1913792⟩,
       ⟨134461 / 157080, 1163 / 11424⟩]

/-- Combined `5 × 11` right factor `[H' | H_ε]` in `ℚ(√2)`. -/
def matHQ2 : Matrix (Fin 5) (Fin 11) Q2 :=
  fun i j =>
    if h : j.val < 6 then matH'Q2 i ⟨j.val, h⟩
    else matHepsQ2 i ⟨j.val - 6, by omega⟩

/-- The real `6 × 5` matrix `W` from Equation (1). -/
noncomputable def matW : Matrix (Fin 6) (Fin 5) ℝ := fun i j => (matWQ2 i j).eval

/-- The real `5 × 6` matrix `H'`. -/
noncomputable def matH' : Matrix (Fin 5) (Fin 6) ℝ := fun i j => (matH'Q2 i j).eval

/-- The real `5 × 5` matrix `H_ε`. -/
noncomputable def matHeps : Matrix (Fin 5) (Fin 5) ℝ := fun i j => (matHepsQ2 i j).eval

/-- The real `5 × 11` matrix `H = [H' | H_ε]` from Equation (2). -/
noncomputable def matH : Matrix (Fin 5) (Fin 11) ℝ := fun i j => (matHQ2 i j).eval

/-- `matM'` is a stochastic rational matrix. -/
theorem matM'_stochastic : IsStochasticMat matM' := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [matM'] <;> norm_num
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_six, matM'] <;> norm_num

/-- `matWeps` is a stochastic rational matrix. -/
theorem matWeps_stochastic : IsStochasticMat matWeps := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [matWeps] <;> norm_num
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_six, matWeps] <;> norm_num

/-- `matM = [M' | W_ε]` is a stochastic rational matrix. -/
theorem matM_stochastic : IsStochasticMat matM := by
  constructor
  · intro i j
    unfold matM
    split_ifs with h
    · exact matM'_stochastic.1 i ⟨j.val, h⟩
    · exact matWeps_stochastic.1 i ⟨j.val - 6, by omega⟩
  · intro j
    unfold matM
    split_ifs with h
    · exact matM'_stochastic.2 ⟨j.val, h⟩
    · exact matWeps_stochastic.2 ⟨j.val - 6, by omega⟩

/-- `matMReal` is a stochastic real matrix. -/
theorem matMReal_stochastic : IsStochasticMat matMReal := by
  refine ⟨fun i j => Rat.cast_nonneg.mpr (matM_stochastic.1 i j), fun j => ?_⟩
  simp only [matMReal, ratMatToReal, ← Rat.cast_sum, matM_stochastic.2 j, Rat.cast_one]

/-- `matW` is a stochastic real matrix. -/
theorem matW_stochastic : IsStochasticMat matW := by
  constructor
  · intro i j
    apply Q2.eval_nonneg_of_cases
    fin_cases i <;> fin_cases j <;> simp [matWQ2] <;> norm_num
  · intro j
    simp only [Fin.sum_univ_six, matW, Q2.eval]
    fin_cases j <;> simp [matWQ2] <;> ring

/-- `matH'` is a stochastic real matrix. -/
theorem matH'_stochastic : IsStochasticMat matH' := by
  constructor
  · intro i j
    apply Q2.eval_nonneg_of_cases
    fin_cases i <;> fin_cases j <;> simp [matH'Q2] <;> norm_num
  · intro j
    simp only [Fin.sum_univ_five, matH', Q2.eval]
    fin_cases j <;> simp [matH'Q2] <;> ring

/-- `matHeps` is a stochastic real matrix. -/
theorem matHeps_stochastic : IsStochasticMat matHeps := by
  constructor
  · intro i j
    apply Q2.eval_nonneg_of_cases
    fin_cases i <;> fin_cases j <;> simp [matHepsQ2] <;> norm_num
  · intro j
    simp only [Fin.sum_univ_five, matHeps, Q2.eval]
    fin_cases j <;> simp [matHepsQ2] <;> ring

/-- `matH = [H' | H_ε]` is a stochastic real matrix. -/
theorem matH_stochastic : IsStochasticMat matH := by
  constructor
  · intro i j
    unfold matH matHQ2
    split_ifs with h
    · exact matH'_stochastic.1 i ⟨j.val, h⟩
    · exact matHeps_stochastic.1 i ⟨j.val - 6, by omega⟩
  · intro j
    unfold matH matHQ2
    split_ifs with h
    · exact matH'_stochastic.2 ⟨j.val, h⟩
    · exact matHeps_stochastic.2 ⟨j.val - 6, by omega⟩

private theorem sum_fin5_q2_eval (f g : Fin 5 → Q2) (r : ℚ)
    (ha : (∑ k : Fin 5, (Q2.mul (f k) (g k)).a) = r)
    (hb : (∑ k : Fin 5, (Q2.mul (f k) (g k)).b) = 0) :
    (∑ k : Fin 5, (f k).eval * (g k).eval) = (r : ℝ) := by
  have h1 : (∑ k : Fin 5, (f k).eval * (g k).eval) =
      (∑ k : Fin 5, ((Q2.mul (f k) (g k)).a : ℝ)) +
        (∑ k : Fin 5, ((Q2.mul (f k) (g k)).b : ℝ)) * Real.sqrt 2 := by
    simp_rw [← Q2.eval_mul, Q2.eval, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [h1, ← Rat.cast_sum, ← Rat.cast_sum, ha, hb]
  simp

/-- Exact identity `W * H' = M'` over `ℝ`. -/
theorem matW_mul_matH'_eq_matM' : matW * matH' = matM'Real := by
  ext i j
  rw [Matrix.mul_apply]
  apply sum_fin5_q2_eval (fun k => matWQ2 i k) (fun k => matH'Q2 k j) (matM' i j)
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, Q2.mul, matWQ2, matH'Q2, matM'] <;>
      norm_num
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, Q2.mul, matWQ2, matH'Q2] <;>
      norm_num

/-- Exact identity `W * H_ε = W_ε` over `ℝ`. -/
theorem matW_mul_matHeps_eq_matWeps : matW * matHeps = matWepsReal := by
  ext i j
  rw [Matrix.mul_apply]
  apply sum_fin5_q2_eval (fun k => matWQ2 i k) (fun k => matHepsQ2 k j) (matWeps i j)
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, Q2.mul, matWQ2, matHepsQ2, matWeps] <;>
      norm_num
  · fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, Q2.mul, matWQ2, matHepsQ2] <;>
      norm_num

/-- Exact identity `W * [H' | H_ε] = [M' | W_ε] = M` over `ℝ` (Equation (2)). -/
theorem matW_mul_matH_eq_matM : matW * matH = matMReal := by
  ext i j
  rw [Matrix.mul_apply]
  unfold matMReal ratMatToReal matM matH matHQ2
  split_ifs with h
  · have := congrFun (congrFun matW_mul_matH'_eq_matM' i) ⟨j.val, h⟩
    simpa [Matrix.mul_apply, matH', matM'Real, ratMatToReal] using this
  · have := congrFun (congrFun matW_mul_matHeps_eq_matWeps i) ⟨j.val - 6, by omega⟩
    simpa [Matrix.mul_apply, matHeps, matWepsReal, ratMatToReal] using this

/-- `M` admits a 5-dimensional stochastic NMF over `ℝ` (hence `rank_+(M; ℝ) ≤ 5`). -/
theorem matM_hasStochasticNMF_five : HasStochasticNMF ℝ matMReal 5 :=
  ⟨matW, matH, matW_stochastic, matH_stochastic, matW_mul_matH_eq_matM⟩

/-- `M` admits a 5-dimensional NMF over `ℝ`. -/
theorem matM_hasNMF_real_five : HasNMF ℝ matMReal 5 :=
  ⟨matW, matH, matW_stochastic.1, matH_stochastic.1, matW_mul_matH_eq_matM⟩

/-- `M` admits a 6-dimensional NMF over `ℚ` (`M = I₆ * M`). -/
theorem matM_hasNMF_rat_six : HasNMF ℚ matM 6 :=
  hasNMF_self_rows matM_stochastic.1

/-- Column 0 of `W` is irrational (specifically `W_{2,0} = √2 / 11 ∉ ℚ`). -/
theorem matW_col0_irrational : ¬ ∃ q : ℚ, matW 2 0 = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hval : matW 2 0 = Real.sqrt 2 / 11 := by
    simp [matW, matWQ2, Q2.eval]; ring
  rw [hval] at hq
  have hs : ((11 * q : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast
    linarith
  exact irrational_sqrt_two_direct (11 * q) hs

/-- Explicit nonzero kernel vector `v ∈ ker(W)` over `ℚ(√2)` certifying `rank(W) ≤ 4 < 5`:
this explains why proving right-factor uniqueness `R = [H' | H_ε]` in Proposition 16 cannot
invoke left-invertibility of `W` and must use row-1/row-2 support restriction. -/
def kerVecWQ2 : Fin 5 → Q2 :=
  ![⟨23 / 4, 3 / 4⟩, ⟨3, 1⟩, ⟨-11, -1⟩, ⟨75 / 17, -81 / 17⟩, ⟨-147 / 68, 273 / 68⟩]

/-- Real evaluation of the explicit kernel vector `kerVecW ∈ ker(W)`. -/
noncomputable def kerVecW : Fin 5 → ℝ := fun j => (kerVecWQ2 j).eval

/-- `kerVecW` is strictly nonzero (`kerVecW 1 = 3 + √2 > 0`). -/
theorem kerVecW_ne_zero : kerVecW ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp only [kerVecW, kerVecWQ2, Matrix.cons_val_one, Matrix.cons_val_zero, Q2.eval,
    Pi.zero_apply] at h1
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  norm_num at h1
  linarith

/-- `matW *ᵥ kerVecW = 0`, establishing that `matW` is not left-invertible (`rank(W) < 5`). -/
theorem matW_mulVec_kerVecW : matW *ᵥ kerVecW = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have h := sum_fin5_q2_eval (fun k => matWQ2 i k) kerVecWQ2 0
    (by fin_cases i <;> simp [Fin.sum_univ_five, Q2.mul, matWQ2, kerVecWQ2] <;> norm_num)
    (by fin_cases i <;> simp [Fin.sum_univ_five, Q2.mul, matWQ2, kerVecWQ2] <;> norm_num)
  simpa [matW, kerVecW] using h

/-! ## Section 3: Affine Parameterization `f(x) = Cx + d`, Polytopes `P, P₀, P₁`, & Restricted NMF -/

/-- The `6 × 3` rational linear matrix `C` of `f(x) = Cx + d` from Section 4.1. -/
def affC : Matrix (Fin 6) (Fin 3) ℚ :=
  !![0,       10 / 11, 0;
     0,       0,       4 / 11;
     -1 / 11, -2 / 11, 1 / 22;
     -1 / 11, 0,       5 / 22;
     4 / 11,  0,       0;
     -2 / 11, -8 / 11, -7 / 11]

/-- The rational offset vector `d ∈ ℚ^6` of `f(x) = Cx + d` from Section 4.1. -/
def affD : Fin 6 → ℚ := ![0, 0, 2 / 11, 1 / 11, 0, 8 / 11]

/-- Rational affine parameterization `f_ℚ(x) = C x + d : ℚ^3 → ℚ^6`. -/
def affFQ (x : Fin 3 → ℚ) : Fin 6 → ℚ := affC *ᵥ x + affD

/-- Real affine parameterization `f(x) = C x + d : ℝ^3 → ℝ^6`. -/
def affF (x : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ratMatToReal affC *ᵥ x + fun i => (affD i : ℝ)

/-- Explicit linear left inverse `invF : ℝ^6 → ℝ^3` of `affF` reading rows `4, 0, 1`. -/
noncomputable def invF (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(11 / 4 : ℝ) * v 4, (11 / 10 : ℝ) * v 0, (11 / 4 : ℝ) * v 1]

/-- `invF` is a left inverse to `affF`. -/
theorem invF_affF (x : Fin 3 → ℝ) : invF (affF x) = x := by
  funext i
  fin_cases i <;>
    simp [invF, affF, ratMatToReal, affC, affD, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The affine map `affF : ℝ^3 → ℝ^6` is injective. -/
theorem affF_injective : Function.Injective affF := by
  intro x y h
  have := congrArg invF h
  rwa [invF_affF, invF_affF] at this

/-- Every point `affF x` is pseudo-stochastic (its 6 entries sum to `1`). -/
theorem affF_sum_eq_one (x : Fin 3 → ℝ) : (∑ i : Fin 6, affF x i) = 1 := by
  simp only [Fin.sum_univ_six, affF, ratMatToReal, affC, affD, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.add_apply]
  norm_num
  ring

/-- `affF` preserves arbitrary affine combinations (any family of weights summing to `1`). -/
theorem affF_affineComb {k : ℕ} (w : Fin k → ℝ) (hw : (∑ j : Fin k, w j) = 1)
    (pts : Fin k → Fin 3 → ℝ) :
    affF (fun t => ∑ j : Fin k, w j * pts j t) =
      fun i => ∑ j : Fin k, w j * affF (pts j) i := by
  funext i
  simp only [affF, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  calc
    ratMatToReal affC i 0 * (∑ j : Fin k, w j * pts j 0) +
        ratMatToReal affC i 1 * (∑ j : Fin k, w j * pts j 1) +
        ratMatToReal affC i 2 * (∑ j : Fin k, w j * pts j 2) + (affD i : ℝ)
        = (∑ j : Fin k, w j * (ratMatToReal affC i 0 * pts j 0 +
            ratMatToReal affC i 1 * pts j 1 + ratMatToReal affC i 2 * pts j 2)) +
          (∑ j : Fin k, w j) * (affD i : ℝ) := by
            rw [hw, one_mul]
            congr 1
            simp only [Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin k, w j * (ratMatToReal affC i 0 * pts j 0 +
          ratMatToReal affC i 1 * pts j 1 + ratMatToReal affC i 2 * pts j 2 + (affD i : ℝ)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring

/-- The six rational interior points `r₁, ..., r₆ ∈ ℚ^3` from Section 4.1. -/
def rPts : Fin 6 → Fin 3 → ℚ :=
  ![![3 / 4, 1 / 8, 0],
    ![3 / 4, 1 / 2, 0],
    ![3 / 11, 17 / 22, 0],
    ![2, 0, 1 / 2],
    ![1 / 2, 0, 3 / 4],
    ![1 / 6, 0, 7 / 12]]

/-- The five rational points `q₁^ε, ..., q₅^ε ∈ ℚ^3` from Section 4.1. -/
def qEpsPts : Fin 5 → Fin 3 → ℚ :=
  ![![99 / 169, 0, 1 / 40560],
    ![121 / 534, 133 / 150, 0],
    ![9337 / 9338, 64 / 203, 0],
    ![1 / 42216, 0, 17209 / 21108],
    ![813 / 385, 0, 997 / 1848]]

/-- Exact `ℚ(√2)` coordinates of `q₁*, ..., q₅* ∈ ℝ^3` from Section 4.1. -/
def qStarPtsQ2 : Fin 5 → Fin 3 → Q2 :=
  ![![⟨2, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨3 / 7, -1 / 7⟩, ⟨11 / 14, 1 / 14⟩, ⟨0, 0⟩],
    ![⟨1, 0⟩, ⟨3 / 14, 1 / 14⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨10 / 14, 1 / 14⟩],
    ![⟨26 / 17, 7 / 17⟩, ⟨0, 0⟩, ⟨12 / 17, -2 / 17⟩]]

/-- Real coordinates of `q₁*, ..., q₅* ∈ ℝ^3`. -/
noncomputable def qStarPts (j : Fin 5) : Fin 3 → ℝ := fun t => (qStarPtsQ2 j t).eval

/-- `affFQ (rPts j)` equals column `j` of `matM'`. -/
theorem affFQ_rPts (j : Fin 6) (i : Fin 6) : affFQ (rPts j) i = matM' i j := by
  fin_cases j <;> fin_cases i <;> simp [affFQ, affC, affD, rPts, matM'] <;> norm_num

/-- `affF` maps `rPts j` to column `j` of `matM'Real`. -/
theorem affF_rPts (j : Fin 6) (i : Fin 6) :
    affF (fun t => (rPts j t : ℝ)) i = matM'Real i j := by
  have h := congrArg ((↑) : ℚ → ℝ) (affFQ_rPts j i)
  simpa [affFQ, affF, ratMatToReal, matM'Real, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h

/-- `affFQ (qEpsPts j)` equals column `j` of `matWeps`. -/
theorem affFQ_qEpsPts (j : Fin 5) (i : Fin 6) : affFQ (qEpsPts j) i = matWeps i j := by
  fin_cases j <;> fin_cases i <;> simp [affFQ, affC, affD, qEpsPts, matWeps] <;> norm_num

/-- `affF` maps `qEpsPts j` to column `j` of `matWepsReal`. -/
theorem affF_qEpsPts (j : Fin 5) (i : Fin 6) :
    affF (fun t => (qEpsPts j t : ℝ)) i = matWepsReal i j := by
  have h := congrArg ((↑) : ℚ → ℝ) (affFQ_qEpsPts j i)
  simpa [affFQ, affF, ratMatToReal, matWepsReal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    using h

/-- `affF` maps `qStarPts j` to column `j` of `matW`. -/
theorem affF_qStarPts (j : Fin 5) (i : Fin 6) : affF (qStarPts j) i = matW i j := by
  fin_cases j <;> fin_cases i <;>
    simp [affF, ratMatToReal, affC, affD, qStarPts, qStarPtsQ2, matW, matWQ2, Q2.eval,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The 3D polytope `P = { x ∈ ℝ^3 | f(x) ≥ 0 }` from Section 4.1. -/
def polyP : Set (Fin 3 → ℝ) := { x | ∀ i : Fin 6, 0 ≤ affF x i }

/-- The rational 3D polytope `P_ℚ = { x ∈ ℚ^3 | C x + d ≥ 0 }`. -/
def polyPQ : Set (Fin 3 → ℚ) := { x | ∀ i : Fin 6, 0 ≤ affFQ x i }

/-- Planar face `P₀ = { (x, y) ∈ ℝ^2 | (x, y, 0) ∈ P }` on the `xy`-plane. -/
def polyP0 : Set (ℝ × ℝ) := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 ∧ p.1 + 2 * p.2 ≤ 2 }

/-- Planar face `P₁ = { (x, z) ∈ ℝ^2 | (x, 0, z) ∈ P }` on the `xz`-plane. -/
def polyP1 : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 2 * p.1 - 5 * p.2 ≤ 2 ∧ 2 * p.1 + 7 * p.2 ≤ 8 }

/-- Anchor to `PNP.RationalPolyhedronBitSizeCore`: `polyPQ` is a rational polyhedron in `ℚ^3`. -/
theorem polyPQ_isRationalPolyhedron :
    PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron polyPQ := by
  refine ⟨6, -affC, affD, ?_⟩
  ext x
  simp only [polyPQ, affFQ, Set.mem_ofPred_eq, Pi.le_def, Matrix.neg_mulVec, Pi.neg_apply,
    Pi.add_apply]
  constructor
  · intro h i; linarith [h i]
  · intro h i; linarith [h i]

/-- Exact characterization: `(x, y, 0) ∈ polyP ↔ (x, y) ∈ polyP0`. -/
theorem mem_polyP_xy_iff (p : ℝ × ℝ) :
    (![p.1, p.2, 0] : Fin 3 → ℝ) ∈ polyP ↔ p ∈ polyP0 := by
  simp only [polyP, polyP0, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h 0; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp only [affF, ratMatToReal, affC, affD, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.add_apply] at h0 h2 h3 h4
    norm_num at h0 h2 h3 h4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hy0, hx1, hxy⟩ i
    fin_cases i <;>
      simp only [affF, ratMatToReal, affC, affD, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Pi.add_apply] <;>
      norm_num <;> linarith

/-- Exact characterization: `(x, 0, z) ∈ polyP ↔ (x, z) ∈ polyP1`. -/
theorem mem_polyP_xz_iff (p : ℝ × ℝ) :
    (![p.1, 0, p.2] : Fin 3 → ℝ) ∈ polyP ↔ p ∈ polyP1 := by
  simp only [polyP, polyP1, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 := h 1; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp only [affF, ratMatToReal, affC, affD, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.add_apply] at h1 h3 h4 h5
    norm_num at h1 h3 h4 h5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hz0, h1, h2⟩ i
    fin_cases i <;>
      simp only [affF, ratMatToReal, affC, affD, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Pi.add_apply] <;>
      norm_num <;> linarith

/-- Planar coordinates of `r₁, r₂, r₃` in the `xy`-plane (`P₀`). -/
noncomputable def r1_2d : ℝ × ℝ := (3 / 4, 1 / 8)

/-- Planar coordinates of `r₂` in `P₀`. -/
noncomputable def r2_2d : ℝ × ℝ := (3 / 4, 1 / 2)

/-- Planar coordinates of `r₃` in `P₀`. -/
noncomputable def r3_2d : ℝ × ℝ := (3 / 11, 17 / 22)

/-- Planar coordinates of `r₄` in the `xz`-plane (`P₁`). -/
noncomputable def r4_2d : ℝ × ℝ := (2, 1 / 2)

/-- Planar coordinates of `r₅` in `P₁`. -/
noncomputable def r5_2d : ℝ × ℝ := (1 / 2, 3 / 4)

/-- Planar coordinates of `r₆` in `P₁`. -/
noncomputable def r6_2d : ℝ × ℝ := (1 / 6, 7 / 12)

/-- Planar orientation determinant `det [[a.1, b.1, c.1], [a.2, b.2, c.2], [1, 1, 1]]`
matching `∆` in Section 2.2 of CKMSW (2017). -/
def orientDet (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Homogeneous `3 × 3` matrix whose columns are `(p_j.1, p_j.2, 1)`. -/
def homMat3 (p : Fin 3 → ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(p 0).1, (p 1).1, (p 2).1;
     (p 0).2, (p 1).2, (p 2).2;
     1,       1,       1]

/-- The determinant of `homMat3 p` equals `orientDet (p 0) (p 1) (p 2)`. -/
theorem det_homMat3 (p : Fin 3 → ℝ × ℝ) :
    (homMat3 p).det = orientDet (p 0) (p 1) (p 2) := by
  rw [Matrix.det_fin_three]
  simp [homMat3, orientDet]
  ring

/-- Non-degeneracy of `△ r₁ r₂ r₃` (`orientDet r₁ r₂ r₃ = 63 / 352 ≠ 0`). -/
theorem orientDet_r123 : orientDet r1_2d r2_2d r3_2d = 63 / 352 := by
  simp [orientDet, r1_2d, r2_2d, r3_2d]; norm_num

/-- Non-degeneracy of `△ r₄ r₅ r₆` (`orientDet r₄ r₅ r₆ = 1 / 3 ≠ 0`). -/
theorem orientDet_r456 : orientDet r4_2d r5_2d r6_2d = 1 / 3 := by
  simp [orientDet, r4_2d, r5_2d, r6_2d]; norm_num

/-- Projection from `ℝ^6` to the `xy`-plane matching `invF` on rows `4` and `0`. -/
noncomputable def proj0 (v : Fin 6 → ℝ) : ℝ × ℝ := ((11 / 4 : ℝ) * v 4, (11 / 10 : ℝ) * v 0)

/-- Projection from `ℝ^6` to the `xz`-plane matching `invF` on rows `4` and `1`. -/
noncomputable def proj1 (v : Fin 6 → ℝ) : ℝ × ℝ := ((11 / 4 : ℝ) * v 4, (11 / 4 : ℝ) * v 1)

/-- `proj0` sends `M'_{:,0..2}` to `r₁, r₂, r₃`. -/
theorem proj0_matM' :
    proj0 (fun i => matM'Real i 0) = r1_2d ∧
    proj0 (fun i => matM'Real i 1) = r2_2d ∧
    proj0 (fun i => matM'Real i 2) = r3_2d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext <;> simp [proj0, matM'Real, ratMatToReal, matM', r1_2d, r2_2d, r3_2d] <;> norm_num

/-- `proj1` sends `M'_{:,3..5}` to `r₄, r₅, r₆`. -/
theorem proj1_matM' :
    proj1 (fun i => matM'Real i 3) = r4_2d ∧
    proj1 (fun i => matM'Real i 4) = r5_2d ∧
    proj1 (fun i => matM'Real i 5) = r6_2d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext <;> simp [proj1, matM'Real, ratMatToReal, matM', r4_2d, r5_2d, r6_2d] <;> norm_num

/-- **Affine-span inversion lemma for `P₀` (`V₀`):** if three stochastic vectors `L₀, L₁, L₂ ∈ ℝ_+^6`
cover `M'_{:,0}, M'_{:,1}, M'_{:,2}` via a `3 × 3` stochastic matrix `R₀`, then `R₀` is invertible,
each `L_k = affF (q_k.1, q_k.2, 0)` with `q_k = proj0 L_k ∈ polyP0`, `orientDet q₀ q₁ q₂ ≠ 0`,
and `r_j = ∑_k R₀ k j • q_k` for `j ∈ {0, 1, 2}`. -/
theorem affineSpan_P0_of_cover (L : Matrix (Fin 6) (Fin 3) ℝ) (R0 : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsStochasticMat L) (hR0 : IsStochasticMat R0)
    (hcov : ∀ i : Fin 6, ∀ c : Fin 3, (L * R0) i c = matM'Real i ⟨c.val, by omega⟩) :
    R0.det ≠ 0 ∧
    orientDet (proj0 (fun i => L i 0)) (proj0 (fun i => L i 1)) (proj0 (fun i => L i 2)) ≠ 0 ∧
    (∀ k : Fin 3,
      (fun i => L i k) = affF ![((proj0 (fun i => L i k)).1), ((proj0 (fun i => L i k)).2), 0] ∧
      proj0 (fun i => L i k) ∈ polyP0) ∧
    (∀ c : Fin 3,
      (∑ k : Fin 3, R0 k c * (proj0 (fun i => L i k)).1) =
        ((![r1_2d, r2_2d, r3_2d] : Fin 3 → ℝ × ℝ) c).1 ∧
      (∑ k : Fin 3, R0 k c * (proj0 (fun i => L i k)).2) =
        ((![r1_2d, r2_2d, r3_2d] : Fin 3 → ℝ × ℝ) c).2) := by
  let q : Fin 3 → ℝ × ℝ := fun k => proj0 (fun i => L i k)
  let r : Fin 3 → ℝ × ℝ := ![r1_2d, r2_2d, r3_2d]
  have hhom : homMat3 q * R0 = homMat3 r := by
    ext row col
    rw [Matrix.mul_apply]
    fin_cases row
    · have h4 := hcov 4 col
      rw [Matrix.mul_apply] at h4
      have hmul : (∑ k : Fin 3, ((11 / 4 : ℝ) * L 4 k) * R0 k col) =
          (11 / 4 : ℝ) * matM'Real 4 ⟨col.val, by omega⟩ := by
        rw [← h4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hr : (11 / 4 : ℝ) * matM'Real 4 ⟨col.val, by omega⟩ = (r col).1 := by
        fin_cases col <;> norm_num [r, r1_2d, r2_2d, r3_2d, matM'Real, ratMatToReal, matM']
      have htot := hmul.trans hr
      fin_cases col <;> simpa [homMat3, q, proj0, Fin.sum_univ_three] using htot
    · have h0 := hcov 0 col
      rw [Matrix.mul_apply] at h0
      have hmul : (∑ k : Fin 3, ((11 / 10 : ℝ) * L 0 k) * R0 k col) =
          (11 / 10 : ℝ) * matM'Real 0 ⟨col.val, by omega⟩ := by
        rw [← h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hr : (11 / 10 : ℝ) * matM'Real 0 ⟨col.val, by omega⟩ = (r col).2 := by
        fin_cases col <;> simp [r, r1_2d, r2_2d, r3_2d, matM'Real, ratMatToReal, matM'] <;> norm_num
      have htot := hmul.trans hr
      fin_cases col <;> simpa [homMat3, q, proj0, Fin.sum_univ_three] using htot
    · have hs := hR0.2 col
      fin_cases col <;> simpa [homMat3, Fin.sum_univ_three] using hs
  have hdet_mul : orientDet (q 0) (q 1) (q 2) * R0.det = 63 / 352 := by
    have h := congrArg Matrix.det hhom
    rw [Matrix.det_mul, det_homMat3, det_homMat3] at h
    simpa [r, orientDet_r123] using h
  have hR0_det : R0.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet_mul; norm_num at hdet_mul
  have hq_det : orientDet (q 0) (q 1) (q 2) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet_mul; norm_num at hdet_mul
  have hinv : R0 * R0⁻¹ = 1 := Matrix.mul_nonsing_inv R0 (isUnit_iff_ne_zero.mpr hR0_det)
  have hinv_col_sum : ∀ k : Fin 3, (∑ c : Fin 3, R0⁻¹ c k) = 1 := fun k => by
    calc
      ∑ c : Fin 3, R0⁻¹ c k
          = ∑ c : Fin 3, (∑ t : Fin 3, R0 t c) * R0⁻¹ c k := by
              refine Finset.sum_congr rfl fun c _ => by rw [hR0.2 c, one_mul]
      _ = ∑ c : Fin 3, ∑ t : Fin 3, R0 t c * R0⁻¹ c k := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
      _ = ∑ t : Fin 3, ∑ c : Fin 3, R0 t c * R0⁻¹ c k := Finset.sum_comm
      _ = ∑ t : Fin 3, (R0 * R0⁻¹) t k := by
              refine Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_apply]
      _ = ∑ t : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) t k := by rw [hinv]
      _ = 1 := by simp [Matrix.one_apply]
  let M3 : Matrix (Fin 6) (Fin 3) ℝ := fun i c => matM'Real i ⟨c.val, by omega⟩
  have hLM : L * R0 = M3 := by ext i c; exact hcov i c
  have hL_eq : L = M3 * R0⁻¹ := by
    calc L = L * (1 : Matrix (Fin 3) (Fin 3) ℝ) := (Matrix.mul_one L).symm
      _ = L * (R0 * R0⁻¹) := by rw [hinv]
      _ = (L * R0) * R0⁻¹ := (Matrix.mul_assoc L R0 R0⁻¹).symm
      _ = M3 * R0⁻¹ := by rw [hLM]
  have hL_aff : ∀ k : Fin 3,
      (fun i => L i k) = affF ![(q k).1, (q k).2, 0] ∧ q k ∈ polyP0 := fun k => by
    let p : Fin 3 → ℝ := fun t => ∑ c : Fin 3, R0⁻¹ c k * (rPts ⟨c.val, by omega⟩ t : ℝ)
    have hL_p : (fun i => L i k) = affF p := by
      have hcomb := affF_affineComb (fun c => R0⁻¹ c k) (hinv_col_sum k)
        (fun c t => (rPts ⟨c.val, by omega⟩ t : ℝ))
      rw [hcomb]
      funext i
      have hLik := congrFun (congrFun hL_eq i) k
      rw [Matrix.mul_apply] at hLik
      rw [hLik]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [affF_rPts ⟨c.val, by omega⟩ i]
      simp [M3, mul_comm]
    have hp_eq : p = ![(q k).1, (q k).2, 0] := by
      have hinvL := congrArg invF hL_p
      rw [invF_affF] at hinvL
      have hp2 : p 2 = 0 := by
        simp [p, rPts, Fin.sum_univ_three]
      funext t
      fin_cases t
      · have := congrFun hinvL 0; simpa [invF, q, proj0] using this.symm
      · have := congrFun hinvL 1; simpa [invF, q, proj0] using this.symm
      · exact hp2
    rw [hp_eq] at hL_p
    refine ⟨hL_p, (mem_polyP_xy_iff (q k)).mp ?_⟩
    intro i
    have hnn := hL.1 i k
    have hi := congrFun hL_p i
    linarith
  have hcov_pts : ∀ c : Fin 3,
      (∑ k : Fin 3, R0 k c * (q k).1) = (r c).1 ∧
      (∑ k : Fin 3, R0 k c * (q k).2) = (r c).2 := fun c => by
    constructor
    · have h0 := congrFun (congrFun hhom 0) c
      rw [Matrix.mul_apply] at h0
      fin_cases c <;> simpa [homMat3, Fin.sum_univ_three, mul_comm] using h0
    · have h1 := congrFun (congrFun hhom 1) c
      rw [Matrix.mul_apply] at h1
      fin_cases c <;> simpa [homMat3, Fin.sum_univ_three, mul_comm] using h1
  exact ⟨hR0_det, hq_det, hL_aff, hcov_pts⟩

/-- **Affine-span inversion lemma for `P₁` (`V₁`):** if three stochastic vectors `L₀, L₁, L₂ ∈ ℝ_+^6`
cover `M'_{:,3}, M'_{:,4}, M'_{:,5}` via a `3 × 3` stochastic matrix `R₁`, then `R₁` is invertible,
each `L_k = affF (q_k.1, 0, q_k.2)` with `q_k = proj1 L_k ∈ polyP1`, `orientDet q₀ q₁ q₂ ≠ 0`,
and `r_{j+3} = ∑_k R₁ k j • q_k` for `j ∈ {0, 1, 2}`. -/
theorem affineSpan_P1_of_cover (L : Matrix (Fin 6) (Fin 3) ℝ) (R1 : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsStochasticMat L) (hR1 : IsStochasticMat R1)
    (hcov : ∀ i : Fin 6, ∀ c : Fin 3, (L * R1) i c = matM'Real i ⟨c.val + 3, by omega⟩) :
    R1.det ≠ 0 ∧
    orientDet (proj1 (fun i => L i 0)) (proj1 (fun i => L i 1)) (proj1 (fun i => L i 2)) ≠ 0 ∧
    (∀ k : Fin 3,
      (fun i => L i k) = affF ![((proj1 (fun i => L i k)).1), 0, ((proj1 (fun i => L i k)).2)] ∧
      proj1 (fun i => L i k) ∈ polyP1) ∧
    (∀ c : Fin 3,
      (∑ k : Fin 3, R1 k c * (proj1 (fun i => L i k)).1) =
        ((![r4_2d, r5_2d, r6_2d] : Fin 3 → ℝ × ℝ) c).1 ∧
      (∑ k : Fin 3, R1 k c * (proj1 (fun i => L i k)).2) =
        ((![r4_2d, r5_2d, r6_2d] : Fin 3 → ℝ × ℝ) c).2) := by
  let q : Fin 3 → ℝ × ℝ := fun k => proj1 (fun i => L i k)
  let r : Fin 3 → ℝ × ℝ := ![r4_2d, r5_2d, r6_2d]
  have hhom : homMat3 q * R1 = homMat3 r := by
    ext row col
    rw [Matrix.mul_apply]
    fin_cases row
    · have h4 := hcov 4 col
      rw [Matrix.mul_apply] at h4
      have hmul : (∑ k : Fin 3, ((11 / 4 : ℝ) * L 4 k) * R1 k col) =
          (11 / 4 : ℝ) * matM'Real 4 ⟨col.val + 3, by omega⟩ := by
        rw [← h4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hr : (11 / 4 : ℝ) * matM'Real 4 ⟨col.val + 3, by omega⟩ = (r col).1 := by
        fin_cases col <;> simp [r, r4_2d, r5_2d, r6_2d, matM'Real, ratMatToReal, matM'] <;> norm_num
      have htot := hmul.trans hr
      fin_cases col <;> simpa [homMat3, q, proj1, Fin.sum_univ_three] using htot
    · have h1 := hcov 1 col
      rw [Matrix.mul_apply] at h1
      have hmul : (∑ k : Fin 3, ((11 / 4 : ℝ) * L 1 k) * R1 k col) =
          (11 / 4 : ℝ) * matM'Real 1 ⟨col.val + 3, by omega⟩ := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hr : (11 / 4 : ℝ) * matM'Real 1 ⟨col.val + 3, by omega⟩ = (r col).2 := by
        fin_cases col <;> simp [r, r4_2d, r5_2d, r6_2d, matM'Real, ratMatToReal, matM'] <;> norm_num
      have htot := hmul.trans hr
      fin_cases col <;> simpa [homMat3, q, proj1, Fin.sum_univ_three] using htot
    · have hs := hR1.2 col
      fin_cases col <;> simpa [homMat3, Fin.sum_univ_three] using hs
  have hdet_mul : orientDet (q 0) (q 1) (q 2) * R1.det = 1 / 3 := by
    have h := congrArg Matrix.det hhom
    rw [Matrix.det_mul, det_homMat3, det_homMat3] at h
    simpa [r, orientDet_r456] using h
  have hR1_det : R1.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet_mul; norm_num at hdet_mul
  have hq_det : orientDet (q 0) (q 1) (q 2) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet_mul; norm_num at hdet_mul
  have hinv : R1 * R1⁻¹ = 1 := Matrix.mul_nonsing_inv R1 (isUnit_iff_ne_zero.mpr hR1_det)
  have hinv_col_sum : ∀ k : Fin 3, (∑ c : Fin 3, R1⁻¹ c k) = 1 := fun k => by
    calc
      ∑ c : Fin 3, R1⁻¹ c k
          = ∑ c : Fin 3, (∑ t : Fin 3, R1 t c) * R1⁻¹ c k := by
              refine Finset.sum_congr rfl fun c _ => by rw [hR1.2 c, one_mul]
      _ = ∑ c : Fin 3, ∑ t : Fin 3, R1 t c * R1⁻¹ c k := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
      _ = ∑ t : Fin 3, ∑ c : Fin 3, R1 t c * R1⁻¹ c k := Finset.sum_comm
      _ = ∑ t : Fin 3, (R1 * R1⁻¹) t k := by
              refine Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_apply]
      _ = ∑ t : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) t k := by rw [hinv]
      _ = 1 := by simp [Matrix.one_apply]
  let M3 : Matrix (Fin 6) (Fin 3) ℝ := fun i c => matM'Real i ⟨c.val + 3, by omega⟩
  have hLM : L * R1 = M3 := by ext i c; exact hcov i c
  have hL_eq : L = M3 * R1⁻¹ := by
    calc L = L * (1 : Matrix (Fin 3) (Fin 3) ℝ) := (Matrix.mul_one L).symm
      _ = L * (R1 * R1⁻¹) := by rw [hinv]
      _ = (L * R1) * R1⁻¹ := (Matrix.mul_assoc L R1 R1⁻¹).symm
      _ = M3 * R1⁻¹ := by rw [hLM]
  have hL_aff : ∀ k : Fin 3,
      (fun i => L i k) = affF ![(q k).1, 0, (q k).2] ∧ q k ∈ polyP1 := fun k => by
    let p : Fin 3 → ℝ := fun t => ∑ c : Fin 3, R1⁻¹ c k * (rPts ⟨c.val + 3, by omega⟩ t : ℝ)
    have hL_p : (fun i => L i k) = affF p := by
      have hcomb := affF_affineComb (fun c => R1⁻¹ c k) (hinv_col_sum k)
        (fun c t => (rPts ⟨c.val + 3, by omega⟩ t : ℝ))
      rw [hcomb]
      funext i
      have hLik := congrFun (congrFun hL_eq i) k
      rw [Matrix.mul_apply] at hLik
      rw [hLik]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [affF_rPts ⟨c.val + 3, by omega⟩ i]
      simp [M3, mul_comm]
    have hp_eq : p = ![(q k).1, 0, (q k).2] := by
      have hinvL := congrArg invF hL_p
      rw [invF_affF] at hinvL
      have hp1 : p 1 = 0 := by
        simp [p, rPts, Fin.sum_univ_three]
      funext t
      fin_cases t
      · have := congrFun hinvL 0; simpa [invF, q, proj1] using this.symm
      · exact hp1
      · have := congrFun hinvL 2; simpa [invF, q, proj1] using this.symm
    rw [hp_eq] at hL_p
    refine ⟨hL_p, (mem_polyP_xz_iff (q k)).mp ?_⟩
    intro i
    have hnn := hL.1 i k
    have hi := congrFun hL_p i
    linarith
  have hcov_pts : ∀ c : Fin 3,
      (∑ k : Fin 3, R1 k c * (q k).1) = (r c).1 ∧
      (∑ k : Fin 3, R1 k c * (q k).2) = (r c).2 := fun c => by
    constructor
    · have h0 := congrFun (congrFun hhom 0) c
      rw [Matrix.mul_apply] at h0
      fin_cases c <;> simpa [homMat3, Fin.sum_univ_three, mul_comm] using h0
    · have h1 := congrFun (congrFun hhom 1) c
      rw [Matrix.mul_apply] at h1
      fin_cases c <;> simpa [homMat3, Fin.sum_univ_three, mul_comm] using h1
  exact ⟨hR1_det, hq_det, hL_aff, hcov_pts⟩

/-- The six rational vertices of the 3D polytope `P`: `(0,0,0), (1,0,0), (1,1/2,0), (0,1,0),
(9/4,0,1/2), (0,0,8/7)`. -/
def polyPVerts : Fin 6 → Fin 3 → ℚ :=
  ![![0, 0, 0],
    ![1, 0, 0],
    ![1, 1 / 2, 0],
    ![0, 1, 0],
    ![9 / 4, 0, 1 / 2],
    ![0, 0, 8 / 7]]

/-- Rational `6 × 6` vertex matrix `L₆` whose columns are `f_ℚ(v_0), ..., f_ℚ(v_5)`. -/
def matL6 : Matrix (Fin 6) (Fin 6) ℚ := fun i k => affFQ (polyPVerts k) i

/-- Explicit barycentric weights in `P₀ = conv{v₀, v₁, v₂, v₃}` for any rational point `(x, y)`
on the `xy`-face. -/
def decompP0Q (x y : ℚ) : Fin 6 → ℚ :=
  if x + y ≤ 1 then ![1 - x - y, x, 0, y, 0, 0]
  else ![0, 2 - x - 2 * y, 2 * (x + y - 1), 1 - x, 0, 0]

/-- Explicit barycentric weights in `P₁ = conv{v₀, v₁, v₄, v₅}` for any rational point `(x, z)`
on the `xz`-face. -/
def decompP1Q (x z : ℚ) : Fin 6 → ℚ :=
  if 8 * x + 7 * z ≤ 8 then ![1 - x - 7 / 8 * z, x, 0, 0, 0, 7 / 8 * z]
  else ![0, (8 - 2 * x - 7 * z) / 6, 0, 0, 2 * (8 * x + 7 * z - 8) / 27,
    7 * (2 - 2 * x + 5 * z) / 54]

/-- Rational `6 × 11` right factor `R₆` satisfying `L₆ * R₆ = M` (for Remark 3). -/
def matR6 : Matrix (Fin 6) (Fin 11) ℚ :=
  fun k j =>
    match j.val with
    | 0 => decompP0Q (3 / 4) (1 / 8) k
    | 1 => decompP0Q (3 / 4) (1 / 2) k
    | 2 => decompP0Q (3 / 11) (17 / 22) k
    | 3 => decompP1Q 2 (1 / 2) k
    | 4 => decompP1Q (1 / 2) (3 / 4) k
    | 5 => decompP1Q (1 / 6) (7 / 12) k
    | 6 => decompP1Q (99 / 169) (1 / 40560) k
    | 7 => decompP0Q (121 / 534) (133 / 150) k
    | 8 => decompP0Q (9337 / 9338) (64 / 203) k
    | 9 => decompP1Q (1 / 42216) (17209 / 21108) k
    | _ => decompP1Q (813 / 385) (997 / 1848) k

private theorem sum_fin11_of_ge4 {R : Type*} [AddCommMonoid R] (f : Fin 11 → R)
    (h0 : ∀ j : Fin 11, 4 ≤ j.val → f j = 0) :
    (∑ j : Fin 11, f j) = f 0 + f 1 + f 2 + f 3 := by
  have hsub : (∑ j : Fin 11, f j) = ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 11)), f j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    apply h0 j
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hv : j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ 2 ∧ j.val ≠ 3 :=
      ⟨fun h => hj.1 (Fin.ext h), fun h => hj.2.1 (Fin.ext h),
       fun h => hj.2.2.1 (Fin.ext h), fun h => hj.2.2.2 (Fin.ext h)⟩
    omega
  rw [hsub]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ac_rfl

/-- Every point `affFQ x` lies in the rational column span of `matM` (since `r₁, r₂, r₃, r₄`
affinely span `ℚ^3`). -/
theorem affFQ_mem_colSpan_matM (x : Fin 3 → ℚ) :
    ∃ c : Fin 11 → ℚ, affFQ x = matM *ᵥ c := by
  let a := x 0
  let b := x 1
  let g := x 2
  let c0 : ℚ := 52 / 21 - (32 / 21) * a - (8 / 3) * b + (8 / 7) * g
  let c1 : ℚ := -64 / 21 + (76 / 21) * a + (8 / 3) * b - (176 / 21) * g
  let c2 : ℚ := 11 / 7 - (44 / 21) * a + (110 / 21) * g
  let c3 : ℚ := 2 * g
  let c : Fin 11 → ℚ := fun j =>
    if j.val = 0 then c0 else if j.val = 1 then c1
    else if j.val = 2 then c2 else if j.val = 3 then c3 else 0
  refine ⟨c, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin11_of_ge4 (fun j => matM i j * c j) fun j hj => by
    have hcj : c j = 0 := by
      dsimp only [c]
      split_ifs <;> first | omega | rfl
    rw [hcj, mul_zero]]
  fin_cases i <;>
    simp [affFQ, affC, affD, matM, matM', dotProduct, Fin.sum_univ_three,
      c, c0, c1, c2, c3, a, b, g] <;>
    ring

/-- Every point `affF x` lies in the real column span of `matMReal`. -/
theorem affF_mem_colSpan_matMReal (x : Fin 3 → ℝ) :
    ∃ c : Fin 11 → ℝ, affF x = matMReal *ᵥ c := by
  let a := x 0
  let b := x 1
  let g := x 2
  let c0 : ℝ := 52 / 21 - (32 / 21) * a - (8 / 3) * b + (8 / 7) * g
  let c1 : ℝ := -64 / 21 + (76 / 21) * a + (8 / 3) * b - (176 / 21) * g
  let c2 : ℝ := 11 / 7 - (44 / 21) * a + (110 / 21) * g
  let c3 : ℝ := 2 * g
  let c : Fin 11 → ℝ := fun j =>
    if j.val = 0 then c0 else if j.val = 1 then c1
    else if j.val = 2 then c2 else if j.val = 3 then c3 else 0
  refine ⟨c, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin11_of_ge4 (fun j => matMReal i j * c j) fun j hj => by
    have hcj : c j = 0 := by
      dsimp only [c]
      split_ifs <;> first | omega | rfl
    rw [hcj, mul_zero]]
  fin_cases i <;>
    simp [affF, ratMatToReal, affC, affD, matMReal, matM, matM', Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, c, c0, c1, c2, c3, a, b, g] <;>
    ring

private theorem decompP0Q_mul (x y : ℚ) (i : Fin 6) :
    (∑ k : Fin 6, matL6 i k * decompP0Q x y k) = affFQ ![x, y, 0] i := by
  unfold decompP0Q
  split_ifs <;> fin_cases i <;>
    simp [Fin.sum_univ_six, matL6, affFQ, affC, affD, polyPVerts] <;> ring

private theorem decompP1Q_mul (x z : ℚ) (i : Fin 6) :
    (∑ k : Fin 6, matL6 i k * decompP1Q x z k) = affFQ ![x, 0, z] i := by
  unfold decompP1Q
  split_ifs <;> fin_cases i <;>
    simp [Fin.sum_univ_six, matL6, affFQ, affC, affD, polyPVerts] <;> ring

/-- `M` admits a 5-dimensional restricted NMF over `ℝ` (`W * H = M`, `colSpan(W) = colSpan(M)`),
establishing the real upper bound of Remark 3. -/
theorem matM_hasRestrictedNMF_real_five : HasRestrictedNMF ℝ matMReal 5 := by
  refine ⟨matW, matH, matW_stochastic.1, matH_stochastic.1, matW_mul_matH_eq_matM, fun k => ?_⟩
  rcases affF_mem_colSpan_matMReal (qStarPts k) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  funext i
  rw [← affF_qStarPts k i]
  exact congrFun hc i

/-- `M` admits an explicit 6-dimensional rational restricted NMF `M = L₆ * R₆` (Remark 3). -/
theorem matM_hasRestrictedNMF_rat_six : HasRestrictedNMF ℚ matM 6 := by
  refine ⟨matL6, matR6, ?_, ?_, ?_, fun k => affFQ_mem_colSpan_matM (polyPVerts k)⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [matL6, affFQ, affC, affD, polyPVerts] <;> norm_num
  · intro k j
    fin_cases j <;> fin_cases k <;> simp [matR6, decompP0Q, decompP1Q] <;> norm_num
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases j
    · simpa [matR6, matM, rPts] using (decompP0Q_mul (3 / 4) (1 / 8) i).trans (affFQ_rPts 0 i)
    · simpa [matR6, matM, rPts] using (decompP0Q_mul (3 / 4) (1 / 2) i).trans (affFQ_rPts 1 i)
    · simpa [matR6, matM, rPts] using (decompP0Q_mul (3 / 11) (17 / 22) i).trans (affFQ_rPts 2 i)
    · simpa [matR6, matM, rPts] using (decompP1Q_mul 2 (1 / 2) i).trans (affFQ_rPts 3 i)
    · simpa [matR6, matM, rPts] using (decompP1Q_mul (1 / 2) (3 / 4) i).trans (affFQ_rPts 4 i)
    · simpa [matR6, matM, rPts] using (decompP1Q_mul (1 / 6) (7 / 12) i).trans (affFQ_rPts 5 i)
    · simpa [matR6, matM, qEpsPts] using
        (decompP1Q_mul (99 / 169) (1 / 40560) i).trans (affFQ_qEpsPts 0 i)
    · simpa [matR6, matM, qEpsPts] using
        (decompP0Q_mul (121 / 534) (133 / 150) i).trans (affFQ_qEpsPts 1 i)
    · simpa [matR6, matM, qEpsPts] using
        (decompP0Q_mul (9337 / 9338) (64 / 203) i).trans (affFQ_qEpsPts 2 i)
    · simpa [matR6, matM, qEpsPts] using
        (decompP1Q_mul (1 / 42216) (17209 / 21108) i).trans (affFQ_qEpsPts 3 i)
    · simpa [matR6, matM, qEpsPts] using
        (decompP1Q_mul (813 / 385) (997 / 1848) i).trans (affFQ_qEpsPts 4 i)

/-! ## Section 4: Exhaustive `(k, k₁, k₂, k₁₂)` Support-Type Classification (Section 3.1) -/

/-- Support-sign class counts `(k, k₁, k₂, k₁₂)` of the columns of a nonnegative matrix `L`
on its first two rows:
- `colCount0 L`: columns with `L 0 j = 0 ∧ L 1 j = 0`,
- `colCount1 L`: columns with `0 < L 0 j ∧ L 1 j = 0`,
- `colCount2 L`: columns with `L 0 j = 0 ∧ 0 < L 1 j`,
- `colCount12 L`: columns with `0 < L 0 j ∧ 0 < L 1 j`. -/
noncomputable def colSet0 {d : ℕ} (L : Matrix (Fin 6) (Fin d) ℝ) : Finset (Fin d) :=
  by classical exact Finset.univ.filter fun j => L 0 j = 0 ∧ L 1 j = 0

/-- Columns of `L` with positive first coordinate and zero second coordinate (`k₁`). -/
noncomputable def colSet1 {d : ℕ} (L : Matrix (Fin 6) (Fin d) ℝ) : Finset (Fin d) :=
  by classical exact Finset.univ.filter fun j => 0 < L 0 j ∧ L 1 j = 0

/-- Columns of `L` with zero first coordinate and positive second coordinate (`k₂`). -/
noncomputable def colSet2 {d : ℕ} (L : Matrix (Fin 6) (Fin d) ℝ) : Finset (Fin d) :=
  by classical exact Finset.univ.filter fun j => L 0 j = 0 ∧ 0 < L 1 j

/-- Columns of `L` with both first and second coordinates strictly positive (`k₁₂`). -/
noncomputable def colSet12 {d : ℕ} (L : Matrix (Fin 6) (Fin d) ℝ) : Finset (Fin d) :=
  by classical exact Finset.univ.filter fun j => 0 < L 0 j ∧ 0 < L 1 j

/-- The four sign classes partition `Fin d` for any nonnegative `L`. -/
theorem card_colSets_sum {d : ℕ} {L : Matrix (Fin 6) (Fin d) ℝ} (hL : IsNonnegMat L) :
    (colSet0 L).card + (colSet1 L).card + (colSet2 L).card + (colSet12 L).card = d := by
  classical
  have hd01 : Disjoint (colSet0 L) (colSet1 L) :=
    Finset.disjoint_filter.mpr fun j _ h0 h1 => ne_of_lt h1.1 h0.1.symm
  have hd01_2 : Disjoint (colSet0 L ∪ colSet1 L) (colSet2 L) :=
    Finset.disjoint_left.mpr fun j h01 h2 => by
      simp only [Finset.mem_union, colSet0, colSet1, colSet2, Finset.mem_filter] at h01 h2
      rcases h01 with ⟨_, _, h10⟩ | ⟨_, _, h10⟩ <;> linarith [h2.2.2]
  have hd012_12 : Disjoint (colSet0 L ∪ colSet1 L ∪ colSet2 L) (colSet12 L) :=
    Finset.disjoint_left.mpr fun j h012 h12 => by
      simp only [Finset.mem_union, colSet0, colSet1, colSet2, colSet12, Finset.mem_filter]
        at h012 h12
      rcases h012 with (⟨_, h00, _⟩ | ⟨_, _, h10⟩) | ⟨_, h00, _⟩ <;> linarith [h12.2.1, h12.2.2]
  have hunion : colSet0 L ∪ colSet1 L ∪ colSet2 L ∪ colSet12 L = Finset.univ := by
    ext j
    simp only [Finset.mem_union, colSet0, colSet1, colSet2, colSet12, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases eq_or_lt_of_le (hL 0 j) with h0 | h0 <;> rcases eq_or_lt_of_le (hL 1 j) with h1 | h1
    · exact Or.inl (Or.inl (Or.inl ⟨h0.symm, h1.symm⟩))
    · exact Or.inl (Or.inr ⟨h0.symm, h1⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h0, h1.symm⟩))
    · exact Or.inr ⟨h0, h1⟩
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd01_2,
    ← Finset.card_union_of_disjoint hd012_12, hunion, Finset.card_univ, Fintype.card_fin]

/-- A `3 × 3` matrix factoring through at most `2` columns has determinant `0`. -/
private theorem det_eq_zero_of_factor_le_two {k : ℕ} (hk : k ≤ 2)
    (A : Matrix (Fin 3) (Fin k) ℝ) (B : Matrix (Fin k) (Fin 3) ℝ) :
    (A * B).det = 0 := by
  let A3 : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i t => if h : t.val < k then A i ⟨t.val, h⟩ else 0
  let B3 : Matrix (Fin 3) (Fin 3) ℝ :=
    fun t j => if h : t.val < k then B ⟨t.val, h⟩ j else 0
  have hAB : A * B = A3 * B3 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    interval_cases k
    · simp [A3, B3]
    · simp [A3, B3]
    · simp [Fin.sum_univ_two, Fin.sum_univ_three, A3, B3]
  have hdetA3 : A3.det = 0 := by
    rw [Matrix.det_fin_three]
    have h2 : ∀ i : Fin 3, A3 i 2 = 0 := fun i => by
      dsimp only [A3]
      split_ifs with hlt
      · exfalso; change (2 : ℕ) < k at hlt; omega
      · rfl
    simp [h2]
  rw [hAB, Matrix.det_mul, hdetA3, zero_mul]

/-- Every column of `matMReal` has either row 0 or row 1 equal to zero. -/
theorem matMReal_row0_or_row1_zero (c : Fin 11) :
    matMReal 0 c = 0 ∨ matMReal 1 c = 0 := by
  fin_cases c <;> simp [matMReal, ratMatToReal, matM, matM', matWeps]

/-- In any stochastic NMF `M = L * R`, every column of `L` in `colSet12` has zero weight in `R`. -/
theorem colSet12_weight_zero {d : ℕ} {L : Matrix (Fin 6) (Fin d) ℝ}
    {R : Matrix (Fin d) (Fin 11) ℝ} (hL : IsNonnegMat L) (hR : IsNonnegMat R)
    (hmul : L * R = matMReal) {j : Fin d} (hj : j ∈ colSet12 L) (c : Fin 11) :
    R j c = 0 := by
  classical
  have hj' : 0 < L 0 j ∧ 0 < L 1 j := (Finset.mem_filter.mp hj).2
  rcases matMReal_row0_or_row1_zero c with h0 | h1
  · have hsum : (∑ k : Fin d, L 0 k * R k c) = 0 := by
      rw [← Matrix.mul_apply, hmul, h0]
    have hterm : L 0 j * R j c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hL 0 k) (hR k c)).mp
        hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hj'.1.ne'
  · have hsum : (∑ k : Fin d, L 1 k * R k c) = 0 := by
      rw [← Matrix.mul_apply, hmul, h1]
    have hterm : L 1 j * R j c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hL 1 k) (hR k c)).mp
        hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hj'.2.ne'

/-- Lower bounds `3 ≤ k + k₁`, `3 ≤ k + k₂`, `1 ≤ k₁`, `1 ≤ k₂` for any stochastic NMF of `M'`
(and hence of `M`). -/
theorem colSet_lower_bounds {d : ℕ} {L : Matrix (Fin 6) (Fin d) ℝ}
    {R : Matrix (Fin d) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hmul : L * R = matM'Real) :
    3 ≤ (colSet0 L).card + (colSet1 L).card ∧
    3 ≤ (colSet0 L).card + (colSet2 L).card ∧
    1 ≤ (colSet1 L).card ∧
    1 ≤ (colSet2 L).card := by
  classical
  have hM'1_zero : ∀ c : Fin 3, matM'Real 1 ⟨c.val, by omega⟩ = 0 := fun c => by
    fin_cases c <;> simp [matM'Real, ratMatToReal, matM']
  have hM'0_zero : ∀ c : Fin 3, matM'Real 0 ⟨c.val + 3, by omega⟩ = 0 := fun c => by
    fin_cases c <;> simp [matM'Real, ratMatToReal, matM']
  have hsupp01 : ∀ (c : Fin 3) (j : Fin d), j ∉ colSet0 L ∪ colSet1 L →
      R j ⟨c.val, by omega⟩ = 0 := fun c j hj => by
    have hL1pos : 0 < L 1 j := by
      rcases eq_or_lt_of_le (hL.1 1 j) with h10 | h1pos
      · exfalso
        rcases eq_or_lt_of_le (hL.1 0 j) with h00 | h0pos
        · exact hj (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h00.symm, h10.symm⟩))
        · exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h0pos, h10.symm⟩))
      · exact h1pos
    have hsum : (∑ k : Fin d, L 1 k * R k ⟨c.val, by omega⟩) = 0 := by
      rw [← Matrix.mul_apply, hmul, hM'1_zero c]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hL.1 1 k) (hR.1 k _)).mp hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hL1pos.ne'
  have hsupp02 : ∀ (c : Fin 3) (j : Fin d), j ∉ colSet0 L ∪ colSet2 L →
      R j ⟨c.val + 3, by omega⟩ = 0 := fun c j hj => by
    have hL0pos : 0 < L 0 j := by
      rcases eq_or_lt_of_le (hL.1 0 j) with h00 | h0pos
      · exfalso
        rcases eq_or_lt_of_le (hL.1 1 j) with h10 | h1pos
        · exact hj (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h00.symm, h10.symm⟩))
        · exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, h00.symm, h1pos⟩))
      · exact h0pos
    have hsum : (∑ k : Fin d, L 0 k * R k ⟨c.val + 3, by omega⟩) = 0 := by
      rw [← Matrix.mul_apply, hmul, hM'0_zero c]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hL.1 0 k) (hR.1 k _)).mp hsum j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left hL0pos.ne'
  have hd01 : Disjoint (colSet0 L) (colSet1 L) :=
    Finset.disjoint_filter.mpr fun j _ h0 h1 => ne_of_lt h1.1 h0.1.symm
  have hd02 : Disjoint (colSet0 L) (colSet2 L) :=
    Finset.disjoint_filter.mpr fun j _ h0 h2 => ne_of_lt h2.2 h0.2.symm
  have hge3_01 : 3 ≤ (colSet0 L).card + (colSet1 L).card := by
    by_contra hlt
    have hle : (colSet0 L ∪ colSet1 L).card ≤ 2 := by
      rw [Finset.card_union_of_disjoint hd01]; omega
    let S := colSet0 L ∪ colSet1 L
    let e : Fin S.card ≃ { j : Fin d // j ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
    let A : Matrix (Fin 3) (Fin S.card) ℝ := fun row k =>
      match row.val with
      | 0 => (proj0 (fun i => L i (e k).1)).1
      | 1 => (proj0 (fun i => L i (e k).1)).2
      | _ => 1
    let B : Matrix (Fin S.card) (Fin 3) ℝ := fun k c => R (e k).1 ⟨c.val, by omega⟩
    have hAB : A * B = homMat3 ![r1_2d, r2_2d, r3_2d] := by
      ext row col
      rw [Matrix.mul_apply]
      have hsum_eq : ∀ f : Fin d → ℝ,
          (∑ k : Fin S.card, f (e k).1 * R (e k).1 ⟨col.val, by omega⟩) =
            ∑ j : Fin d, f j * R j ⟨col.val, by omega⟩ := fun f => by
        rw [Fintype.sum_equiv e _ (fun j => f j.1 * R j.1 ⟨col.val, by omega⟩) (fun _ => rfl)]
        rw [Finset.sum_coe_sort S (fun j => f j * R j ⟨col.val, by omega⟩)]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
        rw [hsupp01 col j hj, mul_zero]
      fin_cases row
      · change (∑ k : Fin S.card, ((11 / 4 : ℝ) * L 4 (e k).1) * R (e k).1 ⟨col.val, by omega⟩) = _
        rw [hsum_eq (fun j => (11 / 4 : ℝ) * L 4 j)]
        have h4 : (∑ j : Fin d, L 4 j * R j ⟨col.val, by omega⟩) =
            matM'Real 4 ⟨col.val, by omega⟩ := by
          rw [← Matrix.mul_apply, hmul]
        calc
          ∑ j : Fin d, (11 / 4 : ℝ) * L 4 j * R j ⟨col.val, by omega⟩
              = (11 / 4 : ℝ) * ∑ j : Fin d, L 4 j * R j ⟨col.val, by omega⟩ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (11 / 4 : ℝ) * matM'Real 4 ⟨col.val, by omega⟩ := by rw [h4]
          _ = homMat3 ![r1_2d, r2_2d, r3_2d] 0 col := by
                  fin_cases col <;>
                    norm_num [homMat3, r1_2d, r2_2d, r3_2d, matM'Real, ratMatToReal, matM']
      · change (∑ k : Fin S.card, ((11 / 10 : ℝ) * L 0 (e k).1) * R (e k).1 ⟨col.val, by omega⟩) = _
        rw [hsum_eq (fun j => (11 / 10 : ℝ) * L 0 j)]
        have h0 : (∑ j : Fin d, L 0 j * R j ⟨col.val, by omega⟩) =
            matM'Real 0 ⟨col.val, by omega⟩ := by
          rw [← Matrix.mul_apply, hmul]
        calc
          ∑ j : Fin d, (11 / 10 : ℝ) * L 0 j * R j ⟨col.val, by omega⟩
              = (11 / 10 : ℝ) * ∑ j : Fin d, L 0 j * R j ⟨col.val, by omega⟩ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (11 / 10 : ℝ) * matM'Real 0 ⟨col.val, by omega⟩ := by rw [h0]
          _ = homMat3 ![r1_2d, r2_2d, r3_2d] 1 col := by
                  fin_cases col <;>
                    simp [homMat3, r1_2d, r2_2d, r3_2d, matM'Real, ratMatToReal, matM'] <;> norm_num
      · change (∑ k : Fin S.card, (1 : ℝ) * R (e k).1 ⟨col.val, by omega⟩) = _
        rw [hsum_eq (fun _ => 1)]
        fin_cases col <;> simp [homMat3, hR.2]
    have hdet0 := det_eq_zero_of_factor_le_two hle A B
    rw [hAB, det_homMat3] at hdet0
    change orientDet r1_2d r2_2d r3_2d = 0 at hdet0
    rw [orientDet_r123] at hdet0
    norm_num at hdet0
  have hge3_02 : 3 ≤ (colSet0 L).card + (colSet2 L).card := by
    by_contra hlt
    have hle : (colSet0 L ∪ colSet2 L).card ≤ 2 := by
      rw [Finset.card_union_of_disjoint hd02]; omega
    let S := colSet0 L ∪ colSet2 L
    let e : Fin S.card ≃ { j : Fin d // j ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
    let A : Matrix (Fin 3) (Fin S.card) ℝ := fun row k =>
      match row.val with
      | 0 => (proj1 (fun i => L i (e k).1)).1
      | 1 => (proj1 (fun i => L i (e k).1)).2
      | _ => 1
    let B : Matrix (Fin S.card) (Fin 3) ℝ := fun k c => R (e k).1 ⟨c.val + 3, by omega⟩
    have hAB : A * B = homMat3 ![r4_2d, r5_2d, r6_2d] := by
      ext row col
      rw [Matrix.mul_apply]
      have hsum_eq : ∀ f : Fin d → ℝ,
          (∑ k : Fin S.card, f (e k).1 * R (e k).1 ⟨col.val + 3, by omega⟩) =
            ∑ j : Fin d, f j * R j ⟨col.val + 3, by omega⟩ := fun f => by
        rw [Fintype.sum_equiv e _ (fun j => f j.1 * R j.1 ⟨col.val + 3, by omega⟩) (fun _ => rfl)]
        rw [Finset.sum_coe_sort S (fun j => f j * R j ⟨col.val + 3, by omega⟩)]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
        rw [hsupp02 col j hj, mul_zero]
      fin_cases row
      · change (∑ k : Fin S.card,
            ((11 / 4 : ℝ) * L 4 (e k).1) * R (e k).1 ⟨col.val + 3, by omega⟩) = _
        rw [hsum_eq (fun j => (11 / 4 : ℝ) * L 4 j)]
        have h4 : (∑ j : Fin d, L 4 j * R j ⟨col.val + 3, by omega⟩) =
            matM'Real 4 ⟨col.val + 3, by omega⟩ := by
          rw [← Matrix.mul_apply, hmul]
        calc
          ∑ j : Fin d, (11 / 4 : ℝ) * L 4 j * R j ⟨col.val + 3, by omega⟩
              = (11 / 4 : ℝ) * ∑ j : Fin d, L 4 j * R j ⟨col.val + 3, by omega⟩ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (11 / 4 : ℝ) * matM'Real 4 ⟨col.val + 3, by omega⟩ := by rw [h4]
          _ = homMat3 ![r4_2d, r5_2d, r6_2d] 0 col := by
                  fin_cases col <;>
                    simp [homMat3, r4_2d, r5_2d, r6_2d, matM'Real, ratMatToReal, matM'] <;> norm_num
      · change (∑ k : Fin S.card,
            ((11 / 4 : ℝ) * L 1 (e k).1) * R (e k).1 ⟨col.val + 3, by omega⟩) = _
        rw [hsum_eq (fun j => (11 / 4 : ℝ) * L 1 j)]
        have h1 : (∑ j : Fin d, L 1 j * R j ⟨col.val + 3, by omega⟩) =
            matM'Real 1 ⟨col.val + 3, by omega⟩ := by
          rw [← Matrix.mul_apply, hmul]
        calc
          ∑ j : Fin d, (11 / 4 : ℝ) * L 1 j * R j ⟨col.val + 3, by omega⟩
              = (11 / 4 : ℝ) * ∑ j : Fin d, L 1 j * R j ⟨col.val + 3, by omega⟩ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (11 / 4 : ℝ) * matM'Real 1 ⟨col.val + 3, by omega⟩ := by rw [h1]
          _ = homMat3 ![r4_2d, r5_2d, r6_2d] 1 col := by
                  fin_cases col <;>
                    simp [homMat3, r4_2d, r5_2d, r6_2d, matM'Real, ratMatToReal, matM'] <;> norm_num
      · change (∑ k : Fin S.card, (1 : ℝ) * R (e k).1 ⟨col.val + 3, by omega⟩) = _
        rw [hsum_eq (fun _ => 1)]
        fin_cases col <;> simp [homMat3, hR.2]
    have hdet0 := det_eq_zero_of_factor_le_two hle A B
    rw [hAB, det_homMat3] at hdet0
    change orientDet r4_2d r5_2d r6_2d = 0 at hdet0
    rw [orientDet_r456] at hdet0
    norm_num at hdet0
  have hge1_1 : 1 ≤ (colSet1 L).card := by
    by_contra h0
    have hemp : colSet1 L = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsum : (∑ j : Fin d, L 0 j * R j 0) = matM'Real 0 0 := by
      rw [← Matrix.mul_apply, hmul]
    have hzero : (∑ j : Fin d, L 0 j * R j 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hmem : j ∈ colSet0 L ∪ colSet1 L
      · rw [hemp, Finset.union_empty] at hmem
        have hL0 := (Finset.mem_filter.mp hmem).2.1
        rw [hL0, zero_mul]
      · have hRj : R j 0 = 0 := hsupp01 0 j hmem
        rw [hRj, mul_zero]
    rw [hzero] at hsum
    simp [matM'Real, ratMatToReal, matM'] at hsum
    norm_num at hsum
  have hge1_2 : 1 ≤ (colSet2 L).card := by
    by_contra h0
    have hemp : colSet2 L = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsum : (∑ j : Fin d, L 1 j * R j 3) = matM'Real 1 3 := by
      rw [← Matrix.mul_apply, hmul]
    have hzero : (∑ j : Fin d, L 1 j * R j 3) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hmem : j ∈ colSet0 L ∪ colSet2 L
      · rw [hemp, Finset.union_empty] at hmem
        have hL1 := (Finset.mem_filter.mp hmem).2.2
        rw [hL1, zero_mul]
      · have hRj : R j 3 = 0 := hsupp02 0 j hmem
        rw [hRj, mul_zero]
    rw [hzero] at hsum
    simp [matM'Real, ratMatToReal, matM'] at hsum
    norm_num at hsum
  exact ⟨hge3_01, hge3_02, hge1_1, hge1_2⟩

/-- **Exhaustive type classification for `d ≤ 5` (Section 3.1, repairing the `k₁₂` omission and
impossible `k₁ = 0`/`k₂ = 0` listing):** every stochastic NMF of `M'` (or `M`) with `d ≤ 5`
satisfies one of four mutually exhaustive support types:
- Type 1: `k = 1, k₁ = 2, k₂ = 2, k₁₂ = 0, d = 5`,
- Type 2: `k = 2, k₁ = 1` (with `k₂ ∈ {1, 2}`),
- Type 3: `k = 2, k₂ = 1` (with `k₁ ∈ {1, 2}`),
- Type 4: `k = 3, k₁ = 1, k₂ = 1, k₁₂ = 0, d = 5`. -/
theorem type_classification_le_5 {d : ℕ} (hd : d ≤ 5) {L : Matrix (Fin 6) (Fin d) ℝ}
    {R : Matrix (Fin d) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hmul : L * R = matM'Real) :
    ((colSet0 L).card = 1 ∧ (colSet1 L).card = 2 ∧ (colSet2 L).card = 2 ∧
      (colSet12 L).card = 0 ∧ d = 5) ∨
    ((colSet0 L).card = 2 ∧ (colSet1 L).card = 1 ∧ 1 ≤ (colSet2 L).card) ∨
    ((colSet0 L).card = 2 ∧ (colSet2 L).card = 1 ∧ 1 ≤ (colSet1 L).card) ∨
    ((colSet0 L).card = 3 ∧ (colSet1 L).card = 1 ∧ (colSet2 L).card = 1 ∧
      (colSet12 L).card = 0 ∧ d = 5) := by
  have hsum := card_colSets_sum hL.1
  rcases colSet_lower_bounds hL hR hmul with ⟨h01, h02, h1, h2⟩
  omega

/-- Every stochastic NMF of `M'` (or `M`) with inner dimension `d ≤ 4` must be Type 2 (and Type 3):
specifically `k = 2, k₁ = 1, k₂ = 1, k₁₂ = 0, d = 4`. -/
theorem type_classification_le_4 {d : ℕ} (hd : d ≤ 4) {L : Matrix (Fin 6) (Fin d) ℝ}
    {R : Matrix (Fin d) (Fin 6) ℝ} (hL : IsStochasticMat L) (hR : IsStochasticMat R)
    (hmul : L * R = matM'Real) :
    (colSet0 L).card = 2 ∧ (colSet1 L).card = 1 ∧ (colSet2 L).card = 1 ∧
      (colSet12 L).card = 0 ∧ d = 4 := by
  have hsum := card_colSets_sum hL.1
  rcases colSet_lower_bounds hL hR hmul with ⟨h01, h02, h1, h2⟩
  omega

/-- Restricting a `d × 11` right factor to the first `6` columns (`M'`). -/
def restrictR6 {d : ℕ} (R : Matrix (Fin d) (Fin 11) ℝ) : Matrix (Fin d) (Fin 6) ℝ :=
  fun k j => R k ⟨j.val, by omega⟩

/-- Restricting a stochastic NMF `M = L * R` to the first 6 columns yields a stochastic NMF of
`M'`. -/
theorem restrict_nmf_to_M' {d : ℕ} {L : Matrix (Fin 6) (Fin d) ℝ}
    {R : Matrix (Fin d) (Fin 11) ℝ} (hR : IsStochasticMat R) (hmul : L * R = matMReal) :
    IsStochasticMat (restrictR6 R) ∧ L * restrictR6 R = matM'Real := by
  refine ⟨⟨fun k j => hR.1 k ⟨j.val, by omega⟩, fun j => hR.2 ⟨j.val, by omega⟩⟩, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have h := congrFun (congrFun hmul i) ⟨j.val, by omega⟩
  rw [Matrix.mul_apply] at h
  simpa [restrictR6, matMReal, matM'Real, ratMatToReal, matM] using h

end PNP.CKMSW16StochasticNMFAndPolytopeCore
