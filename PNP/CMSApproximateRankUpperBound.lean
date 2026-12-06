/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SinkXORFourierApproxCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.ConicalJuntaAndNonnegRankCore
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Chattopadhyay–Mande–Sherif (2019 / 2020) `O(m⁴)` Approximate Rank Upper Bound for `Sink_m ◦ XOR`

This module defines `ε`-approximate real matrix rank (`approxRank`), `ε`-approximate Fourier
sparsity (`fourierApproxSparsity`), and `ε`-approximate nonnegative rank (`approxNonnegRank`),
proves the general XOR spectral bridge `approxRank eps (xorMatrix f) ≤ fourierApproxSparsity eps f`,
and deduces the polynomial `O(m⁴)` approximate-rank upper bound for `Sink_m ◦ XOR` and its
complement `¬(Sink_m ◦ XOR)` from Chattopadhyay, Mande, and Sherif (*STOC 2019*, pp. 443–453,
`doi:10.1145/3313276.3316353`; *J. ACM* 67(4):23, 2020, `doi:10.1145/3396695`).

## Main Results

1. **Approximate Rank & Approximate Fourier Sparsity Foundations:**
   - Defines `approxRank eps M` (bridged directly to `SherstovDiscrepancyAndCommLB.HasApproxRankLe`)
     and `fourierApproxSparsity eps f` via `sInf`, proving exact membership and monotonicity
     (`approxRank_spec`, `approxRank_le_iff`, `approxRank_mono_eps`, `approxRank_le_rank`,
     `approxRank_add_le`, `approxRank_sub_one_le`, `approxRank_submatrix_le`).
   - Proves the XOR approximate-rank upper bound `approxRank_xorMatrix_le_fourierApproxSparsity`:
     for every `f : Assignment n → ℝ` and `0 ≤ eps`,
     `approxRank eps (xorMatrix f) ≤ fourierApproxSparsity eps f`.
2. **`O(m⁴)` Approximate Rank of `Sink_m ◦ XOR` & `¬(Sink_m ◦ XOR)`:**
   - `cms_sinkXOR_approxRank_le_explicit`: `approxRank (1 / 3) (sinkXORMatrix m) ≤ 168 * m ^ 4`
     for every `m ≥ 1`.
   - `cms_sinkXOR_approxRank_le_poly`: existentially quantified polynomial witness
     `∃ C_ub > 0, ∀ m ≥ 1, approxRank (1 / 3) (sinkXORMatrix m) ≤ C_ub * m ^ 4`.
   - `cms_noSinkXOR_approxRank_le_poly`: `approxRank (1 / 3) (noSinkXORMatrix m) ≤ 169 * m ^ 4`
     for every `m ≥ 1`.
   - `cms_sinkXOR_exact_vs_approx_rank_collapse`: exact rank `1 + m * (2^(m-1) - m)` (exponential)
     collapses to `≤ 168 * m ^ 4` (polynomial) under `1 / 3`-approximation.
3. **Asymmetry Witness — Polynomial `rk⁺_{1/3}` of `Sink_m ◦ XOR`:**
   - Defines `HasApproxNonnegRankLe` and `approxNonnegRank` on top of
     `ConicalJuntaAndNonnegRankCore.HasNonnegRank`, proving that each parity-hash XOR matrix
     `1[A (x ⊕ y) = 0] = ∑_{w ∈ 𝔽₂^t} 1[A x = w] · 1[A y = w]` has nonnegative rank `≤ 2^t`, hence
     `approxNonnegRank (1 / 3) (sinkXORMatrix m) ≤ 168 * m ^ 4` — contrasting sharply with the
     `2^{Ω(m)}` lower bound for `approxNonnegRank (1 / 3) (noSinkXORMatrix m)` established in
     `PNP.SinkXORRandomizedCommLBTheorem`.

## References

- Arkadev Chattopadhyay, Nikhil S. Mande, and Suhail Sherif (2019 / 2020), *The Log-Approximate-Rank
  Conjecture is False*, *STOC 2019*, pp. 443–453, `doi:10.1145/3313276.3316353`; *J. ACM*
  67(4):23:1–23:28 (2020), `doi:10.1145/3396695`.
- Troy Lee and Adi Shraibman (2009), *Lower Bounds in Communication Complexity*, *Found. Trends
  Theor. Comput. Sci.* 3(4):263–399, `doi:10.1561/0400000040`.
- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2018), *Structure of protocols for XOR
  functions*, *SIAM J. Comput.* 47(1):208–217, `doi:10.1137/17m1136869`.
-/

namespace PNP.CMSApproximateRankUpperBound

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor f2Dot f2Dot_xor_right boolZeroOne boolSign boolZeroOne_eq_sub_boolSign
    fourierSparsity xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity)
open PNP.SinkXORFourierApproxCore
  (sinkFn incShiftVec incEdge incTarget vertexSink zeroInd parityHashInd parityHashAvg
    exists_zeroInd_parityHash_approx exists_sinkFn_fourier_approx
    exists_sinkFn_fourier_approx_oneThird pow_clog_two_le_two_mul
    sink_eq_sum_vertexSink vertexSink_eq_zeroInd_incShiftVec
    sinkXORFn noSinkXORFn sinkXORMatrix noSinkXORMatrix
    sinkXORMatrix_apply noSinkXORMatrix_apply sinkXORMatrix_rank_eq)
open PNP.SherstovDiscrepancyAndCommLB (HasApproxRankLe rank_le_iff_exists_mul)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix HasNonnegRank hasNonnegRank_add
  hasNonnegRank_smul hasNonnegRank_mono)

/-! ## Section 1: `ε`-Approximate Real Matrix Rank & Approximate Fourier Sparsity -/

/-- The `ε`-approximate real matrix rank `rk_ε(M)`: the minimum rank of a real matrix `A`
satisfying `‖M - A‖_∞ ≤ ε`. -/
noncomputable def approxRank {X Y : Type} [Fintype X] [Fintype Y]
    (eps : ℝ) (M : Matrix X Y ℝ) : Nat :=
  sInf {r : Nat | HasApproxRankLe M eps r}

/-- Predicate that a real function `f : Assignment n → ℝ` admits an `L_∞` `ε`-approximator of
Fourier sparsity at most `s`. -/
def HasFourierApproxSparsity {n : Nat} (f : Assignment n → ℝ) (eps : ℝ) (s : Nat) : Prop :=
  ∃ g : Assignment n → ℝ, fourierSparsity ℝ g ≤ s ∧ ∀ z : Assignment n, |g z - f z| ≤ eps

/-- The `ε`-approximate Fourier sparsity of `f : Assignment n → ℝ`: the minimum Fourier sparsity
of a real function `g` with `‖g - f‖_∞ ≤ ε`. -/
noncomputable def fourierApproxSparsity {n : Nat} (eps : ℝ) (f : Assignment n → ℝ) : Nat :=
  sInf {s : Nat | HasFourierApproxSparsity f eps s}

/-- Every matrix `M` approximates itself with error `0 ≤ eps` at rank `M.rank`. -/
theorem hasApproxRankLe_self {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    HasApproxRankLe M eps M.rank :=
  ⟨M, le_rfl, fun x y => by simpa using heps⟩

/-- Monotonicity of `HasApproxRankLe` in the rank bound `r`. -/
theorem hasApproxRankLe_mono_rank {X Y : Type} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {eps : ℝ} {r₁ r₂ : Nat}
    (h : HasApproxRankLe M eps r₁) (hle : r₁ ≤ r₂) : HasApproxRankLe M eps r₂ := by
  obtain ⟨A, hA, herr⟩ := h
  exact ⟨A, hA.trans hle, herr⟩

/-- Monotonicity of `HasApproxRankLe` in the error tolerance `eps`. -/
theorem hasApproxRankLe_mono_eps {X Y : Type} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {eps₁ eps₂ : ℝ} {r : Nat}
    (h : HasApproxRankLe M eps₁ r) (hle : eps₁ ≤ eps₂) : HasApproxRankLe M eps₂ r := by
  obtain ⟨A, hA, herr⟩ := h
  exact ⟨A, hA, fun x y => (herr x y).trans hle⟩

/-- For `0 ≤ eps`, `approxRank eps M` is achieved by an actual matrix witness. -/
theorem approxRank_spec {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    HasApproxRankLe M eps (approxRank eps M) :=
  Nat.sInf_mem (s := {r : Nat | HasApproxRankLe M eps r}) ⟨M.rank, hasApproxRankLe_self M heps⟩

/-- Upper-bound characterization: `approxRank eps M ≤ r` whenever `HasApproxRankLe M eps r`. -/
theorem approxRank_le_of_hasApproxRankLe {X Y : Type} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {eps : ℝ} {r : Nat} (h : HasApproxRankLe M eps r) :
    approxRank eps M ≤ r :=
  Nat.sInf_le h

/-- Exact equivalence `approxRank eps M ≤ r ↔ HasApproxRankLe M eps r` for `0 ≤ eps`. -/
theorem approxRank_le_iff {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps : ℝ} (heps : 0 ≤ eps) (r : Nat) :
    approxRank eps M ≤ r ↔ HasApproxRankLe M eps r :=
  ⟨fun h => hasApproxRankLe_mono_rank (approxRank_spec M heps) h, approxRank_le_of_hasApproxRankLe⟩

/-- Approximate rank is at most exact rank (`approxRank eps M ≤ M.rank`) for `0 ≤ eps`. -/
theorem approxRank_le_rank {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    approxRank eps M ≤ M.rank :=
  approxRank_le_of_hasApproxRankLe (hasApproxRankLe_self M heps)

/-- Approximate rank is antitone in the error tolerance `eps`. -/
theorem approxRank_mono_eps {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps₁ eps₂ : ℝ} (heps₁ : 0 ≤ eps₁) (hle : eps₁ ≤ eps₂) :
    approxRank eps₂ M ≤ approxRank eps₁ M :=
  approxRank_le_of_hasApproxRankLe (hasApproxRankLe_mono_eps (approxRank_spec M heps₁) hle)

/-- Every function `f` approximates itself with error `0 ≤ eps` at sparsity `fourierSparsity ℝ f`. -/
theorem hasFourierApproxSparsity_self {n : Nat} (f : Assignment n → ℝ)
    {eps : ℝ} (heps : 0 ≤ eps) :
    HasFourierApproxSparsity f eps (fourierSparsity ℝ f) :=
  ⟨f, le_rfl, fun z => by simpa using heps⟩

/-- For `0 ≤ eps`, `fourierApproxSparsity eps f` is achieved by an actual function witness. -/
theorem fourierApproxSparsity_spec {n : Nat} (f : Assignment n → ℝ)
    {eps : ℝ} (heps : 0 ≤ eps) :
    HasFourierApproxSparsity f eps (fourierApproxSparsity eps f) :=
  Nat.sInf_mem (s := {s : Nat | HasFourierApproxSparsity f eps s})
    ⟨fourierSparsity ℝ f, hasFourierApproxSparsity_self f heps⟩

/-- Upper-bound characterization for `fourierApproxSparsity`. -/
theorem fourierApproxSparsity_le_of_witness {n : Nat} {f : Assignment n → ℝ}
    {eps : ℝ} {s : Nat} (h : HasFourierApproxSparsity f eps s) :
    fourierApproxSparsity eps f ≤ s :=
  Nat.sInf_le h

/-! ## Section 2: XOR Spectral Bridge & Structural Closure of `approxRank` -/

/-- **XOR Approximate-Rank Spectral Upper Bound (`approxRank_xorMatrix_le_fourierApproxSparsity`):**
For every real function `f : Assignment n → ℝ` and `0 ≤ eps`,
`approxRank eps (xorMatrix f) ≤ fourierApproxSparsity eps f`. -/
theorem approxRank_xorMatrix_le_fourierApproxSparsity {n : Nat}
    (f : Assignment n → ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    approxRank eps (xorMatrix f) ≤ fourierApproxSparsity eps f := by
  obtain ⟨g, hsp, herr⟩ := fourierApproxSparsity_spec f heps
  refine approxRank_le_of_hasApproxRankLe ⟨xorMatrix g, ?_, fun x y => ?_⟩
  · rw [xorMatrix_rank_eq_fourierSparsity (F := ℝ) (by norm_num)]
    exact hsp
  · exact herr (vecXor x y)

/-- Subadditivity of matrix rank (`(A + B).rank ≤ A.rank + B.rank`). -/
theorem matrix_rank_add_le {X Y : Type} [Fintype X] [Fintype Y]
    (A B : Matrix X Y ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨U₁, V₁, hA⟩ := (rank_le_iff_exists_mul A A.rank).mp le_rfl
  obtain ⟨U₂, V₂, hB⟩ := (rank_le_iff_exists_mul B B.rank).mp le_rfl
  rw [rank_le_iff_exists_mul]
  let U : Matrix X (Fin (A.rank + B.rank)) ℝ := fun x k =>
    if hk : k.val < A.rank then U₁ x ⟨k.val, hk⟩ else U₂ x ⟨k.val - A.rank, by omega⟩
  let V : Matrix (Fin (A.rank + B.rank)) Y ℝ := fun k y =>
    if hk : k.val < A.rank then V₁ ⟨k.val, hk⟩ y else V₂ ⟨k.val - A.rank, by omega⟩ y
  refine ⟨U, V, ?_⟩
  ext x y
  have hAxy : A x y = (U₁ * V₁) x y := congrFun (congrFun hA x) y
  have hBxy : B x y = (U₂ * V₂) x y := congrFun (congrFun hB x) y
  rw [Matrix.add_apply, hAxy, hBxy, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_add (a := A.rank) (b := B.rank)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [U, V]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [U, V]

/-- Subadditivity of `approxRank`:
`approxRank (eps₁ + eps₂) (M₁ + M₂) ≤ approxRank eps₁ M₁ + approxRank eps₂ M₂`. -/
theorem approxRank_add_le {X Y : Type} [Fintype X] [Fintype Y]
    (M₁ M₂ : Matrix X Y ℝ) {eps₁ eps₂ : ℝ} (h₁ : 0 ≤ eps₁) (h₂ : 0 ≤ eps₂) :
    approxRank (eps₁ + eps₂) (M₁ + M₂) ≤ approxRank eps₁ M₁ + approxRank eps₂ M₂ := by
  obtain ⟨A₁, hr₁, he₁⟩ := approxRank_spec M₁ h₁
  obtain ⟨A₂, hr₂, he₂⟩ := approxRank_spec M₂ h₂
  refine approxRank_le_of_hasApproxRankLe ⟨A₁ + A₂, ?_, fun x y => ?_⟩
  · exact (matrix_rank_add_le A₁ A₂).trans (Nat.add_le_add hr₁ hr₂)
  · have htri : |(A₁ + A₂) x y - (M₁ + M₂) x y| = |(A₁ x y - M₁ x y) + (A₂ x y - M₂ x y)| := by
      simp only [Matrix.add_apply]; ring_nf
    rw [htri]
    exact (abs_add_le _ _).trans (add_le_add (he₁ x y) (he₂ x y))

/-- Negating a matrix preserves `approxRank`: `approxRank eps (-M) ≤ approxRank eps M`. -/
theorem approxRank_neg_le {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    approxRank eps (-M) ≤ approxRank eps M := by
  obtain ⟨A, hr, herr⟩ := approxRank_spec M heps
  refine approxRank_le_of_hasApproxRankLe ⟨-A, ?_, fun x y => ?_⟩
  · rw [rank_le_iff_exists_mul] at hr ⊢
    obtain ⟨U, V, hA⟩ := hr
    refine ⟨-U, V, ?_⟩
    rw [hA, Matrix.neg_mul]
  · simp only [Matrix.neg_apply]
    have hEq : |-A x y - -M x y| = |A x y - M x y| := by
      rw [← abs_neg]; ring_nf
    rw [hEq]
    exact herr x y

/-- All-ones matrix `J` has rank at most `1`. -/
theorem allOnes_rank_le_one (X Y : Type) [Fintype X] [Fintype Y] :
    (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)).rank ≤ 1 := by
  rw [rank_le_iff_exists_mul]
  let U : Matrix X (Fin 1) ℝ := fun _ _ => 1
  let V : Matrix (Fin 1) Y ℝ := fun _ _ => 1
  refine ⟨U, V, ?_⟩
  ext x y
  rw [Matrix.mul_apply]
  simp [U, V]

/-- Complementing a `{0, 1}` matrix `M ↦ 1 - M` increases `approxRank` by at most `1`. -/
theorem approxRank_one_sub_le {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    approxRank eps (fun x y => 1 - M x y) ≤ approxRank eps M + 1 := by
  let J : Matrix X Y ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have heq : (fun x y => 1 - M x y) = J + (-M) := by
    ext x y; simp [J, sub_eq_add_neg]
  rw [heq]
  have h1 := approxRank_add_le J (-M) (eps₁ := 0) (eps₂ := eps) le_rfl heps
  rw [zero_add] at h1
  have hJ : approxRank 0 J ≤ 1 := (approxRank_le_rank J le_rfl).trans (allOnes_rank_le_one X Y)
  have hM : approxRank eps (-M) ≤ approxRank eps M := approxRank_neg_le M heps
  omega

/-- Submatrix monotonicity: extracting a submatrix cannot increase `approxRank`. -/
theorem approxRank_submatrix_le {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (M : Matrix X Y ℝ) (σ : X' → X) (τ : Y' → Y) {eps : ℝ} (heps : 0 ≤ eps) :
    approxRank eps (M.submatrix σ τ) ≤ approxRank eps M := by
  obtain ⟨A, hr, herr⟩ := approxRank_spec M heps
  rw [rank_le_iff_exists_mul] at hr
  obtain ⟨U, V, hA⟩ := hr
  refine approxRank_le_of_hasApproxRankLe ⟨A.submatrix σ τ, ?_, fun x y => herr (σ x) (τ y)⟩
  rw [rank_le_iff_exists_mul]
  let U' : Matrix X' (Fin (approxRank eps M)) ℝ := fun x i => U (σ x) i
  let V' : Matrix (Fin (approxRank eps M)) Y' ℝ := fun i y => V i (τ y)
  refine ⟨U', V', ?_⟩
  ext x y
  rw [Matrix.submatrix_apply, hA, Matrix.mul_apply, Matrix.mul_apply]

/-- `{0, 1}` to `{±1}` conversion for XOR matrices:
`approxRank (2 * eps) (xorMatrix (boolSign ℝ f)) ≤ approxRank eps (xorMatrix (boolZeroOne ℝ f)) + 1`. -/
theorem approxRank_boolSign_le {n : Nat} (f : Assignment n → Bool)
    {eps : ℝ} (heps : 0 ≤ eps) :
    approxRank (2 * eps) (xorMatrix (boolSign ℝ f)) ≤
      approxRank eps (xorMatrix (boolZeroOne ℝ f)) + 1 := by
  obtain ⟨A, hr, herr⟩ := approxRank_spec (xorMatrix (boolZeroOne ℝ f)) heps
  let J : Matrix (Assignment n) (Assignment n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B : Matrix (Assignment n) (Assignment n) ℝ := J + ((-2 : ℝ) • A)
  have hB_rank : B.rank ≤ approxRank eps (xorMatrix (boolZeroOne ℝ f)) + 1 := by
    have hsmul : ((-2 : ℝ) • A).rank ≤ approxRank eps (xorMatrix (boolZeroOne ℝ f)) := by
      rw [rank_le_iff_exists_mul] at hr ⊢
      obtain ⟨U, V, hA⟩ := hr
      refine ⟨(-2 : ℝ) • U, V, ?_⟩
      rw [hA, Matrix.smul_mul]
    have hadd := matrix_rank_add_le J ((-2 : ℝ) • A)
    have hJ : J.rank ≤ 1 := allOnes_rank_le_one (Assignment n) (Assignment n)
    exact hadd.trans (Nat.add_le_add hJ hsmul) |>.trans (by omega)
  refine approxRank_le_of_hasApproxRankLe ⟨B, hB_rank, fun x y => ?_⟩
  have hrel : boolSign ℝ f (vecXor x y) = 1 - 2 * boolZeroOne ℝ f (vecXor x y) := by
    unfold boolSign boolZeroOne PNP.XORCommFourierSparsityCore.walshSignF
    cases f (vecXor x y) <;> norm_num
  have hdiff : B x y - xorMatrix (boolSign ℝ f) x y =
      -2 * (A x y - xorMatrix (boolZeroOne ℝ f) x y) := by
    have hJ1 : J x y = 1 := rfl
    change J x y + (-2 : ℝ) * A x y - boolSign ℝ f (vecXor x y) =
      -2 * (A x y - boolZeroOne ℝ f (vecXor x y))
    rw [hJ1, hrel]
    ring
  rw [hdiff, abs_mul]
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  linarith [herr x y]

/-! ## Section 3: Chattopadhyay–Mande–Sherif `O(m⁴)` Approximate-Rank Upper Bounds -/

/-- **Explicit `O(m⁴)` Approximate-Rank Upper Bound for `Sink_m ◦ XOR`
(`cms_sinkXOR_approxRank_le_explicit`):**
For every `m ≥ 1`, `approxRank (1 / 3) (sinkXORMatrix m) ≤ 168 * m ^ 4`. -/
theorem cms_sinkXOR_approxRank_le_explicit {m : Nat} (hm : 1 ≤ m) :
    approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4 := by
  obtain ⟨P, herr, hsp⟩ := exists_sinkFn_fourier_approx_oneThird hm
  have hfs : fourierApproxSparsity (1 / 3 : ℝ) (boolZeroOne ℝ (sinkFn m)) ≤ 168 * m ^ 4 :=
    fourierApproxSparsity_le_of_witness ⟨P, hsp, herr⟩
  exact (approxRank_xorMatrix_le_fourierApproxSparsity (boolZeroOne ℝ (sinkFn m))
    (by norm_num)).trans hfs

/-- **Polynomial Approximate-Rank Upper Bound for `Sink_m ◦ XOR`
(`cms_sinkXOR_approxRank_le_poly`):**
There exists an absolute constant `C_ub > 0` such that `rk_{1/3}(Sink_m ◦ XOR) ≤ C_ub · m⁴`
for every `m ≥ 1`. -/
theorem cms_sinkXOR_approxRank_le_poly :
    ∃ C_ub : Nat, 0 < C_ub ∧
      ∀ m : Nat, 1 ≤ m → approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ C_ub * m ^ 4 :=
  ⟨168, by norm_num, fun _ hm => cms_sinkXOR_approxRank_le_explicit hm⟩

/-- **Polynomial Approximate-Rank Upper Bound for `¬(Sink_m ◦ XOR)`
(`cms_noSinkXOR_approxRank_le_poly`):**
For every `m ≥ 1`, `approxRank (1 / 3) (noSinkXORMatrix m) ≤ 169 * m ^ 4`. -/
theorem cms_noSinkXOR_approxRank_le_poly {m : Nat} (hm : 1 ≤ m) :
    approxRank (1 / 3 : ℝ) (noSinkXORMatrix m) ≤ 169 * m ^ 4 := by
  have h1 : approxRank (1 / 3 : ℝ) (noSinkXORMatrix m) ≤
      approxRank (1 / 3 : ℝ) (sinkXORMatrix m) + 1 :=
    approxRank_one_sub_le (sinkXORMatrix m) (by norm_num)
  have h2 := cms_sinkXOR_approxRank_le_explicit hm
  have hm4 : 1 ≤ m ^ 4 := by
    have : 1 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
    simpa using this
  omega

/-- Exact identity `commMatrix ℝ (sinkXORFn m) = sinkXORMatrix m`. -/
theorem commMatrix_sinkXORFn_eq (m : Nat) :
    commMatrix ℝ (sinkXORFn m) = sinkXORMatrix m := by
  ext x y
  simp [commMatrix, sinkXORMatrix_apply]

/-- Exact identity `commMatrix ℝ (noSinkXORFn m) = noSinkXORMatrix m`. -/
theorem commMatrix_noSinkXORFn_eq (m : Nat) :
    commMatrix ℝ (noSinkXORFn m) = noSinkXORMatrix m := by
  ext x y
  simp [commMatrix, noSinkXORMatrix_apply]

/-- **Exponential Exact-Rank vs. Approximate-Rank Collapse on `Sink_m ◦ XOR`
(`cms_sinkXOR_exact_vs_approx_rank_collapse`):**
For every `m ≥ 1`, the exact real rank of `Sink_m ◦ XOR` is `1 + m * (2 ^ (m - 1) - m)` while its
`(1 / 3)`-approximate rank is at most `168 * m ^ 4`. -/
theorem cms_sinkXOR_exact_vs_approx_rank_collapse {m : Nat} (hm : 1 ≤ m) :
    (sinkXORMatrix m).rank = 1 + m * (2 ^ (m - 1) - m) ∧
    approxRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4 :=
  ⟨sinkXORMatrix_rank_eq hm, cms_sinkXOR_approxRank_le_explicit hm⟩

/-! ## Section 4: `ε`-Approximate Nonnegative Rank & Asymmetry Witness on `Sink_m ◦ XOR` -/

/-- Predicate `rk⁺_ε(M) ≤ r`: some nonnegative rank-`≤ r` real matrix `A` approximates `M`
uniformly within entrywise error `ε`. -/
def HasApproxNonnegRankLe {X Y : Type} (M : Matrix X Y ℝ) (eps : ℝ) (r : Nat) : Prop :=
  ∃ A : Matrix X Y ℝ, HasNonnegRank A r ∧ ∀ x y, |A x y - M x y| ≤ eps

/-- The `ε`-approximate nonnegative rank `rk⁺_ε(M)`. -/
noncomputable def approxNonnegRank {X Y : Type} (eps : ℝ) (M : Matrix X Y ℝ) : Nat :=
  sInf {r : Nat | HasApproxNonnegRankLe M eps r}

/-- Upper-bound characterization for `approxNonnegRank`. -/
theorem approxNonnegRank_le_of_witness {X Y : Type} {M : Matrix X Y ℝ} {eps : ℝ} {r : Nat}
    (h : HasApproxNonnegRankLe M eps r) : approxNonnegRank eps M ≤ r :=
  Nat.sInf_le h

/-- Every nonnegative matrix `M` has `approxRank eps M ≤ approxNonnegRank eps M` whenever
`HasApproxNonnegRankLe M eps r`. -/
theorem approxRank_le_of_hasApproxNonnegRankLe {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq Y] {M : Matrix X Y ℝ} {eps : ℝ} {r : Nat}
    (h : HasApproxNonnegRankLe M eps r) : approxRank eps M ≤ r := by
  obtain ⟨A, hnn, herr⟩ := h
  refine approxRank_le_of_hasApproxRankLe ⟨A, ?_, herr⟩
  exact PNP.ConicalJuntaAndNonnegRankCore.matrix_rank_le_of_hasNonnegRank hnn

/-- Each parity-hash XOR matrix `(x, y) ↦ parityHashInd A (vecXor x y)` admits an exact
nonnegative factorization of rank `2 ^ t`, via `1[A (x ⊕ y) = 0] = ∑_{w : Assignment t} 1[Ax = w] 1[Ay = w]`. -/
theorem parityHashInd_xor_hasNonnegRank {k t : Nat} (A : Fin t → Assignment k) :
    HasNonnegRank (xorMatrix (parityHashInd A)) (2 ^ t) := by
  let hashVec : Assignment k → Assignment t := fun x r => f2Dot (A r) x
  let e' : Fin (2 ^ t) ≃ Assignment t :=
    (Fin.castOrderIso (by simp [Assignment] : 2 ^ t = Fintype.card (Assignment t))).toEquiv.trans
      (Fintype.equivFin (Assignment t)).symm
  let U : Fin (2 ^ t) → Assignment k → ℝ := fun idx x =>
    if hashVec x = e' idx then 1 else 0
  let V : Fin (2 ^ t) → Assignment k → ℝ := fun idx y =>
    if hashVec y = e' idx then 1 else 0
  refine ⟨U, V, fun idx x => by dsimp only [U]; split_ifs <;> norm_num,
    fun idx y => by dsimp only [V]; split_ifs <;> norm_num, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hsum : (∑ idx : Fin (2 ^ t), U idx x * V idx y) =
      ∑ w : Assignment t, (if hashVec x = w then (1 : ℝ) else 0) *
        (if hashVec y = w then 1 else 0) :=
    Fintype.sum_equiv e' _ _ fun idx => rfl
  rw [hsum]
  rw [Finset.sum_eq_single (hashVec x)]
  · simp only [ite_true, one_mul]
    unfold xorMatrix parityHashInd
    have hiff : (∀ r : Fin t, f2Dot (A r) (vecXor x y) = false) ↔ hashVec y = hashVec x := by
      constructor
      · intro hall
        funext r
        have hr := hall r
        rw [f2Dot_xor_right] at hr
        dsimp only [hashVec]
        cases hx : f2Dot (A r) x <;> cases hy : f2Dot (A r) y <;> simp [hx, hy] at hr ⊢
      · intro heq r
        rw [f2Dot_xor_right]
        have hr : f2Dot (A r) y = f2Dot (A r) x := congrFun heq r
        rw [hr]
        cases f2Dot (A r) x <;> rfl
    by_cases h : hashVec y = hashVec x
    · simp [h, hiff.mpr h]
    · have hnot : ¬ ∀ r : Fin t, f2Dot (A r) (vecXor x y) = false := fun h' => h (hiff.mp h')
      simp [h, hnot]
  · intro w _ hne
    have hne' : hashVec x ≠ w := Ne.symm hne
    simp [hne']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Pulling back a nonnegative factorization along a row/column map preserves nonnegative rank. -/
theorem hasNonnegRank_pullback {X Y X' Y' : Type} {M : Matrix X Y ℝ} {r : Nat}
    (h : HasNonnegRank M r) (σ : X' → X) (τ : Y' → Y) :
    HasNonnegRank (M.submatrix σ τ) r :=
  PNP.ConicalJuntaAndNonnegRankCore.hasNonnegRank_submatrix h σ τ

/-- Finite sum of nonnegative-rank matrices has nonnegative rank at most the sum of ranks. -/
theorem hasNonnegRank_finset_sum {X Y ι : Type} (s : Finset ι)
    (M : ι → Matrix X Y ℝ) (r : ι → Nat)
    (h : ∀ i ∈ s, HasNonnegRank (M i) (r i)) :
    HasNonnegRank (∑ i ∈ s, M i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i,
        fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i, ?_⟩
      ext x y
      simp
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hasNonnegRank_add (h a (Finset.mem_insert_self a s'))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Asymmetry Witness — Polynomial Approximate Nonnegative Rank of `Sink_m ◦ XOR`
(`cms_sinkXOR_approxNonnegRank_le_poly`):**
Because each parity-hash indicator is itself a sum of `2^t` nonnegative rank-`1` equality
indicators, the unnegated matrix `sinkXORMatrix m` has **polynomial** `(1 / 3)`-approximate
nonnegative rank `≤ 168 * m ^ 4` — contrasting exponentially with the `2^{Ω(m)}` lower bound on
the complemented matrix `noSinkXORMatrix m = J - sinkXORMatrix m` proved in
`PNP.SinkXORRandomizedCommLBTheorem`. -/
theorem cms_sinkXOR_approxNonnegRank_le_poly {m : Nat} (hm : 1 ≤ m) :
    approxNonnegRank (1 / 3 : ℝ) (sinkXORMatrix m) ≤ 168 * m ^ 4 := by
  let δ : ℝ := (1 / 3 : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (by norm_num) hm_pos
  let t : Nat := Nat.clog 2 (12 * m)
  let s : Nat := 6 * m * (m - 1) + 1
  have hs : 1 ≤ s := Nat.le_add_left 1 _
  have ht : 4 / δ ≤ (2 : ℝ) ^ t := by
    have h1 : 4 / δ = ((12 * m : Nat) : ℝ) := by dsimp only [δ]; push_cast; field_simp [hm_pos.ne']; ring
    rw [h1]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (12 * m)
  have hks : ((m - 1 : Nat) : ℝ) ≤ (δ / 2) * (s : ℝ) := by
    have hs' : ((6 * m * (m - 1) : Nat) : ℝ) ≤ (s : ℝ) := by dsimp only [s]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left hs' (by positivity : (0 : ℝ) ≤ δ / 2)
    have hsimp : δ / 2 * ((6 * m * (m - 1) : Nat) : ℝ) = ((m - 1 : Nat) : ℝ) := by
      dsimp only [δ]; push_cast; field_simp [hm_pos.ne']; ring
    linarith
  obtain ⟨As, _, _, _, herr, _⟩ :=
    exists_zeroInd_parityHash_approx (m - 1) t s hs δ hδ ht hks
  let Pmat : Matrix (Assignment (m.choose 2)) (Assignment (m.choose 2)) ℝ :=
    ∑ v : Fin m, (s : ℝ)⁻¹ •
      ∑ j : Fin s, (xorMatrix (parityHashInd (As j))).submatrix
        (fun x => fun r => xor (x (incEdge m v r)) (incTarget m v r))
        (fun y => fun r => y (incEdge m v r))
  have hPmat_apply : ∀ x y : Assignment (m.choose 2),
      Pmat x y = ∑ v : Fin m, parityHashAvg As (incShiftVec m v (vecXor x y)) := by
    intro x y
    dsimp only [Pmat]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    unfold parityHashAvg
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.submatrix_apply, xorMatrix, Matrix.of_apply]
    congr 1
    funext r
    simp only [incShiftVec, vecXor]
    cases x (incEdge m v r) <;> cases y (incEdge m v r) <;> cases incTarget m v r <;> rfl
  have hPmat_nn : HasNonnegRank Pmat (m * (s * 2 ^ t)) := by
    have hsum_v : HasNonnegRank Pmat (∑ _v : Fin m, s * 2 ^ t) := by
      refine hasNonnegRank_finset_sum Finset.univ _ (fun _ => s * 2 ^ t) fun v _ => ?_
      have hs_nn : (0 : ℝ) ≤ (s : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg s)
      refine hasNonnegRank_smul (s : ℝ)⁻¹ hs_nn ?_
      have hsum_j := hasNonnegRank_finset_sum (Finset.univ : Finset (Fin s))
        (fun j => (xorMatrix (parityHashInd (As j))).submatrix
          (fun (x : Assignment (m.choose 2)) => fun r => xor (x (incEdge m v r)) (incTarget m v r))
          (fun (y : Assignment (m.choose 2)) => fun r => y (incEdge m v r)))
        (fun _ => 2 ^ t)
        (fun j _ => hasNonnegRank_pullback (parityHashInd_xor_hasNonnegRank (As j)) _ _)
      simpa using hsum_j
    simpa using hsum_v
  have hpow_le : 2 ^ t ≤ 24 * m := by
    have h := pow_clog_two_le_two_mul (n := 12 * m) (by omega)
    dsimp only [t]; omega
  have hs_le : s ≤ 7 * m ^ 2 := by
    have h1 : m - 1 ≤ m := Nat.sub_le m 1
    have h2 : 1 ≤ m ^ 2 := by nlinarith
    have h3 : 6 * m * (m - 1) ≤ 6 * m * m := Nat.mul_le_mul_left _ h1
    dsimp only [s]; nlinarith
  have hrank_le : m * (s * 2 ^ t) ≤ 168 * m ^ 4 := by
    calc
      m * (s * 2 ^ t) ≤ m * (7 * m ^ 2 * (24 * m)) := by gcongr
      _ = 168 * m ^ 4 := by ring
  refine approxNonnegRank_le_of_witness ⟨Pmat, hasNonnegRank_mono hrank_le hPmat_nn, fun x y => ?_⟩
  rw [hPmat_apply]
  simp only [sinkXORMatrix, xorMatrix, Matrix.of_apply]
  rw [sink_eq_sum_vertexSink ℝ m (vecXor x y), ← Finset.sum_sub_distrib]
  calc
    |∑ v : Fin m, (parityHashAvg As (incShiftVec m v (vecXor x y)) -
        boolZeroOne ℝ (vertexSink m v) (vecXor x y))|
        ≤ ∑ v : Fin m, |parityHashAvg As (incShiftVec m v (vecXor x y)) -
            boolZeroOne ℝ (vertexSink m v) (vecXor x y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin m, δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hb : boolZeroOne ℝ (vertexSink m v) (vecXor x y) =
              boolZeroOne ℝ (zeroInd (m - 1)) (incShiftVec m v (vecXor x y)) := by
            unfold boolZeroOne; rw [vertexSink_eq_zeroInd_incShiftVec]
          rw [hb]
          exact herr (incShiftVec m v (vecXor x y))
    _ = (m : ℝ) * δ := by simp
    _ = (1 / 3 : ℝ) := by dsimp only [δ]; field_simp [hm_pos.ne']

end PNP.CMSApproximateRankUpperBound
