/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Z2TopologicalSignRankCore
import PNP.RS10ForsterSignRankCore
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# GHIS Sign-Rank & Support-Rank of Exact Hamming Distance (`arXiv:2506.12022`)

This module formalizes the core theorems of Göös–Harms–Imbach–Sokolov,
*Sign-Rank of Hamming Distance* (`arXiv:2506.12022`), resolving the sign-rank and `UPP^{cc}`
complexity of exact `k`-Hamming distance `HD^n_k` and contrasting it against the topological
gapped Hamming distance `GHD^n_k` from `PNP.Z2TopologicalSignRankCore` (`arXiv:2604.01510`).

We credit the public Lean 4 communication-complexity developments in
`https://github.com/cslib-community/cslib-frontier`
(`Communication/{SignRank,Forster,QuadFormSignRank,PaturiSimon}.lean`) and
`https://github.com/open-goat/pequalnp-proofs` (`SignRank.lean`), building directly on the
`HasSignRankLe`, `signRank`, and Paturi–Simon `UPP^{cc}` bridge in `PNP.RS10ForsterSignRankCore`.

## Main Results

1. **Hamming Matrices & Support-Rank (`Section 1`):**
   - `hdExactBool`, `hdGeBool`, `hdLeBool`, `HasSupportRankLe`, `supportRank`.
   - `hdExact_zero_signRank_le_three`: exact equality (`k = 0`) has `signRank ≤ 3` independent of
     `n` via the 3D parabola `(t_x^2, -2 t_x, 1) · (1, t_y, t_y^2 - 1/2)`.
2. **Support-Rank Lower Bound (`Section 2`):**
   - `supportRank_diag_ge`: any `m × m` diagonal Boolean matrix has `supportRank ≥ m`.
   - `hdGe_supportRank_ge_two_pow`: embedding the `2^k × 2^k` identity submatrix yields
     `2 ^ k ≤ supportRank (hdGeBool n k)` for all `k ≤ n`.
3. **Support-Rank to Sign-Rank & Oracle-Tree Transfer (`Section 3`, GHIS Lemma 2.3):**
   - `supportRank_to_signRank_le`: `HasSupportRankLe F r → signRank (sgnMatrix F) ≤ r ^ 2 + 1`.
   - `supportRank_diff_to_signRank_le`: for `F₁ ∧ ¬F₂`, `signRank ≤ r₁ ^ 2 + r₂ ^ 2 + 1`.
   - `SupportRankOracleTree` & `oracleTree_signRank_le`: a depth-`q` decision tree querying
     support-rank `≤ r` oracles satisfies `signRank (sgnMatrix G) ≤ (r ^ 2 + 1) ^ q`.
4. **Vandermonde + Binary-Weight Cauchy–Binet Compression (`Section 4`, GHIS Lemma 3.3):**
   - `det_mul_diag_mul_transpose`: exact Cauchy–Binet expansion over any commutative ring.
   - `sum_two_pow_injective`: uniqueness of binary subset sums.
   - `ghis_hamming_det_compression`: constructs `A : (Fin n → Bool) → Matrix (Fin k) (Fin k) ℝ`
     with `(A x - A y).det ≠ 0 ↔ k ≤ hammingDist x y`.
5. **Determinant Addition Factorization & Main Theorems (`Section 5`, GHIS Thms 1.1 & 3.1):**
   - `det_add_rank_le_centralBinom`: `(A x + B y).det` factors with rank `≤ (2 * k).choose k ≤ 4^k`.
   - `ghis_hdGe_supportRank_two_sided`: `2 ^ k ≤ supportRank (hdGeBool n k) ≤ 4 ^ k` (`k ≤ n`).
   - `ghis_hdExact_signRank_le`: `signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1`
     (and `≤ 2 ^ (4 * k + 5)`), completely independent of `n`, with `UPP^{cc}` cost `≤ 4 * k + 7`.
   - `ghis_vs_fhv_hamming_dichotomy`: exact contrast between `HD^n_k` (dimension-independent
     `2^{O(k)}` sign-rank) and `GHD^n_k` (`k + 1 ≤ partialSignRank (GHD n k) ≤ 2 * k + 1`).
-/

namespace PNP.GHISLowerHammingSignRankCore

open scoped BigOperators Matrix
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP HasSignRankLe)
open PNP.RS10ForsterSignRankCore (IsSignMatrix sgnMatrix isSignMatrix_sgnMatrix
  hasSignRankLe_mono signRank signRank_spec signRank_le_iff paturi_simon_upp_of_signRank)
open PNP.Z2TopologicalSignRankCore (bitNot hammingDist GHD partialSignRank
  ghd_partialSignRank_two_sided)

/-! ## Section 1: Exact/Threshold Hamming Matrices & Support-Rank -/

/-- Exact `k`-Hamming distance Boolean predicate `HD^n_k(x, y) = [d_H(x, y) = k]`. -/
def hdExactBool (n k : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (hammingDist x y = k)

/-- Lower-threshold Hamming distance predicate `HD^n_{\ge k}(x, y) = [d_H(x, y) ≥ k]`. -/
def hdGeBool (n k : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (k ≤ hammingDist x y)

/-- Upper-threshold Hamming distance predicate `HD^n_{\le k}(x, y) = [d_H(x, y) ≤ k]`. -/
def hdLeBool (n k : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (hammingDist x y ≤ k)

/-- `hdExactBool n k` equals the Boolean difference `hdGeBool n k ∧ ¬hdGeBool n (k + 1)`. -/
theorem hdExactBool_eq_hdGe_and_not (n k : ℕ) (x y : Fin n → Bool) :
    hdExactBool n k x y = (hdGeBool n k x y && !hdGeBool n (k + 1) x y) := by
  dsimp only [hdExactBool, hdGeBool]
  by_cases h1 : k ≤ hammingDist x y <;> by_cases h2 : k + 1 ≤ hammingDist x y
  · have hne : hammingDist x y ≠ k := by omega
    simp [h1, h2, hne]
  · have heq : hammingDist x y = k := by omega
    simp [heq]
  · have hne : hammingDist x y ≠ k := by omega
    simp [h1, h2, hne]
  · have hne : hammingDist x y ≠ k := by omega
    simp [h1, h2, hne]

/-- Real support-rank witness of dimension at most `r`: a rank-`r` real matrix whose nonzero
support coincides identically with `{(x, y) | F x y = true}`. -/
def HasSupportRankLe {X Y : Type} (F : X → Y → Bool) (r : ℕ) : Prop :=
  ∃ (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ),
    ∀ x y, dotProduct (u x) (v y) ≠ 0 ↔ F x y = true

/-- Exact real support-rank of a Boolean matrix `F : X → Y → Bool`. -/
noncomputable def supportRank {X Y : Type} (F : X → Y → Bool) : ℕ := by
  classical
  exact if h : ∃ r, HasSupportRankLe F r then Nat.find h else 0

/-- Monotonicity of `HasSupportRankLe` in the dimension `r`. -/
theorem hasSupportRankLe_mono {X Y : Type} {F : X → Y → Bool} {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (h : HasSupportRankLe F r₁) : HasSupportRankLe F r₂ := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨fun x i => if hi : i.val < r₁ then u x ⟨i.val, hi⟩ else 0,
    fun y i => if hi : i.val < r₁ then v y ⟨i.val, hi⟩ else 0, fun x y => ?_⟩
  have hdot : dotProduct (fun i : Fin r₂ => if hi : i.val < r₁ then u x ⟨i.val, hi⟩ else 0)
      (fun i : Fin r₂ => if hi : i.val < r₁ then v y ⟨i.val, hi⟩ else 0) =
      dotProduct (u x) (v y) := by
    dsimp only [dotProduct]
    have hsplit : ∀ i : Fin r₂,
        (if hi : i.val < r₁ then u x ⟨i.val, hi⟩ else 0) *
          (if hi : i.val < r₁ then v y ⟨i.val, hi⟩ else 0) =
        if hi : i.val < r₁ then u x ⟨i.val, hi⟩ * v y ⟨i.val, hi⟩ else 0 := fun i => by
      by_cases hi : i.val < r₁ <;> simp [hi]
    simp_rw [hsplit]
    let S : Finset (Fin r₂) := Finset.univ.filter fun i : Fin r₂ => i.val < r₁
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      have hlt : ¬ i.val < r₁ := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      simp [hlt])]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  rw [hdot]; exact huv x y

/-- Every Boolean matrix on finite `X` has support-rank at most `|X|`. -/
theorem hasSupportRankLe_card_left {X Y : Type} [Fintype X] (F : X → Y → Bool) :
    HasSupportRankLe F (Fintype.card X) := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨fun x i => if e x = i then 1 else 0,
    fun y i => if F (e.symm i) y then 1 else 0, fun x y => ?_⟩
  have hdot : dotProduct (fun i => if e x = i then (1 : ℝ) else 0)
      (fun i => if F (e.symm i) y then (1 : ℝ) else 0) =
      if F x y then 1 else 0 := by
    dsimp only [dotProduct]
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ (e x)) h
  rw [hdot]
  cases F x y <;> simp

/-- `supportRank F` realizes `HasSupportRankLe` on finite `X`. -/
theorem supportRank_spec {X Y : Type} [Fintype X] (F : X → Y → Bool) :
    HasSupportRankLe F (supportRank F) := by
  classical
  have hex : ∃ r, HasSupportRankLe F r := ⟨Fintype.card X, hasSupportRankLe_card_left F⟩
  simpa only [supportRank, hex, ↓reduceDIte] using Nat.find_spec hex

/-- Characterization `supportRank F ≤ r ↔ HasSupportRankLe F r` on finite `X`. -/
theorem supportRank_le_iff {X Y : Type} [Fintype X] (F : X → Y → Bool) (r : ℕ) :
    supportRank F ≤ r ↔ HasSupportRankLe F r := by
  classical
  have hex : ∃ r, HasSupportRankLe F r := ⟨Fintype.card X, hasSupportRankLe_card_left F⟩
  constructor
  · intro hle; exact hasSupportRankLe_mono hle (supportRank_spec F)
  · intro h; simp only [supportRank, hex, ↓reduceDIte]; exact Nat.find_min' hex h

/-- Support-rank is monotone under pulling back along row/column maps. -/
theorem hasSupportRankLe_submatrix {X Y X' Y' : Type} {F : X → Y → Bool} {r : ℕ}
    (f : X' → X) (g : Y' → Y) (h : HasSupportRankLe F r) :
    HasSupportRankLe (fun x' y' => F (f x') (g y')) r := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨fun x' => u (f x'), fun y' => v (g y'), fun x' y' => huv (f x') (g y')⟩

/-- Exact `supportRank` monotonicity under submatrix restriction. -/
theorem supportRank_submatrix_le {X Y X' Y' : Type} [Fintype X] [Fintype X']
    (F : X → Y → Bool) (f : X' → X) (g : Y' → Y) :
    supportRank (fun x' y' => F (f x') (g y')) ≤ supportRank F :=
  (supportRank_le_iff _ _).mpr (hasSupportRankLe_submatrix f g (supportRank_spec F))

/-- **Equality / `HD^n_0` Sign-Rank `≤ 3` (`hdExact_zero_signRank_le_three`):**
For every `n`, exact `0`-Hamming distance (`x = y`) has `signRank ≤ 3` independent of `n`,
witnessed by the 3D parabola `(t_x^2, -2 t_x, 1) · (1, t_y, t_y^2 - 1/2) = (t_x - t_y)^2 - 1/2`. -/
theorem hdExact_zero_signRank_le_three (n : ℕ) :
    signRank (sgnMatrix (hdExactBool n 0)) ≤ 3 := by
  classical
  refine (signRank_le_iff (isSignMatrix_sgnMatrix _) 3).mpr ?_
  let e : (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) := Fintype.equivFin _
  let t : (Fin n → Bool) → ℝ := fun x => ((e x).val : ℝ)
  let u : (Fin n → Bool) → Fin 3 → ℝ := fun x i =>
    if i.val = 0 then (t x) ^ 2 else if i.val = 1 then -2 * t x else 1
  let v : (Fin n → Bool) → Fin 3 → ℝ := fun y i =>
    if i.val = 0 then 1 else if i.val = 1 then t y else (t y) ^ 2 - 1 / 2
  refine ⟨u, v, fun x y => ?_⟩
  have hdot : dotProduct (u x) (v y) = (t x - t y) ^ 2 - 1 / 2 := by
    simp only [dotProduct, Fin.sum_univ_three, u, v, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    ring
  rw [hdot]
  have hd0 : hammingDist x y = 0 ↔ x = y := by
    dsimp only [hammingDist]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h; funext i; by_contra hne; exact h (Finset.mem_univ i) hne
    · intro h i _; rw [h]; exact not_not.mpr rfl
  by_cases hxy : x = y
  · have hF : hdExactBool n 0 x y = true := by simp [hdExactBool, hd0.mpr hxy]
    rw [sgnMatrix, hF]; simp only [sgn, ↓reduceIte, hxy]; norm_num
  · have hF : hdExactBool n 0 x y = false := by
      simp [hdExactBool, show hammingDist x y ≠ 0 from fun h => hxy (hd0.mp h)]
    rw [sgnMatrix, hF]; simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hne : (e x).val ≠ (e y).val := fun hv => hxy (e.injective (Fin.ext hv))
    have hge1 : (1 : ℝ) ≤ |t x - t y| := by
      dsimp only [t]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((e x).val : ℝ) + 1 ≤ ((e y).val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : ((e y).val : ℝ) + 1 ≤ ((e x).val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hsq : (1 : ℝ) ≤ (t x - t y) ^ 2 := by
      have := sq_le_sq' (by linarith) hge1
      simpa [sq_abs] using this
    linarith

/-! ## Section 2: Support-Rank Lower Bound (`2^k ≤ supportRank (hdGeBool n k)`) -/

/-- Any `m × m` Boolean identity matrix has real support-rank at least `m`, since the left
factor vectors are linearly independent in `ℝ^r`. -/
theorem supportRank_diag_ge {m : ℕ} {F : Fin m → Fin m → Bool}
    (hdiag : ∀ i j, F i j = true ↔ i = j) :
    m ≤ supportRank F := by
  obtain ⟨u, v, huv⟩ := supportRank_spec F
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdot : dotProduct (∑ i : Fin m, c i • u i) (v j) = 0 := by rw [hc, zero_dotProduct]
    have hexp : dotProduct (∑ i : Fin m, c i • u i) (v j) = c j * dotProduct (u j) (v j) := by
      rw [sum_dotProduct, Finset.sum_eq_single j]
      · rw [smul_dotProduct, smul_eq_mul]
      · intro i _ hij
        have hz : dotProduct (u i) (v j) = 0 := by
          by_contra hne
          exact hij ((hdiag i j).mp ((huv i j).mp hne))
        rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hexp] at hdot
    have hnz : dotProduct (u j) (v j) ≠ 0 := (huv j j).mpr ((hdiag j j).mpr rfl)
    exact (mul_eq_zero.mp hdot).resolve_right hnz
  have hle := hlin.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using hle

/-- **Support-Rank Lower Bound for `HD^n_{\ge k}` (`arXiv:2506.12022`, Theorem 3.1 lower):**
For all `k ≤ n`, `2 ^ k ≤ supportRank (hdGeBool n k)`, obtained by restricting to the
`2^k × 2^k` identity submatrix `(a, 0^{n-k}) × (¬b, 0^{n-k})`. -/
theorem hdGe_supportRank_ge_two_pow {n k : ℕ} (hkn : k ≤ n) :
    2 ^ k ≤ supportRank (hdGeBool n k) := by
  classical
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_bool])).symm
  let rowEmb : Fin (2 ^ k) → (Fin n → Bool) := fun a i =>
    if h : i.val < k then e a ⟨i.val, h⟩ else false
  let colEmb : Fin (2 ^ k) → (Fin n → Bool) := fun b i =>
    if h : i.val < k then !(e b ⟨i.val, h⟩) else false
  have hdiag : ∀ a b : Fin (2 ^ k),
      hdGeBool n k (rowEmb a) (colEmb b) = true ↔ a = b := by
    intro a b
    dsimp only [hdGeBool]
    rw [decide_eq_true_eq]
    have hfilt : (Finset.univ.filter fun i : Fin n => rowEmb a i ≠ colEmb b i) =
        (Finset.univ.filter fun j : Fin k => e a j = e b j).map (Fin.castLEEmb hkn) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.coe_castLEEmb]
      constructor
      · intro hne
        by_cases hik : i.val < k
        · refine ⟨⟨i.val, hik⟩, ?_, Fin.ext rfl⟩
          dsimp only [rowEmb, colEmb] at hne
          simp only [hik, ↓reduceDIte] at hne
          cases ha : e a ⟨i.val, hik⟩ <;> cases hb : e b ⟨i.val, hik⟩ <;> simp_all
        · exfalso; dsimp only [rowEmb, colEmb] at hne; simp only [hik, ↓reduceDIte] at hne; exact hne rfl
      · rintro ⟨j, heq, rfl⟩
        dsimp only [rowEmb, colEmb]
        simp only [Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
        rw [heq]; cases e b j <;> decide
    have hcard : hammingDist (rowEmb a) (colEmb b) =
        (Finset.univ.filter fun j : Fin k => e a j = e b j).card := by
      dsimp only [hammingDist]; rw [hfilt, Finset.card_map]
    rw [hcard]
    constructor
    · intro hge
      have hfull : (Finset.univ.filter fun j : Fin k => e a j = e b j) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm
          ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp))
          (by simpa using hge))
      apply e.injective; funext j
      have hj : j ∈ Finset.univ.filter fun j : Fin k => e a j = e b j := by
        rw [hfull]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    · intro hab; rw [hab]; simp
  exact le_trans (supportRank_diag_ge hdiag) (supportRank_submatrix_le _ rowEmb colEmb)

/-! ## Section 3: Support-Rank to Sign-Rank & Oracle-Tree Transfer (GHIS Lemma 2.3) -/

/-- Squaring a rank-`r` real factorization yields a rank-`r^2` factorization whose dot products are
the exact squares of the original dot products. -/
theorem sq_dotProduct_rank_le {X Y : Type} {r : ℕ} (u : X → Fin r → ℝ) (v : Y → Fin r → ℝ) :
    ∃ (U : X → Fin (r * r) → ℝ) (V : Y → Fin (r * r) → ℝ),
      ∀ x y, dotProduct (U x) (V y) = (dotProduct (u x) (v y)) ^ 2 := by
  let e : Fin r × Fin r ≃ Fin (r * r) := finProdFinEquiv
  refine ⟨fun x k => u x (e.symm k).1 * u x (e.symm k).2,
    fun y k => v y (e.symm k).1 * v y (e.symm k).2, fun x y => ?_⟩
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Single-Oracle Support-Rank to Sign-Rank Bound (`supportRank_to_signRank_le`):**
If `HasSupportRankLe F r` on finite `X × Y`, then `signRank (sgnMatrix F) ≤ r ^ 2 + 1`. -/
theorem supportRank_to_signRank_le {X Y : Type} [Fintype X] [Fintype Y]
    {F : X → Y → Bool} {r : ℕ} (hF : HasSupportRankLe F r) :
    signRank (sgnMatrix F) ≤ r * r + 1 := by
  classical
  obtain ⟨u, v, huv⟩ := hF
  obtain ⟨U, V, hUV⟩ := sq_dotProduct_rank_le u v
  let posSet : Finset (X × Y) := Finset.univ.filter fun p => F p.1 p.2 = true
  let ε : ℝ := if hne : posSet.Nonempty then
    (posSet.inf' hne fun p => dotProduct (U p.1) (V p.2)) / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hne
    · refine half_pos ?_; rw [Finset.lt_inf'_iff]; intro p hp
      rw [hUV]; exact sq_pos_of_ne_zero ((huv p.1 p.2).mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  refine (signRank_le_iff (isSignMatrix_sgnMatrix F) (r * r + 1)).mpr ?_
  let U' : X → Fin (r * r + 1) → ℝ := fun x k =>
    if hk : k.val < r * r then -(U x ⟨k.val, hk⟩) else ε
  let V' : Y → Fin (r * r + 1) → ℝ := fun y k =>
    if hk : k.val < r * r then V y ⟨k.val, hk⟩ else 1
  refine ⟨U', V', fun x y => ?_⟩
  have hdot : dotProduct (U' x) (V' y) = ε - dotProduct (U x) (V y) := by
    dsimp only [dotProduct]
    rw [Fin.sum_univ_castSucc]
    have hlast : U' x (Fin.last (r * r)) * V' y (Fin.last (r * r)) = ε := by simp [U', V']
    have hfront : (∑ i : Fin (r * r), U' x i.castSucc * V' y i.castSucc) =
        -dotProduct (U x) (V y) := by
      dsimp only [dotProduct]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [U', V', i.isLt]
    rw [hlast, hfront]; dsimp only [dotProduct]; ring
  rw [hdot]
  cases hFxy : F x y
  · rw [sgnMatrix, hFxy]; simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hz : dotProduct (u x) (v y) = 0 := by
      by_contra hne; have := (huv x y).mp hne; rw [hFxy] at this; cases this
    rw [hUV, hz, zero_pow two_ne_zero]; linarith
  · rw [sgnMatrix, hFxy]; simp only [sgn, ↓reduceIte]
    have hmem : (x, y) ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFxy⟩
    have hne : posSet.Nonempty := ⟨(x, y), hmem⟩
    have hle : posSet.inf' hne (fun p => dotProduct (U p.1) (V p.2)) ≤ dotProduct (U x) (V y) :=
      Finset.inf'_le _ hmem
    have hinf_pos : 0 < posSet.inf' hne (fun p => dotProduct (U p.1) (V p.2)) := by
      rw [Finset.lt_inf'_iff]; intro p hp
      rw [hUV]; exact sq_pos_of_ne_zero ((huv p.1 p.2).mpr (Finset.mem_filter.mp hp).2)
    have hε_eq : ε = (posSet.inf' hne fun p => dotProduct (U p.1) (V p.2)) / 2 := by
      dsimp only [ε]; simp [hne]
    rw [hε_eq]; linarith

/-- **Conjunction `F₁ ∧ ¬F₂` Sign-Rank Bound (`supportRank_diff_to_signRank_le`):**
If `HasSupportRankLe F₁ r₁` and `HasSupportRankLe F₂ r₂` on finite `X × Y`, then
`signRank (sgnMatrix (fun x y => F₁ x y && !F₂ x y)) ≤ r₁^2 + r₂^2 + 1`. -/
theorem supportRank_diff_to_signRank_le {X Y : Type} [Fintype X] [Fintype Y]
    {F₁ F₂ : X → Y → Bool} {r₁ r₂ : ℕ}
    (h1 : HasSupportRankLe F₁ r₁) (h2 : HasSupportRankLe F₂ r₂) :
    signRank (sgnMatrix (fun x y => F₁ x y && !F₂ x y)) ≤ r₁ * r₁ + r₂ * r₂ + 1 := by
  classical
  obtain ⟨u₁, v₁, huv₁⟩ := h1
  obtain ⟨u₂, v₂, huv₂⟩ := h2
  obtain ⟨U₁, V₁, hUV₁⟩ := sq_dotProduct_rank_le u₁ v₁
  obtain ⟨U₂, V₂, hUV₂⟩ := sq_dotProduct_rank_le u₂ v₂
  let d₁ : X → Y → ℝ := fun x y => dotProduct (U₁ x) (V₁ y)
  let d₂ : X → Y → ℝ := fun x y => dotProduct (U₂ x) (V₂ y)
  have hd1_nn : ∀ x y, 0 ≤ d₁ x y := fun x y => by dsimp only [d₁]; rw [hUV₁]; exact sq_nonneg _
  have hd2_nn : ∀ x y, 0 ≤ d₂ x y := fun x y => by dsimp only [d₂]; rw [hUV₂]; exact sq_nonneg _
  have hd1_zero : ∀ x y, F₁ x y = false → d₁ x y = 0 := fun x y hf => by
    dsimp only [d₁]; rw [hUV₁]
    have : dotProduct (u₁ x) (v₁ y) = 0 := by
      by_contra hne; have := (huv₁ x y).mp hne; rw [hf] at this; cases this
    rw [this]; ring
  have hd2_zero : ∀ x y, F₂ x y = false → d₂ x y = 0 := fun x y hf => by
    dsimp only [d₂]; rw [hUV₂]
    have : dotProduct (u₂ x) (v₂ y) = 0 := by
      by_contra hne; have := (huv₂ x y).mp hne; rw [hf] at this; cases this
    rw [this]; ring
  let pos1 : Finset (X × Y) := Finset.univ.filter fun p => F₁ p.1 p.2 = true
  let pos2 : Finset (X × Y) := Finset.univ.filter fun p => F₂ p.1 p.2 = true
  let ε₁ : ℝ := if hne : pos1.Nonempty then (pos1.inf' hne fun p => d₁ p.1 p.2) / 2 else 1
  let ε₂ : ℝ := if hne : pos2.Nonempty then pos2.inf' hne fun p => d₂ p.1 p.2 else 1
  let M₁ : ℝ := ∑ p : X × Y, d₁ p.1 p.2
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]; split_ifs with hne
    · refine half_pos ?_; rw [Finset.lt_inf'_iff]; intro p hp
      dsimp only [d₁]; rw [hUV₁]
      exact sq_pos_of_ne_zero ((huv₁ p.1 p.2).mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  have hε₂_pos : 0 < ε₂ := by
    dsimp only [ε₂]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro p hp
      dsimp only [d₂]; rw [hUV₂]
      exact sq_pos_of_ne_zero ((huv₂ p.1 p.2).mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  have hM₁_ge : ∀ x y, d₁ x y ≤ M₁ := fun x y =>
    Finset.single_le_sum (fun p _ => hd1_nn p.1 p.2) (Finset.mem_univ (x, y))
  let C : ℝ := (M₁ + 1) / ε₂
  have hC_pos : 0 < C := div_pos (by
    have : 0 ≤ M₁ := Finset.sum_nonneg fun p _ => hd1_nn p.1 p.2
    linarith) hε₂_pos
  refine (signRank_le_iff (isSignMatrix_sgnMatrix _) (r₁ * r₁ + r₂ * r₂ + 1)).mpr ?_
  let U' : X → Fin (r₁ * r₁ + r₂ * r₂ + 1) → ℝ := fun x k =>
    if h1 : k.val < r₁ * r₁ then -(U₁ x ⟨k.val, h1⟩)
    else if h2 : k.val < r₁ * r₁ + r₂ * r₂ then C * U₂ x ⟨k.val - r₁ * r₁, by omega⟩
    else ε₁
  let V' : Y → Fin (r₁ * r₁ + r₂ * r₂ + 1) → ℝ := fun y k =>
    if h1 : k.val < r₁ * r₁ then V₁ y ⟨k.val, h1⟩
    else if h2 : k.val < r₁ * r₁ + r₂ * r₂ then V₂ y ⟨k.val - r₁ * r₁, by omega⟩
    else 1
  refine ⟨U', V', fun x y => ?_⟩
  have hdot : dotProduct (U' x) (V' y) = C * d₂ x y - d₁ x y + ε₁ := by
    dsimp only [dotProduct]
    rw [Fin.sum_univ_castSucc]
    have hlast : U' x (Fin.last _) * V' y (Fin.last _) = ε₁ := by simp [U', V']
    rw [hlast, Fin.sum_univ_add]
    have hsum1 : (∑ i : Fin (r₁ * r₁),
        U' x (Fin.castAdd (r₂ * r₂) i).castSucc * V' y (Fin.castAdd (r₂ * r₂) i).castSucc) =
        -d₁ x y := by
      dsimp only [d₁, dotProduct]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [U', V', i.isLt]
    have hsum2 : (∑ i : Fin (r₂ * r₂),
        U' x (Fin.natAdd (r₁ * r₁) i).castSucc * V' y (Fin.natAdd (r₁ * r₁) i).castSucc) =
        C * d₂ x y := by
      dsimp only [d₂, dotProduct]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ (r₁ * r₁ + i.val < r₁ * r₁) := by omega
      have hlt : r₁ * r₁ + i.val < r₁ * r₁ + r₂ * r₂ := by omega
      simp only [U', V', Fin.val_castSucc, Fin.val_natAdd, hnot, hlt, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta]
      ring
    rw [hsum1, hsum2]; ring
  rw [hdot]
  cases hF1 : F₁ x y <;> cases hF2 : F₂ x y
  · rw [sgnMatrix, hF1, hF2]; simp [sgn, hd1_zero x y hF1, hd2_zero x y hF2, hε₁_pos]
  · rw [sgnMatrix, hF1, hF2]; simp only [Bool.false_and, sgn, Bool.false_eq_true, ↓reduceIte,
      one_mul]
    rw [hd1_zero x y hF1]; have := hd2_nn x y; nlinarith
  · rw [sgnMatrix, hF1, hF2]; simp only [Bool.not_false, Bool.and_true, sgn, ↓reduceIte]
    rw [hd2_zero x y hF2, mul_zero, zero_sub]
    have hmem : (x, y) ∈ pos1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF1⟩
    have hne : pos1.Nonempty := ⟨(x, y), hmem⟩
    have hle : pos1.inf' hne (fun p => d₁ p.1 p.2) ≤ d₁ x y := Finset.inf'_le _ hmem
    have hinf_pos : 0 < pos1.inf' hne (fun p => d₁ p.1 p.2) := by
      rw [Finset.lt_inf'_iff]; intro p hp
      dsimp only [d₁]; rw [hUV₁]
      exact sq_pos_of_ne_zero ((huv₁ p.1 p.2).mpr (Finset.mem_filter.mp hp).2)
    have hε_eq : ε₁ = (pos1.inf' hne fun p => d₁ p.1 p.2) / 2 := by dsimp only [ε₁]; simp [hne]
    rw [hε_eq]; linarith
  · rw [sgnMatrix, hF1, hF2]; simp only [Bool.not_true, Bool.and_false, sgn, Bool.false_eq_true,
      ↓reduceIte, one_mul]
    have hmem : (x, y) ∈ pos2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF2⟩
    have hne : pos2.Nonempty := ⟨(x, y), hmem⟩
    have hle : ε₂ ≤ d₂ x y := by
      have : ε₂ = pos2.inf' hne fun p => d₂ p.1 p.2 := by dsimp only [ε₂]; simp [hne]
      rw [this]; exact Finset.inf'_le _ hmem
    have hCd2 : M₁ + 1 ≤ C * d₂ x y := by
      have h1 : C * ε₂ = M₁ + 1 := div_mul_cancel₀ _ (ne_of_gt hε₂_pos)
      have h2 : C * ε₂ ≤ C * d₂ x y := mul_le_mul_of_nonneg_left hle (le_of_lt hC_pos)
      linarith
    have hM := hM₁_ge x y
    linarith

/-- Depth-`q` decision tree querying Boolean matrices of support-rank at most `r`
(`arXiv:2506.12022`, Lemma 2.3). -/
inductive SupportRankOracleTree (X Y : Type) (r : ℕ) : ℕ → Type where
  -- Constant leaf outputting `b`.
  | leaf (b : Bool) : SupportRankOracleTree X Y r 0
  -- Branch querying an oracle `F` with `HasSupportRankLe F r`.
  | branch {q : ℕ} (F : X → Y → Bool) (hF : HasSupportRankLe F r)
      (onTrue onFalse : SupportRankOracleTree X Y r q) : SupportRankOracleTree X Y r (q + 1)

/-- Evaluation of a `SupportRankOracleTree` on `(x, y)`. -/
def SupportRankOracleTree.eval {X Y : Type} {r q : ℕ} :
    SupportRankOracleTree X Y r q → X → Y → Bool
  | .leaf b, _, _ => b
  | .branch F _ onTrue onFalse, x, y =>
      if F x y then onTrue.eval x y else onFalse.eval x y

/-- **Support-Rank Oracle-Tree Transfer (`arXiv:2506.12022`, Lemma 2.3):**
Any Boolean function computed by a depth-`q` decision tree querying support-rank `≤ r` oracles
has `signRank ≤ (r ^ 2 + 1) ^ q`. -/
theorem oracleTree_signRank_le {X Y : Type} [Fintype X] [Fintype Y] {r q : ℕ}
    (T : SupportRankOracleTree X Y r q) :
    HasSignRankLe (sgnMatrix T.eval) ((r * r + 1) ^ q) := by
  classical
  induction T with
  | leaf b =>
    refine ⟨fun _ _ => sgn b, fun _ _ => 1, fun x y => ?_⟩
    simp only [SupportRankOracleTree.eval, sgnMatrix, dotProduct, mul_one]
    cases b <;> norm_num [sgn]
  | @branch q F hF onTrue onFalse ihT ihF =>
    obtain ⟨u, v, huv⟩ := hF
    obtain ⟨U, V, hUV⟩ := sq_dotProduct_rank_le u v
    obtain ⟨u1, v1, h1⟩ := ihT
    obtain ⟨u2, v2, h2⟩ := ihF
    let d : ℕ := (r * r + 1) ^ q
    let S : X → Y → ℝ := fun x y => dotProduct (U x) (V y)
    let R1 : X → Y → ℝ := fun x y => dotProduct (u1 x) (v1 y)
    let R2 : X → Y → ℝ := fun x y => dotProduct (u2 x) (v2 y)
    let posS : Finset (X × Y) := Finset.univ.filter fun p => F p.1 p.2 = true
    let ε : ℝ := if hne : posS.Nonempty then
      posS.inf' hne fun p => S p.1 p.2 * |R1 p.1 p.2| else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro p hp
        have hSp : 0 < S p.1 p.2 := by
          dsimp only [S]; rw [hUV]
          exact sq_pos_of_ne_zero ((huv p.1 p.2).mpr (Finset.mem_filter.mp hp).2)
        have hR1 : 0 < |R1 p.1 p.2| := by
          have := h1 p.1 p.2
          have hne0 : R1 p.1 p.2 ≠ 0 := fun hz => by
            dsimp only [R1] at hz; rw [hz, mul_zero] at this; exact lt_irrefl 0 this
          exact abs_pos.mpr hne0
        exact mul_pos hSp hR1
      · exact zero_lt_one
    let M : ℝ := ∑ p : X × Y, |R2 p.1 p.2|
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ => abs_nonneg _
    let C : ℝ := (M + 1) / ε
    have hC_pos : 0 < C := div_pos (by linarith) hε_pos
    have hrank : (r * r + 1) ^ (q + 1) = r * r * d + d := by
      dsimp only [d]; rw [pow_succ']; ring
    let eIdx : Fin (r * r * d + d) ≃ Fin ((r * r + 1) ^ (q + 1)) := finCongr hrank.symm
    let eProd : Fin (r * r) × Fin d ≃ Fin (r * r * d) := finProdFinEquiv
    let uNew : X → Fin ((r * r + 1) ^ (q + 1)) → ℝ := fun x idx =>
      let k := eIdx.symm idx
      if hk : k.val < r * r * d then
        let p := eProd.symm ⟨k.val, hk⟩
        C * U x p.1 * u1 x p.2
      else
        u2 x ⟨k.val - r * r * d, by omega⟩
    let vNew : Y → Fin ((r * r + 1) ^ (q + 1)) → ℝ := fun y idx =>
      let k := eIdx.symm idx
      if hk : k.val < r * r * d then
        let p := eProd.symm ⟨k.val, hk⟩
        V y p.1 * v1 y p.2
      else
        v2 y ⟨k.val - r * r * d, by omega⟩
    refine ⟨uNew, vNew, fun x y => ?_⟩
    have hdot : dotProduct (uNew x) (vNew y) = C * S x y * R1 x y + R2 x y := by
      dsimp only [dotProduct]
      rw [← Equiv.sum_comp eIdx]
      simp only [uNew, vNew, Equiv.symm_apply_apply]
      rw [Fin.sum_univ_add]
      have hfront : (∑ i : Fin (r * r * d),
          (if hk : (Fin.castAdd d i).val < r * r * d then
            C * U x (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).1 *
              u1 x (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).2
            else u2 x ⟨(Fin.castAdd d i).val - r * r * d, by omega⟩) *
          (if hk : (Fin.castAdd d i).val < r * r * d then
            V y (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).1 *
              v1 y (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).2
            else v2 y ⟨(Fin.castAdd d i).val - r * r * d, by omega⟩)) =
          C * S x y * R1 x y := by
        have hsimp : ∀ i : Fin (r * r * d),
            (if hk : (Fin.castAdd d i).val < r * r * d then
              C * U x (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).1 *
                u1 x (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).2
              else u2 x ⟨(Fin.castAdd d i).val - r * r * d, by omega⟩) *
            (if hk : (Fin.castAdd d i).val < r * r * d then
              V y (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).1 *
                v1 y (eProd.symm ⟨(Fin.castAdd d i).val, hk⟩).2
              else v2 y ⟨(Fin.castAdd d i).val - r * r * d, by omega⟩) =
            C * (U x (eProd.symm i).1 * V y (eProd.symm i).1) *
              (u1 x (eProd.symm i).2 * v1 y (eProd.symm i).2) := fun i => by
          simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]; ring
        simp_rw [hsimp]
        rw [← Equiv.sum_comp eProd]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        dsimp only [S, R1, dotProduct]
        rw [Finset.mul_sum (a := C), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      have hback : (∑ j : Fin d,
          (if hk : (Fin.natAdd (r * r * d) j).val < r * r * d then
            C * U x (eProd.symm ⟨(Fin.natAdd (r * r * d) j).val, hk⟩).1 *
              u1 x (eProd.symm ⟨(Fin.natAdd (r * r * d) j).val, hk⟩).2
            else u2 x ⟨(Fin.natAdd (r * r * d) j).val - r * r * d, by omega⟩) *
          (if hk : (Fin.natAdd (r * r * d) j).val < r * r * d then
            V y (eProd.symm ⟨(Fin.natAdd (r * r * d) j).val, hk⟩).1 *
              v1 y (eProd.symm ⟨(Fin.natAdd (r * r * d) j).val, hk⟩).2
            else v2 y ⟨(Fin.natAdd (r * r * d) j).val - r * r * d, by omega⟩)) = R2 x y := by
        dsimp only [R2, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (r * r * d + j.val < r * r * d) := by omega
        simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      rw [hfront, hback]
    rw [hdot]
    by_cases hFxy : F x y = true
    · simp only [sgnMatrix, SupportRankOracleTree.eval, hFxy, ↓reduceIte]
      have hsgn : sgn (onTrue.eval x y) * R1 x y = |R1 x y| := by
        have hp : 0 < sgn (onTrue.eval x y) * R1 x y := h1 x y
        cases hT : onTrue.eval x y
        · rw [hT] at hp; simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul] at hp ⊢
          exact (abs_of_pos hp).symm
        · rw [hT] at hp; simp only [sgn, ↓reduceIte] at hp ⊢
          rw [abs_of_neg (by linarith)]; ring
      have hmem : (x, y) ∈ posS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFxy⟩
      have hne : posS.Nonempty := ⟨(x, y), hmem⟩
      have hle : ε ≤ S x y * |R1 x y| := by
        have : ε = posS.inf' hne fun p => S p.1 p.2 * |R1 p.1 p.2| := by
          dsimp only [ε]; simp [hne]
        rw [this]; exact Finset.inf'_le _ hmem
      have hCprod : M + 1 ≤ C * (S x y * |R1 x y|) := by
        have h1' : C * ε = M + 1 := div_mul_cancel₀ _ (ne_of_gt hε_pos)
        have h2' : C * ε ≤ C * (S x y * |R1 x y|) := mul_le_mul_of_nonneg_left hle (le_of_lt hC_pos)
        linarith
      have hR2_bd : |sgn (onTrue.eval x y) * R2 x y| ≤ M := by
        rw [abs_mul, show |sgn (onTrue.eval x y)| = 1 by cases onTrue.eval x y <;> simp [sgn],
          one_mul]
        exact Finset.single_le_sum (f := fun p : X × Y => |R2 p.1 p.2|)
          (fun p _ => abs_nonneg _) (Finset.mem_univ (x, y))
      have hmain : sgn (onTrue.eval x y) * (C * S x y * R1 x y + R2 x y) =
          C * (S x y * |R1 x y|) + sgn (onTrue.eval x y) * R2 x y := by
        rw [mul_add, ← hsgn]; ring
      rw [hmain]
      have hlo := (abs_le.mp hR2_bd).1
      linarith
    · have hFf : F x y = false := Bool.eq_false_iff.mpr hFxy
      simp only [sgnMatrix, SupportRankOracleTree.eval, hFf, Bool.false_eq_true, ↓reduceIte]
      have hS0 : S x y = 0 := by
        dsimp only [S]; rw [hUV]
        have : dotProduct (u x) (v y) = 0 := by
          by_contra hne; exact hFxy ((huv x y).mp hne)
        rw [this]; ring
      rw [hS0, mul_zero, zero_mul, zero_add]
      exact h2 x y

/-! ## Section 4: Vandermonde + Binary-Weight Cauchy–Binet Compression (GHIS Lemma 3.3) -/

/-- Uniqueness of binary subset sums: if `∑_{i ∈ S} 2^i = ∑_{i ∈ T} 2^i` for `S, T ⊆ Fin n`,
then `S = T`. -/
theorem sum_two_pow_injective : ∀ {n : ℕ} {S T : Finset (Fin n)},
    (∑ i ∈ S, 2 ^ i.val) = (∑ i ∈ T, 2 ^ i.val) → S = T
  | 0, S, T, _ => Subsingleton.elim S T
  | n + 1, S, T, h => by
    let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.succ ∈ S
    let T' : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.succ ∈ T
    have hsplit : ∀ U : Finset (Fin (n + 1)),
        (∑ i ∈ U, 2 ^ i.val) =
          (if (0 : Fin (n + 1)) ∈ U then 1 else 0) +
            2 * ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.succ ∈ U), 2 ^ j.val := fun U => by
      have h1 : (∑ i ∈ U, 2 ^ i.val) = ∑ i : Fin (n + 1), if i ∈ U then 2 ^ i.val else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Fin.sum_univ_succ]
      have h2 : (∑ j : Fin n, if j.succ ∈ U then 2 ^ j.succ.val else 0) =
          2 * ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.succ ∈ U), 2 ^ j.val := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [Fin.val_succ, pow_succ']
        · ring
      simp only [Fin.val_zero, pow_zero, h2]
    rw [hsplit S, hsplit T] at h
    have h0 : (0 : Fin (n + 1)) ∈ S ↔ (0 : Fin (n + 1)) ∈ T := by
      by_cases hS0 : (0 : Fin (n + 1)) ∈ S <;> by_cases hT0 : (0 : Fin (n + 1)) ∈ T
      · exact ⟨fun _ => hT0, fun _ => hS0⟩
      · simp [hS0, hT0] at h; omega
      · simp [hS0, hT0] at h; omega
      · exact ⟨fun hs => absurd hs hS0, fun ht => absurd ht hT0⟩
    have hrest : (∑ j ∈ S', 2 ^ j.val) = (∑ j ∈ T', 2 ^ j.val) := by
      dsimp only [S', T']
      by_cases hS0 : (0 : Fin (n + 1)) ∈ S
      · have hT0 : (0 : Fin (n + 1)) ∈ T := h0.mp hS0
        simp [hS0, hT0] at h; omega
      · have hT0 : (0 : Fin (n + 1)) ∉ T := fun ht => hS0 (h0.mpr ht)
        simp [hS0, hT0] at h; omega
    have hEq' : S' = T' := sum_two_pow_injective hrest
    ext i
    refine Fin.cases h0 (fun j => ?_) i
    have hj : j ∈ S' ↔ j ∈ T' := by rw [hEq']
    simpa [S', T'] using hj

/-- Square `k × k` column-submatrix of `V : Matrix (Fin k) (Fin n) R` indexed by a `k`-subset
`S : Finset (Fin n)` in canonical ascending order. -/
def colSubmatrix {R : Type*} {k n : ℕ} (V : Matrix (Fin k) (Fin n) R)
    (S : Finset (Fin n)) (hS : S.card = k) : Matrix (Fin k) (Fin k) R :=
  fun r c => V r (S.orderEmbOfFin hS c)

/-- **Cauchy–Binet Expansion for `V · Diag(d) · V^T` (`det_mul_diag_mul_transpose`):**
Over any commutative ring `R`, for `M r c = ∑ i, d i * V r i * V c i`,
`M.det = ∑_{|S| = k} (∏ i ∈ S, d i) * (colSubmatrix V S hS).det ^ 2`. -/
theorem det_mul_diag_mul_transpose {R : Type*} [CommRing R] {k n : ℕ}
    (V : Matrix (Fin k) (Fin n) R) (d : Fin n → R) :
    (Matrix.of fun r c : Fin k => ∑ i : Fin n, d i * V r i * V c i).det =
      ∑ S : { S : Finset (Fin n) // S.card = k },
        (∏ i ∈ S.1, d i) * (colSubmatrix V S.1 S.2).det ^ 2 := by
  classical
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : R) * ∏ r : Fin k, (∑ i : Fin n, d i * V (σ r) i * V r i) =
        ∑ f : Fin k → Fin n,
          (∏ r : Fin k, d (f r)) * (∏ r : Fin k, V r (f r)) *
            ((Equiv.Perm.sign σ : R) * ∏ r : Fin k, V (σ r) (f r)) := fun σ => by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod : (∏ r : Fin k, d (f r) * V (σ r) (f r) * V r (f r)) =
        (∏ r : Fin k, d (f r)) * (∏ r : Fin k, V r (f r)) * (∏ r : Fin k, V (σ r) (f r)) := by
      simp only [Finset.prod_mul_distrib]; ring
    rw [hprod]; ring
  simp_rw [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin k → Fin n,
      (∑ σ : Equiv.Perm (Fin k),
        (∏ r : Fin k, d (f r)) * (∏ r : Fin k, V r (f r)) *
          ((Equiv.Perm.sign σ : R) * ∏ r : Fin k, V (σ r) (f r))) =
      (∏ r : Fin k, d (f r)) * (∏ r : Fin k, V r (f r)) *
        (Matrix.of fun r c : Fin k => V r (f c)).det := fun f => by
    rw [← Finset.mul_sum, Matrix.det_apply]
    simp_rw [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  simp_rw [hinner]
  let injF : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  rw [← Finset.sum_subset (Finset.subset_univ injF) (fun f _ hnot => by
    have hni : ¬ Function.Injective f := fun hi =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨c₁, c₂, hfeq, hne⟩ := hni
    have hdet0 : (Matrix.of fun r c : Fin k => V r (f c)).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r => by simp [hfeq])
    rw [hdet0, mul_zero])]
  let ePair : { S : Finset (Fin n) // S.card = k } × Equiv.Perm (Fin k) ≃
      { f : Fin k → Fin n // f ∈ injF } :=
    { toFun := fun ⟨S, τ⟩ =>
        ⟨fun r => S.1.orderEmbOfFin S.2 (τ r),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (S.1.orderEmbOfFin S.2).injective.comp τ.injective⟩⟩
      invFun := fun ⟨f, hf⟩ =>
        let hfi : Function.Injective f := (Finset.mem_filter.mp hf).2
        let S : Finset (Fin n) := Finset.univ.image f
        have hSc : S.card = k := by
          simpa [S] using Finset.card_image_of_injective Finset.univ hfi
        let emb := S.orderEmbOfFin hSc
        have hmem : ∀ r : Fin k, f r ∈ S := fun r => Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        let eS : Fin k ≃ S := (S.orderIsoOfFin hSc).toEquiv
        let τ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective (fun r => eS.symm ⟨f r, hmem r⟩)
            ((Finite.injective_iff_bijective).mp fun r₁ r₂ h => by
              have h1 := congrArg (fun x => (eS x).1) h
              simp only [Equiv.apply_symm_apply] at h1
              exact hfi h1)
        ⟨⟨S, hSc⟩, τ⟩
      left_inv := fun ⟨⟨S, hS⟩, τ⟩ => by
        let f : Fin k → Fin n := fun r => S.orderEmbOfFin hS (τ r)
        have himg : Finset.univ.image f = S := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          constructor
          · rintro ⟨r, rfl⟩; exact S.orderEmbOfFin_mem hS (τ r)
          · intro hx
            let j := (S.orderIsoOfFin hS).symm ⟨x, hx⟩
            refine ⟨τ.symm j, ?_⟩
            change ((S.orderIsoOfFin hS) (τ (τ.symm j))).1 = x
            rw [Equiv.apply_symm_apply]
            exact congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hx⟩)
        have hord_congr : ∀ (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k),
            A = B → ∀ j : Fin k, A.orderEmbOfFin hA j = B.orderEmbOfFin hB j := by
          rintro A _ hA hB rfl j; rfl
        apply Prod.ext
        · exact Subtype.ext himg
        · apply Equiv.ext; intro r
          let hSc : (Finset.univ.image f).card = k := by rw [himg]; exact hS
          let eS := ((Finset.univ.image f).orderIsoOfFin hSc).toEquiv
          change eS.symm ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩ = τ r
          rw [Equiv.symm_apply_eq]
          apply Subtype.ext
          change S.orderEmbOfFin hS (τ r) = (Finset.univ.image f).orderEmbOfFin hSc (τ r)
          exact (hord_congr _ S hSc hS himg (τ r)).symm
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext r
        let hfi : Function.Injective f := (Finset.mem_filter.mp hf).2
        let S : Finset (Fin n) := Finset.univ.image f
        have hSc : S.card = k := by
          simpa [S] using Finset.card_image_of_injective Finset.univ hfi
        have := congrArg Subtype.val
          ((S.orderIsoOfFin hSc).apply_symm_apply
            ⟨f r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
        exact this }
  rw [← Finset.sum_coe_sort injF]
  rw [← Equiv.sum_comp ePair]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      (∏ r : Fin k, d (S.1.orderEmbOfFin S.2 (τ r))) *
        (∏ r : Fin k, V r (S.1.orderEmbOfFin S.2 (τ r))) *
        (Matrix.of fun r c : Fin k => V r (S.1.orderEmbOfFin S.2 (τ c))).det =
      (∏ i ∈ S.1, d i) * (colSubmatrix V S.1 S.2).det *
        ((Equiv.Perm.sign τ : R) * ∏ r : Fin k, V r (S.1.orderEmbOfFin S.2 (τ r))) := fun τ => by
    have hd_eq : (∏ r : Fin k, d (S.1.orderEmbOfFin S.2 (τ r))) = ∏ i ∈ S.1, d i := by
      rw [Equiv.prod_comp τ (fun r => d (S.1.orderEmbOfFin S.2 r))]
      rw [← Finset.prod_attach S.1]
      exact Equiv.prod_comp (S.1.orderIsoOfFin S.2).toEquiv (fun x : { i // i ∈ S.1 } => d x.1)
    have hdet_eq : (Matrix.of fun r c : Fin k => V r (S.1.orderEmbOfFin S.2 (τ c))).det =
        (Equiv.Perm.sign τ : R) * (colSubmatrix V S.1 S.2).det := by
      have hsub : (Matrix.of fun r c : Fin k => V r (S.1.orderEmbOfFin S.2 (τ c))) =
          (colSubmatrix V S.1 S.2).submatrix id τ := rfl
      rw [hsub, Matrix.det_permute']
    rw [hd_eq, hdet_eq]; ring
  simp only [ePair, Equiv.coe_fn_mk]
  simp_rw [hterm, ← Finset.mul_sum]
  have hdetT : (∑ τ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign τ : R) * ∏ r : Fin k, V r (S.1.orderEmbOfFin S.2 (τ r))) =
      (colSubmatrix V S.1 S.2).det := by
    rw [← Matrix.det_transpose (colSubmatrix V S.1 S.2), Matrix.det_apply]
    simp_rw [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdetT]; ring

/-- **GHIS Determinantal Hamming Compression (`arXiv:2506.12022`, Lemma 3.3):**
For every `n, k : ℕ`, there exists `A : (Fin n → Bool) → Matrix (Fin k) (Fin k) ℝ` such that
`(A x - A y).det ≠ 0 ↔ k ≤ hammingDist x y`. -/
theorem ghis_hamming_det_compression (n k : ℕ) :
    ∃ A : (Fin n → Bool) → Matrix (Fin k) (Fin k) ℝ,
      ∀ x y : Fin n → Bool, (A x - A y).det ≠ 0 ↔ k ≤ hammingDist x y := by
  classical
  let α : Fin n → ℝ := fun i => ((i.val + 1 : ℕ) : ℝ)
  let V : Matrix (Fin k) (Fin n) ℝ := fun r i => (α i) ^ r.val
  let VP : Matrix (Fin k) (Fin n) (Polynomial ℝ) := fun r i => Polynomial.C (V r i)
  have hsub_ne : ∀ (S : Finset (Fin n)) (hS : S.card = k),
      (colSubmatrix V S hS).det ≠ 0 := by
    intro S hS
    have hV_eq : (colSubmatrix V S hS)ᵀ = Matrix.vandermonde (fun r : Fin k => α (S.orderEmbOfFin hS r)) := by
      ext r c; simp [colSubmatrix, V, Matrix.vandermonde]
    rw [← Matrix.det_transpose, hV_eq, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : i < j := Finset.mem_Ioi.mp hj
    have hval : (S.orderEmbOfFin hS i).val < (S.orderEmbOfFin hS j).val :=
      (S.orderEmbOfFin hS).strictMono hlt
    have hltR : α (S.orderEmbOfFin hS i) < α (S.orderEmbOfFin hS j) := by
      dsimp only [α]; exact_mod_cast Nat.add_lt_add_right hval 1
    exact sub_ne_zero.mpr (ne_of_gt hltR)
  let δ : (Fin n → Bool) → (Fin n → Bool) → Fin n → ℝ := fun x y i =>
    (if x i then (1 : ℝ) else 0) - (if y i then (1 : ℝ) else 0)
  let P : (Fin n → Bool) → (Fin n → Bool) → Polynomial ℝ := fun x y =>
    (Matrix.of fun r c : Fin k =>
      ∑ i : Fin n, (Polynomial.C (δ x y i) * Polynomial.X ^ (2 ^ i.val)) * VP r i * VP c i).det
  have hP_eval : ∀ x y t,
      (P x y).eval t =
        (Matrix.of fun r c : Fin k =>
          ∑ i : Fin n, (δ x y i * t ^ (2 ^ i.val)) * V r i * V c i).det := fun x y t => by
    dsimp only [P]
    change (Polynomial.evalRingHom t)
      (Matrix.of fun r c : Fin k =>
        ∑ i : Fin n, (Polynomial.C (δ x y i) * Polynomial.X ^ (2 ^ i.val)) * VP r i * VP c i).det = _
    rw [RingHom.map_det]
    congr 1; ext r c
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [VP]; ring
  have hP_eq : ∀ x y,
      P x y = ∑ S : { S : Finset (Fin n) // S.card = k },
        Polynomial.C ((∏ i ∈ S.1, δ x y i) * (colSubmatrix V S.1 S.2).det ^ 2) *
          Polynomial.X ^ (∑ i ∈ S.1, 2 ^ i.val) := fun x y => by
    dsimp only [P]
    rw [det_mul_diag_mul_transpose]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hdetC : (colSubmatrix VP S.1 S.2).det = Polynomial.C (colSubmatrix V S.1 S.2).det := by
      change (Polynomial.C.mapMatrix (colSubmatrix V S.1 S.2)).det =
        Polynomial.C (colSubmatrix V S.1 S.2).det
      exact (RingHom.map_det Polynomial.C (colSubmatrix V S.1 S.2)).symm
    have hprod : (∏ i ∈ S.1, Polynomial.C (δ x y i) * Polynomial.X ^ (2 ^ i.val)) =
        Polynomial.C (∏ i ∈ S.1, δ x y i) * Polynomial.X ^ (∑ i ∈ S.1, 2 ^ i.val) := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hdetC, hprod, ← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul]
  have hP_ne : ∀ x y, k ≤ hammingDist x y → P x y ≠ 0 := by
    intro x y hge h0
    let diff : Finset (Fin n) := Finset.univ.filter fun i : Fin n => x i ≠ y i
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq (s := diff) (n := k) hge
    let deg : ℕ := ∑ i ∈ S₀, 2 ^ i.val
    have hcoeff : (P x y).coeff deg =
        (∏ i ∈ S₀, δ x y i) * (colSubmatrix V S₀ hS₀card).det ^ 2 := by
      rw [hP_eq, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (⟨S₀, hS₀card⟩ : { S : Finset (Fin n) // S.card = k })]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, deg, ↓reduceIte, mul_one]
      · intro S _ hSne
        have hdeg_ne : (∑ i ∈ S.1, 2 ^ i.val) ≠ deg := fun heq =>
          hSne (Subtype.ext (sum_two_pow_injective heq))
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hdeg_ne, ↓reduceIte,
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0, Polynomial.coeff_zero] at hcoeff
    have hprod_ne : (∏ i ∈ S₀, δ x y i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have hne : x i ≠ y i := (Finset.mem_filter.mp (hS₀sub hi)).2
      dsimp only [δ]; cases hx : x i <;> cases hy : y i <;> simp_all
    exact mul_ne_zero hprod_ne (pow_ne_zero 2 (hsub_ne S₀ hS₀card)) hcoeff.symm
  have hP_zero : ∀ x y, hammingDist x y < k → P x y = 0 := by
    intro x y hlt
    rw [hP_eq]
    refine Finset.sum_eq_zero fun S _ => ?_
    have hex : ∃ i ∈ S.1, x i = y i := by
      by_contra hall; push Not at hall
      have hsub : S.1 ⊆ Finset.univ.filter fun i : Fin n => x i ≠ y i := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i hi⟩
      have := Finset.card_le_card hsub
      rw [S.2] at this; dsimp only [hammingDist] at hlt; omega
    obtain ⟨i, hiS, hxyi⟩ := hex
    have hδ0 : δ x y i = 0 := by dsimp only [δ]; rw [hxyi, sub_self]
    rw [Finset.prod_eq_zero hiS hδ0, zero_mul, map_zero, zero_mul]
  let goodPairs : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter fun p => k ≤ hammingDist p.1 p.2
  let Q : Polynomial ℝ := ∏ p ∈ goodPairs, P p.1 p.2
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    hP_ne p.1 p.2 (Finset.mem_filter.mp hp).2
  have hinf : ∃ t : ℝ, Q.eval t ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set ℝ) ⊆ (Q.roots.toFinset : Set ℝ) := fun t _ => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
        Polynomial.IsRoot.def]
      exact hall t
    exact Set.infinite_univ ((Q.roots.toFinset.finite_toSet).subset hsub)
  obtain ⟨t₀, ht₀⟩ := hinf
  let A : (Fin n → Bool) → Matrix (Fin k) (Fin k) ℝ := fun x r c =>
    ∑ i : Fin n, ((if x i then (1 : ℝ) else 0) * t₀ ^ (2 ^ i.val)) * V r i * V c i
  refine ⟨A, fun x y => ?_⟩
  have hdiff : A x - A y =
      Matrix.of fun r c : Fin k => ∑ i : Fin n, (δ x y i * t₀ ^ (2 ^ i.val)) * V r i * V c i := by
    ext r c
    change A x r c - A y r c = _
    dsimp only [A, δ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff, ← hP_eval x y t₀]
  constructor
  · intro hne; by_contra hlt
    have hz := hP_zero x y (Nat.lt_of_not_ge hlt)
    rw [hz, Polynomial.eval_zero] at hne; exact hne rfl
  · intro hge h0
    apply ht₀
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hge⟩) h0

/-! ## Section 5: Determinant Factorization & Main GHIS Theorems (Thms 1.1 & 3.1) -/

/-- Canonical index set of pairs `(S, T)` of subsets of `Fin k` with equal cardinality. -/
private abbrev EqCardPair (k : ℕ) :=
  { p : Finset (Fin k) × Finset (Fin k) // p.1.card = p.2.card }

/-- Exact cardinality of `EqCardPair k` equals the central binomial coefficient `(2 * k).choose k`
(via Vandermonde's identity). -/
private theorem card_eqCardPair (k : ℕ) :
    Fintype.card (EqCardPair k) = (2 * k).choose k := by
  classical
  let s : Finset (Finset (Fin k) × Finset (Fin k)) :=
    Finset.univ.filter fun p => p.1.card = p.2.card
  have hcard : Fintype.card (EqCardPair k) = s.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hbi : s = (Finset.range (k + 1)).biUnion (fun j =>
      ((Finset.univ : Finset (Fin k)).powersetCard j) ×ˢ
        ((Finset.univ : Finset (Fin k)).powersetCard j)) := by
    ext ⟨A, B⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; refine ⟨A.card, ?_, rfl, h.symm⟩
      have := Finset.card_le_univ A; simp at this; omega
    · rintro ⟨j, _, hA, hB⟩; rw [hA, hB]
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ j ∈ Finset.range (k + 1),
        (((Finset.univ : Finset (Fin k)).powersetCard j) ×ˢ
          ((Finset.univ : Finset (Fin k)).powersetCard j)).card =
        k.choose j * k.choose (k - j) := fun j hj => by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Nat.choose_symm hjk]
    rw [Finset.sum_congr rfl hterm, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => k.choose a * k.choose b) k, ← Nat.add_choose_eq, two_mul]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; rintro ⟨A, B⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_powersetCard] at h1 h2
    exact hij (h1.1.2.symm.trans h2.1.2)

/-- Central binomial bound `(2 * k).choose k ≤ 4 ^ k`. -/
theorem centralBinom_le_four_pow (k : ℕ) : (2 * k).choose k ≤ 4 ^ k := by
  calc (2 * k).choose k
      ≤ ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (2 * k) := Nat.sum_range_choose (2 * k)
    _ = 4 ^ k := by rw [pow_mul]; norm_num

/-- Block permutation on `Fin k` built from permutations on `S` and `Sᶜ`. -/
private def blockPerm {k : ℕ} (S : Finset (Fin k)) (σ₁ : Equiv.Perm { i : Fin k // i ∈ S })
    (σ₂ : Equiv.Perm { i : Fin k // i ∉ S }) : Equiv.Perm (Fin k) where
  toFun := fun i => if h : i ∈ S then (σ₁ ⟨i, h⟩).1 else (σ₂ ⟨i, h⟩).1
  invFun := fun i => if h : i ∈ S then (σ₁.symm ⟨i, h⟩).1 else (σ₂.symm ⟨i, h⟩).1
  left_inv := fun i => by
    by_cases h : i ∈ S
    · simp only [h, ↓reduceDIte, (σ₁ ⟨i, h⟩).2, Subtype.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte, (σ₂ ⟨i, h⟩).2, Subtype.eta, Equiv.symm_apply_apply]
  right_inv := fun i => by
    by_cases h : i ∈ S
    · simp only [h, ↓reduceDIte, (σ₁.symm ⟨i, h⟩).2, Subtype.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, (σ₂.symm ⟨i, h⟩).2, Subtype.eta, Equiv.apply_symm_apply]

/-- The sign of `blockPerm S σ₁ σ₂` is the product of the signs of `σ₁` and `σ₂`. -/
private theorem blockPerm_sign {k : ℕ} (S : Finset (Fin k))
    (σ₁ : Equiv.Perm { i : Fin k // i ∈ S }) (σ₂ : Equiv.Perm { i : Fin k // i ∉ S }) :
    Equiv.Perm.sign (blockPerm S σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  have hcomp : blockPerm S σ₁ σ₂ = (Equiv.Perm.ofSubtype σ₁) * (Equiv.Perm.ofSubtype σ₂) := by
    ext i; simp only [Equiv.Perm.mul_apply, blockPerm]
    by_cases h : i ∈ S
    · have h2 : (Equiv.Perm.ofSubtype σ₂) i = i :=
        Equiv.Perm.ofSubtype_apply_of_not_mem σ₂ (not_not.mpr h)
      rw [h2, Equiv.Perm.ofSubtype_apply_of_mem σ₁ h]; simp [h]
    · have h2 : (Equiv.Perm.ofSubtype σ₂) i = (σ₂ ⟨i, h⟩).1 :=
        Equiv.Perm.ofSubtype_apply_of_mem σ₂ h
      have hns : (σ₂ ⟨i, h⟩).1 ∉ S := (σ₂ ⟨i, h⟩).2
      rw [h2, Equiv.Perm.ofSubtype_apply_of_not_mem σ₁ hns]; simp [h]
  rw [hcomp, map_mul, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_ofSubtype]

/-- Existence of a permutation mapping `S` onto `T` whenever `S.card = T.card`. -/
private theorem exists_perm_image_eq {k : ℕ} (S T : Finset (Fin k)) (hST : S.card = T.card) :
    ∃ φ : Equiv.Perm (Fin k), S.image φ = T := by
  classical
  have hc_eq : Sᶜ.card = Tᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hST]
  let e1 : S ≃ T := Fintype.equivOfCardEq (by simp [hST])
  let e2 : { i : Fin k // i ∉ S } ≃ { i : Fin k // i ∉ T } :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card { i : Fin k // i ∉ S } = Sᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
      have h2 : Fintype.card { i : Fin k // i ∉ T } = Tᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
      rw [h1, h2, hc_eq])
  let φ : Equiv.Perm (Fin k) :=
    { toFun := fun i => if h : i ∈ S then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
      invFun := fun j => if h : j ∈ T then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ S
        · simp only [h, ↓reduceDIte, (e1 ⟨i, h⟩).2, Subtype.eta, Equiv.symm_apply_apply]
        · have hnt : (e2 ⟨i, h⟩).1 ∉ T := (e2 ⟨i, h⟩).2
          simp only [h, ↓reduceDIte, hnt, Subtype.eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases h : j ∈ T
        · simp only [h, ↓reduceDIte, (e1.symm ⟨j, h⟩).2, Subtype.eta, Equiv.apply_symm_apply]
        · have hns : (e2.symm ⟨j, h⟩).1 ∉ S := (e2.symm ⟨j, h⟩).2
          simp only [h, ↓reduceDIte, hns, Subtype.eta, Equiv.apply_symm_apply] }
  refine ⟨φ, ?_⟩
  ext j; simp only [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩; simp [φ, hi, (e1 ⟨i, hi⟩).2]
  · intro hj; refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
    simp [φ, (e1.symm ⟨j, hj⟩).2]

/-- Bijection between `Perm S × Perm Sᶜ` and `{σ : Perm (Fin k) | S.image σ = T}` given a fixed
permutation `φ` with `S.image φ = T`. -/
private def permImageEquiv {k : ℕ} (S T : Finset (Fin k)) (φ : Equiv.Perm (Fin k))
    (hφ : S.image φ = T) :
    Equiv.Perm { i : Fin k // i ∈ S } × Equiv.Perm { i : Fin k // i ∉ S } ≃
      { σ : Equiv.Perm (Fin k) // S.image σ = T } where
  toFun := fun ⟨σ₁, σ₂⟩ => ⟨φ * blockPerm S σ₁ σ₂, by
    rw [← hφ]; ext j; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; refine ⟨(σ₁ ⟨i, hi⟩).1, (σ₁ ⟨i, hi⟩).2, ?_⟩
      simp [blockPerm, hi]
    · rintro ⟨i, hi, rfl⟩; refine ⟨(σ₁.symm ⟨i, hi⟩).1, (σ₁.symm ⟨i, hi⟩).2, ?_⟩
      simp [blockPerm]⟩
  invFun := fun ⟨σ, hσ⟩ =>
    let τ : Equiv.Perm (Fin k) := φ⁻¹ * σ
    have hτS : ∀ i : Fin k, τ i ∈ S ↔ i ∈ S := fun i => by
      have himg : S.image τ = S := by
        ext a; simp only [Finset.mem_image, τ, Equiv.Perm.mul_apply]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hmem : σ b ∈ T := by rw [← hσ]; exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
          rw [← hφ] at hmem
          rcases Finset.mem_image.mp hmem with ⟨c, hc, hce⟩
          have : φ⁻¹ (σ b) = c := by rw [← hce]; simp [Equiv.Perm.inv_def]
          rw [this]; exact hc
        · intro ha
          have hmem : φ a ∈ T := by rw [← hφ]; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
          rw [← hσ] at hmem
          rcases Finset.mem_image.mp hmem with ⟨b, hb, hbe⟩
          refine ⟨b, hb, ?_⟩
          rw [hbe]; simp [Equiv.Perm.inv_def]
      constructor
      · intro hmem
        by_contra hni
        have h1 : τ i ∈ S.image τ := himg.symm ▸ hmem
        rcases Finset.mem_image.mp h1 with ⟨b, hb, hbe⟩
        exact hni (τ.injective hbe ▸ hb)
      · intro hi; exact himg ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
    let σ₁ : Equiv.Perm { i : Fin k // i ∈ S } :=
      { toFun := fun i => ⟨τ i.1, (hτS i.1).mpr i.2⟩
        invFun := fun i => ⟨τ⁻¹ i.1, (hτS (τ⁻¹ i.1)).mp (by simp [Equiv.Perm.inv_def, i.2])⟩
        left_inv := fun i => Subtype.ext (by simp [Equiv.Perm.inv_def])
        right_inv := fun i => Subtype.ext (by simp [Equiv.Perm.inv_def]) }
    let σ₂ : Equiv.Perm { i : Fin k // i ∉ S } :=
      { toFun := fun i => ⟨τ i.1, mt (hτS i.1).mp i.2⟩
        invFun := fun i => ⟨τ⁻¹ i.1, fun hmem => i.2 (by
          have h1 := (hτS (τ⁻¹ i.1)).mpr hmem
          simpa [Equiv.Perm.inv_def] using h1)⟩
        left_inv := fun i => Subtype.ext (by simp [Equiv.Perm.inv_def])
        right_inv := fun i => Subtype.ext (by simp [Equiv.Perm.inv_def]) }
    ⟨σ₁, σ₂⟩
  left_inv := fun ⟨σ₁, σ₂⟩ => by
    apply Prod.ext <;> (ext i; simp [blockPerm, i.2])
  right_inv := fun ⟨σ, _⟩ => by
    apply Subtype.ext; ext i
    simp only [Equiv.Perm.mul_apply, blockPerm]
    by_cases h : i ∈ S <;> simp

/-- **Determinant-Addition Factorization (`arXiv:2506.12022`, Prop. 3.4 / Lemma 3.6):**
For any families of `k × k` real matrices `A : X → Matrix (Fin k) (Fin k) ℝ` and
`B : Y → Matrix (Fin k) (Fin k) ℝ`, the determinant `(A x + B y).det` has real rank at most
`(2 * k).choose k`. -/
theorem det_add_rank_le_centralBinom {X Y : Type} {k : ℕ}
    (A : X → Matrix (Fin k) (Fin k) ℝ) (B : Y → Matrix (Fin k) (Fin k) ℝ) :
    ∃ (u : X → Fin ((2 * k).choose k) → ℝ) (v : Y → Fin ((2 * k).choose k) → ℝ),
      ∀ x y, (A x + B y).det = dotProduct (u x) (v y) := by
  classical
  let phi : EqCardPair k → Equiv.Perm (Fin k) := fun p =>
    Classical.choose (exists_perm_image_eq p.1.1 p.1.2 p.2)
  have hphi : ∀ p : EqCardPair k, p.1.1.image (phi p) = p.1.2 := fun p =>
    Classical.choose_spec (exists_perm_image_eq p.1.1 p.1.2 p.2)
  let eIdx : EqCardPair k ≃ Fin ((2 * k).choose k) := Fintype.equivFinOfCardEq (card_eqCardPair k)
  let uP : X → EqCardPair k → ℝ := fun x p =>
    (Equiv.Perm.sign (phi p) : ℝ) *
      ∑ σ₁ : Equiv.Perm { i : Fin k // i ∈ p.1.1 },
        (Equiv.Perm.sign σ₁ : ℝ) * ∏ i : { i : Fin k // i ∈ p.1.1 }, A x ((phi p) (σ₁ i).1) i.1
  let vP : Y → EqCardPair k → ℝ := fun y p =>
    ∑ σ₂ : Equiv.Perm { i : Fin k // i ∉ p.1.1 },
      (Equiv.Perm.sign σ₂ : ℝ) * ∏ i : { i : Fin k // i ∉ p.1.1 }, B y ((phi p) (σ₂ i).1) i.1
  refine ⟨fun x j => uP x (eIdx.symm j), fun y j => vP y (eIdx.symm j), fun x y => ?_⟩
  have hdot : dotProduct (fun j => uP x (eIdx.symm j)) (fun j => vP y (eIdx.symm j)) =
      ∑ p : EqCardPair k, uP x p * vP y p := by
    dsimp only [dotProduct]; rw [← Equiv.sum_comp eIdx]; simp only [Equiv.symm_apply_apply]
  rw [hdot, Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  have hprod_add : ∀ σ : Equiv.Perm (Fin k),
      ∏ i : Fin k, (A x + B y) (σ i) i =
        ∑ S : Finset (Fin k), (∏ i ∈ S, A x (σ i) i) * (∏ i ∈ Sᶜ, B y (σ i) i) := fun σ => by
    simp only [Matrix.add_apply]; exact Fintype.prod_add _ _
  simp_rw [hprod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hgroup : ∀ S : Finset (Fin k),
      (∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, A x (σ i) i) * (∏ i ∈ Sᶜ, B y (σ i) i))) =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => S.card = T.card),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => S.image σ = T),
          (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, A x (σ i) i) * (∏ i ∈ Sᶜ, B y (σ i) i)) := by
    intro S
    rw [← Finset.sum_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨S.image σ, (Finset.card_image_of_injective S σ.injective).symm, rfl⟩
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  simp_rw [hgroup]
  let G : Finset (Fin k) × Finset (Fin k) → ℝ := fun q =>
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => q.1.image σ = q.2),
      (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ q.1, A x (σ i) i) * (∏ i ∈ q.1ᶜ, B y (σ i) i))
  have hsum_eq : (∑ S : Finset (Fin k),
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => S.card = T.card), G (S, T)) =
      ∑ p : EqCardPair k, G p.1 := by
    calc (∑ S : Finset (Fin k),
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => S.card = T.card), G (S, T))
        = ∑ S : Finset (Fin k), ∑ T : Finset (Fin k), if S.card = T.card then G (S, T) else 0 := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_filter _ _
      _ = ∑ q : Finset (Fin k) × Finset (Fin k), if q.1.card = q.2.card then G q else 0 :=
          (Fintype.sum_prod_type (fun q : Finset (Fin k) × Finset (Fin k) =>
            if q.1.card = q.2.card then G q else 0)).symm
      _ = ∑ q ∈ (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter
            (fun q => q.1.card = q.2.card), G q := (Finset.sum_filter _ _).symm
      _ = ∑ p : EqCardPair k, G p.1 :=
          Finset.sum_subtype _ (fun q => by simp) G
  change (∑ S : Finset (Fin k),
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => S.card = T.card), G (S, T)) = _
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  let S := p.1.1
  let T := p.1.2
  let eBlock := permImageEquiv S T (phi p) (hphi p)
  let H : Equiv.Perm (Fin k) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) * ((∏ i ∈ S, A x (σ i) i) * (∏ i ∈ Sᶜ, B y (σ i) i))
  have hsum_filt : G p.1 =
      ∑ q : Equiv.Perm { i : Fin k // i ∈ S } × Equiv.Perm { i : Fin k // i ∉ S }, H (eBlock q).1 := by
    calc G p.1
        = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => S.image σ = T), H σ := rfl
      _ = ∑ σ : { σ : Equiv.Perm (Fin k) // S.image σ = T }, H σ.1 :=
          Finset.sum_subtype _ (fun σ => by simp) H
      _ = ∑ q : Equiv.Perm { i : Fin k // i ∈ S } × Equiv.Perm { i : Fin k // i ∉ S },
            H (eBlock q).1 := (Equiv.sum_comp eBlock (fun σ => H σ.1)).symm
  rw [hsum_filt, Fintype.sum_prod_type]
  dsimp only [uP, vP]
  rw [Finset.mul_sum (a := (Equiv.Perm.sign (phi p) : ℝ)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ₂ _ => ?_
  have hsign : (Equiv.Perm.sign (eBlock (σ₁, σ₂)).1 : ℝ) =
      (Equiv.Perm.sign (phi p) : ℝ) * (Equiv.Perm.sign σ₁ : ℝ) * (Equiv.Perm.sign σ₂ : ℝ) := by
    change (Equiv.Perm.sign (phi p * blockPerm S σ₁ σ₂) : ℝ) = _
    rw [map_mul, blockPerm_sign, Units.val_mul, Units.val_mul, Int.cast_mul, Int.cast_mul]; ring
  have hprod1 : (∏ i ∈ S, A x ((eBlock (σ₁, σ₂)).1 i) i) =
      ∏ i : { i : Fin k // i ∈ S }, A x ((phi p) (σ₁ i).1) i.1 := by
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun i _ => ?_
    change A x ((phi p) (blockPerm S σ₁ σ₂ i.1)) i.1 = _
    simp [blockPerm, i.2]
  have hprod2 : (∏ i ∈ Sᶜ, B y ((eBlock (σ₁, σ₂)).1 i) i) =
      ∏ i : { i : Fin k // i ∉ S }, B y ((phi p) (σ₂ i).1) i.1 := by
    rw [← Finset.prod_coe_sort Sᶜ]
    let eC : { i : Fin k // i ∈ Sᶜ } ≃ { i : Fin k // i ∉ S } :=
      Equiv.subtypeEquivRight fun i => Finset.mem_compl
    rw [← Equiv.prod_comp eC]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hni : i.1 ∉ S := Finset.mem_compl.mp i.2
    change B y ((phi p) (blockPerm S σ₁ σ₂ i.1)) i.1 = B y ((phi p) (σ₂ ⟨i.1, hni⟩).1) i.1
    simp [blockPerm, hni]
  dsimp only [H]
  rw [hsign, hprod1, hprod2]; ring

/-- **GHIS Support-Rank Upper Bound (`arXiv:2506.12022`, Theorem 3.1 upper):**
For every `n, k : ℕ`, `supportRank (hdGeBool n k) ≤ (2 * k).choose k ≤ 4 ^ k`, completely
independent of `n`. -/
theorem hdGe_supportRank_le_centralBinom (n k : ℕ) :
    supportRank (hdGeBool n k) ≤ (2 * k).choose k ∧
      supportRank (hdGeBool n k) ≤ 4 ^ k := by
  obtain ⟨A, hA⟩ := ghis_hamming_det_compression n k
  obtain ⟨u, v, huv⟩ := det_add_rank_le_centralBinom A (fun y => -A y)
  have hsr : HasSupportRankLe (hdGeBool n k) ((2 * k).choose k) := by
    refine ⟨u, v, fun x y => ?_⟩
    rw [← huv x y, ← sub_eq_add_neg, hA x y]
    simp [hdGeBool]
  have hle : supportRank (hdGeBool n k) ≤ (2 * k).choose k :=
    (supportRank_le_iff _ _).mpr hsr
  exact ⟨hle, le_trans hle (centralBinom_le_four_pow k)⟩

/-- **GHIS Tight Two-Sided Support-Rank Theorem (`arXiv:2506.12022`, Theorem 3.1):**
For all `k ≤ n`, `2 ^ k ≤ supportRank (hdGeBool n k) ≤ 4 ^ k`. -/
theorem ghis_hdGe_supportRank_two_sided {n k : ℕ} (hkn : k ≤ n) :
    2 ^ k ≤ supportRank (hdGeBool n k) ∧ supportRank (hdGeBool n k) ≤ 4 ^ k :=
  ⟨hdGe_supportRank_ge_two_pow hkn, (hdGe_supportRank_le_centralBinom n k).2⟩

/-- **GHIS Exact Hamming Sign-Rank Upper Bound (`arXiv:2506.12022`, Theorem 1.1):**
For every `n, k : ℕ`, exact `k`-Hamming distance has constant-in-`n` sign-rank:
`signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1 ≤ 2 ^ (4 * k + 5)`. -/
theorem ghis_hdExact_signRank_le (n k : ℕ) :
    signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1 ∧
      signRank (sgnMatrix (hdExactBool n k)) ≤ 2 ^ (4 * k + 5) := by
  have h1 : HasSupportRankLe (hdGeBool n k) (4 ^ k) :=
    (supportRank_le_iff _ _).mp (hdGe_supportRank_le_centralBinom n k).2
  have h2 : HasSupportRankLe (hdGeBool n (k + 1)) (4 ^ (k + 1)) :=
    (supportRank_le_iff _ _).mp (hdGe_supportRank_le_centralBinom n (k + 1)).2
  have hdiff := supportRank_diff_to_signRank_le h1 h2
  have heq : (fun x y => hdGeBool n k x y && !hdGeBool n (k + 1) x y) = hdExactBool n k := by
    funext x y; exact (hdExactBool_eq_hdGe_and_not n k x y).symm
  rw [heq] at hdiff
  have h17 : 4 ^ k * 4 ^ k + 4 ^ (k + 1) * 4 ^ (k + 1) + 1 = 17 * 16 ^ k + 1 := by
    have h4 : 4 ^ k * 4 ^ k = 16 ^ k := by
      rw [← mul_pow]; norm_num
    have h41 : 4 ^ (k + 1) * 4 ^ (k + 1) = 16 * 16 ^ k := by
      rw [pow_succ]; linarith [h4]
    omega
  rw [h17] at hdiff
  have hpow : 17 * 16 ^ k + 1 ≤ 2 ^ (4 * k + 5) := by
    have h16 : (16 : ℕ) ^ k = 2 ^ (4 * k) := by rw [pow_mul]; norm_num
    have h25 : 2 ^ (4 * k + 5) = 32 * 2 ^ (4 * k) := by rw [pow_add]; ring
    have hpos : 1 ≤ 2 ^ (4 * k) := Nat.one_le_pow _ _ (by norm_num)
    rw [h16, h25]; omega
  exact ⟨hdiff, le_trans hdiff hpow⟩

/-- Threshold Hamming distance `HD^n_{\ge k}` also has constant-in-`n` sign-rank `≤ 16 ^ k + 1`. -/
theorem ghis_hdGe_signRank_le (n k : ℕ) :
    signRank (sgnMatrix (hdGeBool n k)) ≤ 16 ^ k + 1 := by
  have h1 : HasSupportRankLe (hdGeBool n k) (4 ^ k) :=
    (supportRank_le_iff _ _).mp (hdGe_supportRank_le_centralBinom n k).2
  have hle := supportRank_to_signRank_le h1
  have h4 : 4 ^ k * 4 ^ k = 16 ^ k := by rw [← mul_pow]; norm_num
  rwa [h4] at hle

/-- **GHIS `UPP^{cc}` Communication Protocol (`arXiv:2506.12022`, Corollary 3.2):**
Exact `k`-Hamming distance `HD^n_k` admits a private-coin `UPP^{cc}` protocol of cost at most
`4 * k + 7` bits, completely independent of the ambient dimension `n`. -/
theorem ghis_hdExact_upp_cost_le (n k : ℕ) :
    ∃ P : PrivRandProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      PrivComputesPP P (hdExactBool n k) ∧ P.cost ≤ 4 * k + 7 := by
  have hsr : HasSignRankLe (sgnMatrix (hdExactBool n k)) (2 ^ (4 * k + 5)) :=
    (signRank_le_iff (isSignMatrix_sgnMatrix _) _).mp (ghis_hdExact_signRank_le n k).2
  obtain ⟨P, hP, hcost, _⟩ := paturi_simon_upp_of_signRank (hdExactBool n k)
    (Nat.one_le_pow _ _ (by norm_num)) hsr
  refine ⟨P, hP, ?_⟩
  have hlog : Nat.clog 2 (2 ^ (4 * k + 5)) ≤ 4 * k + 5 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_refl _)
  omega

/-- **Exact vs. Gapped Hamming Dichotomy (`ghis_vs_fhv_hamming_dichotomy`):**
Simultaneous summary contrasting `arXiv:2506.12022` (exact `HD^n_k` has constant-in-`n` sign-rank
`≤ 17 * 16^k + 1` and `UPP^{cc}` cost `≤ 4*k + 7`, while `supportRank(HD^n_{\ge k}) ∈ [2^k, 4^k]`)
against `arXiv:2604.01510` (gapped `GHD^n_k` satisfies `k + 1 ≤ partialSignRank (GHD n k) ≤ 2*k+1`). -/
theorem ghis_vs_fhv_hamming_dichotomy {n k : ℕ} (hkn : 2 * k < n) :
    (2 ^ k ≤ supportRank (hdGeBool n k) ∧ supportRank (hdGeBool n k) ≤ 4 ^ k) ∧
      signRank (sgnMatrix (hdExactBool n k)) ≤ 17 * 16 ^ k + 1 ∧
      (k + 1 ≤ partialSignRank (GHD n k) ∧ partialSignRank (GHD n k) ≤ 2 * k + 1) := by
  have h1 := ghis_hdGe_supportRank_two_sided (by omega : k ≤ n)
  have h2 := (ghis_hdExact_signRank_le n k).1
  have h3 := ghd_partialSignRank_two_sided hkn
  exact ⟨h1, h2, h3.2.1, h3.2.2⟩

end PNP.GHISLowerHammingSignRankCore
