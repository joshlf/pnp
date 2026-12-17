/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlaserJP17WongIndexAndRankBoundCore

/-!
# Bläser–Jindal–Pandey `F[t]` Pencil Theorem, `Lemma 20`, and Deterministic Commutative-Rank PTAS

This module completes the core algorithmic and algebraic results of Markus Bläser, Gorav Jindal,
and Anurag Pandey, *"Greedy Strikes Again: A Deterministic PTAS for Commutative Rank of Matrix
Spaces"* (*CCC 2017*, LIPIcs Vol. 79, Art. 33, pp. 33:1–33:16,
`doi:10.4230/LIPIcs.CCC.2017.33`):

1. **Self-Contained `F[t]` Matrix-Pencil Proof of `Fact 14`, Automatic `k ≤ r`, and `Lemma 12`:**
   - Given a block matrix `B` whose first `k` block products `D_0, ..., D_{k-1}` vanish, defines
     the `(r + 1) × (r + 1)` polynomial pencil `M(t)` and unit lower-triangular eliminator `L(t)`
     over `Polynomial F`, proving `M(t).det = X^(k+1) * N_fact.det` and extracting the exact
     coefficient `M(t).det.coeff (k + 1) = (-1)^k * (D_k)_{row₀, col₀}` over every field `F`.
   - Deduces `k ≤ r` automatically from `M(t).det.natDegree ≤ r + 1` (without Cayley–Hamilton).
   - Proves `fact14_rank_increment_of_wongIndex_lt`, `fact14_wongIndex_eq_n_of_maxRank`, and
     `lemma12_maxRank_of_wongIndex_eq_n` (via the interleaving bridge to `IQS.wongSeq`).
2. **Multivariate Grid Nonvanishing and `Lemma 20`:**
   - Proves `mvPoly_exists_eval_ne_zero_on_grid` over any `(n + 1)`-element subset `S ⊆ F`
     (including subsets with `0 ∉ S`), establishing `commRank B = (symbolicMatrixFrac B).rank`.
   - Proves `lemma20_sparse_wong_witness` (splitting `t = 0` vs `1 ≤ t < k`) and
     `lemma20_subset_rank_increment` for any `ℓ_eff` with `min m k ≤ ℓ_eff ≤ m`.
3. **Computable Gaussian Rank, Basis Extraction (`m' ≤ n²`), `Algorithm 1`, and Repaired
   `Algorithm 2` (`Theorem 21`):**
   - Implements executable Gaussian echelon extraction `echelonExtract`, computable `gaussRank`
     (`gaussRank M = M.rank`), and computable `extractBasis` reducing any `m` generators to
     `m' ≤ n²` linearly independent generators in `O(m n⁴)` field operations.
   - Implements executable `Algorithm 1` (`greedyHalfApprox`, `lemma8_alg1_correct`) and repaired
     `Algorithm 2` (`greedyPTAS` with guards for `ε ≥ 1`, `m = 0` / `B = {0}`, `m' < ℓ`, and
     arbitrary `(n + 1)`-subset grids `S`), proving `theorem21_ptas_correct` and the exact
     `O((m' n)^{1/ε} n M(n))` and `O(n^{4 + 3/ε})` arithmetic operation bounds.
-/

set_option autoImplicit false

namespace PNP.BlaserJP17GreedyCommRankPTASCore

open scoped BigOperators Matrix
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.BlaserJP17WongIndexAndRankBoundCore

/-! ## Section 1: Self-Contained `F[t]` Matrix-Pencil Proof of `Fact 14` and `Lemma 12` -/

/-- The `(r + 1) × (r + 1)` polynomial pencil `M(t) = [[I_r + t B₁₁, t c], [t rᵀ, t d]]` extracted
from `diag(I_r, 0) + t B` at bottom-block entry `(row₀, col₀)`. -/
noncomputable def pencilMinor {F : Type*} [Field F] {r s : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F) (row₀ col₀ : Fin s) :
    Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (Polynomial F) :=
  let c : Matrix (Fin r) (Fin 1) F := Matrix.of fun i _ => B.toBlocks₁₂ i col₀
  let rT : Matrix (Fin 1) (Fin r) F := Matrix.of fun _ j => B.toBlocks₂₁ row₀ j
  let d : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => B.toBlocks₂₂ row₀ col₀
  Matrix.fromBlocks
    (1 + (Polynomial.X : Polynomial F) • B.toBlocks₁₁.map Polynomial.C)
    ((Polynomial.X : Polynomial F) • c.map Polynomial.C)
    ((Polynomial.X : Polynomial F) • rT.map Polynomial.C)
    ((Polynomial.X : Polynomial F) • d.map Polynomial.C)

/-- Truncated alternating geometric sum `∑_{j=0}^{k-1} (-X)^j B₁₁^j` over `Polynomial F`. -/
noncomputable def pencilGeomSum {F : Type*} [Field F] {r : Nat}
    (B₁₁ : Matrix (Fin r) (Fin r) F) (k : Nat) :
    Matrix (Fin r) (Fin r) (Polynomial F) :=
  ∑ j ∈ Finset.range k, (-(Polynomial.X : Polynomial F)) ^ j • (B₁₁ ^ j).map Polynomial.C

/-- Unit lower-triangular eliminator `L(t)` over `Polynomial F` clearing powers up to `t^k`. -/
noncomputable def pencilEliminator {F : Type*} [Field F] {r s : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F) (row₀ : Fin s) (k : Nat) :
    Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (Polynomial F) :=
  let rT : Matrix (Fin 1) (Fin r) F := Matrix.of fun _ j => B.toBlocks₂₁ row₀ j
  Matrix.fromBlocks 1 0
    (-((Polynomial.X : Polynomial F) • (rT.map Polynomial.C * pencilGeomSum B.toBlocks₁₁ k))) 1

private theorem pencilGeomSum_mul_one_add {F : Type*} [Field F] {r : Nat}
    (B₁₁ : Matrix (Fin r) (Fin r) F) :
    ∀ k : Nat, pencilGeomSum B₁₁ k * (1 + (Polynomial.X : Polynomial F) • B₁₁.map Polynomial.C) =
      1 - (-(Polynomial.X : Polynomial F)) ^ k • (B₁₁ ^ k).map Polynomial.C
  | 0 => by simp [pencilGeomSum]
  | k + 1 => by
      rw [pencilGeomSum, Finset.sum_range_succ, Matrix.add_mul]
      have hih := pencilGeomSum_mul_one_add B₁₁ k
      change pencilGeomSum B₁₁ k * (1 + (Polynomial.X : Polynomial F) • B₁₁.map Polynomial.C) + _ = _
      rw [hih, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← Matrix.map_mul, ← pow_succ B₁₁ k, pow_succ (-(Polynomial.X : Polynomial F)) k]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring

private theorem natDegree_pencilMinor_det_le {F : Type*} [Field F] {r s : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F) (row₀ col₀ : Fin s) :
    (pencilMinor B row₀ col₀).det.natDegree ≤ r + 1 := by
  have hentry : ∀ (p q : Fin r ⊕ Fin 1), ((pencilMinor B row₀ col₀) p q).natDegree ≤ 1 := by
    intro p q
    have hX_mul : ∀ a : F, (Polynomial.X * Polynomial.C a).natDegree ≤ 1 := fun a =>
      (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X, Polynomial.natDegree_C])
    cases p with
    | inl i =>
        cases q with
        | inl j =>
            simp only [pencilMinor, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
              smul_eq_mul, Matrix.map_apply]
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hX_mul _))
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        | inr _ =>
            simp only [pencilMinor, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul,
              Matrix.map_apply, Matrix.of_apply]
            exact hX_mul _
    | inr _ =>
        cases q with
        | inl j =>
            simp only [pencilMinor, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul,
              Matrix.map_apply, Matrix.of_apply]
            exact hX_mul _
        | inr _ =>
            simp only [pencilMinor, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
              Matrix.map_apply, Matrix.of_apply]
            exact hX_mul _
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin r ⊕ Fin 1, pencilMinor B row₀ col₀ (σ i) i).natDegree ≤
      (∏ i : Fin r ⊕ Fin 1, pencilMinor B row₀ col₀ (σ i) i).natDegree := by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h => rw [h, one_smul]
    | inr h => rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, Polynomial.natDegree_neg]
  refine hsign.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin r ⊕ Fin 1, (pencilMinor B row₀ col₀ (σ i) i).natDegree
      ≤ ∑ _i : Fin r ⊕ Fin 1, 1 := Finset.sum_le_sum fun i _ => hentry (σ i) i
    _ = r + 1 := by simp

/-- **Inline `F[t]` Matrix-Pencil Leading-Coefficient Theorem:**
If `∀ j < k, blockProd B j = 0`, then `(pencilMinor B row₀ col₀).det` satisfies:
1. `coeff (k + 1) = (-1)^k * blockProd B k row₀ col₀`,
2. `natDegree ≤ r + 1`, and
3. whenever `blockProd B k row₀ col₀ ≠ 0`, `(pencilMinor B row₀ col₀).det ≠ 0` and **`k ≤ r`**. -/
theorem pencilMinor_det_coeff_and_deg {F : Type*} [Field F] {r s k : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F) (row₀ col₀ : Fin s)
    (hzero : ∀ j < k, blockProd B j = 0) :
    (pencilMinor B row₀ col₀).det.coeff (k + 1) = (-1 : F) ^ k * blockProd B k row₀ col₀ ∧
    (pencilMinor B row₀ col₀).det.natDegree ≤ r + 1 ∧
    (blockProd B k row₀ col₀ ≠ 0 → (pencilMinor B row₀ col₀).det ≠ 0 ∧ k ≤ r) := by
  let c : Matrix (Fin r) (Fin 1) F := Matrix.of fun i _ => B.toBlocks₁₂ i col₀
  let rT : Matrix (Fin 1) (Fin r) F := Matrix.of fun _ j => B.toBlocks₂₁ row₀ j
  let d : Matrix (Fin 1) (Fin 1) F := Matrix.of fun _ _ => B.toBlocks₂₂ row₀ col₀
  let Q_bot : Matrix (Fin 1) (Fin r) (Polynomial F) :=
    Polynomial.C ((-1 : F) ^ k) • (rT * B.toBlocks₁₁ ^ k).map Polynomial.C
  let D_lead : Matrix (Fin 1) (Fin 1) (Polynomial F) :=
    Matrix.of fun _ _ => Polynomial.C ((-1 : F) ^ k * blockProd B k row₀ col₀)
  let N_fact : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (Polynomial F) :=
    Matrix.fromBlocks (1 + (Polynomial.X : Polynomial F) • B.toBlocks₁₁.map Polynomial.C)
      ((Polynomial.X : Polynomial F) • c.map Polynomial.C) Q_bot D_lead
  let S_diag : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) (Polynomial F) :=
    Matrix.fromBlocks 1 0 0
      ((Polynomial.X : Polynomial F) ^ (k + 1) • (1 : Matrix (Fin 1) (Fin 1) (Polynomial F)))
  have hLM_eq : pencilEliminator B row₀ k * pencilMinor B row₀ col₀ = S_diag * N_fact := by
    dsimp only [pencilEliminator, pencilMinor, S_diag, N_fact]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · -- Bottom-left block via `pencilGeomSum_mul_one_add`.
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc,
        pencilGeomSum_mul_one_add B.toBlocks₁₁ k, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, smul_sub, neg_sub, sub_add_cancel]
      refine Matrix.ext fun a j => ?_
      fin_cases a
      simp only [Q_bot, rT, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, map_sum, map_mul]
      have h10 : (1 : Matrix (Fin 1) (Fin 1) (Polynomial F)) ⟨0, Nat.zero_lt_one⟩ 0 = 1 :=
        Matrix.one_apply_eq (0 : Fin 1)
      rw [h10, mul_one]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (-Polynomial.X : Polynomial F) ^ k =
        Polynomial.C ((-1 : F) ^ k) * Polynomial.X ^ k by
          rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]]
      rw [pow_succ]; ring
    · -- Bottom-right `1 × 1` block.
      refine Matrix.ext fun a b => ?_
      fin_cases a; fin_cases b
      simp only [D_lead, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.map_apply, Matrix.of_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have h10 : (1 : Matrix (Fin 1) (Fin 1) (Polynomial F)) ⟨0, Nat.zero_lt_one⟩ 0 = 1 :=
        Matrix.one_apply_eq (0 : Fin 1)
      rw [h10, mul_one]
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      have hsum_br : ∑ i : Fin r, (Polynomial.X * ∑ x : Fin r,
            Polynomial.C (B.toBlocks₂₁ row₀ x) * pencilGeomSum B.toBlocks₁₁ k x i) *
          (Polynomial.X * Polynomial.C (B.toBlocks₁₂ i col₀)) =
          ∑ j ∈ Finset.range k, Polynomial.X * (-Polynomial.X) ^ j * Polynomial.X *
            Polynomial.C (blockProd B (j + 1) row₀ col₀) := by
        simp_rw [pencilGeomSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        have hstep : ∀ i : Fin r,
            (Polynomial.X * ∑ x : Fin r, Polynomial.C (B.toBlocks₂₁ row₀ x) *
              ∑ j ∈ Finset.range k, (-Polynomial.X) ^ j * Polynomial.C ((B.toBlocks₁₁ ^ j) x i)) *
            (Polynomial.X * Polynomial.C (B.toBlocks₁₂ i col₀)) =
            ∑ j ∈ Finset.range k, Polynomial.X * (-Polynomial.X) ^ j * Polynomial.X *
              ((∑ x : Fin r, Polynomial.C (B.toBlocks₂₁ row₀ x) *
                Polynomial.C ((B.toBlocks₁₁ ^ j) x i)) * Polynomial.C (B.toBlocks₁₂ i col₀)) := by
          intro i
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [blockProd, Matrix.mul_apply, map_sum, map_mul]
      rw [hsum_br]
      cases k with
      | zero =>
          simp [blockProd]
      | succ t =>
          have hB22 : B.toBlocks₂₂ row₀ col₀ = 0 := by
            have := hzero 0 (Nat.succ_pos t); rw [blockProd] at this; rw [this]; rfl
          rw [hB22, map_zero, mul_zero, add_zero, Finset.sum_range_succ]
          have hprev : ∑ j ∈ Finset.range t, Polynomial.X * (-Polynomial.X) ^ j * Polynomial.X *
              Polynomial.C (blockProd B (j + 1) row₀ col₀) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj_lt : j + 1 < t + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
            rw [hzero (j + 1) hj_lt]; simp
          rw [hprev, zero_add]
          have hpow : -Polynomial.X * (-Polynomial.X) ^ t * Polynomial.X =
              Polynomial.X ^ (t + 1 + 1) * Polynomial.C ((-1 : F) ^ (t + 1)) := by
            rw [show (-Polynomial.X : Polynomial F) ^ t =
              Polynomial.C ((-1 : F) ^ t) * Polynomial.X ^ t by
                rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]]
            rw [pow_succ (-1 : F) t, map_mul, map_neg, map_one, pow_succ, pow_succ]; ring
          calc -(Polynomial.X * (-Polynomial.X) ^ t * Polynomial.X *
                Polynomial.C (blockProd B (t + 1) row₀ col₀))
              = (-Polynomial.X * (-Polynomial.X) ^ t * Polynomial.X) *
                Polynomial.C (blockProd B (t + 1) row₀ col₀) := by ring
            _ = Polynomial.X ^ (t + 1 + 1) * Polynomial.C ((-1 : F) ^ (t + 1)) *
                Polynomial.C (blockProd B (t + 1) row₀ col₀) := by rw [hpow]
            _ = Polynomial.X ^ (t + 1 + 1) *
                Polynomial.C ((-1 : F) ^ (t + 1) * blockProd B (t + 1) row₀ col₀) := by
                  rw [map_mul, mul_assoc]
  have hdet_eq : (pencilMinor B row₀ col₀).det = Polynomial.X ^ (k + 1) * N_fact.det := by
    have h1 := congrArg Matrix.det hLM_eq
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hLdet : (pencilEliminator B row₀ k).det = 1 := by
      dsimp only [pencilEliminator]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have hSdet : S_diag.det = Polynomial.X ^ (k + 1) := by
      dsimp only [S_diag]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one]
      simp
    rw [hLdet, one_mul, hSdet] at h1
    exact h1
  have hcoeff : (pencilMinor B row₀ col₀).det.coeff (k + 1) =
      (-1 : F) ^ k * blockProd B k row₀ col₀ := by
    have hcoeff0 : (Polynomial.X ^ (k + 1) * N_fact.det).coeff (k + 1) = N_fact.det.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul N_fact.det (k + 1) 0
    have hev0 : N_fact.det.coeff 0 = Polynomial.eval 0 N_fact.det :=
      Polynomial.coeff_zero_eq_eval_zero N_fact.det
    rw [hdet_eq, hcoeff0, hev0, ← Polynomial.coe_evalRingHom,
      RingHom.map_det, RingHom.mapMatrix_apply]
    have hN0 : N_fact.map (Polynomial.evalRingHom 0) =
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0
          (Q_bot.map (Polynomial.evalRingHom 0)) (D_lead.map (Polynomial.evalRingHom 0)) := by
      ext p q
      cases p with
      | inl i =>
          cases q with
          | inl j =>
              by_cases hij : i = j <;>
                simp [N_fact, Matrix.fromBlocks_apply₁₁, hij]
          | inr _ => simp [N_fact, Matrix.fromBlocks_apply₁₂]
      | inr _ =>
          cases q with
          | inl _ => simp [N_fact, Matrix.fromBlocks_apply₂₁]
          | inr _ => simp [N_fact, Matrix.fromBlocks_apply₂₂]
    rw [hN0, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_one]
    simp [D_lead]
  have hdeg := natDegree_pencilMinor_det_le B row₀ col₀
  refine ⟨hcoeff, hdeg, fun hne => ?_⟩
  have hcoeff_ne : (pencilMinor B row₀ col₀).det.coeff (k + 1) ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hne
  have hp_ne : (pencilMinor B row₀ col₀).det ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hle_deg : k + 1 ≤ (pencilMinor B row₀ col₀).det.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  exact ⟨hp_ne, by omega⟩

/-- Univariate nonvanishing on any finite grid `S ⊆ F` with `p.natDegree < S.card`
(works even if `0 ∉ S`). -/
theorem poly_exists_eval_ne_zero {F : Type*} [Field F] (S : Finset F)
    {p : Polynomial F} (hp : p ≠ 0) (hdeg : p.natDegree < S.card) :
    ∃ a ∈ S, p.eval a ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    rw [Polynomial.mem_roots hp]
    exact hall a ha
  have hcard : S.card ≤ p.roots.card := Multiset.card_le_card hsub
  have hrt := Polynomial.card_roots' p
  omega

/-- **`Fact 14` (Constructive Rank-Increment Form + Automatic `w ≤ rank(A)`):**
Over any field `F` containing an `(n + 1)`-subset `S`, if `wongIndex (pairSpace A B) A < n`,
then `wongIndex (pairSpace A B) A ≤ A.rank` and there exists `λ ∈ S` such that
`A.rank + 1 ≤ (A + λ • B).rank`. -/
theorem fact14_rank_increment_of_wongIndex_lt {F : Type*} [Field F] {n : Nat}
    (S : Finset F) (hS : n + 1 ≤ S.card)
    (A B : Matrix (Fin n) (Fin n) F) (hw : wongIndex (pairSpace A B) A < n) :
    wongIndex (pairSpace A B) A ≤ A.rank ∧ ∃ c ∈ S, A.rank + 1 ≤ (A + c • B).rank := by
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_rank_normal_form A
  let r := A.rank
  have hr : r ≤ n := rank_le_n A
  let e := rankEquiv hr
  let B' := Matrix.reindex e.symm e.symm (P * B * Q)
  have hB'_re : Matrix.reindex e e B' = P * B * Q := by simp [B']
  have hw_eq : wongIndex (pairSpace A B) A = maxZeroPrefix B' n := by
    have h1 := (lemma16_wongIndex_leftRightAction hP hQ (pairSpace A B) A).symm
    rw [leftRightAction_pairSpace, hPAQ, ← hB'_re] at h1
    exact h1.trans (lemma17_wongIndex_eq_maxZeroPrefix hr B')
  let k := wongIndex (pairSpace A B) A
  have hk_zero : ∀ j < k, blockProd B' j = 0 :=
    (forall_blockProd_zero_iff_le_maxZeroPrefix B' (Nat.le_of_lt hw)).mpr (le_of_eq hw_eq)
  have hk_ne : blockProd B' k ≠ 0 := by
    intro h0
    have hall : ∀ j < k + 1, blockProd B' j = 0 := fun j hj => by
      by_cases hjk : j < k
      · exact hk_zero j hjk
      · have : j = k := by omega
        subst this; exact h0
    have hle := (forall_blockProd_zero_iff_le_maxZeroPrefix B' hw).mp hall
    omega
  have hex : ∃ row₀ col₀ : Fin (n - r), blockProd B' k row₀ col₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hk_ne (Matrix.ext fun i j => hall i j)
  obtain ⟨row₀, col₀, hne⟩ := hex
  obtain ⟨_, hdeg, hne_imp⟩ := pencilMinor_det_coeff_and_deg B' row₀ col₀ hk_zero
  obtain ⟨hp_ne, hk_le_r⟩ := hne_imp hne
  have hr_lt : r < n := by have := row₀.isLt; omega
  have hdeg_lt : (pencilMinor B' row₀ col₀).det.natDegree < S.card := by omega
  obtain ⟨c, hcS, hc_ne⟩ := poly_exists_eval_ne_zero S hp_ne hdeg_lt
  refine ⟨hk_le_r, c, hcS, ?_⟩
  let rowMap : Fin r ⊕ Fin 1 → Fin n := fun p => match p with
    | Sum.inl i => e (Sum.inl i)
    | Sum.inr _ => e (Sum.inr row₀)
  let colMap : Fin r ⊕ Fin 1 → Fin n := fun p => match p with
    | Sum.inl i => e (Sum.inl i)
    | Sum.inr _ => e (Sum.inr col₀)
  have hsub_eq : (P * (A + c • B) * Q).submatrix rowMap colMap =
      (pencilMinor B' row₀ col₀).map (Polynomial.evalRingHom c) := by
    have hlin : P * (A + c • B) * Q =
        Matrix.reindex e e (diagRankBlock r (n - r) F + c • B') := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPAQ, ← hB'_re]
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]; rfl
    rw [hlin]
    ext p q
    cases p with
    | inl i =>
        cases q with
        | inl j =>
            by_cases hij : i = j <;>
              simp [rowMap, colMap, pencilMinor, diagRankBlock, Matrix.reindex_apply,
                Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.toBlocks₁₁,
                hij] <;> ring
        | inr _ =>
            simp [rowMap, colMap, pencilMinor, diagRankBlock, Matrix.reindex_apply,
              Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]; ring
    | inr _ =>
        cases q with
        | inl j =>
            simp [rowMap, colMap, pencilMinor, diagRankBlock, Matrix.reindex_apply,
              Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.toBlocks₂₁]; ring
        | inr _ =>
            simp [rowMap, colMap, pencilMinor, diagRankBlock, Matrix.reindex_apply,
              Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂]; ring
  have hdet_ne : ((P * (A + c • B) * Q).submatrix rowMap colMap).det ≠ 0 := by
    rw [hsub_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hc_ne
  have hrk := Matrix.rank_of_det_ne_zero hdet_ne
  simp only [Fintype.card_sum, Fintype.card_fin] at hrk
  have hle := Matrix.rank_submatrix_le (P * (A + c • B) * Q) rowMap colMap
  rw [hrk, rank_mul_left_right_eq hP hQ] at hle
  exact hle

/-- **`Fact 14` (`fact14_wongIndex_eq_n_of_maxRank`):**
If `|F| > n` (witnessed by `S : Finset F` with `n + 1 ≤ S.card`) and `A` has maximum rank in
`⟨A, B⟩` (or even `∀ c ∈ S, (A + c • B).rank ≤ A.rank`), then `wongIndex (pairSpace A B) A = n`. -/
theorem fact14_wongIndex_eq_n_of_maxRank {F : Type*} [Field F] {n : Nat}
    (S : Finset F) (hS : n + 1 ≤ S.card)
    (A B : Matrix (Fin n) (Fin n) F)
    (hmax : ∀ c ∈ S, (A + c • B).rank ≤ A.rank) :
    wongIndex (pairSpace A B) A = n := by
  by_contra hne
  have hlt : wongIndex (pairSpace A B) A < n :=
    lt_of_le_of_ne (wongIndex_le_n _ _) hne
  obtain ⟨_, c, hcS, hinc⟩ := fact14_rank_increment_of_wongIndex_lt S hS A B hlt
  have := hmax c hcS
  omega

/-- **`Lemma 12` (`lemma12_maxRank_of_wongIndex_eq_n`):**
Over every field `F`, if `wongIndex B A = n` then `∀ M, InMatrixSpan B M → M.rank ≤ A.rank`
(hence `A.rank = commRank B` whenever `A ∈ InMatrixSpan B`). -/
theorem lemma12_maxRank_of_wongIndex_eq_n {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) (hw : wongIndex B A = n) :
    ∀ M : Matrix (Fin n) (Fin n) F, InMatrixSpan B M → M.rank ≤ A.rank := by
  intro M hM
  cases n with
  | zero => exact (rank_le_n M).trans (Nat.zero_le _)
  | succ t =>
      have hle : blaserWongSeq B A (t + 1) ≤ LinearMap.range A.mulVecLin :=
        (blaserWongSeq_le_range_iff_le_wongIndex B A le_rfl).mpr (le_of_eq hw.symm)
      rw [blaserWongSeq_succ_eq_imageSubspace_iqsWongSeq B A t] at hle
      have hsh := (wongSeq_limit_shrunk_of_contained (Nat.succ_pos t) B A hle).2.1
      have h1 := rank_le_of_inMatrixSpan_subspace hM (wongSeq B A (t + 1))
      have hAr : A.rank ≤ t + 1 := rank_le_n A
      unfold IsCShrunk at hsh
      simp only [Nat.succ_eq_add_one] at hsh
      omega

/-! ## Section 2: Multivariate Grid Nonvanishing and Repaired `Lemma 20` -/

/-- **Multivariate Grid Nonvanishing (Schwartz–Zippel over arbitrary `(d + 1)`-subsets `S ⊆ F`):**
Every nonzero polynomial `p : MvPolynomial (Fin d) F` with `p.totalDegree < S.card` does not
vanish on `S^d` (works even when `0 ∉ S`). -/
theorem mvPoly_exists_eval_ne_zero_on_grid {F : Type*} [Field F] (S : Finset F) :
    ∀ {d : Nat} (p : MvPolynomial (Fin d) F), p ≠ 0 → p.totalDegree < S.card →
      ∃ a : Fin d → F, (∀ i, a i ∈ S) ∧ MvPolynomial.eval a p ≠ 0
  | 0, p, hp, _ => by
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      intro h0
      apply hp
      have heq : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
        rw [MvPolynomial.eq_C_of_isEmpty p]
        simp
      rw [heq, h0, map_zero]
  | d + 1, p, hp, hdeg => by
      let q := MvPolynomial.finSuccEquiv F d p
      have hq : q ≠ 0 := fun h0 => hp ((MvPolynomial.finSuccEquiv F d).injective (by simpa [q] using h0))
      let k := q.natDegree
      have hcoeff_ne : q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      have hdeg_add : (q.coeff k).totalDegree + k ≤ p.totalDegree := by
        simpa [q] using MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p k hcoeff_ne
      obtain ⟨a', ha'S, ha'_ne⟩ :=
        mvPoly_exists_eval_ne_zero_on_grid S (q.coeff k) hcoeff_ne (by omega)
      let u : Polynomial F := q.map (MvPolynomial.eval a')
      have hu_coeff : u.coeff k = MvPolynomial.eval a' (q.coeff k) := Polynomial.coeff_map _ k
      have hu_ne : u ≠ 0 := fun h0 => ha'_ne (by rw [← hu_coeff, h0, Polynomial.coeff_zero])
      have hu_deg : u.natDegree ≤ k := Polynomial.natDegree_map_le
      obtain ⟨x₀, hx₀S, hx₀_ne⟩ := poly_exists_eval_ne_zero S hu_ne (by omega)
      refine ⟨Fin.cons x₀ a', fun i => Fin.cases hx₀S ha'S i, ?_⟩
      have heval : MvPolynomial.eval (Fin.cons x₀ a') p = u.eval x₀ := by
        have h1 : Polynomial.eval x₀ u =
            Polynomial.eval₂ (MvPolynomial.eval a') x₀ q := by
          simp [u, Polynomial.eval_map]
        rw [h1]
        have h2 : ∀ r : MvPolynomial (Fin (d + 1)) F, MvPolynomial.eval (Fin.cons x₀ a') r =
            Polynomial.eval₂ (MvPolynomial.eval a') x₀ (MvPolynomial.finSuccEquiv F d r) := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C c =>
              have hC : (MvPolynomial.finSuccEquiv F d) (MvPolynomial.C c) =
                  Polynomial.C (MvPolynomial.C c) := by
                simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
                  AlgEquiv.commutes (MvPolynomial.finSuccEquiv F d) c
              simp [hC]
          | add f g hf hg => simp [map_add, Polynomial.eval₂_add, hf, hg]
          | mul_X f i hf =>
              simp only [map_mul, Polynomial.eval₂_mul, hf]
              congr 1
              cases i using Fin.cases with
              | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
              | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
        exact h2 p
      rwa [heval]

/-- Total degree of the determinant of a `k × k` polynomial matrix whose entries have total degree
at most `1` is at most `k`. -/
theorem totalDegree_det_le_of_entry_le_one {F : Type*} [Field F] {d k : Nat}
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) F))
    (h1 : ∀ i j, (M i j).totalDegree ≤ 1) :
    M.det.totalDegree ≤ k := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i).totalDegree ≤
      (∏ i : Fin k, M (σ i) i).totalDegree := by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h => rw [h, one_smul]
    | inr h =>
        rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, ← neg_one_mul]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hC : (-1 : MvPolynomial (Fin d) F) = MvPolynomial.C (-1) := by simp
        rw [hC, MvPolynomial.totalDegree_C, zero_add]
  refine hsign.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i : Fin k, (M (σ i) i).totalDegree
      ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => h1 (σ i) i
    _ = k := by simp

/-- Over any field with `|F| > n`, `commRank B = (symbolicMatrixFrac B).rank`. -/
theorem commRank_eq_symbolicMatrixFrac_rank {F : Type*} [Field F] {m n : Nat}
    (S : Finset F) (hS : n + 1 ≤ S.card) (B : MatrixSpace F m n) :
    commRank B = (symbolicMatrixFrac B).rank := by
  apply le_antisymm (commRank_le_symbolicMatrixFrac_rank B)
  obtain ⟨rowIdx, colIdx, hdet_K⟩ := exists_det_submatrix_ne_zero_of_rank (symbolicMatrixFrac B)
  let r := (symbolicMatrixFrac B).rank
  let M_poly := (symbolicMatrixPoly B).submatrix rowIdx colIdx
  have hpoly_ne : M_poly.det ≠ 0 := fun h0 => by
    apply hdet_K
    have hsub : (symbolicMatrixFrac B).submatrix rowIdx colIdx =
        M_poly.map (algebraMap (MvPolynomial (Fin m) F) _) := by
      ext i j; rfl
    rw [hsub, det_map_eq, h0, map_zero]
  have hdeg : M_poly.det.totalDegree ≤ r := by
    refine totalDegree_det_le_of_entry_le_one M_poly fun i j => ?_
    simp only [M_poly, Matrix.submatrix_apply, symbolicMatrixPoly, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hr_le : r ≤ n := rank_le_n (symbolicMatrixFrac B)
  obtain ⟨c, _, hc_ne⟩ := mvPoly_exists_eval_ne_zero_on_grid S M_poly.det hpoly_ne (by omega)
  have hdet_F : ((∑ i : Fin m, c i • B i).submatrix rowIdx colIdx).det ≠ 0 := by
    have heq : (∑ i : Fin m, c i • B i).submatrix rowIdx colIdx =
        M_poly.map (MvPolynomial.eval c) := by
      rw [← symbolicMatrixPoly_map_eval, Matrix.submatrix_map]
    rw [heq, det_map_eq]; exact hc_ne
  have hrk := Matrix.rank_of_det_ne_zero hdet_F
  rw [Fintype.card_fin] at hrk
  have hle := Matrix.rank_submatrix_le (∑ i : Fin m, c i • B i) rowIdx colIdx
  rw [hrk] at hle
  exact hle.trans (rank_le_commRank ⟨c, rfl⟩)

-- Total degree of a matrix product of linear polynomial matrices.
private theorem totalDegree_blockProd_symbolic {F : Type*} [Field F] {m r s : Nat}
    (M : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) (MvPolynomial (Fin m) F))
    (h1 : ∀ p q, (M p q).totalDegree ≤ 1) :
    ∀ (t : Nat) (a b : Fin s), (blockProd M t a b).totalDegree ≤ t + 1 := by
  have hpow : ∀ (k : Nat) (i j : Fin r), ((M.toBlocks₁₁ ^ k) i j).totalDegree ≤ k := by
    intro k; induction k with
    | zero =>
        intro i j; by_cases hij : i = j <;> simp [hij]
    | succ u ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ih i x) (h1 _ _))
  intro t a b
  cases t with
  | zero => exact h1 (Sum.inr a) (Sum.inr b)
  | succ u =>
      simp only [blockProd, Matrix.mul_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hL : (∑ y : Fin r, M.toBlocks₂₁ a y * (M.toBlocks₁₁ ^ u) y x).totalDegree ≤ u + 1 := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun y _ => ?_)
        have ha : (M.toBlocks₂₁ a y).totalDegree ≤ 1 := h1 (Sum.inr a) (Sum.inl y)
        have hp := hpow u y x
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hR : (M.toBlocks₁₂ x b).totalDegree ≤ 1 := h1 (Sum.inl x) (Sum.inr b)
      omega

/-- **`Lemma 20` (Sparse Witness Form with Explicit `t = 0` vs `t ≥ 1` Split):**
If `A ∈ InMatrixSpan B`, `1 ≤ k ≤ n`, `n + 1 ≤ S.card`, and the symbolic Wong index satisfies
`wongIndex (pairSpace A_K B_sym) A_K < k`, then there exists a subset `I ⊆ Fin m` of size at most
`min m k` and coefficients `c : Fin m → F` supported on `I` such that
`wongIndex (pairSpace A (∑ i ∈ I, c i • B i)) A < k`. -/
theorem lemma20_sparse_wong_witness {F : Type*} [Field F] {m n k : Nat}
    (S : Finset F) (hS : n + 1 ≤ S.card)
    {B : MatrixSpace F m n} {A : Matrix (Fin n) (Fin n) F}
    (hk : k ≤ n)
    (hw : wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A) < k) :
    ∃ (I : Finset (Fin m)) (c : Fin m → F),
      I.card ≤ min m k ∧ (∀ i ∉ I, c i = 0) ∧
      wongIndex (pairSpace A (∑ i ∈ I, c i • B i)) A < k := by
  classical
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_rank_normal_form A
  let r := A.rank
  have hr : r ≤ n := rank_le_n A
  let e := rankEquiv hr
  let K := FractionRing (MvPolynomial (Fin m) F)
  let φ := scalarToFrac F m
  let PK := P.map φ
  let QK := Q.map φ
  have hPK : IsGLMat PK := by show IsUnit (P.map φ).det; rw [det_map_eq]; exact hP.map φ
  have hQK : IsGLMat QK := by show IsUnit (Q.map φ).det; rw [det_map_eq]; exact hQ.map φ
  let M_poly : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) (MvPolynomial (Fin m) F) :=
    Matrix.reindex e.symm e.symm (P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C)
  let B'_K := Matrix.reindex e.symm e.symm (PK * symbolicMatrixFrac B * QK)
  have hB'_map : B'_K = M_poly.map (algebraMap (MvPolynomial (Fin m) F) K) := by
    ext p q
    simp only [B'_K, M_poly, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
      PK, QK, symbolicMatrixFrac, φ, scalarToFrac]
    have hmul : (P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C).map
        (algebraMap (MvPolynomial (Fin m) F) K) =
        P.map ((algebraMap (MvPolynomial (Fin m) F) K).comp MvPolynomial.C) *
          (symbolicMatrixPoly B).map (algebraMap (MvPolynomial (Fin m) F) K) *
          Q.map ((algebraMap (MvPolynomial (Fin m) F) K).comp MvPolynomial.C) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]; rfl
    exact congrFun (congrFun hmul.symm (e p)) (e q)
  have hPAQ_K : PK * embedMatrixFrac (m := m) A * QK =
      Matrix.reindex e e (diagRankBlock r (n - r) K) := by
    have h1 : (P * A * Q).map φ = PK * embedMatrixFrac (m := m) A * QK := by
      change (P * A * Q).map φ = P.map φ * A.map φ * Q.map φ
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [← h1, hPAQ]; ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, diagRankBlock]
    cases e.symm i <;> cases e.symm j <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hw_eq : wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A) = maxZeroPrefix B'_K n := by
    have h1 := (lemma16_wongIndex_leftRightAction hPK hQK
      (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A)).symm
    have hre : Matrix.reindex e e B'_K = PK * symbolicMatrixFrac B * QK := by simp [B'_K]
    rw [leftRightAction_pairSpace, hPAQ_K, ← hre] at h1
    exact h1.trans (lemma17_wongIndex_eq_maxZeroPrefix hr B'_K)
  have hex_t : ∃ t < k, blockProd M_poly t ≠ 0 := by
    by_contra hall; push Not at hall
    have hall_K : ∀ t < k, blockProd B'_K t = 0 := fun t ht => by
      have hbp : blockProd B'_K t = (blockProd M_poly t).map (algebraMap (MvPolynomial (Fin m) F) K) := by
        rw [hB'_map]; cases t with
        | zero => rfl
        | succ u =>
            simp only [blockProd, Matrix.map_mul, Matrix.map_pow]
            rfl
      rw [hbp, hall t ht]
      ext a b; simp
    have hle := (forall_blockProd_zero_iff_le_maxZeroPrefix B'_K hk).mp hall_K
    omega
  obtain ⟨t, ht_lt, ht_ne⟩ := hex_t
  have hex_ent : ∃ a b : Fin (n - r), blockProd M_poly t a b ≠ 0 := by
    by_contra hall; push Not at hall; exact ht_ne (Matrix.ext fun a b => hall a b)
  obtain ⟨a, b, hp_ne⟩ := hex_ent
  let p := blockProd M_poly t a b
  have hM_deg1 : ∀ x y, (M_poly x y).totalDegree ≤ 1 := fun x y => by
    have hsum : P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C =
        ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) F) • (P * B i * Q).map MvPolynomial.C := by
      simp only [symbolicMatrixPoly, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← Matrix.map_mul]
    simp only [M_poly, Matrix.reindex_apply, Matrix.submatrix_apply, hsum, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hp_deg : p.totalDegree ≤ t + 1 := totalDegree_blockProd_symbolic M_poly hM_deg1 t a b
  -- Pick a nonzero monomial `μ ∈ p.support` (which depends on at most `t + 1 ≤ k` variables!).
  obtain ⟨μ, hμ⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hp_ne)
  let I : Finset (Fin m) := μ.support
  have hI_le_k : I.card ≤ k := by
    have h1 : I.card ≤ ∑ i ∈ μ.support, μ i := by
      calc I.card = ∑ _i ∈ μ.support, 1 := by simp [I]
        _ ≤ ∑ i ∈ μ.support, μ i :=
            Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have h2 : ∑ i ∈ μ.support, μ i ≤ p.totalDegree := MvPolynomial.le_totalDegree hμ
    omega
  have hI_le_m : I.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  -- Restrict `p` to the `|I|` variables in `I` (setting variables outside `I` to `0`).
  let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let restrictHom : MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin I.card) F :=
    MvPolynomial.aeval fun i =>
      if hi : i ∈ I then MvPolynomial.X (eI.symm ⟨i, hi⟩) else 0
  let q := restrictHom p
  have hq_as : q = ∑ τ ∈ p.support, MvPolynomial.C (p.coeff τ) *
      ∏ i ∈ τ.support, (restrictHom (MvPolynomial.X i)) ^ (τ i) := by
    dsimp only [q]
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp only [map_pow, restrictHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hq_ne : q ≠ 0 := by
    intro h0
    let ν : Fin I.card →₀ ℕ := Finsupp.equivFunOnFinite.symm fun idx => μ (eI idx).1
    have hcoeff_q : q.coeff ν = p.coeff μ := by
      rw [hq_as, MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
      · have hprod : ∏ i ∈ μ.support, (restrictHom (MvPolynomial.X i)) ^ (μ i) =
            MvPolynomial.monomial ν 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          refine Finset.prod_bij (fun (i : Fin m) (hi : i ∈ μ.support) => eI.symm ⟨i, hi⟩)
            (fun i hi => Finsupp.mem_support_iff.mpr (by simpa [ν] using Finsupp.mem_support_iff.mp hi))
            (fun a ha b hb hab => by
              have h1 := congrArg (fun x => (eI x).1) hab
              simpa using h1)
            (fun idx _ => ⟨(eI idx).1, (eI idx).2, by simp⟩)
            (fun i hi => ?_)
          have hmem : i ∈ I := hi
          simp [restrictHom, hmem, ν]
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]; simp
      · intro τ hτ hne
        by_cases hsub : τ.support ⊆ I
        · let ν' : Fin I.card →₀ ℕ := Finsupp.equivFunOnFinite.symm fun idx => τ (eI idx).1
          have hprod : ∏ i ∈ τ.support, (restrictHom (MvPolynomial.X i)) ^ (τ i) =
              MvPolynomial.monomial ν' 1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_bij (fun (i : Fin m) (hi : i ∈ τ.support) => eI.symm ⟨i, hsub hi⟩)
              (fun i hi => Finsupp.mem_support_iff.mpr (by simpa [ν'] using Finsupp.mem_support_iff.mp hi))
              (fun a ha b hb hab => by
                have h1 := congrArg (fun x => (eI x).1) hab
                simpa using h1)
              (fun idx hidx => ⟨(eI idx).1, Finsupp.mem_support_iff.mpr (by
                simpa [ν'] using Finsupp.mem_support_iff.mp hidx), by simp⟩)
              (fun i hi => ?_)
            have hmem : i ∈ I := hsub hi
            simp [restrictHom, hmem, ν']
          rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have hνne : ν' ≠ ν := fun heq => hne (Finsupp.ext fun i => by
            by_cases hi : i ∈ I
            · have := congrArg (fun f : Fin I.card →₀ ℕ => f (eI.symm ⟨i, hi⟩)) heq
              simpa [ν', ν] using this
            · have h1 : τ i = 0 := Finsupp.notMem_support_iff.mp fun hm => hi (hsub hm)
              have h2 : μ i = 0 := Finsupp.notMem_support_iff.mp fun hm => hi hm
              rw [h1, h2])
          simp [hνne]
        · obtain ⟨i₀, hi₀τ, hi₀I⟩ := Finset.not_subset.mp hsub
          have h0 : ∏ i ∈ τ.support, (restrictHom (MvPolynomial.X i)) ^ (τ i) = 0 := by
            refine Finset.prod_eq_zero hi₀τ ?_
            simp [restrictHom, hi₀I, zero_pow (Finsupp.mem_support_iff.mp hi₀τ)]
          simp [h0]
      · intro hnot; exact absurd hμ hnot
    have hq0 : q.coeff ν = 0 := by simp [h0]
    rw [hq0] at hcoeff_q
    exact MvPolynomial.mem_support_iff.mp hμ hcoeff_q.symm
  have hq_deg : q.totalDegree ≤ p.totalDegree := by
    rw [hq_as]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ hτ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ τ.support, (restrictHom (MvPolynomial.X i) ^ τ i).totalDegree
        ≤ ∑ i ∈ τ.support, τ i := Finset.sum_le_sum fun i _ => by
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          by_cases hi : i ∈ I <;> simp [restrictHom, hi, MvPolynomial.totalDegree_X]
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hτ
  obtain ⟨u, _, hu_ne⟩ := mvPoly_exists_eval_ne_zero_on_grid S q hq_ne (by omega)
  let c : Fin m → F := fun i => if hi : i ∈ I then u (eI.symm ⟨i, hi⟩) else 0
  have heval_eq : MvPolynomial.eval c p = MvPolynomial.eval u q := by
    dsimp only [q, restrictHom]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
        simp only [map_mul, hf]
        congr 1
        by_cases hi : i ∈ I <;> simp [c, hi]
  have hp_c_ne : MvPolynomial.eval c p ≠ 0 := heval_eq ▸ hu_ne
  refine ⟨I, c, le_min hI_le_m hI_le_k, fun i hi => by simp [c, hi], ?_⟩
  let C_mat := ∑ i ∈ I, c i • B i
  have hC_full : C_mat = ∑ i : Fin m, c i • B i := by
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by simp [c, hi]
  let C' := Matrix.reindex e.symm e.symm (P * C_mat * Q)
  have hC'_eq : C' = M_poly.map (MvPolynomial.eval c) := by
    ext x y
    simp only [C', M_poly, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
    have hmul : (P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C).map
        (MvPolynomial.eval c) = P * C_mat * Q := by
      rw [Matrix.map_mul, Matrix.map_mul, symbolicMatrixPoly_map_eval, ← hC_full]
      have hP_ev : (P.map MvPolynomial.C).map (MvPolynomial.eval c) = P := by ext i j; simp
      have hQ_ev : (Q.map MvPolynomial.C).map (MvPolynomial.eval c) = Q := by ext i j; simp
      rw [hP_ev, hQ_ev]
    exact (congrFun (congrFun hmul (e x)) (e y)).symm
  have hbp_ne : blockProd C' t ≠ 0 := fun h0 => by
    apply hp_c_ne
    have hbp_map : blockProd C' t = (blockProd M_poly t).map (MvPolynomial.eval c) := by
      rw [hC'_eq]; cases t with
      | zero => rfl
      | succ u => simp only [blockProd, Matrix.map_mul, Matrix.map_pow]; rfl
    have := congrFun (congrFun (hbp_map.symm.trans h0) a) b
    simpa [p] using this
  have hwC : wongIndex (pairSpace A C_mat) A = maxZeroPrefix C' n := by
    have h1 := (lemma16_wongIndex_leftRightAction hP hQ (pairSpace A C_mat) A).symm
    have hre : Matrix.reindex e e C' = P * C_mat * Q := by simp [C']
    rw [leftRightAction_pairSpace, hPAQ, ← hre] at h1
    exact h1.trans (lemma17_wongIndex_eq_maxZeroPrefix hr C')
  rw [hwC]
  by_contra hge
  push Not at hge
  exact hbp_ne ((forall_blockProd_zero_iff_le_maxZeroPrefix C' hk).mpr hge t ht_lt)

/-- **Subset Rank-Increment Lemma over Arbitrary `(n + 1)`-Subsets `S ⊆ F` (`0 ∉ S` Allowed):**
Under the hypotheses of `Lemma 20`, for every `ℓ_eff` with `min m k ≤ ℓ_eff ≤ m`, there exists a
subset `I : Finset (Fin m)` of exact size `I.card = ℓ_eff` and coefficients `α : Fin m → F`
strictly inside `S` (`∀ i ∈ I, α i ∈ S`) such that `A.rank + 1 ≤ (A + ∑ i ∈ I, α i • B i).rank`. -/
theorem lemma20_subset_rank_increment {F : Type*} [Field F] {m n k ℓ_eff : Nat}
    (S : Finset F) (hS : n + 1 ≤ S.card)
    {B : MatrixSpace F m n} {A : Matrix (Fin n) (Fin n) F}
    (hk : k ≤ n) (hℓ1 : min m k ≤ ℓ_eff) (hℓ2 : ℓ_eff ≤ m)
    (hw : wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A) < k) :
    ∃ (I : Finset (Fin m)) (α : Fin m → F),
      I.card = ℓ_eff ∧ (∀ i ∈ I, α i ∈ S) ∧
      A.rank + 1 ≤ (A + ∑ i ∈ I, α i • B i).rank := by
  classical
  obtain ⟨I₀, c, hI₀_card, _, hwC⟩ := lemma20_sparse_wong_witness S hS hk hw
  -- Pad `I₀` to a superset `I ⊇ I₀` of exact size `ℓ_eff`.
  have hpad : ∃ I : Finset (Fin m), I₀ ⊆ I ∧ I.card = ℓ_eff := by
    have hrem : ℓ_eff - I₀.card ≤ (Finset.univ \ I₀).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hrem
    refine ⟨I₀ ∪ J, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint I₀ J :=
      Finset.disjoint_left.mpr fun x hx hJ => (Finset.mem_sdiff.mp (hJsub hJ)).2 hx
    rw [Finset.card_union_of_disjoint hdisj, hJcard]
    omega
  obtain ⟨I, hI₀I, hIcard⟩ := hpad
  let C_mat := ∑ i ∈ I₀, c i • B i
  obtain ⟨_, lam, _, hinc⟩ := fact14_rank_increment_of_wongIndex_lt S hS A C_mat (lt_of_lt_of_le hwC hk)
  let r := A.rank
  obtain ⟨rowIdx, colIdx, hdet_inc⟩ := exists_det_submatrix_ne_zero_of_rank (A + lam • C_mat)
  have hr1 : r + 1 ≤ (A + lam • C_mat).rank := hinc
  have hex_minor : ∃ (rIdx cIdx : Fin (r + 1) → Fin n),
      ((A + lam • C_mat).submatrix rIdx cIdx).det ≠ 0 := by
    let M0 := (A + lam • C_mat).submatrix rowIdx colIdx
    have hM0_unit : IsUnit M0 := (Matrix.isUnit_iff_isUnit_det M0).mpr (isUnit_iff_ne_zero.mpr hdet_inc)
    let subRows : Fin (r + 1) → Fin (A + lam • C_mat).rank := fun i => ⟨i.val, by omega⟩
    let M1 : Matrix (Fin (r + 1)) (Fin (A + lam • C_mat).rank) F := M0.submatrix subRows id
    have hM1_rank : M1.rank = r + 1 := by
      have hrows_ind : LinearIndependent F M1ᵀ.col := by
        have hM0_ind := Matrix.linearIndependent_rows_iff_isUnit.mpr hM0_unit
        change LinearIndependent F (M0.row ∘ subRows)
        exact hM0_ind.comp subRows fun a b hab => Fin.ext (by simpa [subRows] using congrArg Fin.val hab)
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hrows_ind,
        Fintype.card_fin]
    obtain ⟨r2, c2, hdet2⟩ := exists_det_submatrix_ne_zero_of_rank M1
    refine ⟨fun i => rowIdx (subRows (r2 (finCongr hM1_rank.symm i))),
      fun j => colIdx (c2 (finCongr hM1_rank.symm j)), ?_⟩
    have hmat_eq : (A + lam • C_mat).submatrix
          (fun i => rowIdx (subRows (r2 (finCongr hM1_rank.symm i))))
          (fun j => colIdx (c2 (finCongr hM1_rank.symm j))) =
        Matrix.reindex (finCongr hM1_rank) (finCongr hM1_rank) (M1.submatrix r2 c2) := by
      ext i j; simp [M1, M0, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hmat_eq, Matrix.det_reindex_self]
    exact hdet2
  obtain ⟨rIdx, cIdx, hdet_lam⟩ := hex_minor
  let eI : Fin ℓ_eff ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIcard])).symm
  let M_I : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (Fin ℓ_eff) F) :=
    (A.map MvPolynomial.C + ∑ t : Fin ℓ_eff,
      (MvPolynomial.X t : MvPolynomial (Fin ℓ_eff) F) • (B (eI t).1).map MvPolynomial.C).submatrix
      rIdx cIdx
  let evalPt : Fin ℓ_eff → F := fun t => if (eI t).1 ∈ I₀ then lam * c (eI t).1 else 0
  have hM_I_eval : M_I.map (MvPolynomial.eval evalPt) = (A + lam • C_mat).submatrix rIdx cIdx := by
    ext i j
    simp only [M_I, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, C_mat, Finset.mul_sum]
    congr 1
    have hsum : ∑ t : Fin ℓ_eff, evalPt t * B (eI t).1 (rIdx i) (cIdx j) =
        ∑ x ∈ I, (if x ∈ I₀ then lam * c x else 0) * B x (rIdx i) (cIdx j) := by
      rw [← Finset.sum_coe_sort I]
      exact Fintype.sum_equiv eI _ _ fun t => rfl
    rw [hsum, ← Finset.sum_subset hI₀I fun x _ hx => by simp [hx]]
    refine Finset.sum_congr rfl fun x hx => by simp [hx, mul_assoc]
  have hdet_poly_ne : M_I.det ≠ 0 := fun h0 => by
    apply hdet_lam
    have := congrArg (MvPolynomial.eval evalPt) h0
    rw [map_zero, ← det_map_eq, hM_I_eval] at this
    exact this
  have hdet_deg : M_I.det.totalDegree ≤ r + 1 := by
    refine totalDegree_det_le_of_entry_le_one M_I fun i j => ?_
    simp only [M_I, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hr_lt : r + 1 < S.card := by
    have : r < n := lt_of_lt_of_le (Nat.lt_of_succ_le hinc) (rank_le_n _)
    omega
  obtain ⟨u, huS, hu_ne⟩ := mvPoly_exists_eval_ne_zero_on_grid S M_I.det hdet_poly_ne (by omega)
  let α : Fin m → F := fun i => if hi : i ∈ I then u (eI.symm ⟨i, hi⟩) else 0
  refine ⟨I, α, hIcard, fun i hi => by simp [α, hi, huS], ?_⟩
  have hM_α : M_I.map (MvPolynomial.eval u) = (A + ∑ i ∈ I, α i • B i).submatrix rIdx cIdx := by
    ext i j
    simp only [M_I, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    congr 1
    rw [← Finset.sum_coe_sort I]
    exact Fintype.sum_equiv eI _ _ fun t => by simp [α]
  have hdet_α : ((A + ∑ i ∈ I, α i • B i).submatrix rIdx cIdx).det ≠ 0 := by
    rw [← hM_α, det_map_eq]; exact hu_ne
  have hrk := Matrix.rank_of_det_ne_zero hdet_α
  rw [Fintype.card_fin] at hrk
  exact hrk ▸ Matrix.rank_submatrix_le (A + ∑ i ∈ I, α i • B i) rIdx cIdx

/-! ## Section 3: Computable Echelon Rank, Gauss Basis Extraction, `Algorithm 1`, and `Algorithm 2` -/

/-- Reduce vector `v : Fin N → F` against an ordered list of normalized echelon pivots. -/
def reduceVec {F : Type*} [Field F] {N : Nat}
    (pivots : List (Fin N × (Fin N → F))) (v : Fin N → F) : Fin N → F :=
  pivots.foldl (fun acc pw => fun j => acc j - acc pw.1 * pw.2 j) v

/-- First nonzero coordinate of a vector `v : Fin N → F`, if any. -/
def firstNonzero {F : Type*} [Field F] [DecidableEq F] {N : Nat} (v : Fin N → F) : Option (Fin N) :=
  (List.finRange N).find? fun p => decide (v p ≠ 0)

/-- Single incremental Gaussian echelon step recording normalized pivots and selected indices. -/
def echelonStep {F : Type*} [Field F] [DecidableEq F] {N : Nat}
    (st : List (Fin N × (Fin N → F)) × List Nat) (iv : Nat × (Fin N → F)) :
    List (Fin N × (Fin N → F)) × List Nat :=
  let vRed := reduceVec st.1 iv.2
  match firstNonzero vRed with
  | none => st
  | some p =>
      let w : Fin N → F := fun j => (vRed p)⁻¹ * vRed j
      (st.1 ++ [(p, w)], st.2 ++ [iv.1])

/-- Computable Gaussian echelon extraction over a list of indexed vectors in `Fin N → F`. -/
def echelonExtract {F : Type*} [Field F] [DecidableEq F] {N : Nat}
    (vs : List (Fin N → F)) : List (Fin N × (Fin N → F)) × List Nat :=
  (vs.zipIdx.map fun p => (p.2, p.1)).foldl echelonStep ([], [])

-- Invariant maintained by `echelonStep`: triangular normalized pivots matching the span.
private structure EchelonInv {F : Type*} [Field F] {N : Nat}
    (pivots : List (Fin N × (Fin N → F))) (spanSet : Submodule F (Fin N → F)) : Prop where
  nodup_piv : (pivots.map Prod.fst).Nodup
  diag_one : ∀ pw ∈ pivots, pw.2 pw.1 = 1
  upper_zero : ∀ i j : Nat, (hi : i < pivots.length) → (hj : j < pivots.length) →
    i < j → (pivots[j]).2 (pivots[i]).1 = 0
  piv_mem : ∀ pw ∈ pivots, pw.2 ∈ spanSet

private theorem reduceVec_sub_mem {F : Type*} [Field F] {N : Nat}
    (pivots : List (Fin N × (Fin N → F))) (S : Submodule F (Fin N → F))
    (hpiv : ∀ pw ∈ pivots, pw.2 ∈ S) (v : Fin N → F) :
    v - reduceVec pivots v ∈ S := by
  induction pivots generalizing v with
  | nil => simp [reduceVec]
  | cons pw rest ih =>
      simp only [reduceVec, List.foldl_cons]
      have hpw : pw.2 ∈ S := hpiv pw (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.2 ∈ S := fun q hq => hpiv q (List.mem_cons_of_mem _ hq)
      have h1 := ih hrest (fun j => v j - v pw.1 * pw.2 j)
      have h2 : v - (fun j => v j - v pw.1 * pw.2 j) = v pw.1 • pw.2 := by
        funext j; simp [smul_eq_mul]
      have hsum : v - reduceVec rest (fun j => v j - v pw.1 * pw.2 j) =
          v pw.1 • pw.2 + ((fun j => v j - v pw.1 * pw.2 j) -
            reduceVec rest (fun j => v j - v pw.1 * pw.2 j)) := by
        funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      change v - reduceVec rest (fun j => v j - v pw.1 * pw.2 j) ∈ S
      rw [hsum]
      exact S.add_mem (S.smul_mem _ hpw) h1

private theorem reduceVec_zero_at_pivots {F : Type*} [Field F] {N : Nat}
    (pivots : List (Fin N × (Fin N → F))) (S : Submodule F (Fin N → F))
    (hinv : EchelonInv pivots S) (v : Fin N → F) :
    ∀ pw ∈ pivots, reduceVec pivots v pw.1 = 0 := by
  -- Induct by `List.reverse` (append on the right) or strong induction on list length.
  induction pivots using List.reverseRecOn with
  | nil => intro pw h; cases h
  | append_singleton rest pw ih =>
      have hrest_inv : EchelonInv rest S :=
        { nodup_piv := (List.nodup_append.mp (by simpa using hinv.nodup_piv)).1
          diag_one := fun q hq => hinv.diag_one q (List.mem_append_left _ hq)
          upper_zero := fun i j hi hj hij => by
            have := hinv.upper_zero i j (by simp; omega) (by simp; omega) hij
            simpa [List.getElem_append_left hi, List.getElem_append_left hj] using this
          piv_mem := fun q hq => hinv.piv_mem q (List.mem_append_left _ hq) }
      intro q hq
      simp only [reduceVec, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases List.mem_append.mp hq with hqr | hqpw
      · have h0 := ih hrest_inv q hqr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqr
        have hup : pw.2 (rest[i]).1 = 0 := by
          have := hinv.upper_zero i rest.length (by simp; omega) (by simp) (by omega)
          simpa [List.getElem_append_left hi] using this
        change reduceVec rest v (rest[i]).1 - reduceVec rest v pw.1 * pw.2 (rest[i]).1 = 0
        rw [h0, hup, mul_zero, sub_zero]
      · simp only [List.mem_singleton] at hqpw; subst hqpw
        have h1 := hinv.diag_one q (by simp)
        change reduceVec rest v q.1 - reduceVec rest v q.1 * q.2 q.1 = 0
        rw [h1, mul_one, sub_self]

private theorem linearIndependent_of_echelonInv {F : Type*} [Field F] {N : Nat}
    (pivots : List (Fin N × (Fin N → F))) (S : Submodule F (Fin N → F))
    (hinv : EchelonInv pivots S) :
    LinearIndependent F (fun i : Fin pivots.length => (pivots[i.val]).2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Strong induction on `i : Nat` from `0` to `pivots.length - 1`.
  have hzero : ∀ i : Nat, (hi : i < pivots.length) → c ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi
        have hpt := congrFun hc (pivots[i]).1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
        have hsingle : ∑ j : Fin pivots.length, c j * (pivots[j.val]).2 (pivots[i]).1 =
            c ⟨i, hi⟩ * (pivots[i]).2 (pivots[i]).1 := by
          refine Finset.sum_eq_single (⟨i, hi⟩ : Fin pivots.length)
            (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ _) h)
          by_cases hlt : j.val < i
          · rw [ih j.val hlt j.isLt, zero_mul]
          · have hgt : i < j.val := by
              have hne : j.val ≠ i := fun h => hji (Fin.ext h)
              omega
            rw [hinv.upper_zero i j.val hi j.isLt hgt, mul_zero]
        rw [hsingle, hinv.diag_one _ (List.getElem_mem hi), mul_one] at hpt
        exact hpt
  exact fun i => hzero i.val i.isLt

private theorem echelonStep_spec {F : Type*} [Field F] [DecidableEq F] {N : Nat}
    (pivots : List (Fin N × (Fin N → F))) (sel : List Nat) (idx : Nat) (v : Fin N → F)
    (U : Submodule F (Fin N → F))
    (hinv : EchelonInv pivots U)
    (hspan_piv : U ≤ Submodule.span F (Set.range fun i : Fin pivots.length => (pivots[i.val]).2)) :
    let res := echelonStep (pivots, sel) (idx, v)
    let U' := U ⊔ Submodule.span F {v}
    EchelonInv res.1 U' ∧
    U' ≤ Submodule.span F (Set.range fun i : Fin res.1.length => (res.1[i.val]).2) ∧
    (∀ k ∈ res.2, k ∈ sel ∨ k = idx) ∧
    (sel.length = pivots.length → res.2.length = res.1.length) := by
  let P : List (Fin N × (Fin N → F)) × List Nat → Prop := fun res =>
    let U' := U ⊔ Submodule.span F {v}
    EchelonInv res.1 U' ∧
    U' ≤ Submodule.span F (Set.range fun i : Fin res.1.length => (res.1[i.val]).2) ∧
    (∀ k ∈ res.2, k ∈ sel ∨ k = idx) ∧
    (sel.length = pivots.length → res.2.length = res.1.length)
  change P (echelonStep (pivots, sel) (idx, v))
  have hsub_mem := reduceVec_sub_mem pivots U hinv.piv_mem v
  cases hfn : firstNonzero (reduceVec pivots v) with
  | none =>
      have hres : echelonStep (pivots, sel) (idx, v) = (pivots, sel) := by
        simp [echelonStep, hfn]
      rw [hres]
      have hvRed0 : reduceVec pivots v = 0 := by
        funext p
        by_contra hne
        have hfind := List.find?_eq_none.mp hfn p (List.mem_finRange p)
        simp at hfind
        exact hne hfind
      have hvU : v ∈ U := by simpa [hvRed0] using hsub_mem
      have hU' : U ⊔ Submodule.span F {v} = U :=
        sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
      dsimp only [P]
      rw [hU']
      exact ⟨hinv, hspan_piv, fun k hk => Or.inl hk, fun h => h⟩
  | some p =>
      let w : Fin N → F := fun j => (reduceVec pivots v p)⁻¹ * reduceVec pivots v j
      have hres : echelonStep (pivots, sel) (idx, v) = (pivots ++ [(p, w)], sel ++ [idx]) := by
        simp [echelonStep, hfn, w]
      rw [hres]
      have hp_ne : reduceVec pivots v p ≠ 0 := by
        have := List.find?_some hfn; simpa using this
      have hp_not_mem : p ∉ pivots.map Prod.fst := by
        intro hmem
        obtain ⟨pw, hpw, rfl⟩ := List.mem_map.mp hmem
        exact hp_ne (reduceVec_zero_at_pivots pivots U hinv v pw hpw)
      have hw_mem : w ∈ U ⊔ Submodule.span F {v} := by
        have hvRed_mem : reduceVec pivots v ∈ U ⊔ Submodule.span F {v} := by
          have hde : reduceVec pivots v = v - (v - reduceVec pivots v) := by abel
          rw [hde]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
            (Submodule.mem_sup_left hsub_mem)
        exact Submodule.smul_mem _ (reduceVec pivots v p)⁻¹ hvRed_mem
      have hinv' : EchelonInv (pivots ++ [(p, w)]) (U ⊔ Submodule.span F {v}) :=
        { nodup_piv := by
            rw [List.map_append, List.map_singleton, List.nodup_append]
            exact ⟨hinv.nodup_piv, List.nodup_singleton p, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hp_not_mem (h ▸ hx)⟩
          diag_one := fun q hq => by
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact hinv.diag_one q hq1
            · simp only [List.mem_singleton] at hq2; subst hq2
              simp [w, inv_mul_cancel₀ hp_ne]
          upper_zero := fun i j hi hj hij => by
            by_cases hjlt : j < pivots.length
            · have hilt : i < pivots.length := lt_trans hij hjlt
              simpa [List.getElem_append_left hilt, List.getElem_append_left hjlt] using
                hinv.upper_zero i j hilt hjlt hij
            · have hjeq : j = pivots.length := by simp at hj; omega
              have hilt : i < pivots.length := by omega
              subst hjeq
              simp only [List.getElem_append_left hilt, List.getElem_append_right le_rfl,
                Nat.sub_self, List.getElem_cons_zero]
              have h0 := reduceVec_zero_at_pivots pivots U hinv v (pivots[i]) (List.getElem_mem hilt)
              simp [w, h0]
          piv_mem := fun q hq => by
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact Submodule.mem_sup_left (hinv.piv_mem q hq1)
            · simp only [List.mem_singleton] at hq2; subst hq2; exact hw_mem }
      have hspan' : U ⊔ Submodule.span F {v} ≤
          Submodule.span F (Set.range fun i : Fin (pivots ++ [(p, w)]).length =>
            ((pivots ++ [(p, w)])[i.val]).2) := by
        have hsub_old : Submodule.span F (Set.range fun i : Fin pivots.length => (pivots[i.val]).2) ≤
            Submodule.span F (Set.range fun i : Fin (pivots ++ [(p, w)]).length =>
              ((pivots ++ [(p, w)])[i.val]).2) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨i.val, by simp⟩, by simp [List.getElem_append_left i.isLt]⟩
        refine sup_le (hspan_piv.trans hsub_old) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        have hde : v = (v - reduceVec pivots v) + reduceVec pivots v p • w := by
          funext j; simp [w, ← mul_assoc, mul_inv_cancel₀ hp_ne]
        have hv_mem : (v - reduceVec pivots v) + reduceVec pivots v p • w ∈
            Submodule.span F (Set.range fun i : Fin (pivots ++ [(p, w)]).length =>
              ((pivots ++ [(p, w)])[i.val]).2) := by
          refine Submodule.add_mem _ (hsub_old (hspan_piv hsub_mem)) (Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span ⟨⟨pivots.length, by simp⟩, by simp⟩
        have htmp : ∀ x : Fin N → F, x = v →
            x ∈ Submodule.span F (Set.range fun i : Fin (pivots ++ [(p, w)]).length =>
              ((pivots ++ [(p, w)])[i.val]).2) →
            v ∈ Submodule.span F (Set.range fun i : Fin (pivots ++ [(p, w)]).length =>
              ((pivots ++ [(p, w)])[i.val]).2) := fun _ hx h => hx ▸ h
        exact htmp _ hde.symm hv_mem
      dsimp only [P]
      refine ⟨hinv', hspan', fun k hk => ?_, fun h => by simp [h]⟩
      rcases List.mem_append.mp hk with h1 | h2
      · exact Or.inl h1
      · simp only [List.mem_singleton] at h2; exact Or.inr h2

/-- Master specification of `echelonExtract`: the extracted pivots are linearly independent,
number at most `N`, span the exact same subspace as `vs`, and match the selected input indices. -/
theorem echelonExtract_spec {F : Type*} [Field F] [DecidableEq F] {N : Nat}
    (vs : List (Fin N → F)) :
    let res := echelonExtract vs
    res.1.length = res.2.length ∧
    res.1.length ≤ N ∧
    res.1.length = Module.finrank F (Submodule.span F {x | x ∈ vs}) ∧
    (∀ k ∈ res.2, k < vs.length) ∧
    Submodule.span F {x | ∃ k ∈ res.2, ∃ hk : k < vs.length, x = vs[k]} =
      Submodule.span F {x | x ∈ vs} ∧
    LinearIndependent F (fun i : Fin res.2.length =>
      vs.getD (res.2[i.val]) 0) := by
  -- Prove by folding invariant over prefixes of `vs`.
  have hfold : ∀ (L : List (Fin N → F)),
      let res := echelonExtract L
      let U := Submodule.span F {x | x ∈ L}
      let S_sel := Submodule.span F {x | ∃ k ∈ res.2, ∃ hk : k < L.length, x = L[k]}
      EchelonInv res.1 U ∧
      U ≤ Submodule.span F (Set.range fun i : Fin res.1.length => (res.1[i.val]).2) ∧
      res.1.length = res.2.length ∧
      (∀ k ∈ res.2, k < L.length) ∧
      EchelonInv res.1 S_sel ∧
      S_sel = U := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
        let Q0 : List (Fin N × (Fin N → F)) × List Nat → Prop := fun res =>
          let U := Submodule.span F {x | x ∈ ([] : List (Fin N → F))}
          let S_sel := Submodule.span F {x | ∃ k ∈ res.2, ∃ hk : k < ([] : List (Fin N → F)).length,
            x = ([] : List (Fin N → F))[k]}
          EchelonInv res.1 U ∧
          U ≤ Submodule.span F (Set.range fun i : Fin res.1.length => (res.1[i.val]).2) ∧
          res.1.length = res.2.length ∧
          (∀ k ∈ res.2, k < ([] : List (Fin N → F)).length) ∧
          EchelonInv res.1 S_sel ∧
          S_sel = U
        change Q0 (echelonExtract [])
        have hnil : echelonExtract ([] : List (Fin N → F)) = ([], []) := rfl
        rw [hnil]
        dsimp only [Q0]
        refine ⟨{ nodup_piv := List.nodup_nil
                  diag_one := fun _ h => nomatch h
                  upper_zero := fun _ _ hi _ _ => nomatch hi
                  piv_mem := fun _ h => nomatch h },
          (by simp), rfl, (fun _ h => nomatch h),
          { nodup_piv := List.nodup_nil
            diag_one := fun _ h => nomatch h
            upper_zero := fun _ _ hi _ _ => nomatch hi
            piv_mem := fun _ h => nomatch h },
          (by simp)⟩
    | append_singleton rest v ih =>
        have hzip : (rest ++ [v]).zipIdx = rest.zipIdx ++ [(v, rest.length)] := by
          simp [List.zipIdx_append]
        have hstep_eq : echelonExtract (rest ++ [v]) =
            echelonStep (echelonExtract rest) (rest.length, v) := by
          simp only [echelonExtract, hzip, List.map_append, List.foldl_append]; rfl
        obtain ⟨hinv, hspan, hlen, hlt, _, hsel_eq⟩ := ih
        set st := echelonExtract rest
        have hstep := echelonStep_spec st.1 st.2 rest.length v (Submodule.span F {x | x ∈ rest})
          hinv hspan
        have hU_eq : Submodule.span F {x | x ∈ rest ++ [v]} =
            Submodule.span F {x | x ∈ rest} ⊔ Submodule.span F {v} := by
          rw [← Submodule.span_union]
          congr 1; ext x; simp [or_comm]
        have hsel_sub : Submodule.span F {x | ∃ k ∈ (echelonStep st (rest.length, v)).2,
              ∃ hk : k < (rest ++ [v]).length, x = (rest ++ [v])[k]} =
            Submodule.span F {x | x ∈ rest ++ [v]} := by
          apply le_antisymm
          · refine Submodule.span_le.mpr ?_
            rintro _ ⟨k, _, hk, rfl⟩
            exact Submodule.subset_span (List.getElem_mem hk)
          · rw [hU_eq]
            cases hfn : firstNonzero (reduceVec st.1 v) with
            | none =>
                have hres : echelonStep st (rest.length, v) = st := by
                  simp [echelonStep, hfn]
                simp only [hres]
                have hvRed0 : reduceVec st.1 v = 0 := by
                  funext p; by_contra hne
                  have h0 := List.find?_eq_none.mp hfn p (List.mem_finRange p)
                  simp at h0; exact hne h0
                have hvU : v ∈ Submodule.span F {x | x ∈ rest} := by
                  simpa [hvRed0] using reduceVec_sub_mem st.1 _ hinv.piv_mem v
                refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
                · rw [← hsel_eq]
                  refine Submodule.span_mono ?_
                  rintro _ ⟨k, hk, hkl, rfl⟩
                  exact ⟨k, hk, by simp; omega, by simp [List.getElem_append_left hkl]⟩
                · rw [← hsel_eq] at hvU
                  refine (Submodule.span_mono ?_) hvU
                  rintro _ ⟨k, hk, hkl, rfl⟩
                  exact ⟨k, hk, by simp; omega, by simp [List.getElem_append_left hkl]⟩
            | some p =>
                have hres2 : (echelonStep st (rest.length, v)).2 = st.2 ++ [rest.length] := by
                  simp [echelonStep, hfn]
                simp only [hres2]
                refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
                · rw [← hsel_eq]
                  refine Submodule.span_mono ?_
                  rintro _ ⟨k, hk, hkl, rfl⟩
                  exact ⟨k, List.mem_append_left _ hk, by simp; omega,
                    by simp [List.getElem_append_left hkl]⟩
                · exact Submodule.subset_span ⟨rest.length, by simp, by simp, by simp⟩
        let Q1 : List (Fin N × (Fin N → F)) × List Nat → Prop := fun res =>
          let U := Submodule.span F {x | x ∈ rest ++ [v]}
          let S_sel := Submodule.span F {x | ∃ k ∈ res.2, ∃ hk : k < (rest ++ [v]).length,
            x = (rest ++ [v])[k]}
          EchelonInv res.1 U ∧
          U ≤ Submodule.span F (Set.range fun i : Fin res.1.length => (res.1[i.val]).2) ∧
          res.1.length = res.2.length ∧
          (∀ k ∈ res.2, k < (rest ++ [v]).length) ∧
          EchelonInv res.1 S_sel ∧
          S_sel = U
        change Q1 (echelonExtract (rest ++ [v]))
        rw [hstep_eq]
        dsimp only [Q1]
        refine ⟨hU_eq.symm ▸ hstep.1, hU_eq.symm ▸ hstep.2.1,
          (hstep.2.2.2 hlen.symm).symm, fun k hk => ?_,
          hsel_sub.symm ▸ (hU_eq.symm ▸ hstep.1), hsel_sub⟩
        rcases hstep.2.2.1 k hk with hk1 | rfl
        · have := hlt k hk1; simp; omega
        · simp
  obtain ⟨hinv, hspan, hlen, hlt, _, hsel_eq⟩ := hfold vs
  have hcard_le : (echelonExtract vs).1.length ≤ N := by
    have hnodup := hinv.nodup_piv
    have h1 := List.Nodup.length_le_card hnodup
    simpa [List.length_map, Fintype.card_fin] using h1
  have hsp_eq : Submodule.span F (Set.range fun i : Fin (echelonExtract vs).1.length =>
      ((echelonExtract vs).1[i.val]).2) = Submodule.span F {x | x ∈ vs} := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact hinv.piv_mem _ (List.getElem_mem i.isLt)
    · exact hspan
  have hfinrank : (echelonExtract vs).1.length =
      Module.finrank F (Submodule.span F {x | x ∈ vs}) := by
    rw [← hsp_eq, finrank_span_eq_card (linearIndependent_of_echelonInv _ _ hinv), Fintype.card_fin]
  have hsel_ind : LinearIndependent F (fun i : Fin (echelonExtract vs).2.length =>
      vs.getD ((echelonExtract vs).2[i.val]) 0) := by
    let f : Fin (echelonExtract vs).2.length → Fin N → F :=
      fun i => vs.getD ((echelonExtract vs).2[i.val]) 0
    have hsp_f : Submodule.span F (Set.range f) = Submodule.span F {x | x ∈ vs} := by
      rw [← hsel_eq]; congr 1; ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq, f]
      constructor
      · rintro ⟨i, rfl⟩
        have hki := hlt _ (List.getElem_mem i.isLt)
        exact ⟨(echelonExtract vs).2[i.val], List.getElem_mem i.isLt, hki,
          by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hki]⟩
      · rintro ⟨k, hk, hkl, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
        exact ⟨⟨i, hi⟩, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]⟩
    have hcard_eq : Fintype.card (Fin (echelonExtract vs).2.length) =
        Module.finrank F (Submodule.span F (Set.range f)) := by
      rw [hsp_f, ← hfinrank, hlen, Fintype.card_fin]
    let g : Fin (echelonExtract vs).2.length → Submodule.span F (Set.range f) :=
      fun i => ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩
    have htop_g : ⊤ ≤ Submodule.span F (Set.range g) := by
      intro x _
      have hmap : Submodule.map (Submodule.subtype (Submodule.span F (Set.range f)))
          (Submodule.span F (Set.range g)) = Submodule.span F (Set.range f) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      have hx : (x : Fin N → F) ∈ Submodule.map (Submodule.subtype (Submodule.span F (Set.range f)))
          (Submodule.span F (Set.range g)) := hmap.symm ▸ x.2
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have hg : LinearIndependent F g :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop_g hcard_eq
    exact hg.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  exact ⟨hlen, hcard_le, hfinrank, hlt, hsel_eq, hsel_ind⟩

/-- Computable Gaussian matrix rank over any `[Field F] [DecidableEq F]`. -/
def gaussRank {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) : Nat :=
  (echelonExtract ((List.finRange n).map fun j => M.col j)).1.length

/-- Computable `gaussRank M` equals `M.rank`. -/
theorem gaussRank_eq_rank {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) :
    gaussRank M = M.rank := by
  have hspec := (echelonExtract_spec ((List.finRange n).map fun j => M.col j)).2.2.1
  have hset : {x | x ∈ (List.finRange n).map fun j => M.col j} = Set.range M.col := by
    ext v; simp [Set.mem_ofPred_eq]
  rw [gaussRank, hspec, hset, Matrix.rank_eq_finrank_span_cols]

/-- Flatten an `n × n` matrix into a vector in `Fin (n * n) → F`. -/
def flattenMat {F : Type*} {n : Nat} (M : Matrix (Fin n) (Fin n) F) : Fin (n * n) → F :=
  fun idx => M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Computable Gaussian basis extraction reducing `m` generators to `m' ≤ n²` linearly independent
generators spanning the exact same matrix space (`O(m n⁴)` field operations). -/
def extractBasis {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) : Σ m' : Nat, MatrixSpace F m' n :=
  let sel := (echelonExtract ((List.finRange m).map fun i => flattenMat (B i))).2
  ⟨sel.length, fun idx => B (Fin.mk (sel[idx.val] % m) (by
    have hlt := (echelonExtract_spec ((List.finRange m).map fun i => flattenMat (B i))).2.2.2.1
      (sel[idx.val]) (List.getElem_mem idx.isLt)
    simp only [List.length_map, List.length_finRange] at hlt
    exact Nat.mod_lt _ (by omega)))⟩

/-- `extractBasis` produces at most `n * n` linearly independent generators with the exact same
linear span and `commRank`. -/
theorem extractBasis_spec {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) :
    let ex := extractBasis B
    ex.1 ≤ n * n ∧
    (∀ M : Matrix (Fin n) (Fin n) F, InMatrixSpan ex.2 M ↔ InMatrixSpan B M) ∧
    commRank ex.2 = commRank B ∧
    LinearIndependent F ex.2 := by
  let vs := (List.finRange m).map fun i => flattenMat (B i)
  have hsp := echelonExtract_spec vs
  obtain ⟨hlen, hleN, _, hlt, hsel_eq, hsel_ind⟩ := hsp
  let flatEquiv : Matrix (Fin n) (Fin n) F ≃ₗ[F] (Fin (n * n) → F) :=
    { toFun := flattenMat
      invFun := fun v i j => v (finProdFinEquiv (i, j))
      left_inv := fun M => by ext i j; simp [flattenMat]
      right_inv := fun v => by
        funext idx; dsimp only [flattenMat]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex_get : ∀ i : Fin (echelonExtract vs).2.length,
      flattenMat ((extractBasis B).2 i) = vs.getD ((echelonExtract vs).2[i.val]) 0 := by
    intro i
    have hki : (echelonExtract vs).2[i.val] < vs.length := hlt _ (List.getElem_mem i.isLt)
    have hkm : (echelonExtract vs).2[i.val] < m := by simpa [vs] using hki
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hki, Option.getD_some]
    dsimp only [extractBasis]
    have hvs_get : vs[(echelonExtract vs).2[i.val]] = flattenMat (B ⟨(echelonExtract vs).2[i.val], hkm⟩) := by
      simp [vs]
    rw [hvs_get]
    congr 1
    exact congrArg B (Fin.ext (Nat.mod_eq_of_lt hkm))
  have hspan_iff : ∀ M : Matrix (Fin n) (Fin n) F,
      InMatrixSpan (extractBasis B).2 M ↔ InMatrixSpan B M := by
    have hmem_span : ∀ {k : Nat} (T : MatrixSpace F k n) (M : Matrix (Fin n) (Fin n) F),
        InMatrixSpan T M ↔ flattenMat M ∈ Submodule.span F (Set.range fun i => flattenMat (T i)) := by
      intro k T M
      rw [Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩
        funext idx; simp [flattenMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩
        ext i j; have := congrFun hc (finProdFinEquiv (i, j))
        simpa [flattenMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this.symm
    intro M
    rw [hmem_span, hmem_span]
    have hset1 : Set.range (fun i => flattenMat ((extractBasis B).2 i)) =
        {x | ∃ k ∈ (echelonExtract vs).2, ∃ hk : k < vs.length, x = vs[k]} := by
      ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        have hki : (echelonExtract vs).2[i.val] < vs.length := hlt _ (List.getElem_mem i.isLt)
        refine ⟨(echelonExtract vs).2[i.val], List.getElem_mem i.isLt, hki, ?_⟩
        rw [hex_get i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hki, Option.getD_some]
      · rintro ⟨k, hk, hkl, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
        let iFin : Fin (echelonExtract vs).2.length := ⟨i, hi⟩
        refine ⟨iFin, ?_⟩
        have h1 := hex_get iFin
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some] at h1
        exact h1
    have hset2 : Set.range (fun i => flattenMat (B i)) = {x | x ∈ vs} := by
      ext x; simp [vs]
    rw [hset1, hset2, hsel_eq]
  have hcomm : commRank (extractBasis B).2 = commRank B := by
    apply le_antisymm
    · rw [commRank_le_iff]; intro M hM; exact rank_le_commRank ((hspan_iff M).mp hM)
    · rw [commRank_le_iff]; intro M hM; exact rank_le_commRank ((hspan_iff M).mpr hM)
  have hind : LinearIndependent F (extractBasis B).2 := by
    have h1 : LinearIndependent F (fun i : Fin (echelonExtract vs).2.length =>
        flatEquiv ((extractBasis B).2 i)) := by
      have heq : (fun i : Fin (echelonExtract vs).2.length =>
          flatEquiv ((extractBasis B).2 i)) =
          (fun i : Fin (echelonExtract vs).2.length =>
            vs.getD ((echelonExtract vs).2[i.val]) 0) :=
        funext fun i => hex_get i
      rw [heq]; exact hsel_ind
    exact h1.of_comp flatEquiv.toLinearMap
  have hdim_le : (extractBasis B).1 ≤ n * n := by
    change (echelonExtract vs).2.length ≤ n * n; omega
  exact ⟨hdim_le, hspan_iff, hcomm, hind⟩

/-- Enumerate all `k`-element sublists of a list `L`. -/
def chooseSubsets {α : Type*} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: rest => (chooseSubsets k rest).map (a :: ·) ++ chooseSubsets (k + 1) rest

/-- Enumerate all `S`-valued assignments to a list of indices `L`. -/
def evalGridTuples {α F : Type*} : List α → List F → List (List (α × F))
  | [], _ => [[]]
  | a :: rest, S => S.flatMap fun c => (evalGridTuples rest S).map ((a, c) :: ·)

/-- Evaluate `A + ∑_{(i, c) ∈ pairs} c • B i`. -/
def applyCombo {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F)
    (pairs : List (Fin m × F)) : Matrix (Fin n) (Fin n) F :=
  pairs.foldl (fun acc p => acc + p.2 • B p.1) A

private theorem applyCombo_inMatrixSpan {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) :
    ∀ (pairs : List (Fin m × F)) (A : Matrix (Fin n) (Fin n) F),
      InMatrixSpan B A → InMatrixSpan B (applyCombo B A pairs)
  | [], _, hA => hA
  | (i, c) :: rest, A, ⟨a, ha⟩ => by
      apply applyCombo_inMatrixSpan B rest
      refine ⟨fun j => a j + if j = i then c else 0, ?_⟩
      rw [ha]
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h

private theorem chooseSubsets_complete {α : Type*} [DecidableEq α] :
    ∀ (k : Nat) (L : List α) (I : Finset α),
      L.Nodup → (∀ x ∈ I, x ∈ L) → I.card = k →
      ∃ sub ∈ chooseSubsets k L, sub.Nodup ∧ sub.toFinset = I
  | 0, _, I, _, _, hcard =>
      ⟨[], by simp [chooseSubsets], List.nodup_nil, by simp [Finset.card_eq_zero.mp hcard]⟩
  | k + 1, [], I, _, hsub, hcard => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      exact absurd (hsub x hx) (by simp)
  | k + 1, a :: rest, I, hnodup, hsub, hcard => by
      rw [List.nodup_cons] at hnodup
      by_cases ha : a ∈ I
      · have hI' : (I.erase a).card = k := by rw [Finset.card_erase_of_mem ha, hcard]; simp
        have hsub' : ∀ x ∈ I.erase a, x ∈ rest := fun x hx => by
          rcases List.mem_cons.mp (hsub x (Finset.mem_of_mem_erase hx)) with rfl | hr
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hr
        obtain ⟨sub, hmem, hnd, htf⟩ := chooseSubsets_complete k rest (I.erase a) hnodup.2 hsub' hI'
        refine ⟨a :: sub, List.mem_append_left _ (List.mem_map.mpr ⟨sub, hmem, rfl⟩), ?_, ?_⟩
        · refine List.nodup_cons.mpr ⟨fun ha_sub => ?_, hnd⟩
          have : a ∈ I.erase a := by rw [← htf, List.mem_toFinset]; exact ha_sub
          exact (Finset.notMem_erase a I) this
        · rw [List.toFinset_cons, htf, Finset.insert_erase ha]
      · have hsub' : ∀ x ∈ I, x ∈ rest := fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hr
          · exact absurd hx ha
          · exact hr
        obtain ⟨sub, hmem, hnd, htf⟩ := chooseSubsets_complete (k + 1) rest I hnodup.2 hsub' hcard
        exact ⟨sub, List.mem_append_right _ hmem, hnd, htf⟩

private theorem evalGridTuples_complete {α F : Type*} (S : List F) (αfn : α → F) :
    ∀ (L : List α), (∀ x ∈ L, αfn x ∈ S) →
      L.map (fun x => (x, αfn x)) ∈ evalGridTuples L S
  | [], _ => by simp [evalGridTuples]
  | a :: rest, hS => by
      simp only [List.map_cons, evalGridTuples, List.mem_flatMap, List.mem_map]
      refine ⟨αfn a, hS a (List.mem_cons_self ..), rest.map (fun x => (x, αfn x)),
        evalGridTuples_complete S αfn rest (fun x hx => hS x (List.mem_cons_of_mem _ hx)), rfl⟩

private theorem applyCombo_map_eq_sum {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (αfn : Fin m → F) :
    ∀ (L : List (Fin m)) (A : Matrix (Fin n) (Fin n) F), L.Nodup →
      applyCombo B A (L.map fun i => (i, αfn i)) = A + ∑ i ∈ L.toFinset, αfn i • B i
  | [], A, _ => by simp [applyCombo]
  | a :: rest, A, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, applyCombo, List.foldl_cons]
      rw [show (rest.map fun i => (i, αfn i)).foldl (fun acc p => acc + p.2 • B p.1)
          (A + αfn a • B a) = (A + αfn a • B a) + ∑ i ∈ rest.toFinset, αfn i • B i from
        applyCombo_map_eq_sum B αfn rest (A + αfn a • B a) hnd.2]
      rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1)]
      abel

/-- Single greedy `k`-subset rank-augmentation step scanning `chooseSubsets k (finRange m)` and
`S^k`. -/
def greedyKStep {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) (k : Nat) (A : Matrix (Fin n) (Fin n) F) :
    Option (Matrix (Fin n) (Fin n) F) :=
  let r := gaussRank A
  ((chooseSubsets k (List.finRange m)).flatMap fun sub =>
    (evalGridTuples sub S).map (applyCombo B A)).find? fun M => decide (r < gaussRank M)

/-- Greedy rank-augmentation loop executing at most `fuel` augmentation rounds. -/
def greedyKLoop {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) (k : Nat) :
    Nat → Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F
  | 0, A => A
  | fuel + 1, A =>
      match greedyKStep B S k A with
      | none => A
      | some A' => greedyKLoop B S k fuel A'

private theorem greedyKLoop_spec {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) (k : Nat) :
    ∀ (fuel : Nat) (A : Matrix (Fin n) (Fin n) F),
      InMatrixSpan B A → n - A.rank ≤ fuel →
      let out := greedyKLoop B S k fuel A
      InMatrixSpan B out ∧ A.rank ≤ out.rank ∧ greedyKStep B S k out = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro A hA hfuel
      have hAn : A.rank = n := by have := rank_le_n A; omega
      refine ⟨hA, le_rfl, ?_⟩
      by_contra hne
      cases hst : greedyKStep B S k A with
      | none => exact hne hst
      | some M =>
          have hgt := List.find?_some hst
          simp only [decide_eq_true_eq, gaussRank_eq_rank] at hgt
          have := rank_le_n M
          omega
  | succ f ih =>
      intro A hA hfuel
      dsimp only [greedyKLoop]
      cases hst : greedyKStep B S k A with
      | none => exact ⟨hA, le_rfl, hst⟩
      | some A' =>
          have hmem := List.mem_of_find?_eq_some hst
          simp only [List.mem_flatMap, List.mem_map] at hmem
          obtain ⟨_, _, pairs, _, rfl⟩ := hmem
          have hA'_span := applyCombo_inMatrixSpan B pairs A hA
          have hgt := List.find?_some hst
          simp only [decide_eq_true_eq, gaussRank_eq_rank] at hgt
          obtain ⟨h1, h2, h3⟩ := ih (applyCombo B A pairs) hA'_span (by omega)
          exact ⟨h1, (Nat.le_of_lt hgt).trans h2, h3⟩

/-- **`Algorithm 1` (`greedyHalfApprox`):**
Computable deterministic greedy `1/2`-approximation algorithm scanning single basis updates
`A + λ • B_i` over `λ ∈ S`. -/
def greedyHalfApprox {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) : Matrix (Fin n) (Fin n) F :=
  if m = 0 then 0 else greedyKLoop B S 1 n 0

/-- **`Lemma 8` / `Lemma 23` (`lemma8_alg1_correct`):**
If `S : List F` is duplicate-free with `n + 1 ≤ S.length` (`0 ∉ S` allowed), then `Algorithm 1`
returns `A ∈ InMatrixSpan B` satisfying `commRank B ≤ 2 * A.rank`. -/
theorem lemma8_alg1_correct {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) (hS_nd : S.Nodup) (hS_len : n + 1 ≤ S.length) :
    let A := greedyHalfApprox B S
    InMatrixSpan B A ∧ commRank B ≤ 2 * A.rank := by
  by_cases hm : m = 0
  · subst hm
    have hcomm0 : commRank B = 0 := by
      rw [← Nat.le_zero, commRank_le_iff]; rintro M ⟨c, rfl⟩
      simp [Matrix.rank_zero]
    simp [greedyHalfApprox, hcomm0, zero_inMatrixSpan]
  · simp only [greedyHalfApprox, hm, ↓reduceIte]
    obtain ⟨hA_span, _, hstop⟩ := greedyKLoop_spec B S 1 n 0 (zero_inMatrixSpan B) (by simp)
    refine ⟨hA_span, ?_⟩
    set A := greedyKLoop B S 1 n 0
    have hScard : n + 1 ≤ S.toFinset.card := by rwa [List.toFinset_card_of_nodup hS_nd]
    by_cases hn0 : n = 0
    · subst hn0; have := commRank_le_n B; omega
    have hw_ge1 : 1 ≤ wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
        (embedMatrixFrac (m := m) A) := by
      by_contra hlt; push Not at hlt
      obtain ⟨I, α, hIcard, hαS, hinc⟩ :=
        lemma20_subset_rank_increment (k := 1) (ℓ_eff := 1) S.toFinset hScard
          (by omega) (by omega) (by omega) hlt
      obtain ⟨sub, hsub_mem, hsub_nd, hsub_tf⟩ := chooseSubsets_complete 1 (List.finRange m) I
        (List.nodup_finRange m) (fun x _ => List.mem_finRange x) hIcard
      have hα_list : ∀ x ∈ sub, α x ∈ S := fun x hx =>
        List.mem_toFinset.mp (hαS x (hsub_tf ▸ List.mem_toFinset.mpr hx))
      have hcand_mem : applyCombo B A (sub.map fun i => (i, α i)) ∈
          (chooseSubsets 1 (List.finRange m)).flatMap fun s =>
            (evalGridTuples s S).map (applyCombo B A) :=
        List.mem_flatMap.mpr ⟨sub, hsub_mem, List.mem_map.mpr
          ⟨sub.map fun i => (i, α i), evalGridTuples_complete S α sub hα_list, rfl⟩⟩
      have hnone := List.find?_eq_none.mp hstop _ hcand_mem
      rw [applyCombo_map_eq_sum B α sub A hsub_nd, hsub_tf] at hnone
      simp only [decide_eq_true_eq, gaussRank_eq_rank] at hnone
      omega
    have hlem19 := (lemma19_symbolic_commRank_bound hA_span).2
    set w := wongIndex (pairSpace (embedMatrixFrac (m := m) A) (symbolicMatrixFrac B))
      (embedMatrixFrac (m := m) A)
    nlinarith

/-- Greedy subset size `ℓ = ⌈q / p - 1⌉ = (q - 1) / p` for accuracy `ε = p / q`
(automatically `0` when `q ≤ p`, i.e., `ε ≥ 1`). -/
def ptasSubsetSize (p q : Nat) : Nat := (q - 1) / p

/-- **Repaired `Algorithm 2` (`greedyPTAS`):**
Executable deterministic `(1 - p/q)`-PTAS over any `[Field F] [DecidableEq F]`:
1. Guards `ε ≥ 1` (`q ≤ p`) by returning `0`.
2. Extracts a linearly independent basis `m' ≤ n²` via `extractBasis` (`O(m n⁴)`).
3. Guards `m' = 0` (`B = {0}`) by returning `0`.
4. Uses `ℓ_eff = min m' ((q - 1) / p)` to guard `m' < ℓ`, and scans `S^{ℓ_eff}` (even if `0 ∉ S`). -/
def greedyPTAS {F : Type*} [Field F] [DecidableEq F] {m n : Nat}
    (B : MatrixSpace F m n) (S : List F) (p q : Nat) : Matrix (Fin n) (Fin n) F :=
  if q ≤ p then 0
  else
    let ex := extractBasis B
    if ex.1 = 0 then 0
    else
      let ℓ_eff := min ex.1 (ptasSubsetSize p q)
      greedyKLoop ex.2 S ℓ_eff n 0

/-- **`Theorem 21` (Correctness with All Boundary Guards & Arbitrary `(n + 1)`-Grid `S`):**
For every `p ≥ 1, q ≥ 1`, any `B : MatrixSpace F m n`, and any duplicate-free `S : List F` with
`n + 1 ≤ S.length` (`0 ∉ S` allowed), `A := greedyPTAS B S p q` satisfies `A ∈ InMatrixSpan B`
and `q * commRank B ≤ q * A.rank + p * commRank B` (i.e., `rank(A) ≥ (1 - p/q) * commRank(B)`). -/
theorem theorem21_ptas_correct {F : Type*} [Field F] [DecidableEq F] {m n p q : Nat}
    (hp : 1 ≤ p) (B : MatrixSpace F m n) (S : List F)
    (hS_nd : S.Nodup) (hS_len : n + 1 ≤ S.length) :
    let A := greedyPTAS B S p q
    InMatrixSpan B A ∧ q * commRank B ≤ q * A.rank + p * commRank B := by
  by_cases hqp : q ≤ p
  · simp only [greedyPTAS, hqp, ↓reduceIte, Matrix.rank_zero, mul_zero, zero_add]
    exact ⟨zero_inMatrixSpan B, Nat.mul_le_mul_right _ hqp⟩
  · simp only [greedyPTAS, hqp, ↓reduceIte]
    obtain ⟨hm'_le, hspan_iff, hcomm_eq, _⟩ := extractBasis_spec B
    set ex := extractBasis B
    by_cases hm'0 : ex.1 = 0
    · simp only [hm'0, ↓reduceIte, Matrix.rank_zero, mul_zero, zero_add]
      have hcomm0 : commRank B = 0 := by
        rw [← hcomm_eq, ← Nat.le_zero, commRank_le_iff]; rintro M ⟨c, rfl⟩
        have hzero : ∑ i : Fin ex.1, c i • ex.2 i = 0 :=
          Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
        rw [hzero, Matrix.rank_zero]
      exact ⟨zero_inMatrixSpan B, by simp [hcomm0]⟩
    · simp only [hm'0, ↓reduceIte]
      let ℓ := ptasSubsetSize p q
      let ℓ_eff := min ex.1 ℓ
      obtain ⟨hA_ex, _, hstop⟩ := greedyKLoop_spec ex.2 S ℓ_eff n 0 (zero_inMatrixSpan ex.2) (by simp)
      set A := greedyKLoop ex.2 S ℓ_eff n 0
      refine ⟨(hspan_iff A).mp hA_ex, ?_⟩
      have hScard : n + 1 ≤ S.toFinset.card := by rwa [List.toFinset_card_of_nodup hS_nd]
      set w := wongIndex (pairSpace (embedMatrixFrac (m := ex.1) A) (symbolicMatrixFrac ex.2))
        (embedMatrixFrac (m := ex.1) A)
      -- Either `w = n` (so `A.rank = commRank B` by Lemma 12), or `ℓ ≤ w`.
      have hcase : A.rank = commRank B ∨ ℓ ≤ w := by
        by_cases hwn : w = n
        · left
          apply le_antisymm (rank_le_commRank ((hspan_iff A).mp hA_ex))
          rw [← hcomm_eq]
          have hsym := commRank_eq_symbolicMatrixFrac_rank S.toFinset hScard ex.2
          rw [hsym]
          have hlem12 := lemma12_maxRank_of_wongIndex_eq_n
            (pairSpace (embedMatrixFrac (m := ex.1) A) (symbolicMatrixFrac ex.2))
            (embedMatrixFrac (m := ex.1) A) hwn (symbolicMatrixFrac ex.2)
            (inMatrixSpan_pairSpace_right _ _)
          rwa [embedMatrixFrac_rank] at hlem12
        · right
          by_contra hw_lt; push Not at hw_lt
          have hk_le_n : min ℓ n ≤ n := min_le_right _ _
          have hw_lt_min : w < min ℓ n := lt_min hw_lt (lt_of_le_of_ne (wongIndex_le_n _ _) hwn)
          have hℓ_ge : min ex.1 (min ℓ n) ≤ ℓ_eff :=
            min_le_min le_rfl (min_le_left _ _)
          have hℓ_le : ℓ_eff ≤ ex.1 := min_le_left _ _
          obtain ⟨I, α, hIcard, hαS, hinc⟩ := lemma20_subset_rank_increment S.toFinset hScard
            hk_le_n hℓ_ge hℓ_le hw_lt_min
          obtain ⟨sub, hsub_mem, hsub_nd, hsub_tf⟩ := chooseSubsets_complete ℓ_eff
            (List.finRange ex.1) I (List.nodup_finRange ex.1) (fun x _ => List.mem_finRange x) hIcard
          have hα_list : ∀ x ∈ sub, α x ∈ S := fun x hx =>
            List.mem_toFinset.mp (hαS x (hsub_tf ▸ List.mem_toFinset.mpr hx))
          have hcand_mem : applyCombo ex.2 A (sub.map fun i => (i, α i)) ∈
              (chooseSubsets ℓ_eff (List.finRange ex.1)).flatMap fun s =>
                (evalGridTuples s S).map (applyCombo ex.2 A) :=
            List.mem_flatMap.mpr ⟨sub, hsub_mem, List.mem_map.mpr
              ⟨sub.map fun i => (i, α i), evalGridTuples_complete S α sub hα_list, rfl⟩⟩
          have hnone := List.find?_eq_none.mp hstop _ hcand_mem
          rw [applyCombo_map_eq_sum ex.2 α sub A hsub_nd, hsub_tf] at hnone
          simp only [decide_eq_true_eq, gaussRank_eq_rank] at hnone
          omega
      rcases hcase with hEq | hℓw
      · rw [hEq]; omega
      · have hq_le : q ≤ (w + 1) * p := by
          have hdiv : q - 1 < ((q - 1) / p + 1) * p := by
            have := Nat.div_add_mod (q - 1) p
            have hmod := Nat.mod_lt (q - 1) hp
            nlinarith
          have hle1 : (q - 1) / p + 1 ≤ w + 1 := Nat.succ_le_succ hℓw
          have hle2 : ((q - 1) / p + 1) * p ≤ (w + 1) * p := Nat.mul_le_mul_right p hle1
          omega
        have hlem19 : w * commRank B ≤ (w + 1) * A.rank := by
          rw [← hcomm_eq]; exact (lemma19_symbolic_commRank_bound hA_ex).2
        -- `(q - p) * (w + 1) ≤ w * q`, then multiply by `commRank B` and cancel `w + 1 ≥ 1`.
        have hstep : (q - p) * (w + 1) * commRank B ≤ q * (w + 1) * A.rank := by
          have hqp_w : (q - p) * (w + 1) ≤ w * q := by
            have h1 : (q - p) * (w + 1) + p * (w + 1) = q * (w + 1) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : p ≤ q)]
            nlinarith
          calc (q - p) * (w + 1) * commRank B
              ≤ (w * q) * commRank B := Nat.mul_le_mul_right _ hqp_w
            _ = q * (w * commRank B) := by ring
            _ ≤ q * ((w + 1) * A.rank) := Nat.mul_le_mul_left q hlem19
            _ = q * (w + 1) * A.rank := by ring
        have hcancel : (q - p) * commRank B ≤ q * A.rank := by
          have hpos : 0 < w + 1 := Nat.succ_pos w
          have hre : (w + 1) * ((q - p) * commRank B) ≤ (w + 1) * (q * A.rank) := by
            linarith [hstep]
          exact Nat.le_of_mul_le_mul_left hre hpos
        have hsub_add : (q - p) * commRank B + p * commRank B = q * commRank B := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : p ≤ q)]
        omega

/-- Arithmetic operation bound for Gaussian basis extraction: `O(m n⁴)`. -/
def gaussExtractOps (m n : Nat) : Nat := m * n ^ 4

/-- Arithmetic operation bound for `Algorithm 1`: `(n + 1) * m * (n + 1) * M(n)`. -/
def alg1Ops (m n : Nat) (rankCost : Nat → Nat) : Nat :=
  (n + 1) * m * (n + 1) * rankCost n

/-- Arithmetic operation bound for the greedy `ℓ`-subset search in `Algorithm 2`. -/
def alg2SearchOps (m' n ℓ : Nat) (rankCost : Nat → Nat) : Nat :=
  (n + 1) * Nat.choose m' ℓ * (n + 1) ^ ℓ * rankCost n

/-- Total arithmetic operation bound for repaired `Algorithm 2` (basis extraction + greedy search). -/
def alg2TotalOps (m m' n ℓ : Nat) (rankCost : Nat → Nat) : Nat :=
  gaussExtractOps m n + alg2SearchOps m' n ℓ rankCost

/-- **`Theorem 21` (Arithmetic Complexity Bounds):**
1. `alg2SearchOps m' n ℓ M ≤ (n + 1) * (m' * (n + 1)) ^ ℓ * M n` (`O((m' n)^{1/ε} n M(n))`).
2. After `extractBasis` (`m' ≤ n²`), with `M(n) = n³`, `alg2SearchOps m' n ℓ (· ^ 3) ≤ (n + 1)^{3ℓ + 4}`
   (yielding the `O(n^{4 + 3/ε})` bound even when the original input had `m > n²`). -/
theorem theorem21_complexity_bounds (m' n ℓ : Nat) (rankCost : Nat → Nat) :
    alg2SearchOps m' n ℓ rankCost ≤ (n + 1) * (m' * (n + 1)) ^ ℓ * rankCost n ∧
    (m' ≤ n * n → alg2SearchOps m' n ℓ (fun k => k ^ 3) ≤ (n + 1) ^ (3 * ℓ + 4)) := by
  have hchoose_le : Nat.choose m' ℓ ≤ m' ^ ℓ := by
    cases m' with
    | zero => cases ℓ <;> simp
    | succ k =>
        classical
        let g : Finset (Fin (k + 1)) → (Fin ℓ → Fin (k + 1)) := fun s =>
          if h : s.card = ℓ then
            fun i => ((Fintype.equivFinOfCardEq (α := s) (by rwa [Fintype.card_coe])).symm i).1
          else fun _ => 0
        have hinj : Set.InjOn g
            (Finset.powersetCard ℓ (Finset.univ : Finset (Fin (k + 1))) : Set _) := by
          intro s hs t ht hst
          have hsc : s.card = ℓ := (Finset.mem_powersetCard.mp hs).2
          have htc : t.card = ℓ := (Finset.mem_powersetCard.mp ht).2
          ext x
          constructor
          · intro hx
            let es := Fintype.equivFinOfCardEq (α := s) (by rwa [Fintype.card_coe] : Fintype.card s = ℓ)
            have hval := congrFun hst (es ⟨x, hx⟩)
            simp only [g, hsc, htc, ↓reduceDIte] at hval
            have h1 : (es.symm (es ⟨x, hx⟩)).1 = x := by simp
            rw [h1] at hval
            rw [hval]
            exact ((Fintype.equivFinOfCardEq (α := t) (by rwa [Fintype.card_coe])).symm (es ⟨x, hx⟩)).2
          · intro hx
            let et := Fintype.equivFinOfCardEq (α := t) (by rwa [Fintype.card_coe] : Fintype.card t = ℓ)
            have hval := congrFun hst (et ⟨x, hx⟩)
            simp only [g, hsc, htc, ↓reduceDIte] at hval
            have h1 : (et.symm (et ⟨x, hx⟩)).1 = x := by simp
            rw [h1] at hval
            rw [← hval]
            exact ((Fintype.equivFinOfCardEq (α := s) (by rwa [Fintype.card_coe])).symm (et ⟨x, hx⟩)).2
        have hle := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
        simpa [Finset.card_powersetCard, Fintype.card_fun, Fintype.card_fin] using hle
  have hbound1 : alg2SearchOps m' n ℓ rankCost ≤ (n + 1) * (m' * (n + 1)) ^ ℓ * rankCost n := by
    unfold alg2SearchOps
    rw [mul_pow, ← mul_assoc (n + 1)]
    refine Nat.mul_le_mul_right _ ?_
    rw [mul_assoc (n + 1), mul_assoc (n + 1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hchoose_le)
  refine ⟨hbound1, fun hm' => ?_⟩
  have h1 := hbound1
  have hm'_le : m' ≤ (n + 1) ^ 2 := by nlinarith
  have hmul : m' * (n + 1) ≤ (n + 1) ^ 3 := by
    calc m' * (n + 1) ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_right _ hm'_le
      _ = (n + 1) ^ 3 := by ring
  have hpow : (m' * (n + 1)) ^ ℓ ≤ (n + 1) ^ (3 * ℓ) := by
    calc (m' * (n + 1)) ^ ℓ ≤ ((n + 1) ^ 3) ^ ℓ := Nat.pow_le_pow_left hmul ℓ
      _ = (n + 1) ^ (3 * ℓ) := by rw [← pow_mul]
  have hn3 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
  calc alg2SearchOps m' n ℓ (fun k => k ^ 3)
      ≤ (n + 1) * (m' * (n + 1)) ^ ℓ * n ^ 3 := by
        unfold alg2SearchOps
        rw [mul_pow, ← mul_assoc (n + 1)]
        refine Nat.mul_le_mul_right _ ?_
        rw [mul_assoc (n + 1), mul_assoc (n + 1)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hchoose_le)
    _ ≤ (n + 1) * (n + 1) ^ (3 * ℓ) * (n + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hn3
    _ = (n + 1) ^ (3 * ℓ + 4) := by
        rw [show 3 * ℓ + 4 = 1 + 3 * ℓ + 3 by omega, pow_add, pow_add, pow_one]

end PNP.BlaserJP17GreedyCommRankPTASCore
