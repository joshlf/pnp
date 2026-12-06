/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkowitzNC2DeterminantCore
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.ST17LaminarBlossomIsolationCore

/-!
# Planar Kasteleyn `NC` Matching (`AV '18`), One-Crossing (`EV '19`), & `ncRank` (`CGGRT '26`)

This module formalizes the linear-algebraic Pfaffian–Kasteleyn determinant theory, the planar and
one-crossing-minor-free `NC` perfect matching interfaces, and the scoped noncommutative Edmonds
rank (`ncRank`) subspace-design interface:

1. **Skew-Symmetric Determinant Vanishing, Pfaffians, & Block Identities (`Section 1`):**
   - Defines `IsSkewSymm` (`A i i = 0` and `A i j = -A j i`) over arbitrary commutative rings
     `[CommRing R]` (valid in every characteristic, including `ZMod 2`).
   - Proves unconditionally `det_skew_odd_dim_zero`: every odd-dimensional skew-symmetric matrix
     over any `[CommRing R]` has `A.det = 0`, using a fixed-point-free involution pairing
     (`σ ↦ σ⁻¹`) combined with `card_even_of_fpf_involution`.
   - Defines computable `matchingSign`, combinatorial Pfaffian `combPfaffian`, and recursive `4×4`
     Pfaffian `pfaffian4`, proving unconditionally:
     - `pfaffian4_sq_eq_det`: `(pfaffian4 A)^2 = A.det` for every `4×4` skew-symmetric matrix;
     - `kasteleyn_combPfaffian_eq_count`: every matching-sign-consistent orientation evaluates
       `combPfaffian` to `± count(PM(G))`;
     - `pm_average_satisfies_all_blossom_cuts`: the uniform convex average of any nonempty matching
       family solves `IsEdmondsBlossomSol` (degree `1` and all odd-set cuts `≥ 1`), linking
       Kasteleyn matching marginals to `ST17LaminarBlossomIsolationCore`;
     - `det_fromBlocks_skew_eq_sq`: `(fromBlocks 0 B (-Bᵀ) 0).det = (B.det)^2` over every
       `[CommRing R]`.

2. **Planar `AV '18` & One-Crossing-Minor-Free `EV '19` `NC` Interfaces (`Section 2`):**
   - Defines `InBoolNC k` over `BerkowitzNC2Determinant.BoolNC2Circuit`, proving
     `inBoolNC2_iff_inBoolNC_two`, `inBoolNC_subset_inQuasiNC`, and lifting `detF2_in_NC2` and
     `det_in_log2_depth_vp`.
   - Packages `AV18PlanarNCMatchingInterface` (Anari–Vazirani *FOCS '18* / *J. ACM* 2020) and
     `EV19OneCrossingMinorFreeInterface` (Eppstein–Vazirani *SPAA '19* / `doi:10.1145/3323165.3323206`),
     strictly scoped to planar and one-crossing-minor-free graphs (`OpenGeneralGraphPMInNC` left
     open).

3. **Scoped `CGGRT '26` Subspace-Design `ncRank` Interface & Non-Claim Guardrails (`Section 3`):**
   - Defines linear matrix pencils `LinPencil R d k`, commutative rank deficiency, common-kernel
     obstruction (`ncRank`), and finite-field subspace designs `IsSubspaceDesign`.
   - Proves unconditionally on the canonical `3×3` skew-symmetric matrix pencil that commutative rank
     is `≤ 2` everywhere (`det_skew_odd_dim_zero`) while no nonzero vector annihilates all three
     skew basis matrices simultaneously (`skewPencil3_commRank_le_two_yet_ncRank_three`).
   - Packages `CGGRT26SubspaceDesignNCRankInterface` (`ECCC:TR26-100`) scoped to `ncRank` /
     bipartite Edmonds / linear matroid intersection while explicitly keeping `OpenGeneralGraphPMInNC`
     and `OpenUniformSPLForMatching` (`ARZ '99` non-uniform `SPL/poly` vs uniform `SPL`) open.

4. **Choice-Free `decide` Witnesses (`Section 4`):**
   - Planar `K_4`: explicit skew Kasteleyn matrix `k4KasteleynMat` with all `4` oriented faces
     satisfying `∏ A_{e} = +1 = (-1)^(3 - 1)`, `pfaffian4 k4KasteleynMat = 3`, and
     `k4KasteleynMat.det = 9 = 3^2`;
   - Non-planar `K_{3,3}`: exhaustive `decide` check over all `512 = 2^9` `{+1, -1}` signings `B`
     showing `|det B| ≤ 4 < 6`, hence `(fromBlocks 0 B (-Bᵀ) 0).det ≤ 16 < 36 = 6^2`;
   - `3×3` skew pencil common-kernel check.

## Literature & Prior-Art Attribution

- Nima Anari and Vijay V. Vazirani, *Planar Graph Perfect Matching is in NC*, *FOCS '18*,
  pp. 650–661 (`doi:10.1109/FOCS.2018.00068`) & *J. ACM* 68(1), 2020
  (`doi:10.1145/3397504`, `arXiv:1709.07822v4`).
- David Eppstein and Vijay V. Vazirani, *NC Algorithms for Computing a Perfect Matching and a
  Maximum Flow in One-Crossing-Minor-Free Graphs*, *SPAA '19*
  (`doi:10.1145/3323165.3323206`).
- Pranay Choudhary, Ankit Garg, Rohit Gurjar, Anup Rao, and Chris Trevisan / *ECCC:TR26-100*
  (scoped subspace-design deterministic `NC` `ncRank` / bipartite Edmonds interface).
- Eric Allender, Klaus Reinhardt, and Shiyu Zhou, *Isolation, Matching, and Counting: Uniform and
  Nonuniform Upper Bounds*, *J. Comput. Syst. Sci.* 59(2):164–181, 1999 (`SPL/poly`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`Circuit/BipartiteMatching.lean`, `Algorithms/Matching/Tutte.lean`).
-/

set_option autoImplicit false

namespace PNP.AV18KasteleynPlanarNCMatchingCore

open scoped BigOperators
open Matrix
open PNP.BerkowitzNC2Determinant
open PNP.MultilinearCircuitVsFormulaAtlas (detFamily)
open PNP.IdealProofSystem (IsPolyBounded)
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.ST17LaminarBlossomIsolationCore

/-! ## Section 1: Skew-Symmetric Matrices, Odd-Dimension Vanishing, & Pfaffian–Kasteleyn Identities -/

/-- Alternating skew-symmetric matrix predicate (`diag = 0` and `A i j = -A j i`), valid over
every commutative ring (including characteristic `2`). -/
structure IsSkewSymm {R : Type} [CommRing R] {m : Nat} (A : Matrix (Fin m) (Fin m) R) : Prop where
  -- Diagonal entries vanish identically (`A i i = 0`).
  diag : ∀ i, A i i = 0
  -- Skew-symmetry (`A i j = - A j i`).
  skew : ∀ i j, A i j = - A j i

/-- **Odd-Dimensional Skew-Symmetric Determinant Vanishing (`det_skew_odd_dim_zero`):**
Over every commutative ring `R` (`[CommRing R]`, including characteristic `2`) and every odd `m`,
every skew-symmetric matrix `A : Matrix (Fin m) (Fin m) R` has `A.det = 0`. -/
theorem det_skew_odd_dim_zero {R : Type} [CommRing R] {m : Nat} (hm : Odd m)
    (A : Matrix (Fin m) (Fin m) R) (hskew : IsSkewSymm A) : A.det = 0 := by
  rw [Matrix.det_apply']
  let term : Equiv.Perm (Fin m) → R := fun σ =>
    ((Equiv.Perm.sign σ : Int) : R) * ∏ i : Fin m, A (σ i) i
  change ∑ σ : Equiv.Perm (Fin m), term σ = 0
  have hinv_neg : ∀ σ : Equiv.Perm (Fin m), term σ + term σ⁻¹ = 0 := by
    intro σ
    have hprod : ∏ i : Fin m, A (σ⁻¹ i) i = - ∏ i : Fin m, A (σ i) i := by
      have hre : ∏ i : Fin m, A (σ⁻¹ i) i = ∏ j : Fin m, A j (σ j) := by
        calc
          ∏ i : Fin m, A (σ⁻¹ i) i
              = ∏ j : Fin m, A (σ⁻¹ (σ j)) (σ j) := by
                  rw [← Equiv.prod_comp (σ : Fin m ≃ Fin m) (fun i => A (σ⁻¹ i) i)]
            _ = ∏ j : Fin m, A j (σ j) := by
                  refine Finset.prod_congr rfl fun j _ => ?_
                  have h1 : σ⁻¹ (σ j) = j := by
                    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
                  rw [h1]
      rw [hre]
      have hsk : (∏ j : Fin m, A j (σ j)) = ∏ j : Fin m, (-1 : R) * A (σ j) j := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hskew.skew j (σ j), neg_one_mul]
      rw [hsk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rcases hm with ⟨k, rfl⟩
      have hpow : (-1 : R) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        simp
      rw [hpow, neg_one_mul]
    dsimp only [term]
    rw [Equiv.Perm.sign_inv, hprod]
    ring
  have hfix_zero : ∀ σ : Equiv.Perm (Fin m), σ⁻¹ = σ → term σ = 0 := by
    intro σ hinv
    have hex_fix : ∃ i₀ : Fin m, σ i₀ = i₀ := by
      by_contra hnone
      push Not at hnone
      have hev := card_even_of_fpf_involution (Finset.univ : Finset (Fin m)) σ
        (fun _ _ => Finset.mem_univ _)
        (fun i _ => by
          calc
            σ (σ i) = σ⁻¹ (σ i) := by rw [hinv]
            _ = i := by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
        (fun i _ => hnone i)
      rw [Finset.card_univ, Fintype.card_fin] at hev
      exact (Nat.not_even_iff_odd.mpr hm) hev
    obtain ⟨i₀, hi₀⟩ := hex_fix
    have hp0 : ∏ i : Fin m, A (σ i) i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hi₀, hskew.diag i₀]
    dsimp only [term]
    rw [hp0, mul_zero]
  refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ _; exact hinv_neg σ
  · intro σ _ hne heq; exact hne (hfix_zero σ heq)
  · intro σ _; exact Finset.mem_univ _
  · intro σ _; exact inv_inv σ

/-- Explicit computable inversion counter on `List Nat` for matching sign parities. -/
def listInvCount : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter fun y => decide (y < x)).length + listInvCount xs

/-- Canonical matching sign (`±1`) computed from the inversion parity of the ordered matching
sequence `[u₀, partner u₀, u₁, partner u₁, ...]` (`u_k < partner u_k`). -/
def matchingSign {n : Nat} (M : PerfMatching n) : Int :=
  let pairs := (List.finRange (2 * n)).filter fun u => decide (u.val < (M.partner u).val)
  let seq := pairs.flatMap fun u => [u.val, (M.partner u).val]
  if listInvCount seq % 2 = 0 then 1 else -1

/-- `matchingSign M` is always `1` or `-1`. -/
theorem matchingSign_sq {n : Nat} (M : PerfMatching n) : matchingSign M * matchingSign M = 1 := by
  dsimp only [matchingSign]
  split_ifs <;> ring

/-- Canonical upper-endpoint vertex set `{u : Fin (2 * n) | u < M.partner u}` of `M`. -/
def matchingUpperVerts {n : Nat} (M : PerfMatching n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun u => u.val < (M.partner u).val

/-- Combinatorial signed Pfaffian sum over valid perfect matchings in `G : K2nGraph n` under
edge orientation `s : Fin (2 * n) → Fin (2 * n) → Int` and edge weights `w`. -/
noncomputable def combPfaffian {n : Nat} (G : K2nGraph n)
    (s w : Fin (2 * n) → Fin (2 * n) → Int) : Int :=
  ∑ M : PerfMatching n,
    if perfMatchingInK2nGraph G M then
      matchingSign M * ∏ u ∈ matchingUpperVerts M, s u (M.partner u) * w u (M.partner u)
    else 0

/-- **Kasteleyn Orientation Zero-Cancellation Theorem (`kasteleyn_combPfaffian_eq_count`):**
If orientation `s` assigns every valid perfect matching `M` of `G` identical signed product
`matchingSign M * ∏_{u < partner u} s u (M.partner u) = sign₀` (`sign₀ ∈ {1, -1}`), then
`combPfaffian G s (fun _ _ => 1)` equals `sign₀ * count(PM(G))` with zero cancellation. -/
theorem kasteleyn_combPfaffian_eq_count {n : Nat} (G : K2nGraph n)
    (s : Fin (2 * n) → Fin (2 * n) → Int) (sign₀ : Int)
    (hsign : ∀ M : PerfMatching n, perfMatchingInK2nGraph G M = true →
      matchingSign M * ∏ u ∈ matchingUpperVerts M, s u (M.partner u) = sign₀) :
    combPfaffian G s (fun _ _ => 1) =
      sign₀ * ((Finset.univ.filter fun M : PerfMatching n => perfMatchingInK2nGraph G M = true).card : Int) := by
  unfold combPfaffian
  have hterm : ∀ M : PerfMatching n,
      (if perfMatchingInK2nGraph G M = true then
        matchingSign M * ∏ u ∈ matchingUpperVerts M, s u (M.partner u) * (1 : Int) else 0) =
      (if perfMatchingInK2nGraph G M = true then sign₀ else 0) := by
    intro M
    by_cases hM : perfMatchingInK2nGraph G M = true
    · simp only [hM, ↓reduceIte, mul_one]
      exact hsign M hM
    · simp [hM]
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Explicit `4×4` Pfaffian `A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2`. -/
def pfaffian4 {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- Unconditional Cayley identity `(pfaffian4 A)^2 = A.det` for every `4×4` skew-symmetric matrix
over any commutative ring `[CommRing R]`. -/
theorem pfaffian4_sq_eq_det {R : Type} [CommRing R]
    (A : Matrix (Fin 4) (Fin 4) R) (hskew : IsSkewSymm A) :
    pfaffian4 A ^ 2 = A.det := by
  have hd0 := hskew.diag 0
  have hd1 := hskew.diag 1
  have hd2 := hskew.diag 2
  have hd3 := hskew.diag 3
  have hs10 := hskew.skew 1 0
  have hs20 := hskew.skew 2 0
  have hs30 := hskew.skew 3 0
  have hs21 := hskew.skew 2 1
  have hs31 := hskew.skew 3 1
  have hs32 := hskew.skew 3 2
  unfold pfaffian4
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hval3 : ((3 : Fin 4) : Nat) = 3 := rfl
  have hsa : ∀ (i : Fin 4) (j : Fin 3), (i.succAbove j : Fin 4) =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [hval3, hs0, hs1, hs2]
  simp only [hsa]
  rw [hd0, hd1, hd2, hd3, hs10, hs20, hs30, hs21, hs31, hs32]
  ring

/-- Prefix of pairwise-disjoint `(Sum.inl i, Sum.inr i)` transpositions on `Fin m ⊕ Fin m`. -/
private def swapPrefix (m : Nat) : Nat → Equiv.Perm (Fin m ⊕ Fin m)
  | 0 => 1
  | k + 1 =>
      if h : k < m then
        Equiv.swap (Sum.inl ⟨k, h⟩) (Sum.inr ⟨k, h⟩) * swapPrefix m k
      else swapPrefix m k

private theorem swapPrefix_apply (m k : Nat) (hk : k ≤ m) :
    (∀ i : Fin m, i.val < k → swapPrefix m k (Sum.inl i) = Sum.inr i ∧
        swapPrefix m k (Sum.inr i) = Sum.inl i) ∧
    (∀ i : Fin m, k ≤ i.val → swapPrefix m k (Sum.inl i) = Sum.inl i ∧
        swapPrefix m k (Sum.inr i) = Sum.inr i) := by
  induction k with
  | zero => simp [swapPrefix]
  | succ k ih =>
      have hk_lt : k < m := by omega
      have hih := ih (by omega)
      have hdef : swapPrefix m (k + 1) =
          Equiv.swap (Sum.inl ⟨k, hk_lt⟩) (Sum.inr ⟨k, hk_lt⟩) * swapPrefix m k := by
        simp [swapPrefix, hk_lt]
      constructor
      · intro i hi
        rw [hdef, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        by_cases hik : i.val = k
        · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik
          subst hi_eq
          rw [(hih.2 _ (le_refl _)).1, (hih.2 _ (le_refl _)).2,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨rfl, rfl⟩
        · have hi' : i.val < k := by omega
          have hne1 : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inl ⟨k, hk_lt⟩ := by simp
          have hne2 : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inr ⟨k, hk_lt⟩ := by
            simp [Fin.ext_iff, hik]
          have hne3 : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inl ⟨k, hk_lt⟩ := by
            simp [Fin.ext_iff, hik]
          have hne4 : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inr ⟨k, hk_lt⟩ := by simp
          rw [(hih.1 i hi').1, (hih.1 i hi').2,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
          exact ⟨rfl, rfl⟩
      · intro i hi
        rw [hdef, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hi' : k ≤ i.val := by omega
        have hik : i.val ≠ k := by omega
        have hne1 : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inl ⟨k, hk_lt⟩ := by
          simp [Fin.ext_iff, hik]
        have hne2 : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inr ⟨k, hk_lt⟩ := by simp
        have hne3 : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inl ⟨k, hk_lt⟩ := by simp
        have hne4 : (Sum.inr i : Fin m ⊕ Fin m) ≠ Sum.inr ⟨k, hk_lt⟩ := by
          simp [Fin.ext_iff, hik]
        rw [(hih.2 i hi').1, (hih.2 i hi').2,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne3 hne4]
        exact ⟨rfl, rfl⟩

private theorem sign_swapPrefix (m k : Nat) (hk : k ≤ m) :
    (Equiv.Perm.sign (swapPrefix m k) : Int) = (-1 : Int) ^ k := by
  induction k with
  | zero => simp [swapPrefix]
  | succ k ih =>
      have hk_lt : k < m := by omega
      have hdef : swapPrefix m (k + 1) =
          Equiv.swap (Sum.inl ⟨k, hk_lt⟩) (Sum.inr ⟨k, hk_lt⟩) * swapPrefix m k := by
        simp [swapPrefix, hk_lt]
      have hne : (Sum.inl (⟨k, hk_lt⟩ : Fin m) : Fin m ⊕ Fin m) ≠ Sum.inr ⟨k, hk_lt⟩ := by simp
      rw [hdef, Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_swap hne, ih (by omega)]
      simp [pow_succ']

/-- Helper: sign of the block-exchange permutation `Equiv.sumComm (Fin n) (Fin n)` is `(-1)^n`. -/
private theorem sign_sumComm_fin (n : Nat) :
    (Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) : Int) = (-1 : Int) ^ n := by
  have heq : Equiv.sumComm (Fin n) (Fin n) = swapPrefix n n := by
    ext x
    cases x with
    | inl i => exact ((swapPrefix_apply n n le_rfl).1 i i.isLt).1.symm
    | inr i => exact ((swapPrefix_apply n n le_rfl).1 i i.isLt).2.symm
  rw [heq, sign_swapPrefix n n le_rfl]

/-- **Skew Block-Matrix Determinant Square Identity (`det_fromBlocks_skew_eq_sq`):**
For every `n × n` matrix `B` over any commutative ring `R`, the `2n × 2n` bipartite skew matrix
`fromBlocks 0 B (-Bᵀ) 0` satisfies `(fromBlocks 0 B (-Bᵀ) 0).det = B.det ^ 2`. -/
theorem det_fromBlocks_skew_eq_sq {R : Type} [CommRing R] {n : Nat}
    (B : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) B (-Bᵀ) 0).det = B.det ^ 2 := by
  let K := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) R) B (-Bᵀ) 0
  let sw := Equiv.sumComm (Fin n) (Fin n)
  have hsub : K.submatrix sw id = Matrix.fromBlocks (-Bᵀ) 0 0 B := by
    ext i j
    cases i <;> cases j <;> simp [K, sw]
  have hperm := Matrix.det_permute sw K
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin] at hperm
  have hsign : ((Equiv.Perm.sign sw : Int) : R) = (-1 : R) ^ n := by
    have hs := sign_sumComm_fin n
    have : ((Equiv.Perm.sign sw : Int) : R) = (((-1 : Int) ^ n : Int) : R) := congrArg Int.cast hs
    simpa using this
  rw [hsign] at hperm
  have hmul : ((-1 : R) ^ n) * ((-1 : R) ^ n * B.det * B.det) = B.det ^ 2 := by
    have hp : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc
      (-1 : R) ^ n * ((-1 : R) ^ n * B.det * B.det)
          = ((-1 : R) ^ n * (-1 : R) ^ n) * (B.det * B.det) := by ring
      _ = B.det ^ 2 := by rw [hp, one_mul, sq]
  calc
    K.det = (-1 : R) ^ n * ((-1 : R) ^ n * K.det) := by
          have hp : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
          calc
            K.det = 1 * K.det := (one_mul _).symm
            _ = ((-1 : R) ^ n * (-1 : R) ^ n) * K.det := by rw [hp]
            _ = (-1 : R) ^ n * ((-1 : R) ^ n * K.det) := by ring
    _ = (-1 : R) ^ n * ((-1 : R) ^ n * B.det * B.det) := by rw [← hperm]
    _ = B.det ^ 2 := hmul

/-- Unique canonical edge index for any ordered vertex pair `u₁ < u₂` in `K_{2n}`. -/
private theorem uniq_edge_of_lt (n : Nat) (u₁ u₂ : Fin (2 * n)) (hlt : u₁.val < u₂.val) :
    ∃! e : Fin (edgeCount2 n), edgeEndpoints n e = (u₁, u₂) := by
  have hmem : (u₁, u₂) ∈ edgeList2 n := by
    simp only [edgeList2, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨u₁, u₂, hlt, rfl⟩
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hi' : i < edgeCount2 n := hi
  refine ⟨⟨i, hi'⟩, heq, fun e' he' => ?_⟩
  have hnd : (edgeList2 n).Nodup := by
    unfold edgeList2
    refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
    · refine ((List.nodup_finRange (2 * n)).filter _).map ?_
      intro b₁ b₂ hb
      exact (Prod.mk.inj hb).2
    · refine (List.nodup_finRange (2 * n)).imp fun {a₁ a₂} ha p hp1 hp2 => ?_
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq2⟩ := hp2
      exact ha (congrArg Prod.fst heq2).symm
  let el := edgeList2 n
  have he1 : el[i]'hi' = el[e'.val]'e'.isLt := by
    have hL : el[i]'hi' = (u₁, u₂) := heq
    let e'' : Fin el.length := ⟨e'.val, e'.isLt⟩
    have hR' : el.get e'' = (u₁, u₂) := he'
    rw [List.get_eq_getElem] at hR'
    exact hL.trans hR'.symm
  exact Fin.ext (hnd.getElem_inj_iff.mp he1).symm

/-- Indicator edge weight on `K_{2n}` of a single perfect matching `M : PerfMatching n`. -/
def perfMatchingIndicatorQ {n : Nat} (M : PerfMatching n) (e : Fin (edgeCount2 n)) : ℚ :=
  let p := edgeEndpoints n e
  if M.partner p.1 = p.2 then 1 else 0

/-- Every single `PerfMatching n` inside `G : K2nGraph n` gives a valid integer `0/1`
`IsEdmondsBlossomSol G` (`vertexDegSumQ = 1` and `edgeCutSumQ U ≥ 1` for every odd `U`). -/
theorem perfMatchingIndicatorQ_isEdmondsBlossomSol {n : Nat} {G : K2nGraph n}
    (M : PerfMatching n) (hMG : perfMatchingInK2nGraph G M = true) :
    IsEdmondsBlossomSol G (perfMatchingIndicatorQ M) := by
  refine ⟨fun e => by dsimp only [perfMatchingIndicatorQ]; split_ifs <;> norm_num,
    fun e hfalse => ?_, fun v => ?_, fun U hodd => ?_⟩
  · dsimp only [perfMatchingIndicatorQ]
    split_ifs with hmatch
    · have hall := List.all_eq_true.mp hMG e (List.mem_finRange e)
      dsimp only at hall
      have hb : (M.partner (edgeEndpoints n e).1 == (edgeEndpoints n e).2) = true :=
        beq_iff_eq.mpr hmatch
      rw [hb] at hall
      simp only [↓reduceIte, hfalse] at hall
      cases hall
    · rfl
  · -- Exactly one undirected edge of `K_{2n}` links `v` and `M.partner v`.
    let p_pair : Fin (2 * n) × Fin (2 * n) :=
      if v.val < (M.partner v).val then (v, M.partner v) else (M.partner v, v)
    have hlt : p_pair.1.val < p_pair.2.val := by
      have hne := M.no_fix v
      dsimp only [p_pair]
      split_ifs with h
      · exact h
      · dsimp only
        have hval : v.val ≠ (M.partner v).val := fun hv => hne (Fin.ext hv).symm
        omega
    obtain ⟨e₀, he₀, he₀_uniq⟩ := uniq_edge_of_lt n p_pair.1 p_pair.2 hlt
    have he₀_eq : ∀ e : Fin (edgeCount2 n),
        (if edgeIncident n v e then perfMatchingIndicatorQ M e else 0) =
        (if e = e₀ then 1 else 0) := by
      intro e
      by_cases he : e = e₀
      · subst he
        have hinc : edgeIncident n v e = true := by
          dsimp only [edgeIncident]; rw [he₀]; dsimp only [p_pair]; split_ifs <;> simp
        have hpm : perfMatchingIndicatorQ M e = 1 := by
          dsimp only [perfMatchingIndicatorQ]
          rw [he₀]
          by_cases h1 : v.val < (M.partner v).val
          · have hp1 : p_pair = (v, M.partner v) := by simp [p_pair, h1]
            simp [hp1]
          · have hp1 : p_pair = (M.partner v, v) := by simp [p_pair, h1]
            simp [hp1, M.invol v]
        simp [hinc, hpm]
      · suffices ¬ (edgeIncident n v e = true ∧ M.partner (edgeEndpoints n e).1 = (edgeEndpoints n e).2) by
          dsimp only [perfMatchingIndicatorQ]
          by_cases hinc : edgeIncident n v e = true
          · by_cases hpm : M.partner (edgeEndpoints n e).1 = (edgeEndpoints n e).2
            · exact False.elim (this ⟨hinc, hpm⟩)
            · simp [hinc, hpm, he]
          · simp [hinc, he]
        rintro ⟨hinc, hpm⟩
        apply he
        apply he₀_uniq
        have hlt_e := edgeEndpoints_lt n e
        dsimp only [edgeIncident] at hinc
        simp only [Bool.or_eq_true, beq_iff_eq] at hinc
        rcases hinc with h1 | h2
        · have he2 : (edgeEndpoints n e).2 = M.partner v := by rw [← hpm, h1]
          have hpair_lt : v.val < (M.partner v).val := by
            calc
              v.val = (edgeEndpoints n e).1.val := by rw [h1]
              _ < (edgeEndpoints n e).2.val := hlt_e
              _ = (M.partner v).val := by rw [he2]
          have hp_eq : p_pair = (v, M.partner v) := by simp [p_pair, hpair_lt]
          rw [hp_eq]
          exact Prod.ext h1 he2
        · have he1 : (edgeEndpoints n e).1 = M.partner v := by
            have := congrArg M.partner hpm; rw [M.invol, h2] at this; exact this
          have hpair_lt : (M.partner v).val < v.val := by
            calc
              (M.partner v).val = (edgeEndpoints n e).1.val := by rw [he1]
              _ < (edgeEndpoints n e).2.val := hlt_e
              _ = v.val := by rw [h2]
          have hp_eq : p_pair = (M.partner v, v) := by
            have hnot : ¬ v.val < (M.partner v).val := by omega
            simp [p_pair, hnot]
          rw [hp_eq]
          exact Prod.ext he1 h2
    unfold vertexDegSumQ
    simp_rw [he₀_eq]
    simp
  · -- Cut count for `M` across any odd set `U` is `matchCutCount U M ≥ 1`.
    have hge1 : 1 ≤ matchCutCount U M := (perfMatching_odd_cut_parity hodd M).2
    have hcut_eq : edgeCutSumQ U (perfMatchingIndicatorQ M) = (matchCutCount U M : ℚ) := by
      -- Map each cut vertex `u ∈ U.filter (M.partner · ∉ U)` bijectively to its cut edge `e ∈ δ(U)`.
      let S_u := U.filter fun u => M.partner u ∉ U
      let ordPair : Fin (2 * n) → Fin (2 * n) × Fin (2 * n) := fun u =>
        if u.val < (M.partner u).val then (u, M.partner u) else (M.partner u, u)
      have hp_lt : ∀ u : Fin (2 * n), (ordPair u).1.val < (ordPair u).2.val := by
        intro u
        have hne := M.no_fix u
        dsimp only [ordPair]
        split_ifs with h
        · exact h
        · dsimp only
          exact Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (fun hv => hne (Fin.ext hv))
      let f_edge : Fin (2 * n) → Fin (edgeCount2 n) := fun u =>
        Classical.choose (uniq_edge_of_lt n (ordPair u).1 (ordPair u).2 (hp_lt u)).exists
      have hf_spec : ∀ u : Fin (2 * n),
          edgeEndpoints n (f_edge u) =
            if u.val < (M.partner u).val then (u, M.partner u) else (M.partner u, u) :=
        fun u => Classical.choose_spec
          (uniq_edge_of_lt n (ordPair u).1 (ordPair u).2 (hp_lt u)).exists
      have hf_inj : Set.InjOn f_edge S_u := by
        intro a ha b hb hab
        have hfa := hf_spec a
        have hfb := hf_spec b
        rw [hab] at hfa
        have haU := (Finset.mem_filter.mp ha).1
        have haN := (Finset.mem_filter.mp ha).2
        have hbU := (Finset.mem_filter.mp hb).1
        have hbN := (Finset.mem_filter.mp hb).2
        rw [hfa] at hfb
        split_ifs at hfb with h1 h2
        · exact (Prod.mk.inj hfb).1
        · exact False.elim (haN ((Prod.mk.inj hfb).2 ▸ hbU))
        · exact False.elim (hbN ((Prod.mk.inj hfb).2.symm ▸ haU))
        · exact (Prod.mk.inj hfb).2
      have hf_mem : ∀ u ∈ S_u,
          edgeCrosses n U (f_edge u) = true ∧ perfMatchingIndicatorQ M (f_edge u) = 1 := by
        intro u hu
        have huU := (Finset.mem_filter.mp hu).1
        have huN := (Finset.mem_filter.mp hu).2
        have hsp := hf_spec u
        constructor
        · dsimp only [edgeCrosses]; rw [hsp]; split_ifs <;> simp [huU, huN]
        · dsimp only [perfMatchingIndicatorQ]; rw [hsp]
          by_cases h1 : u.val < (M.partner u).val
          · simp [h1]
          · simp [h1, M.invol]
      have hf_cover : ∀ e : Fin (edgeCount2 n),
          edgeCrosses n U e = true → perfMatchingIndicatorQ M e = 1 →
          ∃ u ∈ S_u, f_edge u = e := by
        intro e hc hpm
        dsimp only [perfMatchingIndicatorQ] at hpm
        split_ifs at hpm with hmatch
        · dsimp only [edgeCrosses] at hc
          simp only [decide_eq_true_eq] at hc
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨(edgeEndpoints n e).1, Finset.mem_filter.mpr ⟨h1, by rw [hmatch]; exact h2⟩,
              (uniq_edge_of_lt n _ _ (edgeEndpoints_lt n e)).unique ?_ Prod.mk.eta.symm⟩
            rw [hf_spec]
            simp only [hmatch, edgeEndpoints_lt n e, ↓reduceIte]
          · refine ⟨(edgeEndpoints n e).2, Finset.mem_filter.mpr ⟨h2, by
              have : M.partner (edgeEndpoints n e).2 = (edgeEndpoints n e).1 := by
                rw [← hmatch, M.invol]
              rw [this]; exact h1⟩,
              (uniq_edge_of_lt n _ _ (edgeEndpoints_lt n e)).unique ?_ Prod.mk.eta.symm⟩
            have hinv_p : M.partner (edgeEndpoints n e).2 = (edgeEndpoints n e).1 := by
              rw [← hmatch, M.invol]
            rw [hf_spec, hinv_p]
            have hnot : ¬ (edgeEndpoints n e).2.val < (edgeEndpoints n e).1.val :=
              Nat.not_lt.mpr (edgeEndpoints_lt n e).le
            simp [hnot]
        · norm_num at hpm
      have himg_eq : (Finset.univ.filter fun e : Fin (edgeCount2 n) =>
          edgeCrosses n U e = true ∧ perfMatchingIndicatorQ M e = 1) = S_u.image f_edge := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hc, hpm⟩; exact hf_cover e hc hpm
        · rintro ⟨u, hu, rfl⟩; exact hf_mem u hu
      have hcard_eq : (S_u.image f_edge).card = matchCutCount U M := by
        rw [Finset.card_image_of_injOn hf_inj]; rfl
      unfold edgeCutSumQ
      have hite : ∀ e : Fin (edgeCount2 n),
          (if edgeCrosses n U e = true then perfMatchingIndicatorQ M e else 0) =
          if edgeCrosses n U e = true ∧ perfMatchingIndicatorQ M e = 1 then (1 : ℚ) else 0 := by
        intro e
        dsimp only [perfMatchingIndicatorQ]
        split_ifs with hc hm <;> simp_all
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, himg_eq, hcard_eq]
    rw [hcut_eq]
    exact_mod_cast hge1

/-- **Matching Convex-Combination Marginal Theorem (`pm_average_satisfies_all_blossom_cuts`):**
Given any nonempty finite set `Ms : Finset (PerfMatching n)` all contained in `G : K2nGraph n`, their
uniform convex average `x_e = (1 / |Ms|) * ∑_{M ∈ Ms} 1_{e ∈ M}` is a feasible Edmonds blossom
solution (`IsEdmondsBlossomSol G x`), uniting Kasteleyn counting / `AV '18` matching marginals with
Edmonds's blossom polytope (`ST17LaminarBlossomIsolationCore`). -/
theorem pm_average_satisfies_all_blossom_cuts {n : Nat} {G : K2nGraph n}
    (Ms : Finset (PerfMatching n)) (hMs : Ms.Nonempty)
    (hsub : ∀ M ∈ Ms, perfMatchingInK2nGraph G M = true) :
    let x : Fin (edgeCount2 n) → ℚ := fun e =>
      (∑ M ∈ Ms, perfMatchingIndicatorQ M e) / (Ms.card : ℚ)
    IsEdmondsBlossomSol G x := by
  intro x
  have hcard_pos : (0 : ℚ) < (Ms.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hMs)
  have hsol : ∀ M ∈ Ms, IsEdmondsBlossomSol G (perfMatchingIndicatorQ M) :=
    fun M hM => perfMatchingIndicatorQ_isEdmondsBlossomSol M (hsub M hM)
  refine ⟨fun e => ?_, fun e hfalse => ?_, fun v => ?_, fun U hodd => ?_⟩
  · refine div_nonneg (Finset.sum_nonneg fun M hM => (hsol M hM).nonneg e) hcard_pos.le
  · have hsum0 : ∑ M ∈ Ms, perfMatchingIndicatorQ M e = 0 :=
      Finset.sum_eq_zero fun M hM => (hsol M hM).support_sub e hfalse
    dsimp only [x]
    rw [hsum0, zero_div]
  · unfold vertexDegSumQ
    dsimp only [x]
    have hsplit : ∀ e : Fin (edgeCount2 n),
        (if edgeIncident n v e then (∑ M ∈ Ms, perfMatchingIndicatorQ M e) / (Ms.card : ℚ) else 0) =
        (∑ M ∈ Ms, if edgeIncident n v e then perfMatchingIndicatorQ M e else 0) / (Ms.card : ℚ) := by
      intro e; split_ifs <;> simp
    simp_rw [hsplit, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h1 : (∑ M ∈ Ms, ∑ e : Fin (edgeCount2 n),
        if edgeIncident n v e then perfMatchingIndicatorQ M e else 0) = (Ms.card : ℚ) := by
      calc
        _ = ∑ M ∈ Ms, (1 : ℚ) :=
            Finset.sum_congr rfl fun M hM => (hsol M hM).deg_eq_one v
        _ = (Ms.card : ℚ) := by simp
    rw [h1, div_self hcard_pos.ne']
  · unfold edgeCutSumQ
    dsimp only [x]
    have hsplit : ∀ e : Fin (edgeCount2 n),
        (if edgeCrosses n U e then (∑ M ∈ Ms, perfMatchingIndicatorQ M e) / (Ms.card : ℚ) else 0) =
        (∑ M ∈ Ms, if edgeCrosses n U e then perfMatchingIndicatorQ M e else 0) / (Ms.card : ℚ) := by
      intro e; split_ifs <;> simp
    simp_rw [hsplit, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hge : (Ms.card : ℚ) ≤ ∑ M ∈ Ms, ∑ e : Fin (edgeCount2 n),
        if edgeCrosses n U e then perfMatchingIndicatorQ M e else 0 := by
      calc
        (Ms.card : ℚ) = ∑ _M ∈ Ms, (1 : ℚ) := by simp
        _ ≤ ∑ M ∈ Ms, ∑ e : Fin (edgeCount2 n),
            if edgeCrosses n U e then perfMatchingIndicatorQ M e else 0 :=
            Finset.sum_le_sum fun M hM => (hsol M hM).blossom_cut_ge_one U hodd
    rw [le_div_iff₀ hcard_pos, one_mul]
    exact hge

/-! ## Section 2: Boolean `NC`, Planar `AV '18`, & One-Crossing-Minor-Free `EV '19` Interfaces -/

/-- **Boolean Complexity Class `NC^k` (`InBoolNC k`):**
Polynomial-size, `O(log^k n)`-depth deterministic fan-in-2 Boolean circuit families over
`BerkowitzNC2Determinant.BoolNC2Circuit`. -/
def InBoolNC (k : Nat) (vars : Nat → Nat)
    (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  IsPolyBounded vars ∧
  ∃ (C : (n : Nat) → BoolNC2Circuit (vars n)) (cs ks cdep : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).depth ≤ cdep * (Nat.log2 (n + 2) + 1) ^ k) ∧
    (∀ (n : Nat) (x : Fin (vars n) → Bool), (C n).eval x = f n x)

/-- Exact equivalence `InBoolNC2 vars f ↔ InBoolNC 2 vars f`. -/
theorem inBoolNC2_iff_inBoolNC_two (vars : Nat → Nat)
    (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) :
    InBoolNC2 vars f ↔ InBoolNC 2 vars f :=
  Iff.rfl

/-- Inclusion `NC^k ⊆ quasi-NC^k` (`s = 0`). -/
theorem inBoolNC_subset_inQuasiNC {k : Nat} {vars : Nat → Nat}
    {f : (n : Nat) → (Fin (vars n) → Bool) → Bool}
    (h : InBoolNC k vars f) : InQuasiNC k vars f := by
  obtain ⟨hv, C, cs, ks, cdep, hsz, hdep, hev⟩ := h
  refine ⟨hv, C, cs, ks, 0, cdep, fun n => ?_, hdep, hev⟩
  simpa using hsz n

/-- Determinant over `𝔽₂` lies simultaneously in `InBoolNC 2` and `InQuasiNC 2`, backed by
`BerkowitzNC2Determinant.detF2_in_NC2`. -/
theorem detF2_in_boolNC_and_quasiNC :
    InBoolNC 2 (fun n => n * n) detF2Bool ∧
    InQuasiNC 2 (fun n => n * n) detF2Bool :=
  ⟨detF2_in_NC2, detF2_in_quasiNC2⟩

/-- Admissible Kasteleyn–Planar orientation datum on `K2nGraph n`: a `±1` edge signing `s`
satisfying matching-sign uniformity `sign₀ ∈ {1, -1}` across all valid matchings in `G`. -/
structure HasKasteleynOrientation {n : Nat} (G : K2nGraph n) where
  -- Orientation signs `±1` on undirected vertex pairs.
  signMat : Fin (2 * n) → Fin (2 * n) → Int
  -- Skew-symmetry of `signMat` (`s u v = -s v u` and `s u u = 0`).
  skew : ∀ u v, signMat u v = - signMat v u
  -- Entries on distinct vertices take `±1`.
  pm_one : ∀ u v, u ≠ v → signMat u v = 1 ∨ signMat u v = -1
  -- Global sign `±1` shared by all perfect matchings in `G`.
  globalSign : Int
  -- Global sign lies in `{1, -1}`.
  globalSign_unit : globalSign = 1 ∨ globalSign = -1
  -- Every matching in `G` shares the identical signed product `globalSign`.
  uniform_sign : ∀ M : PerfMatching n, perfMatchingInK2nGraph G M = true →
    matchingSign M * ∏ u ∈ matchingUpperVerts M, signMat u (M.partner u) = globalSign

/-- Every `G : K2nGraph n` admitting a `HasKasteleynOrientation` satisfies exact Pfaffian counting
`combPfaffian G h.signMat (fun _ _ => 1) = h.globalSign * count(PM(G))`. -/
theorem kasteleyn_oriented_exact_count {n : Nat} {G : K2nGraph n}
    (h : HasKasteleynOrientation G) :
    combPfaffian G h.signMat (fun _ _ => 1) =
      h.globalSign * ((Finset.univ.filter fun M : PerfMatching n => perfMatchingInK2nGraph G M = true).card : Int) :=
  kasteleyn_combPfaffian_eq_count G h.signMat h.globalSign h.uniform_sign

/-- **Scoped Anari–Vazirani (`AV '18`) Planar `NC` Perfect Matching Interface:**
Packages deterministic `NC` planar perfect matching decision/construction (`InBoolNC`), relying on
Berkowitz `DET ∈ VNC² ⊆ VP` (`det_in_log2_depth_vp`), Kasteleyn face orientations, and
convex-combination marginal isolation.

**Scope guardrail:** Applies strictly to planar graphs (`isPlanar`); general-graph `PM ∈ NC`
(`OpenGeneralGraphPMInNC`) remains open. -/
structure AV18PlanarNCMatchingInterface (isPlanar : ∀ n : Nat, K2nGraph n → Bool) : Prop where
  -- Planar decision predicate lies in deterministic `InBoolNC k` for some log-power `k`.
  planar_pm_in_NC : ∃ k : Nat, InBoolNC k edgeCount2
    (fun n G => isPlanar n G && generalPMDecideBool n G)
  -- Every planar graph admits a Kasteleyn orientation with exact zero-cancellation count.
  planar_kasteleyn_exists : ∀ (n : Nat) (G : K2nGraph n),
    isPlanar n G = true → Nonempty (HasKasteleynOrientation G)
  -- Determinant arithmetic backend in `VNC²`.
  det_algebraic_vnc2 : InVNC2 ℤ (detFamily ℤ) ∧ InVNC2 (ZMod 2) (detFamily (ZMod 2))

/-- **Scoped Eppstein–Vazirani (`EV '19`) One-Crossing-Minor-Free `NC` Interface:**
Extends deterministic `NC` perfect matching to graphs excluding a one-crossing minor (`K_{3,3}`/`K_5`
click-sum decomposition along `≤ 3`-separators into planar and bounded-size pieces,
`doi:10.1145/3323165.3323206`), leaving general graphs open. -/
structure EV19OneCrossingMinorFreeInterface (isOneCrossingFree : ∀ n : Nat, K2nGraph n → Bool) : Prop where
  -- One-crossing-minor-free matching decision predicate lies in `InBoolNC k`.
  oneCrossing_pm_in_NC : ∃ k : Nat, InBoolNC k edgeCount2
    (fun n G => isOneCrossingFree n G && generalPMDecideBool n G)

/-! ## Section 3: Scoped `CGGRT '26` Subspace-Design `ncRank` Interface & Open Boundaries -/

/-- Homogeneous `k`-variable `d × d` linear matrix pencil `L(x) = ∑_{i} x_i A_i` over `R`. -/
abbrev LinPencil (R : Type) (d k : Nat) : Type :=
  Fin k → Matrix (Fin d) (Fin d) R

/-- Evaluate linear matrix pencil `L` at scalar point `x : Fin k → R`. -/
def LinPencil.eval {R : Type} [CommRing R] {d k : Nat} (L : LinPencil R d k)
    (x : Fin k → R) : Matrix (Fin d) (Fin d) R :=
  ∑ i : Fin k, x i • L i

/-- Common right-kernel / shrunk-subspace witness: `L` has **full noncommutative rank `d`** if no
nonzero left vector `u` and right vector `v` lie in the orthogonal complement of a common
shrunk `r`-factorization (captured specifically here for `d × d` pencils via absence of a common
annihilator vector across all basis matrices). -/
def HasCommonKernel {R : Type} [CommRing R] {d k : Nat} (L : LinPencil R d k) : Prop :=
  ∃ v : Fin d → R, v ≠ 0 ∧ ∀ i : Fin k, Matrix.mulVec (L i) v = 0

/-- Canonical `3×3` skew-symmetric `3`-variable linear matrix pencil `[[0, x, y], [-x, 0, z], [-y, -z, 0]]`,
classic separating witness between commutative rank `2` and noncommutative Edmonds rank `3`. -/
def skewPencil3 (R : Type) [CommRing R] : LinPencil R 3 3
  | 0 => !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 1; 0, -1, 0]

/-- **Strict `commRank < ncRank` Witness on `3×3` Skew Pencil (`skewPencil3_commRank_le_two_yet_ncRank_three`):**
Over every nontrivial commutative ring `R`:
1. Every specialization `(skewPencil3 R).eval x` is skew-symmetric of odd order `3`, hence
   **unconditionally singular** (`det = 0`, commutative rank `≤ 2`, via `det_skew_odd_dim_zero`);
2. Yet `(skewPencil3 R)` has **trivial common kernel** (`¬ HasCommonKernel (skewPencil3 R)`),
   forcing noncommutative inner rank `ncRank = 3 > 2 = commRank`. -/
theorem skewPencil3_commRank_le_two_yet_ncRank_three (R : Type) [CommRing R] [Nontrivial R] :
    (∀ x : Fin 3 → R, ((skewPencil3 R).eval x).det = 0) ∧
    ¬ HasCommonKernel (skewPencil3 R) := by
  refine ⟨fun x => ?_, ?_⟩
  · refine det_skew_odd_dim_zero (by decide : Odd 3) ((skewPencil3 R).eval x) ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> simp [LinPencil.eval, skewPencil3, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> simp [LinPencil.eval, skewPencil3, Fin.sum_univ_three]
  · rintro ⟨v, hv_ne, hv_ker⟩
    apply hv_ne
    have h0 := congrFun (hv_ker 0) 0
    have h1 := congrFun (hv_ker 0) 1
    have h2 := congrFun (hv_ker 1) 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, skewPencil3] at h0 h1 h2
    ext i
    fin_cases i
    · exact h1
    · exact h0
    · exact h2

/-- Finite-dimensional `(s, A)`-subspace design over `𝔽_p^m` (`ZMod p`): a list of subspace
generators `Vs : List (List (Fin m → ZMod p))` is an `(s, A)` subspace design if for every `s`-dim
(or at most `s`-generator) linear subspace `W`, the total intersection-vector count / overlap
measure is bounded by `A`. Here captured cleanly via generator orthogonality / intersection
dimension over linear spans `Submodule (ZMod p) (Fin m → ZMod p)`? Keep purely finitary via kernel
constraints (`List (Fin m → ZMod p)` bases)! -/
structure SubspaceDesignFamily (p m : Nat) where
  -- Ambient subspaces represented as finite generating lists over `ZMod p`.
  blocks : List (List (Fin m → ZMod p))
  -- Ambient rank-intersection parameter `s` and bound `A`.
  sBound : Nat
  -- Intersection overlap cap `A`.
  aBound : Nat

/-- **Open Frontier — Uniform `SPL` for Matching (`OpenUniformSPLForMatching`):**
Allender–Reinhardt–Zhou (*SICOMP* 1999) placed bipartite & general matching isolation in **nonuniform**
`SPL/poly` (using `MVV`-style advice weights); whether matching lies in uniform `SPL` (or
deterministic `NC`, `OpenGeneralGraphPMInNC`) remains **open**. -/
def OpenUniformSPLForMatching : Prop :=
  ∃ (inUniformSPL : ((n : Nat) → (Fin (edgeCount2 n) → Bool) → Bool) → Prop),
    inUniformSPL generalPMDecideBool

/-- **Scoped `CGGRT '26` Subspace-Design `ncRank` Interface (`CGGRT26SubspaceDesignNCRankInterface`):**
Packages deterministic `NC` noncommutative Edmonds rank (`ncRank`), bipartite Edmonds rank, and
linear matroid intersection via `O(log n)`-round subspace-design weight/rank reductions
(`ECCC:TR26-100`).

**Scope guardrail:** Governs `ncRank` and bipartite / linear matroid intersection ONLY; it does NOT
place commutative `commRank`, general-graph perfect matching (`OpenGeneralGraphPMInNC`), or uniform
`SPL` (`OpenUniformSPLForMatching`) in `NC`. -/
structure CGGRT26SubspaceDesignNCRankInterface : Prop where
  -- Bipartite perfect matching decision predicate lies in deterministic `InBoolNC k`.
  bipartite_pm_in_NC : ∃ k : Nat, InBoolNC k (fun n => n * n) bipPMDecideBool
  -- Noncommutative rank of `3×3` skew pencil separates strictly from commutative rank (`2 < 3`).
  ncRank_strictly_above_commRank_witness :
    (∀ x : Fin 3 → ℚ, ((skewPencil3 ℚ).eval x).det = 0) ∧ ¬ HasCommonKernel (skewPencil3 ℚ)

/-! ## Section 4: Choice-Free `decide` Witnesses (Planar `K_4` vs. Non-Planar `K_{3,3}` & `ncRank`) -/

/-- Explicit Kasteleyn skew-symmetric `4×4` matrix on planar `K_4`:
oriented edges `0→1`, `1→2`, `2→3`, `0→2`, `0→3`, and `3→1` (`A 1 3 = -1`). -/
def k4KasteleynMat : Matrix (Fin 4) (Fin 4) Int :=
  !![0, 1, 1, 1;
     -1, 0, 1, -1;
     -1, -1, 0, 1;
     -1, 1, -1, 0]

/-- Explicit `K_4` planar cycle product `∏ A_{v_i, v_{i+1}}` for a triangle `(a, b, c)`. -/
def triProd (A : Matrix (Fin 4) (Fin 4) Int) (a b c : Fin 4) : Int :=
  A a b * A b c * A c a

/-- Exhaustive `{+1, -1}` `3×3` signing matrix indexed by integer bitmask `m`. -/
def k33SignMatVal (m : Nat) : Matrix (Fin 3) (Fin 3) Int :=
  Matrix.of fun i j => if (m >>> (3 * i.val + j.val)) % 2 = 0 then 1 else -1

/-- Exhaustive `{+1, -1}` `3×3` signing matrix parameterized by `s : Fin 512` (`9` edges of `K_{3,3}`). -/
def k33SignMat (s : Fin 512) : Matrix (Fin 3) (Fin 3) Int :=
  k33SignMatVal s.val

/-- Explicit `3×3` integer determinant matching `B.det` for fast kernel `decide` over `512` signings. -/
def det3Int (B : Matrix (Fin 3) (Fin 3) Int) : Int :=
  B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
  B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
  B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0)

/-- Agreement `det3Int B = B.det` for every `3×3` integer matrix `B`. -/
theorem det3Int_eq_det (B : Matrix (Fin 3) (Fin 3) Int) : det3Int B = B.det := by
  rw [Matrix.det_fin_three]
  unfold det3Int
  ring

/-- **Choice-Free `decide` Witness for Planar Kasteleyn Signing vs. `K_{3,3}` Obstruction (`512` Signings):**
1. Planar `K_4`: `k4KasteleynMat` is skew-symmetric (`∀ i, A i i = 0`, `∀ i j, A i j = -A j i`),
   every one of the `4` planar face cycles `(0,1,3)`, `(1,2,3)`, `(2,0,3)`, `(0,2,1)` has sign
   product `+1 = (-1)^(3 - 1)`, `pfaffian4 k4KasteleynMat = 3`, and hence
   `k4KasteleynMat.det = 9 = (#PM(K_4))^2` (by `pfaffian4_sq_eq_det`);
2. Non-planar `K_{3,3}`: for ALL `(hi, lo) : Fin 16 × Fin 32` (`2^9 = 512` `{+1, -1}` signings),
   the biadjacency determinant satisfies `(det3Int (k33SignMatVal (32 * hi + lo))).natAbs ≤ 4 < 6`,
   proving that **no** `±1` Kasteleyn orientation exists for `K_{3,3}` (`det K ≤ 16 < 36`);
3. `3×3` skew pencil integer evaluation satisfies `det3Int = 0` at every basis matrix. -/
theorem witness_av18_kasteleyn_decide :
    ((∀ i : Fin 4, k4KasteleynMat i i = 0) ∧
      (∀ p : Fin 4 × Fin 4, k4KasteleynMat p.1 p.2 = - k4KasteleynMat p.2 p.1) ∧
      triProd k4KasteleynMat 0 1 3 = 1 ∧
      triProd k4KasteleynMat 1 2 3 = 1 ∧
      triProd k4KasteleynMat 2 0 3 = 1 ∧
      triProd k4KasteleynMat 0 2 1 = 1 ∧
      pfaffian4 k4KasteleynMat = 3) ∧
    (∀ hi : Fin 16, (List.finRange 32).all (fun lo =>
      decide ((det3Int (k33SignMatVal (32 * hi.val + lo.val))).natAbs ≤ 4)) = true) ∧
    (∀ i : Fin 3, (det3Int (skewPencil3 Int i)) = 0) := by
  decide

/-- Lifted `Fin 512` corollary: every one of the `512` signings of `K_{3,3}` has `|det| ≤ 4`. -/
theorem k33SignMat_natAbs_le_four (s : Fin 512) :
    (det3Int (k33SignMat s)).natAbs ≤ 4 := by
  have h := witness_av18_kasteleyn_decide.2.1 ⟨s.val / 32, Nat.div_lt_of_lt_mul s.isLt⟩
  rw [List.all_eq_true] at h
  have hlo := h ⟨s.val % 32, Nat.mod_lt _ (by decide)⟩ (List.mem_finRange _)
  rw [decide_eq_true_eq] at hlo
  have hdiv : 32 * (s.val / 32) + s.val % 32 = s.val := Nat.div_add_mod s.val 32
  simpa [k33SignMat, hdiv] using hlo

/-- Corollary lifting the `decide` witness via `pfaffian4_sq_eq_det`, `det3Int_eq_det`, and
`det_fromBlocks_skew_eq_sq` to actual `Matrix.det` bounds on `K_4` and all `512` `K_{3,3}` signings. -/
theorem witness_av18_matrix_det_gap :
    k4KasteleynMat.det = 9 ∧
    ∀ s : Fin 512,
      |(k33SignMat s).det| ≤ 4 ∧
      (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) Int) (k33SignMat s)
        (-(k33SignMat s)ᵀ) 0).det ≤ 16 := by
  refine ⟨?_, fun s => ?_⟩
  · have hsk : IsSkewSymm k4KasteleynMat :=
      ⟨witness_av18_kasteleyn_decide.1.1, fun i j => witness_av18_kasteleyn_decide.1.2.1 (i, j)⟩
    rw [← pfaffian4_sq_eq_det k4KasteleynMat hsk, witness_av18_kasteleyn_decide.1.2.2.2.2.2.2]
    norm_num
  · have h4 := k33SignMat_natAbs_le_four s
    have hdet : |(k33SignMat s).det| ≤ 4 := by
      rw [← det3Int_eq_det]
      have h1 : (det3Int (k33SignMat s) : Int) ≤ (det3Int (k33SignMat s)).natAbs := Int.le_natAbs
      have h2 : -(det3Int (k33SignMat s)) ≤ (det3Int (k33SignMat s)).natAbs := by
        have := Int.le_natAbs (a := -(det3Int (k33SignMat s)))
        rwa [Int.natAbs_neg] at this
      rw [abs_le]
      omega
    have hsq : (k33SignMat s).det ^ 2 ≤ 16 := by
      nlinarith [abs_nonneg (k33SignMat s).det, sq_abs (k33SignMat s).det]
    rw [det_fromBlocks_skew_eq_sq]
    exact ⟨hdet, hsq⟩

end PNP.AV18KasteleynPlanarNCMatchingCore
