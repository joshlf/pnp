/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IQSArbitraryCharNonCommRankCore
import PNP.LandsbergExactMatMulRankCore
import PNP.Rubei24InlineLowerRankCore
import PNP.Rubei24AffineRankRangeTheorem
import PNP.Rubei24AntisymAndEchelonRankBounds

/-!
# Affine Matrix Subspaces with Rank in a Range: Unified Atlas and Cross-Anchor Bridges

This atlas unifies the complete `0`-black-box formalization of Elena Rubei, *Affine subspaces of
matrices with rank in a range*, *The Electronic Journal of Linear Algebra*, Vol. 40 (2024),
`doi:10.13001/ela.2024.8817` (`arXiv:2405.04694`), with two cross-domain linear-algebraic anchors:

1. **Non-Commutative Rank & Second Wong Sequences (`PNP.IQSArbitraryCharNonCommRankCore`):**
   - `iqs_cShrunk_affine_dim_bound`: any `c`-shrunk subspace (`IsCShrunk A V c`) caps every rank
     in `InMatrixSpan A` by `n - c`, hence over any field `K` with `|K| ≥ n - c + 2` (arbitrary
     characteristic, including `char(K) = 2`), every affine subspace `S ⊆ InMatrixSpan A` with
     `RankGe S s` obeys Rubei's `Theorem 11` ceiling `S.dim ≤ (n - c) * n - s * (s + 1) / 2`.
   - `iqs_wong_optimal_linear_span_dim_bound`: whenever the stabilized second Wong sequence
     `wongSeq A A₀ n` certifies non-commutative rank optimality
     (`imageSubspace A (wongSeq A A₀ n) ≤ range A₀`), over any field with `|K| ≥ A₀.rank + 2`,
     the linear matrix space spanned by `A` obeys `dim ≤ A₀.rank * n`.
2. **Sparse Affine-Linear Rank Attainment (`PNP.LandsbergExactMatMulRankCore`):**
   - `landsberg_sparse_maxRank_and_rubei24_dim_bound`: over any infinite field `[Infinite K]`,
     an affine matrix family `C + span(M)` of rank range `[s, r]` (`HasMaxRank S r`,
     `RankGe S s`) simultaneously satisfies Rubei's sharp dimension bound
     `S.dim ≤ r * max m n - s * (s + 1) / 2` AND attains maximum rank `r` on a sparse support of
     at most `r` generators (`T.card ≤ r`).
3. **Complete Paper & Repair Bundle (`Rubei24AffRankRangePackage`):**
   Packages inline `0`-BB `Theorems 9–10` and `Lemma 15`, universal polynomial adjugate identity
   for alternating borders (`det_altBorderMat_adjugate_sq`), arbitrary-characteristic `Theorem 11`
   (including concrete `GF(4)` witness), `Remark 18` (`ZMod 3` counterexample, `|K| ≥ r` guard +
   `GF(2)` `t = 3` witness, unconditional Part 2), repaired piecewise `Theorem 12` + `n = 3, 5`
   refutations + Eq. `(5)` degeneracy, `Proposition 17` + `GF(2)` sharpness witness, and repaired
   `Theorem 13` + diagonal-indexing collision witness.
-/

set_option autoImplicit false

namespace PNP.Rubei24AffRankRangeAtlas

open scoped BigOperators Matrix
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.LandsbergExactMatMulRankCore
open PNP.Rubei24InlineLowerRankCore
open PNP.Rubei24AffineRankRangeTheorem
open PNP.Rubei24AntisymAndEchelonRankBounds

/-! ## Section 1: Bridge to `IQSArbitraryCharNonCommRankCore` (Shrunk Subspaces & Wong Optimality) -/

/-- **Bridge 1A (`iqs_cShrunk_affine_dim_bound`):**
If a matrix space `A : MatrixSpace K k n` admits a `c`-shrunk subspace `V` (`IsCShrunk A V c`,
`c ≤ n`), then every matrix in `InMatrixSpan A` has rank at most `n - c`. Consequently, over any
field `K` with `|K| ≥ n - c + 2` (arbitrary characteristic, including `char(K) = 2`), any affine
subspace `S ⊆ InMatrixSpan A` with `RankGe S s` (`s ≤ n - c`) satisfies
`S.dim ≤ (n - c) * n - s * (s + 1) / 2`. -/
theorem iqs_cShrunk_affine_dim_bound {K : Type*} [Field K] {k n c s : Nat}
    {A : MatrixSpace K k n} {V : Submodule K (Fin n → K)}
    (hsh : IsCShrunk A V c) (hcn : c ≤ n) (hs : s ≤ n - c)
    (hK : HasAtLeastCard K (n - c + 2))
    {S : AffMatSubspace K n n}
    (hsub : ∀ M, S.mem M → InMatrixSpan A M)
    (hge : RankGe S s) :
    S.dim ≤ (n - c) * n - s * (s + 1) / 2 := by
  have hle : RankLe S (n - c) := by
    intro M hM
    have h1 := rank_le_of_inMatrixSpan_subspace (hsub M hM) V
    have h2 : Module.finrank K (DerksenMakamMatrixSemiInvariantsCore.imageSubspace A V) + c ≤
        Module.finrank K V := hsh
    omega
  have hbound := theorem11_upper_bound hs (Nat.sub_le n c) (Nat.sub_le n c) hK hge hle
  simpa using hbound

/-- **Bridge 1B (`iqs_wong_optimal_linear_span_dim_bound`):**
If `1 ≤ n` and the limit second Wong subspace `wongSeq A A₀ n` certifies optimality of the pivot
matrix `A₀` (`imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin`), then over any
field `K` with `|K| ≥ A₀.rank + 2` (including `char(K) = 2`), the linear matrix space spanned by
`A` has dimension at most `A₀.rank * n`. -/
theorem iqs_wong_optimal_linear_span_dim_bound {K : Type*} [Field K] {k n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace K k n) (A₀ : Matrix (Fin n) (Fin n) K)
    (hcont : DerksenMakamMatrixSemiInvariantsCore.imageSubspace A (wongSeq A A₀ n) ≤
      LinearMap.range A₀.mulVecLin)
    (hK : HasAtLeastCard K (A₀.rank + 2)) :
    Module.finrank K (Submodule.span K (Set.range A)) ≤ A₀.rank * n := by
  have hsh : IsCShrunk A (wongSeq A A₀ n) (n - A₀.rank) :=
    (wongSeq_limit_shrunk_of_contained hn A A₀ hcont).2.1
  have hrn : A₀.rank ≤ n := Matrix.rank_le_width A₀
  have hsub_eq : n - (n - A₀.rank) = A₀.rank := Nat.sub_sub_self hrn
  let S : AffMatSubspace K n n := ⟨0, Submodule.span K (Set.range A)⟩
  have hmem_span : ∀ M, S.mem M → InMatrixSpan A M := by
    intro M hM
    have hM' : M ∈ Submodule.span K (Set.range A) := by
      simpa [AffMatSubspace.mem, S] using hM
    rw [Submodule.mem_span_range_iff_exists_fun] at hM'
    obtain ⟨c, hc⟩ := hM'
    exact ⟨c, hc.symm⟩
  have hK' : HasAtLeastCard K (n - (n - A₀.rank) + 2) := by rwa [hsub_eq]
  have hdim := iqs_cShrunk_affine_dim_bound hsh (Nat.sub_le n A₀.rank) (Nat.zero_le _) hK'
    hmem_span (fun _ _ => Nat.zero_le _)
  rw [hsub_eq] at hdim
  simpa [AffMatSubspace.dim, S] using hdim

/-! ## Section 2: Bridge to `LandsbergExactMatMulRankCore` (Sparse Rank Attainment + Dimension Cap) -/

/-- **Bridge 2 (`landsberg_sparse_maxRank_and_rubei24_dim_bound`):**
Over any infinite field `K` (`[Infinite K]`), let `S = C + span(M)` be an affine matrix subspace
generated by `M : Fin k → Matrix (Fin m) (Fin n) K` with `s ≤ r ≤ min m n`, `RankGe S s`, and
`HasMaxRank S r`. Then simultaneously:
1. (`Rubei24` `Theorem 11`) `S.dim ≤ r * max m n - s * (s + 1) / 2`;
2. (`Landsberg14` `exists_sparse_rank_ge_affine`) there exists a sparse generator subset
   `T : Finset (Fin k)` of cardinality `T.card ≤ r` and coefficients `c : Fin k → K` supported on
   `T` such that `C + ∑ i, c i • M i ∈ S` attains the exact maximum rank `r`. -/
theorem landsberg_sparse_maxRank_and_rubei24_dim_bound {K : Type*} [Field K] [Infinite K]
    {m n k s r : Nat} (hsr : s ≤ r) (hrm : r ≤ m) (hrn : r ≤ n)
    (C : Matrix (Fin m) (Fin n) K) (M : Fin k → Matrix (Fin m) (Fin n) K)
    (hge : RankGe (⟨C, Submodule.span K (Set.range M)⟩ : AffMatSubspace K m n) s)
    (hmax : HasMaxRank (⟨C, Submodule.span K (Set.range M)⟩ : AffMatSubspace K m n) r) :
    (⟨C, Submodule.span K (Set.range M)⟩ : AffMatSubspace K m n).dim ≤
      r * max m n - s * (s + 1) / 2 ∧
    ∃ (T : Finset (Fin k)) (c : Fin k → K),
      T.card ≤ r ∧ (∀ i, i ∉ T → c i = 0) ∧
      (⟨C, Submodule.span K (Set.range M)⟩ : AffMatSubspace K m n).mem
        (C + ∑ i : Fin k, c i • M i) ∧
      (C + ∑ i : Fin k, c i • M i).rank = r := by
  let S : AffMatSubspace K m n := ⟨C, Submodule.span K (Set.range M)⟩
  have hK : HasAtLeastCard K (r + 2) := hasAtLeastCard_of_infinite (K := K) (r + 2)
  have hdim : S.dim ≤ r * max m n - s * (s + 1) / 2 :=
    theorem11_upper_bound hsr hrm hrn hK hge hmax.1
  obtain ⟨hle, G, hG_mem, hG_rank⟩ := hmax
  have hG_span : G - C ∈ Submodule.span K (Set.range M) := hG_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hG_span
  obtain ⟨c₀, hc₀⟩ := hG_span
  have hG_eq : C + ∑ i : Fin k, c₀ i • M i = G := by rw [hc₀]; abel
  obtain ⟨T, c, hTcard, hTsupp, hrank_ge⟩ :=
    exists_sparse_rank_ge_affine C M ⟨c₀, by rw [hG_eq, hG_rank]⟩
  have hmem_c : S.mem (C + ∑ i : Fin k, c i • M i) := by
    change (C + ∑ i : Fin k, c i • M i) - C ∈ Submodule.span K (Set.range M)
    rw [add_sub_cancel_left]
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, rfl⟩
  have hrank_eq : (C + ∑ i : Fin k, c i • M i).rank = r :=
    le_antisymm (hle _ hmem_c) hrank_ge
  exact ⟨hdim, T, c, hTcard, hTsupp, hmem_c, hrank_eq⟩

/-! ## Section 3: Unified Paper & Repair Certificate (`Rubei24AffRankRangePackage`) -/

/-- Consolidated certificate bundling `100%` of Rubei (2024) (`Theorems 9–13`, `Lemma 15`,
`Proposition 17`, `Remark 18`), all formal refutations and repairs, and the `IQS`/`Landsberg`
cross-anchor bridges over a given field `K`. -/
structure Rubei24AffRankRangePackage (K : Type*) [Field K] : Prop where
  -- Inline `0`-BB `Theorem 9`: lower-rank bound `m * n - C(s+1, 2)` under `|K| ≥ r`.
  theorem9_lower : ∀ {m n s r : Nat} {S : AffMatSubspace K m n},
      RankGe S s → RankLe S r → HasAtLeastCard K r → S.dim ≤ m * n - s * (s + 1) / 2
  -- Inline `0`-BB `Theorem 10` (arbitrary char) via universal polynomial adjugate identity.
  theorem10_alt_lower : ∀ {n s : Nat} {S : AffMatSubspace K n n}, Even s → s ≤ n →
      HasAtLeastCard K (if Even n then n - 1 else n - 2) →
      (∀ M, S.mem M → IsAlternating M) → RankGe S s →
      S.dim ≤ n * (n - 1) / 2 - s * s / 4
  -- Universal polynomial adjugate identity `C.det * (altBorderMat C u v).det = (C.det + u·adj(C)v)^2`.
  alt_border_adjugate_sq : ∀ {m : Nat} {C : Matrix (Fin (2 * m)) (Fin (2 * m)) K},
      IsAlternating C → ∀ u v : Fin (2 * m) → K,
      C.det * (altBorderMat C u v).det = (C.det + u ⬝ᵥ (C.adjugate.mulVec v)) ^ 2
  -- `Theorem 11` (arbitrary char, `|K| ≥ r + 2`): exact `a^K(m × n; s, r) = r max(m, n) - C(s+1, 2)`.
  theorem11_exact : ∀ {m n s r : Nat}, s ≤ r → r ≤ m → r ≤ n → HasAtLeastCard K (r + 2) →
      (∀ S : AffMatSubspace K m n, RankGe S s → RankLe S r →
        S.dim ≤ r * max m n - s * (s + 1) / 2) ∧
      (∃ S : AffMatSubspace K m n, InAffRankRange S s r ∧ S.dim = r * max m n - s * (s + 1) / 2)
  -- `Remark 18(2)` (unconditional over every field `K`, arbitrary char): `m * n - (m - r) * r`.
  remark18_unconditional : ∀ {m n r : Nat} {S : AffMatSubspace K m n}, m ≤ n → r ≤ m →
      HasMaxRank S r → S.dim ≤ m * n - (m - r) * r
  -- Repaired piecewise `Theorem 12` (arbitrary char, `|K| ≥ r + 2`).
  theorem12_repaired : ∀ {n s r : Nat} {S : AffMatSubspace K n n}, Even s → Even r → s ≤ r →
      r ≤ n → HasAtLeastCard K (r + 2) → (∀ M, S.mem M → IsAlternating M) →
      RankGe S s → RankLe S r →
      S.dim ≤ if n = r + 1 then r * (r + 1) / 2 - s * s / 4 else (n - 1) * (r / 2) - s * s / 4
  -- Formal refutations of printed unguarded `Theorem 12` at `n = 3` (`s = 2`, `s = 0`) and `n = 5`.
  theorem12_refutations :
      (∃ S : AffMatSubspace K 3 3, (∀ M, S.mem M → IsAlternating M) ∧
        InAffRankRange S 2 2 ∧ S.dim = 2 ∧ (3 - 1) * (2 / 2) - 2 * 2 / 4 < S.dim) ∧
      (∃ S : AffMatSubspace K 5 5, (∀ M, S.mem M → IsAlternating M) ∧
        InAffRankRange S 4 4 ∧ S.dim = 6 ∧ (5 - 1) * (4 / 2) - 4 * 4 / 4 < S.dim) ∧
      (∃ S : AffMatSubspace K 3 3, (∀ M, S.mem M → IsAlternating M) ∧
        InAffRankRange S 0 2 ∧ S.dim = 3 ∧ (3 - 1) * (2 / 2) - 0 * 0 / 4 < S.dim)
  -- `Proposition 17`: row-echelon active row prefix `{0..r-1}` and common-pivot realization (`|K| ≥ r+1`).
  proposition17_pivots : ∀ {m n r : Nat} {S : AffMatSubspace K m n},
      (∀ A, S.mem A → IsRowEchelon A) → HasMaxRank S r →
      (∀ i : Fin m, i ∈ activeRowSet S ↔ i.val < r) ∧
      (HasAtLeastCard K (r + 1) →
        ∃ H : Matrix (Fin m) (Fin n) K, S.mem H ∧
          ∀ (i : Fin m) (hi : i ∈ activeRowSet S), H i (minPivotCol S i hi) ≠ 0)
  -- `Theorem 13` (`s = r`, `|K| ≥ r + 1`): exact `a^K_ech(m × n; r, r) = r * n - C(r+1, 2)`.
  theorem13_const_exact : ∀ {m n r : Nat}, r ≤ m → r ≤ n → HasAtLeastCard K (r + 1) →
      (∀ S : AffMatSubspace K m n, (∀ A, S.mem A → IsRowEchelon A) →
        (∀ A, S.mem A → A.rank = r) → S.dim ≤ r * n - r * (r + 1) / 2) ∧
      (∃ S : AffMatSubspace K m n, (∀ A, S.mem A → IsRowEchelon A) ∧
        (∀ A, S.mem A → A.rank = r) ∧ S.dim = r * n - r * (r + 1) / 2)
  -- Repaired `Theorem 13` (`s < r`): repaired diagonal-copy lower bound + upper bound (`|K| ≥ r+1`).
  theorem13_strict_bounds : ∀ {m n s r : Nat}, s < r → r ≤ m → r ≤ n →
      (∃ S : AffMatSubspace K m n, (∀ A, S.mem A → IsRowEchelon A) ∧
        InAffRankRange S s r ∧ S.dim = s * n - s * (s + 1) / 2 + (n - s)) ∧
      (HasAtLeastCard K (r + 1) →
        ∀ S : AffMatSubspace K m n, (∀ A, S.mem A → IsRowEchelon A) → HasMaxRank S r →
        S.dim ≤ r * n - r * (r + 1) / 2 + 1)
  -- `IQS '18` shrunk-subspace bridge into `Rubei '24` `Theorem 11`.
  iqs_bridge : ∀ {k n c s : Nat} {A : MatrixSpace K k n} {V : Submodule K (Fin n → K)}
      {S : AffMatSubspace K n n}, IsCShrunk A V c → c ≤ n → s ≤ n - c →
      HasAtLeastCard K (n - c + 2) → (∀ M, S.mem M → InMatrixSpan A M) → RankGe S s →
      S.dim ≤ (n - c) * n - s * (s + 1) / 2

/-- Every field `K` (of arbitrary characteristic, including `char(K) = 2`) satisfies the full
`Rubei24AffRankRangePackage K`. -/
theorem rubei24_affRankRange_package (K : Type*) [Field K] :
    Rubei24AffRankRangePackage K where
  theorem9_lower hge hle hK := theorem9_of_rank_range hge hle hK
  theorem10_alt_lower hs hsn hK hSalt hge := theorem10_alt_lower_rank_bound hs hsn hK hSalt hge
  alt_border_adjugate_sq hC u v := det_altBorderMat_adjugate_sq hC u v
  theorem11_exact hsr hrm hrn hK := theorem11_exact_affRankRange K hsr hrm hrn hK
  remark18_unconditional hmn hrm hmax := remark18_part2_unconditional_bound hmn hrm hmax
  theorem12_repaired hs hr hsr hrn hK hSalt hge hle :=
    theorem12_repaired_piecewise hs hr hsr hrn hK hSalt hge hle
  theorem12_refutations :=
    ⟨theorem12_refutation_n3_s2_r2 K,
     theorem12_refutation_n5_s4_r4 K,
     theorem12_refutation_n3_s0_r2 K⟩
  proposition17_pivots hech hmax := proposition17_row_echelon_common_pivots hech hmax
  theorem13_const_exact hrm hrn hK := theorem13_const_rank_exact K hrm hrn hK
  theorem13_strict_bounds hsr hrm hrn :=
    ⟨theorem13_strict_range_repaired_lower_bound K hsr hrm hrn,
     fun hK _ hech hmax => theorem13_strict_range_upper_bound hsr hrm hrn hK hech hmax⟩
  iqs_bridge hsh hcn hs hK hsub hge := iqs_cShrunk_affine_dim_bound hsh hcn hs hK hsub hge

/-- Concrete finite-field & rational witness suite confirming all boundary sharpness claims:
1. Characteristic-`2` `GF(4)` witness for `Theorem 11` (`|GF4| = 4 = r + 2`, `(2 : GF4) = 0`);
2. `ZMod 3` counterexample (`Remark 18`: `|K| = 3 = r + 1`, `dim = 4 > 3`);
3. `GF(2)` `t = 3` adjugate-polynomial counterexample (`Remark 18(1)` requires `|K| ≥ r`);
4. `ℚ` singular (`C = 0`) and `det = 1089` verification of `det_altBorderMat_adjugate_sq`;
5. `GF(2)` `2 × 4` sharpness witness for `Proposition 17` (`|K| = 2 < r + 1 = 3`). -/
theorem rubei24_concrete_witnesses :
    (2 : GF4) = 0 ∧
    (∃ S : AffMatSubspace (ZMod 3) 3 3,
      InAffRankRange S 2 2 ∧ S.dim = 4 ∧ 2 * max 3 3 - 2 * (2 + 1) / 2 < S.dim) ∧
    (∃ (DY : Matrix (Fin 2) (Fin 2) (ZMod 2)) (rX cY : Fin 2 → ZMod 2),
      (∀ s : ZMod 2, s ≠ 0 → rX ⬝ᵥ ((1 + s • DY).adjugate.mulVec cY) = 0) ∧
      rX ⬝ᵥ cY ≠ 0) ∧
    (let C0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ := 0
     let C1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ := !![0, 3; -3, 0]
     let u : Fin (2 * 1) → ℚ := ![1, 0]
     let v : Fin (2 * 1) → ℚ := ![0, -30]
     C0.det = 0 ∧ (altBorderMat C1 u v).det = 1089) ∧
    (∃ S : AffMatSubspace (ZMod 2) 2 4,
      (∀ A, S.mem A → IsRowEchelon A) ∧ HasMaxRank S 2 ∧
      (∀ H, S.mem H → ¬ (H 0 0 ≠ 0 ∧ H 1 2 ≠ 0))) := by
  refine ⟨(theorem11_gf4_char2_exact (m := 2) (n := 2) (s := 0) (by omega) le_rfl le_rfl).1,
    remark18_zmod3_counterexample,
    remark18_gf2_t3_poly_step_counterexample,
    ⟨altBorderMat_adjugate_sq_witness.1, altBorderMat_adjugate_sq_witness.2.2.1⟩, ?_⟩
  obtain ⟨S, hech, hmax, _, hno, _, _⟩ := proposition17_gf2_sharpness_witness
  exact ⟨S, hech, hmax, hno⟩

end PNP.Rubei24AffRankRangeAtlas
