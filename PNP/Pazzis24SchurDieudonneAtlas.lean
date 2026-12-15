/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Pazzis24SchurAndRangeCore
import PNP.Pazzis24AffineDieudonneTheorem
import PNP.Rubei24AffineRankRangeTheorem
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.LQ17RankCritMatSpaceAtlas

/-!
# Schur–Dieudonné Affine & Range-Compatible Matrix Spaces Atlas (de Seguins Pazzis 2025)

This atlas module unifies the `0`-black-box, arbitrary-characteristic formalization of Clément de
Seguins Pazzis, *"A connection between Schur and Dieudonné's theorems on spaces of bounded rank
matrices"*, *Linear Algebra and its Applications* **723** (2025), 55–85,
`https://doi.org/10.1016/j.laa.2025.05.001` (`arXiv:2409.19631`), together with his range-compatible
homomorphism theorem (`arXiv:1307.3574`, Proposition 2.5), across two self-contained core modules with
zero direct `Mathlib` imports in this atlas:

- `PNP.Pazzis24SchurAndRangeCore`:
  - **Schur's Theorem (`Theorem 1.2`)** in both matrix form (`schur_rank_le_one_matrix`) and
    coordinate-free `Hom(U, V)` form (`schur_rank_le_one`) over every field `F`;
  - **Range-compatible linear homomorphisms (`arXiv:1307.3574 Proposition 2.5(a)`)**:
    `rowSpaceCompatible_eq_vecMul`, `rowSpaceCompatible_eq_leftMul`, and
    `rangeCompatible_eq_rightMul` over every field `F`, paired with the `GF(4)` Frobenius
    additivity counterexample (`prop25b_gf4_frobenius_counterexample`);
  - Trace duality (`traceOrth_traceOrth`, `finrank_add_finrank_traceOrth`), exact column-evaluation
    formula (`rank_colEval_add_finrank_sliceAt`), the `Substitution Lemma` (`substitution_lemma`),
    and the `Extraction Lemma` (`extraction_lemma`);
  - Affine-line and punctured-line rank-drop lemmas (`rank_lt_of_affineLine_rank_lt` at
    `|F| ≥ n + 1`, `rank_lt_of_puncturedLine_rank_lt` at `|F| ≥ n + 2`) paired with the sharp
    `ZMod 3` counterexample (`puncturedLine_zmod3_counterexample`) and positive `GF(4)` check
    (`puncturedLine_gf4_valid`).
- `PNP.Pazzis24AffineDieudonneTheorem`:
  - Unconditional affine dimension bound (`affineDieudonne_dim_le`: `dim S ≤ (n - 1) p` over every
    field `F` for `1 ≤ n ≤ p`);
  - Slice and column-evaluation rank trichotomies (`slice_dim_eq_cases`, `colEval_rank_cases`);
  - Algebraically closed classification (`affineDieudonne_classification_isAlgClosed`) and
    large-field Chevalley–Warning-free polynomial descent
    (`affineDieudonne_classification_hasAtLeastCard_succ`);
  - Full arbitrary-field **Affine Rectangular Dieudonné Classification (`Theorem 2.1`)**
    (`affineDieudonne_classification`, including the sporadic `GF(2)` `2 × 2` affine case `(iii)`),
    classical square Dieudonné (`dieudonne_square_classification`, `Theorem 1.1`), linear safety
    (`linearDieudonne_classification`), the concrete sporadic `GF(2)` witness
    (`sporadicWitnessGF2`, `sporadic_witness_gf2`), and the strict gap separation at `p ≥ 3`
    (`strict_bound_p_ge_three_iff`).

## Cross-Domain Anchors

1. **Rubei (2024) Flanders Specialization (`PNP.Rubei24AffineRankRangeTheorem`):**
   `rubei24_flanders_to_pazzis24` compares Rubei's `|K| ≥ n + 1` Flanders upper bound
   (`theorem11_flanders_upper_rank`) with de Seguins Pazzis's field-size-free ceiling
   `S.dim ≤ (n - 1) p` and shows that `|K| ≥ 3` suppresses the sporadic `GF(2)` `2 × 2` affine
   exception at equality.
2. **Ivanyos–Qiao–Subrahmanyam (2018) `1`-Shrunk Subspaces (`PNP.IQSArbitraryCharNonCommRankCore`):**
   `iqs_shrunk_to_pazzis24_compression` upgrades any `1`-shrunk matrix space (`IsCShrunk A V 1`)
   to an unconditional `S.dim ≤ (n - 1) n` affine dimension bound over every field `F` (removing the
   `|F| ≥ n + 1` guard) and forces left/right compression at linear equality (`0 ∈ S`).
3. **Li–Qiao (2017) Rank-Criticality (`PNP.LQ17RankCritMatSpaceAtlas`):**
   `lq17_maximal_singular_rankCritical` proves that every `(n - 1) p`-dimensional linear subspace
   of `M_{n,p}(F)` (`1 ≤ n ≤ p`) whose matrices all have rank `< n` is unconditionally maximal
   singular and rank-critical (`IsRankCritical`) over every field `F`, including `GF(2)`, and
   exhibits a common left or square right annihilator.
-/

set_option autoImplicit false

namespace PNP.Pazzis24SchurDieudonneAtlas

open scoped BigOperators Matrix
open PNP.Rubei24InlineLowerRankCore
open PNP.Rubei24AffineRankRangeTheorem
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.LQ17MatrixSpaceWongCore
open PNP.Pazzis24SchurAndRangeCore
open PNP.Pazzis24AffineDieudonneTheorem

/-! ## Section 1: Cross-Anchor Bridges (`Rubei24`, `IQS18`, `LQ17`) -/

/-- **Cross-Anchor Bridge 1 (`Rubei24` Flanders Specialization to `Pazzis24`):**
For any field `F`, `1 ≤ n ≤ p`, and affine subspace `S ⊆ M_{n,p}(F)` with `RankLe S (n - 1)`:
1. Unconditionally over every field `F`, `S.dim ≤ (n - 1) * p` (extending Rubei's `s = 0`
   Flanders corollary `theorem11_flanders_upper_rank`, which requires `|F| ≥ n + 1`);
2. Whenever `|F| ≥ n + 1`, Rubei's `theorem11_flanders_upper_rank` gives the same ceiling
   `(n - 1) * max n p = (n - 1) * p`;
3. At equality `S.dim = (n - 1) * p`, whenever `|F| ≥ 3` (`HasAtLeastCard F 3`), the sporadic
   `GF(2)` case is impossible, so all matrices in `S` share either a nonzero left annihilator or
   (`n = p`) a nonzero right annihilator. -/
theorem rubei24_flanders_to_pazzis24 {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p} (hle : RankLe S (n - 1)) :
    S.dim ≤ (n - 1) * p ∧
    (HasAtLeastCard F (n + 1) → S.dim ≤ (n - 1) * max n p) ∧
    (HasAtLeastCard F 3 → S.dim = (n - 1) * p →
      (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
      (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
        ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0)) := by
  refine ⟨affineDieudonne_dim_le hn hnp hle, ?_, ?_⟩
  · intro hF
    have hF' : HasAtLeastCard F ((n - 1) + 2) :=
      hasAtLeastCard_mono hF (by omega)
    exact theorem11_flanders_upper_rank (Nat.sub_le n 1) ((Nat.sub_le n 1).trans hnp) hF' hle
  · intro hF3 hdim
    rcases affineDieudonne_classification hn hnp hle hdim with h_i | h_ii | ⟨_, _, hF2, _⟩
    · exact Or.inl h_i
    · exact Or.inr h_ii
    · exfalso
      classical
      obtain ⟨s, hs⟩ := hF3
      have hsub : s ⊆ ({0, 1} : Finset F) := by
        intro c _
        rcases hF2 c with rfl | rfl <;> simp
      have hle2 : s.card ≤ ({0, 1} : Finset F).card := Finset.card_le_card hsub
      have hcard2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      omega

/-- **Cross-Anchor Bridge 2 (`IQS18` `1`-Shrunk Subspaces to `Pazzis24` Compression):**
If a matrix tuple `A : MatrixSpace F k n` (`1 ≤ n`) admits a `1`-shrunk subspace `V ≤ F^n`
(`IsCShrunk A V 1`), then for EVERY affine subspace `S ⊆ InMatrixSpan A` over ANY field `F`
(including `GF(2)` and `GF(3)`, with no field-cardinality assumption):
1. `RankLe S (n - 1)` and `S.dim ≤ (n - 1) * n`;
2. Whenever `S` is linear (`S.mem 0`) and attains the maximum dimension `S.dim = (n - 1) * n`,
   all matrices in `S` compress into a common left-annihilator or right-annihilator hyperplane. -/
theorem iqs_shrunk_to_pazzis24_compression {F : Type*} [Field F] {k n : Nat}
    (hn : 1 ≤ n) {A : MatrixSpace F k n} {V : Submodule F (Fin n → F)}
    (hsh : IsCShrunk A V 1) {S : AffMatSubspace F n n}
    (hsub : ∀ M, S.mem M → InMatrixSpan A M) :
    RankLe S (n - 1) ∧
    S.dim ≤ (n - 1) * n ∧
    (S.mem 0 → S.dim = (n - 1) * n →
      (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin n) F, S.mem M → Mᵀ.mulVec y = 0) ∨
      (∃ x : Fin n → F, x ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin n) F, S.mem M → M.mulVec x = 0)) := by
  have hle : RankLe S (n - 1) := by
    intro M hM
    have h1 := rank_le_of_inMatrixSpan_subspace (hsub M hM) V
    have h2 : Module.finrank F (PNP.DerksenMakamMatrixSemiInvariantsCore.imageSubspace A V) + 1 ≤
        Module.finrank F V := hsh
    omega
  refine ⟨hle, affineDieudonne_dim_le hn le_rfl hle, ?_⟩
  intro h0 hdim
  rcases linearDieudonne_classification hn le_rfl h0 hle hdim with h_i | ⟨_, h_ii⟩
  · exact Or.inl h_i
  · exact Or.inr h_ii

/-- **Cross-Anchor Bridge 3 (`LQ17` Maximal Singular & Rank-Critical Matrix Spaces):**
Every linear subspace `𝒜 : RectMatSpace F n p` (`1 ≤ n ≤ p`) over ANY field `F` (arbitrary
characteristic and cardinality, including `GF(2)`) whose elements all have rank `≤ n - 1` and
which attains `dim 𝒜 = (n - 1) * p` is automatically:
1. Rank-critical (`IsRankCritical 𝒜`), because adjoining any matrix outside `𝒜` forces dimension
   `> (n - 1) * p` and therefore produces a rank-`n` matrix;
2. A linear Dieudonné compression space sharing either a nonzero left annihilator or (`n = p`) a
   nonzero right annihilator. -/
theorem lq17_maximal_singular_rankCritical {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) (𝒜 : RectMatSpace F n p)
    (hsing : ∀ M ∈ 𝒜, M.rank ≤ n - 1) (hdim : Module.finrank F 𝒜 = (n - 1) * p) :
    IsRankCritical 𝒜 ∧
    ((∃ y : Fin n → F, y ≠ 0 ∧ ∀ M ∈ 𝒜, Mᵀ.mulVec y = 0) ∨
     (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧ ∀ M ∈ 𝒜, M.mulVec x = 0)) := by
  refine ⟨?_, ?_⟩
  · rw [isRankCritical_iff_forall_not_mem]
    intro B hB
    have h𝒜_rk : spaceRank 𝒜 ≤ n - 1 := spaceRank_le_iff.mpr hsing
    by_contra hle_rk
    have hℬ_le : RankLe (⟨0, 𝒜 ⊔ Submodule.span F {B}⟩ : AffMatSubspace F n p) (n - 1) := by
      intro M hM
      have hM_mem : M ∈ 𝒜 ⊔ Submodule.span F {B} := by
        simpa [AffMatSubspace.mem] using hM
      exact (rank_le_spaceRank hM_mem).trans (by omega)
    have hℬ_dim := affineDieudonne_dim_le hn hnp hℬ_le
    change Module.finrank F ↥(𝒜 ⊔ Submodule.span F {B}) ≤ (n - 1) * p at hℬ_dim
    have hEq : 𝒜 = 𝒜 ⊔ Submodule.span F {B} :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left
        (Nat.le_antisymm (Submodule.finrank_mono le_sup_left) (by omega))
    apply hB
    rw [hEq]
    exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  · let S : AffMatSubspace F n p := ⟨0, 𝒜⟩
    have hmem : ∀ M, S.mem M ↔ M ∈ 𝒜 := fun M => by simp [AffMatSubspace.mem, S]
    have hle : RankLe S (n - 1) := fun M hM => hsing M ((hmem M).mp hM)
    rcases linearDieudonne_classification hn hnp ((hmem 0).mpr 𝒜.zero_mem) hle hdim with
      ⟨y, hy, hann⟩ | ⟨rfl, x, hx, hann⟩
    · exact Or.inl ⟨y, hy, fun M hM => hann M ((hmem M).mpr hM)⟩
    · exact Or.inr ⟨rfl, x, hx, fun M hM => hann M ((hmem M).mpr hM)⟩

/-! ## Section 2: Unified Paper & Cross-Anchor Certificate (`Pazzis24SchurDieudonnePackage`) -/

universe u

/-- Consolidated certificate bundling Schur's rank-`≤ 1` theorem (matrix and coordinate-free),
range-compatible linear homomorphisms (`arXiv:1307.3574 Prop. 2.5(a)`), trace duality &
`Eq. (1)`, punctured-line rank drop, the arbitrary-field affine rectangular Dieudonné theorem
(`Theorem 2.1`), classical square & linear Dieudonné (`Theorem 1.1`), strict `p ≥ 3` gap
separation, and the three cross-domain bridges (`Rubei24`, `IQS18`, `LQ17`). -/
structure Pazzis24SchurDieudonnePackage (F : Type u) [Field F] : Prop where
  -- Matrix form of Schur's Theorem (`Theorem 1.2`).
  schur_matrix : ∀ {n p : Nat} (S : Submodule F (Matrix (Fin n) (Fin p) F)),
      S ≠ ⊥ → (∀ A ∈ S, A.rank ≤ 1) →
      (∃ (v : Fin p → F) (U₀ : Submodule F (Fin n → F)),
        v ≠ 0 ∧ S = U₀.map (outerLeftLinear v)) ∨
      (∃ (u : Fin n → F) (V₀ : Submodule F (Fin p → F)),
        u ≠ 0 ∧ S = V₀.map (outerRightLinear u))
  -- Coordinate-free `Hom(U, V)` form of Schur's Theorem (`Theorem 1.2`).
  schur_coord_free : ∀ {U V : Type u} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (S : Submodule F (U →ₗ[F] V)), S ≠ ⊥ →
      (∀ T ∈ S, Module.finrank F (LinearMap.range T) ≤ 1) →
      (∃ (f : Module.Dual F U) (V₀ : Submodule F V),
        f ≠ 0 ∧ S = V₀.map (rankOneLeft f)) ∨
      (∃ (y : V) (U₀ : Submodule F (Module.Dual F U)),
        y ≠ 0 ∧ S = U₀.map (rankOneRight y))
  -- Column-range-compatible linear maps (`arXiv:1307.3574 Prop. 2.5(a)`).
  range_compatible : ∀ {m p q : Nat}
      (L : Matrix (Fin m) (Fin p) F →ₗ[F] Matrix (Fin m) (Fin q) F),
      (∀ A : Matrix (Fin m) (Fin p) F,
        LinearMap.range (L A).mulVecLin ≤ LinearMap.range A.mulVecLin) →
      ∃ B : Matrix (Fin p) (Fin q) F, ∀ A : Matrix (Fin m) (Fin p) F, L A = A * B
  -- Trace duality complement and `Eq. (1)` column-evaluation identity.
  trace_and_colEval : ∀ {n p : Nat} (S : Submodule F (Matrix (Fin n) (Fin p) F))
      (y : Fin n → F),
      Module.finrank F S + Module.finrank F (traceOrth S) = n * p ∧
      Module.finrank F (LinearMap.range (colEval S y)) + Module.finrank F (sliceAt S y) = p
  -- Punctured affine-line rank-drop lemma (`|F| ≥ n + 2`).
  punctured_line_drop : ∀ {n p : Nat}, n ≤ p → HasAtLeastCard F (n + 2) →
      ∀ {B A : Matrix (Fin n) (Fin p) F},
      (∀ t : F, t ≠ 0 → (B + t • A).rank < n) → B.rank < n ∧ A.rank < n
  -- Unconditional affine Dieudonné dimension bound `dim S ≤ (n - 1) p`.
  affine_dim_le : ∀ {n p : Nat}, 1 ≤ n → n ≤ p → ∀ {S : AffMatSubspace F n p},
      RankLe S (n - 1) → S.dim ≤ (n - 1) * p
  -- Slice dimension trichotomy `{0, p - 1, p}` at equality `dim S = (n - 1) p`.
  slice_trichotomy : ∀ {n p : Nat}, 1 ≤ n → n ≤ p → ∀ {S : AffMatSubspace F n p},
      RankLe S (n - 1) → S.dim = (n - 1) * p → ∀ {y : Fin n → F}, y ≠ 0 →
      Module.finrank F (sliceAt S.dir y) = 0 ∨
      Module.finrank F (sliceAt S.dir y) = p - 1 ∨
      Module.finrank F (sliceAt S.dir y) = p
  -- Full arbitrary-field Affine Rectangular Dieudonné Classification (`Theorem 2.1`).
  affine_dieudonne : ∀ {n p : Nat}, 1 ≤ n → n ≤ p → ∀ {S : AffMatSubspace F n p},
      RankLe S (n - 1) → S.dim = (n - 1) * p →
      (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
      (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
        ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0) ∨
      (n = 2 ∧ p = 2 ∧ (∀ c : F, c = 0 ∨ c = 1) ∧ ¬ S.mem 0)
  -- Classical square Dieudonné theorem (`Theorem 1.1`) for linear subspaces `M_{n,n}(F)`.
  square_dieudonne : ∀ {n : Nat}, 1 ≤ n → ∀ {D : Submodule F (Matrix (Fin n) (Fin n) F)},
      (∀ M ∈ D, M.rank ≤ n - 1) → Module.finrank F D = (n - 1) * n →
      (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M ∈ D, Mᵀ.mulVec y = 0) ∨
      (∃ x : Fin n → F, x ≠ 0 ∧ ∀ M ∈ D, M.mulVec x = 0)
  -- Cross-anchor `IQS18` `1`-shrunk to `Pazzis24` compression bridge.
  iqs_bridge : ∀ {k n : Nat}, 1 ≤ n → ∀ {A : MatrixSpace F k n} {V : Submodule F (Fin n → F)}
      {S : AffMatSubspace F n n}, IsCShrunk A V 1 → (∀ M, S.mem M → InMatrixSpan A M) →
      RankLe S (n - 1) ∧ S.dim ≤ (n - 1) * n
  -- Cross-anchor `LQ17` maximal singular rank-criticality bridge.
  lq17_bridge : ∀ {n p : Nat}, 1 ≤ n → n ≤ p → ∀ (𝒜 : RectMatSpace F n p),
      (∀ M ∈ 𝒜, M.rank ≤ n - 1) → Module.finrank F 𝒜 = (n - 1) * p → IsRankCritical 𝒜

/-- Every field `F` (arbitrary characteristic and cardinality, including `GF(2)` and `GF(3)`)
satisfies the complete `Pazzis24SchurDieudonnePackage F`. -/
theorem pazzis24_schur_dieudonne_package (F : Type u) [Field F] :
    Pazzis24SchurDieudonnePackage F where
  schur_matrix S hne hrk := schur_rank_le_one_matrix S hne hrk
  schur_coord_free S hne hrk := schur_rank_le_one S hne hrk
  range_compatible L hcomp := rangeCompatible_eq_rightMul L hcomp
  trace_and_colEval S y := ⟨finrank_add_finrank_traceOrth S, rank_colEval_add_finrank_sliceAt S y⟩
  punctured_line_drop hnp hF _ := rank_lt_of_puncturedLine_rank_lt hnp hF
  affine_dim_le hn hnp _ hle := affineDieudonne_dim_le hn hnp hle
  slice_trichotomy hn hnp _ hle hdim _ hy := slice_dim_eq_cases hn hnp hle hdim hy
  affine_dieudonne hn hnp _ hle hdim := affineDieudonne_classification hn hnp hle hdim
  square_dieudonne hn _ hsing hdim := dieudonne_square_classification hn hsing hdim
  iqs_bridge hn _ _ _ hsh hsub :=
    ⟨(iqs_shrunk_to_pazzis24_compression hn hsh hsub).1,
     (iqs_shrunk_to_pazzis24_compression hn hsh hsub).2.1⟩
  lq17_bridge hn hnp 𝒜 hsing hdim :=
    (lq17_maximal_singular_rankCritical hn hnp 𝒜 hsing hdim).1

/-! ## Section 3: Concrete Finite-Field Verification & Sharpness Suite -/

/-- Unified finite-field boundary & sharpness verification suite:
1. **`GF(4)` Frobenius sharpness (`Prop. 2.5(b)`):** additive range-compatible map failing right
   multiplication over `GF(4)`;
2. **`ZMod 3` punctured-line sharpness:** rank-`2` matrices `B, A ∈ M_{2,2}(GF(3))` with
   `rk(B + t A) < 2` on all `t ≠ 0`, showing `|F| ≥ n + 2` is tight;
3. **`GF(4)` positive boundary (`n = 2`):** vanishing on `(GF4)ˣ` forces `B.rank < 2` and
   `A.rank < 2`;
4. **Sporadic `GF(2)` `2 × 2` affine witness (`Theorem 2.1(iii)`):** `S₀` with `dim S₀ = 2`,
   `RankLe S₀ 1`, `0 ∉ S₀`, `I ∈ S₀.dir`, and neither common left nor right annihilators;
5. **Strict gap at `p ≥ 3`:** `1 + (n - 1) + (n - 2)(p - 1) < (n - 1) p` iff `3 ≤ p`. -/
theorem pazzis24_concrete_witness_suite :
    (∃ L : Matrix (Fin 1) (Fin 1) GF4 →+ Matrix (Fin 1) (Fin 1) GF4,
      (∀ A : Matrix (Fin 1) (Fin 1) GF4,
        LinearMap.range (L A).mulVecLin ≤ LinearMap.range A.mulVecLin) ∧
      ¬ ∃ B : Matrix (Fin 1) (Fin 1) GF4,
        ∀ A : Matrix (Fin 1) (Fin 1) GF4, L A = A * B) ∧
    (∃ B A : Matrix (Fin 2) (Fin 2) (ZMod 3),
      (∀ t : ZMod 3, t ≠ 0 → (B + t • A).rank < 2) ∧ B.rank = 2 ∧ A.rank = 2) ∧
    (∀ {p : Nat} (_ : 2 ≤ p) {B A : Matrix (Fin 2) (Fin p) GF4},
      (∀ t : GF4, t ≠ 0 → (B + t • A).rank < 2) → B.rank < 2 ∧ A.rank < 2) ∧
    (RankLe sporadicWitnessGF2 1 ∧
      sporadicWitnessGF2.dim = 2 ∧
      ¬ sporadicWitnessGF2.mem 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ sporadicWitnessGF2.dir ∧
      ¬ (∃ y : Fin 2 → ZMod 2, y ≠ 0 ∧
        ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), sporadicWitnessGF2.mem M → Mᵀ.mulVec y = 0) ∧
      ¬ (∃ x : Fin 2 → ZMod 2, x ≠ 0 ∧
        ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), sporadicWitnessGF2.mem M → M.mulVec x = 0)) ∧
    (∀ {n p : Nat}, 2 ≤ n →
      ((1 + (n - 1) + (n - 2) * (p - 1) < (n - 1) * p) ↔ 3 ≤ p)) :=
  ⟨prop25b_gf4_frobenius_counterexample,
   puncturedLine_zmod3_counterexample,
   fun hp _ _ hpunct => puncturedLine_gf4_valid hp hpunct,
   sporadic_witness_gf2,
   fun hn => strict_bound_p_ge_three_iff hn⟩

end PNP.Pazzis24SchurDieudonneAtlas
