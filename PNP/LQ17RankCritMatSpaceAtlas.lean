/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LQ17MatrixSpaceWongCore
import PNP.LQ17RankCriticalCharacterization
import PNP.LQ17PrimitiveDecompAndDirectSum

/-!
# Rank-Critical Matrix Spaces Atlas (Li–Qiao 2017)

This atlas module unifies the complete, self-contained formalization of Yinan Li and Youming Qiao,
*"On rank-critical matrix spaces"*, *Differential Geometry and its Applications* **55** (2017),
149–162, `https://doi.org/10.1016/j.difgeo.2017.08.002`, `arXiv:1702.08665v2` (together with
Draisma 2006, `https://doi.org/10.1112/S0024609306018741`, and Ivanyos–Karpinski–Qiao–Santha 2015,
`https://doi.org/10.1016/j.jcss.2015.04.006`), across three clean core modules with zero direct
`Mathlib` imports in this atlas:

- `PNP.LQ17MatrixSpaceWongCore`: rectangular matrix spaces, uniform finite/infinite field-size
  witness `HasCardGe`, rank-non-increasing sets `RNS`, rank-non-increasing spaces `RND`, inline
  second Wong sequences and shrunk-subspace optimality, bridge to `IQSArbitraryCharNonCommRankCore`,
  inline proof of **Lemma 7** (at both the sharp threshold `|F| ≥ rk(A) + 1` and the paper's
  `|F| > min(m, n)`), Atkinson–Stephens's two-dimensional shrunk-subspace lemma, and the sharp
  `GF(2)` diagonal counterexample.
- `PNP.LQ17RankCriticalCharacterization`: **Theorem 1** (`RNS` characterization and `G`-stability),
  **Corollary 2** (Draisma's `RND` sufficient condition at sharp `|F| > rk(𝒜)` and `|F| ≥ 2 min(m, n)`),
  the `so_3(F)` primitive rank-critical witness bridged to `DerksenMakamMatrixSemiInvariantsCore`,
  and primitivity / compression-space duality.
- `PNP.LQ17PrimitiveDecompAndDirectSum`: inline single-vector proof of **Theorem 3** (Atkinson–Lloyd
  1981 decomposition) over every field + `GF(2)` bulk-strip counterexample, modular `rowPadFree`
  proofs of **Theorem 4** (with explicit `IsSingular` guard and `r = s = 0` pure-compression
  boundary), Draisma's compression-space characterization, **Theorem 5** (field-free sufficiency and
  sharp `|F| ≥ rk(𝒜) + 1` necessity with explicit `x₁ = 0`), **repaired Theorem 6** (pre-primitivity
  characterization with field-free necessity and non-degenerate `"primitive"` corollary), and formal
  refutation of the published `"primitive"` claim of Theorem 6 via three explicit counterexamples
  plus sharpness controls.
-/

set_option autoImplicit false

namespace PNP.LQ17RankCritMatSpaceAtlas

open PNP.LQ17MatrixSpaceWongCore
open PNP.LQ17RankCriticalCharacterization
open PNP.LQ17PrimitiveDecompAndDirectSum

/-- **Part I Master Theorem (Wong Sequences, Inline Lemma 7, and Atkinson–Stephens):**
Collects the `GL(m, F) × GL(n, F)`-equivariant Wong-sequence foundations, the bridge to square
IQS Wong sequences, inline **Lemma 7** at both the sharp `|F| ≥ rk(A) + 1` / `|F| ≥ rk(A) + 2`
thresholds and the published `|F| > min(m, n)` bound, Atkinson–Stephens's shrunk-subspace theorem,
and the `3 × 3` `GF(2)` sharpness counterexample. -/
theorem lq17_wong_and_lemma7_atlas :
    (∀ {F : Type} [Field F] {n : ℕ} (A X : Matrix (Fin n) (Fin n) F) (k : ℕ),
      wongDom A X k = PNP.IQSArbitraryCharNonCommRankCore.wongSeq (fun _ : Fin 1 => X) A k) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F),
      (∀ k ≤ A.rank, wongImg A B k ≤ LinearMap.range A.mulVecLin) →
        ∀ (α β : F), (α • A + β • B).rank ≤ A.rank) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F),
      (∀ (α β : F), (α • A + β • B).rank ≤ A.rank) →
      HasCardGe F (A.rank + 1) →
        ∀ k : ℕ, wongImg A B k ≤ LinearMap.range A.mulVecLin) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F),
      HasCardGe F (A.rank + 2) →
      ((∀ (α β : F), (α • A + β • B).rank ≤ A.rank) ↔
        ∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F),
      HasCardGe F (min m n + 1) →
      ((∀ (α β : F), (α • A + β • B).rank ≤ A.rank) ↔
        ∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F),
      HasCardGe F (min m n + 1) →
      ∃ V : Submodule F (Fin n → F),
        spaceRank (Submodule.span F {A, B} : RectMatSpace F m n) + Module.finrank F V =
          n + Module.finrank F (spaceImage (Submodule.span F {A, B} : RectMatSpace F m n) V)) ∧
    (gf2DiagA.rank = 2 ∧
      spaceRank gf2DiagSpace = 2 ∧
      gf2DiagA ∈ regSet gf2DiagSpace ∧
      gf2DiagB ∈ gf2DiagSpace ∧
      gf2DiagB ∉ RND gf2DiagSpace ∧
      gf2DiagB ∉ RNS gf2DiagSpace) :=
  ⟨fun A X k => wongDom_eq_iqs_wongSeq A X k,
   fun A B h => lem7_suff (A := A) (B := B) h,
   fun A B hmax hcard => lem7_nec_sharp (A := A) (B := B) hmax hcard,
   fun A B hcard => lem7_wong_pencil_iff_rank_add_two A B hcard,
   fun A B hcard => lem7_wong_pencil_iff A B hcard,
   fun A B hcard => atkinson_stephens_two_dim_shrunk A B hcard,
   gf2DiagSpace_counterexample⟩

/-- **Part II Master Theorem (Theorem 1, Corollary 2, and the `so_3(F)` Primitive Witness):**
Collects **Theorem 1** (`IsRankCritical 𝒜 ↔ RNS 𝒜 = 𝒜` and `G`-stability preservation),
**Corollary 2** (Draisma's `RND 𝒜 = 𝒜 → IsRankCritical 𝒜` at both the sharp `|F| > rk(𝒜)` bound
and `|F| ≥ 2 min(m, n)`, plus `G`-stability), and the `3 × 3` skew-symmetric witness `skew3Space F`
(singular of rank `2`, primitive, `RND = skew3Space F` over every field, and rank-critical whenever
`|F| ≥ 3`). -/
theorem lq17_theorem1_corollary2_and_skew3_atlas :
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      HasCardGe F (2 * min m n) →
      (𝒜 : Set (Matrix (Fin m) (Fin n) F)) ⊆ RNS 𝒜 ∧
      (IsRankCritical 𝒜 ↔ RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F))) ∧
      (∀ (G : Subgroup (GL (Fin m) F × GL (Fin n) F)),
        (∀ gh ∈ G, spaceAct gh.1 gh.2 𝒜 = 𝒜) →
        ∀ gh ∈ G, matAct gh.1 gh.2 '' RNS 𝒜 = RNS 𝒜)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      HasCardGe F (spaceRank 𝒜 + 1) →
      RND 𝒜 = 𝒜 → IsRankCritical 𝒜) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      HasCardGe F (2 * min m n) →
      𝒜 ≤ RND 𝒜 ∧
      (RND 𝒜 = 𝒜 → IsRankCritical 𝒜) ∧
      (∀ (G : Subgroup (GL (Fin m) F × GL (Fin n) F)),
        (∀ gh ∈ G, spaceAct gh.1 gh.2 𝒜 = 𝒜) →
        ∀ gh ∈ G, spaceAct gh.1 gh.2 (RND 𝒜) = RND 𝒜)) ∧
    (∀ (F : Type) [Field F],
      spaceRank (skew3Space F) = 2 ∧
      IsSingular (skew3Space F) ∧
      IsPrimitive (skew3Space F) ∧
      RND (skew3Space F) = skew3Space F ∧
      (HasCardGe F 3 → IsRankCritical (skew3Space F))) :=
  ⟨fun 𝒜 hcard => lq17_theorem1 𝒜 hcard,
   fun _ hcard hrnd => (isRankCritical_of_rnd_eq_sharp hcard hrnd).2,
   fun 𝒜 hcard => lq17_corollary2_draisma 𝒜 hcard,
   fun F => ⟨spaceRank_skew3Space F, isSingular_skew3Space F, isPrimitive_skew3Space F,
     rnd_skew3Space_eq F, isRankCritical_skew3Space⟩⟩

/-- **Part III Master Theorem (Inline Theorem 3, Theorem 4, Compression Characterization, and
Theorem 5):**
Collects the inline single-vector proof of **Theorem 3** (Atkinson–Lloyd decomposition over every
field) together with its `GF(2)` bulk-strip counterexample, **Theorem 4** (rank-criticality
reduction for singular matrix spaces, including the `r = s = 0` boundary), Draisma's
compression-space rank-criticality characterization, and **Theorem 5** (unconditional `RND`
sufficiency over every field and sharp `|F| ≥ rk(𝒜) + 1` necessity). -/
theorem lq17_theorems3_4_5_atlas :
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      IsSingular 𝒜 → Nonempty (AtkinsonLloydDecomp 𝒜)) ∧
    (spaceRank gf2BulkStripSpace = 3 ∧
      2 ≤ Module.finrank (ZMod 2) (commonRegImg gf2BulkStripSpace) ∧
      spaceRank (gf2BulkStripSpace.map dropFirstTwoRows) = 2 ∧
      Module.finrank (ZMod 2) (commonRegImg gf2BulkStripSpace) +
        spaceRank (gf2BulkStripSpace.map dropFirstTwoRows) ≠ spaceRank gf2BulkStripSpace) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n},
      IsSingular 𝒜 → ∀ d : AtkinsonLloydDecomp 𝒜,
        IsRankCritical 𝒜 ↔
          d.Bc = stdComp F m n d.p d.q ∧
          IsRankCritical d.Psp ∧
          (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥)) ∧
    (∀ {F : Type} [Field F] {m n p q : ℕ} {𝒜 : RectMatSpace F m n},
      IsCompressionSpace 𝒜 p q →
      (IsRankCritical 𝒜 ↔
        ∃ (U : Submodule F (Fin m → F)) (V : Submodule F (Fin n → F)),
          Module.finrank F U = p ∧ Module.finrank F V + q = n ∧ 𝒜 = maxCompSpace U V)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n},
      IsSingular 𝒜 → ∀ d : AtkinsonLloydDecomp 𝒜,
        d.Bc = stdComp F m n d.p d.q → RND d.Psp = d.Psp → d.ℬ = d.Bp ⊔ d.Bc → RND 𝒜 = 𝒜) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n},
      IsSingular 𝒜 → ∀ d : AtkinsonLloydDecomp 𝒜,
        HasCardGe F (spaceRank 𝒜 + 1) →
        (RND 𝒜 = 𝒜 ↔
          d.Bc = stdComp F m n d.p d.q ∧
          RND d.Psp = d.Psp ∧
          (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥))) :=
  ⟨fun 𝒜 hsing => lq17_theorem3_atkinson_lloyd _ rfl 𝒜 hsing,
   gf2_bulk_strip_counterexample,
   fun hsing d => lq17_theorem4_rankCritical_decomp hsing d,
   fun hcomp => isRankCritical_compression_iff hcomp,
   fun hsing d h1 h2 h3 => lq17_theorem5_rnd_decomp_suff hsing d h1 h2 h3,
   fun hsing d hcard =>
     ⟨lq17_theorem5_rnd_decomp_nec_sharp hsing d hcard,
      fun ⟨h1, h2, h3, _⟩ => lq17_theorem5_rnd_decomp_suff hsing d h1 h2 h3⟩⟩

/-- **Part IV Master Theorem (Repaired Theorem 6, Formal Refutation of the Published `"primitive"`
Claim, and Sharpness Controls):**
Collects field-free necessity (`IsRankCritical (𝒜₁ ⊕ 𝒜₂) → IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂`),
**repaired Theorem 6** (`↔ IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂`), the non-degenerate corollary
recovering `"primitive"`, the three explicit counterexamples `{0}_{1×1} ⊕ {0}_{1×1}`,
`{0}_{1×1} ⊕ so_3(F)`, and `[so_3(F) | 0] ⊕ {0}_{1×1}`, the formal refutation of the published
`"primitive"` claim for every field with `|F| ≥ 8`, and the sharpness controls for non-singular
`M(1 × 2, GF(2)) ⊕ {0}_{1×1}` and the `1 ≤ m₁, n₁, m₂, n₂` positivity guard. -/
theorem lq17_theorem6_repaired_and_refutation_atlas :
    (∀ {F : Type} [Field F] {m₁ n₁ m₂ n₂ : ℕ},
      1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
      ∀ (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
        IsRankCritical (directSum 𝒜₁ 𝒜₂) → IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂) ∧
    (∀ {F : Type} [Field F] {m₁ n₁ m₂ n₂ : ℕ},
      1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
      ∀ (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
        HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)) →
        IsRankCritical 𝒜₁ → IsRankCritical 𝒜₂ →
        (IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂)) ∧
    (∀ {F : Type} [Field F] {m₁ n₁ m₂ n₂ : ℕ},
      1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
      ∀ (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
        HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)) →
        IsRankCritical 𝒜₁ → IsRankCritical 𝒜₂ →
        IsNonDegenerate 𝒜₁ → IsNonDegenerate 𝒜₂ →
        (IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrimitive 𝒜₁ ∧ IsPrimitive 𝒜₂)) ∧
    (∀ (F : Type) [Field F],
      IsRankCritical (⊥ : RectMatSpace F 1 1) ∧
      IsRankCritical (directSum (⊥ : RectMatSpace F 1 1) (⊥ : RectMatSpace F 1 1)) ∧
      ¬ IsPrimitive (⊥ : RectMatSpace F 1 1)) ∧
    (∀ {F : Type} [Field F], HasCardGe F 8 →
      ¬ (∀ (m₁ n₁ m₂ n₂ : ℕ) (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
          1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
          HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)) →
          IsRankCritical 𝒜₁ → IsRankCritical 𝒜₂ →
          (IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrimitive 𝒜₁ ∧ IsPrimitive 𝒜₂))) ∧
    (IsRankCritical (⊤ : RectMatSpace (ZMod 2) 1 2) ∧
      ¬ IsPrePrimitive (⊤ : RectMatSpace (ZMod 2) 1 2) ∧
      ¬ IsRankCritical
        (directSum (⊤ : RectMatSpace (ZMod 2) 1 2) (⊥ : RectMatSpace (ZMod 2) 1 1))) ∧
    (∀ (F : Type) [Field F],
      IsRankCritical (directSum (⊤ : RectMatSpace F 1 1) (⊤ : RectMatSpace F 0 0)) ∧
      ¬ IsPrePrimitive (⊤ : RectMatSpace F 1 1)) :=
  ⟨fun hm₁ hn₁ hm₂ hn₂ _ _ hrc => directSum_rankCritical_imp_prePrimitive hm₁ hn₁ hm₂ hn₂ hrc,
   fun hm₁ hn₁ hm₂ hn₂ _ _ hcard hrc₁ hrc₂ =>
     lq17_theorem6_repaired hm₁ hn₁ hm₂ hn₂ hcard hrc₁ hrc₂,
   fun hm₁ hn₁ hm₂ hn₂ _ _ hcard hrc₁ hrc₂ hnd₁ hnd₂ =>
     lq17_theorem6_primitive_of_nonDegenerate hm₁ hn₁ hm₂ hn₂ hcard hrc₁ hrc₂ hnd₁ hnd₂,
   fun F => ceA_zero_directSum_zero F,
   fun hcard => lq17_printed_theorem6_refuted hcard,
   nc24_nonsingular_gf2_directSum,
   fun F => nc25_zero_dim_guard F⟩

/-- **Complete Li–Qiao (2017) Rank-Critical Matrix Spaces Atlas:**
Single top-level entry point bundling Parts I–IV (Wong sequences & inline Lemma 7, Theorem 1 &
Corollary 2 + `so_3(F)`, inline Theorem 3 + Theorems 4–5 + compression spaces, and repaired
Theorem 6 + formal refutation of the published `"primitive"` statement + sharpness controls). -/
theorem lq17_rank_crit_mat_space_atlas :
    (∀ {F : Type} [Field F] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F),
      HasCardGe F (min m n + 1) →
      ((∀ (α β : F), (α • A + β • B).rank ≤ A.rank) ↔
        ∀ k ≤ m, wongImg A B k ≤ LinearMap.range A.mulVecLin)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      HasCardGe F (2 * min m n) →
      (IsRankCritical 𝒜 ↔ RNS 𝒜 = (𝒜 : Set (Matrix (Fin m) (Fin n) F)))) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      HasCardGe F (spaceRank 𝒜 + 1) → RND 𝒜 = 𝒜 → IsRankCritical 𝒜) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n),
      IsSingular 𝒜 → Nonempty (AtkinsonLloydDecomp 𝒜)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n},
      IsSingular 𝒜 → ∀ d : AtkinsonLloydDecomp 𝒜,
        IsRankCritical 𝒜 ↔
          d.Bc = stdComp F m n d.p d.q ∧
          IsRankCritical d.Psp ∧
          (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥)) ∧
    (∀ {F : Type} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n},
      IsSingular 𝒜 → ∀ d : AtkinsonLloydDecomp 𝒜,
        HasCardGe F (spaceRank 𝒜 + 1) →
        (RND 𝒜 = 𝒜 ↔
          d.Bc = stdComp F m n d.p d.q ∧
          RND d.Psp = d.Psp ∧
          (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥))) ∧
    (∀ {F : Type} [Field F] {m₁ n₁ m₂ n₂ : ℕ},
      1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
      ∀ (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
        HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)) →
        IsRankCritical 𝒜₁ → IsRankCritical 𝒜₂ →
        (IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂)) ∧
    (∀ {F : Type} [Field F], HasCardGe F 8 →
      ¬ (∀ (m₁ n₁ m₂ n₂ : ℕ) (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
          1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
          HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)) →
          IsRankCritical 𝒜₁ → IsRankCritical 𝒜₂ →
          (IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrimitive 𝒜₁ ∧ IsPrimitive 𝒜₂))) :=
  ⟨lq17_wong_and_lemma7_atlas.2.2.2.2.1,
   fun 𝒜 hcard => (lq17_theorem1_corollary2_and_skew3_atlas.1 𝒜 hcard).2.1,
   lq17_theorem1_corollary2_and_skew3_atlas.2.1,
   lq17_theorems3_4_5_atlas.1,
   lq17_theorems3_4_5_atlas.2.2.1,
   lq17_theorems3_4_5_atlas.2.2.2.2.2,
   lq17_theorem6_repaired_and_refutation_atlas.2.1,
   lq17_theorem6_repaired_and_refutation_atlas.2.2.2.2.1⟩

end PNP.LQ17RankCritMatSpaceAtlas
