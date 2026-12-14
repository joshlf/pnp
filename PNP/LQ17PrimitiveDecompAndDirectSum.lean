/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LQ17RankCriticalCharacterization

/-!
# Atkinson–Lloyd Decomposition, Theorems 3–5, and Repaired Theorem 6 (LQ17)

This module completes the formalization of Yinan Li and Youming Qiao, *"On rank-critical matrix
spaces"*, *Differential Geometry and its Applications* **55** (2017),
`https://doi.org/10.1016/j.difgeo.2017.08.002`, `arXiv:1702.08665v2`, building on the primitivity
and compression-space foundations in `PNP.LQ17RankCriticalCharacterization`:

1. **Inline Proof of Theorem 3 (Atkinson–Lloyd Decomposition) & `GF(2)` Bulk-Strip Counterexample
   (`Section 1`):**
   - Proves **Theorem 3** (Atkinson–Lloyd 1981, Theorem 1) inline over every field `F` for every
     singular matrix space `𝒜` by strong induction on `m + n`, stripping **one** vector at a time
     from `commonRegImg 𝒜` or `(spanRegKer 𝒜)ᗮ` and trimming common zero rows/columns only after
     pre-primitivity is reached.
   - Formalizes the `4 × 4` `ZMod 2` counterexample `gf2BulkStripSpace` demonstrating that stripping
     all `dim(commonRegImg 𝒜)` rows simultaneously fails over `GF(2)` (`2 + 2 = 4 ≠ 3`), showing
     why single-vector stripping is mathematically required over small fields.
2. **Modular `rowPadFree` Extension, Theorem 4, Compression Characterization, and Theorem 5
   (`Section 2`):**
   - Proves **Theorem 4** over every field `F` for singular matrix spaces, handling the
     pure-compression boundary `r = s = 0` cleanly via a unified `rowPadFree` extension lemma and
     transpose duality, and derives the rank-criticality characterization of compression spaces
     (Section 1.2 / Draisma Example 10).
   - Proves **Theorem 5** with its exact field-size separation: sufficiency holds over **every**
     field `F`, while necessity holds under the sharp bound `HasCardGe F (spaceRank 𝒜 + 1)` (and
     under the paper's `HasCardGe F (2 * min m n)`), explicitly proving `x₁ = 0` on `ker B`.
3. **Block-Diagonal Direct Sums, Repaired Theorem 6, and Counterexamples (`Section 3`):**
   - Proves **repaired Theorem 6**: for `m₁, n₁, m₂, n₂ ≥ 1` and rank-critical `𝒜₁, 𝒜₂`,
     `𝒜₁ ⊕ 𝒜₂` is rank-critical if and only if `𝒜₁` and `𝒜₂` are **pre-primitive** (with necessity
     proved **field-free** over every field `F` via rank-1 off-diagonal elimination, and sufficiency
     under `HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂))`), plus the corollary recovering `"primitive"`
     under explicit non-degeneracy hypotheses.
   - Refutes the published `"primitive"` claim of Theorem 6 via three explicit counterexamples
     (`{0}_{1×1} ⊕ {0}_{1×1}`, `{0}_{1×1} ⊕ so_3(F)`, and the nonzero degenerate summand
     `[so_3(F) | 0] ⊕ {0}_{1×1}`), plus sharpness controls for non-singular `M(1 × 2, GF(2)) ⊕ {0}`
     and the `m₂ = n₂ = 0` dimension guard.
-/

set_option autoImplicit false

namespace PNP.LQ17PrimitiveDecompAndDirectSum

open scoped BigOperators Matrix
open PNP.LandsbergExactMatMulRankCore PNP.LQ17MatrixSpaceWongCore
open PNP.LQ17RankCriticalCharacterization

/-! ## Section 1: Inline Theorem 3 (Atkinson–Lloyd Decomposition) & `GF(2)` Bulk-Strip Counterexample -/

/-- Linear map dropping row `0` of an `(m' + 1) × n` matrix. -/
def dropFirstRow {F : Type*} [CommRing F] {m' n : ℕ} :
    Matrix (Fin (m' + 1)) (Fin n) F →ₗ[F] Matrix (Fin m') (Fin n) F where
  toFun A := Matrix.of fun i j => A i.succ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dropping row `0` drops matrix rank by at most `1`: `A.rank ≤ (dropFirstRow A).rank + 1`. -/
theorem rank_le_rank_dropFirstRow_succ {F : Type*} [Field F] {m' n : ℕ}
    (A : Matrix (Fin (m' + 1)) (Fin n) F) :
    A.rank ≤ (dropFirstRow A).rank + 1 := by
  let π : (Fin (m' + 1) → F) →ₗ[F] (Fin m' → F) :=
    { toFun := fun y i => y i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : LinearMap.range A.mulVecLin →ₗ[F] (Fin m' → F) :=
    π.comp (LinearMap.range A.mulVecLin).subtype
  have hrange : LinearMap.range L = LinearMap.range (dropFirstRow A).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, L, LinearMap.comp_apply, Submodule.coe_subtype, π,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, by ext i; rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨A.mulVecLin x, ⟨x, rfl⟩⟩, by ext i; rfl⟩
  have hker_le : Module.finrank F (LinearMap.ker L) ≤ 1 := by
    let f : LinearMap.ker L →ₗ[F] F :=
      { toFun := fun z => z.1.1 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      ext i
      refine Fin.cases hab (fun j => ?_) i
      have ha := congrFun a.2 j
      have hb := congrFun b.2 j
      exact ha.trans hb.symm
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange] at hrn
  have hrA : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  have hrD : (dropFirstRow A).rank = Module.finrank F (LinearMap.range (dropFirstRow A).mulVecLin) := rfl
  omega

/-- If `e_0 ∈ range A.mulVecLin`, then dropping row `0` reduces the rank of `A` by **exactly `1`**. -/
theorem rank_dropFirstRow_eq_sub_one_of_e0_mem {F : Type*} [Field F] {m' n : ℕ}
    {A : Matrix (Fin (m' + 1)) (Fin n) F}
    (he0 : (Pi.single (0 : Fin (m' + 1)) (1 : F) : Fin (m' + 1) → F) ∈ LinearMap.range A.mulVecLin) :
    (dropFirstRow A).rank + 1 = A.rank := by
  let π : (Fin (m' + 1) → F) →ₗ[F] (Fin m' → F) :=
    { toFun := fun y i => y i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : LinearMap.range A.mulVecLin →ₗ[F] (Fin m' → F) :=
    π.comp (LinearMap.range A.mulVecLin).subtype
  have hrange : LinearMap.range L = LinearMap.range (dropFirstRow A).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, L, LinearMap.comp_apply, Submodule.coe_subtype, π,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩; exact ⟨x, by ext i; rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨A.mulVecLin x, ⟨x, rfl⟩⟩, by ext i; rfl⟩
  let e0 : LinearMap.range A.mulVecLin := ⟨Pi.single 0 1, he0⟩
  have he0_ker : e0 ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    ext i
    simp [L, π, e0]
  have he0_ne : e0 ≠ 0 := fun h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa [e0] using congrFun (congrArg Subtype.val h) 0)
  have hker_ge : 1 ≤ Module.finrank F (LinearMap.ker L) := by
    have hsub : Submodule.span F {e0} ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0_ker)
    have h := Submodule.finrank_mono hsub
    rwa [finrank_span_singleton he0_ne] at h
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange] at hrn
  have hle := rank_le_rank_dropFirstRow_succ A
  have hrA : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  have hrD : (dropFirstRow A).rank = Module.finrank F (LinearMap.range (dropFirstRow A).mulVecLin) := rfl
  omega

/-- **Single-Vector Row Stripping Lemma (Unconditional Over Every Field `F`):**
If `𝒜 ≤ M((m' + 1) × n, F)` is singular and `e_0 ∈ commonRegImg 𝒜`, then `𝒜' := 𝒜.map dropFirstRow`
satisfies `spaceRank 𝒜' + 1 = spaceRank 𝒜` and `IsSingular 𝒜'`. -/
theorem single_row_strip {F : Type*} [Field F] {m' n : ℕ}
    {𝒜 : RectMatSpace F (m' + 1) n} (hsing : IsSingular 𝒜)
    (he0 : (Pi.single (0 : Fin (m' + 1)) (1 : F) : Fin (m' + 1) → F) ∈ commonRegImg 𝒜) :
    spaceRank (𝒜.map dropFirstRow) + 1 = spaceRank 𝒜 ∧
    IsSingular (𝒜.map dropFirstRow) := by
  obtain ⟨A₀, hA₀_mem, hA₀_rank⟩ := exists_mem_rank_eq_spaceRank 𝒜
  have hA₀_reg : A₀ ∈ regSet 𝒜 := ⟨hA₀_mem, hA₀_rank⟩
  have hA₀_drop := rank_dropFirstRow_eq_sub_one_of_e0_mem (mem_commonRegImg_iff.mp he0 A₀ hA₀_reg)
  have hge : spaceRank 𝒜 ≤ spaceRank (𝒜.map dropFirstRow) + 1 := by
    have h := rank_le_spaceRank (𝒜 := 𝒜.map dropFirstRow) ⟨A₀, hA₀_mem, rfl⟩
    omega
  have hle : spaceRank (𝒜.map dropFirstRow) + 1 ≤ spaceRank 𝒜 := by
    suffices ∀ B ∈ 𝒜.map dropFirstRow, B.rank + 1 ≤ spaceRank 𝒜 by
      obtain ⟨B, hB, hr⟩ := exists_mem_rank_eq_spaceRank (𝒜.map dropFirstRow)
      rw [← hr]; exact this B hB
    rintro _ ⟨A, hA, rfl⟩
    by_cases hreg : A.rank = spaceRank 𝒜
    · have hdrop := rank_dropFirstRow_eq_sub_one_of_e0_mem
        (mem_commonRegImg_iff.mp he0 A ⟨hA, hreg⟩)
      omega
    · have hlt : A.rank < spaceRank 𝒜 := lt_of_le_of_ne (rank_le_spaceRank hA) hreg
      have hdrop_le : (dropFirstRow A).rank ≤ A.rank := by
        change (A.submatrix Fin.succ id).rank ≤ A.rank
        exact Matrix.rank_submatrix_le A Fin.succ id
      omega
  have heq : spaceRank (𝒜.map dropFirstRow) + 1 = spaceRank 𝒜 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  unfold IsSingular at hsing ⊢
  omega

/-- Lift `g' : GL (Fin m') F` to `blockDiag1 g' : GL (Fin (m' + 1)) F` acting as `1` on index `0`
and `g'` on `Fin.succ`. -/
def glLiftFirst {F : Type*} [CommRing F] {m' : ℕ} (g' : GL (Fin m') F) : GL (Fin (m' + 1)) F where
  val := Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => g'.val i' j') j) i
  inv := Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => g'.inv i' j') j) i
  val_inv := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero _)]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj]
      exact congrFun (congrFun g'.val_inv i') j'
  inv_val := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero _)]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj]
      exact congrFun (congrFun g'.inv_val i') j'

/-- `dropFirstRow` commutes with `(glLiftFirst g', h)` action. -/
theorem dropFirstRow_matAct_glLiftFirst {F : Type*} [CommRing F] {m' n : ℕ}
    (g' : GL (Fin m') F) (h : GL (Fin n) F) (A : Matrix (Fin (m' + 1)) (Fin n) F) :
    dropFirstRow (matAct (glLiftFirst g') h A) = matAct g' h (dropFirstRow A) := by
  ext i j
  change ((glLiftFirst g').val * A * h.inv) i.succ j = (g'.val * dropFirstRow A * h.inv) i j
  simp only [Matrix.mul_apply, glLiftFirst, Matrix.of_apply, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
  rfl

/-- **Atkinson–Lloyd Decomposition Data (Theorem 3):**
Packages `(ℬ, p, q, r, s, Psp)` witnessing equivalence of `𝒜` to the block form of Equation (2),
with `p + q < min m n`, `p + r ≤ m`, `q + s ≤ n`, `IsPrimitive Psp`, `spaceRank ℬ = p + q + spaceRank Psp`,
and `ℬ.map (projCompl p q) = Psp.map (embedBlock p q hr hs)`. -/
structure AtkinsonLloydDecomp {F : Type*} [Field F] {m n : ℕ} (𝒜 : RectMatSpace F m n) where
  -- Equivalent matrix space `ℬ` in block form (Equation (2)).
  ℬ : RectMatSpace F m n
  -- Row-compression parameter `p`.
  p : ℕ
  -- Column-compression parameter `q`.
  q : ℕ
  -- Primitive row dimension `r`.
  r : ℕ
  -- Primitive column dimension `s`.
  s : ℕ
  -- `p + q < min m n`.
  hpq : p + q < min m n
  -- `p + r ≤ m`.
  hr : p + r ≤ m
  -- `q + s ≤ n`.
  hs : q + s ≤ n
  -- The primitive matrix space `Psp ≤ M(r × s, F)`.
  Psp : RectMatSpace F r s
  -- `𝒜` is `GL(m, F) × GL(n, F)`-equivalent to `ℬ`.
  hequiv : IsEquiv 𝒜 ℬ
  -- `Psp` is primitive.
  hprim : IsPrimitive Psp
  -- Rank additivity `rk(𝒜) = p + q + rk(Psp)`.
  hrank : spaceRank 𝒜 = p + q + spaceRank Psp
  -- Exact complement projection onto the embedded `Psp` block.
  hblock : ℬ.map (projCompl p q) = Psp.map (embedBlock p q hr hs)

/-- Projection `ℬ_c` of `ℬ` to `stdComp F m n p q` along `stdCompCompl F m n p q`. -/
def AtkinsonLloydDecomp.Bc {F : Type*} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n}
    (d : AtkinsonLloydDecomp 𝒜) : RectMatSpace F m n :=
  d.ℬ.map (projComp d.p d.q)

/-- Projection `ℬ_p` of `ℬ` to `stdCompCompl F m n p q` along `stdComp F m n p q`. -/
def AtkinsonLloydDecomp.Bp {F : Type*} [Field F] {m n : ℕ} {𝒜 : RectMatSpace F m n}
    (d : AtkinsonLloydDecomp 𝒜) : RectMatSpace F m n :=
  d.ℬ.map (projCompl d.p d.q)

/-- Base case of Theorem 3: any singular **pre-primitive** matrix space `𝒜 ≤ M(m × n, F)` admits an
Atkinson–Lloyd decomposition with `p = 0, q = 0`. -/
theorem atkinsonLloyd_of_prePrimitive {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hsing : IsSingular 𝒜) (hpre : IsPrePrimitive 𝒜) :
    ∃ d : AtkinsonLloydDecomp 𝒜, d.p = 0 ∧ d.q = 0 := by
  set r := Module.finrank F (totalImg 𝒜) with hr_def
  set s := n - Module.finrank F (commonKer 𝒜) with hs_def
  have hr_le : r ≤ m := by
    have h := Submodule.finrank_le (totalImg 𝒜)
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  have hker_le : Module.finrank F (commonKer 𝒜) ≤ n := by
    have h := Submodule.finrank_le (commonKer 𝒜)
    rwa [Module.finrank_pi, Fintype.card_fin] at h
  have hs_le : s ≤ n := by omega
  have hdim_ker : Module.finrank F (commonKer 𝒜) + s = n := by omega
  obtain ⟨g, hg⟩ := exists_gl_map_submodule_head (totalImg 𝒜)
  obtain ⟨h, hh⟩ := exists_gl_map_submodule_tail (commonKer 𝒜) hdim_ker
  let ℬ : RectMatSpace F m n := spaceAct g h 𝒜
  have hℬ_pre : IsPrePrimitive ℬ := (primitivity_spaceAct_iff g h 𝒜).2.2.1.mpr hpre
  have hℬ_img : totalImg ℬ = headSubspace F m r := by
    rw [(primitivity_subspaces_spaceAct g h 𝒜).2.2.2, hg]
  have hℬ_ker : commonKer ℬ = tailSubspace F n s := by
    rw [(primitivity_subspaces_spaceAct g h 𝒜).2.2.1, hh]
  -- Every `B ∈ ℬ` vanishes outside `[0, r) × [0, s)`.
  have hℬ_zero : ∀ B ∈ ℬ, ∀ (i : Fin m) (j : Fin n), (r ≤ i.val ∨ s ≤ j.val) → B i j = 0 := by
    intro B hB i j hij
    rcases hij with hi | hj
    · have hmem : B.mulVec (Pi.single j 1) ∈ totalImg ℬ :=
        le_iSup (fun X : ℬ => LinearMap.range X.1.mulVecLin) ⟨B, hB⟩ ⟨Pi.single j 1, rfl⟩
      rw [hℬ_img] at hmem
      have h0 := hmem i hi
      simpa [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_mul, mul_one] using h0
    · have hj_tail : (Pi.single j (1 : F) : Fin n → F) ∈ commonKer ℬ := by
        rw [hℬ_ker]
        intro k hk
        have hne : k ≠ j := fun hEq => by omega
        simp [hne]
      have h0 := congrFun (mem_commonKer_iff.mp hj_tail B hB) i
      simpa [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_mul, mul_one] using h0
  let extractUL : Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin r) (Fin s) F :=
    { toFun := fun B => Matrix.of fun i j => B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Psp : RectMatSpace F r s := ℬ.map extractUL
  have hB_eq_emb : ∀ B ∈ ℬ, B = embedBlock 0 0 (by omega) (by omega) (extractUL B) := by
    intro B hB
    ext i j
    by_cases h : i.val < r ∧ j.val < s
    · simp only [embedBlock, extractUL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      split_ifs with hc
      · rfl
      · omega
    · have hnot : ¬ (0 ≤ i.val ∧ i.val < 0 + r ∧ 0 ≤ j.val ∧ j.val < 0 + s) := by omega
      simp only [embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hnot, ↓reduceDIte]
      exact hℬ_zero B hB i j (by omega)
  have hℬ_eq : ℬ = Psp.map (embedBlock 0 0 (by omega) (by omega)) := by
    ext B
    constructor
    · intro hB
      exact ⟨extractUL B, ⟨B, hB, rfl⟩, (hB_eq_emb B hB).symm⟩
    · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
      rwa [← hB_eq_emb B' hB']
  have hrank_eq : spaceRank ℬ = spaceRank Psp := by
    apply le_antisymm
    · rw [spaceRank_le_iff]
      intro B hB
      rw [hB_eq_emb B hB, rank_embedBlock]
      exact rank_le_spaceRank ⟨B, hB, rfl⟩
    · rw [spaceRank_le_iff]
      rintro _ ⟨B, hB, rfl⟩
      rw [← rank_embedBlock (m := m) (n := n) 0 0 (by omega) (by omega), ← hB_eq_emb B hB]
      exact rank_le_spaceRank hB
  -- Regular sets of `ℬ` and `Psp` match via `embedBlock 0 0`.
  have hreg_emb : ∀ P ∈ regSet Psp,
      embedBlock 0 0 (by omega) (by omega) P ∈ regSet ℬ := by
    intro P hP
    refine ⟨?_, ?_⟩
    · rw [hℬ_eq]; exact ⟨P, hP.1, rfl⟩
    · rw [rank_embedBlock, hP.2, hrank_eq]
  -- Prove `IsPrimitive Psp`.
  have hPsp_nd : IsNonDegenerate Psp := by
    constructor
    · rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      let vPad : Fin n → F := fun j => if hj : j.val < s then v ⟨j.val, hj⟩ else 0
      have hvPad_ker : vPad ∈ commonKer ℬ := by
        rw [mem_commonKer_iff]
        intro B hB
        ext i
        by_cases hi : i.val < r
        · have hP := mem_commonKer_iff.mp hv (extractUL B) ⟨B, hB, rfl⟩
          have hi0 := congrFun hP ⟨i.val, hi⟩
          simp only [Pi.zero_apply] at hi0 ⊢
          rw [← hi0]
          simp only [Matrix.mulVec, dotProduct]
          rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
            have hnot : ¬ (j.val < s) := by omega
            simp [vPad, hnot])]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [vPad, zero_add, j.isLt, ↓reduceDIte]
          rfl
        · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hℬ_zero B hB i j (Or.inl (by omega)), zero_mul]
      rw [hℬ_ker] at hvPad_ker
      ext j
      have h0 := hvPad_ker ⟨j.val, by omega⟩ j.isLt
      simpa [vPad, j.isLt] using h0
    · -- `totalImg Psp = ⊤` by dimension count (`totalImg ℬ = headSubspace F m r` of dim `r`).
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi, Fintype.card_fin]
      let projH : (Fin m → F) →ₗ[F] (Fin r → F) :=
        { toFun := fun y i => y ⟨i.val, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hmap : (totalImg ℬ).map projH ≤ totalImg Psp := by
        rw [Submodule.map_le_iff_le_comap]
        refine iSup_le fun ⟨B, hB⟩ => ?_
        rintro _ ⟨x, rfl⟩
        refine le_iSup (fun P : Psp => LinearMap.range P.1.mulVecLin) ⟨extractUL B, ⟨B, hB, rfl⟩⟩ ?_
        refine ⟨fun j => x ⟨j.val, by omega⟩, ?_⟩
        ext i
        simp only [projH, Matrix.mulVecLin_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mulVec, dotProduct, extractUL]
        let f : Fin s ↪ Fin n :=
          ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ => rfl
        · intro j _ hj
          have hnot : s ≤ j.val := by
            by_contra hlt
            exact hj (Finset.mem_map.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hℬ_zero B hB ⟨i.val, by omega⟩ j (Or.inr hnot), zero_mul]
      have hinj : Function.Injective (projH.comp (totalImg ℬ).subtype) := by
        intro a b hab
        apply Subtype.ext; ext i
        by_cases hi : i.val < r
        · exact congrFun hab ⟨i.val, hi⟩
        · have ha : a.1 ∈ headSubspace F m r := hℬ_img ▸ a.2
          have hb : b.1 ∈ headSubspace F m r := hℬ_img ▸ b.2
          rw [ha i (by omega), hb i (by omega)]
      have hdim_img : Module.finrank F (totalImg ℬ) = r := by
        rw [hℬ_img]
        exact (headSubspace_tailSubspace_props F hr_le).2.1
      have hge : r ≤ Module.finrank F (totalImg Psp) := by
        have h1 : Module.finrank F (LinearMap.range (projH.comp (totalImg ℬ).subtype)) = r := by
          rw [LinearMap.finrank_range_of_inj hinj, hdim_img]
        have h2 : LinearMap.range (projH.comp (totalImg ℬ).subtype) = (totalImg ℬ).map projH := by
          ext y; simp [Submodule.mem_map]
        rw [h2] at h1
        calc r = Module.finrank F ((totalImg ℬ).map projH) := h1.symm
          _ ≤ Module.finrank F (totalImg Psp) := Submodule.finrank_mono hmap
      have hle := Submodule.finrank_le (totalImg Psp)
      rw [Module.finrank_pi, Fintype.card_fin] at hle
      omega
  have hPsp_row : IsRowPrimitive Psp := by
    rw [IsRowPrimitive, eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    let uPad : Fin m → F := fun i => if hi : i.val < r then u ⟨i.val, hi⟩ else 0
    have huPad : uPad ∈ commonRegImg ℬ := by
      rw [mem_commonRegImg_iff]
      intro B hB
      have hP_reg : extractUL B ∈ regSet Psp := by
        refine ⟨⟨B, hB.1, rfl⟩, ?_⟩
        have hrB := hB.2
        rw [hB_eq_emb B hB.1, rank_embedBlock] at hrB
        omega
      obtain ⟨x, hx⟩ := mem_commonRegImg_iff.mp hu (extractUL B) hP_reg
      refine ⟨fun j => if hj : j.val < s then x ⟨j.val, hj⟩ else 0, ?_⟩
      ext i
      by_cases hi : i.val < r
      · have hxi := congrFun hx ⟨i.val, hi⟩
        simp only [uPad, hi, ↓reduceDIte, Matrix.mulVecLin_apply] at hxi ⊢
        rw [← hxi]
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
          have hnot : ¬ (j.val < s) := by omega
          simp [hnot])]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [zero_add, j.isLt, ↓reduceDIte]
        rfl
      · simp only [uPad, hi, ↓reduceDIte, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hℬ_zero B hB.1 i j (Or.inl (by omega)), zero_mul]
    rw [hℬ_pre.1, Submodule.mem_bot] at huPad
    ext i
    simpa [uPad, i.isLt] using congrFun huPad ⟨i.val, by omega⟩
  have hPsp_col : IsColPrimitive Psp := by
    rw [IsColPrimitive, eq_top_iff]
    intro v _
    let projS : (Fin n → F) →ₗ[F] (Fin s → F) :=
      { toFun := fun x j => x ⟨j.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap : (spanRegKer ℬ).map projS ≤ spanRegKer Psp := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun ⟨B, hB⟩ => ?_
      intro x hx
      have hP_reg : extractUL B ∈ regSet Psp := by
        refine ⟨⟨B, hB.1, rfl⟩, ?_⟩
        have hrB := hB.2
        rw [hB_eq_emb B hB.1, rank_embedBlock] at hrB
        omega
      refine le_iSup (fun P : regSet Psp => LinearMap.ker P.1.mulVecLin) ⟨extractUL B, hP_reg⟩ ?_
      rw [LinearMap.mem_ker]
      ext i
      have hi0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i.val, by omega⟩
      simp only [Pi.zero_apply] at hi0 ⊢
      rw [← hi0]
      simp only [projS, Matrix.mulVecLin_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec, dotProduct, extractUL]
      let f : Fin s ↪ Fin n :=
        ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ => rfl
      · intro j _ hj
        have hnot : s ≤ j.val := by
          by_contra hlt
          exact hj (Finset.mem_map.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hℬ_zero B hB.1 ⟨i.val, by omega⟩ j (Or.inr hnot), zero_mul]
    let vPad : Fin n → F := fun j => if hj : j.val < s then v ⟨j.val, hj⟩ else 0
    have hvPad : vPad ∈ spanRegKer ℬ := by rw [hℬ_pre.2]; trivial
    have hv_mem : projS vPad ∈ spanRegKer Psp := hmap ⟨vPad, hvPad, rfl⟩
    have hv_eq : projS vPad = v := by ext j; simp [projS, vPad, j.isLt]
    rwa [hv_eq] at hv_mem
  have hproj0 : projCompl (F := F) (m := m) (n := n) 0 0 = LinearMap.id := by
    ext A i j; simp [projCompl]
  refine ⟨⟨ℬ, 0, 0, r, s, by unfold IsSingular at hsing; omega, by omega, by omega, Psp,
    ⟨g, h, rfl⟩, ⟨hPsp_nd, hPsp_row, hPsp_col⟩, by rw [← spaceRank_spaceAct g h, hrank_eq]; omega,
    by rw [hproj0, Submodule.map_id]; exact hℬ_eq⟩, rfl, rfl⟩

/-- Transpose an `AtkinsonLloydDecomp` of `spaceTranspose 𝒜` back into an `AtkinsonLloydDecomp`
of `𝒜` (swapping `p ↔ q`, `r ↔ s`, `Psp ↔ spaceTranspose Psp`). -/
theorem atkinsonLloyd_of_transpose {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (d : AtkinsonLloydDecomp (spaceTranspose 𝒜)) :
    Nonempty (AtkinsonLloydDecomp 𝒜) := by
  refine ⟨⟨spaceTranspose d.ℬ, d.q, d.p, d.s, d.r,
    by have := d.hpq; omega, d.hs, d.hr, spaceTranspose d.Psp,
    isEquiv_spaceTranspose_iff.mp (by simpa [spaceTranspose_transpose] using d.hequiv),
    (primitivity_spaceTranspose_iff d.Psp).2.2.2.2.mpr d.hprim,
    by have := d.hrank; simp only [spaceRank_spaceTranspose] at this ⊢; omega, ?_⟩⟩
  ext M
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hBT : Bᵀ ∈ d.ℬ := (mem_spaceTranspose_iff d.ℬ B).mp hB
    have hmem : projCompl d.p d.q Bᵀ ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
      rw [← d.hblock]; exact ⟨Bᵀ, hBT, rfl⟩
    obtain ⟨P, hP, hPeq⟩ := hmem
    refine ⟨Pᵀ, (mem_spaceTranspose_iff d.Psp Pᵀ).mpr (by simpa using hP), ?_⟩
    ext i j
    have hij := congrFun (congrFun hPeq j) i
    simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.transpose_apply] at hij ⊢
    split_ifs at hij ⊢ <;> first | exact hij | exact hij.symm | omega
  · rintro ⟨P, hP, rfl⟩
    have hPT : Pᵀ ∈ d.Psp := (mem_spaceTranspose_iff d.Psp P).mp hP
    have hmem : embedBlock d.p d.q d.hr d.hs Pᵀ ∈ d.ℬ.map (projCompl d.p d.q) := by
      rw [d.hblock]; exact ⟨Pᵀ, hPT, rfl⟩
    obtain ⟨B, hB, hBeq⟩ := hmem
    refine ⟨Bᵀ, (mem_spaceTranspose_iff d.ℬ Bᵀ).mpr (by simpa using hB), ?_⟩
    ext i j
    have hij := congrFun (congrFun hBeq j) i
    simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.transpose_apply] at hij ⊢
    split_ifs at hij ⊢ <;> first | exact hij | exact hij.symm | omega

-- Helper: lift a decomposition of `𝒜₁.map dropFirstRow` back to `𝒜` after stripping one row.
private theorem atkinsonLloyd_lift_row {F : Type*} [Field F] {m' n : ℕ}
    {𝒜 : RectMatSpace F (m' + 1) n} (hsing : IsSingular 𝒜) (g : GL (Fin (m' + 1)) F)
    (hrank_drop : spaceRank ((spaceAct g 1 𝒜).map dropFirstRow) + 1 = spaceRank (spaceAct g 1 𝒜))
    (d' : AtkinsonLloydDecomp ((spaceAct g 1 𝒜).map dropFirstRow)) :
    Nonempty (AtkinsonLloydDecomp 𝒜) := by
  let 𝒜₁ : RectMatSpace F (m' + 1) n := spaceAct g 1 𝒜
  obtain ⟨g', h', hEq'⟩ := d'.hequiv
  let ℬ : RectMatSpace F (m' + 1) n := spaceAct (glLiftFirst g') h' 𝒜₁
  have hℬ_drop : ℬ.map dropFirstRow = d'.ℬ := by
    rw [← hEq']
    ext M
    constructor
    · rintro ⟨B, hB, rfl⟩
      have hB' : matAct (glLiftFirst g')⁻¹ h'⁻¹ B ∈ 𝒜₁ :=
        (mem_spaceAct_iff (glLiftFirst g') h' 𝒜₁ B).mp hB
      refine ⟨dropFirstRow (matAct (glLiftFirst g')⁻¹ h'⁻¹ B), ⟨_, hB', rfl⟩, ?_⟩
      have hinv : glLiftFirst g'⁻¹ = (glLiftFirst g')⁻¹ := by apply Units.ext; rfl
      rw [← hinv, dropFirstRow_matAct_glLiftFirst]
      change matAct g' h' (matAct g'⁻¹ h'⁻¹ (dropFirstRow B)) = dropFirstRow B
      rw [← matAct_mul, mul_inv_cancel, mul_inv_cancel, matAct_one]
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      refine ⟨matAct (glLiftFirst g') h' A, ⟨A, hA, rfl⟩, ?_⟩
      exact dropFirstRow_matAct_glLiftFirst g' h' A
  have hℬ_equiv : IsEquiv 𝒜 ℬ :=
    IsEquiv.trans (⟨g, 1, rfl⟩ : IsEquiv 𝒜 𝒜₁) ⟨glLiftFirst g', h', rfl⟩
  have hrank : spaceRank 𝒜 = (d'.p + 1) + d'.q + spaceRank d'.Psp := by
    have h1 := d'.hrank
    have h2 : spaceRank (spaceAct g 1 𝒜) = spaceRank 𝒜 := spaceRank_spaceAct g 1 𝒜
    omega
  have hpq : (d'.p + 1) + d'.q < min (m' + 1) n := by
    unfold IsSingular at hsing; omega
  have hblock : ℬ.map (projCompl (d'.p + 1) d'.q) =
      d'.Psp.map (embedBlock (d'.p + 1) d'.q (by have := d'.hr; omega) d'.hs) := by
    ext M
    constructor
    · rintro ⟨B, hB, rfl⟩
      have hBm : dropFirstRow B ∈ d'.ℬ := by rw [← hℬ_drop]; exact ⟨B, hB, rfl⟩
      have hmem : projCompl d'.p d'.q (dropFirstRow B) ∈
          d'.Psp.map (embedBlock d'.p d'.q d'.hr d'.hs) := by
        rw [← d'.hblock]; exact ⟨dropFirstRow B, hBm, rfl⟩
      obtain ⟨P, hP, hPeq⟩ := hmem
      refine ⟨P, hP, ?_⟩
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [projCompl, embedBlock]
      · have hij := congrFun (congrFun hPeq i') j
        simp only [projCompl, embedBlock, dropFirstRow, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.of_apply] at hij ⊢
        have hsucc : i'.succ.val = i'.val + 1 := Fin.val_succ i'
        have hsub : i'.succ.val - (d'.p + 1) = i'.val - d'.p := by omega
        split_ifs at hij ⊢
        all_goals first
          | rfl
          | exact hij
          | exact hij.symm
          | exact (congrArg (fun a => P a _) (Fin.ext hsub)).trans hij
          | exact hij.symm.trans (congrArg (fun a => P a _) (Fin.ext hsub.symm))
          | omega
    · rintro ⟨P, hP, rfl⟩
      have hmem : embedBlock d'.p d'.q d'.hr d'.hs P ∈ d'.ℬ.map (projCompl d'.p d'.q) := by
        rw [d'.hblock]; exact ⟨P, hP, rfl⟩
      obtain ⟨B', hB', hBeq⟩ := hmem
      rw [← hℬ_drop] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'
      refine ⟨B, hB, ?_⟩
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [projCompl, embedBlock]
      · have hij := congrFun (congrFun hBeq i') j
        simp only [projCompl, embedBlock, dropFirstRow, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.of_apply] at hij ⊢
        have hsucc : i'.succ.val = i'.val + 1 := Fin.val_succ i'
        have hsub : i'.succ.val - (d'.p + 1) = i'.val - d'.p := by omega
        split_ifs at hij ⊢
        all_goals first
          | rfl
          | exact hij
          | exact hij.symm
          | exact hij.trans (congrArg (fun a => P a _) (Fin.ext hsub.symm))
          | exact (congrArg (fun a => P a _) (Fin.ext hsub)).trans hij.symm
          | omega
  exact ⟨⟨ℬ, d'.p + 1, d'.q, d'.r, d'.s, hpq, by have := d'.hr; omega, d'.hs,
    d'.Psp, hℬ_equiv, d'.hprim, hrank, hblock⟩⟩

-- Helper: prepare single-vector row strip for a non-row-primitive singular matrix space.
private theorem prepare_single_row_strip {F : Type*} [Field F] {m' n : ℕ}
    {𝒜 : RectMatSpace F (m' + 1) n} (hsing : IsSingular 𝒜) (hnot : ¬ IsRowPrimitive 𝒜) :
    ∃ g : GL (Fin (m' + 1)) F,
      spaceRank ((spaceAct g 1 𝒜).map dropFirstRow) + 1 = spaceRank (spaceAct g 1 𝒜) ∧
      IsSingular ((spaceAct g 1 𝒜).map dropFirstRow) := by
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
  obtain ⟨g, hg⟩ := exists_gl_map_submodule_head (Submodule.span F {u})
  rw [finrank_span_singleton hu_ne] at hg
  let 𝒜₁ : RectMatSpace F (m' + 1) n := spaceAct g 1 𝒜
  have h𝒜₁_sing : IsSingular 𝒜₁ := (isSingular_spaceAct_iff g 1 𝒜).mpr hsing
  have he0 : (Pi.single (0 : Fin (m' + 1)) (1 : F) : Fin (m' + 1) → F) ∈ commonRegImg 𝒜₁ := by
    have he0_H : (Pi.single (0 : Fin (m' + 1)) (1 : F) : Fin (m' + 1) → F) ∈
        headSubspace F (m' + 1) 1 := by
      intro i hi
      have hne0 : i ≠ 0 := fun h0 => by rw [h0] at hi; simp at hi
      simp [hne0]
    rw [← hg] at he0_H
    have hsub : (Submodule.span F {u}).map g.val.mulVecLin ≤ commonRegImg 𝒜₁ := by
      rw [(primitivity_subspaces_spaceAct g 1 𝒜).1]
      exact Submodule.map_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
    exact hsub he0_H
  exact ⟨g, single_row_strip h𝒜₁_sing he0⟩

/-- **Theorem 3 (Atkinson–Lloyd 1981, Theorem 1 — Inline Single-Vector Proof Over Every Field `F`):**
Every singular matrix space `𝒜 ≤ M(m × n, F)` admits an Atkinson–Lloyd decomposition
`(ℬ, p, q, r, s, Psp)` with `p + q < min m n`, `IsPrimitive Psp`, and `rk(𝒜) = p + q + rk(Psp)`. -/
theorem lq17_theorem3_atkinson_lloyd {F : Type*} [Field F] :
    ∀ (N : ℕ) {m n : ℕ}, m + n = N →
      ∀ (𝒜 : RectMatSpace F m n), IsSingular 𝒜 → Nonempty (AtkinsonLloydDecomp 𝒜) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro m n hmn 𝒜 hsing
      by_cases hrow : IsRowPrimitive 𝒜
      · by_cases hcol : IsColPrimitive 𝒜
        · obtain ⟨d, -, -⟩ := atkinsonLloyd_of_prePrimitive hsing ⟨hrow, hcol⟩
          exact ⟨d⟩
        · have hT_not_row : ¬ IsRowPrimitive (spaceTranspose 𝒜) := by
            rw [(primitivity_spaceTranspose_iff 𝒜).1]; exact hcol
          have hT_sing : IsSingular (spaceTranspose 𝒜) :=
            (isSingular_spaceTranspose_iff 𝒜).mpr hsing
          have hn_pos : 1 ≤ n := by unfold IsSingular at hsing; omega
          obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
          obtain ⟨g, hrank_drop, hsing_drop⟩ := prepare_single_row_strip hT_sing hT_not_row
          obtain ⟨d'⟩ := ih (n' + m) (by omega) rfl
            ((spaceAct g 1 (spaceTranspose 𝒜)).map dropFirstRow) hsing_drop
          obtain ⟨dT⟩ := atkinsonLloyd_lift_row hT_sing g hrank_drop d'
          exact atkinsonLloyd_of_transpose dT
      · have hm_pos : 1 ≤ m := by unfold IsSingular at hsing; omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
        obtain ⟨g, hrank_drop, hsing_drop⟩ := prepare_single_row_strip hsing hrow
        obtain ⟨d'⟩ := ih (m' + n) (by omega) rfl ((spaceAct g 1 𝒜).map dropFirstRow) hsing_drop
        exact atkinsonLloyd_lift_row hsing g hrank_drop d'

/-- Section 1.2 remark: when `r = 0` (equivalently `s = 0`), `𝒜` is a compression matrix space
of parameter `(p, q)`. -/
theorem isCompressionSpace_of_r_zero {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (d : AtkinsonLloydDecomp 𝒜) (hr0 : d.r = 0) :
    IsCompressionSpace 𝒜 d.p d.q := by
  have hs0 : d.s = 0 := (isNonDegenerate_zero_iff d.hprim.1).mp hr0
  have hPsp0 : spaceRank d.Psp = 0 := by
    have := spaceRank_le_min d.Psp; omega
  have hℬ_sub : d.ℬ ≤ stdComp F m n d.p d.q := by
    intro B hB i j hi hj
    have hmem : projCompl d.p d.q B ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
      rw [← d.hblock]; exact ⟨B, hB, rfl⟩
    obtain ⟨P, -, hP⟩ := hmem
    have hij := congrFun (congrFun hP i) j
    have hnot : ¬ (d.p ≤ i.val ∧ i.val < d.p + d.r ∧ d.q ≤ j.val ∧ j.val < d.q + d.s) := by omega
    simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at hij
    simp only [hnot, ↓reduceDIte] at hij; simp only [hi, hj, and_self, ↓reduceIte] at hij
    exact hij.symm
  obtain ⟨g, h, hEq⟩ := d.hequiv
  have hdimH := (headSubspace_tailSubspace_props F (m := m) (k := d.p) (by have := d.hpq; omega)).2.1
  have hdimT := (headSubspace_tailSubspace_props F (m := n) (k := d.q) (by have := d.hpq; omega)).2.2
  refine ⟨d.hpq, by rw [d.hrank, hPsp0, add_zero],
    (headSubspace F m d.p).map g.inv.mulVecLin,
    (tailSubspace F n d.q).map h.inv.mulVecLin, ?_, ?_, ?_⟩
  · change Module.finrank F ((headSubspace F m d.p).map (vecActEquiv g⁻¹).toLinearMap) = d.p
    rw [finrank_map_of_inj (vecActEquiv g⁻¹).injective, hdimH]
  · change Module.finrank F ((tailSubspace F n d.q).map (vecActEquiv h⁻¹).toLinearMap) + d.q = n
    rw [finrank_map_of_inj (vecActEquiv h⁻¹).injective, hdimT]
    have := d.hpq; omega
  · intro A hA
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hB : matAct g h A ∈ d.ℬ := by rw [← hEq]; exact ⟨A, hA, rfl⟩
    have hB_comp := hℬ_sub hB
    have hBv : (matAct g h A).mulVec v ∈ headSubspace F m d.p := by
      intro i hi
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.val < d.q
      · rw [hv j hj, mul_zero]
      · rw [hB_comp i j hi (by omega), zero_mul]
    refine ⟨(matAct g h A).mulVec v, hBv, ?_⟩
    change g.inv.mulVec ((g.val * A * h.inv).mulVec v) = A.mulVec (h.inv.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      g.inv_val, Matrix.one_mul]

/-- First generator `diag(1, 1, 1, 0)` of the `GF(2)` bulk-strip counterexample. -/
def gf2BulkA : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.diagonal ![1, 1, 1, 0]

/-- Second generator `diag(0, 0, 1, 1)` of the `GF(2)` bulk-strip counterexample. -/
def gf2BulkB : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.diagonal ![0, 0, 1, 1]

/-- The `4 × 4` `ZMod 2` matrix space `span {diag(1,1,1,0), diag(0,0,1,1)}` refuting simultaneous
bulk row-stripping over `GF(2)`. -/
def gf2BulkStripSpace : RectMatSpace (ZMod 2) 4 4 :=
  Submodule.span (ZMod 2) {gf2BulkA, gf2BulkB}

/-- Linear map dropping the first two rows of a `4 × 4` matrix. -/
def dropFirstTwoRows {F : Type*} [CommRing F] :
    Matrix (Fin 4) (Fin 4) F →ₗ[F] Matrix (Fin 2) (Fin 4) F where
  toFun A := Matrix.of fun i j => A ⟨i.val + 2, by omega⟩ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`GF(2)` Bulk-Strip Counterexample (`NC22`):**
`gf2BulkStripSpace ≤ M(4 × 4, ZMod 2)` has `spaceRank = 3` and `dim(commonRegImg) = 2` (spanned by
`e_0, e_1`), yet stripping BOTH common image rows at once leaves a `2 × 4` space of rank `2`
(`2 + 2 = 4 ≠ 3`), proving that single-vector stripping is strictly necessary over `GF(2)`. -/
theorem gf2_bulk_strip_counterexample :
    spaceRank gf2BulkStripSpace = 3 ∧
    2 ≤ Module.finrank (ZMod 2) (commonRegImg gf2BulkStripSpace) ∧
    spaceRank (gf2BulkStripSpace.map dropFirstTwoRows) = 2 ∧
    Module.finrank (ZMod 2) (commonRegImg gf2BulkStripSpace) +
      spaceRank (gf2BulkStripSpace.map dropFirstTwoRows) ≠ spaceRank gf2BulkStripSpace := by
  have hArank : gf2BulkA.rank = 3 := by
    apply le_antisymm
    · have hker : (Pi.single (3 : Fin 4) (1 : ZMod 2) : Fin 4 → ZMod 2) ∈
          LinearMap.ker gf2BulkA.mulVecLin := by
        rw [LinearMap.mem_ker]; ext i; fin_cases i <;> decide
      have h1 := Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker))
      have hne : (Pi.single (3 : Fin 4) (1 : ZMod 2) : Fin 4 → ZMod 2) ≠ 0 := by decide
      rw [finrank_span_singleton hne] at h1
      have hrn := LinearMap.finrank_range_add_finrank_ker gf2BulkA.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      change Module.finrank (ZMod 2) (LinearMap.range gf2BulkA.mulVecLin) ≤ 3
      omega
    · let r3 : Fin 3 → Fin 4 := fun i => ⟨i.val, by omega⟩
      apply rank_ge_of_invertible_submatrix r3 r3
      have hsub : gf2BulkA.submatrix r3 r3 = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hsub, Matrix.det_one]; exact one_ne_zero
  have hBrank_le : gf2BulkB.rank ≤ 2 := by
    have hsub : LinearMap.range gf2BulkB.mulVecLin ≤ tailSubspace (ZMod 2) 4 2 := by
      rintro _ ⟨x, rfl⟩ i hi
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, gf2BulkB, Fin.sum_univ_four]
      · simp [Matrix.mulVec, dotProduct, gf2BulkB, Fin.sum_univ_four]
      · simp at hi
      · simp at hi
    have hdim := (headSubspace_tailSubspace_props (ZMod 2) (m := 4) (k := 2) (by omega)).2.2
    exact (Submodule.finrank_mono hsub).trans (by omega)
  have hZ2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hsp_le : spaceRank gf2BulkStripSpace ≤ 3 := by
    rw [spaceRank_le_iff]
    intro M hM
    rw [gf2BulkStripSpace, Submodule.mem_span_pair] at hM
    obtain ⟨α, β, rfl⟩ := hM
    have hker_ex : ∃ v : Fin 4 → ZMod 2, v ≠ 0 ∧ (α • gf2BulkA + β • gf2BulkB).mulVec v = 0 := by
      rcases hZ2 α with rfl | rfl <;> rcases hZ2 β with rfl | rfl
      · exact ⟨Pi.single 0 1, by decide, by ext i; fin_cases i <;> decide⟩
      · exact ⟨Pi.single 0 1, by decide, by ext i; fin_cases i <;> decide⟩
      · exact ⟨Pi.single 3 1, by decide, by ext i; fin_cases i <;> decide⟩
      · exact ⟨Pi.single 2 1, by decide, by ext i; fin_cases i <;> decide⟩
    obtain ⟨v, hvne, hv0⟩ := hker_ex
    have h1 := Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((LinearMap.mem_ker (f := (α • gf2BulkA + β • gf2BulkB).mulVecLin)).mpr hv0)))
    rw [finrank_span_singleton hvne] at h1
    have hrn := LinearMap.finrank_range_add_finrank_ker (α • gf2BulkA + β • gf2BulkB).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Module.finrank (ZMod 2) (LinearMap.range (α • gf2BulkA + β • gf2BulkB).mulVecLin) ≤ 3
    omega
  have hAmem : gf2BulkA ∈ gf2BulkStripSpace := Submodule.subset_span (by simp)
  have hBmem : gf2BulkB ∈ gf2BulkStripSpace := Submodule.subset_span (by simp)
  have hsp : spaceRank gf2BulkStripSpace = 3 := by
    have hge := rank_le_spaceRank hAmem
    omega
  -- Both `e_0` and `e_1` lie in `commonRegImg gf2BulkStripSpace`.
  have he01 : headSubspace (ZMod 2) 4 2 ≤ commonRegImg gf2BulkStripSpace := by
    intro y hy
    rw [mem_commonRegImg_iff]
    intro M hM
    have hMmem := hM.1
    have hMrank : M.rank = 3 := hM.2.trans hsp
    rw [gf2BulkStripSpace, Submodule.mem_span_pair] at hMmem
    obtain ⟨α, β, rfl⟩ := hMmem
    rcases hZ2 α with rfl | rfl <;> rcases hZ2 β with rfl | rfl
    · exfalso
      have h0 : ((0 : ZMod 2) • gf2BulkA + (0 : ZMod 2) • gf2BulkB).rank = 0 := by
        simp only [zero_smul, add_zero]
        have : LinearMap.range (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVecLin = ⊥ := by ext z; simp
        change Module.finrank (ZMod 2) (LinearMap.range (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVecLin) = 0
        rw [this, finrank_bot]
      omega
    · exfalso
      simp only [zero_smul, one_smul, zero_add] at hMrank
      omega
    · refine ⟨y, ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, gf2BulkA, Fin.sum_univ_four]
      · simp [Matrix.mulVec, dotProduct, gf2BulkA, Fin.sum_univ_four]
      · have hy2 := hy 2 (by omega)
        simp [Matrix.mulVec, dotProduct, gf2BulkA, Fin.sum_univ_four, hy2]
      · have hy3 := hy 3 (by omega)
        simp [Matrix.mulVec, dotProduct, gf2BulkA, Fin.sum_univ_four, hy3]
    · refine ⟨y, ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, gf2BulkA, gf2BulkB, Fin.sum_univ_four]
      · simp [Matrix.mulVec, dotProduct, gf2BulkA, gf2BulkB, Fin.sum_univ_four]
      · have hy2 := hy 2 (by omega)
        simp [Matrix.mulVec, dotProduct, gf2BulkA, gf2BulkB, Fin.sum_univ_four, hy2]
      · have hy3 := hy 3 (by omega)
        simp [Matrix.mulVec, dotProduct, gf2BulkA, gf2BulkB, Fin.sum_univ_four, hy3]
  have hdim_common : 2 ≤ Module.finrank (ZMod 2) (commonRegImg gf2BulkStripSpace) := by
    have hH := (headSubspace_tailSubspace_props (ZMod 2) (m := 4) (k := 2) (by omega)).2.1
    calc 2 = Module.finrank (ZMod 2) (headSubspace (ZMod 2) 4 2) := hH.symm
      _ ≤ Module.finrank (ZMod 2) (commonRegImg gf2BulkStripSpace) := Submodule.finrank_mono he01
  have hdrop_rank : spaceRank (gf2BulkStripSpace.map dropFirstTwoRows) = 2 := by
    apply le_antisymm (spaceRank_le_min _)
    have hBdrop : (dropFirstTwoRows gf2BulkB).rank = 2 := by
      apply le_antisymm (matrix_rank_le_rows _)
      let c2 : Fin 2 → Fin 4 := fun j => ⟨j.val + 2, by omega⟩
      apply rank_ge_of_invertible_submatrix id c2
      have hsub : (dropFirstTwoRows gf2BulkB).submatrix id c2 =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hsub, Matrix.det_one]; exact one_ne_zero
    have hle := rank_le_spaceRank (𝒜 := gf2BulkStripSpace.map dropFirstTwoRows) ⟨gf2BulkB, hBmem, rfl⟩
    omega
  refine ⟨hsp, hdim_common, hdrop_rank, by omega⟩

/-! ## Section 2: Modular `rowPadFree` Extension, Theorem 4, and Theorem 5 -/

/-- Matrix-stacking operator `stackRows D M` placing `p` rows `D` above `r` rows `M`. -/
def stackRows {F : Type*} [CommRing F] {p r n : ℕ}
    (D : Matrix (Fin p) (Fin n) F) (M : Matrix (Fin r) (Fin n) F) :
    Matrix (Fin (p + r)) (Fin n) F :=
  Matrix.of fun i j =>
    if h : i.val < p then D ⟨i.val, h⟩ j else M ⟨i.val - p, by omega⟩ j

/-- Right-zero-padding operator `[Q | 0]` appending `t` zero columns to `Q : M(r × s, F)`. -/
def padRightZero {F : Type*} [CommRing F] {r s : ℕ} (t : ℕ) :
    Matrix (Fin r) (Fin s) F →ₗ[F] Matrix (Fin r) (Fin (s + t)) F where
  toFun Q := Matrix.of fun i j => if h : j.val < s then Q i ⟨j.val, h⟩ else 0
  map_add' Q₁ Q₂ := by ext i j; by_cases h : j.val < s <;> simp [h]
  map_smul' c Q := by ext i j; by_cases h : j.val < s <;> simp [h]

/-- `padRightZero` preserves matrix rank. -/
theorem rank_padRightZero {F : Type*} [Field F] {r s : ℕ} (t : ℕ)
    (Q : Matrix (Fin r) (Fin s) F) :
    (padRightZero t Q).rank = Q.rank := by
  have hr : LinearMap.range (padRightZero t Q).mulVecLin = LinearMap.range Q.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun j => x ⟨j.val, by omega⟩, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padRightZero, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply]
      symm
      rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
        have hnot : ¬ (j.val < s) := by omega
        simp [hnot])]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    · rintro ⟨x, rfl⟩
      refine ⟨fun j => if h : j.val < s then x ⟨j.val, h⟩ else 0, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padRightZero, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply]
      rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
        have hnot : ¬ (j.val < s) := by omega
        simp [hnot])]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  exact congrArg (fun S : Submodule F (Fin r → F) => Module.finrank F S) hr

/-- Kernel of `stackRows D M` is `ker D ⊓ ker M`. -/
theorem ker_stackRows {F : Type*} [Field F] {p r n : ℕ}
    (D : Matrix (Fin p) (Fin n) F) (M : Matrix (Fin r) (Fin n) F) :
    LinearMap.ker (stackRows D M).mulVecLin =
      LinearMap.ker D.mulVecLin ⊓ LinearMap.ker M.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    constructor
    · ext i
      have h := congrFun hx ⟨i.val, by omega⟩
      simpa [stackRows, Matrix.mulVec, dotProduct, i.isLt] using h
    · ext i
      have h := congrFun hx ⟨p + i.val, by omega⟩
      have hnot : ¬ (p + i.val < p) := by omega
      simpa [stackRows, Matrix.mulVec, dotProduct, hnot] using h
  · rintro ⟨hD, hM⟩
    ext i
    by_cases hi : i.val < p
    · simpa [stackRows, Matrix.mulVec, dotProduct, hi] using congrFun hD ⟨i.val, hi⟩
    · simpa [stackRows, Matrix.mulVec, dotProduct, hi] using congrFun hM ⟨i.val - p, by omega⟩

/-- Rank ceiling for `stackRows D M`: `(stackRows D M).rank ≤ p + M.rank`. -/
theorem rank_stackRows_le {F : Type*} [Field F] {p r n : ℕ}
    (D : Matrix (Fin p) (Fin n) F) (M : Matrix (Fin r) (Fin n) F) :
    (stackRows D M).rank ≤ p + M.rank := by
  have h := rank_le_p_add_q_add_block (F := F) (m := p + r) (n := n) (r := r) (s := n)
    (p := p) (q := 0) le_rfl (by omega) (stackRows D M) M (by
      ext i j
      by_cases hi : p ≤ i.val
      · have hnot : ¬ (i.val < p) := by omega
        simp [projCompl, embedBlock, stackRows, hi, hnot]
      · simp [projCompl, embedBlock, hi])
  omega

-- Helper: every submodule `K` of finite-dimensional `V` has a sub-submodule of any dimension `d ≤ dim K`.
private theorem exists_le_finrank_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (K : Submodule F V) {d : ℕ} (hd : d ≤ Module.finrank F K) :
    ∃ S : Submodule F V, S ≤ K ∧ Module.finrank F S = d := by
  let b := Module.finBasis F K
  let v : Fin d → V := fun i => (b ⟨i.val, lt_of_lt_of_le i.isLt hd⟩).1
  have hli : LinearIndependent F v := by
    have hliK : LinearIndependent F (fun i : Fin d => b ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) :=
      b.linearIndependent.comp (fun i : Fin d => ⟨i.val, lt_of_lt_of_le i.isLt hd⟩)
        (fun a c h => Fin.ext (by simpa using congrArg Fin.val h))
    exact hliK.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Submodule.span F (Set.range v), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (b ⟨i.val, lt_of_lt_of_le i.isLt hd⟩).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Row-augmentation helper: given `M : M(r × n, F)`, `d ≤ p` with `M.rank + d ≤ n`, there exists
`D : M(p × n, F)` with `(stackRows D M).rank = M.rank + d`. Moreover, if `v ∈ ker M` and
`M.rank + p < n`, we may simultaneously require `D *ᵥ v = 0` and `(stackRows D M).rank = M.rank + p`. -/
theorem exists_topRows_rank_add {F : Type*} [Field F] {p r n : ℕ}
    (M : Matrix (Fin r) (Fin n) F) {d : ℕ} (hdp : d ≤ p) (hdn : M.rank + d ≤ n) :
    ∃ D : Matrix (Fin p) (Fin n) F, (stackRows D M).rank = M.rank + d := by
  let K := LinearMap.ker M.mulVecLin
  have hKdim : Module.finrank F K = n - M.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    change Module.finrank F (LinearMap.ker M.mulVecLin) = n - M.rank
    omega
  -- Pick a `d`-dimensional subspace `S ≤ K`.
  have hdK : d ≤ Module.finrank F K := by omega
  obtain ⟨S, hSK, hSdim⟩ := exists_le_finrank_eq K hdK
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let projS : (Fin n → F) →ₗ[F] S := Submodule.projectionOnto S T hST
  let eS : S ≃ₗ[F] (Fin d → F) := LinearEquiv.ofFinrankEq S (Fin d → F) (by
    rw [hSdim, Module.finrank_pi, Fintype.card_fin])
  let embP : (Fin d → F) →ₗ[F] (Fin p → F) :=
    { toFun := fun y i => if h : i.val < d then y ⟨i.val, h⟩ else 0
      map_add' := fun a b => by ext i; by_cases h : i.val < d <;> simp [h]
      map_smul' := fun c a => by ext i; by_cases h : i.val < d <;> simp [h] }
  let L : (Fin n → F) →ₗ[F] (Fin p → F) := embP.comp (eS.toLinearMap.comp projS)
  let D : Matrix (Fin p) (Fin n) F := LinearMap.toMatrix' L
  refine ⟨D, ?_⟩
  have hkerD : LinearMap.ker D.mulVecLin = T := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · intro hx
      have h0 : eS (projS x) = 0 := by
        ext i
        have hi := congrFun hx ⟨i.val, lt_of_lt_of_le i.isLt hdp⟩
        simpa [embP, i.isLt] using hi
      have hp0 : projS x = 0 := eS.injective (by simpa using h0)
      have hx_mem := (Submodule.projectionOnto_apply_eq_zero_iff hST).mp hp0
      exact hx_mem
    · intro hxT
      have hp0 : projS x = 0 := Submodule.projectionOnto_apply_right hST ⟨x, hxT⟩
      simp [hp0]
  have hkerDM : LinearMap.ker (stackRows D M).mulVecLin = T ⊓ K := by
    rw [ker_stackRows, hkerD]
  -- Modular law: `S ≤ K` and `IsCompl S T` implies `K = S ⊔ (T ⊓ K)` and `S ⊓ (T ⊓ K) = ⊥`.
  have hsup : S ⊔ (T ⊓ K) = K := by
    apply le_antisymm (sup_le hSK inf_le_right)
    intro x hxK
    have hx : x ∈ S ⊔ T := by rw [hST.sup_eq_top]; trivial
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    have htK : t ∈ K := by
      have : t = (s + t) - s := by abel
      rw [this]; exact K.sub_mem hxK (hSK hs)
    exact Submodule.add_mem_sup hs ⟨ht, htK⟩
  have hinf : S ⊓ (T ⊓ K) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxT, -⟩
    have : x ∈ S ⊓ T := ⟨hxS, hxT⟩
    rwa [hST.inf_eq_bot] at this
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S (T ⊓ K)
  rw [hsup, hinf, finrank_bot, add_zero, hSdim] at hmod
  have hrn := LinearMap.finrank_range_add_finrank_ker (stackRows D M).mulVecLin
  rw [hkerDM, Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank F (LinearMap.range (stackRows D M).mulVecLin) = M.rank + d
  omega

/-- Pointed row-augmentation helper: if `v ∈ ker M` and `M.rank + p < n`, there exists
`D : M(p × n, F)` with `D *ᵥ v = 0` and `(stackRows D M).rank = M.rank + p`. -/
theorem exists_topRows_rank_add_mem_ker {F : Type*} [Field F] {p r n : ℕ}
    (M : Matrix (Fin r) (Fin n) F) {v : Fin n → F} (hv : v ∈ LinearMap.ker M.mulVecLin)
    (hpn : M.rank + p < n) :
    ∃ D : Matrix (Fin p) (Fin n) F,
      D.mulVec v = 0 ∧ (stackRows D M).rank = M.rank + p := by
  let K := LinearMap.ker M.mulVecLin
  have hKdim : Module.finrank F K = n - M.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    change Module.finrank F (LinearMap.ker M.mulVecLin) = n - M.rank
    omega
  -- Find `S ≤ K` of dim `p` disjoint from `span {v}` (inside `K`).
  let Vv : Submodule F K := Submodule.span F {(⟨v, hv⟩ : K)}
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl Vv
  have hVv_le : Module.finrank F Vv ≤ 1 := by
    by_cases hv0 : (⟨v, hv⟩ : K) = 0
    · rw [show Vv = Submodule.span F {(0 : K)} by simp [Vv, hv0],
        Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hv0]
  have hW'dim : p ≤ Module.finrank F W' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Vv W'
    rw [hW'.sup_eq_top, hW'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    omega
  obtain ⟨S', hS'W', hS'dim⟩ := exists_le_finrank_eq W' hW'dim
  let S : Submodule F (Fin n → F) := S'.map K.subtype
  have hSK : S ≤ K := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hSdim : Module.finrank F S = p := by
    rw [finrank_map_of_inj Subtype.val_injective, hS'dim]
  have hS_disj : S ⊓ Submodule.span F {v} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨⟨y, hyK⟩, hyS', rfl⟩, hySpan⟩
    rw [Submodule.mem_bot]
    change y ∈ Submodule.span F {v} at hySpan
    rw [Submodule.mem_span_singleton] at hySpan
    obtain ⟨c, hc⟩ := hySpan
    have hmemV : (⟨y, hyK⟩ : K) ∈ Vv := by
      rw [Submodule.mem_span_singleton]
      exact ⟨c, Subtype.ext hc⟩
    have hmemInf : (⟨y, hyK⟩ : K) ∈ Vv ⊓ W' := ⟨hmemV, hS'W' hyS'⟩
    rw [hW'.inf_eq_bot, Submodule.mem_bot] at hmemInf
    exact congrArg Subtype.val hmemInf
  -- Build a complement `T` of `S` in `F^n` containing `v`.
  obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl (S ⊔ Submodule.span F {v})
  let T : Submodule F (Fin n → F) := Submodule.span F {v} ⊔ U₀
  have hvT : v ∈ T := Submodule.mem_sup_left (Submodule.subset_span rfl)
  have hST : IsCompl S T := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxS, hxT⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxT
      have hb_in : b ∈ (S ⊔ Submodule.span F {v}) ⊓ U₀ := by
        refine ⟨?_, hb⟩
        have hb_eq : b = (a + b) - a := by abel
        rw [hb_eq]
        exact (S ⊔ Submodule.span F {v}).sub_mem (Submodule.mem_sup_left hxS)
          (Submodule.mem_sup_right ha)
      rw [hU₀.inf_eq_bot, Submodule.mem_bot] at hb_in
      subst hb_in
      rw [add_zero] at hxS ⊢
      have : a ∈ S ⊓ Submodule.span F {v} := ⟨hxS, ha⟩
      rwa [hS_disj] at this
    · rw [codisjoint_iff]
      show S ⊔ (Submodule.span F {v} ⊔ U₀) = ⊤
      rw [← sup_assoc, hU₀.sup_eq_top]
  let projS : (Fin n → F) →ₗ[F] S := Submodule.projectionOnto S T hST
  let eS : S ≃ₗ[F] (Fin p → F) := LinearEquiv.ofFinrankEq S (Fin p → F) (by
    rw [hSdim, Module.finrank_pi, Fintype.card_fin])
  let D : Matrix (Fin p) (Fin n) F := LinearMap.toMatrix' (eS.toLinearMap.comp projS)
  have hkerD : LinearMap.ker D.mulVecLin = T := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · intro hx
      have hp0 : projS x = 0 := eS.injective (by simpa using hx)
      exact (Submodule.projectionOnto_apply_eq_zero_iff hST).mp hp0
    · intro hxT
      have hp0 : projS x = 0 := Submodule.projectionOnto_apply_right hST ⟨x, hxT⟩
      simp [hp0]
  have hDv : D.mulVec v = 0 := by
    have : v ∈ LinearMap.ker D.mulVecLin := hkerD.symm ▸ hvT
    exact this
  have hkerDM : LinearMap.ker (stackRows D M).mulVecLin = T ⊓ K := by
    rw [ker_stackRows, hkerD]
  have hsup : S ⊔ (T ⊓ K) = K := by
    apply le_antisymm (sup_le hSK inf_le_right)
    intro x hxK
    have hx : x ∈ S ⊔ T := by rw [hST.sup_eq_top]; trivial
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    have htK : t ∈ K := by
      have : t = (s + t) - s := by abel
      rw [this]; exact K.sub_mem hxK (hSK hs)
    exact Submodule.add_mem_sup hs ⟨ht, htK⟩
  have hinf : S ⊓ (T ⊓ K) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxT, -⟩
    have : x ∈ S ⊓ T := ⟨hxS, hxT⟩
    rwa [hST.inf_eq_bot] at this
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S (T ⊓ K)
  rw [hsup, hinf, finrank_bot, add_zero, hSdim] at hmod
  have hrn := LinearMap.finrank_range_add_finrank_ker (stackRows D M).mulVecLin
  rw [hkerDM, Module.finrank_pi, Fintype.card_fin] at hrn
  refine ⟨D, hDv, ?_⟩
  change Module.finrank F (LinearMap.range (stackRows D M).mulVecLin) = M.rank + p
  omega

/-- Modular row-extension space `rowPadFree p t 𝒬 ≤ M((p + r) × (s + t), F)`: all matrices
`[[D₁, D₂], [Q, 0]]` with top `p` rows free, bottom-left `r × s` block `Q ∈ 𝒬`, and bottom-right
`r × t` block `0`. -/
def rowPadFree {F : Type*} [Field F] {r s : ℕ} (p t : ℕ) (𝒬 : RectMatSpace F r s) :
    RectMatSpace F (p + r) (s + t) where
  carrier := { M | ∃ (D : Matrix (Fin p) (Fin (s + t)) F) (Q : Matrix (Fin r) (Fin s) F),
    Q ∈ 𝒬 ∧ M = stackRows D (padRightZero t Q) }
  add_mem' := by
    rintro _ _ ⟨D₁, Q₁, hQ₁, rfl⟩ ⟨D₂, Q₂, hQ₂, rfl⟩
    refine ⟨D₁ + D₂, Q₁ + Q₂, 𝒬.add_mem hQ₁ hQ₂, ?_⟩
    ext i j
    by_cases hi : i.val < p
    · simp [stackRows, hi]
    · by_cases hj : j.val < s <;> simp [stackRows, padRightZero, hi, hj]
  zero_mem' := ⟨0, 0, 𝒬.zero_mem, by
    ext i j
    by_cases hi : i.val < p
    · simp [stackRows]
    · by_cases hj : j.val < s <;> simp [stackRows, padRightZero]⟩
  smul_mem' := by
    rintro c _ ⟨D, Q, hQ, rfl⟩
    refine ⟨c • D, c • Q, 𝒬.smul_mem c hQ, ?_⟩
    ext i j
    by_cases hi : i.val < p
    · simp [stackRows, hi]
    · by_cases hj : j.val < s <;> simp [stackRows, padRightZero, hi, hj]

/-- **(L1) Space Rank of `rowPadFree`:** Under `p + spaceRank 𝒬 ≤ s + t`,
`spaceRank (rowPadFree p t 𝒬) = p + spaceRank 𝒬`. -/
theorem spaceRank_rowPadFree {F : Type*} [Field F] {r s p t : ℕ}
    {𝒬 : RectMatSpace F r s} (hbound : p + spaceRank 𝒬 ≤ s + t) :
    spaceRank (rowPadFree p t 𝒬) = p + spaceRank 𝒬 := by
  apply le_antisymm
  · rw [spaceRank_le_iff]
    rintro _ ⟨D, Q, hQ, rfl⟩
    calc (stackRows D (padRightZero t Q)).rank ≤ p + (padRightZero t Q).rank :=
          rank_stackRows_le _ _
      _ = p + Q.rank := by rw [rank_padRightZero]
      _ ≤ p + spaceRank 𝒬 := Nat.add_le_add_left (rank_le_spaceRank hQ) p
  · obtain ⟨Q, hQ, hrQ⟩ := exists_mem_rank_eq_spaceRank 𝒬
    have hle : (padRightZero t Q).rank + p ≤ s + t := by
      rw [rank_padRightZero, hrQ]; omega
    obtain ⟨D, hD⟩ := exists_topRows_rank_add (padRightZero t Q) le_rfl hle
    have hmem : stackRows D (padRightZero t Q) ∈ rowPadFree p t 𝒬 := ⟨D, Q, hQ, rfl⟩
    have hr := rank_le_spaceRank hmem
    rw [hD, rank_padRightZero, hrQ] at hr
    omega

/-- **(L2) Rank-Criticality Preservation under `rowPadFree` (Handles `r = 0` Cleanly):**
If `p + spaceRank 𝒬 < s + t`, `IsRankCritical 𝒬`, and `IsRowPrimitive 𝒬`, then
`IsRankCritical (rowPadFree p t 𝒬)`. -/
theorem isRankCritical_rowPadFree {F : Type*} [Field F] {r s p t : ℕ}
    {𝒬 : RectMatSpace F r s} (hbound : p + spaceRank 𝒬 < s + t)
    (hrc : IsRankCritical 𝒬) (hrow : IsRowPrimitive 𝒬) :
    IsRankCritical (rowPadFree p t 𝒬) := by
  rw [isRankCritical_iff_forall_not_mem]
  intro C hCnot
  rw [spaceRank_rowPadFree (by omega)]
  -- Subtract the top `p` rows of `C` (which lie in `rowPadFree p t 𝒬`).
  let D_C : Matrix (Fin p) (Fin (s + t)) F := Matrix.of fun i j => C ⟨i.val, by omega⟩ j
  let C1 : Matrix (Fin r) (Fin s) F := Matrix.of fun i j => C ⟨p + i.val, by omega⟩ ⟨j.val, by omega⟩
  let C2 : Matrix (Fin r) (Fin t) F := Matrix.of fun i j => C ⟨p + i.val, by omega⟩ ⟨s + j.val, by omega⟩
  let Cbot : Matrix (Fin r) (Fin (s + t)) F := Matrix.of fun i j => C ⟨p + i.val, by omega⟩ j
  have hC_eq : C = stackRows D_C Cbot := by
    ext i j
    by_cases hi : i.val < p
    · simp [stackRows, D_C, hi]
    · have hsub : p + (i.val - p) = i.val := by omega
      simp [stackRows, Cbot, hi, hsub]
  have hDC_mem : stackRows D_C (padRightZero t (0 : Matrix (Fin r) (Fin s) F)) ∈ rowPadFree p t 𝒬 :=
    ⟨D_C, 0, 𝒬.zero_mem, rfl⟩
  let C0 : Matrix (Fin (p + r)) (Fin (s + t)) F := stackRows 0 Cbot
  have hC0_mem : C0 ∈ rowPadFree p t 𝒬 ⊔ Submodule.span F {C} := by
    have hdiff : C0 = C - stackRows D_C (padRightZero t 0) := by
      have hp0 : padRightZero t (0 : Matrix (Fin r) (Fin s) F) = 0 := map_zero _
      rw [hp0]
      ext i j
      by_cases hi : i.val < p
      · simp [C0, stackRows, D_C, hi]
      · have hsub : p + (i.val - p) = i.val := by omega
        simp [C0, stackRows, Cbot, hi, hsub]
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left hDC_mem)
  -- Helper: if some matrix `M : M(r × (s + t), F)` satisfies `stackRows 0 M ∈ ℳ'` and
  -- `M.rank ≥ spaceRank 𝒬 + 1`, then `spaceRank ℳ' > p + spaceRank 𝒬`.
  have hboost : ∀ M : Matrix (Fin r) (Fin (s + t)) F,
      (∀ D : Matrix (Fin p) (Fin (s + t)) F,
        stackRows D M ∈ rowPadFree p t 𝒬 ⊔ Submodule.span F {C}) →
      spaceRank 𝒬 + 1 ≤ M.rank →
      p + spaceRank 𝒬 < spaceRank (rowPadFree p t 𝒬 ⊔ Submodule.span F {C}) := by
    intro M hMall hMrank
    by_cases hhigh : p + spaceRank 𝒬 + 1 ≤ M.rank
    · have hmem := hMall 0
      have hge : M.rank ≤ (stackRows (0 : Matrix (Fin p) (Fin (s + t)) F) M).rank := by
        have hsub : (stackRows (0 : Matrix (Fin p) (Fin (s + t)) F) M).submatrix
            (fun i : Fin r => (⟨p + i.val, by omega⟩ : Fin (p + r))) id = M := by
          ext i j
          have hnot : ¬ (p + i.val < p) := by omega
          simp [stackRows, hnot]
        have hle := Matrix.rank_submatrix_le
          (stackRows (0 : Matrix (Fin p) (Fin (s + t)) F) M)
          (fun i : Fin r => (⟨p + i.val, by omega⟩ : Fin (p + r))) id
        rwa [hsub] at hle
      have hr := rank_le_spaceRank hmem
      omega
    · set d := (p + spaceRank 𝒬 + 1) - M.rank
      have hdp : d ≤ p := by omega
      have hdn : M.rank + d ≤ s + t := by omega
      obtain ⟨D, hD⟩ := exists_topRows_rank_add M hdp hdn
      have hr := rank_le_spaceRank (hMall D)
      omega
  by_cases hC1 : C1 ∈ 𝒬
  · -- Subtract `stackRows 0 (padRightZero t C1) ∈ rowPadFree p t 𝒬` to expose `C2 ≠ 0`.
    have hC2_ne : C2 ≠ 0 := by
      intro hC20
      apply hCnot
      refine ⟨D_C, C1, hC1, ?_⟩
      ext i j
      by_cases hi : i.val < p
      · simp [stackRows, D_C, hi]
      · by_cases hj : j.val < s
        · have hsub : p + (i.val - p) = i.val := by omega
          simp [stackRows, padRightZero, C1, hi, hj, hsub]
        · have h0 := congrFun (congrFun hC20 ⟨i.val - p, by omega⟩) ⟨j.val - s, by omega⟩
          have hsub1 : p + (i.val - p) = i.val := by omega
          have hsub2 : s + (j.val - s) = j.val := by omega
          simp only [stackRows, padRightZero, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
            hi, hj, ↓reduceDIte]
          simpa [C2, hsub1, hsub2] using h0
    -- Pick a nonzero column `w = C2.col j₀`.
    have hex : ∃ (i₀ : Fin r) (j₀ : Fin t), C2 i₀ j₀ ≠ 0 := by
      by_contra h; push Not at h; apply hC2_ne; ext i j; exact h i j
    obtain ⟨i₀, j₀, hne⟩ := hex
    let w : Fin r → F := fun i => C2 i j₀
    have hw_ne : w ≠ 0 := fun h0 => hne (congrFun h0 i₀)
    have hw_not_common : w ∉ commonRegImg 𝒬 := by
      rw [hrow, Submodule.mem_bot]; exact hw_ne
    rw [mem_commonRegImg_iff] at hw_not_common
    push Not at hw_not_common
    obtain ⟨Q, hQreg, hw_not_range⟩ := hw_not_common
    let Cbot' : Matrix (Fin r) (Fin (s + t)) F := Cbot - padRightZero t C1
    let M : Matrix (Fin r) (Fin (s + t)) F := padRightZero t Q + Cbot'
    have hMall : ∀ D, stackRows D M ∈ rowPadFree p t 𝒬 ⊔ Submodule.span F {C} := by
      intro D
      have hEq : stackRows D M =
          stackRows D (padRightZero t (Q - C1)) + C0 := by
        ext i j
        by_cases hi : i.val < p
        · simp [stackRows, C0, hi]
        · by_cases hj : j.val < s
          · simp [stackRows, C0, M, Cbot', padRightZero, hi, hj]; ring
          · simp [stackRows, C0, M, Cbot', padRightZero, hi, hj]
      rw [hEq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨D, Q - C1, 𝒬.sub_mem hQreg.1 hC1, rfl⟩) hC0_mem
    have hMrank : spaceRank 𝒬 + 1 ≤ M.rank := by
      -- `range M` contains `range Q` AND the column `w = M *ᵥ e_{s + j₀} ∉ range Q`.
      have hsubQ : LinearMap.range Q.mulVecLin ≤ LinearMap.range M.mulVecLin := by
        rintro _ ⟨x, rfl⟩
        refine ⟨fun j => if hj : j.val < s then x ⟨j.val, hj⟩ else 0, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
          have hnot : ¬ (j.val < s) := by omega
          simp [hnot])]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [M, Cbot', Cbot, C1, padRightZero, j.isLt]
      have hw_mem : w ∈ LinearMap.range M.mulVecLin := by
        refine ⟨Pi.single ⟨s + j₀.val, by omega⟩ 1, ?_⟩
        ext i
        have hnot : ¬ (s + j₀.val < s) := by omega
        simp [Matrix.mulVec_single, Matrix.col_apply, M, Cbot', Cbot, C2, padRightZero, hnot, w]
      have hlt : LinearMap.range Q.mulVecLin < LinearMap.range M.mulVecLin :=
        lt_of_le_of_ne hsubQ fun hEq => hw_not_range (hEq ▸ hw_mem)
      have hflt := Submodule.finrank_lt_finrank_of_lt hlt
      have hrQ : Q.rank = spaceRank 𝒬 := hQreg.2
      change spaceRank 𝒬 + 1 ≤ Module.finrank F (LinearMap.range M.mulVecLin)
      have : Q.rank = Module.finrank F (LinearMap.range Q.mulVecLin) := rfl
      omega
    exact hboost M hMall hMrank
  · -- `C1 ∉ 𝒬`: by `IsRankCritical 𝒬`, pick `Q + α • C1` of rank `≥ spaceRank 𝒬 + 1`.
    have hgt := (isRankCritical_iff_forall_not_mem 𝒬).mp hrc C1 hC1
    obtain ⟨Q₀, hQ₀_mem, hQ₀_rank⟩ := exists_mem_rank_eq_spaceRank (𝒬 ⊔ Submodule.span F {C1})
    obtain ⟨Q, hQ, S₀, hS₀, rfl⟩ := Submodule.mem_sup.mp hQ₀_mem
    rw [Submodule.mem_span_singleton] at hS₀
    obtain ⟨α, rfl⟩ := hS₀
    let M : Matrix (Fin r) (Fin (s + t)) F := padRightZero t Q + α • Cbot
    have hMall : ∀ D, stackRows D M ∈ rowPadFree p t 𝒬 ⊔ Submodule.span F {C} := by
      intro D
      have hEq : stackRows D M = stackRows D (padRightZero t Q) + α • C0 := by
        ext i j
        by_cases hi : i.val < p <;> simp [stackRows, C0, M, hi]
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨D, Q, hQ, rfl⟩) (Submodule.smul_mem _ α hC0_mem)
    have hMrank : spaceRank 𝒬 + 1 ≤ M.rank := by
      have hsub : Q + α • C1 = M.submatrix id (fun j : Fin s => ⟨j.val, by omega⟩) := by
        ext i j; simp [M, Cbot, C1, padRightZero, j.isLt]
      have hle : (Q + α • C1).rank ≤ M.rank := by
        rw [hsub]; exact Matrix.rank_submatrix_le M id _
      omega
    exact hboost M hMall hMrank

/-- **(L3) Column-Primitivity Preservation under `rowPadFree` (Handles `r = 0` Cleanly):**
If `p + spaceRank 𝒬 < s + t` and `IsColPrimitive 𝒬`, then `IsColPrimitive (rowPadFree p t 𝒬)`. -/
theorem isColPrimitive_rowPadFree {F : Type*} [Field F] {r s p t : ℕ}
    {𝒬 : RectMatSpace F r s} (hbound : p + spaceRank 𝒬 < s + t)
    (hcol : IsColPrimitive 𝒬) :
    IsColPrimitive (rowPadFree p t 𝒬) := by
  have hsp := spaceRank_rowPadFree (𝒬 := 𝒬) (p := p) (t := t) (by omega)
  -- First show every `v ∈ ker (padRightZero t Q)` (for `Q ∈ regSet 𝒬`) lies in `spanRegKer`.
  have hker_sub : ∀ Q ∈ regSet 𝒬,
      LinearMap.ker (padRightZero t Q).mulVecLin ≤ spanRegKer (rowPadFree p t 𝒬) := by
    intro Q hQ v hv
    have hpn : (padRightZero t Q).rank + p < s + t := by
      rw [rank_padRightZero, hQ.2]; omega
    obtain ⟨D, hDv, hDrank⟩ := exists_topRows_rank_add_mem_ker (padRightZero t Q) hv hpn
    have hMreg : stackRows D (padRightZero t Q) ∈ regSet (rowPadFree p t 𝒬) := by
      refine ⟨⟨D, Q, hQ.1, rfl⟩, ?_⟩
      rw [hDrank, rank_padRightZero, hQ.2, hsp]
      omega
    refine le_iSup (fun B : regSet (rowPadFree p t 𝒬) => LinearMap.ker B.1.mulVecLin)
      ⟨stackRows D (padRightZero t Q), hMreg⟩ ?_
    rw [ker_stackRows]
    exact ⟨hDv, hv⟩
  -- Now prove `spanRegKer (rowPadFree p t 𝒬) = ⊤`.
  rw [IsColPrimitive, eq_top_iff]
  intro x _
  -- Split `x = x_head + x_tail` (`s` first coords and `t` last coords).
  let xS : Fin s → F := fun j => x ⟨j.val, by omega⟩
  let xHead : Fin (s + t) → F := fun j => if hj : j.val < s then x j else 0
  let xTail : Fin (s + t) → F := fun j => if j.val < s then 0 else x j
  have hx_eq : x = xHead + xTail := by ext j; by_cases hj : j.val < s <;> simp [xHead, xTail, hj]
  rw [hx_eq]
  apply Submodule.add_mem
  · -- `xS ∈ spanRegKer 𝒬 = ⊤`, lift via `embS : (Fin s → F) →ₗ (Fin (s + t) → F)`.
    let embS : (Fin s → F) →ₗ[F] (Fin (s + t) → F) :=
      { toFun := fun v j => if hj : j.val < s then v ⟨j.val, hj⟩ else 0
        map_add' := fun a b => by ext j; by_cases hj : j.val < s <;> simp [hj]
        map_smul' := fun c a => by ext j; by_cases hj : j.val < s <;> simp [hj] }
    have hmap : (spanRegKer 𝒬).map embS ≤ spanRegKer (rowPadFree p t 𝒬) := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun ⟨Q, hQ⟩ => ?_
      intro v hv
      refine hker_sub Q hQ ?_
      rw [LinearMap.mem_ker]
      ext i
      have hi0 := congrFun (LinearMap.mem_ker.mp hv) i
      simp only [Pi.zero_apply] at hi0 ⊢
      rw [← hi0]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padRightZero, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply, embS]
      rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
        have hnot : ¬ (j.val < s) := by omega
        simp [hnot])]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    have hxS_mem : xS ∈ spanRegKer 𝒬 := by rw [hcol]; trivial
    have hEq : embS xS = xHead := by ext j; by_cases hj : j.val < s <;> simp [embS, xS, xHead, hj]
    rw [← hEq]
    exact hmap ⟨xS, hxS_mem, rfl⟩
  · -- `xTail ∈ ker (padRightZero t Q)` for any `Q ∈ regSet 𝒬`.
    obtain ⟨Q, hQ⟩ := regSet_nonempty 𝒬
    refine hker_sub Q hQ ?_
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padRightZero, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val < s <;> simp [xTail, hj]

/-- Range identity for regular elements of `rowPadFree`: if `M = stackRows D (padRightZero t Q)`
has `M ∈ regSet (rowPadFree p t 𝒬)`, then `Q ∈ regSet 𝒬` and
`y ∈ range M ↔ (fun i => y ⟨p + i.val, _⟩) ∈ range Q`. -/
theorem rowPadFree_reg_range {F : Type*} [Field F] {r s p t : ℕ}
    {𝒬 : RectMatSpace F r s} (hbound : p + spaceRank 𝒬 ≤ s + t)
    {D : Matrix (Fin p) (Fin (s + t)) F} {Q : Matrix (Fin r) (Fin s) F}
    (hQ : Q ∈ 𝒬) (hreg : stackRows D (padRightZero t Q) ∈ regSet (rowPadFree p t 𝒬)) :
    Q ∈ regSet 𝒬 ∧
    ∀ y : Fin (p + r) → F,
      y ∈ LinearMap.range (stackRows D (padRightZero t Q)).mulVecLin ↔
        (fun i : Fin r => y ⟨p + i.val, by omega⟩) ∈ LinearMap.range Q.mulVecLin := by
  have hsp := spaceRank_rowPadFree (𝒬 := 𝒬) (p := p) (t := t) hbound
  have hMrank : (stackRows D (padRightZero t Q)).rank = p + spaceRank 𝒬 := hreg.2.trans hsp
  have hle1 := rank_stackRows_le D (padRightZero t Q)
  rw [rank_padRightZero] at hle1
  have hle2 := rank_le_spaceRank hQ
  have hQrank : Q.rank = spaceRank 𝒬 := by omega
  let S : Submodule F (Fin (p + r) → F) :=
    { carrier := { y | (fun i : Fin r => y ⟨p + i.val, by omega⟩) ∈ LinearMap.range Q.mulVecLin }
      add_mem' := fun {a b} ha hb => (LinearMap.range Q.mulVecLin).add_mem ha hb
      zero_mem' := (LinearMap.range Q.mulVecLin).zero_mem
      smul_mem' := fun c {a} ha => (LinearMap.range Q.mulVecLin).smul_mem c ha }
  have hsub : LinearMap.range (stackRows D (padRightZero t Q)).mulVecLin ≤ S := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun j => x ⟨j.val, by omega⟩, ?_⟩
    ext i
    have hnot : ¬ (p + i.val < p) := by omega
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stackRows, padRightZero,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hnot, ↓reduceDIte]
    symm
    rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
      have hnotj : ¬ (j.val < s) := by omega
      simp [hnotj])]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsubi : p + i.val - p = i.val := by omega
    simp [j.isLt, hsubi]
  -- `S ≃ₗ (Fin p → F) × LinearMap.range Q.mulVecLin`, so `finrank S = p + Q.rank`.
  let eS : S ≃ₗ[F] (Fin p → F) × LinearMap.range Q.mulVecLin :=
    { toFun := fun y => (fun i => y.1 ⟨i.val, by omega⟩,
        ⟨fun i => y.1 ⟨p + i.val, by omega⟩, y.2⟩)
      invFun := fun ⟨u, ⟨w, hw⟩⟩ =>
        ⟨fun i => if hi : i.val < p then u ⟨i.val, hi⟩ else w ⟨i.val - p, by omega⟩, by
          change (fun i : Fin r =>
              if hi : p + i.val < p then u ⟨p + i.val, hi⟩ else w ⟨p + i.val - p, by omega⟩) ∈
            LinearMap.range Q.mulVecLin
          have : (fun i : Fin r =>
              if hi : p + i.val < p then u ⟨p + i.val, hi⟩ else w ⟨p + i.val - p, by omega⟩) = w := by
            ext i
            have hnot : ¬ (p + i.val < p) := by omega
            have hsubi : p + i.val - p = i.val := by omega
            simp [hnot, hsubi]
          rw [this]; exact hw⟩
      left_inv := fun y => by
        apply Subtype.ext; ext i
        by_cases hi : i.val < p
        · simp [hi]
        · have hsubi : p + (i.val - p) = i.val := by omega
          simp [hi, hsubi]
      right_inv := fun ⟨u, ⟨w, hw⟩⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (p + i.val < p) := by omega
          have hsubi : p + i.val - p = i.val := by omega
          simp [hnot, hsubi]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSdim : Module.finrank F S = p + Q.rank := by
    rw [eS.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    rfl
  have hEq : LinearMap.range (stackRows D (padRightZero t Q)).mulVecLin = S :=
    Submodule.eq_of_le_of_finrank_eq hsub (by
      change (stackRows D (padRightZero t Q)).rank = Module.finrank F S
      rw [hMrank, hSdim, hQrank])
  exact ⟨⟨hQ, hQrank⟩, fun y => by rw [hEq]; rfl⟩

/-- **(L4) Field-Free `RND` Preservation under `rowPadFree` (Works Over EVERY `[Field F]`!):**
If `p + spaceRank 𝒬 < s + t`, `RND 𝒬 = 𝒬`, and `IsRowPrimitive 𝒬`, then
`RND (rowPadFree p t 𝒬) = rowPadFree p t 𝒬`. -/
theorem rnd_rowPadFree_eq {F : Type*} [Field F] {r s p t : ℕ}
    {𝒬 : RectMatSpace F r s} (hbound : p + spaceRank 𝒬 < s + t)
    (hrnd : RND 𝒬 = 𝒬) (hrow : IsRowPrimitive 𝒬) :
    RND (rowPadFree p t 𝒬) = rowPadFree p t 𝒬 := by
  have hsp := spaceRank_rowPadFree (𝒬 := 𝒬) (p := p) (t := t) (by omega)
  apply le_antisymm
  · intro C hC
    rw [mem_RND_iff] at hC
    let D_C : Matrix (Fin p) (Fin (s + t)) F := Matrix.of fun i j => C ⟨i.val, by omega⟩ j
    let C1 : Matrix (Fin r) (Fin s) F := Matrix.of fun i j => C ⟨p + i.val, by omega⟩ ⟨j.val, by omega⟩
    let C2 : Matrix (Fin r) (Fin t) F := Matrix.of fun i j => C ⟨p + i.val, by omega⟩ ⟨s + j.val, by omega⟩
    have hbot_mem : ∀ Q ∈ regSet 𝒬, ∀ (v₁ : Fin s → F) (v₂ : Fin t → F),
        Q.mulVec v₁ = 0 →
        C1.mulVec v₁ + C2.mulVec v₂ ∈ LinearMap.range Q.mulVecLin := by
      intro Q hQ v₁ v₂ hv₁
      let v : Fin (s + t) → F := fun j =>
        if hj : j.val < s then v₁ ⟨j.val, hj⟩ else v₂ ⟨j.val - s, by omega⟩
      have hv_ker : v ∈ LinearMap.ker (padRightZero t Q).mulVecLin := by
        rw [LinearMap.mem_ker]
        ext i
        have hi0 := congrFun hv₁ i
        rw [← hi0]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padRightZero,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
          have hnot : ¬ (j.val < s) := by omega
          simp [hnot])]
        refine Finset.sum_congr rfl fun j _ => by simp [v, j.isLt]
      have hpn : (padRightZero t Q).rank + p < s + t := by
        rw [rank_padRightZero, hQ.2]; omega
      obtain ⟨D, hDv, hDrank⟩ := exists_topRows_rank_add_mem_ker (padRightZero t Q) hv_ker hpn
      have hMreg : stackRows D (padRightZero t Q) ∈ regSet (rowPadFree p t 𝒬) := by
        refine ⟨⟨D, Q, hQ.1, rfl⟩, ?_⟩
        rw [hDrank, rank_padRightZero, hQ.2, hsp]; omega
      have hvM : v ∈ LinearMap.ker (stackRows D (padRightZero t Q)).mulVecLin := by
        rw [ker_stackRows]; exact ⟨hDv, hv_ker⟩
      have hCv := hC (stackRows D (padRightZero t Q)) hMreg v hvM
      have hrange := (rowPadFree_reg_range (by omega) hQ.1 hMreg).2 (C.mulVec v)
      have hCv_bot := hrange.mp hCv
      have hEq : (fun i : Fin r => (C.mulVec v) ⟨p + i.val, by omega⟩) =
          C1.mulVec v₁ + C2.mulVec v₂ := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, C1, C2, Matrix.of_apply]
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [v, Fin.val_castAdd, j.isLt, ↓reduceDIte]
          rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ (s + j.val < s) := by omega
          have hsub : s + j.val - s = j.val := by omega
          simp only [v, Fin.val_natAdd, hnot, ↓reduceDIte, hsub]
          rfl
      rwa [← hEq]
    have hC1_mem : C1 ∈ 𝒬 := by
      rw [← hrnd, mem_RND_iff]
      intro Q hQ v₁ hv₁
      simpa using hbot_mem Q hQ v₁ 0 hv₁
    have hC2_zero : C2 = 0 := by
      ext i j
      have hcol_mem : C2.mulVec (Pi.single j 1) ∈ commonRegImg 𝒬 := by
        rw [mem_commonRegImg_iff]
        intro Q hQ
        simpa using hbot_mem Q hQ 0 (Pi.single j 1) (by simp)
      rw [hrow, Submodule.mem_bot] at hcol_mem
      have hi0 := congrFun hcol_mem i
      simpa [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_mul, mul_one] using hi0
    refine ⟨D_C, C1, hC1_mem, ?_⟩
    ext i j
    by_cases hi : i.val < p
    · simp [stackRows, D_C, hi]
    · by_cases hj : j.val < s
      · have hsub : p + (i.val - p) = i.val := by omega
        simp [stackRows, padRightZero, C1, hi, hj, hsub]
      · have h0 := congrFun (congrFun hC2_zero ⟨i.val - p, by omega⟩) ⟨j.val - s, by omega⟩
        have hsub1 : p + (i.val - p) = i.val := by omega
        have hsub2 : s + (j.val - s) = j.val := by omega
        simp only [stackRows, padRightZero, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
          hi, hj, ↓reduceDIte]
        simpa [C2, hsub1, hsub2] using h0
  · rintro _ ⟨D_C, Q', hQ', rfl⟩
    rw [mem_RND_iff]
    rintro _ hMreg v hv
    obtain ⟨D, Q, hQ, hMeq⟩ := hMreg.1
    subst hMeq
    have ⟨hQreg, hrange⟩ := rowPadFree_reg_range (by omega) hQ hMreg
    rw [hrange]
    have hv_bot : Q.mulVec (fun j => v ⟨j.val, by omega⟩) = 0 := by
      have hv_pad := (ker_stackRows D (padRightZero t Q) ▸ hv).2
      ext i
      have hi0 := congrFun (LinearMap.mem_ker.mp hv_pad) i
      rw [← hi0]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, padRightZero,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      symm
      rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
        have hnot : ¬ (j.val < s) := by omega
        simp [hnot])]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    have hQ'v : Q'.mulVec (fun j => v ⟨j.val, by omega⟩) ∈ LinearMap.range Q.mulVecLin := by
      have hQ'rnd : Q' ∈ RND 𝒬 := hrnd.symm ▸ hQ'
      exact mem_RND_iff.mp hQ'rnd Q hQreg _ hv_bot
    have hEq : (fun i : Fin r =>
        ((stackRows D_C (padRightZero t Q')).mulVec v) ⟨p + i.val, by omega⟩) =
        Q'.mulVec (fun j => v ⟨j.val, by omega⟩) := by
      ext i
      have hnot : ¬ (p + i.val < p) := by omega
      have hsubi : p + i.val - p = i.val := by omega
      simp only [Matrix.mulVec, dotProduct, stackRows, padRightZero, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply, hnot, ↓reduceDIte, hsubi]
      rw [sum_fin_slice (q := 0) (s := s) (by omega) _ (fun j hj => by
        have hnotj : ¬ (j.val < s) := by omega
        simp [hnotj])]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rwa [hEq]

/-- Dimension-cast reindexing helper: reindexing `Fin m₁ ≃ Fin m₂` and `Fin n₁ ≃ Fin n₂` preserves
`spaceRank`, `IsRankCritical`, and `RND`. -/
def spaceReindex {F : Type*} [CommRing F] {m₁ m₂ n₁ n₂ : ℕ}
    (em : Fin m₁ ≃ Fin m₂) (en : Fin n₁ ≃ Fin n₂) (𝒜 : RectMatSpace F m₁ n₁) :
    RectMatSpace F m₂ n₂ :=
  𝒜.map (Matrix.reindexLinearEquiv F F em en).toLinearMap

/-- `spaceReindex` preserves `IsRankCritical` and intertwines `RND`. -/
theorem spaceReindex_props {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (em : Fin m₁ ≃ Fin m₂) (en : Fin n₁ ≃ Fin n₂) (𝒜 : RectMatSpace F m₁ n₁) :
    spaceRank (spaceReindex em en 𝒜) = spaceRank 𝒜 ∧
    (IsRankCritical (spaceReindex em en 𝒜) ↔ IsRankCritical 𝒜) ∧
    RND (spaceReindex em en 𝒜) = spaceReindex em en (RND 𝒜) := by
  have hmem : ∀ (ℬ : RectMatSpace F m₁ n₁) B,
      B ∈ spaceReindex em en ℬ ↔ Matrix.reindex em.symm en.symm B ∈ ℬ := by
    intro ℬ B
    constructor
    · rintro ⟨A, hA, rfl⟩
      change Matrix.reindex em.symm en.symm (Matrix.reindex em en A) ∈ ℬ
      simpa using hA
    · intro hB
      exact ⟨Matrix.reindex em.symm en.symm B, hB, by simp [Matrix.reindexLinearEquiv]⟩
  have hsp : spaceRank (spaceReindex em en 𝒜) = spaceRank 𝒜 := by
    apply le_antisymm
    · rw [spaceRank_le_iff]
      rintro _ ⟨A, hA, rfl⟩
      change (Matrix.reindex em en A).rank ≤ spaceRank 𝒜
      rw [Matrix.rank_reindex]
      exact rank_le_spaceRank hA
    · rw [spaceRank_le_iff]
      intro A hA
      have hr := rank_le_spaceRank (𝒜 := spaceReindex em en 𝒜) ⟨A, hA, rfl⟩
      simpa [Matrix.reindexLinearEquiv, Matrix.rank_reindex] using hr
  have hrc : IsRankCritical (spaceReindex em en 𝒜) ↔ IsRankCritical 𝒜 := by
    have hsp_any : ∀ ℬ : RectMatSpace F m₁ n₁, spaceRank (spaceReindex em en ℬ) = spaceRank ℬ := by
      intro ℬ
      apply le_antisymm
      · rw [spaceRank_le_iff]; rintro _ ⟨A, hA, rfl⟩
        change (Matrix.reindex em en A).rank ≤ spaceRank ℬ
        rw [Matrix.rank_reindex]; exact rank_le_spaceRank hA
      · rw [spaceRank_le_iff]; intro A hA
        have hr := rank_le_spaceRank (𝒜 := spaceReindex em en ℬ) ⟨A, hA, rfl⟩
        simpa [Matrix.reindexLinearEquiv, Matrix.rank_reindex] using hr
    have hsymm : ∀ ℬ : RectMatSpace F m₁ n₁,
        spaceReindex em.symm en.symm (spaceReindex em en ℬ) = ℬ := by
      intro ℬ; ext A
      constructor
      · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; simpa [Matrix.reindexLinearEquiv] using hX
      · intro hA; exact ⟨Matrix.reindex em en A, ⟨A, hA, rfl⟩, by simp [Matrix.reindexLinearEquiv]⟩
    have hsymm2 : ∀ ℬ : RectMatSpace F m₂ n₂,
        spaceReindex em en (spaceReindex em.symm en.symm ℬ) = ℬ := by
      intro ℬ; ext A
      constructor
      · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; simpa [Matrix.reindexLinearEquiv] using hX
      · intro hA; exact ⟨Matrix.reindex em.symm en.symm A, ⟨A, hA, rfl⟩,
          by simp [Matrix.reindexLinearEquiv]⟩
    constructor
    · intro h ℬ hlt
      have hlt' : spaceReindex em en 𝒜 < spaceReindex em en ℬ :=
        lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq => hlt.ne (by
          have := congrArg (spaceReindex em.symm en.symm) heq; simpa [hsymm] using this)
      have := h (spaceReindex em en ℬ) hlt'
      rwa [hsp_any 𝒜, hsp_any ℬ] at this
    · intro h ℬ hlt
      have hlt' : 𝒜 < spaceReindex em.symm en.symm ℬ :=
        lt_of_le_of_ne (by
          have hm := Submodule.map_mono (f := (Matrix.reindexLinearEquiv F F em.symm en.symm).toLinearMap) hlt.le
          change spaceReindex em.symm en.symm (spaceReindex em en 𝒜) ≤ spaceReindex em.symm en.symm ℬ at hm
          rwa [hsymm] at hm)
          fun heq => hlt.ne (by
            have := congrArg (spaceReindex em en) heq; simpa [hsymm2] using this)
      have := h (spaceReindex em.symm en.symm ℬ) hlt'
      rw [← hsp_any 𝒜, ← hsp_any (spaceReindex em.symm en.symm ℬ), hsymm2] at this
      exact this
  have hmul : ∀ (A : Matrix (Fin m₁) (Fin n₁) F) (v : Fin n₁ → F),
      (Matrix.reindex em en A).mulVec (v ∘ en.symm) = (A.mulVec v) ∘ em.symm := by
    intro A v
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv en.symm _ _ fun j => rfl
  have hrnd : RND (spaceReindex em en 𝒜) = spaceReindex em en (RND 𝒜) := by
    ext B
    rw [hmem (RND 𝒜), mem_RND_iff, mem_RND_iff]
    constructor
    · intro hB A hA v hv
      have hA' : Matrix.reindex em en A ∈ regSet (spaceReindex em en 𝒜) :=
        ⟨⟨A, hA.1, rfl⟩, by rw [Matrix.rank_reindex, hA.2, hsp]⟩
      have hv' : v ∘ en.symm ∈ LinearMap.ker (Matrix.reindex em en A).mulVecLin := by
        have hv0 : A.mulVec v = 0 := LinearMap.mem_ker.mp hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul, hv0]; rfl
      obtain ⟨w, hw⟩ := hB (Matrix.reindex em en A) hA' (v ∘ en.symm) hv'
      refine ⟨w ∘ en, ?_⟩
      have h1 : (Matrix.reindex em en A).mulVec w = (A.mulVec (w ∘ en)) ∘ em.symm := by
        have := hmul A (w ∘ en)
        simpa [Function.comp_assoc] using this
      have h2 : B.mulVec (v ∘ en.symm) = ((Matrix.reindex em.symm en.symm B).mulVec v) ∘ em.symm := by
        have := hmul (Matrix.reindex em.symm en.symm B) v
        simpa using this
      rw [Matrix.mulVecLin_apply, h1, h2] at hw
      ext i
      simpa using congrFun hw (em i)
    · intro hB A' hA' w hw
      have hA : Matrix.reindex em.symm en.symm A' ∈ regSet 𝒜 :=
        ⟨(hmem 𝒜 A').mp hA'.1, by rw [Matrix.rank_reindex, hA'.2, hsp]⟩
      have hw' : w ∘ en ∈ LinearMap.ker (Matrix.reindex em.symm en.symm A').mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have h1 : A'.mulVec w = ((Matrix.reindex em.symm en.symm A').mulVec (w ∘ en)) ∘ em.symm := by
          have := hmul (Matrix.reindex em.symm en.symm A') (w ∘ en)
          simpa [Function.comp_assoc] using this
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, h1] at hw
        ext i; simpa using congrFun hw (em i)
      obtain ⟨u, hu⟩ := hB _ hA (w ∘ en) hw'
      refine ⟨u ∘ en.symm, ?_⟩
      have h1 : A'.mulVec (u ∘ en.symm) = ((Matrix.reindex em.symm en.symm A').mulVec u) ∘ em.symm := by
        have := hmul (Matrix.reindex em.symm en.symm A') u
        simpa using this
      have h2 : B.mulVec w = ((Matrix.reindex em.symm en.symm B).mulVec (w ∘ en)) ∘ em.symm := by
        have := hmul (Matrix.reindex em.symm en.symm B) (w ∘ en)
        simpa [Function.comp_assoc] using this
      rw [Matrix.mulVecLin_apply] at hu
      rw [Matrix.mulVecLin_apply, h1, h2, hu]
  exact ⟨hsp, hrc, hrnd⟩

/-- Exact two-step `rowPadFree` + transpose representation of `d.ℬ` whenever `(1)` `d.Bc = stdComp`
and `(3)` `d.ℬ = d.Bp ⊔ d.Bc`. -/
theorem decomp_eq_twoStep_rowPadFree {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (d : AtkinsonLloydDecomp 𝒜)
    (h1 : d.Bc = stdComp F m n d.p d.q) (h3 : d.ℬ = d.Bp ⊔ d.Bc) :
    let ℬur := rowPadFree d.p (n - d.q - d.s) d.Psp
    let ℬstep2 := spaceTranspose (rowPadFree d.q (m - d.p - d.r) (spaceTranspose ℬur))
    let em : Fin ((d.p + d.r) + (m - d.p - d.r)) ≃ Fin m :=
      finCongr (by have := d.hr; omega)
    let en : Fin (d.q + (d.s + (n - d.q - d.s))) ≃ Fin n :=
      finCongr (by have := d.hs; omega)
    d.ℬ = spaceReindex em en ℬstep2 := by
  intro ℬur ℬstep2 em en
  have hcomp_le : stdComp F m n d.p d.q ≤ d.ℬ := by
    rw [← h1, h3]; exact le_sup_right
  have hmem_ℬ : ∀ B : Matrix (Fin m) (Fin n) F,
      B ∈ d.ℬ ↔ ∃ P ∈ d.Psp, projCompl d.p d.q B = embedBlock d.p d.q d.hr d.hs P := by
    intro B
    constructor
    · intro hB
      have hmem : projCompl d.p d.q B ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
        rw [← d.hblock]; exact ⟨B, hB, rfl⟩
      obtain ⟨P, hP, hEq⟩ := hmem
      exact ⟨P, hP, hEq.symm⟩
    · rintro ⟨P, hP, hEq⟩
      have hBp : projCompl d.p d.q B ∈ d.Bp := by
        change projCompl d.p d.q B ∈ d.ℬ.map (projCompl d.p d.q)
        rw [d.hblock, hEq]
        exact ⟨P, hP, rfl⟩
      have hBc : projComp d.p d.q B ∈ stdComp F m n d.p d.q := by
        intro i j hi hj; simp [projComp, hi, hj]
      rw [← projComp_add_projCompl d.p d.q B, add_comm, h3]
      exact Submodule.add_mem_sup hBp (h1 ▸ hBc)
  ext B
  rw [hmem_ℬ]
  constructor
  · rintro ⟨P, hP, hEq⟩
    let D_ur : Matrix (Fin d.p) (Fin (d.s + (n - d.q - d.s))) F :=
      Matrix.of fun i j => B ⟨i.val, by have := d.hr; omega⟩ ⟨d.q + j.val, by have := d.hs; omega⟩
    let M_ur : Matrix (Fin (d.p + d.r)) (Fin (d.s + (n - d.q - d.s))) F :=
      stackRows D_ur (padRightZero (n - d.q - d.s) P)
    let D_left : Matrix (Fin d.q) (Fin ((d.p + d.r) + (m - d.p - d.r))) F :=
      Matrix.of fun j i => B ⟨i.val, by have := d.hr; omega⟩ ⟨j.val, by have := d.hs; omega⟩
    let M2T : Matrix (Fin (d.q + (d.s + (n - d.q - d.s)))) (Fin ((d.p + d.r) + (m - d.p - d.r))) F :=
      stackRows D_left (padRightZero (m - d.p - d.r) M_urᵀ)
    refine ⟨M2Tᵀ, ?_, ?_⟩
    · change M2Tᵀ ∈ spaceTranspose (rowPadFree d.q (m - d.p - d.r) (spaceTranspose ℬur))
      rw [mem_spaceTranspose_iff]
      refine ⟨D_left, M_urᵀ, (mem_spaceTranspose_iff ℬur M_urᵀ).mpr ⟨D_ur, P, hP, rfl⟩, rfl⟩
    · ext i j
      change M2T (en.symm j) (em.symm i) = B i j
      have hem : (em.symm i).val = i.val := rfl
      have hen : (en.symm j).val = j.val := rfl
      simp only [M2T, stackRows, padRightZero, M_ur, D_left, D_ur, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply, Matrix.transpose_apply, hem, hen]
      by_cases hj : j.val < d.q
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        by_cases hi : i.val < d.p + d.r
        · simp only [hi, ↓reduceDIte]
          by_cases hip : i.val < d.p
          · have hsub : d.q + (j.val - d.q) = j.val := by omega
            simp [hip, hsub]
          · have hij := congrFun (congrFun hEq i) j
            simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.of_apply] at hij
            split_ifs at hij ⊢ <;> first | exact hij.symm | omega
        · have hij := congrFun (congrFun hEq i) j
          simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.of_apply] at hij
          split_ifs at hij ⊢ <;> first | exact hij.symm | omega
  · rintro ⟨M2, hM2, rfl⟩
    change M2 ∈ spaceTranspose (rowPadFree d.q (m - d.p - d.r) (spaceTranspose ℬur)) at hM2
    rw [mem_spaceTranspose_iff] at hM2
    obtain ⟨D_left, M_urT, hM_urT, hM2T⟩ := hM2
    rw [mem_spaceTranspose_iff] at hM_urT
    obtain ⟨D_ur, P, hP, hM_ur⟩ := hM_urT
    refine ⟨P, hP, ?_⟩
    ext i j
    simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    by_cases h1' : d.p ≤ i.val ∧ d.q ≤ j.val
    · have hj_not : ¬ (j.val < d.q) := by omega
      have hip_not : ¬ (i.val < d.p) := by omega
      have hM2_ij := congrFun (congrFun hM2T (en.symm j)) (em.symm i)
      have hMur_ij : ∀ (hi : i.val < d.p + d.r),
          M_urT ⟨j.val - d.q, by have := d.hs; omega⟩ ⟨i.val, hi⟩ =
            (if hjs : j.val - d.q < d.s then P ⟨i.val - d.p, by omega⟩ ⟨j.val - d.q, hjs⟩ else 0) := by
        intro hi
        have h := congrFun (congrFun hM_ur ⟨i.val, hi⟩) ⟨j.val - d.q, by have := d.hs; omega⟩
        change M_urTᵀ ⟨i.val, hi⟩ ⟨j.val - d.q, by have := d.hs; omega⟩ = _
        simpa [stackRows, padRightZero, hip_not] using h
      split_ifs with h2c
      · have hi : i.val < d.p + d.r := h2c.2.1
        have hjs : j.val - d.q < d.s := by omega
        change M2ᵀ (en.symm j) (em.symm i) = _
        rw [hM2_ij]
        simpa [stackRows, padRightZero, em, en, finCongr, hj_not, hi, hjs] using hMur_ij hi
      · change M2ᵀ (en.symm j) (em.symm i) = 0
        rw [hM2_ij]
        by_cases hi : i.val < d.p + d.r
        · have hjs : ¬ (j.val - d.q < d.s) := by omega
          simpa [stackRows, padRightZero, em, en, finCongr, hj_not, hi, hjs] using hMur_ij hi
        · simp [stackRows, padRightZero, em, en, finCongr, hj_not, hi]
    · split_ifs <;> first | rfl | omega

/-- **Theorem 4 (Li–Qiao 2017 — Over Every Field `F`, with `IsSingular 𝒜` Guard and `r = 0` Boundary):**
Let `𝒜 ≤ M(m × n, F)` be a singular matrix space with Atkinson–Lloyd decomposition `d`. Then `𝒜` is
rank-critical if and only if:
(1) `d.Bc = stdComp F m n d.p d.q`,
(2) `IsRankCritical d.Psp`, and
(3) `d.ℬ = d.Bp ⊔ d.Bc` (an internal direct sum since `d.Bp ⊓ d.Bc = ⊥`). -/
theorem lq17_theorem4_rankCritical_decomp {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hsing : IsSingular 𝒜) (d : AtkinsonLloydDecomp 𝒜) :
    IsRankCritical 𝒜 ↔
      d.Bc = stdComp F m n d.p d.q ∧
      IsRankCritical d.Psp ∧
      (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥) := by
  obtain ⟨g, h, hEq⟩ := d.hequiv
  have hrc_iff : IsRankCritical 𝒜 ↔ IsRankCritical d.ℬ := by
    rw [← hEq, isRankCritical_spaceAct_iff]
  have hsp_ℬ : spaceRank d.ℬ = d.p + d.q + spaceRank d.Psp := by
    rw [← hEq, spaceRank_spaceAct, d.hrank]
  have hdisj : d.Bp ⊓ d.Bc = ⊥ := by
    have h1 : d.Bp ≤ stdCompCompl F m n d.p d.q := by
      rintro _ ⟨B, -, rfl⟩ i j hij
      have hnot : ¬ (d.p ≤ i.val ∧ d.q ≤ j.val) := by omega
      simp [projCompl, hnot]
    have h2 : d.Bc ≤ stdComp F m n d.p d.q := by
      rintro _ ⟨B, -, rfl⟩ i j hi hj
      simp [projComp, hi, hj]
    rw [eq_bot_iff]
    intro X ⟨hXp, hXc⟩
    have : X ∈ stdComp F m n d.p d.q ⊓ stdCompCompl F m n d.p d.q := ⟨h2 hXc, h1 hXp⟩
    rwa [(isCompl_stdComp_stdCompCompl F m n d.p d.q).inf_eq_bot] at this
  rw [hrc_iff]
  constructor
  · intro hrcℬ
    -- Step 1: `stdComp F m n d.p d.q ≤ d.ℬ`.
    have hcomp_le : stdComp F m n d.p d.q ≤ d.ℬ := by
      intro C hC
      by_contra hCnot
      have hgt := (isRankCritical_iff_forall_not_mem d.ℬ).mp hrcℬ C hCnot
      obtain ⟨X, hXmem, hXrank⟩ := exists_mem_rank_eq_spaceRank (d.ℬ ⊔ Submodule.span F {C})
      obtain ⟨B, hB, S₀, hS₀, rfl⟩ := Submodule.mem_sup.mp hXmem
      rw [Submodule.mem_span_singleton] at hS₀
      obtain ⟨α, rfl⟩ := hS₀
      have hprojC : projCompl d.p d.q C = 0 := by
        ext i j
        by_cases h : d.p ≤ i.val ∧ d.q ≤ j.val
        · simp [projCompl, h, hC i j h.1 h.2]
        · simp [projCompl, h]
      have hmemB : projCompl d.p d.q B ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
        rw [← d.hblock]; exact ⟨B, hB, rfl⟩
      obtain ⟨P, hP, hPeq⟩ := hmemB
      have hprojX : projCompl d.p d.q (B + α • C) = embedBlock d.p d.q d.hr d.hs P := by
        rw [map_add, map_smul, hprojC, smul_zero, add_zero, hPeq]
      have hceil := rank_le_p_add_q_add_block d.hr d.hs (B + α • C) P hprojX
      have hPr := rank_le_spaceRank hP
      omega
    have h1 : d.Bc = stdComp F m n d.p d.q := by
      apply le_antisymm
      · rintro _ ⟨B, -, rfl⟩ i j hi hj; simp [projComp, hi, hj]
      · intro C hC
        refine ⟨C, hcomp_le hC, ?_⟩
        ext i j
        by_cases h : d.p ≤ i.val ∧ d.q ≤ j.val
        · simp [projComp, h, hC i j h.1 h.2]
        · simp [projComp, h]
    have h3 : d.ℬ = d.Bp ⊔ d.Bc := by
      apply le_antisymm
      · intro B hB
        rw [← projComp_add_projCompl d.p d.q B, add_comm]
        exact Submodule.add_mem_sup ⟨B, hB, rfl⟩ ⟨B, hB, rfl⟩
      · refine sup_le ?_ (h1 ▸ hcomp_le)
        rintro _ ⟨B, hB, rfl⟩
        have hBc : projComp d.p d.q B ∈ d.ℬ := hcomp_le (by
          intro i j hi hj; simp [projComp, hi, hj])
        have hEq : projCompl d.p d.q B = B - projComp d.p d.q B := by
          have := projComp_add_projCompl d.p d.q B
          exact eq_sub_of_add_eq' this
        rw [hEq]
        exact d.ℬ.sub_mem hB hBc
    -- Step 2: `IsRankCritical d.Psp`.
    have h2 : IsRankCritical d.Psp := by
      rw [isRankCritical_iff_forall_not_mem]
      intro P' hP'not
      let C := embedBlock d.p d.q d.hr d.hs P'
      have hCnot : C ∉ d.ℬ := by
        intro hCmem
        have hmem : projCompl d.p d.q C ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
          rw [← d.hblock]; exact ⟨C, hCmem, rfl⟩
        rw [projCompl_embedBlock] at hmem
        obtain ⟨P, hP, hPeq⟩ := hmem
        have : P = P' := embedBlock_injective d.p d.q d.hr d.hs hPeq
        exact hP'not (this ▸ hP)
      have hgt := (isRankCritical_iff_forall_not_mem d.ℬ).mp hrcℬ C hCnot
      obtain ⟨X, hXmem, hXrank⟩ := exists_mem_rank_eq_spaceRank (d.ℬ ⊔ Submodule.span F {C})
      obtain ⟨B, hB, S₀, hS₀, rfl⟩ := Submodule.mem_sup.mp hXmem
      rw [Submodule.mem_span_singleton] at hS₀
      obtain ⟨α, rfl⟩ := hS₀
      have hmemB : projCompl d.p d.q B ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
        rw [← d.hblock]; exact ⟨B, hB, rfl⟩
      obtain ⟨P, hP, hPeq⟩ := hmemB
      have hprojX : projCompl d.p d.q (B + α • C) =
          embedBlock d.p d.q d.hr d.hs (P + α • P') := by
        rw [map_add, map_smul, projCompl_embedBlock, ← hPeq, map_add, map_smul]
      have hceil := rank_le_p_add_q_add_block d.hr d.hs (B + α • C) (P + α • P') hprojX
      have hP'mem : P + α • P' ∈ d.Psp ⊔ Submodule.span F {P'} :=
        Submodule.add_mem_sup hP (Submodule.smul_mem _ α (Submodule.subset_span rfl))
      have hPr := rank_le_spaceRank hP'mem
      omega
    exact ⟨h1, h2, h3, hdisj⟩
  · rintro ⟨h1, h2, h3, -⟩
    have htwo := decomp_eq_twoStep_rowPadFree d h1 h3
    rw [htwo]
    rw [(spaceReindex_props _ _ _).2.1, isRankCritical_spaceTranspose_iff]
    -- Apply `(L2)` and `(L3)` to `ℬ_ur := rowPadFree d.p (n - d.q - d.s) d.Psp`,
    -- then apply `(L2)` to `ℬ_urᵀ`!
    have hsing_val : d.p + d.q + spaceRank d.Psp < min m n := by
      unfold IsSingular at hsing; rw [d.hrank] at hsing; exact hsing
    have hb1 : d.p + spaceRank d.Psp < d.s + (n - d.q - d.s) := by
      have := d.hs; omega
    have hrc_ur : IsRankCritical (rowPadFree d.p (n - d.q - d.s) d.Psp) :=
      isRankCritical_rowPadFree hb1 h2 d.hprim.2.1
    have hcol_ur : IsColPrimitive (rowPadFree d.p (n - d.q - d.s) d.Psp) :=
      isColPrimitive_rowPadFree hb1 d.hprim.2.2
    have hsp_ur : spaceRank (rowPadFree d.p (n - d.q - d.s) d.Psp) = d.p + spaceRank d.Psp :=
      spaceRank_rowPadFree (by omega)
    have hb2 : d.q + spaceRank (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp)) <
        (d.p + d.r) + (m - d.p - d.r) := by
      rw [spaceRank_spaceTranspose, hsp_ur]
      have := d.hr; omega
    have hrc_urT : IsRankCritical (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp)) :=
      (isRankCritical_spaceTranspose_iff _).mpr hrc_ur
    have hrow_urT : IsRowPrimitive (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp)) :=
      (primitivity_spaceTranspose_iff _).1.mpr hcol_ur
    exact isRankCritical_rowPadFree hb2 hrc_urT hrow_urT

/-- Section 1.2 observation (Draisma Example 10): a compression matrix space of parameter `(p, q)`
(`p + q < min m n`) is rank-critical if and only if it equals a maximal compression space
`maxCompSpace U V` (with `dim U = p, n - dim V = q`). -/
theorem isRankCritical_compression_iff {F : Type*} [Field F] {m n p q : ℕ}
    {𝒜 : RectMatSpace F m n} (hcomp : IsCompressionSpace 𝒜 p q) :
    IsRankCritical 𝒜 ↔
      ∃ (U : Submodule F (Fin m → F)) (V : Submodule F (Fin n → F)),
        Module.finrank F U = p ∧ Module.finrank F V + q = n ∧ 𝒜 = maxCompSpace U V := by
  obtain ⟨hpq, hrank, U, V, hU, hV, hle⟩ := hcomp
  have hmax_rank : spaceRank (maxCompSpace U V) = p + q := by
    have hsub : n - Module.finrank F V = q := by omega
    rw [spaceRank_maxCompSpace U V (by omega), hU, hsub]
  constructor
  · intro hrc
    refine ⟨U, V, hU, hV, ?_⟩
    by_contra hne
    have hlt : 𝒜 < maxCompSpace U V := lt_of_le_of_ne hle hne
    have hgt := hrc (maxCompSpace U V) hlt
    omega
  · rintro ⟨U', V', hU', hV', rfl⟩
    obtain ⟨g, h, hact⟩ := exists_spaceAct_maxCompSpace_eq_stdComp U' V' hU' hV'
    rw [← isRankCritical_spaceAct_iff g h, hact]
    have hprim0 : IsPrimitive (⊥ : RectMatSpace F 0 0) := by
      refine ⟨⟨?_, ?_⟩, isPrePrimitive_bot 0 0⟩
      · rw [eq_bot_iff]; intro v _; rw [Submodule.mem_bot]; ext i; exact Fin.elim0 i
      · rw [eq_top_iff]; intro y _; refine le_iSup (fun A : (⊥ : RectMatSpace F 0 0) =>
          LinearMap.range A.1.mulVecLin) ⟨0, Submodule.zero_mem _⟩ ⟨0, by ext i; exact Fin.elim0 i⟩
    let d0 : AtkinsonLloydDecomp (stdComp F m n p q) :=
      { ℬ := stdComp F m n p q
        p := p
        q := q
        r := 0
        s := 0
        hpq := hpq
        hr := by omega
        hs := by omega
        Psp := ⊥
        hequiv := IsEquiv.refl _
        hprim := hprim0
        hrank := by rw [spaceRank_stdComp (by omega), spaceRank_bot, add_zero]
        hblock := by
          ext M
          constructor
          · rintro ⟨B, hB, rfl⟩
            refine ⟨0, Submodule.zero_mem _, ?_⟩
            ext i j
            by_cases h : p ≤ i.val ∧ q ≤ j.val
            · simp [projCompl, embedBlock, h, hB i j h.1 h.2]
            · simp [projCompl, embedBlock, h]
          · rintro ⟨P, -, rfl⟩
            refine ⟨0, Submodule.zero_mem _, ?_⟩
            ext i j; simp [projCompl, embedBlock] }
    have hsing0 : IsSingular (stdComp F m n p q) := by
      unfold IsSingular; rw [spaceRank_stdComp (by omega)]; exact hpq
    rw [lq17_theorem4_rankCritical_decomp hsing0 d0]
    refine ⟨?_, isRankCritical_bot 0 0, ?_, ?_⟩
    · ext M
      constructor
      · rintro ⟨B, -, rfl⟩ i j hi hj; simp [projComp, d0, hi, hj]
      · intro hM
        refine ⟨M, hM, ?_⟩
        ext i j
        by_cases h : p ≤ i.val ∧ q ≤ j.val
        · simp [projComp, d0, h, hM i j h.1 h.2]
        · simp [projComp, d0, h]
    · apply le_antisymm
      · intro B hB
        have hEq : projComp p q B = B := by
          ext i j
          by_cases h : p ≤ i.val ∧ q ≤ j.val
          · simp [projComp, h, hB i j h.1 h.2]
          · simp [projComp, h]
        rw [← hEq]
        exact Submodule.mem_sup_right ⟨B, hB, rfl⟩
      · refine sup_le ?_ ?_
        · rintro _ ⟨B, hB, rfl⟩ i j hi hj
          simp [projCompl, d0, hi, hj, hB i j hi hj]
        · rintro _ ⟨B, -, rfl⟩ i j hi hj; simp [projComp, d0, hi, hj]
    · rw [eq_bot_iff]
      rintro X ⟨⟨B, hB, rfl⟩, -⟩
      rw [Submodule.mem_bot]
      ext i j
      by_cases h : p ≤ i.val ∧ q ≤ j.val
      · simp [projCompl, d0, h, hB i j h.1 h.2]
      · simp [projCompl, d0, h]

/-- **Theorem 5, Sufficiency — Unconditional Over Every Field `F`:**
Given a singular `𝒜 ≤ M(m × n, F)` with Atkinson–Lloyd decomposition `d`, if
`(1) d.Bc = stdComp`, `(2) RND d.Psp = d.Psp`, and `(3) d.ℬ = d.Bp ⊔ d.Bc`, then `RND 𝒜 = 𝒜`
over EVERY `[Field F]` (zero field-cardinality requirement!). -/
theorem lq17_theorem5_rnd_decomp_suff {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hsing : IsSingular 𝒜) (d : AtkinsonLloydDecomp 𝒜)
    (h1 : d.Bc = stdComp F m n d.p d.q)
    (h2 : RND d.Psp = d.Psp)
    (h3 : d.ℬ = d.Bp ⊔ d.Bc) :
    RND 𝒜 = 𝒜 := by
  obtain ⟨g, h, hEq⟩ := d.hequiv
  have hrnd_iff : RND 𝒜 = 𝒜 ↔ RND d.ℬ = d.ℬ := by
    rw [← hEq, rnd_spaceAct]
    constructor
    · intro hR; rw [hR]
    · intro hR
      calc RND 𝒜 = spaceAct g⁻¹ h⁻¹ (spaceAct g h (RND 𝒜)) := by
              rw [← spaceAct_mul, inv_mul_cancel, inv_mul_cancel, spaceAct_one]
        _ = spaceAct g⁻¹ h⁻¹ (spaceAct g h 𝒜) := by rw [hR]
        _ = 𝒜 := by rw [← spaceAct_mul, inv_mul_cancel, inv_mul_cancel, spaceAct_one]
  rw [hrnd_iff, decomp_eq_twoStep_rowPadFree d h1 h3]
  obtain ⟨-, -, hrnd_re⟩ := spaceReindex_props
    (finCongr (by have := d.hr; omega) : Fin ((d.p + d.r) + (m - d.p - d.r)) ≃ Fin m)
    (finCongr (by have := d.hs; omega) : Fin (d.q + (d.s + (n - d.q - d.s))) ≃ Fin n)
    (spaceTranspose (rowPadFree d.q (m - d.p - d.r)
      (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp))))
  rw [hrnd_re]
  congr 1
  rw [rnd_spaceTranspose]
  congr 1
  have hsing_val : d.p + d.q + spaceRank d.Psp < min m n := by
    unfold IsSingular at hsing; rw [d.hrank] at hsing; exact hsing
  have hb1 : d.p + spaceRank d.Psp < d.s + (n - d.q - d.s) := by have := d.hs; omega
  have hrnd_ur : RND (rowPadFree d.p (n - d.q - d.s) d.Psp) =
      rowPadFree d.p (n - d.q - d.s) d.Psp :=
    rnd_rowPadFree_eq hb1 h2 d.hprim.2.1
  have hcol_ur : IsColPrimitive (rowPadFree d.p (n - d.q - d.s) d.Psp) :=
    isColPrimitive_rowPadFree hb1 d.hprim.2.2
  have hsp_ur : spaceRank (rowPadFree d.p (n - d.q - d.s) d.Psp) = d.p + spaceRank d.Psp :=
    spaceRank_rowPadFree (by omega)
  have hb2 : d.q + spaceRank (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp)) <
      (d.p + d.r) + (m - d.p - d.r) := by
    rw [spaceRank_spaceTranspose, hsp_ur]; have := d.hr; omega
  have hrnd_urT : RND (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp)) =
      spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp) := by
    rw [rnd_spaceTranspose, hrnd_ur]
  have hrow_urT : IsRowPrimitive (spaceTranspose (rowPadFree d.p (n - d.q - d.s) d.Psp)) :=
    (primitivity_spaceTranspose_iff _).1.mpr hcol_ur
  exact rnd_rowPadFree_eq hb2 hrnd_urT hrow_urT

/-- **Theorem 5, Sharp Necessity (`|F| ≥ spaceRank 𝒜 + 1`):**
If `𝒜 ≤ M(m × n, F)` is singular, `HasCardGe F (spaceRank 𝒜 + 1)`, and `RND 𝒜 = 𝒜`, then
`(1) d.Bc = stdComp`, `(2) RND d.Psp = d.Psp`, and `(3) d.ℬ = d.Bp ⊔ d.Bc` (explicitly proving `x₁ = 0`
for every `x ∈ ker B` at `B ∈ regSet d.ℬ`, handling arbitrary `C_{21}, C_{31}`). -/
theorem lq17_theorem5_rnd_decomp_nec_sharp {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hsing : IsSingular 𝒜) (d : AtkinsonLloydDecomp 𝒜)
    (hcard : HasCardGe F (spaceRank 𝒜 + 1)) (hrnd : RND 𝒜 = 𝒜) :
    d.Bc = stdComp F m n d.p d.q ∧
    RND d.Psp = d.Psp ∧
    (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥) := by
  have hrc : IsRankCritical 𝒜 := (isRankCritical_of_rnd_eq_sharp hcard hrnd).2
  obtain ⟨h1, -, h3, hdisj⟩ := (lq17_theorem4_rankCritical_decomp hsing d).mp hrc
  refine ⟨h1, ?_, h3, hdisj⟩
  obtain ⟨g, h, hEq⟩ := d.hequiv
  have hrnd_ℬ : RND d.ℬ = d.ℬ := by
    rw [← hEq, rnd_spaceAct, hrnd]
  have hsp_ℬ : spaceRank d.ℬ = d.p + d.q + spaceRank d.Psp := by
    rw [← hEq, spaceRank_spaceAct, d.hrank]
  apply le_antisymm
  · -- Prove `RND d.Psp ≤ d.Psp`: lift any `P₀ ∈ RND d.Psp` to `M₀ := embedBlock P₀` and show `M₀ ∈ RND d.ℬ`.
    intro P₀ hP₀
    let M₀ : Matrix (Fin m) (Fin n) F := embedBlock d.p d.q d.hr d.hs P₀
    have hM₀_rnd : M₀ ∈ RND d.ℬ := by
      rw [mem_RND_iff]
      intro B hBreg x hx
      -- Decompose `B` into left `q` columns `C` and right `n - q` columns `R`.
      let C : Matrix (Fin m) (Fin d.q) F :=
        Matrix.of fun i j => B i ⟨j.val, by have := d.hs; omega⟩
      let R : Matrix (Fin m) (Fin (n - d.q)) F :=
        Matrix.of fun i j => B i ⟨d.q + j.val, by have := d.hs; omega⟩
      have hmemP : projCompl d.p d.q B ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
        rw [← d.hblock]; exact ⟨B, hBreg.1, rfl⟩
      obtain ⟨P, hP, hPeq⟩ := hmemP
      -- Subspace `S_R := { y | (fun i : Fin d.r => y ⟨d.p + i, _⟩) ∈ range P ∧ ∀ i ≥ d.p + d.r, y i = 0 }`.
      let S_R : Submodule F (Fin m → F) :=
        { carrier := { y |
            (fun i : Fin d.r => y ⟨d.p + i.val, by have := d.hr; omega⟩) ∈ LinearMap.range P.mulVecLin ∧
            ∀ i : Fin m, d.p + d.r ≤ i.val → y i = 0 }
          add_mem' := fun {a b} ha hb =>
            ⟨(LinearMap.range P.mulVecLin).add_mem ha.1 hb.1,
              fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
          zero_mem' := ⟨(LinearMap.range P.mulVecLin).zero_mem, fun _ _ => rfl⟩
          smul_mem' := fun c {a} ha =>
            ⟨(LinearMap.range P.mulVecLin).smul_mem c ha.1,
              fun i hi => by simp [ha.2 i hi]⟩ }
      have hR_sub : LinearMap.range R.mulVecLin ≤ S_R := by
        rintro _ ⟨w, rfl⟩
        constructor
        · refine ⟨fun j => w ⟨j.val, by have := d.hs; omega⟩, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, R, Matrix.of_apply]
          symm
          rw [sum_fin_slice (q := 0) (s := d.s) (by have := d.hs; omega) _ (fun j hj => by
            have hij := congrFun (congrFun hPeq ⟨d.p + i.val, by have := d.hr; omega⟩)
              ⟨d.q + j.val, by have := d.hs; omega⟩
            simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.of_apply] at hij
            have hB0 : B ⟨d.p + i.val, by have := d.hr; omega⟩ ⟨d.q + j.val, by have := d.hs; omega⟩ = 0 := by
              split_ifs at hij <;> first | exact hij.symm | omega
            rw [hB0, zero_mul])]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hij := congrFun (congrFun hPeq ⟨d.p + i.val, by have := d.hr; omega⟩)
            ⟨d.q + j.val, by have := d.hs; omega⟩
          simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.of_apply] at hij
          have hBval : B ⟨d.p + i.val, by have := d.hr; omega⟩ ⟨d.q + j.val, by have := d.hs; omega⟩ =
              P i j := by
            have hsub1 : d.p + i.val - d.p = i.val := by omega
            have hsub2 : d.q + j.val - d.q = j.val := by omega
            split_ifs at hij <;> first | (simpa [hsub1, hsub2] using hij.symm) | omega
          simp [hBval]
        · intro i hi
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, R, Matrix.of_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hij := congrFun (congrFun hPeq i) ⟨d.q + j.val, by have := d.hs; omega⟩
          simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at hij
          have hB0 : B i ⟨d.q + j.val, by have := d.hs; omega⟩ = 0 := by
            split_ifs at hij <;> first | exact hij.symm | omega
          rw [hB0, zero_mul]
      let eSR : S_R ≃ₗ[F] (Fin d.p → F) × LinearMap.range P.mulVecLin :=
        { toFun := fun y => (fun i => y.1 ⟨i.val, by have := d.hr; omega⟩,
            ⟨fun i => y.1 ⟨d.p + i.val, by have := d.hr; omega⟩, y.2.1⟩)
          invFun := fun ⟨u, ⟨w, hw⟩⟩ =>
            ⟨fun i =>
              if hi : i.val < d.p then u ⟨i.val, hi⟩
              else if hi2 : i.val < d.p + d.r then w ⟨i.val - d.p, by omega⟩
              else 0,
             ⟨by
                have : (fun i : Fin d.r =>
                    if hi : d.p + i.val < d.p then u ⟨d.p + i.val, hi⟩
                    else if hi2 : d.p + i.val < d.p + d.r then w ⟨d.p + i.val - d.p, by omega⟩
                    else 0) = w := by
                  ext i
                  have h1' : ¬ (d.p + i.val < d.p) := by omega
                  have h2' : d.p + i.val < d.p + d.r := by omega
                  have hsub : d.p + i.val - d.p = i.val := by omega
                  simp [h1', h2', hsub]
                rw [this]; exact hw,
              fun i hi => by
                have h1' : ¬ (i.val < d.p) := by omega
                have h2' : ¬ (i.val < d.p + d.r) := by omega
                simp [h1', h2']⟩⟩
          left_inv := fun y => by
            apply Subtype.ext; ext i
            by_cases hi : i.val < d.p
            · simp [hi]
            · by_cases hi2 : i.val < d.p + d.r
              · have hsub : d.p + (i.val - d.p) = i.val := by omega
                simp [hi, hi2, hsub]
              · simp [hi, hi2, y.2.2 i (by omega)]
          right_inv := fun ⟨u, ⟨w, hw⟩⟩ => by
            ext i
            · simp [i.isLt]
            · have h1' : ¬ (d.p + i.val < d.p) := by omega
              have h2' : d.p + i.val < d.p + d.r := by omega
              have hsub : d.p + i.val - d.p = i.val := by omega
              simp [h1', h2', hsub]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hSR_dim : Module.finrank F S_R = d.p + P.rank := by
        rw [eSR.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; rfl
      have hR_le : R.rank ≤ d.p + P.rank :=
        (Submodule.finrank_mono hR_sub).trans (by omega)
      have hC_le : C.rank ≤ d.q := matrix_rank_le_cols C
      have hB_range : LinearMap.range B.mulVecLin =
          LinearMap.range C.mulVecLin ⊔ LinearMap.range R.mulVecLin := by
        ext y
        constructor
        · rintro ⟨v, rfl⟩
          let v₁ : Fin d.q → F := fun j => v ⟨j.val, by have := d.hs; omega⟩
          let v₂ : Fin (n - d.q) → F := fun j => v ⟨d.q + j.val, by have := d.hs; omega⟩
          have hsplit : B.mulVec v = C.mulVec v₁ + R.mulVec v₂ := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Pi.add_apply, C, R, Matrix.of_apply, v₁, v₂]
            have hqn : d.q + (n - d.q) = n := by have := d.hs; omega
            let e : Fin (d.q + (n - d.q)) ≃ Fin n := finCongr hqn
            rw [← Fintype.sum_equiv e (fun j => B i (e j) * v (e j)) (fun j => B i j * v j)
              (fun _ => rfl)]
            rw [Fin.sum_univ_add]
            rfl
          rw [Matrix.mulVecLin_apply, hsplit]
          exact Submodule.add_mem_sup ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
        · intro hy
          obtain ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
          refine ⟨fun j => if hj : j.val < d.q then v₁ ⟨j.val, hj⟩ else v₂ ⟨j.val - d.q, by omega⟩, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.add_apply, C, R,
            Matrix.of_apply]
          have hqn : d.q + (n - d.q) = n := by have := d.hs; omega
          let e : Fin (d.q + (n - d.q)) ≃ Fin n := finCongr hqn
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [e, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_castAdd, j.isLt,
              ↓reduceDIte]
            rfl
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (d.q + j.val < d.q) := by omega
            have hsub : d.q + j.val - d.q = j.val := by omega
            simp only [e, finCongr, Equiv.coe_fn_mk, Fin.val_cast, Fin.val_natAdd, hnot,
              ↓reduceDIte, hsub]
            rfl
      -- Tight rank equality forces `C.rank = d.q`, `R.rank = d.p + P.rank`, `P ∈ regSet d.Psp`,
      -- `range C ⊓ range R = ⊥`, and `range R = S_R`!
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range C.mulVecLin) (LinearMap.range R.mulVecLin)
      have hBrank : B.rank = d.p + d.q + spaceRank d.Psp := hBreg.2.trans hsp_ℬ
      have hPrank_le : P.rank ≤ spaceRank d.Psp := rank_le_spaceRank hP
      have hB_eq_sup : B.rank = Module.finrank F
          (LinearMap.range C.mulVecLin ⊔ LinearMap.range R.mulVecLin : Submodule F (Fin m → F)) :=
        congrArg (fun S : Submodule F (Fin m → F) => Module.finrank F S) hB_range
      have hCr : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
      have hRr : R.rank = Module.finrank F (LinearMap.range R.mulVecLin) := rfl
      have hC_eq : C.rank = d.q := by omega
      have hR_eq : R.rank = d.p + P.rank := by omega
      have hP_eq : P.rank = spaceRank d.Psp := by omega
      have hinf0 : LinearMap.range C.mulVecLin ⊓ LinearMap.range R.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      have hkerC0 : LinearMap.ker C.mulVecLin = ⊥ := by
        have hrn := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hR_eq_SR : LinearMap.range R.mulVecLin = S_R :=
        Submodule.eq_of_le_of_finrank_eq hR_sub (by omega)
      -- Split `x ∈ ker B` as `(x₁, x₂)`; deduce `x₁ = 0` (`[LQ17-P2-3]`) and `R *ᵥ x₂ = 0`.
      let x₁ : Fin d.q → F := fun j => x ⟨j.val, by have := d.hs; omega⟩
      let x₂ : Fin (n - d.q) → F := fun j => x ⟨d.q + j.val, by have := d.hs; omega⟩
      have hBx : C.mulVec x₁ + R.mulVec x₂ = 0 := by
        have hx0 : B.mulVec x = 0 := hx
        rw [← hx0]
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, C, R, Matrix.of_apply, x₁, x₂]
        have hqn : d.q + (n - d.q) = n := by have := d.hs; omega
        let e : Fin (d.q + (n - d.q)) ≃ Fin n := finCongr hqn
        symm
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        rw [Fin.sum_univ_add]
        rfl
      have hCx₁_in_inf : C.mulVec x₁ ∈
          LinearMap.range C.mulVecLin ⊓ LinearMap.range R.mulVecLin := by
        refine ⟨⟨x₁, rfl⟩, ⟨-x₂, ?_⟩⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]
        exact (eq_neg_of_add_eq_zero_left hBx).symm
      rw [hinf0, Submodule.mem_bot] at hCx₁_in_inf
      have hx₁0 : x₁ = 0 := by
        have : x₁ ∈ LinearMap.ker C.mulVecLin := hCx₁_in_inf
        rwa [hkerC0, Submodule.mem_bot] at this
      have hRx₂0 : R.mulVec x₂ = 0 := by
        simpa [hCx₁_in_inf] using hBx
      -- Extract `y₁ : Fin d.s → F` from `x₂` and show `P *ᵥ y₁ = 0`.
      let y₁ : Fin d.s → F := fun j => x₂ ⟨j.val, by have := d.hs; omega⟩
      have hPy₁ : P.mulVec y₁ = 0 := by
        ext i
        have hi0 := congrFun hRx₂0 ⟨d.p + i.val, by have := d.hr; omega⟩
        simp only [Pi.zero_apply] at hi0 ⊢
        rw [← hi0]
        simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, y₁]
        symm
        rw [sum_fin_slice (q := 0) (s := d.s) (by have := d.hs; omega) _ (fun j hj => by
          have hij := congrFun (congrFun hPeq ⟨d.p + i.val, by have := d.hr; omega⟩)
            ⟨d.q + j.val, by have := d.hs; omega⟩
          simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at hij
          have hB0 : B ⟨d.p + i.val, by have := d.hr; omega⟩ ⟨d.q + j.val, by have := d.hs; omega⟩ = 0 := by
            split_ifs at hij <;> first | exact hij.symm | omega
          rw [hB0, zero_mul])]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hPeq ⟨d.p + i.val, by have := d.hr; omega⟩)
          ⟨d.q + j.val, by have := d.hs; omega⟩
        simp only [projCompl, embedBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at hij
        have hBval : B ⟨d.p + i.val, by have := d.hr; omega⟩ ⟨d.q + j.val, by have := d.hs; omega⟩ =
            P i j := by
          have hsub1 : d.p + i.val - d.p = i.val := by omega
          have hsub2 : d.q + j.val - d.q = j.val := by omega
          split_ifs at hij <;> first | (simpa [hsub1, hsub2] using hij.symm) | omega
        simp [hBval]
      -- Since `P₀ ∈ RND d.Psp` and `P ∈ regSet d.Psp`, `P₀ *ᵥ y₁ ∈ range P`, so `M₀ *ᵥ x ∈ S_R = range R ≤ range B`!
      have hP₀y₁ : P₀.mulVec y₁ ∈ LinearMap.range P.mulVecLin :=
        mem_RND_iff.mp hP₀ P ⟨hP, hP_eq⟩ y₁ hPy₁
      have hM₀x_in_SR : M₀.mulVec x ∈ S_R := by
        constructor
        · have hEq : (fun i : Fin d.r => (M₀.mulVec x) ⟨d.p + i.val, by have := d.hr; omega⟩) =
              P₀.mulVec y₁ := by
            ext i
            simp only [M₀, Matrix.mulVec, dotProduct, embedBlock, LinearMap.coe_mk,
              AddHom.coe_mk, Matrix.of_apply, y₁, x₂]
            rw [sum_fin_slice (q := d.q) (s := d.s) d.hs _ (fun j hj => by
              split_ifs with hc
              · exact False.elim (hj hc.2.2)
              · exact zero_mul _)]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hc
            · have hsub1 : d.p + i.val - d.p = i.val := by omega
              have hsub2 : d.q + j.val - d.q = j.val := by omega
              simp [hsub1, hsub2]
            · exfalso
              exact hc ⟨by omega, by omega, by simp, by simp⟩
          rwa [hEq]
        · intro i hi
          simp only [M₀, Matrix.mulVec, dotProduct, embedBlock, LinearMap.coe_mk,
            AddHom.coe_mk, Matrix.of_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ (d.p ≤ i.val ∧ i.val < d.p + d.r ∧ d.q ≤ j.val ∧ j.val < d.q + d.s) := by omega
          simp [hnot]
      rw [← hR_eq_SR] at hM₀x_in_SR
      rw [hB_range]
      exact Submodule.mem_sup_right hM₀x_in_SR
    rw [hrnd_ℬ] at hM₀_rnd
    have hmem : projCompl d.p d.q M₀ ∈ d.Psp.map (embedBlock d.p d.q d.hr d.hs) := by
      rw [← d.hblock]; exact ⟨M₀, hM₀_rnd, rfl⟩
    rw [projCompl_embedBlock] at hmem
    obtain ⟨P, hP, hPeq⟩ := hmem
    have : P = P₀ := embedBlock_injective d.p d.q d.hr d.hs hPeq
    exact this ▸ hP
  · -- `d.Psp ≤ RND d.Psp` from `HasCardGe F (spaceRank d.Psp + 1)`.
    exact subset_rnd_of_card_ge_rank_succ (hcard.mono (by rw [d.hrank]; omega))

/-- **Theorem 5 (Li–Qiao 2017, Paper Statement under `|F| ≥ 2 · min(m, n)`):**
For a singular `𝒜 ≤ M(m × n, F)` with `HasCardGe F (2 * min m n)` and Atkinson–Lloyd decomposition `d`,
`RND 𝒜 = 𝒜` if and only if `(1) d.Bc = stdComp`, `(2) RND d.Psp = d.Psp`, and `(3) d.ℬ = d.Bp ⊔ d.Bc`. -/
theorem lq17_theorem5_rnd_decomp {F : Type*} [Field F] {m n : ℕ}
    {𝒜 : RectMatSpace F m n} (hsing : IsSingular 𝒜) (d : AtkinsonLloydDecomp 𝒜)
    (hcard : HasCardGe F (2 * min m n)) :
    RND 𝒜 = 𝒜 ↔
      d.Bc = stdComp F m n d.p d.q ∧
      RND d.Psp = d.Psp ∧
      (d.ℬ = d.Bp ⊔ d.Bc ∧ d.Bp ⊓ d.Bc = ⊥) :=
  ⟨lq17_theorem5_rnd_decomp_nec_sharp hsing d (hcard.mono (by unfold IsSingular at hsing; omega)),
    fun ⟨h1, h2, h3, _⟩ => lq17_theorem5_rnd_decomp_suff hsing d h1 h2 h3⟩

/-! ## Section 3: Direct Sums, Repaired Theorem 6, and Counterexamples -/

/-- Block-matrix constructor `block4 A₁₁ A₁₂ A₂₁ A₂₂ ∈ M((m₁ + m₂) × (n₁ + n₂), F)`. -/
def block4 {F : Type*} [CommRing F] {m₁ m₂ n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin n₁) F) (A₁₂ : Matrix (Fin m₁) (Fin n₂) F)
    (A₂₁ : Matrix (Fin m₂) (Fin n₁) F) (A₂₂ : Matrix (Fin m₂) (Fin n₂) F) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) F :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)

/-- Block-diagonal matrix `A₁ ⊕ A₂ = block4 A₁ 0 0 A₂`. -/
def blockDiagMat {F : Type*} [CommRing F] {m₁ m₂ n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) F) (A₂ : Matrix (Fin m₂) (Fin n₂) F) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) F :=
  block4 A₁ 0 0 A₂

/-- Block-diagonal direct sum `𝒜₁ ⊕ 𝒜₂ ≤ M((m₁ + m₂) × (n₁ + n₂), F)` of two matrix spaces. -/
def directSum {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂) :
    RectMatSpace F (m₁ + m₂) (n₁ + n₂) where
  carrier := { M | ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, M = blockDiagMat A₁ A₂ }
  add_mem' := by
    rintro _ _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
    refine ⟨A₁ + B₁, 𝒜₁.add_mem hA₁ hB₁, A₂ + B₂, 𝒜₂.add_mem hA₂ hB₂, ?_⟩
    ext i j
    simp only [blockDiagMat, block4, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  zero_mem' := ⟨0, 𝒜₁.zero_mem, 0, 𝒜₂.zero_mem, by
    simp [blockDiagMat, block4, Matrix.fromBlocks_zero]⟩
  smul_mem' := by
    rintro c _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    refine ⟨c • A₁, 𝒜₁.smul_mem c hA₁, c • A₂, 𝒜₂.smul_mem c hA₂, ?_⟩
    ext i j
    simp only [blockDiagMat, block4, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- Vector equivalence `vecSumEquiv : (Fin m₁ → F) × (Fin m₂ → F) ≃ₗ (Fin (m₁ + m₂) → F)`
along `finSumFinEquiv`. -/
def vecSumEquiv (F : Type*) [CommRing F] (m₁ m₂ : ℕ) :
    ((Fin m₁ → F) × (Fin m₂ → F)) ≃ₗ[F] (Fin (m₁ + m₂) → F) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun v := (fun i => v (finSumFinEquiv (Sum.inl i)), fun j => v (finSumFinEquiv (Sum.inr j)))
  left_inv p := by ext i <;> simp
  right_inv v := by
    ext i
    cases h : finSumFinEquiv.symm i with
    | inl a =>
        have hi : i = finSumFinEquiv (Sum.inl a) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hi; simp
    | inr b =>
        have hi : i = finSumFinEquiv (Sum.inr b) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hi; simp
  map_add' p q := by
    ext i; cases h : finSumFinEquiv.symm i <;> simp [h]
  map_smul' c p := by
    ext i; cases h : finSumFinEquiv.symm i <;> simp [h]

/-- Action of `block4` on `vecSumEquiv (v₁, v₂)`. -/
theorem block4_mulVec_vecSumEquiv {F : Type*} [CommRing F] {m₁ m₂ n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin n₁) F) (A₁₂ : Matrix (Fin m₁) (Fin n₂) F)
    (A₂₁ : Matrix (Fin m₂) (Fin n₁) F) (A₂₂ : Matrix (Fin m₂) (Fin n₂) F)
    (v₁ : Fin n₁ → F) (v₂ : Fin n₂ → F) :
    (block4 A₁₁ A₁₂ A₂₁ A₂₂).mulVec (vecSumEquiv F n₁ n₂ (v₁, v₂)) =
      vecSumEquiv F m₁ m₂ (A₁₁.mulVec v₁ + A₁₂.mulVec v₂, A₂₁.mulVec v₁ + A₂₂.mulVec v₂) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, block4, Matrix.reindex_apply, Matrix.submatrix_apply,
    vecSumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
      simp [Matrix.mulVec, dotProduct]
  | inr b =>
      simp [Matrix.mulVec, dotProduct]

/-- Specialization of `block4_mulVec_vecSumEquiv` to `blockDiagMat`. -/
theorem blockDiagMat_mulVec_vecSumEquiv {F : Type*} [CommRing F] {m₁ m₂ n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) F) (A₂ : Matrix (Fin m₂) (Fin n₂) F)
    (v₁ : Fin n₁ → F) (v₂ : Fin n₂ → F) :
    (blockDiagMat A₁ A₂).mulVec (vecSumEquiv F n₁ n₂ (v₁, v₂)) =
      vecSumEquiv F m₁ m₂ (A₁.mulVec v₁, A₂.mulVec v₂) := by
  simpa [blockDiagMat] using block4_mulVec_vecSumEquiv A₁ 0 0 A₂ v₁ v₂

/-- Rank additivity for block-diagonal matrices: `(blockDiagMat A₁ A₂).rank = A₁.rank + A₂.rank`. -/
@[simp]
theorem rank_blockDiagMat {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n₁) F) (A₂ : Matrix (Fin m₂) (Fin n₂) F) :
    (blockDiagMat A₁ A₂).rank = A₁.rank + A₂.rank := by
  have hr : LinearMap.range (blockDiagMat A₁ A₂).mulVecLin =
      ((LinearMap.range A₁.mulVecLin).prod (LinearMap.range A₂.mulVecLin)).map
        (vecSumEquiv F m₁ m₂).toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      let p := (vecSumEquiv F n₁ n₂).symm x
      have hx : x = vecSumEquiv F n₁ n₂ (p.1, p.2) := by
        change x = vecSumEquiv F n₁ n₂ ((vecSumEquiv F n₁ n₂).symm x)
        simp
      refine ⟨(A₁.mulVec p.1, A₂.mulVec p.2), ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, hx, blockDiagMat_mulVec_vecSumEquiv]
      rfl
    · rintro ⟨⟨y₁, y₂⟩, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
      refine ⟨vecSumEquiv F n₁ n₂ (x₁, x₂), ?_⟩
      exact blockDiagMat_mulVec_vecSumEquiv A₁ A₂ x₁ x₂
  unfold Matrix.rank
  let eProd : ↥((LinearMap.range A₁.mulVecLin).prod (LinearMap.range A₂.mulVecLin)) ≃ₗ[F]
      ↥(LinearMap.range A₁.mulVecLin) × ↥(LinearMap.range A₂.mulVecLin) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [hr, LinearEquiv.finrank_map_eq, eProd.finrank_eq, Module.finrank_prod]

/-- Rank additivity for direct sums of matrix spaces:
`spaceRank (directSum 𝒜₁ 𝒜₂) = spaceRank 𝒜₁ + spaceRank 𝒜₂`. -/
@[simp]
theorem spaceRank_directSum {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂) :
    spaceRank (directSum 𝒜₁ 𝒜₂) = spaceRank 𝒜₁ + spaceRank 𝒜₂ := by
  apply le_antisymm
  · rw [spaceRank_le_iff]
    rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    rw [rank_blockDiagMat]
    exact Nat.add_le_add (rank_le_spaceRank hA₁) (rank_le_spaceRank hA₂)
  · obtain ⟨A₁, hA₁, hr₁⟩ := exists_mem_rank_eq_spaceRank 𝒜₁
    obtain ⟨A₂, hA₂, hr₂⟩ := exists_mem_rank_eq_spaceRank 𝒜₂
    have hmem : blockDiagMat A₁ A₂ ∈ directSum 𝒜₁ 𝒜₂ := ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    have hr := rank_le_spaceRank hmem
    rw [rank_blockDiagMat, hr₁, hr₂] at hr
    exact hr

/-- Regular set of a direct sum: `(𝒜₁ ⊕ 𝒜₂)_reg = { A₁ ⊕ A₂ | A₁ ∈ (𝒜₁)_reg, A₂ ∈ (𝒜₂)_reg }`. -/
theorem regSet_directSum {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂) :
    regSet (directSum 𝒜₁ 𝒜₂) =
      { M | ∃ A₁ ∈ regSet 𝒜₁, ∃ A₂ ∈ regSet 𝒜₂, M = blockDiagMat A₁ A₂ } := by
  ext M
  constructor
  · rintro ⟨⟨A₁, hA₁, A₂, hA₂, rfl⟩, hr⟩
    rw [rank_blockDiagMat, spaceRank_directSum] at hr
    have h1 := rank_le_spaceRank hA₁
    have h2 := rank_le_spaceRank hA₂
    exact ⟨A₁, ⟨hA₁, by omega⟩, A₂, ⟨hA₂, by omega⟩, rfl⟩
  · rintro ⟨A₁, ⟨hA₁, hr₁⟩, A₂, ⟨hA₂, hr₂⟩, rfl⟩
    exact ⟨⟨A₁, hA₁, A₂, hA₂, rfl⟩, by rw [rank_blockDiagMat, spaceRank_directSum, hr₁, hr₂]⟩

/-- Transpose commutes with `directSum`. -/
theorem spaceTranspose_directSum {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂) :
    spaceTranspose (directSum 𝒜₁ 𝒜₂) = directSum (spaceTranspose 𝒜₁) (spaceTranspose 𝒜₂) := by
  ext M
  rw [mem_spaceTranspose_iff]
  constructor
  · rintro ⟨A₁, hA₁, A₂, hA₂, hEq⟩
    refine ⟨A₁ᵀ, (mem_spaceTranspose_iff 𝒜₁ A₁ᵀ).mpr hA₁,
      A₂ᵀ, (mem_spaceTranspose_iff 𝒜₂ A₂ᵀ).mpr hA₂, ?_⟩
    have hT := congrArg Matrix.transpose hEq
    simpa [blockDiagMat, block4, Matrix.fromBlocks_transpose] using hT
  · rintro ⟨B₁, hB₁, B₂, hB₂, rfl⟩
    refine ⟨B₁ᵀ, (mem_spaceTranspose_iff 𝒜₁ B₁).mp hB₁,
      B₂ᵀ, (mem_spaceTranspose_iff 𝒜₂ B₂).mp hB₂, ?_⟩
    simp [blockDiagMat, block4, Matrix.fromBlocks_transpose]

/-- Block-swap equivalence between `directSum 𝒜₁ 𝒜₂` and `directSum 𝒜₂ 𝒜₁`. -/
theorem directSum_swap_equiv {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂) :
    IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsRankCritical (directSum 𝒜₂ 𝒜₁) := by
  let em : Fin (m₁ + m₂) ≃ Fin (m₂ + m₁) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let en : Fin (n₁ + n₂) ≃ Fin (n₂ + n₁) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hEq : spaceReindex em en (directSum 𝒜₁ 𝒜₂) = directSum 𝒜₂ 𝒜₁ := by
    ext M
    constructor
    · rintro ⟨_, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, rfl⟩
      refine ⟨A₂, hA₂, A₁, hA₁, ?_⟩
      ext i j
      simp only [Matrix.reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockDiagMat, block4, em, en]
      cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp [hi, hj]
    · rintro ⟨A₂, hA₂, A₁, hA₁, rfl⟩
      refine ⟨blockDiagMat A₁ A₂, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, ?_⟩
      ext i j
      simp only [Matrix.reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        blockDiagMat, block4, em, en]
      cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp [hi, hj]
  rw [← hEq]
  exact (spaceReindex_props em en (directSum 𝒜₁ 𝒜₂)).2.1.symm

-- Helper: block-matrix multiplication for `block4`.
private theorem block4_mul {F : Type*} [CommRing F] {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin m₁) (Fin k₁) F) (A₁₂ : Matrix (Fin m₁) (Fin k₂) F)
    (A₂₁ : Matrix (Fin m₂) (Fin k₁) F) (A₂₂ : Matrix (Fin m₂) (Fin k₂) F)
    (B₁₁ : Matrix (Fin k₁) (Fin n₁) F) (B₁₂ : Matrix (Fin k₁) (Fin n₂) F)
    (B₂₁ : Matrix (Fin k₂) (Fin n₁) F) (B₂₂ : Matrix (Fin k₂) (Fin n₂) F) :
    block4 A₁₁ A₁₂ A₂₁ A₂₂ * block4 B₁₁ B₁₂ B₂₁ B₂₂ =
      block4 (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
             (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  ext i j
  simp only [block4, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [Matrix.mul_apply]

-- Helper: identity block matrix `block4 1 0 0 1 = 1`.
private theorem block4_one {F : Type*} [CommRing F] (n₁ n₂ : ℕ) :
    block4 (1 : Matrix (Fin n₁) (Fin n₁) F) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) F) = 1 := by
  ext i j
  simp only [block4, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
          have hij : i = j ↔ a = b := by
            rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]; simp
          simp [Matrix.one_apply, hij]
      | inr b =>
          have hne : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
          simp [hne]
  | inr a =>
      cases hj : finSumFinEquiv.symm j with
      | inl b =>
          have hne : i ≠ j := fun h => by rw [h, hj] at hi; cases hi
          simp [hne]
      | inr b =>
          have hij : i = j ↔ a = b := by
            rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]; simp
          simp [Matrix.one_apply, hij]

/-- **Repaired Theorem 6, Field-Free Necessity (Holds Over EVERY `[Field F]`!):**
For ANY `m₁, n₁, m₂, n₂ ≥ 1` and ANY matrix spaces `𝒜₁ ≤ M(m₁ × n₁, F)`, `𝒜₂ ≤ M(m₂ × n₂, F)`,
if `directSum 𝒜₁ 𝒜₂` is rank-critical, then BOTH `𝒜₁` and `𝒜₂` are **pre-primitive** (requiring
neither field-size bounds nor rank-criticality of `𝒜₁, 𝒜₂`). -/
theorem directSum_rankCritical_imp_prePrimitive {F : Type*} [Field F]
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) (hm₂ : 1 ≤ m₂) (hn₂ : 1 ≤ n₂)
    {𝒜₁ : RectMatSpace F m₁ n₁} {𝒜₂ : RectMatSpace F m₂ n₂}
    (hrc : IsRankCritical (directSum 𝒜₁ 𝒜₂)) :
    IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂ := by
  -- Core 1-step elimination: `IsRankCritical (directSum 𝒜₁ 𝒜₂) → IsRowPrimitive 𝒜₁` (using `1 ≤ n₂`).
  have hrow1 : ∀ {a₁ b₁ a₂ b₂ : ℕ} (_ : 1 ≤ b₂)
      {𝒳₁ : RectMatSpace F a₁ b₁} {𝒳₂ : RectMatSpace F a₂ b₂},
      IsRankCritical (directSum 𝒳₁ 𝒳₂) → IsRowPrimitive 𝒳₁ := by
    intro a₁ b₁ a₂ b₂ hb₂ 𝒳₁ 𝒳₂ hrcX
    by_contra hnot
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
    let w : Fin b₂ → F := Pi.single ⟨0, hb₂⟩ 1
    let E : Matrix (Fin a₁) (Fin b₂) F := Matrix.vecMulVec v w
    let X : Matrix (Fin (a₁ + a₂)) (Fin (b₁ + b₂)) F := block4 0 E 0 0
    have hXnot : X ∉ directSum 𝒳₁ 𝒳₂ := by
      rintro ⟨A₁, -, A₂, -, hEq⟩
      have hex : ∃ i : Fin a₁, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      have hij := congrFun (congrFun hEq (finSumFinEquiv (Sum.inl i₀)))
        (finSumFinEquiv (Sum.inr ⟨0, hb₂⟩))
      simp only [X, blockDiagMat, block4, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, E, Matrix.vecMulVec_apply,
        w, Pi.single_apply, ↓reduceIte, mul_one, Matrix.zero_apply] at hij
      exact hi₀ hij
    have hgt := (isRankCritical_iff_forall_not_mem (directSum 𝒳₁ 𝒳₂)).mp hrcX X hXnot
    obtain ⟨M, hMmem, hMrank⟩ :=
      exists_mem_rank_eq_spaceRank (directSum 𝒳₁ 𝒳₂ ⊔ Submodule.span F {X})
    obtain ⟨B, ⟨A₁, hA₁, A₂, hA₂, rfl⟩, S₀, hS₀, rfl⟩ := Submodule.mem_sup.mp hMmem
    rw [Submodule.mem_span_singleton] at hS₀
    obtain ⟨α, rfl⟩ := hS₀
    have hM_eq : blockDiagMat A₁ A₂ + α • X = block4 A₁ (α • E) 0 A₂ := by
      ext i j
      simp only [blockDiagMat, X, block4, Matrix.add_apply, Matrix.smul_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
    have hle : (block4 A₁ (α • E) 0 A₂).rank ≤ spaceRank 𝒳₁ + spaceRank 𝒳₂ := by
      by_cases hreg : A₁.rank = spaceRank 𝒳₁
      · -- `A₁ ∈ regSet 𝒳₁`, so `v = A₁ *ᵥ u`; eliminate `α • E` by a right invertible shear!
        obtain ⟨u, hu⟩ := mem_commonRegImg_iff.mp hv_mem A₁ ⟨hA₁, hreg⟩
        let K : Matrix (Fin b₁) (Fin b₂) F := -(α • Matrix.vecMulVec u w)
        let U : GL (Fin (b₁ + b₂)) F :=
          { val := block4 1 K 0 1
            inv := block4 1 (-K) 0 1
            val_inv := by rw [block4_mul]; simp [block4_one]
            inv_val := by rw [block4_mul]; simp [block4_one] }
        have hAK : A₁ * K + α • E = 0 := by
          ext i j
          have hui := congrFun hu i
          simp only [Matrix.add_apply, Matrix.mul_apply, K, E, Matrix.neg_apply,
            Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.zero_apply]
          have hsum : ∑ k : Fin b₁, A₁ i k * -(α * (u k * w j)) =
              -(α * ((A₁.mulVec u) i * w j)) := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsum, Matrix.mulVecLin_apply] at *
          rw [hui]
          ring
        have hprod : block4 A₁ (α • E) 0 A₂ * U.val = blockDiagMat A₁ A₂ := by
          change block4 A₁ (α • E) 0 A₂ * block4 1 K 0 1 = blockDiagMat A₁ A₂
          rw [block4_mul]
          simp [blockDiagMat, hAK]
        have hrank_eq : (block4 A₁ (α • E) 0 A₂).rank = (blockDiagMat A₁ A₂).rank := by
          have hact : matAct 1 U⁻¹ (block4 A₁ (α • E) 0 A₂) = blockDiagMat A₁ A₂ := by
            simpa [matAct, Units.inv_eq_val_inv] using hprod
          rw [← hact, rank_matAct]
        rw [hrank_eq, rank_blockDiagMat]
        exact Nat.add_le_add (rank_le_spaceRank hA₁) (rank_le_spaceRank hA₂)
      · -- `A₁ ∉ regSet 𝒳₁`: `A₁.rank + 1 ≤ spaceRank 𝒳₁`, and `(α • E).rank ≤ 1`!
        have hlt : A₁.rank < spaceRank 𝒳₁ := lt_of_le_of_ne (rank_le_spaceRank hA₁) hreg
        have h1 : (block4 A₁ (α • E) 0 A₂).rank ≤ (blockDiagMat A₁ A₂).rank + (α • X).rank := by
          rw [← hM_eq]; exact matrix_rank_add_le _ _
        have hX_rank : X.rank ≤ 1 := by
          have hEqX : X = Matrix.vecMulVec (vecSumEquiv F a₁ a₂ (v, 0))
              (vecSumEquiv F b₁ b₂ (0, w)) := by
            ext i j
            simp only [X, block4, Matrix.reindex_apply, Matrix.submatrix_apply,
              Matrix.vecMulVec_apply, vecSumEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, E]
            cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
              simp [Matrix.vecMulVec_apply]
          rw [hEqX]
          exact matrix_rank_vecMulVec_le_one _ _
        have hαX : (α • X).rank ≤ 1 := (matrix_rank_smul_le α X).trans hX_rank
        rw [rank_blockDiagMat] at h1
        have h2 := rank_le_spaceRank hA₂
        omega
    rw [hM_eq] at hMrank
    rw [spaceRank_directSum] at hgt
    omega
  have hrcT : IsRankCritical (directSum (spaceTranspose 𝒜₁) (spaceTranspose 𝒜₂)) := by
    rw [← spaceTranspose_directSum]; exact (isRankCritical_spaceTranspose_iff _).mpr hrc
  have hrcS : IsRankCritical (directSum 𝒜₂ 𝒜₁) := (directSum_swap_equiv 𝒜₁ 𝒜₂).mp hrc
  have hrcST : IsRankCritical (directSum (spaceTranspose 𝒜₂) (spaceTranspose 𝒜₁)) := by
    rw [← spaceTranspose_directSum]; exact (isRankCritical_spaceTranspose_iff _).mpr hrcS
  refine ⟨⟨hrow1 hn₂ hrc, (primitivity_spaceTranspose_iff 𝒜₁).1.mp (hrow1 hm₂ hrcT)⟩,
    ⟨hrow1 hn₁ hrcS, (primitivity_spaceTranspose_iff 𝒜₂).1.mp (hrow1 hm₁ hrcST)⟩⟩

/-- Wong-sequence splitting for block-diagonal matrices `A₁ ⊕ A₂` and `X₁ ⊕ X₂`. -/
theorem wongDom_blockDiagMat {F : Type*} [Field F] {m₁ m₂ n₁ n₂ : ℕ}
    (A₁ X₁ : Matrix (Fin m₁) (Fin n₁) F) (A₂ X₂ : Matrix (Fin m₂) (Fin n₂) F) :
    ∀ k : ℕ,
      wongDom (blockDiagMat A₁ A₂) (blockDiagMat X₁ X₂) k =
        ((wongDom A₁ X₁ k).prod (wongDom A₂ X₂ k)).map (vecSumEquiv F n₁ n₂).toLinearMap
  | 0 => by simp
  | k + 1 => by
      simp only [wongDom, wongDom_blockDiagMat A₁ X₁ A₂ X₂ k]
      ext x
      let p := (vecSumEquiv F n₁ n₂).symm x
      have hx : x = vecSumEquiv F n₁ n₂ (p.1, p.2) := by
        change x = vecSumEquiv F n₁ n₂ ((vecSumEquiv F n₁ n₂).symm x); simp
      simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_prod, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨_, ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩, hEq⟩
        change (blockDiagMat X₁ X₂).mulVec (vecSumEquiv F n₁ n₂ (u₁, u₂)) =
          (blockDiagMat A₁ A₂).mulVec x at hEq
        rw [hx, blockDiagMat_mulVec_vecSumEquiv, blockDiagMat_mulVec_vecSumEquiv] at hEq
        have hp := (vecSumEquiv F m₁ m₂).injective hEq
        have hp1 : X₁.mulVec u₁ = A₁.mulVec p.1 := congrArg Prod.fst hp
        have hp2 : X₂.mulVec u₂ = A₂.mulVec p.2 := congrArg Prod.snd hp
        exact ⟨(p.1, p.2), ⟨⟨u₁, hu₁, hp1⟩, ⟨u₂, hu₂, hp2⟩⟩, hx.symm⟩
      · rintro ⟨⟨v₁, v₂⟩, ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩, rfl⟩
        refine ⟨vecSumEquiv F n₁ n₂ (u₁, u₂), ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, rfl⟩, ?_⟩
        change (blockDiagMat X₁ X₂).mulVec (vecSumEquiv F n₁ n₂ (u₁, u₂)) =
          (blockDiagMat A₁ A₂).mulVec (vecSumEquiv F n₁ n₂ (v₁, v₂))
        rw [blockDiagMat_mulVec_vecSumEquiv, blockDiagMat_mulVec_vecSumEquiv, h1, h2]

/-- **Repaired Theorem 6, Sufficiency (Using Pre-Primitivity and Theorem 1):**
If `𝒜₁, 𝒜₂` are rank-critical and **pre-primitive**, and `HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂))`,
then `directSum 𝒜₁ 𝒜₂` is rank-critical. -/
theorem directSum_rankCritical_of_prePrimitive {F : Type*} [Field F]
    {m₁ n₁ m₂ n₂ : ℕ} {𝒜₁ : RectMatSpace F m₁ n₁} {𝒜₂ : RectMatSpace F m₂ n₂}
    (hcard : HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)))
    (hrc₁ : IsRankCritical 𝒜₁) (hrc₂ : IsRankCritical 𝒜₂)
    (hpre₁ : IsPrePrimitive 𝒜₁) (hpre₂ : IsPrePrimitive 𝒜₂) :
    IsRankCritical (directSum 𝒜₁ 𝒜₂) := by
  have hcard₁ : HasCardGe F (2 * min m₁ n₁) := hcard.mono (by omega)
  have hcard₂ : HasCardGe F (2 * min m₂ n₂) := hcard.mono (by omega)
  have hrns₁ := rns_eq_of_isRankCritical hcard₁ hrc₁
  have hrns₂ := rns_eq_of_isRankCritical hcard₂ hrc₂
  refine isRankCritical_of_rns_eq hcard ?_
  apply Set.Subset.antisymm _ (subset_rns_of_card_ge_two_min hcard)
  intro X hXrns
  -- Extract the four blocks of `X`.
  let X' := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm X
  let X₁₁ : Matrix (Fin m₁) (Fin n₁) F := Matrix.toBlocks₁₁ X'
  let X₁₂ : Matrix (Fin m₁) (Fin n₂) F := Matrix.toBlocks₁₂ X'
  let X₂₁ : Matrix (Fin m₂) (Fin n₁) F := Matrix.toBlocks₂₁ X'
  let X₂₂ : Matrix (Fin m₂) (Fin n₂) F := Matrix.toBlocks₂₂ X'
  have hXeq : X = block4 X₁₁ X₁₂ X₂₁ X₂₂ := by
    simp [block4, X₁₁, X₁₂, X₂₁, X₂₂, X', Matrix.fromBlocks_toBlocks]
  -- Step 1 (`k = 0`): show `X₁₂ = 0` and `X₂₁ = 0` using ONLY pre-primitivity!
  have hX₁₂_zero : X₁₂ = 0 := by
    have hmap : Submodule.map X₁₂.mulVecLin (spanRegKer 𝒜₂) ≤ commonRegImg 𝒜₁ := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun ⟨A₂, hA₂⟩ => ?_
      intro v₂ hv₂
      rw [Submodule.mem_comap, mem_commonRegImg_iff]
      intro A₁ hA₁
      have hAreg : blockDiagMat A₁ A₂ ∈ regSet (directSum 𝒜₁ 𝒜₂) := by
        rw [regSet_directSum]; exact ⟨A₁, hA₁, A₂, hA₂, rfl⟩
      have hv_ker : vecSumEquiv F n₁ n₂ (0, v₂) ∈ LinearMap.ker (blockDiagMat A₁ A₂).mulVecLin := by
        have hv₂0 : A₂.mulVec v₂ = 0 := LinearMap.mem_ker.mp hv₂
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blockDiagMat_mulVec_vecSumEquiv,
          Matrix.mulVec_zero, hv₂0]
        exact map_zero _
      have hmem := mem_RND_iff.mp (rns_subset_rnd _ hXrns) (blockDiagMat A₁ A₂) hAreg _ hv_ker
      rw [hXeq, block4_mulVec_vecSumEquiv, Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero,
        zero_add] at hmem
      obtain ⟨w, hw⟩ := hmem
      let p := (vecSumEquiv F n₁ n₂).symm w
      have hw_eq : w = vecSumEquiv F n₁ n₂ (p.1, p.2) := by
        change w = vecSumEquiv F n₁ n₂ ((vecSumEquiv F n₁ n₂).symm w); simp
      rw [Matrix.mulVecLin_apply, hw_eq, blockDiagMat_mulVec_vecSumEquiv] at hw
      have hfst := congrArg Prod.fst ((vecSumEquiv F m₁ m₂).injective hw)
      exact ⟨p.1, hfst⟩
    rw [hpre₂.2, hpre₁.1] at hmap
    ext i j
    have hmem : X₁₂.mulVec (Pi.single j 1) ∈ (⊥ : Submodule F (Fin m₁ → F)) :=
      hmap ⟨Pi.single j 1, trivial, rfl⟩
    rw [Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_mul, mul_one] using congrFun hmem i
  have hX₂₁_zero : X₂₁ = 0 := by
    have hmap : Submodule.map X₂₁.mulVecLin (spanRegKer 𝒜₁) ≤ commonRegImg 𝒜₂ := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun ⟨A₁, hA₁⟩ => ?_
      intro v₁ hv₁
      rw [Submodule.mem_comap, mem_commonRegImg_iff]
      intro A₂ hA₂
      have hAreg : blockDiagMat A₁ A₂ ∈ regSet (directSum 𝒜₁ 𝒜₂) := by
        rw [regSet_directSum]; exact ⟨A₁, hA₁, A₂, hA₂, rfl⟩
      have hv_ker : vecSumEquiv F n₁ n₂ (v₁, 0) ∈ LinearMap.ker (blockDiagMat A₁ A₂).mulVecLin := by
        have hv₁0 : A₁.mulVec v₁ = 0 := LinearMap.mem_ker.mp hv₁
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blockDiagMat_mulVec_vecSumEquiv,
          Matrix.mulVec_zero, hv₁0]
        exact map_zero _
      have hmem := mem_RND_iff.mp (rns_subset_rnd _ hXrns) (blockDiagMat A₁ A₂) hAreg _ hv_ker
      rw [hXeq, block4_mulVec_vecSumEquiv, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero,
        add_zero] at hmem
      obtain ⟨w, hw⟩ := hmem
      let p := (vecSumEquiv F n₁ n₂).symm w
      have hw_eq : w = vecSumEquiv F n₁ n₂ (p.1, p.2) := by
        change w = vecSumEquiv F n₁ n₂ ((vecSumEquiv F n₁ n₂).symm w); simp
      rw [Matrix.mulVecLin_apply, hw_eq, blockDiagMat_mulVec_vecSumEquiv] at hw
      have hsnd := congrArg Prod.snd ((vecSumEquiv F m₁ m₂).injective hw)
      exact ⟨p.2, hsnd⟩
    rw [hpre₁.2, hpre₂.1] at hmap
    ext i j
    have hmem : X₂₁.mulVec (Pi.single j 1) ∈ (⊥ : Submodule F (Fin m₂ → F)) :=
      hmap ⟨Pi.single j 1, trivial, rfl⟩
    rw [Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_mul, mul_one] using congrFun hmem i
  have hXdiag : X = blockDiagMat X₁₁ X₂₂ := by
    rw [hXeq, hX₁₂_zero, hX₂₁_zero]; rfl
  -- Step 2: show `X₁₁ ∈ RNS 𝒜₁ = 𝒜₁` and `X₂₂ ∈ RNS 𝒜₂ = 𝒜₂` via `wongDom_blockDiagMat`.
  have hX₁₁_mem : X₁₁ ∈ 𝒜₁ := by
    change X₁₁ ∈ (𝒜₁ : Set _)
    rw [← hrns₁, mem_RNS_iff_all]
    intro A₁ hA₁ k
    obtain ⟨A₂, hA₂⟩ := regSet_nonempty 𝒜₂
    have hAreg : blockDiagMat A₁ A₂ ∈ regSet (directSum 𝒜₁ 𝒜₂) := by
      rw [regSet_directSum]; exact ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    have hw := mem_RNS_iff_all.mp hXrns (blockDiagMat A₁ A₂) hAreg k
    rw [hXdiag, wongImg, wongDom_blockDiagMat] at hw
    rintro _ ⟨v₁, hv₁, rfl⟩
    have hdom : vecSumEquiv F n₁ n₂ (v₁, 0) ∈
        ((wongDom A₁ X₁₁ (k + 1)).prod (wongDom A₂ X₂₂ (k + 1))).map
          (vecSumEquiv F n₁ n₂).toLinearMap :=
      ⟨(v₁, 0), ⟨hv₁, (wongDom A₂ X₂₂ (k + 1)).zero_mem⟩, rfl⟩
    have hmem := hw ⟨vecSumEquiv F n₁ n₂ (v₁, 0), hdom, rfl⟩
    rw [Matrix.mulVecLin_apply, blockDiagMat_mulVec_vecSumEquiv] at hmem
    obtain ⟨w, hw'⟩ := hmem
    let p := (vecSumEquiv F n₁ n₂).symm w
    have hw_eq : w = vecSumEquiv F n₁ n₂ (p.1, p.2) := by
      change w = vecSumEquiv F n₁ n₂ ((vecSumEquiv F n₁ n₂).symm w); simp
    rw [Matrix.mulVecLin_apply, hw_eq, blockDiagMat_mulVec_vecSumEquiv] at hw'
    exact ⟨p.1, congrArg Prod.fst ((vecSumEquiv F m₁ m₂).injective hw')⟩
  have hX₂₂_mem : X₂₂ ∈ 𝒜₂ := by
    change X₂₂ ∈ (𝒜₂ : Set _)
    rw [← hrns₂, mem_RNS_iff_all]
    intro A₂ hA₂ k
    obtain ⟨A₁, hA₁⟩ := regSet_nonempty 𝒜₁
    have hAreg : blockDiagMat A₁ A₂ ∈ regSet (directSum 𝒜₁ 𝒜₂) := by
      rw [regSet_directSum]; exact ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    have hw := mem_RNS_iff_all.mp hXrns (blockDiagMat A₁ A₂) hAreg k
    rw [hXdiag, wongImg, wongDom_blockDiagMat] at hw
    rintro _ ⟨v₂, hv₂, rfl⟩
    have hdom : vecSumEquiv F n₁ n₂ (0, v₂) ∈
        ((wongDom A₁ X₁₁ (k + 1)).prod (wongDom A₂ X₂₂ (k + 1))).map
          (vecSumEquiv F n₁ n₂).toLinearMap :=
      ⟨(0, v₂), ⟨(wongDom A₁ X₁₁ (k + 1)).zero_mem, hv₂⟩, rfl⟩
    have hmem := hw ⟨vecSumEquiv F n₁ n₂ (0, v₂), hdom, rfl⟩
    rw [Matrix.mulVecLin_apply, blockDiagMat_mulVec_vecSumEquiv] at hmem
    obtain ⟨w, hw'⟩ := hmem
    let p := (vecSumEquiv F n₁ n₂).symm w
    have hw_eq : w = vecSumEquiv F n₁ n₂ (p.1, p.2) := by
      change w = vecSumEquiv F n₁ n₂ ((vecSumEquiv F n₁ n₂).symm w); simp
    rw [Matrix.mulVecLin_apply, hw_eq, blockDiagMat_mulVec_vecSumEquiv] at hw'
    exact ⟨p.2, congrArg Prod.snd ((vecSumEquiv F m₁ m₂).injective hw')⟩
  exact ⟨X₁₁, hX₁₁_mem, X₂₂, hX₂₂_mem, hXdiag⟩

/-- **Repaired Theorem 6 (Exact Characterization of Direct Sums of Rank-Critical Matrix Spaces):**
Given rank-critical matrix spaces `𝒜₁ ≤ M(m₁ × n₁, F)` and `𝒜₂ ≤ M(m₂ × n₂, F)` with
`m₁, n₁, m₂, n₂ ≥ 1` and `|F| ≥ 2 · min(m₁ + m₂, n₁ + n₂)`, their direct sum `𝒜₁ ⊕ 𝒜₂` is
rank-critical if and only if BOTH `𝒜₁` and `𝒜₂` are **pre-primitive** (NOT necessarily primitive). -/
theorem lq17_theorem6_repaired {F : Type*} [Field F]
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) (hm₂ : 1 ≤ m₂) (hn₂ : 1 ≤ n₂)
    {𝒜₁ : RectMatSpace F m₁ n₁} {𝒜₂ : RectMatSpace F m₂ n₂}
    (hcard : HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)))
    (hrc₁ : IsRankCritical 𝒜₁) (hrc₂ : IsRankCritical 𝒜₂) :
    IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrePrimitive 𝒜₁ ∧ IsPrePrimitive 𝒜₂ :=
  ⟨directSum_rankCritical_imp_prePrimitive hm₁ hn₁ hm₂ hn₂,
    fun ⟨h1, h2⟩ => directSum_rankCritical_of_prePrimitive hcard hrc₁ hrc₂ h1 h2⟩

/-- **Corollary Recovering `"primitive"` Under Explicit Non-Degeneracy:**
Under the additional hypotheses `IsNonDegenerate 𝒜₁` and `IsNonDegenerate 𝒜₂`, `𝒜₁ ⊕ 𝒜₂` is
rank-critical if and only if `𝒜₁` and `𝒜₂` are **primitive**. -/
theorem lq17_theorem6_primitive_of_nonDegenerate {F : Type*} [Field F]
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) (hm₂ : 1 ≤ m₂) (hn₂ : 1 ≤ n₂)
    {𝒜₁ : RectMatSpace F m₁ n₁} {𝒜₂ : RectMatSpace F m₂ n₂}
    (hcard : HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)))
    (hrc₁ : IsRankCritical 𝒜₁) (hrc₂ : IsRankCritical 𝒜₂)
    (hnd₁ : IsNonDegenerate 𝒜₁) (hnd₂ : IsNonDegenerate 𝒜₂) :
    IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrimitive 𝒜₁ ∧ IsPrimitive 𝒜₂ := by
  rw [lq17_theorem6_repaired hm₁ hn₁ hm₂ hn₂ hcard hrc₁ hrc₂]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨hnd₁, h1.1, h1.2⟩, ⟨hnd₂, h2.1, h2.2⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.2.1, h1.2.2⟩, ⟨h2.2.1, h2.2.2⟩⟩

/-- **Counterexample A Refuting Published Theorem 6 (`{0}_{1×1} ⊕ {0}_{1×1}`):**
Over every field `F`, both `{0}_{1×1}` summands are rank-critical and `{0}_{1×1} ⊕ {0}_{1×1}` is
rank-critical, yet `{0}_{1×1}` is NOT primitive. -/
theorem ceA_zero_directSum_zero (F : Type*) [Field F] :
    IsRankCritical (⊥ : RectMatSpace F 1 1) ∧
    IsRankCritical (directSum (⊥ : RectMatSpace F 1 1) (⊥ : RectMatSpace F 1 1)) ∧
    ¬ IsPrimitive (⊥ : RectMatSpace F 1 1) := by
  have hEq : directSum (⊥ : RectMatSpace F 1 1) (⊥ : RectMatSpace F 1 1) =
      (⊥ : RectMatSpace F 2 2) := by
    ext M
    simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨A₁, hA₁, A₂, hA₂, rfl⟩
      rw [Submodule.mem_bot] at hA₁ hA₂
      subst hA₁ hA₂
      simp [blockDiagMat, block4, Matrix.fromBlocks_zero]
    · rintro rfl
      exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _,
        by simp [blockDiagMat, block4, Matrix.fromBlocks_zero]⟩
  exact ⟨isRankCritical_bot 1 1, hEq ▸ isRankCritical_bot 2 2, not_isPrimitive_bot (Or.inl le_rfl)⟩

/-- **Counterexample B Refuting Published Theorem 6 (`{0}_{1×1} ⊕ so_3(F) ≤ M(4 × 4, F)`):**
Over every field `F` with `|F| ≥ 8`, both `{0}_{1×1}` and `skew3Space F` are rank-critical and
their direct sum is rank-critical, yet `{0}_{1×1}` is NOT primitive. -/
theorem ceB_zero_directSum_skew3 {F : Type*} [Field F] (hcard : HasCardGe F 8) :
    IsRankCritical (⊥ : RectMatSpace F 1 1) ∧
    IsRankCritical (skew3Space F) ∧
    IsRankCritical (directSum (⊥ : RectMatSpace F 1 1) (skew3Space F)) ∧
    ¬ IsPrimitive (⊥ : RectMatSpace F 1 1) := by
  have hrc1 := isRankCritical_bot (F := F) 1 1
  have hrc2 := isRankCritical_skew3Space (hcard.mono (by omega))
  have hprim2 := isPrimitive_skew3Space F
  have hrcSum := directSum_rankCritical_of_prePrimitive (by simpa using hcard) hrc1 hrc2
    (isPrePrimitive_bot 1 1) ⟨hprim2.2.1, hprim2.2.2⟩
  exact ⟨hrc1, hrc2, hrcSum, not_isPrimitive_bot (Or.inl le_rfl)⟩

/-- Zero-column-padded `3 × 4` matrix space `[so_3(F) | 0] ≤ M(3 × 4, F)` (a **nonzero**
degenerate, pre-primitive, rank-critical matrix space). -/
def paddedSkew3Space (F : Type*) [Field F] : RectMatSpace F 3 4 :=
  rowPadFree (r := 3) (s := 3) 0 1 (skew3Space F)

/-- **Counterexample C Refuting Published Theorem 6 (`[so_3(F) | 0] ⊕ {0}_{1×1} ≤ M(4 × 5, F)`):**
Even excluding the zero space, `paddedSkew3Space F` is **nonzero**, rank-critical, and
pre-primitive, `{0}_{1×1}` is rank-critical, and `paddedSkew3Space F ⊕ {0}_{1×1}` IS rank-critical
(for `|F| ≥ 8`), yet NEITHER summand is primitive! -/
theorem ceC_paddedSkew3_directSum_zero {F : Type*} [Field F] (hcard : HasCardGe F 8) :
    paddedSkew3Space F ≠ ⊥ ∧
    IsRankCritical (paddedSkew3Space F) ∧
    IsRankCritical (⊥ : RectMatSpace F 1 1) ∧
    IsRankCritical (directSum (paddedSkew3Space F) (⊥ : RectMatSpace F 1 1)) ∧
    ¬ IsPrimitive (paddedSkew3Space F) ∧
    ¬ IsPrimitive (⊥ : RectMatSpace F 1 1) := by
  have hprim := isPrimitive_skew3Space F
  have hrc_sk := isRankCritical_skew3Space (hcard.mono (by omega))
  have hb : 0 + spaceRank (skew3Space F) < 3 + 1 := by rw [spaceRank_skew3Space]; omega
  have hrc_pad : IsRankCritical (paddedSkew3Space F) :=
    isRankCritical_rowPadFree hb hrc_sk hprim.2.1
  have hcol_pad : IsColPrimitive (paddedSkew3Space F) :=
    isColPrimitive_rowPadFree hb hprim.2.2
  have hrow_pad : IsRowPrimitive (paddedSkew3Space F) := by
    rw [IsRowPrimitive, eq_bot_iff]
    intro u hu
    have hu' : u ∈ commonRegImg (skew3Space F) := by
      rw [mem_commonRegImg_iff]
      intro Q hQ
      have hMreg : stackRows (0 : Matrix (Fin 0) (Fin 4) F) (padRightZero 1 Q) ∈
          regSet (paddedSkew3Space F) := by
        refine ⟨⟨0, Q, hQ.1, rfl⟩, ?_⟩
        have hsp : spaceRank (paddedSkew3Space F) = spaceRank (skew3Space F) := by
          simpa [paddedSkew3Space] using spaceRank_rowPadFree (𝒬 := skew3Space F) (p := 0) (t := 1)
            (by rw [spaceRank_skew3Space]; omega)
        have hEqM : stackRows (0 : Matrix (Fin 0) (Fin 4) F) (padRightZero 1 Q) =
            padRightZero 1 Q := by ext i j; simp [stackRows]
        rw [hEqM, rank_padRightZero, hQ.2, hsp]
      have hmem := mem_commonRegImg_iff.mp hu _ hMreg
      have hrange := (rowPadFree_reg_range (𝒬 := skew3Space F) (p := 0) (t := 1)
        (by rw [spaceRank_skew3Space]; omega) hQ.1 hMreg).2 u
      simpa using hrange.mp hmem
    rwa [hprim.2.1] at hu'
  have hne_bot : paddedSkew3Space F ≠ ⊥ := by
    intro hbot
    have hsp := spaceRank_rowPadFree (𝒬 := skew3Space F) (p := 0) (t := 1)
      (by rw [spaceRank_skew3Space]; omega)
    change spaceRank (paddedSkew3Space F) = 0 + spaceRank (skew3Space F) at hsp
    rw [hbot, spaceRank_bot, spaceRank_skew3Space] at hsp
    omega
  have hnot_prim : ¬ IsPrimitive (paddedSkew3Space F) := by
    rintro ⟨⟨hker0, -⟩, -, -⟩
    let e3 : Fin 4 → F := Pi.single 3 1
    have he3_ker : e3 ∈ commonKer (paddedSkew3Space F) := by
      rw [mem_commonKer_iff]
      rintro _ ⟨D, Q, -, rfl⟩
      ext i
      simp [stackRows, padRightZero, Matrix.mulVec, dotProduct, e3, Fin.sum_univ_four]
    rw [hker0, Submodule.mem_bot] at he3_ker
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [e3] using congrFun he3_ker 3)
  have hrcSum := directSum_rankCritical_of_prePrimitive (by simpa using hcard)
    hrc_pad (isRankCritical_bot 1 1) ⟨hrow_pad, hcol_pad⟩ (isPrePrimitive_bot 1 1)
  exact ⟨hne_bot, hrc_pad, isRankCritical_bot 1 1, hrcSum, hnot_prim,
    not_isPrimitive_bot (Or.inl le_rfl)⟩

/-- **Formal Refutation of Printed Theorem 6 (`[LQ17-E1]`):**
Over any field `F` with `HasCardGe F 8` (including `ℚ` and every infinite field), the published
claim that `IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrimitive 𝒜₁ ∧ IsPrimitive 𝒜₂` is **FALSE**
even when restricting to nonzero matrix spaces `𝒜₁`! -/
theorem lq17_printed_theorem6_refuted {F : Type*} [Field F] (hcard : HasCardGe F 8) :
    ¬ (∀ (m₁ n₁ m₂ n₂ : ℕ) (𝒜₁ : RectMatSpace F m₁ n₁) (𝒜₂ : RectMatSpace F m₂ n₂),
        1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
        HasCardGe F (2 * min (m₁ + m₂) (n₁ + n₂)) →
        IsRankCritical 𝒜₁ → IsRankCritical 𝒜₂ →
        (IsRankCritical (directSum 𝒜₁ 𝒜₂) ↔ IsPrimitive 𝒜₁ ∧ IsPrimitive 𝒜₂)) := by
  intro hclaim
  obtain ⟨-, hrc1, hrc2, hrcSum, hnot1, -⟩ := ceC_paddedSkew3_directSum_zero hcard
  have hprim := (hclaim 3 4 1 1 (paddedSkew3Space F) ⊥
    (by omega) (by omega) (by omega) (by omega) (by simpa using hcard) hrc1 hrc2).mp hrcSum
  exact hnot1 hprim.1

/-- **Sharpness Control (`NC24`, Field-Free Necessity on Non-Singular `M(1 × 2, GF(2)) ⊕ {0}_{1×1}`):**
Over `ZMod 2`, `⊤ ≤ M(1 × 2, ZMod 2)` is rank-critical yet NOT row-primitive, and its direct sum
with `{0}_{1×1}` is NOT rank-critical (verified directly from field-free necessity). -/
theorem nc24_nonsingular_gf2_directSum :
    IsRankCritical (⊤ : RectMatSpace (ZMod 2) 1 2) ∧
    ¬ IsPrePrimitive (⊤ : RectMatSpace (ZMod 2) 1 2) ∧
    ¬ IsRankCritical (directSum (⊤ : RectMatSpace (ZMod 2) 1 2) (⊥ : RectMatSpace (ZMod 2) 1 1)) := by
  have hnot_pre : ¬ IsPrePrimitive (⊤ : RectMatSpace (ZMod 2) 1 2) := by
    intro hpre
    have hsing := isPrePrimitive_isSingular_of_pos hpre (by omega) (by omega)
    unfold IsSingular at hsing
    rw [spaceRank_top] at hsing
    omega
  exact ⟨isRankCritical_top 1 2, hnot_pre, fun hrc =>
    hnot_pre (directSum_rankCritical_imp_prePrimitive (by omega) (by omega) (by omega) (by omega) hrc).1⟩

/-- **Sharpness Control (`NC25`, Positive-Dimension Guard `1 ≤ m₁, n₁, m₂, n₂` in Theorem 6):**
When `m₂ = n₂ = 0`, `M(1 × 1, F) ⊕ M(0 × 0, F)` IS rank-critical even though `M(1 × 1, F)` is NOT
pre-primitive, proving the positivity hypotheses in repaired Theorem 6 are sharp. -/
theorem nc25_zero_dim_guard (F : Type*) [Field F] :
    IsRankCritical (directSum (⊤ : RectMatSpace F 1 1) (⊤ : RectMatSpace F 0 0)) ∧
    ¬ IsPrePrimitive (⊤ : RectMatSpace F 1 1) := by
  have hEq : directSum (⊤ : RectMatSpace F 1 1) (⊤ : RectMatSpace F 0 0) =
      (⊤ : RectMatSpace F (1 + 0) (1 + 0)) := by
    ext M
    simp only [Submodule.mem_top, iff_true]
    refine ⟨M, trivial, 0, trivial, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + 0)) = Sum.inl 0 := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    simp [blockDiagMat, block4, h0]
  have hnot_pre : ¬ IsPrePrimitive (⊤ : RectMatSpace F 1 1) := by
    intro hpre
    have hsing := isPrePrimitive_isSingular_of_pos hpre (by omega) (by omega)
    unfold IsSingular at hsing
    rw [spaceRank_top] at hsing
    omega
  refine ⟨?_, hnot_pre⟩
  rw [hEq]
  exact isRankCritical_top 1 1

end PNP.LQ17PrimitiveDecompAndDirectSum
