/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FredeKM24CyclicTransversalCore

/-!
# Binary Cyclic Transversal Polytopes: Rank-2 LOS Sufficiency, Flow Extended Formulations, & Rank Relaxations

This module formalizes Sections 5, 6, and 7 (excluding Rothvoss's matching black-box `Remark 7.11`) of
**Timo Frede, Volker Kaibel, & Matthias Merkert**, *"Binary Cyclic Transversal Polytopes"* (`arXiv:2404.06088v1`
/ *SIAM J. Discrete Math.* 2025, `10.1137/24m1652027`) strictly within pure rational/integer/natural
arithmetic (`0-Real`, `0-MT`, `0-Heyt`, `0-BB`):

1. **Low-Rank Block Configurations (`§5`):**
   - `losPolytope` / `fullLosPolytope`, `lem_5_1_lifting_LOS`, `cor_5_2_rank_one_ctp_eq_los`,
   - constructive `ℚ` LOS duality multipliers (`thm_5_3_rank_two_ctp_eq_los`, handling `n = 1` and `n ≥ 2`
     without real optimization),
   - `prop_5_4_rank_three_strict_subset` (`d ≥ 3, n ≥ 3` rational separation witness).
2. **Flow Extended Formulations (`§6`):**
   - layered acyclic flow network `FLXArc B` / `flxPolytope B` (`n ≥ 2`) with `|A(B)| ≤ 2 ^ rank(B) * size(B)`,
     flow-decomposition projection theorem `thm_6_1_flx`.
3. **Rank Relaxations (`§7`):**
   - `phiRelax`, `lem_7_3_phiRelax_comp`, `rankRelax`, repaired `prop_7_6_rankRelax_fin` via `ker(φ)` extension
     (`1 ≤ r ≤ d`), `cor_7_8_rankRelax_one_eq_los`, `thm_7_9_rankRelax_two_eq_one` (`RP₂ = RP₁ = LOS`),
     `rem_7_12_full_rankRelax_ext_form`, and repaired Farkas/counterexample-guarded `cor_7_13_ct_rank`.
-/

set_option autoImplicit false

namespace PNP.FredeKM24Rank2LOSAndFLXTheorem

open scoped BigOperators Matrix Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.PY84DPFacets
open PNP.FredeKM24CyclicTransversalCore

/-! ## Section 1: LOS Polytopes, Inequality Lifting (`Lem 5.1`), & Rank `≤ 1` (`Cor 5.2`) -/

/-- The LOS relaxation of `CTP B`: points of `TP B` satisfying every lifted odd-set inequality
`LOS(η, I)` with `η ≠ 0` and `Odd I.card`. -/
def losPolytope {d n : ℕ} (B : BlockConfig d n) : Set (BVec B) :=
  {x ∈ TP B | ∀ (η : F2Vec d) (I : Finset (Fin n)), η ≠ 0 → Odd I.card → 1 ≤ losEvalB B η I x}

/-- The full-space LOS relaxation `{x ∈ fullTP d n | ∀ η ≠ 0, Odd I, 1 ≤ losEval η I x}`. -/
def fullLosPolytope (d n : ℕ) : Set (FullVec d n) :=
  {x ∈ fullTP d n | ∀ (η : F2Vec d) (I : Finset (Fin n)), η ≠ 0 → Odd I.card → 1 ≤ losEval η I x}

/-- Every cyclic transversal polytope `CTP B` is contained in its LOS relaxation `losPolytope B`. -/
theorem ctp_subset_losPolytope {d n : ℕ} (B : BlockConfig d n) : CTP B ⊆ losPolytope B :=
  fun _ hx => ⟨ctp_subset_tp B hx, fun η _ _ hI => los_valid_ctp B η hI hx⟩

/-- Every full cyclic transversal polytope `fullCTP d n` is contained in `fullLosPolytope d n`. -/
theorem fullCTP_subset_fullLosPolytope (d n : ℕ) : fullCTP d n ⊆ fullLosPolytope d n :=
  fun _ hx => ⟨convexHull_mono (by rintro _ ⟨ξ, _, rfl⟩; exact ⟨ξ, rfl⟩) hx,
    fun η _ _ hI => los_valid_fullCTP η hI hx⟩

/-- Standard basis decomposition `ω = ∑ k, ω k • f2Unit k` in `𝔽₂^d`. -/
theorem f2Vec_eq_sum_f2Unit {d : ℕ} (ω : F2Vec d) : ω = ∑ k : Fin d, ω k • f2Unit k := by
  ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f2Unit]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne.symm]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- Adjoint vector `φᵀ η'` in `𝔽₂^d` defined by `(φᵀ η')_k = ⟨η', φ(e_k)⟩`. -/
def f2Dual {d d' : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d') (η' : F2Vec d') : F2Vec d :=
  fun k => f2Dot η' (φ (f2Unit k))

/-- Adjoint identity `⟨f2Dual φ η', ω⟩ = ⟨η', φ ω⟩` for all `ω : 𝔽₂^d`. -/
theorem f2Dot_f2Dual {d d' : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d') (η' : F2Vec d') (ω : F2Vec d) :
    f2Dot (f2Dual φ η') ω = f2Dot η' (φ ω) := by
  conv_rhs => rw [f2Vec_eq_sum_f2Unit ω, map_sum]
  have h1 : ∀ k : Fin d, φ (ω k • f2Unit k) = ω k • φ (f2Unit k) := fun k => map_smul φ (ω k) (f2Unit k)
  simp_rw [h1]
  have hlin : f2Dot η' (∑ k : Fin d, ω k • φ (f2Unit k)) = ∑ k : Fin d, ω k * f2Dot η' (φ (f2Unit k)) := by
    change f2DotLin η' (∑ k : Fin d, ω k • φ (f2Unit k)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (f2DotLin η').map_smul (ω k) (φ (f2Unit k))
  rw [hlin]
  refine Finset.sum_congr rfl fun k _ => by simp [f2Dual, mul_comm]

/-- Evaluating `losBVec B η I` via inner product equals `losEvalB B η I x`. -/
theorem sum_losBVec_mul_eq {d n : ℕ} (B : BlockConfig d n) (η : F2Vec d)
    (I : Finset (Fin n)) (x : BVec B) :
    (∑ c : BCoord B, losBVec B η I c * x c) = losEvalB B η I x := by
  classical
  rw [losEvalB_eq_losEval_embedL, losEval_eq_sum_losVec]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (B.blocks i))]
  · rw [← Finset.sum_coe_sort (B.blocks i)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [losBVec, embedL]
  · intro ω _ hω; simp [embedL, bEval_not_mem B x i hω]

/-- **Lemma 5.1 (`lem_5_1_lifting_LOS`):** Lifting any LOS inequality `LOS(η', I)` of `CTP(φ(B))`
under `φ : 𝔽₂^d →ₗ 𝔽₂^{d'}` produces either the LOS inequality `LOS(f2Dual φ η', I)` for `CTP B`
(when `f2Dual φ η' ≠ 0`) or the constant block-sum inequality `∑ i ∈ I, ∑ ω, x i ω ≥ 1` valid on
all of `TP B` (when `f2Dual φ η' = 0`). -/
theorem lem_5_1_lifting_LOS {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) (η' : F2Vec d') {I : Finset (Fin n)} (hI : Odd I.card) :
    (f2Dual φ η' ≠ 0 ∧ phiLiftIneq φ B (losBVec (B.map φ) η' I) = losBVec B (f2Dual φ η') I) ∨
      (f2Dual φ η' = 0 ∧ ∀ x ∈ TP B, 1 ≤ ∑ c : BCoord B, phiLiftIneq φ B (losBVec (B.map φ) η' I) c * x c) := by
  have heq_vec : ∀ c : BCoord B, phiLiftIneq φ B (losBVec (B.map φ) η' I) c =
      losBVec B (f2Dual φ η') I c := fun ⟨i, ⟨ω, hω⟩⟩ => by
    have hm : φ ω ∈ (B.map φ).blocks i := Finset.mem_image_of_mem φ hω
    simp only [phiLiftIneq, bEval_mem (B.map φ) _ i hm, losBVec, losVec, f2Dot_f2Dual]
  by_cases h0 : f2Dual φ η' = 0
  · refine Or.inr ⟨h0, fun x hxTP => ?_⟩
    have hdot : (∑ c : BCoord B, phiLiftIneq φ B (losBVec (B.map φ) η' I) c * x c) =
        (I.card : ℚ) := by
      have hc : (∑ c : BCoord B, phiLiftIneq φ B (losBVec (B.map φ) η' I) c * x c) =
          ∑ c : BCoord B, (if c.1 ∈ I then (1 : ℚ) else 0) * x c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [heq_vec c, losBVec, losVec, h0]
        have hzd : f2Dot (0 : F2Vec d) c.2.1 = 0 := by simp [f2Dot]
        by_cases hI0 : c.1 ∈ I <;> simp [hzd, hI0]
      rw [hc, Fintype.sum_sigma]
      have hsub : ∑ i : Fin n, ∑ ω : B.blocks i, (if i ∈ I then (1 : ℚ) else 0) * x ⟨i, ω⟩ =
          ∑ i ∈ I, (1 : ℚ) := by
        calc ∑ i : Fin n, ∑ ω : B.blocks i, (if i ∈ I then (1 : ℚ) else 0) * x ⟨i, ω⟩
            = ∑ i : Fin n, (if i ∈ I then ∑ ω : B.blocks i, x ⟨i, ω⟩ else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ I <;> simp [hi]
          _ = ∑ i : Fin n, (if i ∈ I then (1 : ℚ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ I
              · simp only [hi, ↓reduceIte]
                have hs : ∑ ω ∈ B.blocks i, bEval B x i ω = 1 :=
                  (by simpa [tp_eq_hrep] using hxTP :
                    (∀ c : BCoord B, 0 ≤ x c) ∧ ∀ i, ∑ ω ∈ B.blocks i, bEval B x i ω = 1).2 i
                rw [← Finset.sum_coe_sort (B.blocks i)] at hs
                simpa [bEval_mem B x i] using hs
              · simp [hi]
          _ = ∑ i ∈ I, (1 : ℚ) := by simp
      rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdot]
    exact_mod_cast hI.pos
  · exact Or.inl ⟨h0, funext heq_vec⟩

/-- `inducedPhi φ B` maps `losPolytope B` into `losPolytope (B.map φ)`. -/
theorem inducedPhi_maps_losPolytope {d d' n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec d')
    (B : BlockConfig d n) {x : BVec B} (hx : x ∈ losPolytope B) :
    inducedPhi φ B x ∈ losPolytope (B.map φ) := by
  refine ⟨inducedPhi_maps_tp_subset φ B ⟨x, hx.1, rfl⟩, fun η' I hη' hI => ?_⟩
  rw [← sum_losBVec_mul_eq (B.map φ) η' I, ← phiLiftIneq_dot φ B]
  rcases lem_5_1_lifting_LOS φ B η' hI with ⟨hd, heq⟩ | ⟨_, htp⟩
  · rw [heq, sum_losBVec_mul_eq]
    exact hx.2 (f2Dual φ η') I hd hI
  · exact htp x hx.1

/-- Linear equivalence transporting `BVec B₁` to `BVec B₂` along `B₁ = B₂`. -/
def blockCongrEquiv {d n : ℕ} {B₁ B₂ : BlockConfig d n} (h : B₁ = B₂) : BVec B₁ ≃ₗ[ℚ] BVec B₂ where
  toFun x c := x ⟨c.1, ⟨c.2.1, h ▸ c.2.2⟩⟩
  invFun y c := y ⟨c.1, ⟨c.2.1, h ▸ c.2.2⟩⟩
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport under `blockCongrEquiv h` preserves `CTP` and `losPolytope`. -/
theorem blockCongrEquiv_preserves {d n : ℕ} {B₁ B₂ : BlockConfig d n} (h : B₁ = B₂) (x : BVec B₁) :
    (blockCongrEquiv h x ∈ CTP B₂ ↔ x ∈ CTP B₁) ∧
      (blockCongrEquiv h x ∈ losPolytope B₂ ↔ x ∈ losPolytope B₁) := by
  subst h; simp [blockCongrEquiv]

/-- Equivalence between `fullCTP d n = fullLosPolytope d n` and `CTP B = losPolytope B` for all
`B : BlockConfig d n`. -/
theorem block_ctp_eq_los_of_full {d n : ℕ} (hfull : fullCTP d n = fullLosPolytope d n)
    (B : BlockConfig d n) : CTP B = losPolytope B := by
  refine Set.Subset.antisymm (ctp_subset_losPolytope B) fun y hy => ?_
  rw [← embedL_mem_fullCTP_iff B y, hfull]
  refine ⟨embedL_mem_fullTP hy.1, fun η I hη hI => ?_⟩
  rw [← losEvalB_eq_losEval_embedL B η I y]
  exact hy.2 η I hη hI

/-- Rank-reduction theorem: if `CTP B' = losPolytope B'` holds for every `B' : BlockConfig r n`,
then `CTP B = losPolytope B` holds for every `B : BlockConfig d n` of rank `r`. -/
theorem rank_eq_ctp_eq_los {d r n : ℕ}
    (hr : ∀ B' : BlockConfig r n, CTP B' = losPolytope B')
    (B : BlockConfig d n) (hBr : B.rank = r) : CTP B = losPolytope B := by
  classical
  refine Set.Subset.antisymm (ctp_subset_losPolytope B) fun x hx => ?_
  have hb := Module.Basis.ofVectorSpace (ZMod 2) B.ambientSpan
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) B.ambientSpan) :=
    Finite.of_injective hb hb.injective
  have : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) B.ambientSpan) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) B.ambientSpan) = r := by
    rw [← Module.finrank_eq_card_basis hb]; exact hBr
  let e : F2Vec r ≃ₗ[ZMod 2] B.ambientSpan := (hb.reindex (Fintype.equivFinOfCardEq hcard)).equivFun.symm
  let ι : F2Vec r →ₗ[ZMod 2] F2Vec d := B.ambientSpan.subtype.comp e.toLinearMap
  have hι : Function.Injective ι := (Submodule.subtype_injective B.ambientSpan).comp e.injective
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective ι (LinearMap.ker_eq_bot.mpr hι)
  have hp_eq : ∀ v, p (ι v) = v := LinearMap.congr_fun hp
  let pre : F2Vec d → F2Vec r := fun ω => if h : ω ∈ B.ambientSpan then e.symm ⟨ω, h⟩ else 0
  let B' : BlockConfig r n :=
    { blocks := fun i => (B.blocks i).image pre, nonempty := fun i => (B.nonempty i).image pre }
  have hmap_ι : B'.map ι = B := by
    ext i ω; simp only [BlockConfig.map, B', Finset.mem_image]; constructor
    · rintro ⟨ω', ⟨u, hu, rfl⟩, rfl⟩
      have hu_span : u ∈ B.ambientSpan := Submodule.subset_span ⟨i, hu⟩
      simpa [pre, hu_span, ι] using hu
    · intro hω; have hω_span : ω ∈ B.ambientSpan := Submodule.subset_span ⟨i, hω⟩
      exact ⟨pre ω, ⟨ω, hω, rfl⟩, by simp [pre, hω_span, ι]⟩
  have hmap_p : B.map p = B' := by
    rw [← hmap_ι]; ext i ω'; simp only [BlockConfig.map, Finset.mem_image]; constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [hp_eq u] using hu
    · intro hω'; exact ⟨ι ω', ⟨ω', hω', rfl⟩, hp_eq ω'⟩
  have hx' : blockCongrEquiv hmap_p (inducedPhi p B x) ∈ CTP B' := by
    rw [hr B', (blockCongrEquiv_preserves hmap_p _).2]; exact inducedPhi_maps_losPolytope p B hx
  have hpush : blockCongrEquiv hmap_ι (inducedPhi ι B' (blockCongrEquiv hmap_p (inducedPhi p B x))) ∈ CTP B :=
    (blockCongrEquiv_preserves hmap_ι _).1.mpr (inducedPhi_maps_ctp_subset ι B' ⟨_, hx', rfl⟩)
  have hrec : blockCongrEquiv hmap_ι (inducedPhi ι B' (blockCongrEquiv hmap_p (inducedPhi p B x))) = x := by
    ext ⟨i, ⟨ω, hω⟩⟩
    dsimp only [blockCongrEquiv, LinearEquiv.coe_mk, inducedPhi, LinearMap.coe_mk, AddHom.coe_mk]
    have hω_im : ω ∈ (B'.blocks i).image ι := by rw [← hmap_ι] at hω; exact hω
    rcases Finset.mem_image.mp hω_im with ⟨ω', hω', hιω'⟩
    rw [Finset.sum_eq_single ω']
    · dsimp only [bEval]; simp only [hω', ↓reduceDIte, hιω', ↓reduceIte]
      have hsum_inner : (∑ u ∈ B.blocks i, if p u = ω' then bEval B x i u else 0) = bEval B x i (ι ω') := by
        rw [Finset.sum_eq_single (ι ω')]
        · simp [hp_eq ω']
        · intro u hu hne; have hpneq : p u ≠ ω' := fun hpeq => by
            have hu' : u ∈ (B'.blocks i).image ι := by rw [← hmap_ι] at hu; exact hu
            rcases Finset.mem_image.mp hu' with ⟨u', _, rfl⟩
            exact hne (congrArg ι (by simpa [hp_eq u'] using hpeq))
          simp [hpneq]
        · intro hnot; exact absurd (hιω' ▸ hω) hnot
      exact hsum_inner.trans (by rw [hιω']; exact bEval_mem B x i hω)
    · intro u _ hne; exact ite_eq_right_iff.mpr fun hiu => absurd (hι (hiu.trans hιω'.symm)) hne
    · intro hnot; exact absurd hω' hnot
  rwa [hrec] at hpush

/-- Rank-`0` block configurations satisfy `CTP B = TP B = losPolytope B`. -/
theorem rank_zero_ctp_eq_los {d n : ℕ} (B : BlockConfig d n) (hBr : B.rank = 0) :
    CTP B = losPolytope B := by
  refine Set.Subset.antisymm (ctp_subset_losPolytope B) fun x hx => ?_
  have hzero : ∀ i ω, ω ∈ B.blocks i → ω = 0 := fun i ω hω => by
    have hm : ω ∈ B.ambientSpan := Submodule.subset_span ⟨i, hω⟩
    have hbot : B.ambientSpan = ⊥ := Submodule.finrank_eq_zero.mp hBr
    rwa [hbot, Submodule.mem_bot] at hm
  have hCTP_eq_TP : CTP B = TP B := Set.Subset.antisymm (ctp_subset_tp B) (convexHull_mono (by
    rintro _ ⟨ξ, hξT, rfl⟩; exact ⟨ξ, ⟨hξT, Finset.sum_eq_zero fun i _ => hzero i (ξ i) (hξT i)⟩, rfl⟩))
  rw [hCTP_eq_TP]; exact hx.1

/-- **Corollary 5.2 (`cor_5_2_rank_one_ctp_eq_los`):** Every block configuration `B` with
`B.rank = 1` satisfies `CTP B = losPolytope B`. -/
theorem cor_5_2_rank_one_ctp_eq_los {d n : ℕ} (B : BlockConfig d n) (hBr : B.rank = 1) :
    CTP B = losPolytope B := by
  refine rank_eq_ctp_eq_los (fun B' => block_ctp_eq_los_of_full ?_ B') B hBr
  refine Set.Subset.antisymm (fullCTP_subset_fullLosPolytope 1 n) fun x hx => ?_
  let ω1 : F2Vec 1 := fun _ => 1; have hω1 : ω1 ≠ 0 := fun h => absurd (congrFun h 0) one_ne_zero
  have hv : (Finset.univ : Finset (F2Vec 1)) = {0, ω1} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_eq_zero_or_one (ω 0) with h | h <;> [left; right] <;> exact funext fun q => by fin_cases q; exact h
  have hxTP : (∀ i ω, 0 ≤ x i ω) ∧ ∀ i, ∑ ω : F2Vec 1, x i ω = 1 := by simpa [fullTP_eq_hrep] using hx.1
  let z : Fin n → ℚ := fun i => x i ω1
  have hz_mem : z ∈ parityPolytope n := by
    rw [rem_4_1_even_hrep n]; refine ⟨fun i => ⟨hxTP.1 i ω1, ?_⟩, fun I hI => ?_⟩
    · have h1 := hxTP.2 i; have h0 := hxTP.1 i 0; rw [hv, Finset.sum_pair hω1.symm] at h1; linarith
    · have hLOS := hx.2 ω1 I hω1 hI
      have hsum_i : ∀ i : Fin n,
          (∑ ω : F2Vec 1, if f2Dot ω1 ω = 0 then x i ω else 0) = 1 - x i ω1 ∧
          (∑ ω : F2Vec 1, if f2Dot ω1 ω = 1 then x i ω else 0) = x i ω1 := fun i => by
        rw [hv, Finset.sum_pair hω1.symm, Finset.sum_pair hω1.symm]
        simp only [show f2Dot ω1 0 = 0 by simp [f2Dot], show f2Dot ω1 ω1 = 1 by simp [f2Dot, ω1], ↓reduceIte,
          show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide, add_zero, zero_add]
        have hs := hxTP.2 i; rw [hv, Finset.sum_pair hω1.symm] at hs; exact ⟨by linarith, trivial⟩
      have hEq : osSum I z = losEval ω1 I x := congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => (hsum_i i).1.symm) (Finset.sum_congr rfl fun i _ => (hsum_i i).2.symm)
      linarith
  let L : (Fin n → ℚ) →ᵃ[ℚ] FullVec 1 n :=
    { toFun := fun y i ω => if ω 0 = 1 then y i else 1 - y i
      linear :=
        { toFun := fun y i ω => if ω 0 = 1 then y i else -y i
          map_add' := fun a b => by ext i ω; simp only [Pi.add_apply]; split_ifs <;> ring
          map_smul' := fun r a => by
            ext i ω; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
      map_vadd' := fun v y => by
        ext i ω; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> ring }
  have hLsub : L '' parityPolytope n ⊆ fullCTP 1 n := by
    unfold parityPolytope binarySubspacePolytope fullCTP; rw [L.image_convexHull]; refine convexHull_mono ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; refine ⟨fun i _ => w i, funext fun q => by
      fin_cases q; simpa [Matrix.mulVec, dotProduct] using congrFun hw 0, funext fun i => funext fun ω => ?_⟩
    dsimp only [L, AffineMap.coe_mk, fullIncidenceVec]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_eq_zero_or_one (w i) with hw0 | hw1 <;> rcases zmod2_eq_zero_or_one (ω 0) with h0 | h1
    · rw [ite_eq_left_iff.mpr fun h => absurd (funext fun q => by fin_cases q; exact hw0.trans h0.symm) h]
      simp [hw0, h0, h01]
    · have hne : (fun _ : Fin 1 => w i) ≠ ω := fun h => absurd (by simpa [hw0, h1] using congrFun h 0) h01
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]; simp [hw0, h1, h01]
    · have hne : (fun _ : Fin 1 => w i) ≠ ω := fun h => absurd (by simpa [hw1, h0] using congrFun h 0) h10
      rw [ite_eq_right_iff.mpr fun h => absurd h hne]; simp [hw1, h0, h01]
    · rw [ite_eq_left_iff.mpr fun h => absurd (funext fun q => by fin_cases q; exact hw1.trans h1.symm) h]
      simp [hw1, h1]
  have hLx : L z = x := by
    ext i ω; dsimp only [L, AffineMap.coe_mk, z]
    rcases zmod2_eq_zero_or_one (ω 0) with h0 | h1
    · have hω0 : ω = 0 := funext fun q => by fin_cases q; exact h0
      have hs := hxTP.2 i; rw [hv, Finset.sum_pair hω1.symm] at hs; simp [hω0]; linarith
    · simp [show ω = ω1 from funext fun q => by fin_cases q; exact h1, show ω1 0 = 1 from rfl]
  rw [← hLx]; exact hLsub ⟨z, hz_mem, rfl⟩

/-! ## Section 2: Constructive `ℚ` Rank-2 LOS Theorem (`Thm 5.3`) & Rank-3 Separation (`Prop 5.4`) -/

/-- Canonical basis vector `10` in `𝔽₂^2`. -/
def v10 : F2Vec 2 := ![1, 0]

/-- Canonical basis vector `01` in `𝔽₂^2`. -/
def v01 : F2Vec 2 := ![0, 1]

/-- Sum vector `11` in `𝔽₂^2`. -/
def v11 : F2Vec 2 := ![1, 1]

/-- Exhaustive case split on elements of `𝔽₂^2`. -/
theorem f2Vec2_cases (ω : F2Vec 2) : ω = 0 ∨ ω = v10 ∨ ω = v01 ∨ ω = v11 := by
  rcases zmod2_eq_zero_or_one (ω 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (ω 1) with h1 | h1
  · left; ext k; fin_cases k <;> simp [h0, h1]
  · right; right; left; ext k; fin_cases k <;> simp [h0, h1, v01]
  · right; left; ext k; fin_cases k <;> simp [h0, h1, v10]
  · right; right; right; ext k; fin_cases k <;> simp [h0, h1, v11]

/-- Distinctness lemmas for `0, v10, v01, v11`. -/
theorem v_ne_zero : v10 ≠ 0 ∧ v01 ≠ 0 ∧ v11 ≠ 0 ∧ v10 ≠ v01 ∧ v10 ≠ v11 ∧ v01 ≠ v11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 0) (by decide)

/-- Linear involution of `𝔽₂^2` swapping `v10 ↔ v01` and fixing `v11`. -/
def autSwap10_01 : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2 where
  toFun ω := ![ω 1, ω 0]
  invFun ω := ![ω 1, ω 0]
  left_inv ω := by ext k; fin_cases k <;> rfl
  right_inv ω := by ext k; fin_cases k <;> rfl
  map_add' a b := by ext k; fin_cases k <;> simp
  map_smul' r a := by ext k; fin_cases k <;> simp

/-- Order-3 linear automorphism of `𝔽₂^2`: `v10 ↦ v01 ↦ v11 ↦ v10`. -/
def autCycle : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2 where
  toFun ω := ![ω 1, ω 0 + ω 1]
  invFun ω := ![ω 0 + ω 1, ω 0]
  left_inv ω := by ext k; fin_cases k; exact (by decide : ∀ a b : ZMod 2, b + (a + b) = a) (ω 0) (ω 1); rfl
  right_inv ω := by ext k; fin_cases k; rfl; exact (by decide : ∀ a b : ZMod 2, a + b + a = b) (ω 0) (ω 1)
  map_add' _ _ := by ext k; fin_cases k <;> (simp; try ring)
  map_smul' _ _ := by ext k; fin_cases k <;> (simp; try ring)

/-- Linear involution of `𝔽₂^2` swapping `v01 ↔ v11` and fixing `v10`. -/
def autSwap01_11 : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2 where
  toFun ω := ![ω 0 + ω 1, ω 1]
  invFun ω := ![ω 0 + ω 1, ω 1]
  left_inv ω := by ext k; fin_cases k; exact (by decide : ∀ a b : ZMod 2, a + b + b = a) (ω 0) (ω 1); rfl
  right_inv ω := by ext k; fin_cases k; exact (by decide : ∀ a b : ZMod 2, a + b + b = a) (ω 0) (ω 1); rfl
  map_add' _ _ := by ext k; fin_cases k <;> (simp; try ring)
  map_smul' _ _ := by ext k; fin_cases k <;> (simp; try ring)

/-- Linear involution of `𝔽₂^2` swapping `v10 ↔ v11` and fixing `v01`. -/
def autSwap10_11 : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2 where
  toFun ω := ![ω 0, ω 0 + ω 1]
  invFun ω := ![ω 0, ω 0 + ω 1]
  left_inv ω := by ext k; fin_cases k; rfl; exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (ω 0) (ω 1)
  right_inv ω := by ext k; fin_cases k; rfl; exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (ω 0) (ω 1)
  map_add' _ _ := by ext k; fin_cases k <;> (simp; try ring)
  map_smul' _ _ := by ext k; fin_cases k <;> (simp; try ring)

/-- Evaluation of the three basic automorphisms on `v10, v01, v11`. -/
theorem aut_eval :
    (autSwap10_01 v10 = v01 ∧ autSwap10_01 v01 = v10 ∧ autSwap10_01 v11 = v11) ∧
    (autCycle v10 = v01 ∧ autCycle v01 = v11 ∧ autCycle v11 = v10) ∧
    (autSwap01_11 v10 = v10 ∧ autSwap01_11 v01 = v11 ∧ autSwap01_11 v11 = v01) ∧
    (autSwap10_11 v10 = v11 ∧ autSwap10_11 v01 = v01 ∧ autSwap10_11 v11 = v10) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (ext k; fin_cases k <;> (simp [autSwap10_01, autCycle, autSwap01_11, autSwap10_11, v10, v01, v11]; try decide))

/-- Coordinatewise `𝔽₂`-automorphism action on `FullVec d n`: `(e • x) i ω = x i (e.symm ω)`. -/
def fullMapF2Equiv {d n : ℕ} (e : F2Vec d ≃ₗ[ZMod 2] F2Vec d) : FullVec d n ≃ₗ[ℚ] FullVec d n where
  toFun x i ω := x i (e.symm ω)
  invFun x i ω := x i (e ω)
  left_inv x := by ext i ω; simp
  right_inv x := by ext i ω; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `fullMapF2Equiv e` preserves `fullCTP d n` and `fullLosPolytope d n`. -/
theorem fullMapF2Equiv_preserves {d n : ℕ} (e : F2Vec d ≃ₗ[ZMod 2] F2Vec d) (x : FullVec d n) :
    (fullMapF2Equiv e x ∈ fullCTP d n ↔ x ∈ fullCTP d n) ∧
      (fullMapF2Equiv e x ∈ fullLosPolytope d n ↔ x ∈ fullLosPolytope d n) := by
  have hpush_ctp : ∀ (f : F2Vec d ≃ₗ[ZMod 2] F2Vec d) (y : FullVec d n),
      y ∈ fullCTP d n → fullMapF2Equiv f y ∈ fullCTP d n := fun f y hy => by
    change (fullMapF2Equiv f).toAffineMap y ∈ fullCTP d n
    have himg : (fullMapF2Equiv f).toAffineMap '' fullCTP d n ⊆ fullCTP d n := by
      unfold fullCTP; rw [AffineMap.image_convexHull]; refine convexHull_mono ?_
      rintro _ ⟨_, ⟨ξ, hξC, rfl⟩, rfl⟩
      refine ⟨fun i => f (ξ i), ?_, funext fun i => funext fun ω => ?_⟩
      · change ∑ i : Fin n, f (ξ i) = 0; simp_rw [← map_sum]; rw [hξC, map_zero]
      · dsimp [fullMapF2Equiv, fullIncidenceVec]; simp [f.eq_symm_apply]
    exact himg ⟨y, hy, rfl⟩
  have hpush_los : ∀ (f : F2Vec d ≃ₗ[ZMod 2] F2Vec d) (y : FullVec d n),
      y ∈ fullLosPolytope d n → fullMapF2Equiv f y ∈ fullLosPolytope d n := fun f y hy => by
    have hyTP := hy.1; rw [fullTP_eq_hrep] at hyTP
    refine ⟨?_, fun η I hη hI => ?_⟩
    · rw [fullTP_eq_hrep]; refine ⟨fun i ω => hyTP.1 i (f.symm ω), fun i => ?_⟩
      simpa [fullMapF2Equiv] using Fintype.sum_equiv f.symm.toEquiv (fun ω => y i (f.symm ω))
        (fun ω => y i ω) (fun _ => rfl) |>.trans (hyTP.2 i)
    · let η' := f2Dual f.toLinearMap η
      have hη' : η' ≠ 0 := fun h0 => hη <| funext fun k => by
        have hk := f2Dot_f2Dual f.toLinearMap η (f.symm (f2Unit k))
        change f2Dot η' (f.symm (f2Unit k)) = _ at hk
        have hfa : f.toLinearMap (f.symm (f2Unit k)) = f2Unit k := f.apply_symm_apply _
        rw [h0, hfa] at hk
        simpa [f2Dot, f2Unit, Pi.single_apply] using hk.symm
      have heq_los : losEval η I (fullMapF2Equiv f y) = losEval η' I y := by
        simp only [losEval, fullMapF2Equiv]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
        · exact Fintype.sum_equiv f.symm.toEquiv
            (fun ω => if f2Dot η ω = 0 then y i (f.symm ω) else 0)
            (fun ω => if f2Dot η' ω = 0 then y i ω else 0)
            fun ω => by simp [η', f2Dot_f2Dual]
        · exact Fintype.sum_equiv f.symm.toEquiv
            (fun ω => if f2Dot η ω = 1 then y i (f.symm ω) else 0)
            (fun ω => if f2Dot η' ω = 1 then y i ω else 0)
            fun ω => by simp [η', f2Dot_f2Dual]
      rw [heq_los]; exact hy.2 η' I hη' hI
  refine ⟨⟨fun h => ?_, hpush_ctp e x⟩, ⟨fun h => ?_, hpush_los e x⟩⟩
  · have h1 := hpush_ctp e.symm (fullMapF2Equiv e x) h
    have hid : fullMapF2Equiv e.symm (fullMapF2Equiv e x) = x := by
      ext i ω; simp [fullMapF2Equiv]
    rwa [hid] at h1
  · have h1 := hpush_los e.symm (fullMapF2Equiv e x) h
    have hid : fullMapF2Equiv e.symm (fullMapF2Equiv e x) = x := by
      ext i ω; simp [fullMapF2Equiv]
    rwa [hid] at h1

/-- Normalizing a LOS inequality by subtracting the transversal equation at `i`:
`losZeroVec η i j ω = -1` on `j = i, f2Dot η ω = 1`, and `+1` on `j ≠ i, f2Dot η ω = 1`. -/
def losZeroVec {d n : ℕ} (η : F2Vec d) (i : Fin n) : FullVec d n :=
  fun j ω => if f2Dot η ω = 1 then (if j = i then -1 else 1) else 0

/-- For every `η ≠ 0` and `y ∈ fullLosPolytope d n`, `losZeroVec η i` has nonnegative inner
product with `y` (`LOS(η, {i}) - transversalEq(i) ≥ 0`). -/
theorem losZeroVec_nonneg {d n : ℕ} (η : F2Vec d) (hη : η ≠ 0) (i : Fin n)
    {y : FullVec d n} (hy : y ∈ fullLosPolytope d n) :
    0 ≤ ∑ j : Fin n, ∑ ω : F2Vec d, losZeroVec η i j ω * y j ω := by
  have hyTP := hy.1; rw [fullTP_eq_hrep] at hyTP
  have hLOS := hy.2 η {i} hη (by simp : Odd ({i} : Finset (Fin n)).card)
  have hsplit_i : (∑ ω : F2Vec d, if f2Dot η ω = 0 then y i ω else 0) +
      (∑ ω : F2Vec d, if f2Dot η ω = 1 then y i ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hyTP.2 i]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases zmod2_eq_zero_or_one (f2Dot η ω) with h | h <;> simp [h]
  have heval_i : (∑ ω : F2Vec d, losZeroVec η i i ω * y i ω) =
      -(∑ ω : F2Vec d, if f2Dot η ω = 1 then y i ω else 0) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ω _ => ?_
    simp [losZeroVec]; split_ifs <;> ring
  have heval_ne : ∀ j : Fin n, j ≠ i →
      (∑ ω : F2Vec d, losZeroVec η i j ω * y j ω) =
        ∑ ω : F2Vec d, if f2Dot η ω = 1 then y j ω else 0 := fun j hne =>
    Finset.sum_congr rfl fun ω _ => by unfold losZeroVec; simp [hne]
  have htot : (∑ j : Fin n, ∑ ω : F2Vec d, losZeroVec η i j ω * y j ω) = losEval η {i} y - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), heval_i]
    have hrest : (∑ j ∈ Finset.univ.erase i, ∑ ω : F2Vec d, losZeroVec η i j ω * y j ω) =
        ∑ j ∈ ({i} : Finset (Fin n))ᶜ, ∑ ω : F2Vec d, if f2Dot η ω = 1 then y j ω else 0 := by
      rw [show ({i} : Finset (Fin n))ᶜ = Finset.univ.erase i by ext j; simp]
      exact Finset.sum_congr rfl fun j hj => heval_ne j (Finset.mem_erase.mp hj).1
    rw [hrest]; unfold losEval; rw [Finset.sum_singleton]; linarith
  linarith

/-- Explicit evaluation of `losZeroVec` on `𝔽₂^2` for `η ∈ {v11, v01, v10}`. -/
theorem losZeroVec_two_eval {n : ℕ} (i j : Fin n) :
    (losZeroVec v11 i j 0 = 0 ∧ losZeroVec v11 i j v10 = (if j = i then -1 else 1) ∧
      losZeroVec v11 i j v01 = (if j = i then -1 else 1) ∧ losZeroVec v11 i j v11 = 0) ∧
    (losZeroVec v01 i j 0 = 0 ∧ losZeroVec v01 i j v10 = 0 ∧
      losZeroVec v01 i j v01 = (if j = i then -1 else 1) ∧
      losZeroVec v01 i j v11 = (if j = i then -1 else 1)) ∧
    (losZeroVec v10 i j 0 = 0 ∧ losZeroVec v10 i j v10 = (if j = i then -1 else 1) ∧
      losZeroVec v10 i j v01 = 0 ∧ losZeroVec v10 i j v11 = (if j = i then -1 else 1)) := by
  have hd : (f2Dot v11 0 = 0 ∧ f2Dot v11 v10 = 1 ∧ f2Dot v11 v01 = 1 ∧ f2Dot v11 v11 = 0) ∧
      (f2Dot v01 0 = 0 ∧ f2Dot v01 v10 = 0 ∧ f2Dot v01 v01 = 1 ∧ f2Dot v01 v11 = 1) ∧
      (f2Dot v10 0 = 0 ∧ f2Dot v10 v10 = 1 ∧ f2Dot v10 v01 = 0 ∧ f2Dot v10 v11 = 1) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      (simp [f2Dot, Fin.sum_univ_two, v10, v01, v11]; try decide)
  unfold losZeroVec
  rcases hd with ⟨⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3, e4⟩, ⟨f1, f2, f3, f4⟩⟩
  refine ⟨⟨by simp [d1], by simp [d2], by simp [d3], by simp [d4]⟩,
    ⟨by simp [e1], by simp [e2], by simp [e3], by simp [e4]⟩,
    ⟨by simp [f1], by simp [f2], by simp [f3], by simp [f4]⟩⟩

/-- Pointwise dominance helper: if `a` satisfies `0 ≤ ∑ a * y` on `fullLosPolytope 2 n`,
`a i 0 = c i 0 = 0`, and `a i ω ≤ c i ω` on `{v10, v01, v11}`, then `0 ≤ ∑ c * y` on
`fullLosPolytope 2 n`. -/
theorem fullLos_dominates_of_nonneg {n : ℕ} {a c : FullVec 2 n}
    (ha_los : ∀ y ∈ fullLosPolytope 2 n, 0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, a j ω * y j ω)
    (ha0 : ∀ j, a j 0 = 0) (hc0 : ∀ j, c j 0 = 0)
    (hle : ∀ j, a j v10 ≤ c j v10 ∧ a j v01 ≤ c j v01 ∧ a j v11 ≤ c j v11)
    {y : FullVec 2 n} (hy : y ∈ fullLosPolytope 2 n) :
    0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * y j ω := by
  have hyTP := hy.1; rw [fullTP_eq_hrep] at hyTP
  have hdiff : 0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, (c j ω - a j ω) * y j ω :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ω _ => by
      refine mul_nonneg ?_ (hyTP.1 j ω)
      rcases f2Vec2_cases ω with rfl | rfl | rfl | rfl
      · simp [ha0 j, hc0 j]
      · linarith [(hle j).1]
      · linarith [(hle j).2.1]
      · linarith [(hle j).2.2]
  have hadd : (∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * y j ω) =
      (∑ j : Fin n, ∑ ω : F2Vec 2, a j ω * y j ω) +
        (∑ j : Fin n, ∑ ω : F2Vec 2, (c j ω - a j ω) * y j ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
  linarith [ha_los y hy]

/-- Constructive `ℚ` dual multiplier certificate for `Case 1` of Theorem 5.3 (sorted so at
most block `i0` has negative entries, and `L11` achieves any positive `L_c - u_a - u_b` gap or
broken triangle inequality). -/
private theorem fin_exists_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases h0 : i = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, fun he => by have hv := congrArg Fin.val (he.trans h0); simp at hv⟩
  · exact ⟨⟨0, by omega⟩, fun he => h0 he.symm⟩

/-- Constructive `ℚ` dual multiplier certificate for `Case 1` of Theorem 5.3 (sorted so at
most block `i0` has negative entries, and `L11` achieves any positive `L_c - u_a - u_b` gap or
broken triangle inequality). -/
private theorem case1_sorted_duals {n : ℕ} (hn : 2 ≤ n) (c : FullVec 2 n) (i0 : Fin n)
    (hc0 : ∀ j, c j 0 = 0)
    (hnonneg : ∀ j ≠ i0, 0 ≤ c j v10 ∧ 0 ≤ c j v01 ∧ 0 ≤ c j v11)
    (hij : ∀ i j : Fin n, i ≠ j →
      0 ≤ c i v10 + c j v10 ∧ 0 ≤ c i v01 + c j v01 ∧ 0 ≤ c i v11 + c j v11)
    (hijk : ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i →
      0 ≤ c i v10 + c j v01 + c k v11)
    (hijk_sym : ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i →
      0 ≤ c i v01 + c j v10 + c k v11)
    (hL_order :
      (∃ j1 ≠ i0, ∃ j2 ≠ i0, c j1 v10 + c j2 v01 < max (-c i0 v11) 0) ∨
      (max (-c i0 v10) 0 ≤ max (-c i0 v01) 0 + max (-c i0 v11) 0 ∧
        max (-c i0 v01) 0 ≤ max (-c i0 v10) 0 + max (-c i0 v11) 0) ∨
      (max (-c i0 v10) 0 + max (-c i0 v01) 0 < max (-c i0 v11) 0)) :
    ∀ y ∈ fullLosPolytope 2 n, 0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * y j ω := by
  let S := Finset.univ.erase i0
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := fin_exists_ne hn i0
    exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
  let L10 : ℚ := max (-c i0 v10) 0
  let L01 : ℚ := max (-c i0 v01) 0
  let L11 : ℚ := max (-c i0 v11) 0
  let u10 : ℚ := S.inf' hSne fun j => c j v10
  let u01 : ℚ := S.inf' hSne fun j => c j v01
  let u11 : ℚ := S.inf' hSne fun j => c j v11
  have hu10_le : ∀ j ∈ S, u10 ≤ c j v10 := fun j hj => Finset.inf'_le _ hj
  have hu01_le : ∀ j ∈ S, u01 ≤ c j v01 := fun j hj => Finset.inf'_le _ hj
  have hu11_le : ∀ j ∈ S, u11 ≤ c j v11 := fun j hj => Finset.inf'_le _ hj
  obtain ⟨j10, hj10S, hj10eq⟩ := Finset.exists_mem_eq_inf' hSne fun j => c j v10
  obtain ⟨j01, hj01S, hj01eq⟩ := Finset.exists_mem_eq_inf' hSne fun j => c j v01
  obtain ⟨j11, hj11S, hj11eq⟩ := Finset.exists_mem_eq_inf' hSne fun j => c j v11
  have hj10ne : j10 ≠ i0 := (Finset.mem_erase.mp hj10S).1
  have hj01ne : j01 ≠ i0 := (Finset.mem_erase.mp hj01S).1
  have hj11ne : j11 ≠ i0 := (Finset.mem_erase.mp hj11S).1
  have hL10_u : L10 ≤ u10 := by
    have hh1 := (hij i0 j10 hj10ne.symm).1; have hh2 := (hnonneg j10 hj10ne).1
    rw [← hj10eq] at hh1 hh2; exact max_le (by linarith) hh2
  have hL01_u : L01 ≤ u01 := by
    have hh1 := (hij i0 j01 hj01ne.symm).2.1; have hh2 := (hnonneg j01 hj01ne).2.1
    rw [← hj01eq] at hh1 hh2; exact max_le (by linarith) hh2
  have hL11_u : L11 ≤ u11 := by
    have hh1 := (hij i0 j11 hj11ne.symm).2.2; have hh2 := (hnonneg j11 hj11ne).2.2
    rw [← hj11eq] at hh1 hh2; exact max_le (by linarith) hh2
  have hu_nn : 0 ≤ u10 ∧ 0 ≤ u01 ∧ 0 ≤ u11 :=
    ⟨by dsimp [u10]; rw [hj10eq]; exact (hnonneg j10 hj10ne).1,
     by dsimp [u01]; rw [hj01eq]; exact (hnonneg j01 hj01ne).2.1,
     by dsimp [u11]; rw [hj11eq]; exact (hnonneg j11 hj11ne).2.2⟩
  intro y hy
  by_cases hneg : u10 + u01 < L11
  · /- Subcase A: negative `λ⋆` with closed-form `s₁ = u10, s₂ = u01, s₃ = L11`. -/
    have hL11_pos : 0 < L11 := by linarith [hu_nn.1, hu_nn.2.1]
    have hc_11 : L11 = -c i0 v11 := by
      dsimp [L11]
      exact max_eq_left (by by_contra hlt; have : max (-c i0 v11) 0 = 0 := max_eq_right (by linarith); linarith)
    have hj_eq : j10 = j01 := by
      by_contra hne
      have hsum := hijk j10 j01 i0 hne hj01ne hj10ne.symm
      rw [← hj10eq, ← hj01eq] at hsum; linarith
    let i2 := j10
    have hi2ne : i2 ≠ i0 := hj10ne
    have h01eq' : c i2 v01 = u01 := by dsimp [i2]; rw [hj_eq]; exact hj01eq.symm
    have h10eq' : c i2 v10 = u10 := hj10eq.symm
    let lam : ℚ := (u10 + u01 - L11) / 2
    let mu : ℚ := (u01 + L11 - u10) / 2
    let nu : ℚ := (u10 + L11 - u01) / 2
    let lamM : ℚ := -lam
    have hlamM_nn : 0 ≤ lamM := by dsimp [lamM, lam]; linarith
    have hmu_nn : 0 ≤ mu := by dsimp [mu]; linarith [hu_nn.2.1]
    have hnu_nn : 0 ≤ nu := by dsimp [nu]; linarith [hu_nn.1]
    let a : FullVec 2 n := fun j ω =>
      lamM * losZeroVec v11 i2 j ω + mu * losZeroVec v01 i0 j ω + nu * losZeroVec v10 i0 j ω
    refine fullLos_dominates_of_nonneg (a := a) ?_ ?_ hc0 ?_ hy
    · intro y' hy'
      have hsum : (∑ j : Fin n, ∑ ω : F2Vec 2, a j ω * y' j ω) =
          lamM * (∑ j, ∑ ω, losZeroVec v11 i2 j ω * y' j ω) +
          mu * (∑ j, ∑ ω, losZeroVec v01 i0 j ω * y' j ω) +
          nu * (∑ j, ∑ ω, losZeroVec v10 i0 j ω * y' j ω) := by
        simp only [a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      exact add_nonneg (add_nonneg (mul_nonneg hlamM_nn (losZeroVec_nonneg v11 v_ne_zero.2.2.1 i2 hy'))
        (mul_nonneg hmu_nn (losZeroVec_nonneg v01 v_ne_zero.2.1 i0 hy')))
        (mul_nonneg hnu_nn (losZeroVec_nonneg v10 v_ne_zero.1 i0 hy'))
    · intro j; obtain ⟨⟨e0, _⟩, ⟨f0, _⟩, ⟨g0, _⟩⟩ := losZeroVec_two_eval i2 j
      obtain ⟨⟨_, _⟩, ⟨f0', _⟩, ⟨g0', _⟩⟩ := losZeroVec_two_eval i0 j
      simp [a, e0, f0', g0']
    · intro j
      obtain ⟨⟨_, a10, a01, a11⟩, _⟩ := losZeroVec_two_eval i2 j
      obtain ⟨_, ⟨_, b10, b01, b11⟩, ⟨_, c10, c01, c11⟩⟩ := losZeroVec_two_eval i0 j
      by_cases hji0 : j = i0
      · subst hji0
        have hne1 : j ≠ i2 := hi2ne.symm
        simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, hne1, ↓reduceIte]
        have he10 : lamM * 1 + mu * 0 + nu * (-1) = -u10 := by dsimp [lamM, lam, nu]; ring
        have he01 : lamM * 1 + mu * (-1) + nu * 0 = -u01 := by dsimp [lamM, lam, mu]; ring
        have he11 : lamM * 0 + mu * (-1) + nu * (-1) = -L11 := by dsimp [mu, nu]; ring
        rw [he10, he01, he11]
        exact ⟨le_trans (by linarith [hL10_u]) (neg_le.mp (le_max_left _ _)),
          le_trans (by linarith [hL01_u]) (neg_le.mp (le_max_left _ _)), by linarith [hc_11]⟩
      · by_cases hji2 : j = i2
        · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ _⟩
          change a j v10 ≤ c j v10 ∧ a j v01 ≤ c j v01 ∧ a j v11 ≤ c j v11
          dsimp only [a]
          rw [a10, a01, a11, b10, b01, b11, c10, c01, c11]
          have hj_i2 : (if j = i2 then (-1 : ℚ) else 1) = -1 := by simp [hji2]
          have hj_i0 : (if j = i0 then (-1 : ℚ) else 1) = 1 := by simp [hji0]
          rw [hj_i2, hj_i0]
          have he10 : lamM * (-1) + mu * 0 + nu * 1 = u10 := by dsimp [lamM, lam, nu]; ring
          have he01 : lamM * (-1) + mu * 1 + nu * 0 = u01 := by dsimp [lamM, lam, mu]; ring
          have he11 : lamM * 0 + mu * 1 + nu * 1 = L11 := by dsimp [mu, nu]; ring
          rw [he10, he01, he11, hji2]
          exact ⟨le_of_eq h10eq'.symm, le_of_eq h01eq'.symm,
            hL11_u.trans (by rw [← hji2]; exact hu11_le j hjS)⟩
        · simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, hji0, hji2, ↓reduceIte]
          have he10 : lamM * 1 + mu * 0 + nu * 1 = L11 - u01 := by dsimp [lamM, lam, nu]; ring
          have he01 : lamM * 1 + mu * 1 + nu * 0 = L11 - u10 := by dsimp [lamM, lam, mu]; ring
          have he11 : lamM * 0 + mu * 1 + nu * 1 = L11 := by dsimp [mu, nu]; ring
          rw [he10, he01, he11]
          have htri1 := hijk j i2 i0 hji2 hi2ne (Ne.symm hji0)
          have htri2 := hijk_sym j i2 i0 hji2 hi2ne (Ne.symm hji0)
          exact ⟨by linarith [h01eq', hc_11], by linarith [h10eq', hc_11],
            hL11_u.trans (hu11_le j (Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ _⟩))⟩
  · /- Subcase B: nonnegative `(λ, μ, ν)` via closed-form `s₁, s₂, s₃`. -/
    have hL11_bd : L11 ≤ u10 + u01 := not_lt.mp hneg
    let s1 : ℚ := if L11 ≤ L10 + L01 then L10 else L10 + min (u10 - L10) (L11 - (L10 + L01))
    let s2 : ℚ := if L11 ≤ L10 + L01 then L01 else L01 + ((L11 - (L10 + L01)) - min (u10 - L10) (L11 - (L10 + L01)))
    let s3 : ℚ := L11
    have hs_box : (L10 ≤ s1 ∧ s1 ≤ u10) ∧ (L01 ≤ s2 ∧ s2 ≤ u01) ∧ (L11 ≤ s3 ∧ s3 ≤ u11) := by
      by_cases htri : L11 ≤ L10 + L01
      · simp only [s1, s2, s3, htri, ↓reduceIte]
        exact ⟨⟨le_rfl, hL10_u⟩, ⟨le_rfl, hL01_u⟩, ⟨le_rfl, hL11_u⟩⟩
      · simp only [s1, s2, s3, htri, ↓reduceIte]
        have h1 := min_le_left (u10 - L10) (L11 - (L10 + L01))
        have h2 := min_le_right (u10 - L10) (L11 - (L10 + L01))
        have hnn : 0 ≤ min (u10 - L10) (L11 - (L10 + L01)) := le_min (by linarith [hL10_u]) (by linarith)
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩, ⟨le_rfl, hL11_u⟩⟩
        rcases min_choice (u10 - L10) (L11 - (L10 + L01)) with hm | hm <;> rw [hm] <;> linarith [hL01_u, hL11_bd]
    have hstri : s3 ≤ s1 + s2 ∧ s1 ≤ s2 + s3 ∧ s2 ≤ s1 + s3 := by
      by_cases htri : L11 ≤ L10 + L01
      · have hs1 : s1 = L10 := ite_eq_left_iff.mpr fun h => absurd htri h
        have hs2 : s2 = L01 := ite_eq_left_iff.mpr fun h => absurd htri h
        dsimp [s3]; rw [hs1, hs2]
        rcases hL_order with ⟨j1, hj1, j2, hj2, hlt⟩ | ⟨htri1, htri2⟩ | hlt
        · have h1 := hu10_le j1 (Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩)
          have h2 := hu01_le j2 (Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩)
          exact absurd (by linarith : u10 + u01 < L11) hneg
        · exact ⟨htri, htri1, htri2⟩
        · exact absurd hlt (not_lt.mpr htri)
      · have hs12 : s1 + s2 = s3 := by simp only [s1, s2, s3, htri, ↓reduceIte]; ring
        have hs1nn : 0 ≤ s1 := le_trans (le_max_right _ _) hs_box.1.1
        have hs2nn : 0 ≤ s2 := le_trans (le_max_right _ _) hs_box.2.1.1
        exact ⟨by linarith, by linarith, by linarith⟩
    let lam : ℚ := (s1 + s2 - s3) / 2
    let mu : ℚ := (s2 + s3 - s1) / 2
    let nu : ℚ := (s1 + s3 - s2) / 2
    have hnn : 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ nu :=
      ⟨by dsimp [lam]; linarith, by dsimp [mu]; linarith, by dsimp [nu]; linarith⟩
    let a : FullVec 2 n := fun j ω =>
      lam * losZeroVec v11 i0 j ω + mu * losZeroVec v01 i0 j ω + nu * losZeroVec v10 i0 j ω
    refine fullLos_dominates_of_nonneg (a := a) ?_ ?_ hc0 ?_ hy
    · intro y' hy'
      have hsum : (∑ j : Fin n, ∑ ω : F2Vec 2, a j ω * y' j ω) =
          lam * (∑ j, ∑ ω, losZeroVec v11 i0 j ω * y' j ω) +
          mu * (∑ j, ∑ ω, losZeroVec v01 i0 j ω * y' j ω) +
          nu * (∑ j, ∑ ω, losZeroVec v10 i0 j ω * y' j ω) := by
        simp only [a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      exact add_nonneg (add_nonneg (mul_nonneg hnn.1 (losZeroVec_nonneg v11 v_ne_zero.2.2.1 i0 hy'))
        (mul_nonneg hnn.2.1 (losZeroVec_nonneg v01 v_ne_zero.2.1 i0 hy')))
        (mul_nonneg hnn.2.2 (losZeroVec_nonneg v10 v_ne_zero.1 i0 hy'))
    · intro j; obtain ⟨⟨e0, _⟩, ⟨f0, _⟩, ⟨g0, _⟩⟩ := losZeroVec_two_eval i0 j; simp [a, e0, f0, g0]
    · intro j
      obtain ⟨⟨_, a10, a01, a11⟩, ⟨_, b10, b01, b11⟩, ⟨_, c10, c01, c11⟩⟩ := losZeroVec_two_eval i0 j
      by_cases hji0 : j = i0
      · subst hji0
        simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, ↓reduceIte]
        have he10 : lam * (-1) + mu * 0 + nu * (-1) = -s1 := by dsimp [lam, nu]; ring
        have he01 : lam * (-1) + mu * (-1) + nu * 0 = -s2 := by dsimp [lam, mu]; ring
        have he11 : lam * 0 + mu * (-1) + nu * (-1) = -s3 := by dsimp [mu, nu]; ring
        rw [he10, he01, he11]
        exact ⟨neg_le.mp (le_trans (le_max_left _ _) hs_box.1.1),
          neg_le.mp (le_trans (le_max_left _ _) hs_box.2.1.1),
          neg_le.mp (le_trans (le_max_left _ _) hs_box.2.2.1)⟩
      · simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, hji0, ↓reduceIte]
        have he10 : lam * 1 + mu * 0 + nu * 1 = s1 := by dsimp [lam, nu]; ring
        have he01 : lam * 1 + mu * 1 + nu * 0 = s2 := by dsimp [lam, mu]; ring
        have he11 : lam * 0 + mu * 1 + nu * 1 = s3 := by dsimp [mu, nu]; ring
        rw [he10, he01, he11]
        have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ _⟩
        exact ⟨hs_box.1.2.trans (hu10_le j hjS), hs_box.2.1.2.trans (hu01_le j hjS),
          hs_box.2.2.2.trans (hu11_le j hjS)⟩

/-- Constructive `ℚ` dual multiplier certificate for `Case 2` of Theorem 5.3 (blocks `i1 ≠ i2`
satisfying `c i1 v10 < 0`, `c i1 v10 ≤ c i1 v11`, `c i2 v01 < 0`, `c i2 v01 ≤ c i2 v11`, and
`0 ≤ c i1 v10 - c i2 v01 + c i2 v11`). -/
private theorem case2_canonical_duals {n : ℕ} (c : FullVec 2 n) {i1 i2 : Fin n} (hne : i1 ≠ i2)
    (hc0 : ∀ j, c j 0 = 0)
    (hnonneg : ∀ j, j ≠ i1 → j ≠ i2 → 0 ≤ c j v10 ∧ 0 ≤ c j v01 ∧ 0 ≤ c j v11)
    (hij : ∀ i j : Fin n, i ≠ j →
      0 ≤ c i v10 + c j v10 ∧ 0 ≤ c i v01 + c j v01 ∧ 0 ≤ c i v11 + c j v11)
    (hijk : ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i →
      0 ≤ c i v10 + c j v01 + c k v11)
    (h1neg : c i1 v10 < 0) (h1le : c i1 v10 ≤ c i1 v11)
    (h2neg : c i2 v01 < 0) (h2le : c i2 v01 ≤ c i2 v11)
    (hstar : 0 ≤ c i1 v10 - c i2 v01 + c i2 v11) :
    ∀ y ∈ fullLosPolytope 2 n, 0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * y j ω := by
  let nu : ℚ := (1 / 2 : ℚ) * max 0 (c i1 v10 - c i2 v01 - c i1 v11)
  let lam : ℚ := -c i1 v10 + nu
  let mu : ℚ := -c i2 v01 - nu
  have hnu_nn : 0 ≤ nu := mul_nonneg (by norm_num) (le_max_left _ _)
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; linarith
  have hnu_ub : 2 * nu ≤ max 0 (-c i2 v01) := by
    dsimp [nu]
    rcases max_choice (0 : ℚ) (c i1 v10 - c i2 v01 - c i1 v11) with hm | hm <;> rw [hm]
    · calc 2 * ((1 / 2 : ℚ) * 0) = 0 := by ring
        _ ≤ max (0 : ℚ) (-c i2 v01) := le_max_left _ _
    · linarith [le_max_right (0 : ℚ) (-c i2 v01)]
  have hmu_nn : 0 ≤ mu := by
    dsimp [mu]; have h2m : max 0 (-c i2 v01) = -c i2 v01 := max_eq_right (by linarith)
    rw [h2m] at hnu_ub; linarith
  let a : FullVec 2 n := fun j ω =>
    lam * losZeroVec v10 i1 j ω + mu * losZeroVec v01 i2 j ω + nu * losZeroVec v11 i2 j ω
  intro y hy
  refine fullLos_dominates_of_nonneg (a := a) ?_ ?_ hc0 ?_ hy
  · intro y' hy'
    have hsum : (∑ j : Fin n, ∑ ω : F2Vec 2, a j ω * y' j ω) =
        lam * (∑ j, ∑ ω, losZeroVec v10 i1 j ω * y' j ω) +
        mu * (∑ j, ∑ ω, losZeroVec v01 i2 j ω * y' j ω) +
        nu * (∑ j, ∑ ω, losZeroVec v11 i2 j ω * y' j ω) := by
      simp only [a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    exact add_nonneg (add_nonneg (mul_nonneg hlam_nn (losZeroVec_nonneg v10 v_ne_zero.1 i1 hy'))
      (mul_nonneg hmu_nn (losZeroVec_nonneg v01 v_ne_zero.2.1 i2 hy')))
      (mul_nonneg hnu_nn (losZeroVec_nonneg v11 v_ne_zero.2.2.1 i2 hy'))
  · intro j
    obtain ⟨_, _, ⟨c0, _⟩⟩ := losZeroVec_two_eval i1 j
    obtain ⟨⟨a0, _⟩, ⟨b0, _⟩, _⟩ := losZeroVec_two_eval i2 j
    simp [a, a0, b0, c0]
  · intro j
    obtain ⟨_, _, ⟨_, c10, c01, c11⟩⟩ := losZeroVec_two_eval i1 j
    obtain ⟨⟨_, a10, a01, a11⟩, ⟨_, b10, b01, b11⟩, _⟩ := losZeroVec_two_eval i2 j
    by_cases hji1 : j = i1
    · subst hji1
      simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, hne, ↓reduceIte]
      have he10 : lam * (-1) + mu * 0 + nu * 1 = c j v10 := by dsimp [lam, nu]; ring
      have he01 : lam * 0 + mu * 1 + nu * 1 = -c i2 v01 := by dsimp [mu]; ring
      have he11 : lam * (-1) + mu * 1 + nu * 0 = c j v10 - c i2 v01 - 2 * nu := by
        dsimp [lam, mu, nu]; ring
      rw [he10, he01, he11]
      exact ⟨le_rfl, by linarith [(hij j i2 hne).2.1],
        by dsimp [nu]; linarith [le_max_right (0 : ℚ) (c j v10 - c i2 v01 - c j v11)]⟩
    · by_cases hji2 : j = i2
      · subst hji2
        simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, hne.symm, ↓reduceIte]
        have he10 : lam * 1 + mu * 0 + nu * (-1) = -c i1 v10 := by dsimp [lam]; ring
        have he01 : lam * 0 + mu * (-1) + nu * (-1) = c j v01 := by dsimp [mu]; ring
        have he11 : lam * 1 + mu * (-1) + nu * 0 = -c i1 v10 + c j v01 + 2 * nu := by
          dsimp [lam, mu, nu]; ring
        rw [he10, he01, he11]
        have h11 : -c i1 v10 + c j v01 + 2 * nu ≤ c j v11 := by
          dsimp [nu]
          rcases max_choice (0 : ℚ) (c i1 v10 - c j v01 - c i1 v11) with hm | hm <;> rw [hm]
          · linarith [hstar]
          · linarith [(hij i1 j hne).2.2]
        exact ⟨by linarith [(hij i1 j hne).1], le_rfl, h11⟩
      · simp only [a, a10, a01, a11, b10, b01, b11, c10, c01, c11, hji1, hji2, ↓reduceIte]
        have he10 : lam * 1 + mu * 0 + nu * 1 = -c i1 v10 + 2 * nu := by dsimp [lam]; ring
        have he01 : lam * 0 + mu * 1 + nu * 1 = -c i2 v01 := by dsimp [mu]; ring
        have he11 : lam * 1 + mu * 1 + nu * 0 = -c i1 v10 - c i2 v01 := by dsimp [lam, mu]; ring
        rw [he10, he01, he11]
        have h10bd : -c i1 v10 + 2 * nu ≤ c j v10 := by
          dsimp [nu]
          rcases max_choice (0 : ℚ) (c i1 v10 - c i2 v01 - c i1 v11) with hm | hm <;> rw [hm]
          · linarith [(hij i1 j (Ne.symm hji1)).1]
          · linarith [hijk j i2 i1 hji2 hne.symm (Ne.symm hji1)]
        exact ⟨h10bd, by linarith [(hij i2 j (Ne.symm hji2)).2.1],
          by linarith [hijk i1 i2 j hne (Ne.symm hji2) hji1]⟩

/-- Every `d = 2` full cyclic transversal polytope `fullCTP 2 n` coincides with `fullLosPolytope 2 n`
for all block lengths `n : ℕ` (`n = 0`, `n = 1`, and `n ≥ 2`). -/
theorem fullCTP_two_eq_fullLosPolytope (n : ℕ) : fullCTP 2 n = fullLosPolytope 2 n := by
  classical
  refine Set.Subset.antisymm (fullCTP_subset_fullLosPolytope 2 n) fun x hx => ?_
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn' : n = 0 := by omega
    subst hn'
    have h0 : x = fullIncidenceVec (fun i : Fin 0 => Fin.elim0 i) := by
      ext i ω; exact Fin.elim0 i
    rw [h0]
    exact subset_convexHull ℚ _ ⟨fun i => Fin.elim0 i, by change ∑ i : Fin 0, _ = 0; simp, rfl⟩
  · /- `n = 1`: adding the three `LOS(η, {0})` inequalities gives `x 0 0 = 1`. -/
    have hxTP := hx.1; rw [fullTP_eq_hrep] at hxTP
    have h1 := hx.2 v10 {0} v_ne_zero.1 (by decide)
    have h2 := hx.2 v01 {0} v_ne_zero.2.1 (by decide)
    have h3 := hx.2 v11 {0} v_ne_zero.2.2.1 (by decide)
    have hv : (Finset.univ : Finset (F2Vec 2)) = {0, v10, v01, v11} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact f2Vec2_cases ω
    have hsum : x 0 0 + x 0 v10 + x 0 v01 + x 0 v11 = 1 := by
      have hs := hxTP.2 0
      rw [hv, Finset.sum_insert (by simp [v_ne_zero.1.symm, v_ne_zero.2.1.symm, v_ne_zero.2.2.1.symm]),
        Finset.sum_insert (by simp [v_ne_zero.2.2.2.1, v_ne_zero.2.2.2.2.1]),
        Finset.sum_pair v_ne_zero.2.2.2.2.2] at hs
      linarith
    have hev : ∀ η : F2Vec 2, losEval η ({0} : Finset (Fin 1)) x =
        ∑ ω ∈ ({0, v10, v01, v11} : Finset (F2Vec 2)), if f2Dot η ω = 0 then x 0 ω else 0 := fun η => by
      have hcomp : ({0} : Finset (Fin 1))ᶜ = ∅ := by ext i; fin_cases i; simp
      rw [losEval, hcomp, Finset.sum_empty, add_zero, Finset.sum_singleton, hv]
    have hsum1 : x 0 0 + x 0 v01 ≥ 1 := by
      have hh := h1; rw [hev v10] at hh
      have hd : f2Dot v10 0 = 0 ∧ f2Dot v10 v10 = 1 ∧ f2Dot v10 v01 = 0 ∧ f2Dot v10 v11 = 1 := by
        simp [f2Dot, Fin.sum_univ_two, v10, v01, v11]
      rw [Finset.sum_insert (by simp [v_ne_zero.1.symm, v_ne_zero.2.1.symm, v_ne_zero.2.2.1.symm]),
        Finset.sum_insert (by simp [v_ne_zero.2.2.2.1, v_ne_zero.2.2.2.2.1]),
        Finset.sum_pair v_ne_zero.2.2.2.2.2] at hh
      simp [hd] at hh; linarith
    have hsum2 : x 0 0 + x 0 v10 ≥ 1 := by
      have hh := h2; rw [hev v01] at hh
      have hd : f2Dot v01 0 = 0 ∧ f2Dot v01 v10 = 0 ∧ f2Dot v01 v01 = 1 ∧ f2Dot v01 v11 = 1 := by
        simp [f2Dot, Fin.sum_univ_two, v10, v01, v11]
      rw [Finset.sum_insert (by simp [v_ne_zero.1.symm, v_ne_zero.2.1.symm, v_ne_zero.2.2.1.symm]),
        Finset.sum_insert (by simp [v_ne_zero.2.2.2.1, v_ne_zero.2.2.2.2.1]),
        Finset.sum_pair v_ne_zero.2.2.2.2.2] at hh
      simp [hd] at hh; linarith
    have hsum3 : x 0 0 + x 0 v11 ≥ 1 := by
      have hh := h3; rw [hev v11] at hh
      have hd : f2Dot v11 0 = 0 ∧ f2Dot v11 v10 = 1 ∧ f2Dot v11 v01 = 1 ∧ f2Dot v11 v11 = 0 := by
        simp [f2Dot, Fin.sum_univ_two, v10, v01, v11]; decide
      rw [Finset.sum_insert (by simp [v_ne_zero.1.symm, v_ne_zero.2.1.symm, v_ne_zero.2.2.1.symm]),
        Finset.sum_insert (by simp [v_ne_zero.2.2.2.1, v_ne_zero.2.2.2.2.1]),
        Finset.sum_pair v_ne_zero.2.2.2.2.2] at hh
      simp [hd] at hh; linarith
    have hx00 : x 0 0 = 1 := by linarith [hxTP.1 0 0, hxTP.1 0 v10, hxTP.1 0 v01, hxTP.1 0 v11]
    have hx0z : x 0 v10 = 0 ∧ x 0 v01 = 0 ∧ x 0 v11 = 0 := by
      refine ⟨by linarith [hxTP.1 0 v10, hxTP.1 0 v01, hxTP.1 0 v11],
        by linarith [hxTP.1 0 v10, hxTP.1 0 v01, hxTP.1 0 v11],
        by linarith [hxTP.1 0 v10, hxTP.1 0 v01, hxTP.1 0 v11]⟩
    have hxEq : x = fullIncidenceVec (0 : Fin 1 → F2Vec 2) := by
      ext i ω; fin_cases i
      rcases f2Vec2_cases ω with rfl | rfl | rfl | rfl
      · simp [fullIncidenceVec, hx00]
      · simp [fullIncidenceVec, v_ne_zero.1.symm, hx0z.1]
      · simp [fullIncidenceVec, v_ne_zero.2.1.symm, hx0z.2.1]
      · simp [fullIncidenceVec, v_ne_zero.2.2.1.symm, hx0z.2.2]
    rw [hxEq]; exact subset_convexHull ℚ _ ⟨0, by change ∑ i : Fin 1, (0 : F2Vec 2) = 0; simp, rfl⟩
  · /- `n ≥ 2`: pure-`ℚ` separation via `not_mem_convexHull_fin_sep` + finite minimizer + duals. -/
    by_contra hxnot
    let ctList := (Finset.univ.filter fun ξ : Fin n → F2Vec 2 =>
      FredeKM24CyclicTransversalCore.IsCyclic ξ).toList
    let eCoord : (Fin n × F2Vec 2) ≃ Fin (n * 4) :=
      (Equiv.prodCongrRight fun _ => Fintype.equivFinOfCardEq (f2Vec_card 2)).trans finProdFinEquiv
    let verts : Fin ctList.length → (Fin (n * 4) → ℚ) := fun k q =>
      let p := eCoord.symm q; fullIncidenceVec ctList[k] p.1 p.2
    let iso : FullVec 2 n ≃ₗ[ℚ] (Fin (n * 4) → ℚ) := {
      toFun := fun z q => let p := eCoord.symm q; z p.1 p.2
      invFun := fun v i ω => v (eCoord (i, ω))
      left_inv := fun z => by ext i ω; simp
      right_inv := fun v => by ext q; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have hnot' : iso x ∉ convexHull ℚ (Set.range verts) := fun hmem => by
      apply hxnot
      have hsub : iso.symm.toAffineMap '' convexHull ℚ (Set.range verts) ⊆ fullCTP 2 n := by
        rw [AffineMap.image_convexHull]; refine convexHull_mono ?_
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        have hmemCT : FredeKM24CyclicTransversalCore.IsCyclic ctList[k] := by
          have hk := List.getElem_mem k.isLt
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).2
        exact ⟨ctList[k], hmemCT, by ext i ω; simp [iso, verts]⟩
      have hx' := hsub ⟨iso x, hmem, rfl⟩
      simpa using hx'
    obtain ⟨cR, βR, hcR_le, hβ_lt⟩ := not_mem_convexHull_fin_sep verts hnot'
    let c0 : FullVec 2 n := fun i ω => -cR (eCoord (i, ω))
    let β0 : ℚ := -βR
    have hc0_ge : ∀ ξ ∈ fullCT 2 n, β0 ≤ ∑ i : Fin n, c0 i (ξ i) := fun ξ hξ => by
      have hmem : ξ ∈ ctList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩)
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
      have hle := hcR_le ⟨k, hk⟩
      have hsum : ∑ j : Fin (n * 4), cR j * verts ⟨k, hk⟩ j = ∑ i : Fin n, cR (eCoord (i, ξ i)) := by
        rw [← Equiv.sum_comp eCoord, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (ξ i)]
        · simp [verts, Equiv.symm_apply_apply, fullIncidenceVec, hkeq]
        · intro ω _ hne; simp [verts, Equiv.symm_apply_apply, fullIncidenceVec, hkeq, hne.symm]
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [hsum] at hle
      have hnegsum : ∑ i : Fin n, c0 i (ξ i) = -∑ i : Fin n, cR (eCoord (i, ξ i)) := by
        simp [c0, Finset.sum_neg_distrib]
      linarith
    have hx_lt : ∑ i : Fin n, ∑ ω : F2Vec 2, c0 i ω * x i ω < β0 := by
      have hsum : ∑ j : Fin (n * 4), cR j * iso x j = ∑ i : Fin n, ∑ ω : F2Vec 2, cR (eCoord (i, ω)) * x i ω := by
        rw [← Equiv.sum_comp eCoord, Fintype.sum_prod_type]
        simp [iso, Equiv.symm_apply_apply]
      have hnegsum : ∑ i : Fin n, ∑ ω : F2Vec 2, c0 i ω * x i ω =
          -∑ i : Fin n, ∑ ω : F2Vec 2, cR (eCoord (i, ω)) * x i ω := by
        simp [c0, neg_mul, Finset.sum_neg_distrib]
      linarith
    /- Pick a cyclic transversal `ξ⋆` minimizing `∑ i, c0 i (ξ i)`. -/
    let ctFin : Finset (Fin n → F2Vec 2) := Finset.univ.filter fun ξ =>
      FredeKM24CyclicTransversalCore.IsCyclic ξ
    have hctNe : ctFin.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sum_const_zero⟩⟩
    obtain ⟨ξstar, hξstarMem, hξstarMin⟩ := Finset.exists_min_image ctFin (fun ξ => ∑ i, c0 i (ξ i)) hctNe
    have hξstarC : FredeKM24CyclicTransversalCore.IsCyclic ξstar := (Finset.mem_filter.mp hξstarMem).2
    let x' : FullVec 2 n := fullSigmaShift ξstar x
    have hx' : x' ∈ fullLosPolytope 2 n := by
      refine ⟨(fullSigmaShift_preserves ξstar).1 ▸ Set.mem_image_of_mem _ hx.1, fun η I hη hI => ?_⟩
      have h := (rem_4_3_sigmaShift_los hξstarC η hI x).2
      rw [h]
      exact hx.2 η _ hη (rem_4_3_sigmaShift_los hξstarC η hI x).1
    let c : FullVec 2 n := fun i ω => c0 i (ω + ξstar i) - c0 i (ξstar i)
    have hc0 : ∀ i, c i 0 = 0 := fun i => by simp [c]
    have hx'_lt : ∑ i : Fin n, ∑ ω : F2Vec 2, c i ω * x' i ω < 0 := by
      have hxTP := hx.1; rw [fullTP_eq_hrep] at hxTP
      have hsum_c : (∑ i : Fin n, ∑ ω : F2Vec 2, c i ω * x' i ω) =
          (∑ i : Fin n, ∑ ω : F2Vec 2, c0 i ω * x i ω) - (∑ i : Fin n, c0 i (ξstar i)) := by
        have h1 : ∀ i : Fin n, ∑ ω : F2Vec 2, c i ω * x' i ω =
            (∑ ω : F2Vec 2, c0 i ω * x i ω) - c0 i (ξstar i) := fun i => by
          have hsub : ∀ ω : F2Vec 2, c i ω * x' i ω =
              c0 i (ω + ξstar i) * x i (ω + ξstar i) - c0 i (ξstar i) * x i (ω + ξstar i) := fun ω =>
            sub_mul _ _ _
          simp_rw [hsub, Finset.sum_sub_distrib]
          have hA : ∑ ω : F2Vec 2, c0 i (ω + ξstar i) * x i (ω + ξstar i) =
              ∑ ω : F2Vec 2, c0 i ω * x i ω :=
            Fintype.sum_equiv (Equiv.addRight (ξstar i)) _ _ fun _ => rfl
          have hB : ∑ ω : F2Vec 2, c0 i (ξstar i) * x i (ω + ξstar i) = c0 i (ξstar i) := by
            rw [← Finset.mul_sum]
            have hS : ∑ ω : F2Vec 2, x i (ω + ξstar i) = 1 :=
              (Fintype.sum_equiv (Equiv.addRight (ξstar i)) _ _ fun _ => rfl).trans (hxTP.2 i)
            rw [hS, mul_one]
          rw [hA, hB]
        simp_rw [h1, Finset.sum_sub_distrib]
      have hξstar_bd := hc0_ge ξstar hξstarC
      linarith
    have hc_min : ∀ ξ ∈ fullCT 2 n, 0 ≤ ∑ i : Fin n, c i (ξ i) := fun ξ hξ => by
      have hξ_shift : (fun i => ξ i + ξstar i) ∈ ctFin := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ∑ i : Fin n, (ξ i + ξstar i) = 0; rw [Finset.sum_add_distrib, hξ, hξstarC, add_zero]
      have hmin := hξstarMin _ hξ_shift
      have hsub : (∑ i : Fin n, c i (ξ i)) = (∑ i, c0 i (ξ i + ξstar i)) - ∑ i, c0 i (ξstar i) := by
        simp [c, Finset.sum_sub_distrib]
      linarith
    have hij : ∀ i j : Fin n, i ≠ j →
        0 ≤ c i v10 + c j v10 ∧ 0 ≤ c i v01 + c j v01 ∧ 0 ≤ c i v11 + c j v11 := fun i j hne => by
      have hmem : ∀ ω : F2Vec 2, (fun k => if k = i then ω else if k = j then ω else 0) ∈ fullCT 2 n := fun ω => by
        change (∑ k : Fin n, if k = i then ω else if k = j then ω else 0) = 0
        rw [Finset.sum_eq_add i j hne]
        · simp [show ω + ω = 0 from funext fun q => CharTwo.add_self_eq_zero (ω q)]
        · intro k _ hk; simp [hk.1, hk.2]
        · exact fun h => absurd (Finset.mem_univ _) h
        · exact fun h => absurd (Finset.mem_univ _) h
      have heval : ∀ ω : F2Vec 2,
          (∑ k : Fin n, c k (if k = i then ω else if k = j then ω else 0)) = c i ω + c j ω := fun ω => by
        rw [Finset.sum_eq_add i j hne]
        · simp [hne.symm]
        · intro k _ hk; simp [hk.1, hk.2, hc0 k]
        · exact fun h => absurd (Finset.mem_univ _) h
        · exact fun h => absurd (Finset.mem_univ _) h
      exact ⟨by simpa [heval] using hc_min _ (hmem v10),
        by simpa [heval] using hc_min _ (hmem v01),
        by simpa [heval] using hc_min _ (hmem v11)⟩
    have hijk_gen : ∀ (ω1 ω2 ω3 : F2Vec 2), ω1 + ω2 + ω3 = 0 →
        ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i → 0 ≤ c i ω1 + c j ω2 + c k ω3 :=
        fun ω1 ω2 ω3 hω i j k hij' hjk hki => by
      let ξ : Fin n → F2Vec 2 := fun t => if t = i then ω1 else if t = j then ω2 else if t = k then ω3 else 0
      have hξC : ξ ∈ fullCT 2 n := by
        change ∑ t : Fin n, ξ t = 0
        rw [← Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ ξ (Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ j⟩),
          ← Finset.add_sum_erase _ ξ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)]
        have hzero : ∑ t ∈ ((Finset.univ.erase i).erase j).erase k, ξ t = 0 := Finset.sum_eq_zero fun t ht => by
          simp only [Finset.mem_erase] at ht; simp [ξ, ht.1, ht.2.1, ht.2.2.1]
        simp [ξ, hzero, hij'.symm, hki, hjk.symm]
        simpa [add_assoc] using hω
      have heval : ∑ t : Fin n, c t (ξ t) = c i ω1 + c j ω2 + c k ω3 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ j⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)]
        have hzero : ∑ t ∈ ((Finset.univ.erase i).erase j).erase k, c t (ξ t) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp only [Finset.mem_erase] at ht; simp [ξ, ht.1, ht.2.1, ht.2.2.1, hc0 t]
        simp [ξ, hzero, hij'.symm, hki, hjk.symm, add_assoc]
      rw [← heval]; exact hc_min ξ hξC
    have hnonneg_from_c : 0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * x' j ω := by
      /- Either at most one block has negative coordinates (Case 1) or at least two do (Case 2). -/
      by_cases hcase1 : ∃ i0 : Fin n, ∀ j ≠ i0, 0 ≤ c j v10 ∧ 0 ≤ c j v01 ∧ 0 ≤ c j v11
      · rcases hcase1 with ⟨i0, hnn_i0⟩
        let S := Finset.univ.erase i0
        have hSne : S.Nonempty := by
          obtain ⟨j, hj⟩ := fin_exists_ne (by omega : 2 ≤ n) i0
          exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
        let L10 := max (-c i0 v10) 0; let L01 := max (-c i0 v01) 0; let L11 := max (-c i0 v11) 0
        let u10 := S.inf' hSne fun j => c j v10; let u01 := S.inf' hSne fun j => c j v01
        let u11 := S.inf' hSne fun j => c j v11
        obtain ⟨j10, hj10S, hj10eq⟩ := Finset.exists_mem_eq_inf' hSne fun j => c j v10
        obtain ⟨j01, hj01S, hj01eq⟩ := Finset.exists_mem_eq_inf' hSne fun j => c j v01
        obtain ⟨j11, hj11S, hj11eq⟩ := Finset.exists_mem_eq_inf' hSne fun j => c j v11
        have hj10ne : j10 ≠ i0 := (Finset.mem_erase.mp hj10S).1; have hj01ne : j01 ≠ i0 := (Finset.mem_erase.mp hj01S).1
        have hj11ne : j11 ≠ i0 := (Finset.mem_erase.mp hj11S).1
        have htri_sym : ∀ (e : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2),
            (∀ y ∈ fullLosPolytope 2 n,
              0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j (e ω) * y j ω) →
            0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * x' j ω := fun e he => by
          have hy' : fullMapF2Equiv e.symm x' ∈ fullLosPolytope 2 n :=
            (fullMapF2Equiv_preserves e.symm x').2.mpr hx'
          have hpos := he _ hy'
          have hsum_eq : (∑ j : Fin n, ∑ ω : F2Vec 2, c j (e ω) * fullMapF2Equiv e.symm x' j ω) =
              ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * x' j ω := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact Fintype.sum_equiv e.toEquiv _ _ fun ω => by simp [fullMapF2Equiv]
          linarith
        have hcond : ∀ e : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2,
            let c' : FullVec 2 n := fun j ω => c j (e ω)
            (∀ j, c' j 0 = 0) ∧
            (∀ j ≠ i0, 0 ≤ c' j v10 ∧ 0 ≤ c' j v01 ∧ 0 ≤ c' j v11) ∧
            (∀ i j : Fin n, i ≠ j →
              0 ≤ c' i v10 + c' j v10 ∧ 0 ≤ c' i v01 + c' j v01 ∧ 0 ≤ c' i v11 + c' j v11) ∧
            (∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i → 0 ≤ c' i v10 + c' j v01 + c' k v11) ∧
            (∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i → 0 ≤ c' i v01 + c' j v10 + c' k v11) := fun e => by
          have he0 : e 0 = 0 := map_zero e
          have hne0 : ∀ v ≠ 0, e v ≠ 0 := fun v hv h => hv (e.injective (h.trans he0.symm))
          have hne_e : e v10 ≠ 0 ∧ e v01 ≠ 0 ∧ e v11 ≠ 0 ∧ e v10 ≠ e v01 ∧ e v10 ≠ e v11 ∧ e v01 ≠ e v11 :=
            ⟨hne0 _ v_ne_zero.1, hne0 _ v_ne_zero.2.1, hne0 _ v_ne_zero.2.2.1,
              e.injective.ne v_ne_zero.2.2.2.1, e.injective.ne v_ne_zero.2.2.2.2.1,
              e.injective.ne v_ne_zero.2.2.2.2.2⟩
          have hmemO : ∀ ω, ω = v10 ∨ ω = v01 ∨ ω = v11 → e ω = v10 ∨ e ω = v01 ∨ e ω = v11 := fun ω hω => by
            rcases f2Vec2_cases (e ω) with h0 | h1 | h2 | h3
            · exfalso; rcases hω with rfl | rfl | rfl <;>
                first | exact hne_e.1 h0 | exact hne_e.2.1 h0 | exact hne_e.2.2.1 h0
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          have hin : ∀ j ≠ i0, ∀ ω, (ω = v10 ∨ ω = v01 ∨ ω = v11) → 0 ≤ c j (e ω) := fun j hj ω hω => by
            rcases hmemO ω hω with h | h | h <;> rw [h] <;>
              first | exact (hnn_i0 j hj).1 | exact (hnn_i0 j hj).2.1 | exact (hnn_i0 j hj).2.2
          have hij' : ∀ i j : Fin n, i ≠ j → ∀ ω, (ω = v10 ∨ ω = v01 ∨ ω = v11) →
              0 ≤ c i (e ω) + c j (e ω) := fun i j hij0 ω hω => by
            rcases hmemO ω hω with h | h | h <;> rw [h] <;>
              first | exact (hij i j hij0).1 | exact (hij i j hij0).2.1 | exact (hij i j hij0).2.2
          have hsumO : e v10 + e v01 + e v11 = 0 := by
            rw [← map_add, ← map_add, show v10 + v01 + v11 = 0 by
              ext k; fin_cases k <;> decide, map_zero]
          refine ⟨fun j => by simp [he0, hc0 j],
            fun j hj => ⟨hin j hj v10 (Or.inl rfl), hin j hj v01 (Or.inr (Or.inl rfl)),
              hin j hj v11 (Or.inr (Or.inr rfl))⟩,
            fun i j hij0 => ⟨hij' i j hij0 v10 (Or.inl rfl), hij' i j hij0 v01 (Or.inr (Or.inl rfl)),
              hij' i j hij0 v11 (Or.inr (Or.inr rfl))⟩,
            fun i j k h1 h2 h3 => hijk_gen (e v10) (e v01) (e v11) hsumO i j k h1 h2 h3,
            fun i j k h1 h2 h3 => hijk_gen (e v01) (e v10) (e v11) (by
              rw [add_comm (e v01) (e v10)]; exact hsumO) i j k h1 h2 h3⟩
        have hsum_v : v10 + v01 + v11 = 0 := by ext q; fin_cases q <;> decide
        have hsum_v' : v01 + v10 + v11 = 0 := by ext q; fin_cases q <;> decide
        by_cases hg11 : u10 + u01 < L11
        · dsimp only [u10, u01] at hg11; rw [hj10eq, hj01eq] at hg11
          exact htri_sym (.refl (ZMod 2) (F2Vec 2)) (case1_sorted_duals (by omega) c i0 hc0 hnn_i0 hij
            (fun i j k h1 h2 h3 => hijk_gen v10 v01 v11 hsum_v i j k h1 h2 h3)
            (fun i j k h1 h2 h3 => hijk_gen v01 v10 v11 hsum_v' i j k h1 h2 h3)
            (Or.inl ⟨j10, hj10ne, j01, hj01ne, hg11⟩))
        · by_cases hg10 : u01 + u11 < L10
          · dsimp only [u01, u11] at hg10; rw [hj01eq, hj11eq] at hg10
            have hc' := hcond autCycle
            exact htri_sym autCycle (case1_sorted_duals (by omega) _ i0
              hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2
              (Or.inl ⟨j01, hj01ne, j11, hj11ne, by
                rw [aut_eval.2.1.1, aut_eval.2.1.2.1, aut_eval.2.1.2.2]; exact hg10⟩))
          · by_cases hg01 : u10 + u11 < L01
            · dsimp only [u10, u11] at hg01; rw [hj10eq, hj11eq] at hg01
              have hc' := hcond autSwap01_11
              exact htri_sym autSwap01_11 (case1_sorted_duals (by omega) _ i0
                hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2
                (Or.inl ⟨j10, hj10ne, j11, hj11ne, by
                  rw [aut_eval.2.2.1.1, aut_eval.2.2.1.2.1, aut_eval.2.2.1.2.2]; exact hg01⟩))
            · by_cases ht1 : L10 + L01 < L11
              · have hc' := hcond (.refl (ZMod 2) (F2Vec 2))
                exact htri_sym (.refl (ZMod 2) (F2Vec 2))
                  (case1_sorted_duals (by omega) _ i0 hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2
                    (Or.inr (Or.inr ht1)))
              · by_cases ht2 : L01 + L11 < L10
                · have hc' := hcond autCycle
                  exact htri_sym autCycle
                    (case1_sorted_duals (by omega) _ i0 hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2
                      (Or.inr (Or.inr (by
                        rw [aut_eval.2.1.1, aut_eval.2.1.2.1, aut_eval.2.1.2.2]; exact ht2))))
                · by_cases ht3 : L10 + L11 < L01
                  · have hc' := hcond autSwap01_11
                    exact htri_sym autSwap01_11
                      (case1_sorted_duals (by omega) _ i0 hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2
                        (Or.inr (Or.inr (by
                          rw [aut_eval.2.2.1.1, aut_eval.2.2.1.2.1, aut_eval.2.2.1.2.2]; exact ht3))))
                  · exact htri_sym (.refl (ZMod 2) (F2Vec 2)) (case1_sorted_duals (by omega) c i0 hc0 hnn_i0 hij
                      (fun i j k h1 h2 h3 => hijk_gen v10 v01 v11 hsum_v i j k h1 h2 h3)
                      (fun i j k h1 h2 h3 => hijk_gen v01 v10 v11 hsum_v' i j k h1 h2 h3)
                      (Or.inr (Or.inl ⟨not_lt.mp ht2, not_lt.mp ht3⟩)))
      · /- Case 2: at least two blocks have a strictly negative coordinate. -/
        push Not at hcase1
        let hasNeg : Fin n → Prop := fun j => c j v10 < 0 ∨ c j v01 < 0 ∨ c j v11 < 0
        have hnot_nn : ∀ j, (0 ≤ c j v10 → 0 ≤ c j v01 → c j v11 < 0) → hasNeg j := fun j hj => by
          by_contra hno; simp only [hasNeg, not_or, not_lt] at hno
          exact absurd (hj hno.1 hno.2.1) (not_lt.mpr hno.2.2)
        have hfind1 : ∃ i1 : Fin n, hasNeg i1 := by
          by_cases h0 : hasNeg ⟨0, by omega⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
          · rcases hcase1 ⟨0, by omega⟩ with ⟨j, _, hj⟩; exact ⟨j, hnot_nn j hj⟩
        rcases hfind1 with ⟨i1, hi1⟩
        have hfind2 : ∃ i2 : Fin n, i1 ≠ i2 ∧ hasNeg i2 := by
          rcases hcase1 i1 with ⟨j, hji, hj⟩; exact ⟨j, hji.symm, hnot_nn j hj⟩
        rcases hfind2 with ⟨i2, hne12, hi2⟩
        let pickMin (i : Fin n) : F2Vec 2 :=
          if c i v10 ≤ c i v01 ∧ c i v10 ≤ c i v11 then v10
          else if c i v01 ≤ c i v11 then v01 else v11
        have hpick_spec : ∀ i, hasNeg i →
            (pickMin i = v10 ∨ pickMin i = v01 ∨ pickMin i = v11) ∧ c i (pickMin i) < 0 ∧
            (c i (pickMin i) ≤ c i v10 ∧ c i (pickMin i) ≤ c i v01 ∧ c i (pickMin i) ≤ c i v11) := fun i hi => by
          dsimp [pickMin]; split_ifs with h1 h2
          · refine ⟨Or.inl rfl, by rcases hi with h | h | h <;> linarith, le_rfl, h1.1, h1.2⟩
          · have h01 : c i v01 < c i v10 := by rcases not_and_or.mp h1 with hn | hn <;> linarith
            exact ⟨Or.inr (Or.inl rfl), by rcases hi with h | h | h <;> linarith, h01.le, le_rfl, h2⟩
          · have h10 : c i v11 < c i v10 := by
              have := not_le.mp h2; rcases not_and_or.mp h1 with hn | hn <;> linarith
            exact ⟨Or.inr (Or.inr rfl), by rcases hi with h | h | h <;> linarith, h10.le, (not_le.mp h2).le, le_rfl⟩
        obtain ⟨hω1_mem, hω1_neg, hω1_min⟩ := hpick_spec i1 hi1
        obtain ⟨hω2_mem, hω2_neg, hω2_min⟩ := hpick_spec i2 hi2
        let ω1 := pickMin i1
        let ω2 := pickMin i2
        have hω12_ne : ω1 ≠ ω2 := fun heq => by
          dsimp [ω1, ω2] at heq
          rcases hω1_mem with h | h | h <;> rw [h] at heq hω1_neg
          · have := (hij i1 i2 hne12).1; rw [← heq] at hω2_neg; linarith
          · have := (hij i1 i2 hne12).2.1; rw [← heq] at hω2_neg; linarith
          · have := (hij i1 i2 hne12).2.2; rw [← heq] at hω2_neg; linarith
        have hthird : ∀ j : Fin n, j ≠ i1 → j ≠ i2 →
            0 ≤ c j v10 ∧ 0 ≤ c j v01 ∧ 0 ≤ c j v11 := fun j hj1 hj2 => by
          have hs_ω12 : ∀ a b : F2Vec 2, (a = v10 ∨ a = v01 ∨ a = v11) → (b = v10 ∨ b = v01 ∨ b = v11) →
              a ≠ b → ∃ k, (k = v10 ∨ k = v01 ∨ k = v11) ∧ a + b + k = 0 ∧
                (∀ ω, ω = v10 ∨ ω = v01 ∨ ω = v11 → ω = a ∨ ω = b ∨ ω = k) := by
            intro a b ha hb hab
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact ⟨v11, Or.inr (Or.inr rfl), by ext q; fin_cases q <;> decide,
                fun ω h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · exact ⟨v01, Or.inr (Or.inl rfl), by ext q; fin_cases q <;> decide,
                fun ω h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · exact ⟨v11, Or.inr (Or.inr rfl), by ext q; fin_cases q <;> decide,
                fun ω h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · exact absurd rfl hab
            · exact ⟨v10, Or.inl rfl, by ext q; fin_cases q <;> decide,
                fun ω h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · exact ⟨v01, Or.inr (Or.inl rfl), by ext q; fin_cases q <;> decide,
                fun ω h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · exact ⟨v10, Or.inl rfl, by ext q; fin_cases q <;> decide,
                fun ω h => by rcases h with rfl | rfl | rfl <;> simp⟩
            · exact absurd rfl hab
          obtain ⟨ω3, hω3_mem, hsum3, hcov⟩ := hs_ω12 ω1 ω2 hω1_mem hω2_mem hω12_ne
          have hnn_all : ∀ ω, (ω = v10 ∨ ω = v01 ∨ ω = v11) → 0 ≤ c j ω := fun ω hω => by
            rcases hcov ω hω with hω_eq | hω_eq | hω_eq <;> rw [hω_eq]
            · have hij1 := hij i1 j hj1.symm; have : 0 ≤ c i1 ω1 + c j ω1 := by
                dsimp only [ω1]; rcases hω1_mem with h | h | h <;> rw [h] <;>
                  first | exact hij1.1 | exact hij1.2.1 | exact hij1.2.2
              linarith
            · have hij2 := hij i2 j hj2.symm; have : 0 ≤ c i2 ω2 + c j ω2 := by
                dsimp only [ω2]; rcases hω2_mem with h | h | h <;> rw [h] <;>
                  first | exact hij2.1 | exact hij2.2.1 | exact hij2.2.2
              linarith
            · have := hijk_gen ω1 ω2 ω3 hsum3 i1 i2 j hne12 hj2.symm hj1
              linarith
          exact ⟨hnn_all v10 (Or.inl rfl), hnn_all v01 (Or.inr (Or.inl rfl)),
            hnn_all v11 (Or.inr (Or.inr rfl))⟩
        /- Map `(ω1, ω2) ↦ (v10, v01)` by an automorphism `e : F2Vec 2 ≃ₗ F2Vec 2`. -/
        have he_pair : ∃ e : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2, e v10 = ω1 ∧ e v01 = ω2 := by
          rcases hω1_mem with h1 | h1 | h1 <;> rcases hω2_mem with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hω12_ne
          · exact ⟨.refl (ZMod 2) (F2Vec 2), h1.symm, h2.symm⟩
          · exact ⟨autSwap01_11, by dsimp only [ω1]; rw [h1]; exact aut_eval.2.2.1.1,
              by dsimp only [ω2]; rw [h2]; exact aut_eval.2.2.1.2.1⟩
          · exact ⟨autSwap10_01, by dsimp only [ω1]; rw [h1]; exact aut_eval.1.1,
              by dsimp only [ω2]; rw [h2]; exact aut_eval.1.2.1⟩
          · exact absurd (h1.trans h2.symm) hω12_ne
          · exact ⟨autCycle, by dsimp only [ω1]; rw [h1]; exact aut_eval.2.1.1,
              by dsimp only [ω2]; rw [h2]; exact aut_eval.2.1.2.1⟩
          · exact ⟨autCycle.symm,
              by dsimp only [ω1]; rw [h1]; exact autCycle.symm_apply_eq.mpr aut_eval.2.1.2.2.symm,
              by dsimp only [ω2]; rw [h2]; exact autCycle.symm_apply_eq.mpr aut_eval.2.1.1.symm⟩
          · exact ⟨autSwap10_11, by dsimp only [ω1]; rw [h1]; exact aut_eval.2.2.2.1,
              by dsimp only [ω2]; rw [h2]; exact aut_eval.2.2.2.2.1⟩
          · exact absurd (h1.trans h2.symm) hω12_ne
        rcases he_pair with ⟨e, he10, he01⟩
        have run_with : ∀ (f : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2) (a1 a2 : Fin n), a1 ≠ a2 →
            (∀ j, j ≠ a1 → j ≠ a2 → 0 ≤ c j (f v10) ∧ 0 ≤ c j (f v01) ∧ 0 ≤ c j (f v11)) →
            c a1 (f v10) < 0 → c a1 (f v10) ≤ c a1 (f v11) →
            c a2 (f v01) < 0 → c a2 (f v01) ≤ c a2 (f v11) →
            0 ≤ c a1 (f v10) - c a2 (f v01) + c a2 (f v11) →
            0 ≤ ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * x' j ω :=
            fun f a1 a2 ha hnn_a ha1 ha1_le ha2 ha2_le hstar => by
          let c' : FullVec 2 n := fun j ω => c j (f ω)
          have hf0 : f 0 = 0 := map_zero f
          have hf_mem : ∀ ω, ω = v10 ∨ ω = v01 ∨ ω = v11 → f ω = v10 ∨ f ω = v01 ∨ f ω = v11 := fun ω hω => by
            rcases f2Vec2_cases (f ω) with h0 | h | h | h
            · exfalso; rcases hω with rfl | rfl | rfl <;> exact absurd (f.injective (h0.trans hf0.symm)) (by
                first | exact v_ne_zero.1 | exact v_ne_zero.2.1 | exact v_ne_zero.2.2.1)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hfij : ∀ i j : Fin n, i ≠ j →
              0 ≤ c' i v10 + c' j v10 ∧ 0 ≤ c' i v01 + c' j v01 ∧ 0 ≤ c' i v11 + c' j v11 := fun i j hij0 => by
            dsimp only [c']
            have hmem : ∀ w, (w = v10 ∨ w = v01 ∨ w = v11) → 0 ≤ c i (f w) + c j (f w) := fun w hw => by
              rcases hf_mem w hw with h | h | h <;> rw [h]
              · exact (hij i j hij0).1
              · exact (hij i j hij0).2.1
              · exact (hij i j hij0).2.2
            exact ⟨hmem v10 (Or.inl rfl), hmem v01 (Or.inr (Or.inl rfl)), hmem v11 (Or.inr (Or.inr rfl))⟩
          have hfsum : f v10 + f v01 + f v11 = 0 := by
            rw [← map_add, ← map_add, show v10 + v01 + v11 = 0 by ext q; fin_cases q <;> decide, map_zero]
          have hpos := case2_canonical_duals c' ha (fun j => by simp [c', hf0, hc0 j]) hnn_a hfij
            (fun i j k h1 h2 h3 => hijk_gen (f v10) (f v01) (f v11) hfsum i j k h1 h2 h3)
            ha1 ha1_le ha2 ha2_le hstar (fullMapF2Equiv f.symm x')
            ((fullMapF2Equiv_preserves f.symm x').2.mpr hx')
          have hsum_eq : (∑ j : Fin n, ∑ ω : F2Vec 2, c' j ω * fullMapF2Equiv f.symm x' j ω) =
              ∑ j : Fin n, ∑ ω : F2Vec 2, c j ω * x' j ω :=
            Finset.sum_congr rfl fun j _ => Fintype.sum_equiv f.toEquiv _ _ fun ω => by
              simp [c', fullMapF2Equiv]
          linarith
        have he11_mem : e v11 = v10 ∨ e v11 = v01 ∨ e v11 = v11 := by
          rcases f2Vec2_cases (e v11) with h0 | h | h | h
          · exfalso; exact v_ne_zero.2.2.1 (e.injective (h0.trans (map_zero e).symm))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hc1_11 : c i1 (e v10) ≤ c i1 (e v11) := by
          rw [he10]; rcases he11_mem with h | h | h <;> rw [h] <;>
            first | exact hω1_min.1 | exact hω1_min.2.1 | exact hω1_min.2.2
        have hc2_11 : c i2 (e v01) ≤ c i2 (e v11) := by
          rw [he01]; rcases he11_mem with h | h | h <;> rw [h] <;>
            first | exact hω2_min.1 | exact hω2_min.2.1 | exact hω2_min.2.2
        have hsum11 : 0 ≤ c i1 (e v11) + c i2 (e v11) := by
          rcases he11_mem with h | h | h <;> rw [h] <;>
            first | exact (hij i1 i2 hne12).1 | exact (hij i1 i2 hne12).2.1 | exact (hij i1 i2 hne12).2.2
        have hthird_e : ∀ (f : F2Vec 2 ≃ₗ[ZMod 2] F2Vec 2) j, j ≠ i1 → j ≠ i2 →
            0 ≤ c j (f v10) ∧ 0 ≤ c j (f v01) ∧ 0 ≤ c j (f v11) := fun f j hj1 hj2 => by
          have hf0 := map_zero f
          have hm : ∀ ω, ω = v10 ∨ ω = v01 ∨ ω = v11 → f ω = v10 ∨ f ω = v01 ∨ f ω = v11 := fun ω hω => by
            rcases f2Vec2_cases (f ω) with h0 | h | h | h
            · exfalso; rcases hω with rfl | rfl | rfl <;> exact absurd (f.injective (h0.trans hf0.symm)) (by
                first | exact v_ne_zero.1 | exact v_ne_zero.2.1 | exact v_ne_zero.2.2.1)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have ht := hthird j hj1 hj2; refine ⟨?_, ?_, ?_⟩
          · rcases hm v10 (Or.inl rfl) with h | h | h <;> rw [h] <;> [exact ht.1; exact ht.2.1; exact ht.2.2]
          · rcases hm v01 (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h] <;> [exact ht.1; exact ht.2.1; exact ht.2.2]
          · rcases hm v11 (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h] <;> [exact ht.1; exact ht.2.1; exact ht.2.2]
        by_cases hstar : 0 ≤ c i1 (e v10) - c i2 (e v01) + c i2 (e v11)
        · exact run_with e i1 i2 hne12 (hthird_e e) (he10 ▸ hω1_neg) hc1_11 (he01 ▸ hω2_neg) hc2_11 hstar
        · let e' := autSwap10_01.trans e
          have he'10 : e' v10 = e v01 := by simp [e', aut_eval.1.1]
          have he'01 : e' v01 = e v10 := by simp [e', aut_eval.1.2.1]
          have he'11 : e' v11 = e v11 := by simp [e', aut_eval.1.2.2]
          exact run_with e' i2 i1 hne12.symm (fun j h1 h2 => hthird_e e' j h2 h1)
            (he'10 ▸ he01 ▸ hω2_neg) (by rw [he'10, he'11]; exact hc2_11)
            (he'01 ▸ he10 ▸ hω1_neg) (by rw [he'01, he'11]; exact hc1_11) (by rw [he'10, he'01, he'11]; linarith)
    linarith

/-- **Theorem 5.3 (`thm_5_3_rank_two_ctp_eq_los`):** Every block configuration `B` with
`B.rank ≤ 2` (and in particular `B.rank = 2`) has its cyclic transversal polytope completely
described inside `TP B` by the lifted odd-set inequalities: `CTP B = losPolytope B`. -/
theorem thm_5_3_rank_two_ctp_eq_los {d n : ℕ} (B : BlockConfig d n) (hBr : B.rank ≤ 2) :
    CTP B = losPolytope B := by
  have hr : B.rank = 0 ∨ B.rank = 1 ∨ B.rank = 2 := by omega
  rcases hr with h0 | h1 | h2
  · exact rank_zero_ctp_eq_los B h0
  · exact cor_5_2_rank_one_ctp_eq_los B h1
  · exact rank_eq_ctp_eq_los (fun B' => block_ctp_eq_los_of_full (fullCTP_two_eq_fullLosPolytope n) B') B h2

/-- Witness vector `xbar` on `FullVec d n` (`d ≥ 3, n ≥ 3`) separating `fullCTP d n` from
`fullLosPolytope d n` (`Proposition 5.4`). -/
def prop54Witness (d n : ℕ) (hd : 3 ≤ d) (_hn : 3 ≤ n) : FullVec d n := fun i ω =>
  let w0 : F2Vec d := 0
  let w100 : F2Vec d := f2Unit ⟨0, by omega⟩
  let w010 : F2Vec d := f2Unit ⟨1, by omega⟩
  let w001 : F2Vec d := f2Unit ⟨2, by omega⟩
  let w111 : F2Vec d := w100 + w010 + w001
  if i.val = 0 then
    if ω = w0 then (1 / 3 : ℚ) else if ω = w111 then (2 / 3 : ℚ) else 0
  else if i.val = 1 ∨ i.val = 2 then
    if ω = w0 then (1 / 3 : ℚ) else
      if ω = w100 ∨ ω = w010 ∨ ω = w001 ∨ ω = w111 then (1 / 6 : ℚ) else 0
  else if ω = w0 then 1 else 0

/-- Coordinates `(w0, w100, w010, w001, w111)` in `𝔽₂^d` (`d ≥ 3`) are pairwise distinct. -/
private theorem prop54_disj {d : ℕ} (hd : 3 ≤ d) (w0 w100 w010 w001 w111 : F2Vec d)
    (hw0 : w0 = 0) (hw1 : w100 = f2Unit ⟨0, by omega⟩) (hw2 : w010 = f2Unit ⟨1, by omega⟩)
    (hw3 : w001 = f2Unit ⟨2, by omega⟩) (hw111 : w111 = w100 + w010 + w001) :
    w0 ≠ w100 ∧ w0 ≠ w010 ∧ w0 ≠ w001 ∧ w0 ≠ w111 ∧
      w100 ≠ w010 ∧ w100 ≠ w001 ∧ w100 ≠ w111 ∧
      w010 ≠ w001 ∧ w010 ≠ w111 ∧ w001 ≠ w111 := by
  subst hw0; subst hw1; subst hw2; subst hw3; subst hw111
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    solve | (have h0 := congrFun h ⟨0, by omega⟩; simp [f2Unit] at h0) |
      (have h1 := congrFun h ⟨1, by omega⟩; simp [f2Unit] at h1) |
      (have h2 := congrFun h ⟨2, by omega⟩; simp [f2Unit] at h2)

private lemma f2z_01 {dc : Decidable ((0 : ZMod 2) = 1)} (u v : ℚ) :
    @ite ℚ ((0 : ZMod 2) = 1) dc u v = v := by
  cases dc with | isTrue h => exact absurd h (by decide) | isFalse _ => rfl

private lemma f2z_10 {dc : Decidable ((1 : ZMod 2) = 0)} (u v : ℚ) :
    @ite ℚ ((1 : ZMod 2) = 0) dc u v = v := by
  cases dc with | isTrue h => exact absurd h (by decide) | isFalse _ => rfl

private lemma f2z_00 {dc : Decidable ((0 : ZMod 2) = 0)} (u v : ℚ) :
    @ite ℚ ((0 : ZMod 2) = 0) dc u v = u := by
  cases dc with | isTrue _ => rfl | isFalse h => exact absurd rfl h

private lemma f2z_11 {dc : Decidable ((1 : ZMod 2) = 1)} (u v : ℚ) :
    @ite ℚ ((1 : ZMod 2) = 1) dc u v = u := by
  cases dc with | isTrue _ => rfl | isFalse h => exact absurd rfl h

private lemma f2z_T {dc : Decidable True} (u v : ℚ) : @ite ℚ True dc u v = u := by
  cases dc with | isTrue _ => rfl | isFalse h => exact absurd trivial h

private theorem prop54_zmod2_i0 (a b c : ZMod 2) (t : ℚ)
    (ht : (((((if (0 : ZMod 2) = 1 then (1 / 3 : ℚ) else 0) + (if a = 1 then (1 / 6 : ℚ) else 0)) +
          (if b = 1 then (1 / 6 : ℚ) else 0)) + (if c = 1 then (1 / 6 : ℚ) else 0)) +
          (if a + b + c = 1 then (1 / 6 : ℚ) else 0)) +
        (((((if (0 : ZMod 2) = 1 then (1 / 3 : ℚ) else 0) + (if a = 1 then (1 / 6 : ℚ) else 0)) +
          (if b = 1 then (1 / 6 : ℚ) else 0)) + (if c = 1 then (1 / 6 : ℚ) else 0)) +
          (if a + b + c = 1 then (1 / 6 : ℚ) else 0)) ≤ t) :
    (1 : ℚ) ≤ ((if (0 : ZMod 2) = 0 then (1 / 3 : ℚ) else 0) +
      (if a + b + c = 0 then (2 / 3 : ℚ) else 0)) + t := by
  rw [f2z_01 (1 / 3) 0] at ht; rw [f2z_00 (1 / 3) 0]
  have h20 : (1 : ZMod 2) + 1 = 0 := by decide
  have h31 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    (simp only [add_zero, zero_add] at ht ⊢
     (try rw [h31] at ht); (try rw [h31]); (try rw [h20] at ht); (try rw [h20])
     repeat (first | rw [f2z_01] at ht | rw [f2z_11] at ht | rw [f2z_10] at ht | rw [f2z_00] at ht | rw [f2z_T] at ht)
     repeat (first | rw [f2z_01] | rw [f2z_11] | rw [f2z_10] | rw [f2z_00] | rw [f2z_T])
     linarith)

private theorem prop54_zmod2_i12 (a b c : ZMod 2) (t : ℚ)
    (ht : ((if (0 : ZMod 2) = 1 then (1 / 3 : ℚ) else 0) + (if a + b + c = 1 then (2 / 3 : ℚ) else 0)) +
      (((((if (0 : ZMod 2) = 1 then (1 / 3 : ℚ) else 0) + (if a = 1 then (1 / 6 : ℚ) else 0)) +
          (if b = 1 then (1 / 6 : ℚ) else 0)) + (if c = 1 then (1 / 6 : ℚ) else 0)) +
          (if a + b + c = 1 then (1 / 6 : ℚ) else 0)) ≤ t) :
    (1 : ℚ) ≤ (((((if (0 : ZMod 2) = 0 then (1 / 3 : ℚ) else 0) + (if a = 0 then (1 / 6 : ℚ) else 0)) +
          (if b = 0 then (1 / 6 : ℚ) else 0)) + (if c = 0 then (1 / 6 : ℚ) else 0)) +
          (if a + b + c = 0 then (1 / 6 : ℚ) else 0)) + t := by
  rw [f2z_01 (1 / 3) 0] at ht; rw [f2z_00 (1 / 3) 0]
  have h20 : (1 : ZMod 2) + 1 = 0 := by decide
  have h31 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    (simp only [add_zero, zero_add] at ht ⊢
     (try rw [h31] at ht); (try rw [h31]); (try rw [h20] at ht); (try rw [h20])
     repeat (first | rw [f2z_01] at ht | rw [f2z_11] at ht | rw [f2z_10] at ht | rw [f2z_00] at ht | rw [f2z_T] at ht)
     repeat (first | rw [f2z_01] | rw [f2z_11] | rw [f2z_10] | rw [f2z_00] | rw [f2z_T])
     linarith)

/-- The Proposition 5.4 witness belongs to `fullLosPolytope d n` for `d ≥ 3, n ≥ 3`. -/
private theorem prop54Witness_mem_fullLos {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    prop54Witness d n hd hn ∈ fullLosPolytope d n := by
  classical
  let w0 : F2Vec d := 0
  let w100 : F2Vec d := f2Unit ⟨0, by omega⟩; let w010 : F2Vec d := f2Unit ⟨1, by omega⟩
  let w001 : F2Vec d := f2Unit ⟨2, by omega⟩; let w111 : F2Vec d := w100 + w010 + w001
  have hdisj := prop54_disj hd w0 w100 w010 w001 w111 rfl rfl rfl rfl rfl
  let x := prop54Witness d n hd hn
  have hx_nonneg : ∀ i ω, 0 ≤ x i ω := fun i ω => by dsimp [x, prop54Witness]; split_ifs <;> norm_num
  have hx_zero : ∀ i ω, ω ∉ ({w0, w100, w010, w001, w111} : Finset (F2Vec d)) → x i ω = 0 := fun i ω hnot => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    dsimp only [w0, w100, w010, w001, w111] at hnot; dsimp [x, prop54Witness]
    by_cases hA : i.val = 0 <;> by_cases hB : i.val = 1 ∨ i.val = 2 <;>
      simp [hA, hB, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2]
  have hS5_sum : ∀ (f : F2Vec d → ℚ), (∀ ω, ω ∉ ({w0, w100, w010, w001, w111} : Finset (F2Vec d)) → f ω = 0) →
      ∑ ω : F2Vec d, f ω = f w0 + f w100 + f w010 + f w001 + f w111 := fun f hf => by
    let S5 : Finset (F2Vec d) := {w0, w100, w010, w001, w111}
    rw [← Finset.sum_subset (Finset.subset_univ S5) fun ω _ hnot => hf ω hnot]; simp only [S5]
    rw [Finset.sum_insert (by simp [hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2.1]),
      Finset.sum_insert (by simp [hdisj.2.2.2.2.1, hdisj.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [hdisj.2.2.2.2.2.2.2.1, hdisj.2.2.2.2.2.2.2.2.1]),
      Finset.sum_pair hdisj.2.2.2.2.2.2.2.2.2]; ring
  have hx_sum : ∀ i, ∑ ω : F2Vec d, x i ω = 1 := fun i => by
    by_cases h0 : i.val = 0
    · have hs : ∑ ω : F2Vec d, x i ω = x i w0 + x i w111 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({w0, w111} : Finset (F2Vec d)))]
        · rw [Finset.sum_pair hdisj.2.2.2.1]
        · intro ω _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          dsimp only [w0, w111, w100, w010, w001] at hnot
          dsimp [x, prop54Witness]; simp [h0, hnot.1, hnot.2]
      rw [hs]; dsimp [x, prop54Witness]; simp [h0, w0, w111, w100, w010, w001, hdisj.2.2.2.1.symm]; norm_num
    · by_cases h12 : i.val = 1 ∨ i.val = 2
      · rw [hS5_sum (x i) (hx_zero i)]
        dsimp [x, prop54Witness]
        simp [h0, h12, w0, w100, w010, w001, w111, hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.1.symm,
          hdisj.2.2.2.1.symm]; norm_num
      · have hs : ∑ ω : F2Vec d, x i ω = x i w0 := by
          rw [Finset.sum_eq_single w0]
          · intro ω _ hne; dsimp [x, prop54Witness]; simp [h0, h12, show ω ≠ 0 from hne]
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [hs]; dsimp [x, prop54Witness]; simp [h0, h12, w0]
  have hxTP : x ∈ fullTP d n := by rw [fullTP_eq_hrep]; exact ⟨hx_nonneg, hx_sum⟩
  have hsingle : ∀ (η : F2Vec d) (i : Fin n) (p : ZMod 2),
      (∑ ω : F2Vec d, if f2Dot η ω = p then x i ω else 0) =
      (if f2Dot η w0 = p then x i w0 else 0) + (if f2Dot η w100 = p then x i w100 else 0) +
      (if f2Dot η w010 = p then x i w010 else 0) + (if f2Dot η w001 = p then x i w001 else 0) +
      (if f2Dot η w111 = p then x i w111 else 0) := fun η i p =>
    hS5_sum (fun ω => if f2Dot η ω = p then x i ω else 0) fun ω hnot => by simp [hx_zero i ω hnot]
  have hxLOS : x ∈ fullLosPolytope d n := by
    refine ⟨hxTP, fun η I _ hI => ?_⟩
    by_cases hbig : ∃ i ∈ I, 3 ≤ i.val
    · rcases hbig with ⟨i0, hi0I, hi03⟩
      have h0 : x i0 w0 = 1 := by
        dsimp [x, prop54Witness]; simp [w0, show i0.val ≠ 0 by omega, show ¬(i0.val = 1 ∨ i0.val = 2) by omega]
      have hnn_ite : ∀ ω, 0 ≤ (if f2Dot η ω = 0 then x i0 ω else 0) := fun ω => by
        split_ifs <;> [exact hx_nonneg _ _; rfl]
      have hterm : 1 ≤ ∑ ω : F2Vec d, if f2Dot η ω = 0 then x i0 ω else 0 := by
        rw [hsingle]; have hd0 : f2Dot η w0 = 0 := by simp [w0, f2Dot]
        simp only [hd0, ↓reduceIte, h0]; linarith [hnn_ite w100, hnn_ite w010, hnn_ite w001, hnn_ite w111]
      unfold losEval; have hsumI : 1 ≤ ∑ i ∈ I, ∑ ω : F2Vec d, if f2Dot η ω = 0 then x i ω else 0 := by
        rw [← Finset.add_sum_erase I _ hi0I]
        have hrest : 0 ≤ ∑ i ∈ I.erase i0, ∑ ω : F2Vec d, if f2Dot η ω = 0 then x i ω else 0 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ => by
            split_ifs <;> [exact hx_nonneg _ _; rfl]
        linarith
      have hrest2 : 0 ≤ ∑ i ∈ Iᶜ, ∑ ω : F2Vec d, if f2Dot η ω = 1 then x i ω else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ => by
          split_ifs <;> [exact hx_nonneg _ _; rfl]
      linarith
    · have hIsub : ∀ i ∈ I, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := fun i hi => by
        have := not_exists.mp hbig i
        have : ¬3 ≤ i.val := fun h => this ⟨hi, h⟩
        omega
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have hi_ne : i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 := ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this,
        by intro h; have := congrArg Fin.val h; simp [i0, i2] at this,
        by intro h; have := congrArg Fin.val h; simp [i1, i2] at this⟩
      have hdots : f2Dot η w0 = 0 ∧ f2Dot η w100 = η ⟨0, by omega⟩ ∧
          f2Dot η w010 = η ⟨1, by omega⟩ ∧ f2Dot η w001 = η ⟨2, by omega⟩ ∧
          f2Dot η w111 = η ⟨0, by omega⟩ + η ⟨1, by omega⟩ + η ⟨2, by omega⟩ := by
        refine ⟨by simp [w0, f2Dot], ?_, ?_, ?_, ?_⟩
        · simp [w100, f2Dot, f2Unit, Pi.single_apply]
        · simp [w010, f2Dot, f2Unit, Pi.single_apply]
        · simp [w001, f2Dot, f2Unit, Pi.single_apply]
        · change f2Dot η (w100 + w010 + w001) = _
          rw [f2Dot_add_right, f2Dot_add_right]
          simp [w100, w010, w001, f2Dot, f2Unit, Pi.single_apply]
      have hx0_pts : x i0 w0 = 1 / 3 ∧ x i0 w100 = 0 ∧ x i0 w010 = 0 ∧ x i0 w001 = 0 ∧
          x i0 w111 = 2 / 3 := by
        dsimp [x, prop54Witness]; refine ⟨by simp [i0, w0], ?_, ?_, ?_, ?_⟩
        · have h1 : w100 ≠ 0 := hdisj.1.symm
          have h2 : w100 ≠ f2Unit ⟨0, by omega⟩ + f2Unit ⟨1, by omega⟩ + f2Unit ⟨2, by omega⟩ :=
            hdisj.2.2.2.2.2.2.1
          simp [i0, h1, h2]
        · have h1 : w010 ≠ 0 := hdisj.2.1.symm
          have h2 : w010 ≠ f2Unit ⟨0, by omega⟩ + f2Unit ⟨1, by omega⟩ + f2Unit ⟨2, by omega⟩ :=
            hdisj.2.2.2.2.2.2.2.2.1
          simp [i0, h1, h2]
        · have h1 : w001 ≠ 0 := hdisj.2.2.1.symm
          have h2 : w001 ≠ f2Unit ⟨0, by omega⟩ + f2Unit ⟨1, by omega⟩ + f2Unit ⟨2, by omega⟩ :=
            hdisj.2.2.2.2.2.2.2.2.2
          simp [i0, h1, h2]
        · have h1 : w111 ≠ 0 := hdisj.2.2.2.1.symm; dsimp only [w111, w100, w010, w001] at h1
          simp [i0, h1, w111, w100, w010, w001]
      have hx0_eval : ∀ p, (∑ ω : F2Vec d, if f2Dot η ω = p then x i0 ω else 0) =
          (if (0 : ZMod 2) = p then (1 / 3 : ℚ) else 0) +
          (if f2Dot η w111 = p then (2 / 3 : ℚ) else 0) := fun p => by
        rw [hsingle, hx0_pts.1, hx0_pts.2.1, hx0_pts.2.2.1, hx0_pts.2.2.2.1, hx0_pts.2.2.2.2, hdots.1]
        simp only [ite_self, add_zero]
      have hx12_eval : ∀ (k : Fin n), k = i1 ∨ k = i2 → ∀ p,
          (∑ ω : F2Vec d, if f2Dot η ω = p then x k ω else 0) =
          (if (0 : ZMod 2) = p then (1 / 3 : ℚ) else 0) + (if f2Dot η w100 = p then (1 / 6 : ℚ) else 0) +
          (if f2Dot η w010 = p then (1 / 6 : ℚ) else 0) + (if f2Dot η w001 = p then (1 / 6 : ℚ) else 0) +
          (if f2Dot η w111 = p then (1 / 6 : ℚ) else 0) := fun k hk p => by
        have hk12 : k.val = 1 ∨ k.val = 2 :=
          hk.elim (fun h => Or.inl (by simp [h, i1])) (fun h => Or.inr (by simp [h, i2]))
        have hk0 : k.val ≠ 0 := by rcases hk12 with h | h <;> omega
        rw [hsingle]; dsimp [x, prop54Witness]
        simp [hk0, hk12, w0, w100, w010, w001, w111, hdots.1, hdisj.1.symm, hdisj.2.1.symm,
          hdisj.2.2.1.symm, hdisj.2.2.2.1.symm]
      have hsub3 : I ⊆ {i0, i1, i2} := fun i hi => by
        rcases hIsub i hi with h | h | h
        · exact Finset.mem_insert_self _ _ |> fun m => by rwa [show i = i0 from Fin.ext h]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) |> fun m => by rwa [show i = i1 from Fin.ext h]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) |>
            fun m => by rwa [show i = i2 from Fin.ext h]
      have hcard_le : I.card ≤ 3 := le_trans (Finset.card_le_card hsub3) (by
        rw [Finset.card_insert_of_notMem (by simp [hi_ne.1, hi_ne.2.1]),
          Finset.card_insert_of_notMem (by simp [hi_ne.2.2]), Finset.card_singleton])
      have hcard13 : I.card = 1 ∨ I.card = 3 := by rcases hI with ⟨t, ht⟩; omega
      have hnonneg_tail : 0 ≤ ∑ i ∈ Iᶜ, ∑ ω : F2Vec d, if f2Dot η ω = 1 then x i ω else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hx_nonneg _ _; rfl]
      rcases hcard13 with hc1 | hc3
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
        have hlt_sub : ∀ (a b : Fin n), a ≠ u → b ≠ u → a ≠ b →
            (∑ ω : F2Vec d, if f2Dot η ω = 1 then x a ω else 0) +
            (∑ ω : F2Vec d, if f2Dot η ω = 1 then x b ω else 0) ≤
            ∑ i ∈ ({u} : Finset (Fin n))ᶜ, ∑ ω : F2Vec d, if f2Dot η ω = 1 then x i ω else 0 :=
            fun a b hau hbu hab => by
          have hs : ({a, b} : Finset (Fin n)) ⊆ ({u} : Finset (Fin n))ᶜ := fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rcases hj with rfl | rfl <;> simp [hau, hbu]
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun i => ∑ ω : F2Vec d, if f2Dot η ω = 1 then x i ω else 0) hs
            fun j _ _ => Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hx_nonneg _ _; exact le_rfl]
          rwa [Finset.sum_pair hab] at hle
        rw [hdots.2.2.2.2] at hx0_eval; rw [hdots.2.1, hdots.2.2.1, hdots.2.2.2.1, hdots.2.2.2.2] at hx12_eval
        rcases hIsub u (Finset.mem_singleton_self u) with hu0 | hu1 | hu2
        · have hu_eq : u = i0 := Fin.ext hu0; subst hu_eq
          have htail := hlt_sub i1 i2 hi_ne.1.symm hi_ne.2.1.symm hi_ne.2.2
          unfold losEval; rw [Finset.sum_singleton, hx0_eval 0]
          rw [hx12_eval i1 (Or.inl rfl) 1, hx12_eval i2 (Or.inr rfl) 1] at htail
          exact prop54_zmod2_i0 (η ⟨0, by omega⟩) (η ⟨1, by omega⟩) (η ⟨2, by omega⟩) _ htail
        · have hu_eq : u = i1 := Fin.ext hu1; subst hu_eq
          have htail := hlt_sub i0 i2 hi_ne.1 hi_ne.2.2.symm hi_ne.2.1
          unfold losEval; rw [Finset.sum_singleton, hx12_eval i1 (Or.inl rfl) 0]
          rw [hx0_eval 1, hx12_eval i2 (Or.inr rfl) 1] at htail
          exact prop54_zmod2_i12 (η ⟨0, by omega⟩) (η ⟨1, by omega⟩) (η ⟨2, by omega⟩) _ htail
        · have hu_eq : u = i2 := Fin.ext hu2; subst hu_eq
          have htail := hlt_sub i0 i1 hi_ne.2.1 hi_ne.2.2 hi_ne.1
          unfold losEval; rw [Finset.sum_singleton, hx12_eval i2 (Or.inr rfl) 0]
          rw [hx0_eval 1, hx12_eval i1 (Or.inl rfl) 1] at htail
          exact prop54_zmod2_i12 (η ⟨0, by omega⟩) (η ⟨1, by omega⟩) (η ⟨2, by omega⟩) _ htail
      · have hIeq : I = {i0, i1, i2} := Finset.eq_of_subset_of_card_le hsub3 (by
          rw [Finset.card_insert_of_notMem (by simp [hi_ne.1, hi_ne.2.1]),
            Finset.card_insert_of_notMem (by simp [hi_ne.2.2]), Finset.card_singleton, hc3])
        unfold losEval; rw [hIeq]; rw [hIeq] at hnonneg_tail
        rw [Finset.sum_insert (by simp [hi_ne.1, hi_ne.2.1]), Finset.sum_pair hi_ne.2.2]
        have hnnq : ∀ (t : ℚ) (p : Prop) [Decidable p], 0 ≤ t → 0 ≤ (if p then t else 0) :=
          fun t p _ ht => by split_ifs <;> linarith
        have h0_ge : (1 / 3 : ℚ) ≤ ∑ ω : F2Vec d, if f2Dot η ω = 0 then x i0 ω else 0 := by
          rw [hx0_eval 0]; simp only [↓reduceIte]; linarith [hnnq (2 / 3) (f2Dot η w111 = 0) (by norm_num)]
        have h1_ge : (1 / 3 : ℚ) ≤ ∑ ω : F2Vec d, if f2Dot η ω = 0 then x i1 ω else 0 := by
          rw [hx12_eval i1 (Or.inl rfl) 0]; simp only [↓reduceIte]
          linarith [hnnq (1 / 6) (f2Dot η w100 = 0) (by norm_num), hnnq (1 / 6) (f2Dot η w010 = 0) (by norm_num),
            hnnq (1 / 6) (f2Dot η w001 = 0) (by norm_num), hnnq (1 / 6) (f2Dot η w111 = 0) (by norm_num)]
        have h2_ge : (1 / 3 : ℚ) ≤ ∑ ω : F2Vec d, if f2Dot η ω = 0 then x i2 ω else 0 := by
          rw [hx12_eval i2 (Or.inr rfl) 0]; simp only [↓reduceIte]
          linarith [hnnq (1 / 6) (f2Dot η w100 = 0) (by norm_num), hnnq (1 / 6) (f2Dot η w010 = 0) (by norm_num),
            hnnq (1 / 6) (f2Dot η w001 = 0) (by norm_num), hnnq (1 / 6) (f2Dot η w111 = 0) (by norm_num)]
        linarith
  exact hxLOS

/-- The Proposition 5.4 witness does not belong to `fullCTP d n`. -/
private theorem prop54Witness_not_mem_fullCTP {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    prop54Witness d n hd hn ∉ fullCTP d n := by
  classical
  let w0 : F2Vec d := 0
  let w100 : F2Vec d := f2Unit ⟨0, by omega⟩; let w010 : F2Vec d := f2Unit ⟨1, by omega⟩
  let w001 : F2Vec d := f2Unit ⟨2, by omega⟩; let w111 : F2Vec d := w100 + w010 + w001
  have hdisj := prop54_disj hd w0 w100 w010 w001 w111 rfl rfl rfl rfl rfl
  let x := prop54Witness d n hd hn
  let sep : FullVec d n → ℚ := fun y => y ⟨0, by omega⟩ w111 +
    (y ⟨1, by omega⟩ w0 + y ⟨1, by omega⟩ w100 + y ⟨1, by omega⟩ w010 + y ⟨1, by omega⟩ w001) +
    (y ⟨2, by omega⟩ w0 + y ⟨2, by omega⟩ w100 + y ⟨2, by omega⟩ w010 + y ⟨2, by omega⟩ w001) +
    ∑ i : Fin n, if 3 ≤ i.val then y i w0 else 0
  have hsep_lin : ∀ a b : ℚ, ∀ y z : FullVec d n, sep (a • y + b • z) = a * sep y + b * sep z := by
    intro a b y z
    have hs : ∑ i : Fin n, (if 3 ≤ i.val then a * y i w0 + b * z i w0 else 0) =
        a * (∑ i : Fin n, if 3 ≤ i.val then y i w0 else 0) +
        b * (∑ i : Fin n, if 3 ≤ i.val then z i w0 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    simp only [sep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hs]; ring
  have hcnt3 : (Finset.univ.filter fun i : Fin n => 3 ≤ i.val).card = n - 3 := by
    have heq : (Finset.univ.filter fun i : Fin n => 3 ≤ i.val) =
        (Finset.univ : Finset (Fin (n - 3))).image fun k => ⟨k.val + 3, by omega⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.val - 3, by omega⟩, Fin.ext (by simp; omega)⟩, fun ⟨k, hk⟩ => by rw [← hk]; simp⟩
    rw [heq, Finset.card_image_of_injective _ fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; simp at this; omega), Finset.card_fin]
  have hsum_tail_one : (∑ i : Fin n, if 3 ≤ i.val then (1 : ℚ) else 0) = (n : ℚ) - 3 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcnt3, Nat.cast_sub hn]; norm_num
  have hval : ∀ y ∈ fullCTP d n, sep y ≤ (n : ℚ) - 1 := by
    let H : Set (FullVec d n) := {y | sep y ≤ (n : ℚ) - 1}
    have hConv : Convex ℚ H := fun y hy z hz a b _ _ _ => by
      change sep (a • y + b • z) ≤ (n : ℚ) - 1
      rw [hsep_lin]; nlinarith [show sep y ≤ (n : ℚ) - 1 from hy, show sep z ≤ (n : ℚ) - 1 from hz]
    refine convexHull_min ?_ hConv
    rintro _ ⟨ξ, hξC, rfl⟩; change sep (fullIncidenceVec ξ) ≤ (n : ℚ) - 1; by_contra hgt; push Not at hgt
    have h12_le : ∀ k : Fin n, fullIncidenceVec ξ k w0 + fullIncidenceVec ξ k w100 +
        fullIncidenceVec ξ k w010 + fullIncidenceVec ξ k w001 ≤ 1 := fun k => by
      unfold fullIncidenceVec
      by_cases hA : ξ k = w0
      · simp [hA, hdisj.1, hdisj.2.1, hdisj.2.2.1]
      · by_cases hB : ξ k = w100
        · simp [hB, hdisj.1.symm, hdisj.2.2.2.2.1, hdisj.2.2.2.2.2.1]
        · by_cases hC : ξ k = w010
          · simp [hC, hdisj.2.1.symm, hdisj.2.2.2.2.1.symm, hdisj.2.2.2.2.2.2.2.1]
          · simp [hA, hB, hC]; split_ifs <;> norm_num
    have htail_le : (∑ i : Fin n, if 3 ≤ i.val then fullIncidenceVec ξ i w0 else 0) ≤ (n : ℚ) - 3 := by
      have hc : (∑ i : Fin n, if 3 ≤ i.val then fullIncidenceVec ξ i w0 else 0) ≤
          ∑ i : Fin n, if 3 ≤ i.val then (1 : ℚ) else 0 := Finset.sum_le_sum fun _ _ => by
        split_ifs <;> [unfold fullIncidenceVec; rfl]; split_ifs <;> norm_num
      linarith [hsum_tail_one]
    have hsum_bd : sep (fullIncidenceVec ξ) ≤ (n : ℚ) := by
      have h01 : fullIncidenceVec ξ ⟨0, by omega⟩ w111 ≤ 1 := by unfold fullIncidenceVec; split_ifs <;> norm_num
      have h11 := h12_le ⟨1, by omega⟩; have h21 := h12_le ⟨2, by omega⟩; dsimp [sep]; linarith [htail_le]
    have heq_n : sep (fullIncidenceVec ξ) = (n : ℚ) := by
      have hv0 : fullIncidenceVec ξ ⟨0, by omega⟩ w111 = 0 ∨ fullIncidenceVec ξ ⟨0, by omega⟩ w111 = 1 := by
        unfold fullIncidenceVec; split_ifs <;> simp
      have hs0 : fullIncidenceVec ξ ⟨0, by omega⟩ w111 = 1 := by
        by_contra hne0; have h00 := hv0.resolve_right hne0; dsimp [sep] at hgt
        have := h12_le ⟨1, by omega⟩; have := h12_le ⟨2, by omega⟩; linarith [htail_le]
      have hsep_int : ∃ z : ℤ, sep (fullIncidenceVec ξ) = (z : ℚ) := by
        dsimp [sep, fullIncidenceVec]
        obtain ⟨zs, hzs⟩ : ∃ zs : ℤ,
            (∑ i : Fin n, if 3 ≤ i.val then (if ξ i = w0 then (1 : ℚ) else 0) else 0) = (zs : ℚ) :=
          ⟨∑ i : Fin n, if 3 ≤ i.val then (if ξ i = w0 then (1 : ℤ) else 0) else 0, by
            push_cast; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp⟩
        rw [hzs]; refine ⟨(if ξ ⟨0, by omega⟩ = w111 then 1 else 0) +
          ((if ξ ⟨1, by omega⟩ = w0 then 1 else 0) + (if ξ ⟨1, by omega⟩ = w100 then 1 else 0) +
           (if ξ ⟨1, by omega⟩ = w010 then 1 else 0) + (if ξ ⟨1, by omega⟩ = w001 then 1 else 0)) +
          ((if ξ ⟨2, by omega⟩ = w0 then 1 else 0) + (if ξ ⟨2, by omega⟩ = w100 then 1 else 0) +
           (if ξ ⟨2, by omega⟩ = w010 then 1 else 0) + (if ξ ⟨2, by omega⟩ = w001 then 1 else 0)) + zs,
          by push_cast; ring⟩
      rcases hsep_int with ⟨z, hz⟩
      have hzgt : (n : ℤ) - 1 < z := by exact_mod_cast (hz ▸ hgt)
      have hzle : z ≤ (n : ℤ) := by exact_mod_cast (hz ▸ hsum_bd)
      rw [hz]; exact_mod_cast (by omega : z = n)
    have h0_eq : ξ ⟨0, by omega⟩ = w111 := by
      by_contra h0ne; have : fullIncidenceVec ξ ⟨0, by omega⟩ w111 = 0 := by simp [fullIncidenceVec, h0ne]
      dsimp [sep] at heq_n; have := h12_le ⟨1, by omega⟩; have := h12_le ⟨2, by omega⟩; linarith [htail_le]
    have h12_eq : ∀ k : Fin n, k.val = 1 ∨ k.val = 2 →
        ξ k = w0 ∨ ξ k = w100 ∨ ξ k = w010 ∨ ξ k = w001 := fun k hk => by
      by_contra hnot; simp only [not_or] at hnot
      have hsum0 : fullIncidenceVec ξ k w0 + fullIncidenceVec ξ k w100 +
          fullIncidenceVec ξ k w010 + fullIncidenceVec ξ k w001 = 0 := by
        simp [fullIncidenceVec, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
      dsimp [sep] at heq_n
      have h0le : fullIncidenceVec ξ ⟨0, by omega⟩ w111 ≤ 1 := by
        by_cases h0w : ξ ⟨0, by omega⟩ = w111 <;> simp [fullIncidenceVec, h0w]
      rcases hk with hk1 | hk2
      · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk_eq] at hsum0; have := h12_le ⟨2, by omega⟩; linarith [htail_le]
      · have hk_eq : k = ⟨2, by omega⟩ := Fin.ext hk2
        rw [hk_eq] at hsum0; have := h12_le ⟨1, by omega⟩; linarith [htail_le]
    have h3_eq : ∀ i : Fin n, 3 ≤ i.val → ξ i = 0 := fun i hi3 => by
      by_contra hine; have : fullIncidenceVec ξ i w0 = 0 := by simp [fullIncidenceVec, w0, hine]
      dsimp [sep] at heq_n
      have h0le : fullIncidenceVec ξ ⟨0, by omega⟩ w111 ≤ 1 := by
        by_cases h0w : ξ ⟨0, by omega⟩ = w111 <;> simp [fullIncidenceVec, h0w]
      have h1le := h12_le ⟨1, by omega⟩; have h2le := h12_le ⟨2, by omega⟩
      have ht_lt : (∑ j : Fin n, if 3 ≤ j.val then fullIncidenceVec ξ j w0 else 0) ≤ (n : ℚ) - 4 := by
        have hzi : (if 3 ≤ i.val then fullIncidenceVec ξ i w0 else 0) = 0 := by simp [hi3, this]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hzi, zero_add]
        have hsub : (∑ j ∈ Finset.univ.erase i, if 3 ≤ j.val then fullIncidenceVec ξ j w0 else 0) ≤
            ∑ j ∈ Finset.univ.erase i, if 3 ≤ j.val then (1 : ℚ) else 0 := Finset.sum_le_sum fun _ _ => by
          split_ifs <;> [unfold fullIncidenceVec; rfl]; split_ifs <;> norm_num
        have h1i : (if 3 ≤ i.val then (1 : ℚ) else 0) = 1 := by simp [hi3]
        have hadd := Finset.add_sum_erase Finset.univ
          (fun j : Fin n => if 3 ≤ j.val then (1 : ℚ) else 0) (Finset.mem_univ i)
        linarith [hsum_tail_one]
      linarith
    have hc0_sum : ξ ⟨0, by omega⟩ + ξ ⟨1, by omega⟩ + ξ ⟨2, by omega⟩ = 0 := by
      have hcyc : ∑ i : Fin n, ξ i = 0 := hξC
      have htail0 : ∑ i : Fin n, (if 3 ≤ i.val then ξ i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by split_ifs with h <;> [exact h3_eq i h; rfl]
      have hsplit : (∑ i : Fin n, ξ i) = ξ ⟨0, by omega⟩ + ξ ⟨1, by omega⟩ + ξ ⟨2, by omega⟩ +
          ∑ i : Fin n, (if 3 ≤ i.val then ξ i else 0) := by
        let s3 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
        rw [← Finset.sum_add_sum_compl s3]; congr 1
        · rw [Finset.sum_insert (by simp [Fin.ext_iff]),
            Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h), add_assoc]
        · rw [← Finset.univ_inter s3ᶜ, ← Finset.sum_ite_mem]; refine Finset.sum_congr rfl fun i _ => ?_
          have hmem : i ∈ s3ᶜ ↔ 3 ≤ i.val := by
            simp only [Finset.mem_compl, s3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]; omega
          by_cases hm : 3 ≤ i.val
          · simp [hmem.mpr hm, hm]
          · simp [mt hmem.mp hm, hm]
      rw [hsplit, htail0, add_zero] at hcyc; exact hcyc
    have h0w0 : w0 ⟨0, by omega⟩ = 0 := rfl; have h1w0 : w0 ⟨1, by omega⟩ = 0 := rfl
    have h2w0 : w0 ⟨2, by omega⟩ = 0 := rfl
    have h0100 : w100 ⟨0, by omega⟩ = 1 := by simp [w100, f2Unit]
    have h1100 : w100 ⟨1, by omega⟩ = 0 := by simp [w100, f2Unit]
    have h2100 : w100 ⟨2, by omega⟩ = 0 := by simp [w100, f2Unit]
    have h0010 : w010 ⟨0, by omega⟩ = 0 := by simp [w010, f2Unit]
    have h1010 : w010 ⟨1, by omega⟩ = 1 := by simp [w010, f2Unit]
    have h2010 : w010 ⟨2, by omega⟩ = 0 := by simp [w010, f2Unit]
    have h0001 : w001 ⟨0, by omega⟩ = 0 := by simp [w001, f2Unit]
    have h1001 : w001 ⟨1, by omega⟩ = 0 := by simp [w001, f2Unit]
    have h2001 : w001 ⟨2, by omega⟩ = 1 := by simp [w001, f2Unit]
    have h0111 : w111 ⟨0, by omega⟩ = 1 := by simp [w111, h0100, h0010, h0001]
    have h1111 : w111 ⟨1, by omega⟩ = 1 := by simp [w111, h1100, h1010, h1001]
    have h2111 : w111 ⟨2, by omega⟩ = 1 := by simp [w111, h2100, h2010, h2001]
    have hcoord_sum : ∀ ω : F2Vec d, ω = w0 ∨ ω = w100 ∨ ω = w010 ∨ ω = w001 →
        (if ω ⟨0, by omega⟩ = 0 then (0 : ℕ) else 1) + (if ω ⟨1, by omega⟩ = 0 then (0 : ℕ) else 1) +
        (if ω ⟨2, by omega⟩ = 0 then (0 : ℕ) else 1) ≤ 1 := fun ω hω => by
      rcases hω with rfl | rfl | rfl | rfl <;>
        simp [h0w0, h1w0, h2w0, h0100, h1100, h2100, h0010, h1010, h2010, h0001, h1001, h2001]
    have hsub1 := hcoord_sum _ (h12_eq ⟨1, by omega⟩ (Or.inl rfl))
    have hsub2 := hcoord_sum _ (h12_eq ⟨2, by omega⟩ (Or.inr rfl))
    have hzero_pair :
        (ξ ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 ∧ ξ ⟨2, by omega⟩ ⟨0, by omega⟩ = 0) ∨
        (ξ ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 ∧ ξ ⟨2, by omega⟩ ⟨1, by omega⟩ = 0) ∨
        (ξ ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 ∧ ξ ⟨2, by omega⟩ ⟨2, by omega⟩ = 0) := by
      by_contra hnone; simp only [not_or, not_and] at hnone
      have hsum_k : ∀ k : Fin d, (ξ ⟨1, by omega⟩ k ≠ 0 ∨ ξ ⟨2, by omega⟩ k ≠ 0) →
          1 ≤ (if ξ ⟨1, by omega⟩ k = 0 then (0 : ℕ) else 1) +
              (if ξ ⟨2, by omega⟩ k = 0 then (0 : ℕ) else 1) := fun k hk => by
        by_cases h1 : ξ ⟨1, by omega⟩ k = 0
        · simp [h1, hk.resolve_left (not_not.mpr h1)]
        · simp [h1]
      have b0 := hsum_k ⟨0, by omega⟩ (or_iff_not_imp_left.mpr fun h => hnone.1 (not_not.mp h))
      have b1 := hsum_k ⟨1, by omega⟩ (or_iff_not_imp_left.mpr fun h => hnone.2.1 (not_not.mp h))
      have b2 := hsum_k ⟨2, by omega⟩ (or_iff_not_imp_left.mpr fun h => hnone.2.2 (not_not.mp h)); omega
    rcases hzero_pair with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · have ck := congrFun hc0_sum ⟨0, by omega⟩
      simp only [Pi.add_apply, Pi.zero_apply, h0_eq, h0111, hk1, hk2, add_zero] at ck; exact absurd ck (by decide)
    · have ck := congrFun hc0_sum ⟨1, by omega⟩
      simp only [Pi.add_apply, Pi.zero_apply, h0_eq, h1111, hk1, hk2, add_zero] at ck; exact absurd ck (by decide)
    · have ck := congrFun hc0_sum ⟨2, by omega⟩
      simp only [Pi.add_apply, Pi.zero_apply, h0_eq, h2111, hk1, hk2, add_zero] at ck; exact absurd ck (by decide)
  have hx_sep : sep x = (n : ℚ) - 2 / 3 := by
    have hcnt : (∑ i : Fin n, if 3 ≤ i.val then x i w0 else 0) = (n : ℚ) - 3 := by
      have ht : ∀ i : Fin n, (if 3 ≤ i.val then x i w0 else 0) = if 3 ≤ i.val then (1 : ℚ) else 0 := fun i => by
        split_ifs with h
        · dsimp [x, prop54Witness]; simp [w0, show i.val ≠ 0 by omega, show ¬(i.val = 1 ∨ i.val = 2) by omega]
        · rfl
      simp_rw [ht]; exact hsum_tail_one
    have hx0_w111 : x ⟨0, by omega⟩ w111 = 2 / 3 := by
      dsimp [x, prop54Witness]; have h1 : w111 ≠ 0 := hdisj.2.2.2.1.symm
      dsimp only [w111, w100, w010, w001] at h1; simp [h1, w111, w100, w010, w001]
    have h100_ne : w100 ≠ 0 := hdisj.1.symm; dsimp only [w100] at h100_ne
    have h010_ne : w010 ≠ 0 := hdisj.2.1.symm; dsimp only [w010] at h010_ne
    have h001_ne : w001 ≠ 0 := hdisj.2.2.1.symm; dsimp only [w001] at h001_ne
    have hx12_pts : ∀ k : Fin n, k.val = 1 ∨ k.val = 2 →
        x k w0 = 1 / 3 ∧ x k w100 = 1 / 6 ∧ x k w010 = 1 / 6 ∧ x k w001 = 1 / 6 := fun k hk => by
      have hne0 : k.val ≠ 0 := by omega
      dsimp [x, prop54Witness]; refine ⟨by simp [hne0, hk, w0], by simp [hne0, hk, h100_ne, w100],
        by simp [hne0, hk, h010_ne, w010], by simp [hne0, hk, h001_ne, w001]⟩
    obtain ⟨p10, p11, p12, p13⟩ := hx12_pts ⟨1, by omega⟩ (Or.inl rfl)
    obtain ⟨p20, p21, p22, p23⟩ := hx12_pts ⟨2, by omega⟩ (Or.inr rfl)
    dsimp [sep]; rw [hcnt, hx0_w111, p10, p11, p12, p13, p20, p21, p22, p23]; ring
  intro hmem; have := hval x hmem; linarith

/-- **Proposition 5.4 (`prop_5_4_rank_three_strict_subset`):** For all `d ≥ 3` and `n ≥ 3`,
`fullCTP d n` is strictly contained in `fullLosPolytope d n` (witnessed explicitly in `ℚ`), and
hence `CTP (fullBlockConfig d n) ≠ losPolytope (fullBlockConfig d n)`. -/
theorem prop_5_4_rank_three_strict_subset {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    fullCTP d n ⊂ fullLosPolytope d n ∧ CTP (fullBlockConfig d n) ≠ losPolytope (fullBlockConfig d n) := by
  let x := prop54Witness d n hd hn
  have hxLOS := prop54Witness_mem_fullLos hd hn; have hx_not_ctp := prop54Witness_not_mem_fullCTP hd hn
  refine ⟨⟨fullCTP_subset_fullLosPolytope d n, fun h => hx_not_ctp (h hxLOS)⟩, fun heq => hx_not_ctp ?_⟩
  have hxF : (fullVecEquiv d n).symm x ∈ losPolytope (fullBlockConfig d n) := by
    refine ⟨(fullVecEquiv d n).injective.mem_set_image.mp (by
      rw [fullVecEquiv_image_tp, (fullVecEquiv d n).apply_symm_apply]; exact hxLOS.1), fun η I hη hI => ?_⟩
    have hev : losEvalB (fullBlockConfig d n) η I ((fullVecEquiv d n).symm x) = losEval η I x := by
      rw [losEvalB_eq_losEval_embedL]; congr 1; ext i ω
      change bEval (fullBlockConfig d n) ((fullVecEquiv d n).symm x) i ω = x i ω
      simp [bEval, fullBlockConfig]; rfl
    rw [hev]; exact hxLOS.2 η I hη hI
  rw [← heq] at hxF
  have hpush : fullVecEquiv d n ((fullVecEquiv d n).symm x) ∈ fullCTP d n :=
    fullVecEquiv_image_ctp d n ▸ Set.mem_image_of_mem _ hxF
  rwa [(fullVecEquiv d n).apply_symm_apply] at hpush

/-! ## Section 3: Polyhedral Combinators & Layered Flow Extended Formulation (`FLX(B)`, Theorem 6.1) -/

/-- Any rational polyhedron pulled back along a `ℚ`-linear map `L : (Fin m → ℚ) →ₗ (Fin n → ℚ)`
remains a rational polyhedron. -/
theorem isRationalPolyhedron_preimage_linear {m n : ℕ} (L : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    {Q : Set (Fin n → ℚ)} (hQ : IsRationalPolyhedron Q) : IsRationalPolyhedron (L ⁻¹' Q) := by
  rcases hQ with ⟨r, A, b, rfl⟩; let M : Matrix (Fin n) (Fin m) ℚ := fun i j => L (Pi.single j 1) i
  have hL : ∀ x : Fin m → ℚ, L x = M *ᵥ x := fun x => by
    have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ℚ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    ext i; calc L x i = L (∑ j : Fin m, x j • Pi.single j (1 : ℚ)) i := by conv_lhs => rw [hx]
      _ = ∑ j : Fin m, x j * L (Pi.single j 1) i := by rw [map_sum]; simp [Finset.sum_apply, map_smul, smul_eq_mul]
      _ = (M *ᵥ x) i := by simp [M, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨r, A * M, b, ?_⟩; ext x; simp [hL, Matrix.mulVec_mulVec]

/-- Finite intersections of rational polyhedra are rational polyhedra. -/
theorem isRationalPolyhedron_fin_inter {m : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Set (Fin m → ℚ)) (hP : ∀ i, IsRationalPolyhedron (P i)) : IsRationalPolyhedron (⋂ i, P i) := by
  choose rows A b hEq using hP; let R := Σ i : ι, Fin (rows i); let eR := Fintype.equivFin R
  let A' : Matrix (Fin (Fintype.card R)) (Fin m) ℚ := fun r c => A (eR.symm r).1 (eR.symm r).2 c
  let b' : Fin (Fintype.card R) → ℚ := fun r => b (eR.symm r).1 (eR.symm r).2
  refine ⟨Fintype.card R, A', b', ?_⟩; ext x; simp only [Set.mem_iInter]
  change (∀ i, x ∈ P i) ↔ ∀ r, (A' *ᵥ x) r ≤ b' r
  refine ⟨fun hx r => by have hi := hx (eR.symm r).1; rw [hEq _] at hi; exact hi (eR.symm r).2, fun hx i => by
    rw [hEq i]; intro j; have hrow := hx (eR ⟨i, j⟩); have hp : eR.symm (eR ⟨i, j⟩) = ⟨i, j⟩ := eR.symm_apply_apply _
    change (∑ c, A (eR.symm (eR ⟨i, j⟩)).1 (eR.symm (eR ⟨i, j⟩)).2 c * x c) ≤
      b (eR.symm (eR ⟨i, j⟩)).1 (eR.symm (eR ⟨i, j⟩)).2 at hrow; rw [hp] at hrow; exact hrow⟩

/-- Any set on `Fin m → ℚ` defined by linear equations `C j ⬝ᵥ x = b j` and linear
inequalities `D k ⬝ᵥ x ≤ e k` is an `IsRationalPolyhedron`. -/
private theorem isRationalPolyhedron_of_eq_and_le {m : ℕ} {J K : Type*} [Fintype J] [Fintype K]
    (C : J → Fin m → ℚ) (b : J → ℚ) (D : K → Fin m → ℚ) (e : K → ℚ) :
    IsRationalPolyhedron {x : Fin m → ℚ | (∀ k, ∑ c, D k c * x c ≤ e k) ∧ ∀ j, ∑ c, C j c * x c = b j} := by
  let I := K ⊕ J ⊕ J; let eI := Fintype.equivFin I
  let A : Matrix (Fin (Fintype.card I)) (Fin m) ℚ := fun r c =>
    match eI.symm r with | Sum.inl k => D k c | Sum.inr (Sum.inl j) => C j c | Sum.inr (Sum.inr j) => -C j c
  let rhs : Fin (Fintype.card I) → ℚ := fun r =>
    match eI.symm r with | Sum.inl k => e k | Sum.inr (Sum.inl j) => b j | Sum.inr (Sum.inr j) => -b j
  refine ⟨Fintype.card I, A, rhs, ?_⟩; ext x
  change ((∀ k, ∑ c, D k c * x c ≤ e k) ∧ ∀ j, ∑ c, C j c * x c = b j) ↔ ∀ r, (A *ᵥ x) r ≤ rhs r
  refine ⟨fun ⟨hle, heq⟩ r => ?_, fun hx => ⟨fun k => ?_, fun j => ?_⟩⟩
  · change (∑ c, A r c * x c) ≤ rhs r; cases h : eI.symm r with
    | inl k => simp only [A, rhs, h]; exact hle k
    | inr p => cases p with
      | inl j => simp only [A, rhs, h]; exact (heq j).le
      | inr j => have hs : (∑ c, A r c * x c) = -(∑ c, C j c * x c) := by
                   rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ => by simp [A, h]
                 rw [hs, heq j]; simp [rhs, h]
  · simpa [A, rhs, Matrix.mulVec, dotProduct] using hx (eI (Sum.inl k))
  · have h1 := hx (eI (Sum.inr (Sum.inl j))); have h2 := hx (eI (Sum.inr (Sum.inr j)))
    have hs1 : (A *ᵥ x) (eI (Sum.inr (Sum.inl j))) = ∑ c, C j c * x c := by simp [A, Matrix.mulVec, dotProduct]
    have hs2 : (A *ᵥ x) (eI (Sum.inr (Sum.inr j))) = -(∑ c, C j c * x c) := by
      simp only [Matrix.mulVec, dotProduct, A, Equiv.symm_apply_apply]; rw [← Finset.sum_neg_distrib]; simp
    have hr1 : rhs (eI (Sum.inr (Sum.inl j))) = b j := by simp [rhs]
    have hr2 : rhs (eI (Sum.inr (Sum.inr j))) = -b j := by simp [rhs]
    rw [hs1, hr1] at h1; rw [hs2, hr2] at h2; linarith

/-- Any set on `Fin m → ℚ` defined by `x ≥ 0` and finitely many linear equations is an
`IsRationalPolyhedron`. -/
theorem isRationalPolyhedron_of_nonneg_and_eq {m : ℕ} {J : Type*} [Fintype J]
    (C : J → Fin m → ℚ) (b : J → ℚ) :
    IsRationalPolyhedron {x : Fin m → ℚ | (∀ c, 0 ≤ x c) ∧ ∀ j, ∑ c, C j c * x c = b j} := by
  have heq : {x : Fin m → ℚ | (∀ c, 0 ≤ x c) ∧ ∀ j, ∑ c, C j c * x c = b j} =
      {x : Fin m → ℚ | (∀ k : Fin m, ∑ c, (if c = k then (-1 : ℚ) else 0) * x c ≤ 0) ∧
        ∀ j, ∑ c, C j c * x c = b j} := by
    ext x; refine and_congr ?_ Iff.rfl
    refine forall_congr' fun k => ?_
    have hs : (∑ c, (if c = k then (-1 : ℚ) else 0) * x c) = -x k := by
      rw [Finset.sum_eq_single k] <;> simp +contextual
    rw [hs]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [heq]; exact isRationalPolyhedron_of_eq_and_le C b _ _

/-- An arc in the layered acyclic network `D(B)` of Section 6: moves from state `σ ∈ span(B)` at
layer `i` to `σ + ω` at layer `i + 1` using block element `ω ∈ B_i`, anchored at `0` at layers
`0` and `n`. -/
structure FLXArc {d n : ℕ} (B : BlockConfig d n) where
  -- Block index `i : Fin n` from layer `i` to layer `i + 1`.
  i : Fin n
  -- State `σ` in `B.ambientSpan` at layer `i`.
  σ : B.ambientSpan
  -- Chosen element `ω ∈ B.blocks i` along the arc.
  ω : F2Vec d
  -- Membership proof `ω ∈ B.blocks i`.
  hω : ω ∈ B.blocks i
  -- Source boundary condition: `σ = 0` at layer `0`.
  h0 : i.val = 0 → σ = 0
  -- Sink boundary condition: `σ + ω = 0` at terminal layer `n`.
  hn : i.val + 1 = n → σ.1 + ω = 0

/-- Extensionality for `FLXArc B`: arcs agree iff `i`, `σ`, and `ω` agree. -/
@[ext]
theorem FLXArc.ext {d n : ℕ} {B : BlockConfig d n} {a b : FLXArc B}
    (hi : a.i = b.i) (hσ : a.σ = b.σ) (hω : a.ω = b.ω) : a = b := by
  cases a; cases b; cases hi; cases hσ; cases hω; rfl

noncomputable instance {d n : ℕ} (B : BlockConfig d n) : Fintype B.ambientSpan :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Equivalence between `FLXArc B` and the constrained sigma subtype of `(i, σ, ω)` triples. -/
noncomputable def FLXArc.equivSubtype {d n : ℕ} (B : BlockConfig d n) :
    FLXArc B ≃ { x : Σ i : Fin n, B.ambientSpan × B.blocks i //
      (x.1.val = 0 → x.2.1 = 0) ∧ (x.1.val + 1 = n → x.2.1.1 + x.2.2.1 = 0) } where
  toFun a := ⟨⟨a.i, ⟨a.σ, ⟨a.ω, a.hω⟩⟩⟩, a.h0, a.hn⟩
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2.1, x.2.2⟩
  left_inv a := by cases a; rfl
  right_inv x := by rcases x with ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, _, _⟩; rfl

noncomputable instance {d n : ℕ} (B : BlockConfig d n) : DecidableEq (FLXArc B) := Classical.decEq _
noncomputable instance {d n : ℕ} (B : BlockConfig d n) : Fintype (FLXArc B) :=
  Fintype.ofEquiv _ (FLXArc.equivSubtype B).symm

/-- Cardinality of `B.ambientSpan` equals `2 ^ B.rank`. -/
theorem card_ambientSpan {d n : ℕ} (B : BlockConfig d n) : Fintype.card B.ambientSpan = 2 ^ B.rank :=
  (Fintype.card_congr (Module.finBasis (ZMod 2) B.ambientSpan).equivFun.toEquiv).trans (f2Vec_card B.rank)

/-- **Arc-count bound (Theorem 6.1):** `D(B)` has at most `2 ^ B.rank * B.size` arcs. -/
theorem card_flxArc_le {d n : ℕ} (B : BlockConfig d n) : Fintype.card (FLXArc B) ≤ 2 ^ B.rank * B.size := by
  have hle : Fintype.card (FLXArc B) ≤ Fintype.card (Σ i : Fin n, B.ambientSpan × B.blocks i) :=
    (Fintype.card_congr (FLXArc.equivSubtype B)).trans_le (Fintype.card_subtype_le _)
  have hcard : Fintype.card (Σ i : Fin n, B.ambientSpan × B.blocks i) = 2 ^ B.rank * B.size := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, card_ambientSpan, ← Finset.mul_sum]; rfl
  exact hle.trans hcard.le

/-- Ambient rational vector space of flows on `FLXArc B`. -/
abbrev FLXVec {d n : ℕ} (B : BlockConfig d n) : Type := FLXArc B → ℚ

/-- **Flow extended formulation polytope `FLX(B)` (`1 ≤ n`):** nonnegative unit flows from `(0, 0)`
to `(n, 0)` satisfying flow conservation at every intermediate vertex `(j, τ)`. -/
noncomputable def flxPolytope {d n : ℕ} (B : BlockConfig d n) : Set (FLXVec B) :=
  {f | (∀ a : FLXArc B, 0 ≤ f a) ∧ (∑ a : FLXArc B, if a.i.val = 0 then f a else 0) = 1 ∧
    ∀ (j : Fin n), 0 < j.val → ∀ τ : B.ambientSpan,
      (∑ a : FLXArc B, if a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1 then f a else 0) =
      (∑ a : FLXArc B, if a.i = j ∧ a.σ = τ then f a else 0)}

/-- Projection `π : ℝ^{A(B)} → ℝ^B` summing flow along arcs using each `(i, ω)`. -/
noncomputable def flxProj {d n : ℕ} (B : BlockConfig d n) : FLXVec B →ₗ[ℚ] BVec B where
  toFun f c := ∑ a : FLXArc B, if a.i = c.1 ∧ a.ω = c.2.1 then f a else 0
  map_add' _ _ := by
    ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  map_smul' _ _ := by
    ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

/-- Partial prefix sum `∑_{t < k} ξ_t` inside `B.ambientSpan` for a cyclic transversal `ξ`. -/
def ctPrefixSum {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) (hξ : ξ ∈ CT B)
    (k : Fin n) : B.ambientSpan :=
  ⟨∑ t : Fin n, if t.val < k.val then ξ t else 0, Submodule.sum_mem _ fun t _ => by
    by_cases ht : t.val < k.val
    · simp only [ht, ↓reduceIte]; exact Submodule.subset_span ⟨t, hξ.1 t⟩
    · simp only [ht, ↓reduceIte]; exact zero_mem _⟩

/-- Every cyclic transversal `ξ ∈ CT B` induces a unit `0/1` path flow in `flxPolytope B`. -/
def flxPathVec {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) (hξ : ξ ∈ CT B) :
    FLXVec B := fun a =>
  if a.σ = ctPrefixSum B ξ hξ a.i ∧ a.ω = ξ a.i then (1 : ℚ) else 0

private lemma ctPrefixSum_zero {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d)
    (hξ : ξ ∈ CT B) {k : Fin n} (hk : k.val = 0) : ctPrefixSum B ξ hξ k = 0 := by
  ext m; change (∑ t : Fin n, if t.val < k.val then ξ t else 0) m = 0
  simp [show ∀ t : Fin n, ¬(t.val < k.val) from fun t => by omega]

private lemma ctPrefixSum_succ {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d)
    (hξ : ξ ∈ CT B) {k j : Fin n} (hk : k.val + 1 = j.val) :
    (ctPrefixSum B ξ hξ k).1 + ξ k = (ctPrefixSum B ξ hξ j).1 := by
  dsimp [ctPrefixSum]
  have hf : ∀ t : Fin n, (if t.val < j.val then ξ t else 0) =
      (if t.val < k.val then ξ t else 0) + (if t = k then ξ k else 0) := fun t => by
    by_cases htk : t.val < k.val
    · have htj : t.val < j.val := by omega
      simp [htk, htj, show t ≠ k from fun h => by subst h; exact Nat.lt_irrefl _ htk]
    · by_cases heq : t = k
      · subst heq; simp [show t.val < j.val by omega]
      · simp [htk, show ¬(t.val < j.val) from fun h => heq (Fin.ext (by omega)), heq]
  simp_rw [hf, Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma ctPrefixSum_last {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d)
    (hξ : ξ ∈ CT B) {k : Fin n} (hk : k.val + 1 = n) :
    (ctPrefixSum B ξ hξ k).1 + ξ k = 0 := by
  dsimp [ctPrefixSum]
  have hf : ∀ t : Fin n, ξ t = (if t.val < k.val then ξ t else 0) + (if t = k then ξ k else 0) := fun t => by
    by_cases htk : t.val < k.val
    · simp [htk, show t ≠ k from fun h => by subst h; exact Nat.lt_irrefl _ htk]
    · have heq : t = k := Fin.ext (by omega); subst heq; simp
  have hcyc : ∑ t : Fin n, ξ t = 0 := hξ.2
  conv_lhs at hcyc => arg 2; ext t; rw [hf t]
  rw [Finset.sum_add_distrib] at hcyc; simpa [Finset.sum_ite_eq'] using hcyc

/-- Unique `FLXArc B` along the cyclic path `ξ` at index `i`. -/
def flxPathArc {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) (hξ : ξ ∈ CT B)
    (i : Fin n) : FLXArc B where
  i := i; σ := ctPrefixSum B ξ hξ i; ω := ξ i
  hω := hξ.1 i; h0 := ctPrefixSum_zero B ξ hξ; hn := ctPrefixSum_last B ξ hξ

private lemma flxPathVec_eq_ite_arc {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d)
    (hξ : ξ ∈ CT B) (a : FLXArc B) :
    flxPathVec B ξ hξ a = if a = flxPathArc B ξ hξ a.i then (1 : ℚ) else 0 := by
  unfold flxPathVec; by_cases hc : a.σ = ctPrefixSum B ξ hξ a.i ∧ a.ω = ξ a.i
  · simp only [hc.1, hc.2, and_self, ↓reduceIte]
    split_ifs with ha
    · rfl
    · exact absurd (FLXArc.ext (a := a) (b := flxPathArc B ξ hξ a.i) rfl hc.1 hc.2) ha
  · simp only [hc, ↓reduceIte]
    split_ifs with ha
    · exfalso; apply hc; rw [ha]; exact ⟨rfl, rfl⟩
    · rfl

/-- Every cyclic transversal `ξ ∈ CT B` maps to `flxPathVec B ξ hξ ∈ flxPolytope B` when `1 ≤ n`. -/
theorem flxPathVec_mem_flxPolytope {d n : ℕ} (hn : 1 ≤ n) (B : BlockConfig d n)
    (ξ : Fin n → F2Vec d) (hξ : ξ ∈ CT B) :
    flxPathVec B ξ hξ ∈ flxPolytope B := by
  refine ⟨fun a => by unfold flxPathVec; split_ifs <;> norm_num, ?_, fun j hj τ => ?_⟩
  · let i0 : Fin n := ⟨0, hn⟩; rw [Finset.sum_eq_single (flxPathArc B ξ hξ i0)]
    · simp [flxPathVec, flxPathArc, i0]
    · intro a _ hne; by_cases hi : a.i.val = 0
      · rw [ite_eq_left_iff.mpr (by intro h; exact absurd h (not_not.mpr hi)), flxPathVec_eq_ite_arc]
        split_ifs with ha <;> [exact absurd (ha.trans (congrArg _ (Fin.ext hi))) hne; rfl]
      · simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · let k : Fin n := ⟨j.val - 1, by omega⟩; have hkj : k.val + 1 = j.val := by dsimp [k]; omega
    by_cases hτ : τ = ctPrefixSum B ξ hξ j
    · have hl : (∑ a : FLXArc B, if a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1 then flxPathVec B ξ hξ a else 0) = 1 := by
        rw [Finset.sum_eq_single (flxPathArc B ξ hξ k)]
        · have hstep : (ctPrefixSum B ξ hξ k).1 + ξ k = τ.1 :=
            (ctPrefixSum_succ B ξ hξ hkj).trans (congrArg Subtype.val hτ.symm)
          simp only [flxPathVec, flxPathArc, hkj, hstep, and_self, ↓reduceIte]
        · intro a _ hne; by_cases hc : a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1
          · rw [flxPathVec_eq_ite_arc]; split_ifs with ha <;>
              [exact absurd (ha.trans (congrArg (flxPathArc B ξ hξ) (Fin.ext (by dsimp [k]; omega)))) hne; simp]
          · simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hr : (∑ a : FLXArc B, if a.i = j ∧ a.σ = τ then flxPathVec B ξ hξ a else 0) = 1 := by
        rw [Finset.sum_eq_single (flxPathArc B ξ hξ j)]
        · simp [flxPathVec, flxPathArc, hτ]
        · intro a _ hne; by_cases hc : a.i = j ∧ a.σ = τ
          · rw [flxPathVec_eq_ite_arc]; split_ifs with ha <;> [exact absurd (ha.trans (by rw [hc.1])) hne; simp]
          · simp [hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hl, hr]
    · have hl : (∑ a : FLXArc B, if a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1
          then flxPathVec B ξ hξ a else 0) = 0 := Finset.sum_eq_zero fun a _ => by
        by_cases hc : a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1
        · rw [flxPathVec_eq_ite_arc]; split_ifs with ha
          · exfalso; apply hτ; apply Subtype.ext
            have ha' : a.σ = ctPrefixSum B ξ hξ a.i ∧ a.ω = ξ a.i := by rw [ha]; exact ⟨rfl, rfl⟩
            exact hc.2.symm.trans (by rw [ha'.1, ha'.2]; exact ctPrefixSum_succ B ξ hξ hc.1)
          · simp
        · simp [hc]
      have hr : (∑ a : FLXArc B, if a.i = j ∧ a.σ = τ then flxPathVec B ξ hξ a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          by_cases hc : a.i = j ∧ a.σ = τ
          · have h0 : flxPathVec B ξ hξ a = 0 := by
              unfold flxPathVec
              split_ifs with h <;> [exact absurd (hc.2.symm.trans (h.1.trans (by rw [hc.1]))) hτ; rfl]
            simp only [hc.1, hc.2, and_self, ↓reduceIte, h0]
          · simp [hc]
      rw [hl, hr]

/-- Projecting `flxPathVec B ξ hξ` recovers `incidenceVec B ξ`. -/
theorem flxProj_flxPathVec {d n : ℕ} (B : BlockConfig d n) (ξ : Fin n → F2Vec d) (hξ : ξ ∈ CT B) :
    flxProj B (flxPathVec B ξ hξ) = incidenceVec B ξ := by
  ext ⟨i, ⟨ω, hω⟩⟩
  change (∑ a : FLXArc B, if a.i = i ∧ a.ω = ω then flxPathVec B ξ hξ a else 0) = if ξ i = ω then 1 else 0
  by_cases heq : ξ i = ω
  · subst heq; rw [Finset.sum_eq_single (flxPathArc B ξ hξ i)]
    · simp [flxPathVec, flxPathArc]
    · intro a _ hne; by_cases hc : a.i = i ∧ a.ω = ξ i
      · rw [flxPathVec_eq_ite_arc]; split_ifs with ha <;> [exact absurd (ha.trans (by rw [hc.1])) hne; simp]
      · simp [hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [heq, ↓reduceIte]; refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hc : a.i = i ∧ a.ω = ω
    · have h0 : flxPathVec B ξ hξ a = 0 := by
        unfold flxPathVec; split_ifs with h <;> [exact absurd (by rw [← hc.1, ← h.2, hc.2]) heq; rfl]
      simp only [hc.1, hc.2, and_self, ↓reduceIte, h0]
    · simp [hc]

private theorem flx_layer_sum {d n : ℕ} {B : BlockConfig d n} {f : FLXVec B}
    (hf : f ∈ flxPolytope B) : ∀ (m : ℕ), m < n →
    (∑ a : FLXArc B, if a.i.val = m then f a else 0) = 1
  | 0, _ => hf.2.1
  | m + 1, hm => by
    let j : Fin n := ⟨m + 1, hm⟩; have ih := flx_layer_sum hf m (by omega)
    have hsplitL : (∑ a : FLXArc B, if a.i.val = m then f a else 0) =
        ∑ τ : B.ambientSpan, ∑ a : FLXArc B, if a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1 then f a else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.i.val = m
      · let τ0 : B.ambientSpan := ⟨a.σ.1 + a.ω, add_mem a.σ.2 (Submodule.subset_span ⟨a.i, a.hω⟩)⟩
        rw [Finset.sum_eq_single τ0]
        · simp [j, ha, τ0]
        · intro τ _ hne; simp [show a.σ.1 + a.ω ≠ τ.1 from fun h => hne (Subtype.ext h.symm)]
        · intro hm0; exact absurd (Finset.mem_univ τ0) hm0
      · simp [ha, show a.i.val + 1 ≠ j.val by simp [j]; omega]
    have hsplitR : (∑ a : FLXArc B, if a.i.val = m + 1 then f a else 0) =
        ∑ τ : B.ambientSpan, ∑ a : FLXArc B, if a.i = j ∧ a.σ = τ then f a else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.i.val = m + 1
      · have hj : a.i = j := Fin.ext ha; have hjv : j.val = m + 1 := rfl
        rw [Finset.sum_eq_single a.σ] <;> simp +contextual [hj, hjv, ne_comm]
      · simp [ha, show a.i ≠ j from fun h => ha (congrArg Fin.val h)]
    rw [hsplitR, Finset.sum_congr rfl fun τ _ => (hf.2.2 j (by simp [j]) τ).symm, ← hsplitL, ih]

private theorem flx_exists_pos_of_sum_eq_one {α : Type*} [Fintype α] {g : α → ℚ}
    (hnn : ∀ x, 0 ≤ g x) (P : α → Prop) [DecidablePred P]
    (hsum : (∑ x : α, if P x then g x else 0) = 1) : ∃ x : α, P x ∧ 0 < g x := by
  by_contra hnone; push Not at hnone
  have hz : (∑ x : α, if P x then g x else 0) = 0 := Finset.sum_eq_zero fun x _ => by
    by_cases hp : P x
    · simp [hp, le_antisymm (hnone x hp) (hnn x)]
    · simp [hp]
  linarith

private noncomputable def flxStepNext {d n : ℕ} {B : BlockConfig d n} {f : FLXVec B}
    (hf : f ∈ flxPolytope B) {k : ℕ} (hk : k + 1 < n)
    (prev : {a : FLXArc B // a.i.val = k ∧ 0 < f a}) :
    {a : FLXArc B // a.i.val = k + 1 ∧ 0 < f a ∧ a.σ.1 = prev.1.σ.1 + prev.1.ω} :=
  let τ : B.ambientSpan := ⟨prev.1.σ.1 + prev.1.ω,
    add_mem prev.1.σ.2 (Submodule.subset_span ⟨prev.1.i, prev.1.hω⟩)⟩
  let j : Fin n := ⟨k + 1, hk⟩
  have hposIn : 0 < ∑ a : FLXArc B, if a.i = j ∧ a.σ = τ then f a else 0 := by
    rw [← hf.2.2 j (by simp [j]) τ]
    have hle := Finset.single_le_sum (f := fun a : FLXArc B =>
      if a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1 then f a else 0)
      (fun a _ => by by_cases h : a.i.val + 1 = j.val ∧ a.σ.1 + a.ω = τ.1 <;> simp [h, hf.1 a])
      (Finset.mem_univ prev.1)
    have hp : prev.1.i.val + 1 = j.val ∧ prev.1.σ.1 + prev.1.ω = τ.1 := ⟨by simp [j, prev.2.1], rfl⟩
    simp only [hp.1, hp.2, and_self, ↓reduceIte] at hle; linarith [prev.2.2]
  have hex : ∃ a : FLXArc B, (a.i = j ∧ a.σ = τ) ∧ 0 < f a := by
    by_contra hno; push Not at hno
    have hz : (∑ a : FLXArc B, if a.i = j ∧ a.σ = τ then f a else 0) = 0 := Finset.sum_eq_zero fun a _ => by
      by_cases hc : a.i = j ∧ a.σ = τ <;> simp [hc, fun h => le_antisymm (hno a h) (hf.1 a)]
    linarith
  ⟨Classical.choose hex, congrArg Fin.val (Classical.choose_spec hex).1.1,
    (Classical.choose_spec hex).2, congrArg Subtype.val (Classical.choose_spec hex).1.2⟩

private noncomputable def flxExtractArc {d n : ℕ} (hn : 1 ≤ n) {B : BlockConfig d n}
    {f : FLXVec B} (hf : f ∈ flxPolytope B) :
    (k : ℕ) → k < n → {a : FLXArc B // a.i.val = k ∧ 0 < f a}
  | 0, _ => let hex := flx_exists_pos_of_sum_eq_one hf.1 _ hf.2.1; ⟨Classical.choose hex, Classical.choose_spec hex⟩
  | k + 1, hk => let res := flxStepNext hf hk (flxExtractArc hn hf k (by omega)); ⟨res.1, res.2.1, res.2.2.1⟩

private lemma flxExtractArc_succ_σ {d n : ℕ} (hn : 1 ≤ n) {B : BlockConfig d n}
    {f : FLXVec B} (hf : f ∈ flxPolytope B) (k : ℕ) (hk : k + 1 < n) :
    (flxExtractArc hn hf (k + 1) hk).1.σ.1 =
      (flxExtractArc hn hf k (by omega)).1.σ.1 + (flxExtractArc hn hf k (by omega)).1.ω :=
  (flxStepNext hf hk (flxExtractArc hn hf k (by omega))).2.2.2

private theorem flx_path_prefixSum {d n : ℕ} (hn : 1 ≤ n) {B : BlockConfig d n}
    {f : FLXVec B} (hf : f ∈ flxPolytope B) :
    ∀ m : ℕ, m ≤ n →
      (∑ k : Fin n, if k.val < m then (flxExtractArc hn hf k.val k.isLt).1.ω else 0) =
        if hm : m < n then (flxExtractArc hn hf m hm).1.σ.1 else 0
  | 0, _ => by
      have hz : ∀ k : Fin n, ¬(k.val < 0) := fun k => by omega
      have h0n : 0 < n := hn
      simp only [hz, ↓reduceIte, h0n, ↓reduceDIte, Finset.sum_const_zero]
      exact congrArg Subtype.val ((flxExtractArc hn hf 0 h0n).1.h0 (flxExtractArc hn hf 0 h0n).2.1).symm
  | m + 1, hm => by
      have hmLt : m < n := by omega
      have ih := flx_path_prefixSum hn hf m (by omega)
      let km : Fin n := ⟨m, hmLt⟩
      have hf' : ∀ k : Fin n, (if k.val < m + 1 then (flxExtractArc hn hf k.val k.isLt).1.ω else 0) =
          (if k.val < m then (flxExtractArc hn hf k.val k.isLt).1.ω else 0) +
          (if k = km then (flxExtractArc hn hf km.val km.isLt).1.ω else 0) := fun k => by
        have hmv : km.val = m := rfl
        by_cases hkm : k.val < m
        · simp only [hkm, ↓reduceIte, show k.val < m + 1 by omega, show k ≠ km from fun h => by
            have := congrArg Fin.val h; omega, add_zero]
        · by_cases heq : k = km
          · subst heq; simp only [hkm, ↓reduceIte, show km.val < m + 1 by omega, zero_add]
          · simp only [hkm, ↓reduceIte, show ¬(k.val < m + 1) from fun h => heq (Fin.ext (by omega)), heq, add_zero]
      simp_rw [hf', Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmLt, ↓reduceDIte] at ih ⊢; rw [ih]
      by_cases hm1 : m + 1 < n
      · simp only [hm1, ↓reduceDIte]; exact (flxExtractArc_succ_σ hn hf m hm1).symm
      · simp only [hm1, ↓reduceDIte]
        exact (flxExtractArc hn hf m hmLt).1.hn (by rw [(flxExtractArc hn hf m hmLt).2.1]; omega)

private theorem flxPolytope_mem_ctp_of_card {d n : ℕ} (hn : 1 ≤ n) (B : BlockConfig d n) :
    ∀ (K : ℕ) (f : FLXVec B), f ∈ flxPolytope B →
      (Finset.univ.filter fun a : FLXArc B => f a ≠ 0).card ≤ K → flxProj B f ∈ CTP B
  | 0, f, hf, hK => by
      have hc0 : (Finset.univ.filter fun a : FLXArc B => f a ≠ 0) = ∅ := Finset.card_eq_zero.mp (by omega)
      have hf0 : ∀ a, f a = 0 := fun a => by_contra fun h =>
        Finset.notMem_empty a (hc0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 := hf.2.1; rw [Finset.sum_eq_zero fun a _ => by simp [hf0 a]] at h2; norm_num at h2
  | K + 1, f, hf, hK => by
      let path : Fin n → FLXArc B := fun k => (flxExtractArc hn hf k.val k.isLt).1
      have hpath_i : ∀ k, (path k).i = k := fun k => Fin.ext (flxExtractArc hn hf k.val k.isLt).2.1
      have hpath_pos : ∀ k, 0 < f (path k) := fun k => (flxExtractArc hn hf k.val k.isLt).2.2
      let ξ : Fin n → F2Vec d := fun k => (path k).ω
      have hξC : ξ ∈ CT B := ⟨fun k => by have hk := (path k).hω; rw [hpath_i k] at hk; exact hk, by
        change ∑ x, ξ x = 0; have hl := flx_path_prefixSum hn hf n le_rfl
        have hn' : ¬(n < n) := Nat.lt_irrefl n; have hlt : ∀ k : Fin n, k.val < n := fun k => k.isLt
        simp only [hn', ↓reduceDIte, hlt, ↓reduceIte] at hl; exact hl⟩
      have hpath_eq : ∀ k, path k = flxPathArc B ξ hξC k := fun k => FLXArc.ext (hpath_i k) (by
        ext q; have hl := flx_path_prefixSum hn hf k.val (Nat.le_of_lt k.isLt)
        simp only [k.isLt, ↓reduceDIte] at hl; exact congrFun hl.symm q) rfl
      let ε : ℚ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k => f (path k)
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun k _ => hpath_pos k
      have hε_le : ∀ k, ε ≤ f (path k) := fun k => Finset.inf'_le _ (Finset.mem_univ k)
      have hε_le1 : ε ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun a : FLXArc B => if a.i.val = 0 then f a else 0)
          (fun a _ => by by_cases h : a.i.val = 0 <;> simp [h, hf.1 a]) (Finset.mem_univ (path ⟨0, hn⟩))
        have hi0 : (path ⟨0, hn⟩).i.val = 0 := by rw [hpath_i]
        simp only [hi0, ↓reduceIte] at hle; linarith [hε_le ⟨0, hn⟩, hf.2.1]
      have hfp := flxPathVec_mem_flxPolytope hn B ξ hξC
      by_cases hε1 : ε = 1
      · have hf_eq : f = flxPathVec B ξ hξC := by
          ext a; let g := f - flxPathVec B ξ hξC
          have hg_nn : ∀ b, 0 ≤ g b := fun b => by
            dsimp [g, Pi.sub_apply]; rw [flxPathVec_eq_ite_arc]
            by_cases hb : b = flxPathArc B ξ hξC b.i
            · have hbi : path b.i = b := (hpath_eq b.i).trans hb.symm
              have h1 : (if b = flxPathArc B ξ hξC b.i then (1 : ℚ) else 0) = 1 := by split_ifs; rfl
              rw [h1, ← hε1, ← hbi]; linarith [hε_le b.i]
            · simp [hb, hf.1 b]
          have hg_sum : (∑ b : FLXArc B, if b.i = a.i then g b else 0) = 0 := by
            have heq_f : ∀ s : FLXVec B, (∑ b : FLXArc B, if b.i = a.i then s b else 0) =
                ∑ b : FLXArc B, if b.i.val = a.i.val then s b else 0 :=
              fun _ => Finset.sum_congr rfl fun b _ => by simp [Fin.ext_iff]
            have hsp : (∑ b : FLXArc B, if b.i.val = a.i.val then g b else 0) =
                (∑ b : FLXArc B, if b.i.val = a.i.val then f b else 0) -
                ∑ b : FLXArc B, if b.i.val = a.i.val then flxPathVec B ξ hξC b else 0 := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by dsimp [g, Pi.sub_apply]; split_ifs <;> ring
            rw [heq_f g, hsp, flx_layer_sum hf a.i.val a.i.isLt, flx_layer_sum hfp a.i.val a.i.isLt, sub_self]
          have ha_le := Finset.single_le_sum (f := fun b : FLXArc B => if b.i = a.i then g b else 0)
            (fun b _ => by by_cases h : b.i = a.i <;> simp [h, hg_nn b]) (Finset.mem_univ a)
          simp only [↓reduceIte] at ha_le; exact sub_eq_zero.mp (le_antisymm (ha_le.trans hg_sum.le) (hg_nn a))
        rw [hf_eq, flxProj_flxPathVec]; exact subset_convexHull ℚ _ ⟨ξ, hξC, rfl⟩
      · have h1m : 0 < 1 - ε := sub_pos.mpr (lt_of_le_of_ne hε_le1 hε1)
        let f' : FLXVec B := (1 - ε)⁻¹ • (f - ε • flxPathVec B ξ hξC)
        have hlin : ∀ (P : FLXArc B → Prop) [DecidablePred P], (∑ a : FLXArc B, if P a then f' a else 0) =
            (1 - ε)⁻¹ * ((∑ a : FLXArc B, if P a then f a else 0) -
              ε * ∑ a : FLXArc B, if P a then flxPathVec B ξ hξC a else 0) := fun P _ => by
          simp only [f', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        have hf'_mem : f' ∈ flxPolytope B := ⟨fun a => mul_nonneg (inv_nonneg.mpr h1m.le) (by
          dsimp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [flxPathVec_eq_ite_arc]
          by_cases ha : a = flxPathArc B ξ hξC a.i
          · have hai : path a.i = a := (hpath_eq a.i).trans ha.symm
            have h1 : (if a = flxPathArc B ξ hξC a.i then (1 : ℚ) else 0) = 1 := by split_ifs; rfl
            rw [h1, mul_one, ← hai]; linarith [hε_le a.i]
          · simp [ha, hf.1 a]),
          by rw [hlin _, hf.2.1, hfp.2.1]; field_simp,
          fun j hj τ => by rw [hlin _, hlin _, hf.2.2 j hj τ, hfp.2.2 j hj τ]⟩
        have hsupp_lt : (Finset.univ.filter fun a : FLXArc B => f' a ≠ 0).card ≤ K := by
          obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun k => f (path k)
          have hss : (Finset.univ.filter fun a : FLXArc B => f' a ≠ 0) ⊂
              (Finset.univ.filter fun a : FLXArc B => f a ≠ 0) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨path k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpath_pos k0).ne'⟩, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              have hk0_arc : flxPathVec B ξ hξC (path k0) = 1 := by
                rw [flxPathVec_eq_ite_arc, hpath_i k0]; split_ifs with h; rfl; exact absurd (hpath_eq k0) h
              dsimp [f', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; rw [hk0_arc, hk0.symm]; ring
            · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; intro hfa0; apply ha
              have hne : a ≠ flxPathArc B ξ hξC a.i := fun h => by
                rw [h, ← hpath_eq a.i] at hfa0; exact (hpath_pos a.i).ne' hfa0
              dsimp [f', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              rw [flxPathVec_eq_ite_arc, ite_eq_right_iff.mpr fun h => absurd h hne, hfa0]; ring
          have := Finset.card_lt_card hss; omega
        have hdec : f = ε • flxPathVec B ξ hξC + (1 - ε) • f' := by
          ext a; dsimp [f', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hnz : 1 - ε ≠ 0 := h1m.ne'; field_simp; ring
        rw [hdec, map_add, map_smul, map_smul, flxProj_flxPathVec]
        exact convex_convexHull ℚ _ (subset_convexHull ℚ _ (Set.mem_image_of_mem _ hξC))
          (flxPolytope_mem_ctp_of_card hn B K f' hf'_mem hsupp_lt) hε_pos.le h1m.le (by ring)

/-- **Theorem 6.1 (`thm_6_1_flx_ext`, `1 ≤ n`):** For `1 ≤ n`, `flxProj B '' flxPolytope B = CTP B`,
yielding an explicit `IsProjExt` with at most `2 ^ B.rank * B.size` flow variables. -/
theorem thm_6_1_flx_ext {d n : ℕ} (hn : 1 ≤ n) (B : BlockConfig d n) :
    IsProjExt (CTP B) (flxPolytope B) ∧ Fintype.card (FLXArc B) ≤ 2 ^ B.rank * B.size := by
  refine ⟨⟨(flxProj B).toAffineMap, ?_⟩, card_flxArc_le B⟩; ext y; constructor
  · rintro ⟨f, hf, rfl⟩
    exact flxPolytope_mem_ctp_of_card hn B (Fintype.card (FLXArc B)) f hf (Finset.card_le_univ _)
  · intro hy
    have hconv : Convex ℚ ((flxProj B).toAffineMap '' flxPolytope B) := Convex.affine_image _ fun f1 hf1 f2 hf2
        a b ha hb _ => by
      have hlin : ∀ (P : FLXArc B → Prop) [DecidablePred P], (∑ e : FLXArc B, if P e then a * f1 e + b * f2 e else 0) =
          a * (∑ e, if P e then f1 e else 0) + b * ∑ e, if P e then f2 e else 0 := fun P _ => by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      refine ⟨fun e => add_nonneg (mul_nonneg ha (hf1.1 e)) (mul_nonneg hb (hf2.1 e)), ?_, fun j hj τ => ?_⟩
      · change (∑ e : FLXArc B, if e.i.val = 0 then a * f1 e + b * f2 e else 0) = 1
        rw [hlin _, hf1.2.1, hf2.2.1]; linarith
      · change (∑ e : FLXArc B, if e.i.val + 1 = j.val ∧ e.σ.1 + e.ω = τ.1 then a * f1 e + b * f2 e else 0) =
          ∑ e : FLXArc B, if e.i = j ∧ e.σ = τ then a * f1 e + b * f2 e else 0
        rw [hlin _, hlin _, hf1.2.2 j hj τ, hf2.2.2 j hj τ]
    refine convexHull_min ?_ hconv hy; rintro _ ⟨ξ, hξC, rfl⟩
    exact ⟨flxPathVec B ξ hξC, flxPathVec_mem_flxPolytope hn B ξ hξC, flxProj_flxPathVec B ξ hξC⟩

/-- **Rational polyhedron extended formulation (Theorem 6.1, general `n`):** For EVERY `B`,
there exists a rational polyhedron `Q ⊆ ℚ^m` with `m ≤ 2 ^ B.rank * B.size` projecting onto `CTP B`. -/
theorem thm_6_1_flx {d n : ℕ} (B : BlockConfig d n) :
    ∃ (m : ℕ) (Q : Set (Fin m → ℚ)),
      IsProjExt (CTP B) Q ∧ IsRationalPolyhedron Q ∧ m ≤ 2 ^ B.rank * B.size := by
  classical
  by_cases hn : n = 0
  · subst hn; refine ⟨0, Set.univ, ⟨0, ?_⟩, ⟨0, 0, 0, by ext x; simp⟩, le_rfl⟩
    ext y; refine ⟨fun ⟨w, _, hw⟩ => ?_, fun _ => ⟨0, trivial, by ext ⟨i, _⟩; exact Fin.elim0 i⟩⟩
    have heq : (0 : (Fin 0 → ℚ) →ᵃ[ℚ] BVec B) w = incidenceVec B Fin.elim0 := by ext ⟨i, _⟩; exact Fin.elim0 i
    rw [← hw, heq]; exact subset_convexHull ℚ _ (Set.mem_image_of_mem _
      ⟨fun i => Fin.elim0 i, by unfold FredeKM24CyclicTransversalCore.IsCyclic; simp⟩)
  · obtain ⟨⟨π, hπ⟩, hcard⟩ := thm_6_1_flx_ext (Nat.pos_of_ne_zero hn) B
    let e := Fintype.equivFin (FLXArc B)
    let iso : (Fin (Fintype.card (FLXArc B)) → ℚ) ≃ₗ[ℚ] FLXVec B := LinearEquiv.funCongrLeft ℚ ℚ e
    let Q := iso ⁻¹' flxPolytope B
    have hproj : IsProjExt (CTP B) Q := ⟨π.comp iso.toAffineMap, by
      ext y; refine ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hπ ▸ ⟨iso q, hq, rfl⟩, fun hy => ?_⟩
      rw [← hπ] at hy; rcases hy with ⟨f, hf, rfl⟩; exact ⟨iso.symm f, by simpa [Q] using hf, by simp⟩⟩
    let J := Option { p : Fin n × B.ambientSpan // 0 < p.1.val }
    let C : J → Fin (Fintype.card (FLXArc B)) → ℚ := fun j c => match j with
      | none => if (e.symm c).i.val = 0 then 1 else 0
      | some ⟨⟨j0, τ⟩, _⟩ => (if (e.symm c).i.val + 1 = j0.val ∧ (e.symm c).σ.1 + (e.symm c).ω = τ.1
          then 1 else 0) - (if (e.symm c).i = j0 ∧ (e.symm c).σ = τ then 1 else 0)
    let b : J → ℚ := fun | none => 1 | some _ => 0
    have hQeq : Q = {q | (∀ c, 0 ≤ q c) ∧ ∀ j : J, ∑ c, C j c * q c = b j} := by
      ext q; have hsum_map : ∀ g : FLXArc B → ℚ, (∑ c, g (e.symm c) * q c) = ∑ a, g a * iso q a :=
        fun g => Fintype.sum_equiv e.symm _ _ fun c => by simp [iso, e]
      have hs0 : (∑ c, C none c * q c) = ∑ a : FLXArc B, if a.i.val = 0 then iso q a else 0 :=
        (hsum_map fun a => if a.i.val = 0 then 1 else 0).trans (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
      have hsC : ∀ (j0 : Fin n) (hj0 : 0 < j0.val) (τ : B.ambientSpan),
          (∑ c, C (some ⟨⟨j0, τ⟩, hj0⟩) c * q c) =
            (∑ a : FLXArc B, if a.i.val + 1 = j0.val ∧ a.σ.1 + a.ω = τ.1 then iso q a else 0) -
            ∑ a : FLXArc B, if a.i = j0 ∧ a.σ = τ then iso q a else 0 := fun j0 hj0 τ => by
        rw [hsum_map fun a => (if a.i.val + 1 = j0.val ∧ a.σ.1 + a.ω = τ.1 then 1 else 0) -
          (if a.i = j0 ∧ a.σ = τ then 1 else 0), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      refine ⟨fun ⟨hnn, h0, hcons⟩ => ⟨fun c => by simpa [iso, e] using hnn (e.symm c), fun
            | none => by rw [hs0]; exact h0
            | some ⟨⟨j0, τ⟩, hj0⟩ => by rw [hsC j0 hj0 τ, hcons j0 hj0 τ, sub_self]⟩,
        fun ⟨hnn, heq⟩ => ⟨fun a => by simpa [iso, e] using hnn (e a),
          by have hs := heq none; rwa [hs0] at hs,
          fun j0 hj0 τ => by have hs := heq (some ⟨⟨j0, τ⟩, hj0⟩); rw [hsC j0 hj0 τ] at hs; exact sub_eq_zero.mp hs⟩⟩
    exact ⟨Fintype.card (FLXArc B), Q, hproj, hQeq ▸ isRationalPolyhedron_of_nonneg_and_eq C b, hcard⟩

/-! ## Section 4: Rank Relaxations, Collapse `RP₂ = RP₁`, Strictness at `r = 3`, & `CT`-Rank (`§7`) -/

private lemma inducedPhi_apply {d r n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec r) (B : BlockConfig d n)
    (x : BVec B) (c : BCoord (B.map φ)) :
    inducedPhi φ B x c = ∑ ω ∈ B.blocks c.1, if φ ω = c.2.1 then bEval B x c.1 ω else 0 := rfl

/-- The `φ`-relaxation of `CTP(B)` for `φ : F2Vec d →ₗ[ZMod 2] F2Vec r`. -/
def phiRelax {d r n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec r) (B : BlockConfig d n) : Set (BVec B) :=
  {x ∈ TP B | inducedPhi φ B x ∈ CTP (B.map φ)}

/-- Every cyclic transversal mixture belongs to every `phiRelax φ B`. -/
theorem ctp_subset_phiRelax {d r n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec r) (B : BlockConfig d n) :
    CTP B ⊆ phiRelax φ B := fun _ hx =>
  ⟨ctp_subset_tp B hx, inducedPhi_maps_ctp_subset φ B ⟨_, hx, rfl⟩⟩

/-- **Remark 7.1 (H-representation of `φ`-relaxation):** Given an H-representation of `CTP(φ(B))`,
`phiRelax φ B` is cut out of `TP(B)` by the lifted inequalities `phiLiftIneq φ B (a'_k)`. -/
theorem rem_7_1_phiRelax_hrep {d r n : ℕ} (φ : F2Vec d →ₗ[ZMod 2] F2Vec r) (B : BlockConfig d n)
    {ι : Type*} (a' : ι → BVec (B.map φ)) (β : ι → ℚ)
    (hH : ∀ y', y' ∈ CTP (B.map φ) ↔
      y' ∈ TP (B.map φ) ∧ ∀ k : ι, ∑ c', a' k c' * y' c' ≥ β k) :
    phiRelax φ B = {x ∈ TP B | ∀ k : ι, ∑ c, phiLiftIneq φ B (a' k) c * x c ≥ β k} :=
  rem_2_9_preimage_hrep φ B a' β (by ext y'; exact hH y')

/-- Linear form `ω ↦ (fun _ => f2Dot η ω)` associated with `η : F2Vec d`. -/
def phiOfVec {d : ℕ} (η : F2Vec d) : F2Vec d →ₗ[ZMod 2] F2Vec 1 where
  toFun ω _ := f2Dot η ω
  map_add' _ _ := by ext; simp [f2Dot, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [f2Dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma f2Dual_phiOfVec {d : ℕ} (η : F2Vec d) : f2Dual (phiOfVec η) (fun _ => 1) = η := by
  ext k
  have hL : f2Dot (f2Dual (phiOfVec η) (fun _ => 1)) (f2Unit k) = f2Dual (phiOfVec η) (fun _ => 1) k := by
    simp only [f2Dot, f2Unit]; rw [Finset.sum_eq_single k] <;> simp +contextual
  have hR : f2Dot (fun _ => 1) (phiOfVec η (f2Unit k)) = η k := by
    simp only [f2Dot, phiOfVec, LinearMap.coe_mk, AddHom.coe_mk, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, f2Unit]
    rw [Finset.sum_eq_single k] <;> simp +contextual
  exact hL.symm.trans ((f2Dot_f2Dual (phiOfVec η) (fun _ => 1) (f2Unit k)).trans hR)

/-- **Example 7.2 (Rank-1 linear forms = LOS):** Every `φ : F2Vec d →ₗ F2Vec 1` is `phiOfVec η`,
where `phiRelax (phiOfVec 0) B = TP B` and for `η ≠ 0`, `phiRelax (phiOfVec η) B` is cut out of
`TP B` by the odd-`I` LOS inequalities `losEvalB B η I x ≥ 1`. -/
theorem ex_7_2_linear_form_los {d n : ℕ} (B : BlockConfig d n) :
    (∀ φ : F2Vec d →ₗ[ZMod 2] F2Vec 1, φ = phiOfVec (f2Dual φ (fun _ => 1))) ∧
    phiRelax (phiOfVec (0 : F2Vec d)) B = TP B ∧ (∀ η : F2Vec d, η ≠ 0 → phiRelax (phiOfVec η) B =
      {x ∈ TP B | ∀ I : Finset (Fin n), Odd I.card → 1 ≤ losEvalB B η I x}) := by
  refine ⟨fun φ => LinearMap.ext fun ω => funext fun q => by
      fin_cases q; simpa [f2Dot, phiOfVec] using (f2Dot_f2Dual φ (fun _ => 1) ω).symm,
    ?_, fun η hη => ?_⟩
  · ext x; refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
    have hr0 : (B.map (phiOfVec (0 : F2Vec d))).rank = 0 := by
      rw [BlockConfig.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro _ hu
      refine Submodule.span_induction (fun _ ⟨_, hv⟩ => ?_) rfl
        (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) hu
      rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; ext _; simp [phiOfVec, f2Dot]
    rw [rank_zero_ctp_eq_los _ hr0]; have hy := inducedPhi_maps_tp_subset (phiOfVec 0) B ⟨x, hx, rfl⟩
    refine ⟨hy, fun η' I _ hI => ?_⟩; rw [tp_eq_hrep] at hy
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hI.pos
    have h0 : ∀ ω ∈ (B.map (phiOfVec 0)).blocks i0, f2Dot η' ω = 0 := fun ω hω => by
      rcases Finset.mem_image.mp hω with ⟨_, _, rfl⟩; simp [phiOfVec, f2Dot]
    have hsum1 : ∑ ω ∈ (B.map (phiOfVec 0)).blocks i0,
        (if f2Dot η' ω = 0 then bEval _ (inducedPhi (phiOfVec 0) B x) i0 ω else 0) = 1 :=
      (Finset.sum_congr rfl fun ω hω => by simp [h0 ω hω]).trans (hy.2 i0)
    have hnn : ∀ i (P : F2Vec 1 → Prop) [DecidablePred P], ∀ ω ∈ (B.map (phiOfVec 0)).blocks i,
        0 ≤ if P ω then bEval _ (inducedPhi (phiOfVec 0) B x) i ω else 0 := fun i P _ ω hω => by
      by_cases hP : P ω <;> [simpa [hP, bEval, hω] using hy.1 ⟨i, ⟨ω, hω⟩⟩; simp [hP]]
    unfold losEvalB; linarith [hsum1 ▸ Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (hnn i (fun ω => f2Dot η' ω = 0))) hi0,
      Finset.sum_nonneg fun i (_ : i ∈ Iᶜ) => Finset.sum_nonneg (hnn i (fun ω => f2Dot η' ω = 1))]
  · have hrank : (B.map (phiOfVec η)).rank ≤ 1 := by
      have hc := Fintype.card_le_of_injective
        (Subtype.val : (B.map (phiOfVec η)).ambientSpan → F2Vec 1) Subtype.coe_injective
      rw [card_ambientSpan, f2Vec_card] at hc; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
    have hEq := (Nat.le_one_iff_eq_zero_or_eq_one.mp hrank).elim
      (rank_zero_ctp_eq_los _) (cor_5_2_rank_one_ctp_eq_los _)
    have hlos_lift : ∀ I, Odd I.card → ∀ x,
        losEvalB (B.map (phiOfVec η)) (fun _ => 1) I (inducedPhi (phiOfVec η) B x) = losEvalB B η I x := by
      intro I hI x; rw [← sum_losBVec_mul_eq (B.map (phiOfVec η)), ← phiLiftIneq_dot (phiOfVec η) B]
      rcases lem_5_1_lifting_LOS (phiOfVec η) B (fun _ => 1) hI with ⟨_, heq⟩ | ⟨hd, _⟩
      · rw [heq, f2Dual_phiOfVec, sum_losBVec_mul_eq]
      · exact absurd (hd.symm.trans (f2Dual_phiOfVec η)) hη.symm
    ext x; simp only [phiRelax, Set.mem_ofPred_eq, hEq, losPolytope]
    refine ⟨fun ⟨hxTP, _, hlos⟩ => ⟨hxTP, fun I hI => ?_⟩, fun ⟨hxTP, hlos⟩ => ?_⟩
    · rw [← hlos_lift I hI x]; exact hlos (fun _ => 1) I (fun h => absurd (congrFun h 0) one_ne_zero) hI
    · refine ⟨hxTP, inducedPhi_maps_tp_subset _ B ⟨x, hxTP, rfl⟩, fun η' I hη' hI => ?_⟩
      have hη1 : η' = fun _ => 1 := funext fun q => by
        fin_cases q; exact (zmod2_eq_zero_or_one (η' 0)).resolve_left fun h0 =>
          absurd (funext fun q => by fin_cases q; exact h0) hη'
      subst hη1; rw [hlos_lift I hI x]; exact hlos I hI

private theorem exists_comp_eq_of_ker_le {d r₁ r₂ : ℕ} (φ₁ : F2Vec d →ₗ[ZMod 2] F2Vec r₁)
    (φ₂ : F2Vec d →ₗ[ZMod 2] F2Vec r₂) (hker : LinearMap.ker φ₁ ≤ LinearMap.ker φ₂) :
    ∃ ψ : F2Vec r₁ →ₗ[ZMod 2] F2Vec r₂, ψ.comp φ₁ = φ₂ := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range φ₁).subtype (Submodule.ker_subtype _)
  refine ⟨((LinearMap.ker φ₁).liftQ φ₂ hker).comp (φ₁.quotKerEquivRange.symm.toLinearMap.comp g),
    LinearMap.ext fun v => ?_⟩
  have hgv : g (φ₁ v) = ⟨φ₁ v, LinearMap.mem_range_self φ₁ v⟩ :=
    LinearMap.congr_fun hg ⟨φ₁ v, LinearMap.mem_range_self φ₁ v⟩
  have hq : φ₁.quotKerEquivRange.symm ⟨φ₁ v, LinearMap.mem_range_self φ₁ v⟩ = (LinearMap.ker φ₁).mkQ v :=
    φ₁.quotKerEquivRange.injective (by simp)
  change ((LinearMap.ker φ₁).liftQ φ₂ hker) (φ₁.quotKerEquivRange.symm (g (φ₁ v))) = φ₂ v
  rw [hgv, hq]; rfl

private lemma blockConfig_map_comp {d r₁ r₂ n : ℕ} (B : BlockConfig d n)
    (φ₁ : F2Vec d →ₗ[ZMod 2] F2Vec r₁) (ψ : F2Vec r₁ →ₗ[ZMod 2] F2Vec r₂) :
    (B.map φ₁).map ψ = B.map (ψ.comp φ₁) := by
  ext i ω; simp only [BlockConfig.map, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨w, hw, hu⟩, hψ⟩ => ⟨w, hw, by simp [hu, hψ]⟩, fun ⟨w, hw, hc⟩ => ⟨φ₁ w, ⟨w, hw, rfl⟩, hc⟩⟩

private theorem inducedPhi_comp {d r₁ r₂ n : ℕ} (φ₁ : F2Vec d →ₗ[ZMod 2] F2Vec r₁)
    (ψ : F2Vec r₁ →ₗ[ZMod 2] F2Vec r₂) (B : BlockConfig d n) (x : BVec B) :
    blockCongrEquiv (blockConfig_map_comp B φ₁ ψ) (inducedPhi ψ (B.map φ₁) (inducedPhi φ₁ B x)) =
      inducedPhi (ψ.comp φ₁) B x := by
  classical
  ext ⟨i, ⟨ω'', hω''⟩⟩
  change inducedPhi ψ (B.map φ₁) (inducedPhi φ₁ B x) ⟨i, ⟨ω'', _⟩⟩ = inducedPhi (ψ.comp φ₁) B x ⟨i, ⟨ω'', hω''⟩⟩
  rw [inducedPhi_apply, inducedPhi_apply]; dsimp only; simp only [LinearMap.comp_apply]
  have hfib : (∑ u ∈ (B.blocks i).image φ₁, ∑ w ∈ B.blocks i,
        if φ₁ w = u then (if ψ (φ₁ w) = ω'' then bEval B x i w else 0) else 0) =
      ∑ w ∈ B.blocks i, if ψ (φ₁ w) = ω'' then bEval B x i w else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w hw => by
      rw [Finset.sum_eq_single (φ₁ w)] <;> simp +contextual [Finset.mem_image_of_mem φ₁ hw, ne_comm]
  rw [← hfib]; refine Finset.sum_congr rfl fun u hu => ?_
  have hinj : bEval (B.map φ₁) (inducedPhi φ₁ B x) i u = ∑ w ∈ B.blocks i, if φ₁ w = u then bEval B x i w else 0 := by
    have hu' : u ∈ (B.map φ₁).blocks i := hu; simp [bEval, hu', inducedPhi_apply]
  by_cases hψ : ψ u = ω''
  · simp only [hψ, ↓reduceIte, hinj]
    exact Finset.sum_congr rfl fun w _ => by by_cases hφ : φ₁ w = u <;> simp [hφ, hψ]
  · simp only [hψ, ↓reduceIte]; refine (Finset.sum_eq_zero fun w _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd (by rw [← h1, h2]) hψ
    · rfl
    · rfl

/-- **Lemma 7.3 (`φ₂ = ψ ∘ φ₁`):** Composition and kernel inclusion imply `phiRelax` inclusion. -/
theorem lem_7_3_phiRelax_comp {d r₁ r₂ n : ℕ} (φ₁ : F2Vec d →ₗ[ZMod 2] F2Vec r₁)
    (ψ : F2Vec r₁ →ₗ[ZMod 2] F2Vec r₂) (B : BlockConfig d n) : phiRelax φ₁ B ⊆ phiRelax (ψ.comp φ₁) B := by
  intro x ⟨hxTP, hxCTP⟩
  have himg := inducedPhi_maps_ctp_subset ψ (B.map φ₁) ⟨inducedPhi φ₁ B x, hxCTP, rfl⟩
  rw [← (blockCongrEquiv_preserves (blockConfig_map_comp B φ₁ ψ) _).1, inducedPhi_comp] at himg
  exact ⟨hxTP, himg⟩

/-- Kernel inclusion implies `phiRelax` inclusion (**Lemma 7.3**). -/
theorem lem_7_3_phiRelax_ker_le {d r₁ r₂ n : ℕ} (φ₁ : F2Vec d →ₗ[ZMod 2] F2Vec r₁)
    (φ₂ : F2Vec d →ₗ[ZMod 2] F2Vec r₂) (hker : LinearMap.ker φ₁ ≤ LinearMap.ker φ₂) (B : BlockConfig d n) :
    phiRelax φ₁ B ⊆ phiRelax φ₂ B := by
  obtain ⟨ψ, rfl⟩ := exists_comp_eq_of_ker_le φ₁ φ₂ hker; exact lem_7_3_phiRelax_comp φ₁ ψ B

/-- Kernel equality implies identical `phiRelax` polytopes (**Lemma 7.3**). -/
theorem lem_7_3_phiRelax_ker_eq {d r₁ r₂ n : ℕ} (φ₁ : F2Vec d →ₗ[ZMod 2] F2Vec r₁)
    (φ₂ : F2Vec d →ₗ[ZMod 2] F2Vec r₂) (hker : LinearMap.ker φ₁ = LinearMap.ker φ₂) (B : BlockConfig d n) :
    phiRelax φ₁ B = phiRelax φ₂ B :=
  Set.Subset.antisymm (lem_7_3_phiRelax_ker_le φ₁ φ₂ hker.le B) (lem_7_3_phiRelax_ker_le φ₂ φ₁ hker.symm.le B)

private def f2Pad {a b : ℕ} (_h : a ≤ b) : F2Vec a →ₗ[ZMod 2] F2Vec b where
  toFun u j := if hj : j.val < a then u ⟨j.val, hj⟩ else 0
  map_add' _ _ := by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

private lemma f2Pad_apply {a b : ℕ} (h : a ≤ b) (u : F2Vec a) (j : Fin b) :
    f2Pad h u j = if hj : j.val < a then u ⟨j.val, hj⟩ else 0 := rfl

private def f2Trunc {a b : ℕ} (h : a ≤ b) : F2Vec b →ₗ[ZMod 2] F2Vec a where
  toFun w j := w ⟨j.val, lt_of_lt_of_le j.isLt h⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma f2Trunc_comp_pad {a b : ℕ} (h : a ≤ b) : (f2Trunc h).comp (f2Pad h) = LinearMap.id :=
  LinearMap.ext fun _ => funext fun j => by simp [f2Trunc, f2Pad_apply, j.isLt]

noncomputable instance instFintypeF2Lin (d r : ℕ) : Fintype (F2Vec d →ₗ[ZMod 2] F2Vec r) := by
  haveI : Finite (F2Vec d →ₗ[ZMod 2] F2Vec r) := Finite.of_injective _ DFunLike.coe_injective
  exact Fintype.ofFinite _

/-- **Rank-`r` relaxation `RP_r(B)`:** intersection of `phiRelax φ B` over all linear projections
`φ : F2Vec d →ₗ[ZMod 2] F2Vec r`. -/
def rankRelax (r : ℕ) {d n : ℕ} (B : BlockConfig d n) : Set (BVec B) :=
  ⋂ φ : F2Vec d →ₗ[ZMod 2] F2Vec r, phiRelax φ B

/-- **Remark 7.4 (Monotone Rank Chain):** `CTP(B) ⊆ RP_r(B)`, `r₁ ≤ r₂ → RP_{r₂}(B) ⊆ RP_{r₁}(B)`,
`RP_0(B) = TP(B)`, and `B.rank ≤ r → RP_r(B) = CTP(B)`. -/
theorem rem_7_4_rankRelax_chain {d n : ℕ} (B : BlockConfig d n) :
    (∀ r, CTP B ⊆ rankRelax r B) ∧ (∀ r₁ r₂, r₁ ≤ r₂ → rankRelax r₂ B ⊆ rankRelax r₁ B) ∧
    rankRelax 0 B = TP B ∧ (∀ r, B.rank ≤ r → rankRelax r B = CTP B) := by
  refine ⟨fun r _ hx => Set.mem_iInter.mpr fun φ => ctp_subset_phiRelax φ B hx, ?_, ?_, fun r hBr => ?_⟩
  · intro r₁ r₂ hr x hx; simp only [rankRelax, Set.mem_iInter] at hx ⊢; intro φ
    rw [← show (f2Trunc hr).comp ((f2Pad hr).comp φ) = φ by
      rw [← LinearMap.comp_assoc, f2Trunc_comp_pad, LinearMap.id_comp]]
    exact lem_7_3_phiRelax_comp ((f2Pad hr).comp φ) (f2Trunc hr) B (hx _)
  · ext x; simp only [rankRelax, Set.mem_iInter]; refine ⟨fun hx => (hx 0).1, fun hx φ => ⟨hx, ?_⟩⟩
    have hφ0 : φ = 0 := LinearMap.ext fun _ => funext fun q => Fin.elim0 q; subst hφ0
    have hr0 : (B.map (0 : F2Vec d →ₗ[ZMod 2] F2Vec 0)).rank = 0 := by
      rw [BlockConfig.rank, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]; intro _ _; ext q; exact Fin.elim0 q
    rw [rank_zero_ctp_eq_los _ hr0]
    exact ⟨inducedPhi_maps_tp_subset _ B ⟨x, hx, rfl⟩,
      fun η' _ hη' _ => absurd (show η' = 0 from funext fun q => Fin.elim0 q) hη'⟩
  · refine Set.Subset.antisymm (fun x hx => ?_)
      (fun _ hx => Set.mem_iInter.mpr fun φ => ctp_subset_phiRelax φ B hx)
    classical
    let e := (Module.finBasis (ZMod 2) B.ambientSpan).equivFun
    obtain ⟨proj, hproj_left⟩ := LinearMap.exists_leftInverse_of_injective
      B.ambientSpan.subtype (Submodule.ker_subtype _)
    let rk := Module.finrank (ZMod 2) B.ambientSpan; have hrk : rk ≤ r := hBr
    let φ : F2Vec d →ₗ[ZMod 2] F2Vec r := (f2Pad hrk).comp (e.toLinearMap.comp proj)
    have hφ_inj : ∀ u ∈ B.ambientSpan, ∀ v ∈ B.ambientSpan, φ u = φ v → u = v := fun u hu v hv heq => by
      have hp : e (proj u) = e (proj v) := funext fun j => by
        have hjlt : j.val < rk := j.isLt
        have hj := congrFun heq ⟨j.val, lt_of_lt_of_le hjlt hrk⟩
        simpa [φ, LinearMap.comp_apply, f2Pad_apply, hjlt] using hj
      exact congrArg Subtype.val (((LinearMap.congr_fun hproj_left ⟨u, hu⟩).symm.trans (e.injective hp)).trans
        (LinearMap.congr_fun hproj_left ⟨v, hv⟩))
    let g_lin : BVec (B.map φ) →ₗ[ℚ] BVec B :=
      { toFun := fun y c => y ⟨c.1, ⟨φ c.2.1, Finset.mem_image_of_mem φ c.2.2⟩⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hg_maps : g_lin '' CTP (B.map φ) ⊆ CTP B := by
      change g_lin.toAffineMap '' _ ⊆ _; rw [CTP, CTP, g_lin.toAffineMap.image_convexHull]
      refine convexHull_mono ?_; rintro _ ⟨_, ⟨ξ', hξ'C, rfl⟩, rfl⟩
      choose ξ hξ_mem hξ_φ using fun i : Fin n => Finset.mem_image.mp (hξ'C.1 i)
      refine ⟨ξ, ⟨hξ_mem, hφ_inj _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, hξ_mem i⟩)
          0 (zero_mem _) (by rw [map_sum, map_zero]; simp only [hξ_φ]; exact hξ'C.2)⟩, by
        ext ⟨i, ⟨ω, hω⟩⟩; dsimp [g_lin, incidenceVec]; by_cases h1 : ξ i = ω
        · simp [h1, (by rw [← hξ_φ i, h1] : ξ' i = φ ω)]
        · have h2 : ξ' i ≠ φ ω := fun heq => h1 (hφ_inj _ (Submodule.subset_span ⟨i, hξ_mem i⟩) _
            (Submodule.subset_span ⟨i, hω⟩) ((hξ_φ i).trans heq))
          simp [h1, h2]⟩
    have hg_inv : g_lin (inducedPhi φ B x) = x := by
      ext ⟨i, ⟨ω, hω⟩⟩; change inducedPhi φ B x ⟨i, ⟨φ ω, Finset.mem_image_of_mem φ hω⟩⟩ = x ⟨i, ⟨ω, hω⟩⟩
      rw [inducedPhi_apply, Finset.sum_eq_single ω]
      · simp [bEval, hω]
      · exact fun u hu hne => by simp [show φ u ≠ φ ω from fun heq => hne (hφ_inj u
          (Submodule.subset_span ⟨i, hu⟩) ω (Submodule.subset_span ⟨i, hω⟩) heq)]
      · exact fun hnot => absurd hω hnot
    rw [← hg_inv]; exact hg_maps ⟨inducedPhi φ B x, (Set.mem_iInter.mp hx φ).2, rfl⟩

private theorem isRationalPolyhedron_conv_set {d n : ℕ} (B : BlockConfig d n)
    (S : Set (Fin n → F2Vec d)) : IsRationalPolyhedron ((toFinVec B) '' convexHull ℚ (incidenceVec B '' S)) := by
  classical
  let V : Finset (Fin B.size → ℚ) := (Finset.univ.filter (· ∈ S)).image fun ξ => toFinVec B (incidenceVec B ξ)
  have hconv : (toFinVec B) '' convexHull ℚ (incidenceVec B '' S) = convexHull ℚ (V : Set _) := by
    change (toFinVec B).toAffineMap '' _ = _; rw [(toFinVec B).toAffineMap.image_convexHull]; congr 1; ext z
    exact ⟨fun ⟨_, ⟨ξ, hξ, rfl⟩, hEq⟩ => by simp [V, ← hEq]; exact ⟨ξ, hξ, rfl⟩, fun hz => by
      rcases Finset.mem_image.mp hz with ⟨ξ, hξ, hEq⟩; exact ⟨_, ⟨ξ, (Finset.mem_filter.mp hξ).2, rfl⟩, hEq⟩⟩
  rw [hconv]; let k := Fintype.card V; let e : Fin k ≃ V := (Fintype.equivFin V).symm
  let x : Fin k → Fin B.size → ℚ := fun i => (e i).1
  have hS := schrijver_vrep_to_hrep_bitSize_bound (n := B.size) (k := k) (l := 0) x Fin.elim0
    (Finset.univ.sup (fun i => vecBitSize (x i)) + B.size) (Nat.le_add_left _ _)
    (fun i => le_trans (Finset.le_sup (f := fun j => vecBitSize (x j)) (Finset.mem_univ i))
      (Nat.le_add_right _ _)) (fun j => j.elim0)
  have hr : Set.range x = (V : Set _) := Set.ext fun v =>
    ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp [x]⟩⟩
  simpa [hr] using hS.1

/-- **Repaired Proposition 7.6 (Finite Quotient & Rational Polyhedron):** `rankRelax r B` equals
`rankRelax (min r d) B` and `(toFinVec B) '' rankRelax r B` is an `IsRationalPolyhedron`. -/
theorem prop_7_6_rankRelax_fin (r : ℕ) {d n : ℕ} (B : BlockConfig d n) :
    rankRelax r B = rankRelax (min r d) B ∧ IsRationalPolyhedron ((toFinVec B) '' rankRelax r B) := by
  have hmin : rankRelax r B = rankRelax (min r d) B := by
    refine Set.Subset.antisymm ((rem_7_4_rankRelax_chain B).2.1 (min r d) r (min_le_left r d)) ?_
    intro x hx; simp only [rankRelax, Set.mem_iInter] at hx ⊢; intro φ
    have hc1 : Fintype.card (LinearMap.range φ) ≤ 2 ^ r := by
      simpa [f2Vec_card] using Fintype.card_le_of_injective
        (Subtype.val : LinearMap.range φ → F2Vec r) Subtype.coe_injective
    have hc2 : Fintype.card (LinearMap.range φ) ≤ 2 ^ d := by
      simpa [f2Vec_card] using Fintype.card_le_of_surjective φ.rangeRestrict fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩
    have hcard_range : Fintype.card (LinearMap.range φ) ≤ 2 ^ min r d := by rw [min_def]; split_ifs <;> assumption
    have hfin : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ min r d := by
      have hc := (Fintype.card_congr (Module.finBasis (ZMod 2)
        (LinearMap.range φ)).equivFun.toEquiv).trans (f2Vec_card _)
      rw [hc] at hcard_range; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard_range
    let eR := (Module.finBasis (ZMod 2) (LinearMap.range φ)).equivFun
    let φ' : F2Vec d →ₗ[ZMod 2] F2Vec (min r d) := (f2Pad hfin).comp (eR.toLinearMap.comp φ.rangeRestrict)
    have hker : LinearMap.ker φ' ≤ LinearMap.ker φ := fun v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      have hv1 : eR (φ.rangeRestrict v) = eR 0 := funext fun j => by
        have hj := congrFun hv ⟨j.val, lt_of_lt_of_le j.isLt hfin⟩
        rw [map_zero]; simpa [φ', LinearMap.comp_apply, f2Pad_apply, j.isLt] using hj
      exact congrArg Subtype.val (eR.injective hv1)
    exact lem_7_3_phiRelax_ker_le φ' φ hker B (hx φ')
  refine ⟨hmin, ?_⟩; rw [hmin]
  have hinter : (toFinVec B) '' rankRelax (min r d) B =
      ⋂ φ : F2Vec d →ₗ[ZMod 2] F2Vec (min r d), (toFinVec B) '' phiRelax φ B := by
    ext z; simp only [rankRelax, Set.mem_image, Set.mem_iInter]
    exact ⟨fun ⟨x, hx, hEq⟩ φ => ⟨x, hx φ, hEq⟩, fun hz => ⟨(toFinVec B).symm z, fun φ => by
      rcases hz φ with ⟨x, hx, hEq⟩; rwa [show (toFinVec B).symm z = x by rw [← hEq]; simp], by simp⟩⟩
  rw [hinter]; refine isRationalPolyhedron_fin_inter _ fun φ => ?_
  let L := (toFinVec (B.map φ)).toLinearMap.comp ((inducedPhi φ B).comp (toFinVec B).symm.toLinearMap)
  have hphi : (toFinVec B) '' phiRelax φ B =
      ⋂ b : Bool, if b then ((toFinVec B) '' TP B) else L ⁻¹' ((toFinVec (B.map φ)) '' CTP (B.map φ)) := by
    ext z; simp only [Set.mem_iInter, Bool.forall_bool, Bool.false_eq_true, ↓reduceIte,
      Set.mem_preimage, Set.mem_image, phiRelax, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hEq⟩ => ⟨⟨inducedPhi φ B x, hx2, by dsimp [L]; simp [← hEq]⟩, ⟨x, hx1, hEq⟩⟩,
      fun ⟨⟨_, hy', hEq⟩, ⟨x, hx, hzx⟩⟩ => ⟨x, ⟨hx, by
        dsimp [L] at hEq; rw [← hzx] at hEq; simp only [LinearEquiv.symm_apply_apply] at hEq
        rwa [← (toFinVec (B.map φ)).injective hEq]⟩, hzx⟩⟩
  rw [hphi]; refine isRationalPolyhedron_fin_inter _ fun b => by
    cases b
    · exact isRationalPolyhedron_preimage_linear L (isRationalPolyhedron_conv_set (B.map φ) (CT (B.map φ)))
    · exact isRationalPolyhedron_conv_set B {ξ | ∀ i, ξ i ∈ B.blocks i}

/-- Zero-padding linear embedding `BVec B' →ₗ BVec B` when `B'.blocks i ⊆ B.blocks i`. -/
noncomputable def zeroPadEmbed {d n : ℕ} {B' B : BlockConfig d n}
    (_hsub : ∀ i, B'.blocks i ⊆ B.blocks i) : BVec B' →ₗ[ℚ] BVec B where
  toFun y c := if h : c.2.1 ∈ B'.blocks c.1 then y ⟨c.1, ⟨c.2.1, h⟩⟩ else 0
  map_add' _ _ := by ext c; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext c; dsimp; split_ifs <;> simp

private lemma zeroPadEmbed_apply {d n : ℕ} {B' B : BlockConfig d n} (hsub : ∀ i, B'.blocks i ⊆ B.blocks i)
    (y : BVec B') (i : Fin n) (ω : F2Vec d) (hω : ω ∈ B.blocks i) :
    zeroPadEmbed hsub y ⟨i, ⟨ω, hω⟩⟩ = if h : ω ∈ B'.blocks i then y ⟨i, ⟨ω, h⟩⟩ else 0 := rfl

private lemma bEval_zeroPadEmbed {d n : ℕ} {B' B : BlockConfig d n} (hsub : ∀ i, B'.blocks i ⊆ B.blocks i)
    (y : BVec B') (i : Fin n) (ω : F2Vec d) : bEval B (zeroPadEmbed hsub y) i ω = bEval B' y i ω := by
  dsimp only [bEval]; by_cases h1 : ω ∈ B.blocks i <;> by_cases h2 : ω ∈ B'.blocks i <;>
    first | exact absurd (hsub i h2) h1 | simp [h1, h2, zeroPadEmbed_apply]

private lemma zeroPadEmbed_mem_conv_iff {d n : ℕ} {B' B : BlockConfig d n}
    (hsub : ∀ i, B'.blocks i ⊆ B.blocks i) (P' P : Set (Fin n → F2Vec d))
    (hPsub : ∀ ξ, (∀ i, ξ i ∈ B'.blocks i) → (ξ ∈ P' ↔ ξ ∈ P))
    (hP'mem : ∀ ξ ∈ P', ∀ i, ξ i ∈ B'.blocks i) (hPmem : ∀ ξ ∈ P, ∀ i, ξ i ∈ B.blocks i) (y : BVec B') :
    y ∈ convexHull ℚ (incidenceVec B' '' P') ↔ zeroPadEmbed hsub y ∈ convexHull ℚ (incidenceVec B '' P) := by
  classical
  constructor
  · intro hy
    have hmap : zeroPadEmbed hsub '' convexHull ℚ (incidenceVec B' '' P') ⊆
        convexHull ℚ (incidenceVec B '' P) := by
      change (zeroPadEmbed hsub).toAffineMap '' _ ⊆ _; rw [(zeroPadEmbed hsub).toAffineMap.image_convexHull]
      refine convexHull_mono ?_; rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      have hpt : zeroPadEmbed hsub (incidenceVec B' ξ) = incidenceVec B ξ := by
        ext ⟨i, ⟨ω, hω⟩⟩; rw [zeroPadEmbed_apply]; dsimp [incidenceVec]
        by_cases h1 : ω ∈ B'.blocks i
        · simp [h1]
        · simp [h1, show ξ i ≠ ω from fun e => h1 (e ▸ hP'mem ξ hξ i)]
      exact ⟨ξ, (hPsub ξ (hP'mem ξ hξ)).mp hξ, hpt.symm⟩
    exact hmap ⟨y, hy, rfl⟩
  · intro hz; rw [convexHull_eq] at hz; rcases hz with ⟨ι, s, w, z, hw0, hw1, hmem, hlc⟩
    let s' := s.filter fun k => 0 < w k
    have hs'_sum : ∑ k ∈ s', w k = 1 := by
      have h0 : ∑ k ∈ s.filter (fun k => ¬(0 < w k)), w k = 0 := Finset.sum_eq_zero fun k hk =>
        let hks := Finset.mem_filter.mp hk; le_antisymm (not_lt.mp hks.2) (hw0 k hks.1)
      linarith [Finset.sum_filter_add_sum_filter_not s (fun k => 0 < w k) w, hw1]
    let z' : ι → BVec B' := fun k ⟨i, ⟨ω, hω⟩⟩ => z k ⟨i, ⟨ω, hsub i hω⟩⟩
    have hz'mem : ∀ k ∈ s', z' k ∈ incidenceVec B' '' P' := fun k hk => by
      have hks := Finset.mem_filter.mp hk; rcases hmem k hks.1 with ⟨ξ, hξP, hzeq⟩
      have hξ' : ∀ i, ξ i ∈ B'.blocks i := fun i => by
        by_contra hnot
        have hpos : z k ⟨i, ⟨ξ i, hPmem ξ hξP i⟩⟩ = 1 := by rw [← hzeq]; simp [incidenceVec]
        have hnn : ∀ j ∈ s, 0 ≤ w j * z j ⟨i, ⟨ξ i, hPmem ξ hξP i⟩⟩ := fun j hj => by
          rcases hmem j hj with ⟨_, _, hzj⟩; rw [← hzj]; unfold incidenceVec
          exact mul_nonneg (hw0 j hj) (by split_ifs <;> norm_num)
        have hle : w k ≤ ∑ j ∈ s, w j * z j ⟨i, ⟨ξ i, hPmem ξ hξP i⟩⟩ :=
          (by rw [hpos, mul_one] : w k = w k * z k ⟨i, ⟨ξ i, hPmem ξ hξP i⟩⟩).symm ▸ Finset.single_le_sum hnn hks.1
        have hcs := congrFun hlc ⟨i, ⟨ξ i, hPmem ξ hξP i⟩⟩
        simp only [Finset.centerMass, hw1, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          zeroPadEmbed_apply, hnot, ↓reduceDIte] at hcs; linarith [hks.2]
      exact ⟨ξ, (hPsub ξ hξ').mpr hξP, by ext ⟨i, ⟨ω, hω⟩⟩; exact congrFun hzeq ⟨i, ⟨ω, hsub i hω⟩⟩⟩
    have hcm : s'.centerMass w z' = y := by
      ext ⟨i, ⟨ω, hω⟩⟩
      simp only [Finset.centerMass, hs'_sum, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z']
      have h0 : ∑ k ∈ s.filter (fun k => ¬(0 < w k)), w k * z k ⟨i, ⟨ω, hsub i hω⟩⟩ = 0 :=
        Finset.sum_eq_zero fun k hk =>
          let hks := Finset.mem_filter.mp hk; by rw [le_antisymm (not_lt.mp hks.2) (hw0 k hks.1), zero_mul]
      have hcs := congrFun hlc ⟨i, ⟨ω, hsub i hω⟩⟩
      simp only [Finset.centerMass, hw1, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        zeroPadEmbed_apply, hω, ↓reduceDIte] at hcs
      linarith [Finset.sum_filter_add_sum_filter_not s (fun k => 0 < w k) (fun k => w k * z k ⟨i, ⟨ω, hsub i hω⟩⟩)]
    rw [← hcm]; exact Finset.centerMass_mem_convexHull s' (fun k hk => (Finset.mem_filter.mp hk).2.le)
      (by rw [hs'_sum]; norm_num) hz'mem

/-- **Remark 7.7 (Restriction to Sub-Block Faces):** Zeroing coordinates outside `B'.blocks i ⊆ B.blocks i`
cuts out a face of `rankRelax r B` canonically identified with `rankRelax r B'` via `zeroPadEmbed`. -/
theorem rem_7_7_rankRelax_face (r : ℕ) {d n : ℕ} {B' B : BlockConfig d n}
    (hsub : ∀ i, B'.blocks i ⊆ B.blocks i) :
    (∀ y : BVec B', y ∈ rankRelax r B' ↔ zeroPadEmbed hsub y ∈ rankRelax r B) ∧
    {x ∈ rankRelax r B | ∀ c : BCoord B, c.2.1 ∉ B'.blocks c.1 → x c = 0} = zeroPadEmbed hsub '' rankRelax r B' := by
  have hiff : ∀ y : BVec B', y ∈ rankRelax r B' ↔ zeroPadEmbed hsub y ∈ rankRelax r B := fun y => by
    simp only [rankRelax, Set.mem_iInter]; refine forall_congr' fun φ => and_congr ?_ ?_
    · exact zeroPadEmbed_mem_conv_iff hsub _ _ (fun _ h => ⟨fun _ i => hsub i (h i), fun _ => h⟩)
        (fun _ h => h) (fun _ h => h) y
    · have hsm : ∀ i, (B'.map φ).blocks i ⊆ (B.map φ).blocks i := fun i => Finset.image_subset_image (hsub i)
      have hind : inducedPhi φ B (zeroPadEmbed hsub y) = zeroPadEmbed hsm (inducedPhi φ B' y) := by
        ext ⟨i, ⟨ω', _⟩⟩; rw [inducedPhi_apply, zeroPadEmbed_apply]; simp_rw [bEval_zeroPadEmbed]
        by_cases hm : ω' ∈ (B'.blocks i).image φ
        · have hm' : ω' ∈ (B'.map φ).blocks i := hm; simp only [hm', ↓reduceDIte, inducedPhi_apply]
          exact (Finset.sum_subset (hsub i) fun w _ hnot => by simp [bEval, hnot]).symm
        · have hm' : ω' ∉ (B'.map φ).blocks i := hm; simp only [hm', ↓reduceDIte]
          exact Finset.sum_eq_zero fun w _ => by
            by_cases h1 : φ w = ω'
            · simp [h1, bEval, show w ∉ B'.blocks i from fun hw => hm (Finset.mem_image.mpr ⟨w, hw, h1⟩)]
            · simp [h1]
      rw [hind]; exact zeroPadEmbed_mem_conv_iff hsm (CT (B'.map φ)) (CT (B.map φ))
        (fun _ h' => ⟨fun h => ⟨fun i => hsm i (h' i), h.2⟩, fun h => ⟨h', h.2⟩⟩)
        (fun _ h => h.1) (fun _ h => h.1) _
  refine ⟨hiff, ?_⟩; ext x
  refine ⟨fun ⟨hx, hzero⟩ => ?_, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨(hiff y).mp hy,
    fun ⟨i, ⟨ω, hω⟩⟩ hc => by rw [zeroPadEmbed_apply]; simp [hc]⟩⟩
  let y : BVec B' := fun c => x ⟨c.1, ⟨c.2.1, hsub c.1 c.2.2⟩⟩
  have hyz : zeroPadEmbed hsub y = x := by
    ext ⟨i, ⟨ω, hω⟩⟩; rw [zeroPadEmbed_apply]
    by_cases hm : ω ∈ B'.blocks i
    · simp [hm, y]
    · simp [hm, (hzero ⟨i, ⟨ω, hω⟩⟩ hm).symm]
  exact ⟨y, (hiff y).mpr (hyz ▸ hx), hyz⟩

/-- **Corollary 7.8 (`RP₁(B) = LOS(B)`):** Rank-1 relaxation equals the linear odd-set polytope. -/
theorem cor_7_8_rankRelax_one_eq_los {d n : ℕ} (B : BlockConfig d n) : rankRelax 1 B = losPolytope B := by
  ext x; simp only [rankRelax, Set.mem_iInter, losPolytope, Set.mem_ofPred_eq]; constructor
  · intro hx; refine ⟨(hx (phiOfVec 0)).1, fun η I hη hI => ?_⟩
    have hm := hx (phiOfVec η); rw [(ex_7_2_linear_form_los B).2.2 η hη] at hm; exact hm.2 I hI
  · rintro ⟨hTP, hlos⟩ φ; rw [(ex_7_2_linear_form_los B).1 φ]
    by_cases hη : f2Dual φ (fun _ => 1) = 0
    · rw [hη, (ex_7_2_linear_form_los B).2.1]; exact hTP
    · rw [(ex_7_2_linear_form_los B).2.2 _ hη]; exact ⟨hTP, fun I hI => hlos _ I hη hI⟩

/-- **Theorem 7.9 (`RP₂(B) = RP₁(B) = LOS(B)`):** Adding rank-2 projections yields no tighter
relaxation than rank-1 projections. -/
theorem thm_7_9_rankRelax_two_eq_one {d n : ℕ} (B : BlockConfig d n) :
    rankRelax 2 B = losPolytope B ∧ rankRelax 2 B = rankRelax 1 B := by
  have h21 : rankRelax 2 B ⊆ rankRelax 1 B := (rem_7_4_rankRelax_chain B).2.1 1 2 (by decide)
  have h12 : losPolytope B ⊆ rankRelax 2 B := fun x hx => Set.mem_iInter.mpr fun φ => by
    have hc := Fintype.card_le_of_injective (Subtype.val : (B.map φ).ambientSpan → F2Vec 2) Subtype.coe_injective
    rw [card_ambientSpan, f2Vec_card] at hc
    have hrank : (B.map φ).rank ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
    refine ⟨hx.1, ?_⟩; rw [thm_5_3_rank_two_ctp_eq_los (B.map φ) hrank]; exact inducedPhi_maps_losPolytope φ B hx
  have hEq := Set.Subset.antisymm (h21.trans (le_of_eq (cor_7_8_rankRelax_one_eq_los B))) h12
  exact ⟨hEq, hEq.trans (cor_7_8_rankRelax_one_eq_los B).symm⟩

private lemma fullVecEquiv_preserves (d n : ℕ) (x : BVec (fullBlockConfig d n)) :
    (x ∈ TP (fullBlockConfig d n) ↔ fullVecEquiv d n x ∈ fullTP d n) ∧
    (x ∈ CTP (fullBlockConfig d n) ↔ fullVecEquiv d n x ∈ fullCTP d n) ∧
    (x ∈ losPolytope (fullBlockConfig d n) ↔ fullVecEquiv d n x ∈ fullLosPolytope d n) := by
  have hbv : ∀ y i ω, bEval (fullBlockConfig d n) y i ω = y ⟨i, ⟨ω, Finset.mem_univ _⟩⟩ := fun _ _ _ => by
    simp [bEval, fullBlockConfig]
  have himg_tp : fullVecEquiv d n '' TP (fullBlockConfig d n) = fullTP d n := by
    ext xf; rw [tp_eq_hrep, fullTP_eq_hrep]; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, ⟨h0, h1⟩, hy⟩ => hy ▸ ⟨fun i ω => h0 ⟨i, ⟨ω, Finset.mem_univ _⟩⟩, fun i => ?_⟩,
      fun ⟨h0, h1⟩ => ⟨(fullVecEquiv d n).symm xf, ⟨fun c => h0 c.1 c.2.1, fun i => ?_⟩, by simp⟩⟩
    · have hi := h1 i; simp_rw [hbv] at hi; exact hi
    · simp_rw [hbv]; change (∑ ω : F2Vec d, xf i ω) = 1; exact h1 i
  have himg_ctp : fullVecEquiv d n '' CTP (fullBlockConfig d n) = fullCTP d n := by
    change (fullVecEquiv d n).toAffineMap '' _ = _
    rw [CTP, fullCTP, (fullVecEquiv d n).toAffineMap.image_convexHull]; congr 1; ext xf
    exact ⟨fun ⟨_, ⟨ξ, hξ, ha⟩, hEq⟩ => ⟨ξ, hξ.2, hEq ▸ congrArg (fullVecEquiv d n) ha⟩,
      fun ⟨ξ, hξ, hEq⟩ => ⟨incidenceVec _ ξ, ⟨ξ, ⟨fun _ => Finset.mem_univ _, hξ⟩, rfl⟩, hEq⟩⟩
  have hlos_eq : ∀ η I, losEvalB (fullBlockConfig d n) η I x = losEval η I (fullVecEquiv d n x) := fun η I => by
    unfold losEvalB losEval; simp_rw [hbv]; simp [fullBlockConfig]; rfl
  exact ⟨by rw [← himg_tp]; exact (fullVecEquiv d n).injective.mem_set_image.symm,
    by rw [← himg_ctp]; exact (fullVecEquiv d n).injective.mem_set_image.symm,
    ⟨fun ⟨h1, h2⟩ => ⟨himg_tp ▸ Set.mem_image_of_mem _ h1, fun η I hη hI => by rw [← hlos_eq]; exact h2 η I hη hI⟩,
     fun ⟨h1, h2⟩ => ⟨((fullVecEquiv d n).injective.mem_set_image).mp (himg_tp.symm ▸ h1),
       fun η I hη hI => by rw [hlos_eq]; exact h2 η I hη hI⟩⟩⟩

/-- **Remark 7.10 (`d ≥ 3, n ≥ 3` Separation):** Rank-3 relaxation strictly tightens `RP₂` on
`fullBlockConfig d n` for all `d ≥ 3, n ≥ 3`, and equals `fullCTP 3 n` when `d = 3`. -/
theorem rem_7_10_rankRelax_three_strict {d n : ℕ} (hd : 3 ≤ d) (hn : 3 ≤ n) :
    rankRelax 3 (fullBlockConfig d n) ⊂ rankRelax 2 (fullBlockConfig d n) ∧
    fullCTP 3 n = (fullVecEquiv 3 n) '' rankRelax 3 (fullBlockConfig 3 n) := by
  let B3 := fullBlockConfig 3 n; let Bd := fullBlockConfig d n
  let ι3 := f2Pad hd; let π3 := f2Trunc hd; let Bι := B3.map ι3
  have hsub : ∀ i, Bι.blocks i ⊆ Bd.blocks i := fun _ => Finset.subset_univ _
  let x3 : BVec B3 := (fullVecEquiv 3 n).symm (prop54Witness 3 n le_rfl hn)
  have hx3_los : x3 ∈ losPolytope B3 :=
    ((fullVecEquiv_preserves 3 n x3).2.2).mpr (by simpa [x3] using prop54Witness_mem_fullLos le_rfl hn)
  let y0 := inducedPhi ι3 B3 x3; let xd : BVec Bd := zeroPadEmbed hsub y0
  have hxd_los : xd ∈ losPolytope Bd := by
    have h1 := inducedPhi_maps_losPolytope ι3 B3 hx3_los
    refine ⟨(zeroPadEmbed_mem_conv_iff hsub {ξ | ∀ i, ξ i ∈ Bι.blocks i} {ξ | ∀ i, ξ i ∈ Bd.blocks i}
      (fun _ h => ⟨fun _ _ => Finset.mem_univ _, fun _ => h⟩) (fun _ h => h) (fun _ h => h) _).mp h1.1,
      fun η I hη hI => ?_⟩
    have hterm : ∀ i (P : F2Vec d → Prop) [DecidablePred P], (∑ ω ∈ Bd.blocks i, if P ω then bEval Bd xd i ω else 0) =
          ∑ ω ∈ Bι.blocks i, if P ω then bEval Bι y0 i ω else 0 := fun i P _ => by
      simp_rw [show ∀ ω, bEval Bd xd i ω = bEval Bι y0 i ω from fun ω => bEval_zeroPadEmbed hsub y0 i ω]
      exact (Finset.sum_subset (hsub i) fun w _ hw => by simp [bEval, hw]).symm
    have hlos_eq : losEvalB Bd η I xd = losEvalB Bι η I y0 := by
      unfold losEvalB; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => hterm i _)
        (Finset.sum_congr rfl fun i _ => hterm i _)
    rw [hlos_eq]; exact h1.2 η I hη hI
  have hπeq : ∀ u : F2Vec 3, π3 (ι3 u) = u := fun u => funext fun q => by simp [π3, ι3, f2Trunc, f2Pad_apply, q.isLt]
  have hmapπ : Bd.map π3 = B3 := by
    ext i ω3; simp only [BlockConfig.map, Bd, B3, fullBlockConfig, Finset.mem_image, Finset.mem_univ,
      true_and, iff_true]; exact ⟨ι3 ω3, hπeq ω3⟩
  have hxd_not3 : xd ∉ rankRelax 3 Bd := fun hmem => by
    have hφ := (Set.mem_iInter.mp hmem π3).2
    rw [← (blockCongrEquiv_preserves hmapπ (inducedPhi π3 Bd xd)).1] at hφ
    have hrec : blockCongrEquiv hmapπ (inducedPhi π3 Bd xd) = x3 := by
      ext ⟨i, ⟨ω3, hω3⟩⟩; change inducedPhi π3 Bd xd ⟨i, ⟨ω3, _⟩⟩ = x3 ⟨i, ⟨ω3, hω3⟩⟩
      rw [inducedPhi_apply]; dsimp only [xd]; simp_rw [bEval_zeroPadEmbed hsub y0 i]; rw [Finset.sum_eq_single (ι3 ω3)]
      · have hmι : ι3 ω3 ∈ Bι.blocks i := Finset.mem_image_of_mem ι3 hω3
        simp only [hπeq, ↓reduceIte, bEval, hmι, ↓reduceDIte, y0]; rw [inducedPhi_apply, Finset.sum_eq_single ω3]
        · simp [bEval, hω3]
        · intro u _ hne; have hi : ι3 u ≠ ι3 ω3 := fun h => hne (by rw [← hπeq u, h, hπeq]); simp [hi]
        · intro hnot; exact absurd hω3 hnot
      · intro ω _ hne; by_cases h1 : π3 ω = ω3
        · by_cases hw : ω ∈ Bι.blocks i
          · rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; exact absurd (congrArg ι3 ((hπeq u).symm.trans h1)) hne
          · simp [h1, bEval, hw]
        · simp [h1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hrec, (fullVecEquiv_preserves 3 n x3).2.1] at hφ
    exact prop54Witness_not_mem_fullCTP le_rfl hn (by simpa [x3] using hφ)
  have hrk3 : B3.rank ≤ 3 := by
    have hc := Fintype.card_le_of_injective (Subtype.val : B3.ambientSpan → F2Vec 3) Subtype.coe_injective
    rw [card_ambientSpan, f2Vec_card] at hc; exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  refine ⟨⟨(rem_7_4_rankRelax_chain Bd).2.1 2 3 (by decide),
    fun h => hxd_not3 (h ((thm_7_9_rankRelax_two_eq_one Bd).1.symm ▸ hxd_los))⟩, ?_⟩
  rw [(rem_7_4_rankRelax_chain B3).2.2.2 3 hrk3]; change fullCTP 3 n = (fullVecEquiv 3 n).toAffineMap '' _
  rw [CTP, fullCTP, (fullVecEquiv 3 n).toAffineMap.image_convexHull]; congr 1; ext xf
  exact ⟨fun ⟨ξ, hξ, hEq⟩ => ⟨incidenceVec _ ξ, ⟨ξ, ⟨fun _ => Finset.mem_univ _, hξ⟩, rfl⟩, hEq⟩,
    fun ⟨_, ⟨ξ, hξ, ha⟩, hEq⟩ => ⟨ξ, hξ.2, hEq ▸ congrArg (fullVecEquiv 3 n) ha⟩⟩

private lemma rat_lin_eq_sum {M : ℕ} {K : Type*} (T : (Fin M → ℚ) →ₗ[ℚ] (K → ℚ)) (z : Fin M → ℚ) (j : K) :
    T z j = ∑ c : Fin M, T (Pi.single c 1) j * z c := by
  have hz : z = ∑ c : Fin M, z c • Pi.single c (1 : ℚ) := by ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Remark 7.12 (Explicit `FLX` Extended Formulation of `RP_r(B)`):** Coupled product of `TP(B)`
and `thm_6_1_flx` flow systems over `F2Vec d →ₗ F2Vec (min r d)`. -/
theorem rem_7_12_full_rankRelax_ext_form (r : ℕ) {d n : ℕ} (B : BlockConfig d n) :
    ∃ (M : ℕ) (Q : Set (Fin M → ℚ)), IsProjExt ((toFinVec B) '' rankRelax r B) Q ∧
      IsRationalPolyhedron Q ∧
      M ≤ B.size + Fintype.card (F2Vec d →ₗ[ZMod 2] F2Vec (min r d)) * (2 ^ (min r d) * B.size) := by
  classical
  let Φ := F2Vec d →ₗ[ZMod 2] F2Vec (min r d); let M0 := 2 ^ min r d * B.size
  choose m hrest using fun φ : Φ => thm_6_1_flx (B.map φ)
  choose Qφ hrest2 using hrest; choose πφ hπφ using fun φ => (hrest2 φ).1
  have hm_le : ∀ φ : Φ, m φ ≤ M0 := fun φ => by
    have hc := Fintype.card_le_of_injective
      (Subtype.val : (B.map φ).ambientSpan → F2Vec (min r d)) Subtype.coe_injective
    rw [card_ambientSpan, f2Vec_card] at hc
    exact (hrest2 φ).2.2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc)) (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  let M := B.size + Fintype.card Φ * M0; let eΦ := Fintype.equivFin Φ
  let eM : Fin B.size ⊕ (Fin (Fintype.card Φ) × Fin M0) ≃ Fin M :=
    (Equiv.sumCongr (Equiv.refl _) (@finProdFinEquiv (Fintype.card Φ) M0)).trans finSumFinEquiv
  let split : (Fin M → ℚ) →ₗ[ℚ] (Fin B.size → ℚ) × (Φ → Fin M0 → ℚ) :=
    { toFun := fun z => (fun c => z (eM (Sum.inl c)), fun φ j => z (eM (Sum.inr (eΦ φ, j))))
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let join : (Fin B.size → ℚ) × (Φ → Fin M0 → ℚ) →ₗ[ℚ] (Fin M → ℚ) :=
    { toFun := fun p c => match eM.symm c with | Sum.inl i => p.1 i | Sum.inr jk => p.2 (eΦ.symm jk.1) jk.2
      map_add' := fun _ _ => by ext c; dsimp; cases eM.symm c <;> rfl
      map_smul' := fun _ _ => by ext c; dsimp; cases eM.symm c <;> rfl }
  have hsj : ∀ p, split (join p) = p := fun ⟨_, _⟩ => by ext c <;> simp [split, join]
  let projX : (Fin M → ℚ) →ₗ[ℚ] (Fin B.size → ℚ) := (LinearMap.fst ℚ _ _).comp split
  let projF : ∀ φ : Φ, (Fin M → ℚ) →ₗ[ℚ] (Fin (m φ) → ℚ) := fun φ =>
    { toFun := fun z j => (split z).2 φ ⟨j.val, lt_of_lt_of_le j.isLt (hm_le φ)⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Lφ : ∀ φ : Φ, (Fin M → ℚ) →ₗ[ℚ] BVec (B.map φ) :=
    fun φ => (inducedPhi φ B).comp ((toFinVec B).symm.toLinearMap.comp projX)
  let Q : Set (Fin M → ℚ) := {z | projX z ∈ (toFinVec B) '' TP B ∧
    (∀ φ : Φ, projF φ z ∈ Qφ φ) ∧ ∀ φ : Φ, Lφ φ z = πφ φ (projF φ z)}
  have hQ_poly : IsRationalPolyhedron Q := by
    let Tφ : ∀ φ : Φ, (Fin M → ℚ) →ₗ[ℚ] BVec (B.map φ) := fun φ => Lφ φ - (πφ φ).linear.comp (projF φ)
    have hEqQ : Q = ⋂ s : Fin 3, match s with
        | 0 => projX ⁻¹' ((toFinVec B) '' TP B) | 1 => ⋂ φ : Φ, (projF φ) ⁻¹' Qφ φ
        | 2 => {z : Fin M → ℚ | (∀ _ : Empty, ∑ c, (0 : ℚ) * z c ≤ 0) ∧
            ∀ p : Σ φ : Φ, BCoord (B.map φ), ∑ c, (Tφ p.1 (Pi.single c 1) p.2) * z c = (πφ p.1 0) p.2} := by
      ext z; simp only [Set.mem_iInter, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, true_and, Q, Set.mem_ofPred_eq, Set.mem_preimage]
      refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun heq ⟨φ, j⟩ => ?_, fun heq φ => by
        ext j; have hj := heq ⟨φ, j⟩; rw [← rat_lin_eq_sum (Tφ φ) z j] at hj
        have haff := congrFun ((πφ φ).map_vadd 0 (projF φ z)) j
        simp only [vadd_eq_add, add_zero, Pi.add_apply] at haff; dsimp [Tφ] at hj; linarith⟩)
      rw [← rat_lin_eq_sum (Tφ φ) z j]; dsimp [Tφ]; rw [heq φ]
      have haff := congrFun ((πφ φ).map_vadd 0 (projF φ z)) j
      simp only [vadd_eq_add, add_zero, Pi.add_apply] at haff; linarith
    rw [hEqQ]; refine isRationalPolyhedron_fin_inter _ fun s => ?_; fin_cases s
    · exact isRationalPolyhedron_preimage_linear projX (isRationalPolyhedron_conv_set B {ξ | ∀ i, ξ i ∈ B.blocks i})
    · exact isRationalPolyhedron_fin_inter _ fun φ => isRationalPolyhedron_preimage_linear (projF φ) (hrest2 φ).2.1
    · exact isRationalPolyhedron_of_eq_and_le _ _ _ _
  refine ⟨M, Q, ⟨projX.toAffineMap, ?_⟩, hQ_poly, le_rfl⟩
  ext w; refine ⟨fun ⟨z, ⟨⟨x, hxTP, hxw⟩, hzQ, hzeq⟩, hzw⟩ => ⟨x, ?_, hzw ▸ hxw⟩, fun ⟨x, hx, hwx⟩ => ?_⟩
  · rw [(prop_7_6_rankRelax_fin r B).1, rankRelax, Set.mem_iInter]; intro φ; refine ⟨hxTP, ?_⟩
    have hL : inducedPhi φ B x = Lφ φ z := by dsimp [Lφ]; rw [← hxw]; simp
    rw [hL, hzeq φ, ← hπφ φ]; exact ⟨projF φ z, hzQ φ, rfl⟩
  · rw [(prop_7_6_rankRelax_fin r B).1, rankRelax] at hx
    choose q hqQ hqπ using fun φ : Φ => ((hπφ φ) ▸ (Set.mem_iInter.mp hx φ).2)
    let f : Φ → Fin M0 → ℚ := fun φ j => if hj : j.val < m φ then q φ ⟨j.val, hj⟩ else 0
    let z := join (toFinVec B x, f)
    have hpx : projX z = toFinVec B x := by dsimp [projX, z]; rw [hsj]
    have hpf : ∀ φ : Φ, projF φ z = q φ := fun φ => by ext j; dsimp [projF, z]; rw [hsj]; simp [f, j.isLt]
    refine ⟨z, ⟨⟨x, (Set.mem_iInter.mp hx 0).1, hpx.symm⟩, fun φ => by rw [hpf φ]; exact hqQ φ,
      fun φ => by dsimp [Lφ]; rw [hpx, hpf φ]; simp [hqπ φ]⟩, hpx.trans hwx⟩

/-- Validity of `∑ c, a c * x c ≤ β` on the rank-`r` relaxation `rankRelax r B`. -/
def HasCTRankValid {d n : ℕ} (B : BlockConfig d n) (a : BVec B) (β : ℚ) (r : ℕ) : Prop :=
  ∀ x ∈ rankRelax r B, (∑ c : BCoord B, a c * x c) ≤ β

/-- Exact `CT`-rank `r`: valid on `rankRelax r B`, and either `r = 0` or invalid on `rankRelax (r - 1) B`. -/
def HasCTRank {d n : ℕ} (B : BlockConfig d n) (a : BVec B) (β : ℚ) (r : ℕ) : Prop :=
  HasCTRankValid B a β r ∧ (r = 0 ∨ ¬ HasCTRankValid B a β (r - 1))

/-- Predicate asserting `∑ c, a c * x c - β` equals a positive multiple of `1 - losEvalB B η I x`
modulo the transversal block-sum equations `∑_{ω ∈ B_i} x_{i,ω} = 1`. -/
def IsLOSCut {d n : ℕ} (B : BlockConfig d n) (a : BVec B) (β : ℚ) : Prop :=
  ∃ (c : ℚ) (η : F2Vec d) (I : Finset (Fin n)) (μ : Fin n → ℚ), 0 < c ∧ η ≠ 0 ∧ Odd I.card ∧
    ∀ x : BVec B, (∑ coord : BCoord B, a coord * x coord - β) =
      c * (1 - losEvalB B η I x) + ∑ i : Fin n, μ i * ((∑ ω : B.blocks i, x ⟨i, ω⟩) - 1)

/-- Lifts a reduced-space vector `a : Fin (ctpRedDim d n) → ℚ` to `BVec (fullBlockConfig d n)`
supported on `ω ≠ 0`. -/
noncomputable def redToBVec {d n : ℕ} (a : Fin (ctpRedDim d n) → ℚ) : BVec (fullBlockConfig d n) :=
  (fullVecEquiv d n).symm (fun i ω => if h : ω = 0 then 0 else a (redCoordEquiv d n (i, ⟨ω, h⟩)))

private lemma dot_redProj_eq_sum_redToBVec {d n : ℕ} (a : Fin (ctpRedDim d n) → ℚ)
    (x : BVec (fullBlockConfig d n)) :
    dot a (redProj d n (fullVecEquiv d n x)) = ∑ c : BCoord (fullBlockConfig d n), redToBVec a c * x c := by
  classical
  have h1 : dot a (redProj d n (fullVecEquiv d n x)) =
      ∑ p : Fin n × NonZeroF2 d, a (redCoordEquiv d n p) * fullVecEquiv d n x p.1 p.2.1 := by
    unfold dot; rw [← Equiv.sum_comp (redCoordEquiv d n)]; exact Finset.sum_congr rfl fun _ _ => by simp [redProj]
  have h2 : ∑ c : BCoord (fullBlockConfig d n), redToBVec a c * x c = ∑ i : Fin n, ∑ ω : F2Vec d,
      (if h : ω = 0 then 0 else a (redCoordEquiv d n (i, ⟨ω, h⟩))) * fullVecEquiv d n x i ω := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv
      (Equiv.ofBijective (fun ω : (fullBlockConfig d n).blocks i => ω.1)
        ⟨Subtype.val_injective, fun ω => ⟨⟨ω, Finset.mem_univ _⟩, rfl⟩⟩) _ _ (fun _ => rfl)
  rw [h1, h2, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun ω : F2Vec d => (if h : ω = 0 then 0 else a (redCoordEquiv d n (i, ⟨ω, h⟩))) * fullVecEquiv d n x i ω) 0]
  simp only [↓reduceDIte, zero_mul, zero_add]; exact Finset.sum_congr rfl fun ω' _ => by simp [ω'.2]

private lemma aff_hyperplane_eq_scale {D : ℕ} (hD : 1 ≤ D) (v : Fin D → Fin D → ℚ)
    (hv : AffineIndependent ℚ v) (a g : Fin D → ℚ) (β δ : ℚ)
    (hva : ∀ j, a ⬝ᵥ v j = β) (hvg : ∀ j, g ⬝ᵥ v j = δ) (z : Fin D → ℚ) (hz : a ⬝ᵥ z < β) :
    ∀ u : Fin D → ℚ, g ⬝ᵥ u - δ = ((g ⬝ᵥ z - δ) / (a ⬝ᵥ z - β)) * (a ⬝ᵥ u - β) := by
  classical
  let j0 : Fin D := ⟨0, hD⟩; let b : Fin D → Fin D → ℚ := fun k => if k = j0 then z - v j0 else v k - v j0
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c j0 = 0 := by
      have hsum : a ⬝ᵥ (∑ k : Fin D, c k • b k) = c j0 * (a ⬝ᵥ z - β) := by
        simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        rw [Finset.sum_eq_single j0] <;> simp +contextual [b, dotProduct_sub, hva]
      exact (mul_eq_zero.mp (hsum.symm.trans (by rw [hc, dotProduct_zero]))).resolve_right (by linarith)
    have hli_sub := Fintype.linearIndependent_iff.mp ((affineIndependent_iff_linearIndependent_vsub ℚ v j0).mp hv)
    have hrest : (∑ k : {k : Fin D // k ≠ j0}, c k.1 • (v k.1 -ᵥ v j0)) = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun k => c k • b k) j0, hc0, zero_smul, zero_add] at hc
      rw [← hc]; exact Finset.sum_congr rfl fun k _ => by simp [b, k.2, vsub_eq_sub]
    intro k; by_cases hk : k = j0
    · subst hk; exact hc0
    · exact hli_sub (fun k => c k.1) hrest ⟨k, hk⟩
  let M : Matrix (Fin D) (Fin D) ℚ := Matrix.of b
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr ((PY84DPFacets.linearIndependent_iff_det_ne_zero b).mp hli)
  let t := (g ⬝ᵥ z - δ) / (a ⬝ᵥ z - β)
  have hmul : M *ᵥ (g - t • a) = 0 := funext fun k => by
    change b k ⬝ᵥ (g - t • a) = 0; rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    by_cases hk : k = j0
    · subst hk; have hnz : a ⬝ᵥ z - β ≠ 0 := by linarith
      simp only [b, ↓reduceIte, dotProduct_sub, hva j0, hvg j0, t]; field_simp; ring
    · simp [b, hk, dotProduct_sub, hva k, hva j0, hvg k, hvg j0]
  have hgt : g - t • a = 0 := by
    have h := congrArg (M⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  intro u; have hg : g = t • a := sub_eq_zero.mp hgt
  have hδ : δ = t * β := by rw [← hvg j0, hg, smul_dotProduct, smul_eq_mul, hva j0]
  change g ⬝ᵥ u - δ = t * (a ⬝ᵥ u - β); rw [hg, hδ, smul_dotProduct, smul_eq_mul]; ring

/-- **Repaired Corollary 7.13 (Guarded `fullBlockConfig` Facet Characterization):** For `1 ≤ d`,
`3 ≤ n`, `¬(d = 1 ∧ n = 3)`, nonnegativity gives `CT`-rank-`0` facets of `ctpRedVerts d n`, and
`CT`-rank-`1` facets of `ctpRedVerts d n` coincide with positive multiples of LOS cuts. -/
theorem cor_7_13_fullBlock_facet {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) (hdn : ¬(d = 1 ∧ n = 3)) :
    (∀ (i0 : Fin n) (ω0 : F2Vec d),
      IsFacet (ctpRedVerts d n) (redIneqVec d n (nonnegFullVec i0 ω0)) (redIneqRhs n (nonnegFullVec i0 ω0) 0) ∧
      HasCTRank (fullBlockConfig d n) (redToBVec (redIneqVec d n (nonnegFullVec i0 ω0)))
        (redIneqRhs n (nonnegFullVec i0 ω0) 0) 0) ∧
    (∀ (a : Fin (ctpRedDim d n) → ℚ) (β : ℚ),
      (IsFacet (ctpRedVerts d n) a β ∧ HasCTRank (fullBlockConfig d n) (redToBVec a) β 1) ↔
      ∃ (c : ℚ) (η : F2Vec d) (I : Finset (Fin n)), 0 < c ∧ η ≠ 0 ∧ Odd I.card ∧
        a = c • redIneqVec d n (losVec η I) ∧ β = c * redIneqRhs n (losVec η I) 1) := by
  classical
  let B := fullBlockConfig d n
  have hlift_dot : ∀ (f : FullVec d n) (γ : ℚ) (y : Fin (ctpRedDim d n) → ℚ),
      dot (redIneqVec d n f) y - redIneqRhs n f γ = γ - ∑ i : Fin n, ∑ ω : F2Vec d, f i ω * redLift d n y i ω := by
    intro f γ y; unfold dot redIneqVec redIneqRhs; rw [← Equiv.sum_comp (redCoordEquiv d n), Fintype.sum_prod_type]
    have hsum : ∀ i, ∑ ω : F2Vec d, f i ω * redLift d n y i ω =
        f i 0 - ∑ ω' : NonZeroF2 d, (f i 0 - f i ω'.1) * y (redCoordEquiv d n (i, ω')) := fun i => by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun ω => f i ω * redLift d n y i ω) (0 : F2Vec d)]
      have h0 : redLift d n y i 0 = 1 - ∑ ω' : NonZeroF2 d, y (redCoordEquiv d n (i, ω')) := by simp [redLift]
      have hne : ∑ ω' : NonZeroF2 d, f i ω'.1 * redLift d n y i ω'.1 =
          ∑ ω' : NonZeroF2 d, f i ω'.1 * y (redCoordEquiv d n (i, ω')) :=
        Finset.sum_congr rfl fun ω' _ => by simp [redLift, ω'.2]
      have hsub : ∑ ω' : NonZeroF2 d, (f i 0 - f i ω'.1) * y (redCoordEquiv d n (i, ω')) =
          (∑ ω' : NonZeroF2 d, f i 0 * y (redCoordEquiv d n (i, ω'))) -
            ∑ ω' : NonZeroF2 d, f i ω'.1 * y (redCoordEquiv d n (i, ω')) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h0, hne, hsub, mul_sub, mul_one, Finset.mul_sum]; ring
    simp_rw [hsum, Equiv.symm_apply_apply]; rw [Finset.sum_sub_distrib]; ring
  have hlos_scale : ∀ (c : ℚ) η I xf, (c • redIneqVec d n (losVec η I)) ⬝ᵥ redProj d n xf -
      c * redIneqRhs n (losVec η I) 1 = c * (1 - losEval η I (redLift d n (redProj d n xf))) := fun c η I xf => by
    have hsc : (c • redIneqVec d n (losVec η I)) ⬝ᵥ redProj d n xf =
        c * dot (redIneqVec d n (losVec η I)) (redProj d n xf) := by
      simp only [dot, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hsc, show c * dot (redIneqVec d n (losVec η I)) (redProj d n xf) - c * redIneqRhs n (losVec η I) 1 =
        c * (dot (redIneqVec d n (losVec η I)) (redProj d n xf) - redIneqRhs n (losVec η I) 1) from by ring,
      hlift_dot, losEval_eq_sum_losVec]
  refine ⟨fun i0 ω0 => ⟨(thm_4_4_3_nonneg_isFacet hd hn hdn i0 ω0).1, ⟨fun x hx => ?_, Or.inl rfl⟩⟩,
    fun a β => ⟨?_, ?_⟩⟩
  · have hxf := ((fullVecEquiv_preserves d n x).1).mp ((rem_7_4_rankRelax_chain B).2.2.1 ▸ hx)
    rw [fullTP_eq_hrep] at hxf
    have hsum : ∑ i, ∑ ω, nonnegFullVec i0 ω0 i ω * fullVecEquiv d n x i ω = fullVecEquiv d n x i0 ω0 := by
      rw [Finset.sum_eq_single i0] <;> simp +contextual [nonnegFullVec]
    rw [← dot_redProj_eq_sum_redToBVec, ← sub_nonpos, hlift_dot, redLift_redProj hxf.2, hsum, zero_sub, neg_nonpos]
    exact hxf.1 i0 ω0
  · rintro ⟨⟨_, ⟨z, hzV, hza⟩, v, hvV, hvaff⟩, ⟨hval1, hnot0⟩⟩
    have hnot0 := hnot0.resolve_left (by decide); let D := ctpRedDim d n
    let Row := Fin D ⊕ Fin n ⊕ {p : F2Vec d × Finset (Fin n) // p.1 ≠ 0 ∧ Odd p.2.card}
    let A : Matrix (Fin (Fintype.card Row)) (Fin D) ℚ := fun r => match (Fintype.equivFin Row).symm r with
      | Sum.inl c => -Pi.single c 1 | Sum.inr (Sum.inl i) => redIneqVec d n (nonnegFullVec i 0)
      | Sum.inr (Sum.inr p) => redIneqVec d n (losVec p.1.1 p.1.2)
    let b : Fin (Fintype.card Row) → ℚ := fun r => match (Fintype.equivFin Row).symm r with
      | Sum.inl _ => 0 | Sum.inr (Sum.inl i) => redIneqRhs (d := d) n (nonnegFullVec i 0) 0
      | Sum.inr (Sum.inr p) => redIneqRhs n (losVec p.1.1 p.1.2) 1
    have hsum_nn : ∀ (i0 : Fin n) (ω0 : F2Vec d) (xf : FullVec d n),
        ∑ i, ∑ ω, nonnegFullVec i0 ω0 i ω * xf i ω = xf i0 ω0 := fun i0 ω0 xf => by
      rw [Finset.sum_eq_single i0] <;> simp +contextual [nonnegFullVec]
    have hdp : ∀ u v : Fin D → ℚ, dot u v = u ⬝ᵥ v := fun _ _ => rfl
    have hAy_iff : ∀ y : Fin D → ℚ, A *ᵥ y ≤ b ↔ redLift d n y ∈ fullLosPolytope d n := fun y => by
      have hy1 : ∀ i, ∑ ω, redLift d n y i ω = 1 := fun i => by
        have hne : ∑ ω' : {ω : F2Vec d // ω ≠ 0}, redLift d n y i ω'.1 =
            ∑ ω' : NonZeroF2 d, y (redCoordEquiv d n (i, ω')) :=
          Finset.sum_congr rfl fun ω' _ => by simp [redLift, ω'.2]
        have h0 : redLift d n y i 0 = 1 - ∑ ω' : NonZeroF2 d, y (redCoordEquiv d n (i, ω')) := by simp [redLift]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : F2Vec d), hne, h0]; ring
      rw [fullLosPolytope, fullTP_eq_hrep]
      refine ⟨fun hA => ⟨⟨fun i ω => ?_, hy1⟩, fun η I hη hI => ?_⟩, fun ⟨⟨hTP0, _⟩, hlos⟩ r => ?_⟩
      · by_cases h0 : ω = 0
        · subst h0; have hr := hA (Fintype.equivFin Row (Sum.inr (Sum.inl i)))
          simp only [A, b, Matrix.mulVec, Equiv.symm_apply_apply] at hr
          rw [← hdp, ← sub_nonpos, hlift_dot, hsum_nn, zero_sub, neg_nonpos] at hr; exact hr
        · have hr := hA (Fintype.equivFin Row (Sum.inl (redCoordEquiv d n (i, ⟨ω, h0⟩))))
          simp only [A, b, Matrix.mulVec, Equiv.symm_apply_apply, neg_dotProduct, single_dotProduct, one_mul] at hr
          simpa [redLift, h0] using hr
      · have hr := hA (Fintype.equivFin Row (Sum.inr (Sum.inr ⟨⟨η, I⟩, hη, hI⟩)))
        simp only [A, b, Matrix.mulVec, Equiv.symm_apply_apply] at hr
        rw [← hdp, ← sub_nonpos, hlift_dot, ← losEval_eq_sum_losVec] at hr; linarith
      · change (A r) ⬝ᵥ y ≤ b r; cases h : (Fintype.equivFin Row).symm r with
        | inl c => let p := (redCoordEquiv d n).symm c; have hp := hTP0 p.1 p.2.1
                   have hpc : redCoordEquiv d n (p.1, ⟨p.2.1, p.2.2⟩) = c := by simp [p]
                   simp only [redLift, AffineMap.coe_mk, p.2.2, ↓reduceDIte, hpc] at hp
                   simp only [A, b, h, neg_dotProduct, single_dotProduct, one_mul]; exact neg_nonpos.mpr hp
        | inr p => cases p with
          | inl i => simp only [A, b, h]; rw [← hdp, ← sub_nonpos, hlift_dot, hsum_nn]; linarith [hTP0 i 0]
          | inr q => simp only [A, b, h]; rw [← hdp, ← sub_nonpos, hlift_dot, ← losEval_eq_sum_losVec]
                     linarith [hlos q.1.1 q.1.2 q.2.1 q.2.2]
    have hy0 : A *ᵥ (redProj d n (fullIncidenceVec (fun _ => 0))) ≤ b := (hAy_iff _).mpr (by
      rw [redLift_redProj (fun _ => by simp [fullIncidenceVec])]
      exact fullCTP_subset_fullLosPolytope d n (subset_convexHull ℚ _
        ⟨fun _ => 0, show ∑ _ : Fin n, (0 : F2Vec d) = 0 from Finset.sum_const_zero, rfl⟩))
    obtain ⟨lam, hlam_nn, hlam_eq, hlam_b⟩ := (farkas_affine_iff A b a β ⟨_, hy0⟩).mp fun y hy => by
      have hx1 : (fullVecEquiv d n).symm (redLift d n y) ∈ rankRelax 1 B := (cor_7_8_rankRelax_one_eq_los B).symm ▸
        ((fullVecEquiv_preserves d n _).2.2).mpr (by simpa using (hAy_iff y).mp hy)
      have hval_y := hval1 _ hx1
      rwa [← dot_redProj_eq_sum_redToBVec a _, (fullVecEquiv d n).apply_symm_apply, redProj_redLift] at hval_y
    have hmem_los : ∀ y ∈ ctpRedVerts d n, A *ᵥ y ≤ b := fun y hy => by
      rcases hy with ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
      rw [hAy_iff, redLift_redProj (fun _ => by simp [fullIncidenceVec])]
      exact fullCTP_subset_fullLosPolytope d n (subset_convexHull ℚ _ ⟨ξ, hξ, rfl⟩)
    have hD_pos : 1 ≤ D := by
      dsimp [D, ctpRedDim]; nlinarith [Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hd))]
    have htight : ∀ r, 0 < lam r → ∀ j : Fin D, (A r) ⬝ᵥ v j = b r := fun r hr j => by
      have hAj := hmem_los (v j) (hvV j).1
      have hsum : ∑ k, lam k * (b k - (A k) ⬝ᵥ v j) ≤ 0 := by
        have hvj : a ⬝ᵥ v j = β := (hvV j).2
        have h1 : ∑ k, lam k * ((A k) ⬝ᵥ v j) = a ⬝ᵥ v j := by
          rw [← hlam_eq]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [mul_sub, Finset.sum_sub_distrib]; change lam ⬝ᵥ b - _ ≤ 0; linarith
      have hle := Finset.single_le_sum (fun k _ => mul_nonneg (hlam_nn k) (sub_nonneg.mpr (hAj k))) (Finset.mem_univ r)
      have hz := le_antisymm (hle.trans hsum) (mul_nonneg (hlam_nn r) (sub_nonneg.mpr (hAj r)))
      exact (eq_of_sub_eq_zero ((mul_eq_zero.mp hz).resolve_left hr.ne')).symm
    have hex_los : ∃ p, 0 < lam (Fintype.equivFin Row (Sum.inr (Sum.inr p))) := by
      by_contra hno; push Not at hno; apply hnot0; intro x hx0
      have hxf := ((fullVecEquiv_preserves d n x).1).mp ((rem_7_4_rankRelax_chain B).2.2.1 ▸ hx0)
      rw [fullTP_eq_hrep] at hxf; let y := redProj d n (fullVecEquiv d n x)
      have hdot_le : a ⬝ᵥ y ≤ β := by
        rw [← hlam_eq]
        calc (Aᵀ *ᵥ lam) ⬝ᵥ y = ∑ r, lam r * ((A r) ⬝ᵥ y) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ r, lam r * b r := Finset.sum_le_sum fun r _ => by
              cases h : (Fintype.equivFin Row).symm r with
              | inl c => let p := (redCoordEquiv d n).symm c; exact mul_le_mul_of_nonneg_left (by
                  simp only [A, b, h, neg_dotProduct, single_dotProduct, one_mul]
                  simpa [y, redProj, p] using neg_nonpos.mpr (hxf.1 p.1 p.2.1)) (hlam_nn r)
              | inr q => cases q with
                | inl i => exact mul_le_mul_of_nonneg_left (by
                    simp only [A, b, h]; rw [← hdp, ← sub_nonpos, hlift_dot, redLift_redProj hxf.2, hsum_nn]
                    linarith [hxf.1 i 0]) (hlam_nn r)
                | inr p => have h0 : lam r = 0 := le_antisymm (by
                    rw [show r = Fintype.equivFin Row (Sum.inr (Sum.inr p)) from (Equiv.symm_apply_eq _).mp h]
                    exact hno p) (hlam_nn r); simp [h0]
          _ ≤ β := hlam_b
      rwa [← dot_redProj_eq_sum_redToBVec a x]
    rcases hex_los with ⟨⟨⟨η, I⟩, hη, hI⟩, hlam_pos⟩
    let r0 := Fintype.equivFin Row (Sum.inr (Sum.inr ⟨⟨η, I⟩, hη, hI⟩))
    have hscale := aff_hyperplane_eq_scale hD_pos v hvaff a (A r0) β (b r0) (fun j => (hvV j).2)
      (htight r0 hlam_pos) z hza
    let t := ((A r0) ⬝ᵥ z - b r0) / (a ⬝ᵥ z - β)
    have hscale' : ∀ u : Fin D → ℚ, (A r0) ⬝ᵥ u - b r0 = t * (a ⬝ᵥ u - β) := hscale
    have hsingle : ∀ (u : Fin D → ℚ) (c : Fin D), u ⬝ᵥ Pi.single c (1 : ℚ) = u c := fun u c => by simp
    have hza' : a ⬝ᵥ z < β := hza
    have ht_nn : 0 ≤ t := div_nonneg_of_nonpos (sub_nonpos.mpr (hmem_los z hzV r0)) (by linarith)
    have hA_ne : A r0 ≠ 0 := fun h0 => by
      obtain ⟨k0, hk0⟩ : ∃ k0 : Fin d, η k0 = 1 := by_contra fun hno => hη (funext fun k =>
        (zmod2_eq_zero_or_one (η k)).resolve_right fun h => hno ⟨k, h⟩)
      have hfu : f2Dot η (f2Unit k0) = 1 := by
        simp only [f2Dot, f2Unit]; rw [Finset.sum_eq_single k0] <;> simp +contextual [hk0]
      let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
      let c0 := redCoordEquiv d n (i0, ⟨f2Unit k0, fun h => by simpa [f2Unit] using congrFun h k0⟩)
      have hv := congrFun h0 c0; have hdz : f2Dot η 0 = 0 := by simp [f2Dot]
      simp only [A, r0, Equiv.symm_apply_apply, redIneqVec, Pi.zero_apply, losVec, hdz, hfu, c0] at hv
      by_cases hi0 : i0 ∈ I <;> simp [hi0, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide] at hv
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nn fun ht0 => hA_ne (funext fun c => by
      have h1 := hscale' (Pi.single c 1); have h0 := hscale' 0
      rw [dotProduct_zero, dotProduct_zero, ← ht0, zero_mul, zero_sub] at h0
      rw [← ht0, zero_mul, sub_eq_zero, hsingle] at h1
      change A r0 c = 0; linarith)
    refine ⟨t⁻¹, η, I, inv_pos.mpr ht_pos, hη, hI, funext fun c => ?_, ?_⟩
    · have h1 := hscale' (Pi.single c 1); have h0 := hscale' 0; simp only [dotProduct_zero, zero_sub] at h0
      rw [hsingle, hsingle] at h1; have hsub : t * a c = (A r0) c := by linarith
      simpa [A, r0, inv_mul_cancel_left₀ ht_pos.ne'] using congrArg (t⁻¹ * ·) hsub
    · have h0 := hscale' 0; simp only [dotProduct_zero, zero_sub] at h0
      have hb0 : t * β = b r0 := by linarith
      simpa [b, r0, inv_mul_cancel_left₀ ht_pos.ne'] using congrArg (t⁻¹ * ·) hb0
  · rintro ⟨c, η, I, hc, hη, hI, rfl, rfl⟩
    have hdp : ∀ u v : Fin (ctpRedDim d n) → ℚ, dot u v = u ⬝ᵥ v := fun _ _ => rfl
    have hfac := (thm_4_4_4_los_isFacet hd hn hη hI).1
    have hdot_smul : ∀ y : Fin (ctpRedDim d n) → ℚ,
        dot (c • redIneqVec d n (losVec η I)) y = c * dot (redIneqVec d n (losVec η I)) y := fun y => by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    refine ⟨⟨fun y hy => by rw [hdot_smul]; exact mul_le_mul_of_nonneg_left (hfac.1 y hy) hc.le,
      hfac.2.1.imp fun z hz => ⟨hz.1, by rw [hdot_smul]; exact mul_lt_mul_of_pos_left hz.2 hc⟩,
      hfac.2.2.imp fun v hv => ⟨fun j => ⟨(hv.1 j).1, by rw [hdot_smul, (hv.1 j).2]⟩, hv.2⟩⟩,
      fun x hx => ?_, Or.inr fun hval0 => ?_⟩
    · have hxf := ((fullVecEquiv_preserves d n x).2.2).mp ((cor_7_8_rankRelax_one_eq_los B) ▸ hx)
      have htp := hxf.1; rw [fullTP_eq_hrep] at htp
      rw [← dot_redProj_eq_sum_redToBVec, ← sub_nonpos, hdp, hlos_scale, redLift_redProj htp.2]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (hxf.2 η I hη hI))
    · obtain ⟨k0, hk0⟩ : ∃ k0 : Fin d, η k0 = 1 := by_contra fun hno => hη (funext fun k =>
        (zmod2_eq_zero_or_one (η k)).resolve_right fun h => hno ⟨k, h⟩)
      let ξ : Fin n → F2Vec d := fun i => if i ∈ I then f2Unit k0 else 0
      let x0 : BVec B := (fullVecEquiv d n).symm (fullIncidenceVec ξ)
      have hx0_tp : fullIncidenceVec ξ ∈ fullTP d n := by
        rw [fullTP_eq_hrep]
        exact ⟨fun _ _ => by unfold fullIncidenceVec; split_ifs <;> norm_num, fun _ => by simp [fullIncidenceVec]⟩
      have hx0 : x0 ∈ rankRelax 0 B :=
        (rem_7_4_rankRelax_chain B).2.2.1 ▸ ((fullVecEquiv_preserves d n x0).1).mpr (by simpa [x0] using hx0_tp)
      have hle := hval0 x0 hx0
      rw [← dot_redProj_eq_sum_redToBVec, ← sub_nonpos, hdp, hlos_scale,
        redLift_redProj (fun _ => by simp [x0, fullIncidenceVec])] at hle
      have hev : losEval η I (fullIncidenceVec ξ) = 0 := by
        have hdot1 : f2Dot η (f2Unit k0) = 1 := by
          simp only [f2Dot, f2Unit]; rw [Finset.sum_eq_single k0] <;> simp +contextual [hk0]
        have hdz : f2Dot η 0 = 0 := by simp [f2Dot]
        unfold losEval
        rw [Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun ω _ => by
            by_cases hω : f2Unit k0 = ω
            · subst hω; simp [hdot1, show (1 : ZMod 2) ≠ 0 by decide]
            · simp [ξ, hi, fullIncidenceVec, hω],
          Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun ω _ => by
            by_cases hω : (0 : F2Vec d) = ω
            · subst hω; simp [hdz, show (0 : ZMod 2) ≠ 1 by decide]
            · simp [ξ, Finset.mem_compl.mp hi, fullIncidenceVec, hω],
          add_zero]
      rw [show fullVecEquiv d n x0 = fullIncidenceVec ξ by simp [x0], hev] at hle; linarith

/-- **Repaired Corollary 7.13 (`CT`-Rank Dichotomy, Facet Characterization, & Counterexamples):**
(1) No inequality has `CT`-rank `2`; (2) `CT`-rank `≤ 1` characterizes `losPolytope`;
(3) Explicit finite counterexamples show an incomplete `B_inc : BlockConfig 1 3` LOS cut of
`CT`-rank `0` and a `B_prod2 : BlockConfig 2 4` `CT`-rank-`1` non-LOS cut. -/
theorem cor_7_13_ct_rank :
    (∀ {d n : ℕ} (B : BlockConfig d n) (a : BVec B) (β : ℚ), ¬ HasCTRank B a β 2) ∧
    (∀ {d n : ℕ} (B : BlockConfig d n) (a : BVec B) (β : ℚ),
      HasCTRankValid B a β 1 ↔ ∀ x ∈ losPolytope B, (∑ c : BCoord B, a c * x c) ≤ β) ∧
    (∃ (B_inc : BlockConfig 1 3) (a : BVec B_inc) (β : ℚ), IsLOSCut B_inc a β ∧ HasCTRank B_inc a β 0) ∧
    (∃ (B_prod2 : BlockConfig 2 4) (a : BVec B_prod2) (β : ℚ), HasCTRank B_prod2 a β 1 ∧ ¬ IsLOSCut B_prod2 a β) := by
  refine ⟨fun B a β ⟨hv2, hnot⟩ => (hnot.resolve_left (by decide)) (by
      change ∀ x ∈ rankRelax 1 B, (∑ c : BCoord B, a c * x c) ≤ β
      rw [← (thm_7_9_rankRelax_two_eq_one B).2]; exact hv2),
    fun B a β => by simp [HasCTRankValid, cor_7_8_rankRelax_one_eq_los], ?_, ?_⟩
  · let ω0 : F2Vec 1 := 0; let ω1 : F2Vec 1 := fun _ => 1
    let B_inc : BlockConfig 1 3 := ⟨fun i => if i = 0 then {ω0, ω1} else if i = 1 then {ω0} else {ω1},
      fun i => by fin_cases i <;> simp⟩
    let a : BVec B_inc := -losBVec B_inc ω1 {0}
    refine ⟨B_inc, a, -1, ⟨1, ω1, {0}, 0, by norm_num, fun h => absurd (congrFun h 0) one_ne_zero, by decide,
      fun x => by simp only [a, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sum_losBVec_mul_eq]; simp; ring⟩,
      ⟨fun x hx => ?_, Or.inl rfl⟩⟩
    rw [(rem_7_4_rankRelax_chain B_inc).2.2.1, tp_eq_hrep] at hx
    have h2 := hx.2 2; have hne : ω0 ≠ ω1 := fun h => absurd (congrFun h 0) (by decide)
    have hev : losEvalB B_inc ω1 {0} x = x ⟨0, ⟨ω0, by simp [B_inc]⟩⟩ + 1 := by
      unfold losEvalB; rw [Finset.sum_singleton, show ({0}ᶜ : Finset (Fin 3)) = {1, 2} from by decide,
        Finset.sum_pair (by decide)]
      have hb0 : ∑ ω ∈ B_inc.blocks 0, (if f2Dot ω1 ω = 0 then bEval B_inc x 0 ω else 0) =
          x ⟨0, ⟨ω0, by simp [B_inc]⟩⟩ := by simp [B_inc, Finset.sum_pair hne, f2Dot, ω0, ω1, bEval]
      have hb1 : ∑ ω ∈ B_inc.blocks 1, (if f2Dot ω1 ω = 1 then bEval B_inc x 1 ω else 0) = 0 := by
        simp [B_inc, f2Dot, ω0, ω1]
      have hb2 : ∑ ω ∈ B_inc.blocks 2, (if f2Dot ω1 ω = 1 then bEval B_inc x 2 ω else 0) = 1 := by
        simpa [B_inc, f2Dot, ω1, bEval] using h2
      rw [hb0, hb1, hb2]; ring
    simp only [a, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sum_losBVec_mul_eq, hev]
    linarith [hx.1 ⟨0, ⟨ω0, by simp [B_inc]⟩⟩]
  · let w0 : Fin 4 → F2Vec 2 := fun i => if i.val < 2 then v10 else v01
    let B_prod2 : BlockConfig 2 4 := ⟨fun i => {0, w0 i}, fun i => ⟨0, by simp⟩⟩
    let a : BVec B_prod2 := fun c => if c.2.1 = 0 then (if c.1 = 0 ∨ c.1 = 2 then 1 else -1) else 0
    have h010 : (0 : F2Vec 2) ≠ v10 := fun h => absurd (congrFun h 0) (by decide)
    have h001 : (0 : F2Vec 2) ≠ v01 := fun h => absurd (congrFun h 1) (by decide)
    have h0w : ∀ i : Fin 4, (0 : F2Vec 2) ≠ w0 i := fun i => by fin_cases i <;> simp [w0, h010, h001]
    have h0in : ∀ i : Fin 4, (0 : F2Vec 2) ∈ B_prod2.blocks i := fun i => by simp [B_prod2]
    have hwin : ∀ i : Fin 4, w0 i ∈ B_prod2.blocks i := fun i => by simp [B_prod2]
    have hdz : ∀ u : F2Vec 2, f2Dot u 0 = 0 := fun u => by simp [f2Dot]
    have hd11 : f2Dot v10 v10 = 1 := by simp [f2Dot, v10, Fin.sum_univ_two]
    have hd12 : f2Dot v10 v01 = 0 := by simp [f2Dot, v10, v01, Fin.sum_univ_two]
    have hd21 : f2Dot v01 v10 = 0 := by simp [f2Dot, v10, v01, Fin.sum_univ_two]
    have hd22 : f2Dot v01 v01 = 1 := by simp [f2Dot, v01, Fin.sum_univ_two]
    have hblk : ∀ (i : Fin 4) (f : B_prod2.blocks i → ℚ),
        (∑ ω : B_prod2.blocks i, f ω) = f ⟨0, h0in i⟩ + f ⟨w0 i, hwin i⟩ := fun i f => by
      have hun : (Finset.univ : Finset (B_prod2.blocks i)) = {⟨0, h0in i⟩, ⟨w0 i, hwin i⟩} := by
        ext ⟨u, hu⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).mp hu
      rw [hun, Finset.sum_pair (fun h => h0w i (congrArg Subtype.val h))]
    have hsumP : ∀ (y : BVec B_prod2) (i : Fin 4) (P : F2Vec 2 → Prop) [DecidablePred P],
        (∑ ω ∈ B_prod2.blocks i, if P ω then bEval B_prod2 y i ω else 0) =
          (if P 0 then y ⟨i, ⟨0, h0in i⟩⟩ else 0) + (if P (w0 i) then y ⟨i, ⟨w0 i, hwin i⟩⟩ else 0) :=
      fun y i P _ => by simp only [B_prod2, Finset.sum_pair (h0w i), bEval, h0in i, hwin i, ↓reduceDIte]
    refine ⟨B_prod2, a, 0, ⟨fun x hx => ?_, Or.inr fun h0 => ?_⟩, ?_⟩
    · have hlos : x ∈ losPolytope B_prod2 := (cor_7_8_rankRelax_one_eq_los B_prod2) ▸ hx
      have hTP := hlos.1; rw [tp_eq_hrep] at hTP
      have h1 := hlos.2 v10 {1} v_ne_zero.1 (by decide); have h2 := hlos.2 v01 {3} v_ne_zero.2.1 (by decide)
      have ha_sum : ∑ c : BCoord B_prod2, a c * x c =
          (x ⟨0, ⟨0, h0in 0⟩⟩ - x ⟨1, ⟨0, h0in 1⟩⟩) + (x ⟨2, ⟨0, h0in 2⟩⟩ - x ⟨3, ⟨0, h0in 3⟩⟩) := by
        rw [Fintype.sum_sigma, Fin.sum_univ_four]
        change (∑ ω : B_prod2.blocks 0, _) + (∑ ω : B_prod2.blocks 1, _) +
          (∑ ω : B_prod2.blocks 2, _) + (∑ ω : B_prod2.blocks 3, _) = _
        simp only [hblk, a, ↓reduceIte, (h0w _).symm]; norm_num; ring
      have ht0 := hTP.2 0; have ht2 := hTP.2 2
      simp only [B_prod2, Finset.sum_pair (h0w 0), Finset.sum_pair (h0w 2),
        bEval, h0in 0, hwin 0, h0in 2, hwin 2, ↓reduceDIte] at ht0 ht2
      have hd0_10 : f2Dot v10 (w0 0) = 1 := hd11; have hd1_10 : f2Dot v10 (w0 1) = 1 := hd11
      have hd2_10 : f2Dot v10 (w0 2) = 0 := hd12; have hd3_10 : f2Dot v10 (w0 3) = 0 := hd12
      have hd0_01 : f2Dot v01 (w0 0) = 0 := hd21; have hd1_01 : f2Dot v01 (w0 1) = 0 := hd21
      have hd2_01 : f2Dot v01 (w0 2) = 1 := hd22; have hd3_01 : f2Dot v01 (w0 3) = 1 := hd22
      have he1 : losEvalB B_prod2 v10 {1} x = (1 - x ⟨0, ⟨0, h0in 0⟩⟩) + x ⟨1, ⟨0, h0in 1⟩⟩ := by
        unfold losEvalB; rw [Finset.sum_singleton, show ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} from by decide]
        simp_rw [hsumP]; rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
        simp only [hdz, hd0_10, hd1_10, hd2_10, hd3_10, zero_ne_one, one_ne_zero, ↓reduceIte]; linarith
      have he2 : losEvalB B_prod2 v01 {3} x = (1 - x ⟨2, ⟨0, h0in 2⟩⟩) + x ⟨3, ⟨0, h0in 3⟩⟩ := by
        unfold losEvalB; rw [Finset.sum_singleton, show ({3}ᶜ : Finset (Fin 4)) = {0, 1, 2} from by decide]
        simp_rw [hsumP]; rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
          Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
        simp only [hdz, hd0_01, hd1_01, hd2_01, hd3_01, zero_ne_one, one_ne_zero, ↓reduceIte]; linarith
      rw [ha_sum]; linarith
    · let ξ : Fin 4 → F2Vec 2 := ![0, v10, 0, v01]
      have hx0 := h0 (incidenceVec B_prod2 ξ) ((rem_7_4_rankRelax_chain B_prod2).2.2.1 ▸
        subset_convexHull ℚ _ ⟨ξ, fun i => by fin_cases i <;> simp [ξ, B_prod2, w0], rfl⟩)
      have hev : ∑ c : BCoord B_prod2, a c * incidenceVec B_prod2 ξ c = 2 := by
        rw [Fintype.sum_sigma, Fin.sum_univ_four]
        change (∑ ω : B_prod2.blocks 0, _) + (∑ ω : B_prod2.blocks 1, _) +
          (∑ ω : B_prod2.blocks 2, _) + (∑ ω : B_prod2.blocks 3, _) = 2
        simp only [hblk, a, ↓reduceIte, (h0w _).symm, incidenceVec, ξ, w0]
        simp [h010.symm, h001.symm]; norm_num
      linarith
    · rintro ⟨c, η, I, μ, hc, hη, hI, heq⟩
      have hdiff : ∀ (i : Fin 4) (ω1 : F2Vec 2) (h1 : ω1 ∈ B_prod2.blocks i),
          a ⟨i, ⟨0, h0in i⟩⟩ - a ⟨i, ⟨ω1, h1⟩⟩ = c *
            (losEvalB B_prod2 η I (fun u => if u = ⟨i, ⟨ω1, h1⟩⟩ then 1 else 0) -
              losEvalB B_prod2 η I (fun u => if u = ⟨i, ⟨0, h0in i⟩⟩ then 1 else 0)) := fun i ω1 h1 => by
        have hdot_pt : ∀ u0 : BCoord B_prod2,
            (∑ u : BCoord B_prod2, a u * (if u = u0 then (1 : ℚ) else 0)) = a u0 := fun u0 => by
          rw [Finset.sum_eq_single u0] <;> simp +contextual [Finset.mem_univ]
        have hsum_pt : ∀ (u0 : BCoord B_prod2) (k : Fin 4),
            (∑ ω : B_prod2.blocks k, if (⟨k, ω⟩ : BCoord B_prod2) = u0 then (1 : ℚ) else 0) =
              if k = u0.1 then 1 else 0 := fun u0 k => by
          by_cases hk : k = u0.1
          · subst hk; simp only [↓reduceIte]; rw [Finset.sum_eq_single u0.2]
            · simp
            · exact fun ω _ hne => by simp [show (⟨u0.1, ω⟩ : BCoord B_prod2) ≠ u0 from
                fun h => hne (by cases u0; injection h)]
            · exact fun hnot => absurd (Finset.mem_univ u0.2) hnot
          · simp only [hk, ↓reduceIte]
            exact Finset.sum_eq_zero fun ω _ => by simp [show (⟨k, ω⟩ : BCoord B_prod2) ≠ u0 from
              fun h => hk (congrArg Sigma.fst h)]
        have he0 := heq (fun u => if u = ⟨i, ⟨0, h0in i⟩⟩ then 1 else 0)
        have he1 := heq (fun u => if u = ⟨i, ⟨ω1, h1⟩⟩ then 1 else 0)
        have hs : (∑ k : Fin 4, μ k * ((∑ ω : B_prod2.blocks k,
              if (⟨k, ω⟩ : BCoord B_prod2) = ⟨i, ⟨0, h0in i⟩⟩ then (1 : ℚ) else 0) - 1)) =
            ∑ k : Fin 4, μ k * ((∑ ω : B_prod2.blocks k,
              if (⟨k, ω⟩ : BCoord B_prod2) = ⟨i, ⟨ω1, h1⟩⟩ then (1 : ℚ) else 0) - 1) :=
          Finset.sum_congr rfl fun k _ => congrArg (fun q => μ k * (q - 1))
            ((hsum_pt ⟨i, ⟨0, h0in i⟩⟩ k).trans (hsum_pt ⟨i, ⟨ω1, h1⟩⟩ k).symm)
        rw [hdot_pt, hs] at he0; rw [hdot_pt] at he1; linarith
      have heval_pt : ∀ (i : Fin 4) (ω : F2Vec 2) (hw : ω ∈ B_prod2.blocks i),
          losEvalB B_prod2 η I (fun u => if u = ⟨i, ⟨ω, hw⟩⟩ then 1 else 0) =
            (if i ∈ I then (if f2Dot η ω = 0 then 1 else 0) else (if f2Dot η ω = 1 then 1 else 0)) := fun i ω hw => by
        let xpt : BVec B_prod2 := fun u => if u = ⟨i, ⟨ω, hw⟩⟩ then 1 else 0
        have hbpt : ∀ k ω1, bEval B_prod2 xpt k ω1 = if k = i ∧ ω1 = ω then 1 else 0 := fun k ω1 => by
          dsimp only [bEval, xpt]; by_cases hm : ω1 ∈ B_prod2.blocks k
          · by_cases hki : k = i
            · subst hki; by_cases hω1 : ω1 = ω
              · subst hω1; simp [hm]
              · have hne : (⟨k, ⟨ω1, hm⟩⟩ : BCoord B_prod2) ≠ ⟨k, ⟨ω, hw⟩⟩ :=
                  fun h => hω1 (congrArg (fun u => u.2.1) h)
                simp [hm, hne, hω1]
            · have hne : (⟨k, ⟨ω1, hm⟩⟩ : BCoord B_prod2) ≠ ⟨i, ⟨ω, hw⟩⟩ :=
                fun h => hki (congrArg Sigma.fst h)
              simp [hm, hne, hki]
          · simp [hm, show ¬(k = i ∧ ω1 = ω) from fun ⟨h1, h2⟩ => hm (h1 ▸ h2 ▸ hw)]
        have hsum_k : ∀ (k : Fin 4) (P : F2Vec 2 → Prop) [DecidablePred P],
            (∑ ω1 ∈ B_prod2.blocks k, if P ω1 then bEval B_prod2 xpt k ω1 else 0) =
              if k = i ∧ P ω then 1 else 0 := fun k P _ => by
          by_cases hk : k = i
          · subst hk; rw [Finset.sum_eq_single ω]
            · simp [hbpt]
            · exact fun _ _ hne => by simp [hbpt, hne]
            · exact fun hnot => absurd hw hnot
          · rw [Finset.sum_eq_zero fun _ _ => by simp [hbpt, hk]]; simp [hk]
        change losEvalB B_prod2 η I xpt = _; unfold losEvalB; simp_rw [hsum_k]; by_cases hi : i ∈ I
        · have hs2 : (∑ k ∈ Iᶜ, if k = i ∧ f2Dot η ω = 1 then (1 : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [show k ≠ i from fun h => (Finset.mem_compl.mp hk) (h ▸ hi)]
          simp only [hi, ↓reduceIte, hs2, add_zero]; rw [Finset.sum_eq_single i]
          · simp
          · exact fun _ _ hne => by simp [hne]
          · exact fun hnot => absurd hi hnot
        · have hs1 : (∑ k ∈ I, if k = i ∧ f2Dot η ω = 0 then (1 : ℚ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [show k ≠ i from fun h => hi (h ▸ hk)]
          simp only [hi, ↓reduceIte, hs1, zero_add]; rw [Finset.sum_eq_single i]
          · simp
          · exact fun _ _ hne => by simp [hne]
          · exact fun hnot => absurd (Finset.mem_compl.mpr hi) hnot
      have hd0 := hdiff 0 (w0 0) (hwin 0); have hd1 := hdiff 1 (w0 1) (hwin 1)
      have hd2 := hdiff 2 (w0 2) (hwin 2); have hd3 := hdiff 3 (w0 3) (hwin 3)
      rw [heval_pt 0 (w0 0) (hwin 0), heval_pt 0 0 (h0in 0)] at hd0
      rw [heval_pt 1 (w0 1) (hwin 1), heval_pt 1 0 (h0in 1)] at hd1
      rw [heval_pt 2 (w0 2) (hwin 2), heval_pt 2 0 (h0in 2)] at hd2
      rw [heval_pt 3 (w0 3) (hwin 3), heval_pt 3 0 (h0in 3)] at hd3
      have hw0 : w0 0 = v10 := rfl; have hw1 : w0 1 = v10 := rfl
      have hw2 : w0 2 = v01 := rfl; have hw3 : w0 3 = v01 := rfl
      simp only [hw0, hw1, hw2, hw3, a, h010.symm, h001.symm, ↓reduceIte, sub_zero, hdz] at hd0 hd1 hd2 hd3
      have hm10 : f2Dot η v10 = 1 := (zmod2_eq_zero_or_one _).resolve_left fun h => by
        by_cases hI0 : (0 : Fin 4) ∈ I <;> simp [h, hI0] at hd0
      have hm01 : f2Dot η v01 = 1 := (zmod2_eq_zero_or_one _).resolve_left fun h => by
        by_cases hI2 : (2 : Fin 4) ∈ I <;> simp [h, hI2] at hd2
      simp only [hm10, hm01] at hd0 hd1 hd2 hd3
      have h0n : (0 : Fin 4) ∉ I := fun h => by simp [h] at hd0; linarith
      have h1y : (1 : Fin 4) ∈ I := by by_contra h; simp [h] at hd1; linarith
      have h2n : (2 : Fin 4) ∉ I := fun h => by simp [h] at hd2; linarith
      have h3y : (3 : Fin 4) ∈ I := by by_contra h; simp [h] at hd3; linarith
      have hIeq : I = {1, 3} := by ext k; fin_cases k <;> simp [h0n, h1y, h2n, h3y]
      rw [hIeq] at hI; revert hI; decide

end PNP.FredeKM24Rank2LOSAndFLXTheorem

