/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BogomolovFM14YannakakisAndCyclicPolygonCore

/-!
# Higher-Dimensional Cyclic Polytope Extended Formulations (`Lemma 3–4`, `Theorem 5`)

This module completes the main theorem of Bogomolov, Fiorini, Maksimenko, and Pashkovich
(*DCG* **53**(4):809–816, 2015, `doi:10.1007/s00454-015-9682-1`, `arXiv:1401.8138v2`) strictly over
`ℚ` / `ℤ` / `ℕ` with zero external black boxes:

1. **Gale Slack Matrix & Yannakakis Bridge (`Section 1`):**
   - `cyclicSlackMat a b d`: explicit rational slack matrix `(i, S) ↦ ∏_{j ∈ S} |j - (a + i)|`.
   - Equivalence with `slackMat` of `galeHrepA a b d`, `galeHrepB a b d`, and `intervalVert`.
   - Forward and reverse Yannakakis transport between `xcLe (cyclicPolyIcc a b d) r` and
     `HasNonnegFactRank (cyclicSlackMat a b d) r`.
2. **Even-Dimension Gale Decomposition & `Lemma 3` (`Section 2`):**
   - Constructive proof (`galeEven_evenDim_pair_decomp`) that every `2q`-element Gale-even subset
     of `[a, b]` (`2q ≤ b - a`) decomposes into a pairwise-disjoint list of `q` pairs in
     `galeSets a b 2`.
   - `lemma3_evenDim_xcLe`: `xc(P_n^{2q}) ≤ xc(P_n^2)^q` via `Lemma 2` (Hadamard rank bound).
3. **Odd-Dimension Reduction (`[BFM14-E4]`) & `Theorem 5` (`Section 3`):**
   - `lemma4_oddDim_xcLe`: disjoint column partition `(1 ∈ S)` vs `(1 ∉ S ∧ n ∈ S)`,
     nonnegative row scaling `(i - 1 ≥ 0)` / `(n - i ≥ 0)`, and shift isomorphism yielding
     `xc(P_n^{2q+1}) ≤ 2 · xc(P_{n-1}^{2q})`.
   - `thm5_cyclicPoly_xcLe`: `xc(P_n^d) ≤ 2 · (2 ⌊log₂(n - 1)⌋ + 2)^{⌊d/2⌋}` for all `2 ≤ d < n`.
   - Linear optimization corollary (`thm5_cyclicPoly_lp_ext`) and verified concrete bounds.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BogomolovFM14CyclicPolytopeTheorem

open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore
open PNP.BogomolovFM14YannakakisAndCyclicPolygonCore

/-! ## Section 1: Gale Slack Matrices and Yannakakis Bridge -/

section GaleSlackMatrix

/-- **Gale slack formula `∏_{j ∈ S} |j - i|` for vertex parameter `i` and facet set `S`.** -/
def cyclicSlackFun (i : ℤ) (S : Finset ℤ) : ℚ :=
  ∏ j ∈ S, |(j : ℚ) - (i : ℚ)|

/-- **Canonical ordered list of all `d`-element Gale-even subsets of `[a, b]`.** -/
noncomputable def galeList (a b : ℤ) (d : ℕ) : List (Finset ℤ) :=
  (galeSets a b d).toList

/-- **Matrix `A` of the Gale H-representation of `cyclicPolyIcc a b d`.** -/
noncomputable def galeHrepA (a b : ℤ) (d : ℕ) :
    Matrix (Fin (galeList a b d).length) (Fin d) ℚ :=
  Matrix.of fun k => polyCoeffsVec d (galePoly a b (galeList a b d)[k])

/-- **Right-hand-side vector `b` of the Gale H-representation of `cyclicPolyIcc a b d`.** -/
noncomputable def galeHrepB (a b : ℤ) (d : ℕ) :
    Fin (galeList a b d).length → ℚ :=
  fun k => (galePoly a b (galeList a b d)[k]).coeff 0

/-- **Explicit Gale slack matrix of `cyclicPolyIcc a b d`.** -/
noncomputable def cyclicSlackMat (a b : ℤ) (d : ℕ) :
    Matrix (Fin (b - a + 1).toNat) (Fin (galeList a b d).length) ℚ :=
  Matrix.of fun i k => cyclicSlackFun (a + (i.val : ℤ)) (galeList a b d)[k]

/-- **Every element of `galeList a b d` satisfies `IsGaleEven a b d`.** -/
theorem galeList_getElem_isGaleEven (a b : ℤ) (d : ℕ)
    (k : Fin (galeList a b d).length) : IsGaleEven a b d (galeList a b d)[k] :=
  mem_galeSets_iff.mp (Finset.mem_toList.mp (List.getElem_mem k.isLt))

/-- **Every `S ∈ galeSets a b d` appears at some column index of `galeList a b d`.** -/
theorem exists_galeList_index {a b : ℤ} {d : ℕ} {S : Finset ℤ}
    (hS : S ∈ galeSets a b d) : ∃ k : Fin (galeList a b d).length, (galeList a b d)[k] = S := by
  rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hS) with ⟨idx, hidx, h_eq⟩
  exact ⟨⟨idx, hidx⟩, h_eq⟩

/-- **The Gale H-representation `{x | galeHrepA *ᵥ x ≤ galeHrepB}` equals `cyclicPolyIcc a b d`
whenever `a ≤ b` and `d < (b - a + 1).toNat`.** -/
theorem cyclicPolyIcc_eq_galeHrep {a b : ℤ} {d : ℕ} (hab : a ≤ b)
    (hd : d < (b - a + 1).toNat) :
    cyclicPolyIcc a b d = {x : Fin d → ℚ | galeHrepA a b d *ᵥ x ≤ galeHrepB a b d} := by
  rw [cyclicPolyIcc_eq_galePolyhedron hab hd]
  ext x
  simp only [Set.mem_ofPred_eq, galePolyhedron]
  constructor
  · intro h k
    change galeHrepA a b d k ⬝ᵥ x ≤ galeHrepB a b d k
    dsimp only [galeHrepA, Matrix.of_apply, galeHrepB]
    exact (zero_le_polyEvalVec_iff _ x).mp
      (h (galeList a b d)[k] (Finset.mem_toList.mp (List.getElem_mem k.isLt)))
  · intro h S hS
    rcases exists_galeList_index hS with ⟨k, rfl⟩
    have hk := h k
    change galeHrepA a b d k ⬝ᵥ x ≤ galeHrepB a b d k at hk
    dsimp only [galeHrepA, Matrix.of_apply, galeHrepB] at hk
    exact (zero_le_polyEvalVec_iff _ x).mpr hk

/-- **Slack-matrix coincidence: `slackMat` of `intervalVert` and `(galeHrepA, galeHrepB)` equals
`cyclicSlackMat a b d`.** -/
theorem cyclicSlackMat_eq_slackMat {a b : ℤ} {d : ℕ} (hab : a ≤ b) :
    slackMat (intervalVert a (b - a + 1).toNat d) (galeHrepA a b d) (galeHrepB a b d) =
      cyclicSlackMat a b d := by
  ext i k
  simp only [slackMat, cyclicSlackMat, Matrix.of_apply, intervalVert, cyclicSlackFun]
  have hS : IsGaleEven a b d (galeList a b d)[k] := galeList_getElem_isGaleEven a b d k
  have hdeg : (galePoly a b (galeList a b d)[k]).natDegree ≤ d := by
    rw [galePoly_natDegree]
    exact hS.2.1.le
  have hsub : galeHrepB a b d k -
      galeHrepA a b d k ⬝ᵥ momentPt d ((a + (i.val : ℤ) : ℤ) : ℚ) =
      polyEvalVec (galePoly a b (galeList a b d)[k])
        (momentPt d ((a + (i.val : ℤ) : ℤ) : ℚ)) := by
    dsimp only [galeHrepA, galeHrepB]
    change (galePoly a b (galeList a b d)[k]).coeff 0 -
        polyCoeffsVec d (galePoly a b (galeList a b d)[k]) ⬝ᵥ
          momentPt d ((a + (i.val : ℤ) : ℤ) : ℚ) =
        polyEvalVec (galePoly a b (galeList a b d)[k])
          (momentPt d ((a + (i.val : ℤ) : ℤ) : ℚ))
    simp only [polyEvalVec, polyCoeffsVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    ring
  have hi_icc : (a + (i.val : ℤ) : ℤ) ∈ Finset.Icc a b := by
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have hi_lt := i.isLt
    omega
  rw [hsub, polyEvalVec_momentPt hdeg, galePoly_eval_eq_prod_abs hS hi_icc]

/-- **Forward Yannakakis on cyclic polytopes (`1 ≤ d < (b - a + 1).toNat`):**
an extended formulation of `cyclicPolyIcc a b d` of size `r` yields `rk_+(cyclicSlackMat a b d) ≤ r`. -/
theorem hasNonnegFactRank_cyclicSlackMat_of_xcLe {a b : ℤ} {d r : ℕ}
    (hab : a ≤ b) (hd1 : 1 ≤ d) (hd : d < (b - a + 1).toNat)
    (hxc : xcLe (cyclicPolyIcc a b d) r) :
    HasNonnegFactRank (cyclicSlackMat a b d) r := by
  rcases hxc with ⟨f, hf, ⟨E⟩⟩
  rw [← cyclicSlackMat_eq_slackMat hab]
  have hfact : HasNonnegFactRank
      (slackMat (intervalVert a (b - a + 1).toNat d) (galeHrepA a b d) (galeHrepB a b d)) f := by
    refine hasNonnegFactRank_of_ext (intervalVert a (b - a + 1).toNat d)
      (galeHrepA a b d) (galeHrepB a b d)
      (cyclicPolyIcc_eq_galeHrep hab hd) (cyclicPolyIcc_nonempty hab d)
      (intervalVert_mem_cyclicPolyIcc hab d) ?_ E
    intro k
    have hS : IsGaleEven a b d (galeList a b d)[k] := galeList_getElem_isGaleEven a b d k
    have hS_ne : (galeList a b d)[k].Nonempty :=
      Finset.card_pos.mp (by rw [hS.2.1]; omega)
    let j₀ := (galeList a b d)[k].min' hS_ne
    have hj₀_mem : j₀ ∈ (galeList a b d)[k] := Finset.min'_mem _ hS_ne
    have hj₀_icc : j₀ ∈ Finset.Icc a b := hS.1 hj₀_mem
    have hj₀_bounds := Finset.mem_Icc.mp hj₀_icc
    refine ⟨momentPt d (j₀ : ℚ), momentPt_mem_cyclicPolyIcc hj₀_bounds.1 hj₀_bounds.2 d, ?_⟩
    have hdeg : (galePoly a b (galeList a b d)[k]).natDegree ≤ d := by
      rw [galePoly_natDegree]; exact hS.2.1.le
    have hsub : galeHrepB a b d k - galeHrepA a b d k ⬝ᵥ momentPt d (j₀ : ℚ) =
        polyEvalVec (galePoly a b (galeList a b d)[k]) (momentPt d (j₀ : ℚ)) := by
      dsimp only [galeHrepA, galeHrepB]
      change (galePoly a b (galeList a b d)[k]).coeff 0 -
          polyCoeffsVec d (galePoly a b (galeList a b d)[k]) ⬝ᵥ momentPt d (j₀ : ℚ) =
          polyEvalVec (galePoly a b (galeList a b d)[k]) (momentPt d (j₀ : ℚ))
      simp only [polyEvalVec, polyCoeffsVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
      ring
    have heval0 : polyEvalVec (galePoly a b (galeList a b d)[k]) (momentPt d (j₀ : ℚ)) = 0 := by
      rw [polyEvalVec_momentPt hdeg, galePoly_eval_eq_prod_abs hS hj₀_icc]
      exact Finset.prod_eq_zero hj₀_mem (by simp)
    linarith [hsub, heval0]
  exact hasNonnegFactRank_mono hf hfact

/-- **Reverse Yannakakis on cyclic polytopes (`a ≤ b`, `d < (b - a + 1).toNat`):**
`rk_+(cyclicSlackMat a b d) ≤ r` gives `xc(cyclicPolyIcc a b d) ≤ r`. -/
theorem cyclicPolyIcc_xcLe_of_hasNonnegFactRank {a b : ℤ} {d r : ℕ}
    (hab : a ≤ b) (hd : d < (b - a + 1).toNat)
    (hfact : HasNonnegFactRank (cyclicSlackMat a b d) r) :
    xcLe (cyclicPolyIcc a b d) r := by
  have hconv : cyclicPolyIcc a b d =
      convexHull ℚ (Set.range (intervalVert a (b - a + 1).toNat d)) := by
    rw [cyclicPolyIcc, range_intervalVert_eq_cyclicVertsIcc hab d]
  rw [← cyclicSlackMat_eq_slackMat hab] at hfact
  exact xcLe_of_hasNonnegFactRank (intervalVert a (b - a + 1).toNat d)
    (galeHrepA a b d) (galeHrepB a b d)
    (cyclicPolyIcc_eq_galeHrep hab hd) hconv (cyclicPolyIcc_bounded a b d) hfact

/-- **Iterated Hadamard rank bound:** for `q ≥ 1` and a family of `n × m` matrices
`M : Fin q → Matrix (Fin n) (Fin m) ℚ`, each of nonnegative rank `≤ r`, their entrywise
product has nonnegative rank `≤ r ^ q`. -/
theorem hasNonnegFactRank_prod_fin {n m q r : ℕ} (hq : 1 ≤ q)
    (M : Fin q → Matrix (Fin n) (Fin m) ℚ)
    (hM : ∀ t : Fin q, HasNonnegFactRank (M t) r) :
    HasNonnegFactRank (Matrix.of fun i j => ∏ t : Fin q, M t i j) (r ^ q) := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have heq : (Matrix.of fun i j => ∏ t : Fin 1, M t i j) = M 0 := by
        ext i j; simp
      rw [heq, pow_one]
      exact hM 0
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hhead : HasNonnegFactRank
          (Matrix.of fun i j => ∏ t : Fin k, M t.castSucc i j) (r ^ k) :=
        ih hk1 (fun t => M t.castSucc) (fun t => hM t.castSucc)
      have hlast : HasNonnegFactRank (M (Fin.last k)) r := hM (Fin.last k)
      have hprod := lemma2_hadamard_nnRank hhead hlast
      have heq : hadamard (Matrix.of fun i j => ∏ t : Fin k, M t.castSucc i j) (M (Fin.last k)) =
          Matrix.of fun i j => ∏ t : Fin (k + 1), M t i j := by
        ext i j
        simp only [hadamard, Matrix.of_apply, Fin.prod_univ_castSucc]
      rw [heq] at hprod
      rw [← pow_succ] at hprod
      exact hprod

end GaleSlackMatrix

/-! ## Section 2: Constructive Gale-Even Pair Partition and `Lemma 3` (`d = 2q`) -/

section EvenDimLemma3

-- Membership characterization for folding union over a list of finite sets.
private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α] (P : List (Finset α)) (x : α) :
    x ∈ P.foldr (· ∪ ·) ∅ ↔ ∃ U ∈ P, x ∈ U := by
  induction P with
  | nil => simp
  | cons U Us ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hx | ⟨V, hV, hxV⟩)
      · exact ⟨U, Or.inl rfl, hx⟩
      · exact ⟨V, Or.inr hV, hxV⟩
    · rintro ⟨V, rfl | hV, hxV⟩
      · exact Or.inl hxV
      · exact Or.inr ⟨V, hV, hxV⟩

-- Product over a pairwise-disjoint list of finite integer sets equals product over their union.
private theorem prod_foldr_union_of_pairwise_disjoint (P : List (Finset ℤ))
    (hdisj : P.Pairwise Disjoint) (f : ℤ → ℚ) :
    (∏ j ∈ P.foldr (· ∪ ·) ∅, f j) = (P.map fun T => ∏ j ∈ T, f j).prod := by
  induction P with
  | nil => simp
  | cons T rest ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hT_disj, hrest_disj⟩
    have hdisj_union : Disjoint T (rest.foldr (· ∪ ·) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxT hxU
      rw [mem_foldr_union_iff] at hxU
      rcases hxU with ⟨U, hU, hxU⟩
      exact Finset.disjoint_left.mp (hT_disj U hU) hxT hxU
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [Finset.prod_union hdisj_union, ih hrest_disj]

-- Split any subset `T ⊆ [a, b]` whose extended boundary gaps on `[a - 1, b + 1]` are all even
-- into pairwise-disjoint adjacent pairs `{m, m + 1}` with `a ≤ m < b`.
private theorem adjPairs_of_all_gaps_even (a b : ℤ) (T : Finset ℤ)
    (hT_sub : T ⊆ Finset.Icc a b)
    (hT_gaps : ∀ ℓ₁ ∈ Finset.Icc (a - 1) (b + 1), ∀ ℓ₂ ∈ Finset.Icc (a - 1) (b + 1),
      ℓ₁ < ℓ₂ → ℓ₁ ∉ T → ℓ₂ ∉ T → Even ((T.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card)) :
    ∃ P : List (Finset ℤ), P.length * 2 = T.card ∧ P.Pairwise Disjoint ∧
      P.foldr (· ∪ ·) ∅ = T ∧
      (∀ U ∈ P, ∃ m : ℤ, a ≤ m ∧ m < b ∧ U = {m, m + 1}) := by
  classical
  have hstrong : ∀ (k : ℕ) (S : Finset ℤ), S.card = k → S ⊆ Finset.Icc a b →
      (∀ ℓ₁ ∈ Finset.Icc (a - 1) (b + 1), ∀ ℓ₂ ∈ Finset.Icc (a - 1) (b + 1),
        ℓ₁ < ℓ₂ → ℓ₁ ∉ S → ℓ₂ ∉ S → Even ((S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card)) →
      ∃ P : List (Finset ℤ), P.length * 2 = S.card ∧ P.Pairwise Disjoint ∧
        P.foldr (· ∪ ·) ∅ = S ∧
        (∀ U ∈ P, ∃ m : ℤ, a ≤ m ∧ m < b ∧ U = {m, m + 1}) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hcard hS_sub hS_gaps
      by_cases hSne : S = ∅
      · subst hSne
        exact ⟨[], by simp, List.Pairwise.nil, rfl, fun _ h => by simp at h⟩
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
        let m := S.min' hne
        have hm_mem : m ∈ S := Finset.min'_mem S hne
        have hm_icc := Finset.mem_Icc.mp (hS_sub hm_mem)
        have hm_min : ∀ j ∈ S, m ≤ j := fun j hj => Finset.min'_le S j hj
        have hm_prev_nmem : m - 1 ∉ S := fun h => by
          have := hm_min (m - 1) h; omega
        have hm_next_mem : m + 1 ∈ S := by
          by_contra hm_next_nmem
          have hfil : (S.filter fun j => m - 1 ≤ j ∧ j ≤ m + 1) = {m} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hjS, _, hj2⟩
              have := hm_min j hjS
              have hne_next : j ≠ m + 1 := fun heq => hm_next_nmem (heq ▸ hjS)
              omega
            · rintro rfl
              exact ⟨hm_mem, by omega, by omega⟩
          have hev := hS_gaps (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
            hm_prev_nmem hm_next_nmem
          rw [hfil, Finset.card_singleton] at hev
          exact absurd hev (by decide)
        have hm_next_icc := Finset.mem_Icc.mp (hS_sub hm_next_mem)
        let S' := (S.erase m).erase (m + 1)
        have hm_nmem_erase : m ∉ S' := by simp [S']
        have hm1_nmem_erase : m + 1 ∉ S' := by simp [S']
        have hS'_ge : ∀ j ∈ S', m + 2 ≤ j := by
          intro j hj
          simp only [S', Finset.mem_erase] at hj
          have := hm_min j hj.2.2
          omega
        have hS'_sub : S' ⊆ Finset.Icc a b := by
          intro j hj
          simp only [S', Finset.mem_erase] at hj
          exact hS_sub hj.2.2
        have hS'_card : S'.card + 2 = S.card := by
          have h1 : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hm_mem
          have hm1_in : m + 1 ∈ S.erase m := Finset.mem_erase.mpr ⟨by omega, hm_next_mem⟩
          have h2 : S'.card + 1 = (S.erase m).card := Finset.card_erase_add_one hm1_in
          omega
        have hS'_lt : S'.card < k := by omega
        have hS'_gaps : ∀ ℓ₁ ∈ Finset.Icc (a - 1) (b + 1),
            ∀ ℓ₂ ∈ Finset.Icc (a - 1) (b + 1), ℓ₁ < ℓ₂ → ℓ₁ ∉ S' → ℓ₂ ∉ S' →
            Even ((S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card) := by
          intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2
          by_cases hhi : ℓ₂ ≤ m + 1
          · have hfil : (S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hj _ hj2
              have := hS'_ge j hj
              omega
            rw [hfil, Finset.card_empty]
            exact ⟨0, rfl⟩
          · have hℓ₂_ge : m + 2 ≤ ℓ₂ := by omega
            have hℓ₂_nmem : ℓ₂ ∉ S := by
              intro hmem
              exact hn2 (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
            by_cases hlo : ℓ₁ ≤ m + 1
            · have hfil : (S.filter fun j => m - 1 ≤ j ∧ j ≤ ℓ₂) =
                  insert m (insert (m + 1) (S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
                constructor
                · rintro ⟨hjS, _, hj2⟩
                  by_cases hjm : j = m
                  · exact Or.inl hjm
                  · by_cases hjm1 : j = m + 1
                    · exact Or.inr (Or.inl hjm1)
                    · have hj_ge := hm_min j hjS
                      exact Or.inr (Or.inr ⟨⟨hjm1, hjm, hjS⟩, by omega, hj2⟩)
                · rintro (rfl | rfl | ⟨⟨_, _, hjS⟩, _, hj2⟩)
                  · exact ⟨hm_mem, by omega, by omega⟩
                  · exact ⟨hm_next_mem, by omega, by omega⟩
                  · have := hm_min j hjS
                    exact ⟨hjS, by omega, hj2⟩
              have hev := hS_gaps (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                ℓ₂ hℓ₂ (by omega) hm_prev_nmem hℓ₂_nmem
              rw [hfil] at hev
              have hm_not : m ∉ insert (m + 1) (S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
                simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and]
                exact ⟨by omega, fun h _ _ => hm_nmem_erase h⟩
              have hm1_not : m + 1 ∉ (S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
                simp only [Finset.mem_filter, not_and]
                exact fun h _ _ => hm1_nmem_erase h
              rw [Finset.card_insert_of_notMem hm_not, Finset.card_insert_of_notMem hm1_not] at hev
              have hplus2 : ((S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card + 1 + 1) =
                  (S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card + 2 := by omega
              rw [hplus2, Nat.even_add] at hev
              exact hev.mpr ⟨1, rfl⟩
            · have hℓ₁_ge : m + 2 ≤ ℓ₁ := by omega
              have hℓ₁_nmem : ℓ₁ ∉ S := fun hmem =>
                hn1 (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
              have hfil : (S'.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) =
                  (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
                ext j
                simp only [Finset.mem_filter, S', Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, _, hjS⟩, h1, h2⟩; exact ⟨hjS, h1, h2⟩
                · rintro ⟨hjS, h1, h2⟩; exact ⟨⟨by omega, by omega, hjS⟩, h1, h2⟩
              rw [hfil]
              exact hS_gaps ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hℓ₁_nmem hℓ₂_nmem
        obtain ⟨P', hP'_len, hP'_disj, hP'_fold, hP'_mem⟩ :=
          ih S'.card hS'_lt S' rfl hS'_sub hS'_gaps
        refine ⟨{m, m + 1} :: P', ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [List.pairwise_cons]
          refine ⟨fun U hU => ?_, hP'_disj⟩
          rw [Finset.disjoint_left]
          intro x hx_pair hxU
          have hx_in_S' : x ∈ S' := by
            rw [← hP'_fold, mem_foldr_union_iff]
            exact ⟨U, hU, hxU⟩
          have hge := hS'_ge x hx_in_S'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
          omega
        · simp only [List.foldr_cons, hP'_fold]
          ext j
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S', Finset.mem_erase]
          constructor
          · rintro ((rfl | rfl) | ⟨_, _, hjS⟩)
            · exact hm_mem
            · exact hm_next_mem
            · exact hjS
          · intro hjS
            by_cases hjm : j = m
            · exact Or.inl (Or.inl hjm)
            · by_cases hjm1 : j = m + 1
              · exact Or.inl (Or.inr hjm1)
              · exact Or.inr ⟨hjm1, hjm, hjS⟩
        · intro U hU
          rcases List.mem_cons.mp hU with rfl | hUP'
          · exact ⟨m, hm_icc.1, by omega, rfl⟩
          · exact hP'_mem U hUP'
  exact hstrong T.card T rfl hT_sub hT_gaps

/-- **Gale-Even `2q`-Partition (`Lemma 3` combinatorial core):** every `S ∈ galeSets a b (2 * q)`
with `2 * q ≤ b - a` decomposes into a pairwise-disjoint list of `q` pairs in `galeSets a b 2`,
giving the exact product identity `∏_{j ∈ S} f j = ∏_{T ∈ P} ∏_{j ∈ T} f j`. -/
theorem galeEven_evenDim_pair_decomp {a b : ℤ} {q : ℕ} {S : Finset ℤ}
    (hS : IsGaleEven a b (2 * q) S) (hgap : 2 * q ≤ b - a) :
    ∃ P : List (Finset ℤ), P.length = q ∧ (∀ T ∈ P, T ∈ galeSets a b 2) ∧
      (∀ f : ℤ → ℚ, (∏ j ∈ S, f j) = (P.map fun T => ∏ j ∈ T, f j).prod) := by
  classical
  have hab : a ≤ b := by omega
  have hpair_adj_mem : ∀ m : ℤ, a ≤ m → m < b → ({m, m + 1} : Finset ℤ) ∈ galeSets a b 2 := by
    intro m hm1 hm2
    rw [mem_galeSets_iff]
    refine ⟨fun j hj => ?_, Finset.card_pair (by omega), fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2 => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hn1' : ℓ₁ ≠ m ∧ ℓ₁ ≠ m + 1 := by simpa using hn1
      have hn2' : ℓ₂ ≠ m ∧ ℓ₂ ≠ m + 1 := by simpa using hn2
      by_cases hmid : ℓ₁ < m ∧ m + 1 < ℓ₂
      · have hfil : (({m, m + 1} : Finset ℤ).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = {m, m + 1} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h, _⟩; exact h
          · rintro (rfl | rfl) <;> exact ⟨by simp, by omega, by omega⟩
        rw [hfil, Finset.card_pair (by omega)]
        exact even_two
      · have hfil : (({m, m + 1} : Finset ℤ).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> omega
        rw [hfil, Finset.card_empty]
        exact ⟨0, rfl⟩
  have hpair_ends_mem : a < b → ({a, b} : Finset ℤ) ∈ galeSets a b 2 := by
    intro hlt_ab
    rw [mem_galeSets_iff]
    refine ⟨fun j hj => ?_, Finset.card_pair (by omega), fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2 => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have h1_b := Finset.mem_Icc.mp hℓ₁
      have h2_b := Finset.mem_Icc.mp hℓ₂
      have hn1' : ℓ₁ ≠ a ∧ ℓ₁ ≠ b := by simpa using hn1
      have hn2' : ℓ₂ ≠ a ∧ ℓ₂ ≠ b := by simpa using hn2
      have hfil : (({a, b} : Finset ℤ).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> omega
      rw [hfil, Finset.card_empty]
      exact ⟨0, rfl⟩
  let G : Finset ℤ := Finset.Icc a b \ S
  have hG_ne : G.Nonempty := by
    have hcard_lt : S.card < (Finset.Icc a b).card := by
      rw [hS.2.1, Int.card_Icc]
      omega
    exact Finset.card_pos.mp (by
      dsimp only [G]
      have := Finset.card_sdiff_add_card_inter (Finset.Icc a b) S
      have hinter : (Finset.Icc a b ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega)
  let p : ℤ := G.min' hG_ne
  have hp_mem : p ∈ G := Finset.min'_mem G hG_ne
  have hp_icc : p ∈ Finset.Icc a b := (Finset.mem_sdiff.mp hp_mem).1
  have hp_nmem : p ∉ S := (Finset.mem_sdiff.mp hp_mem).2
  have hp_bounds := Finset.mem_Icc.mp hp_icc
  have hprefix_in : ∀ j : ℤ, a ≤ j → j < p → j ∈ S := by
    intro j hj1 hj2
    by_contra hjS
    have hjG : j ∈ G := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hjS⟩
    have := Finset.min'_le G j hjG
    omega
  let leftLen : ℕ := (p - a).toNat
  have hleft_eq : (S.filter fun j => j < p) = Finset.Icc a (p - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hjS, hjp⟩
      exact ⟨(Finset.mem_Icc.mp (hS.1 hjS)).1, by omega⟩
    · rintro ⟨hj1, hj2⟩
      exact ⟨hprefix_in j hj1 (by omega), by omega⟩
  have hleft_card : (S.filter fun j => j < p).card = leftLen := by
    rw [hleft_eq, Int.card_Icc]
    omega
  by_cases hleft_ev : Even leftLen
  · have hgaps : ∀ ℓ₁ ∈ Finset.Icc (a - 1) (b + 1), ∀ ℓ₂ ∈ Finset.Icc (a - 1) (b + 1),
        ℓ₁ < ℓ₂ → ℓ₁ ∉ S → ℓ₂ ∉ S → Even ((S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card) := by
      have hleft_right : ∀ ℓ₂ ∈ Finset.Icc a b, ℓ₂ ∉ S →
          Even ((S.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂).card) := by
        intro ℓ₂ hℓ₂ hn2
        have hℓ₂_b := Finset.mem_Icc.mp hℓ₂
        have hp_le : p ≤ ℓ₂ := by
          by_contra hlt
          exact hn2 (hprefix_in ℓ₂ hℓ₂_b.1 (by omega))
        have hsplit : (S.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂) =
            (S.filter fun j => j < p) ∪ (S.filter fun j => p ≤ j ∧ j ≤ ℓ₂) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hjS, _, hj2⟩
            by_cases hjp : j < p
            · exact Or.inl ⟨hjS, hjp⟩
            · exact Or.inr ⟨hjS, by omega, hj2⟩
          · rintro (⟨hjS, hjp⟩ | ⟨hjS, h1, h2⟩)
            · have := (Finset.mem_Icc.mp (hS.1 hjS)).1
              exact ⟨hjS, by omega, by omega⟩
            · have := (Finset.mem_Icc.mp (hS.1 hjS)).1
              exact ⟨hjS, by omega, h2⟩
        have hdisj : Disjoint (S.filter fun j => j < p) (S.filter fun j => p ≤ j ∧ j ≤ ℓ₂) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hleft_card, Nat.even_add]
        have hr_ev : Even ((S.filter fun j => p ≤ j ∧ j ≤ ℓ₂).card) := by
          by_cases heq : p = ℓ₂
          · subst heq
            have hfil0 : (S.filter fun j => p ≤ j ∧ j ≤ p) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hjS h1 h2
              have hjp : j = p := by omega
              subst hjp
              exact hp_nmem hjS
            rw [hfil0, Finset.card_empty]
            exact ⟨0, rfl⟩
          · exact hS.2.2 p hp_icc ℓ₂ hℓ₂ (by omega) hp_nmem hn2
        exact iff_of_true hleft_ev hr_ev
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2
      have h1_b := Finset.mem_Icc.mp hℓ₁
      have h2_b := Finset.mem_Icc.mp hℓ₂
      by_cases h2_top : ℓ₂ = b + 1
      · by_cases h1_bot : ℓ₁ = a - 1
        · have hfil : (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) = S := by
            ext j
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hjS
            have := Finset.mem_Icc.mp (hS.1 hjS)
            omega
          rw [hfil, hS.2.1]
          exact ⟨q, by omega⟩
        · have h1_icc : ℓ₁ ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hS_split : S = (S.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₁) ∪
              (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · intro hjS
              have := Finset.mem_Icc.mp (hS.1 hjS)
              by_cases hj1 : j ≤ ℓ₁
              · exact Or.inl ⟨hjS, by omega, hj1⟩
              · exact Or.inr ⟨hjS, by omega, by omega⟩
            · rintro (⟨hjS, _⟩ | ⟨hjS, _⟩) <;> exact hjS
          have hdisj : Disjoint (S.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₁)
              (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            simp only [Finset.mem_filter] at h1 h2
            have hjeq : j = ℓ₁ := by omega
            subst hjeq
            exact hn1 h1.1
          have htot : Even S.card := by rw [hS.2.1]; exact ⟨q, by omega⟩
          rw [hS_split, Finset.card_union_of_disjoint hdisj, Nat.even_add] at htot
          exact htot.mp (hleft_right ℓ₁ h1_icc hn1)
      · have h2_icc : ℓ₂ ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        by_cases h1_bot : ℓ₁ = a - 1
        · subst h1_bot
          exact hleft_right ℓ₂ h2_icc hn2
        · have h1_icc : ℓ₁ ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact hS.2.2 ℓ₁ h1_icc ℓ₂ h2_icc hlt hn1 hn2
    obtain ⟨P, hP_len, hP_disj, hP_fold, hP_mem⟩ :=
      adjPairs_of_all_gaps_even a b S hS.1 hgaps
    refine ⟨P, by rw [hS.2.1] at hP_len; omega, ?_, ?_⟩
    · intro U hU
      rcases hP_mem U hU with ⟨m, hm1, hm2, rfl⟩
      exact hpair_adj_mem m hm1 hm2
    · intro f
      conv_lhs => rw [← hP_fold]
      exact prod_foldr_union_of_pairwise_disjoint P hP_disj f
  · have hleft_ge1 : 1 ≤ leftLen := by
      by_contra hlt
      have h0 : leftLen = 0 := by omega
      rw [h0] at hleft_ev
      exact hleft_ev ⟨0, rfl⟩
    have ha_lt_p : a < p := by omega
    have ha_mem : a ∈ S := hprefix_in a le_rfl ha_lt_p
    have hb_mem : b ∈ S := by
      by_contra hb_nmem
      have hS_split : S = (S.filter fun j => j < p) ∪ (S.filter fun j => p ≤ j ∧ j ≤ b) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · intro hjS
          have := Finset.mem_Icc.mp (hS.1 hjS)
          by_cases hjp : j < p
          · exact Or.inl ⟨hjS, hjp⟩
          · exact Or.inr ⟨hjS, by omega, this.2⟩
        · rintro (⟨hjS, _⟩ | ⟨hjS, _⟩) <;> exact hjS
      have hdisj : Disjoint (S.filter fun j => j < p) (S.filter fun j => p ≤ j ∧ j ≤ b) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      have hr_ev : Even ((S.filter fun j => p ≤ j ∧ j ≤ b).card) := by
        by_cases heq : p = b
        · have hfil0 : (S.filter fun j => p ≤ j ∧ j ≤ b) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hjS h1 h2
            have hjp : j = p := by omega
            rw [hjp] at hjS
            exact hp_nmem hjS
          rw [hfil0, Finset.card_empty]
          exact ⟨0, rfl⟩
        · exact hS.2.2 p hp_icc (b : ℤ) (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
            (by omega) hp_nmem hb_nmem
      have htot : Even S.card := by rw [hS.2.1]; exact ⟨q, by omega⟩
      rw [hS_split, Finset.card_union_of_disjoint hdisj, hleft_card, Nat.even_add] at htot
      exact hleft_ev (htot.mpr hr_ev)
    have hp_lt_b : p < b := by
      by_contra hge
      have heq : p = b := by omega
      exact hp_nmem (heq ▸ hb_mem)
    have ha_lt_b : a < b := by omega
    let T := (S.erase a).erase b
    have hT_sub : T ⊆ Finset.Icc a b := fun j hj => by
      simp only [T, Finset.mem_erase] at hj
      exact hS.1 hj.2.2
    have hT_bounds : ∀ j ∈ T, a + 1 ≤ j ∧ j ≤ b - 1 := by
      intro j hj
      simp only [T, Finset.mem_erase] at hj
      have := Finset.mem_Icc.mp (hS.1 hj.2.2)
      omega
    have hT_card : T.card = 2 * q - 2 := by
      have hScard : S.card = 2 * q := hS.2.1
      have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha_mem
      have hb1 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨by omega, hb_mem⟩
      have h2 : T.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb1
      omega
    have hT_ev : Even T.card := by rw [hT_card]; exact ⟨q - 1, by omega⟩
    have hleft1_ev : Even (leftLen - 1) := by
      have hodd := Nat.not_even_iff_odd.mp hleft_ev
      rcases hodd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hT_gaps : ∀ ℓ₁ ∈ Finset.Icc (a - 1) (b + 1), ∀ ℓ₂ ∈ Finset.Icc (a - 1) (b + 1),
        ℓ₁ < ℓ₂ → ℓ₁ ∉ T → ℓ₂ ∉ T → Even ((T.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card) := by
      have hleft_right : ∀ ℓ₂ ∈ Finset.Icc a b, ℓ₂ ∉ T →
          Even ((T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂).card) := by
        intro ℓ₂ hℓ₂ hn2
        have hℓ₂_b := Finset.mem_Icc.mp hℓ₂
        by_cases h2b : ℓ₂ = b
        · have hfil : (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂) = T := by
            ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hjT; have := hT_bounds j hjT; omega
          rwa [hfil]
        · by_cases h2a : ℓ₂ = a
          · have hfil : (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hjT _ hj2; have := hT_bounds j hjT; omega
            rw [hfil, Finset.card_empty]
            exact ⟨0, rfl⟩
          · have hn2_S : ℓ₂ ∉ S := fun hmem =>
              hn2 (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
            have hp_le : p ≤ ℓ₂ := by
              by_contra hlt
              exact hn2_S (hprefix_in ℓ₂ hℓ₂_b.1 (by omega))
            have hT_split : (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂) =
                Finset.Icc (a + 1) (p - 1) ∪ (S.filter fun j => p ≤ j ∧ j ≤ ℓ₂) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, T, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hjb, hja, hjS⟩, _, hj2⟩
                have hj_icc := Finset.mem_Icc.mp (hS.1 hjS)
                by_cases hjp : j < p
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr ⟨hjS, by omega, hj2⟩
              · rintro (⟨h1, h2⟩ | ⟨hjS, h1, h2⟩)
                · exact ⟨⟨by omega, by omega, hprefix_in j (by omega) (by omega)⟩,
                    by omega, by omega⟩
                · exact ⟨⟨by omega, by omega, hjS⟩, by omega, h2⟩
            have hdisj : Disjoint (Finset.Icc (a + 1) (p - 1))
                (S.filter fun j => p ≤ j ∧ j ≤ ℓ₂) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              simp only [Finset.mem_Icc, Finset.mem_filter] at h1 h2
              omega
            have hcard_l : (Finset.Icc (a + 1) (p - 1)).card = leftLen - 1 := by
              rw [Int.card_Icc]; omega
            have hr_ev : Even ((S.filter fun j => p ≤ j ∧ j ≤ ℓ₂).card) := by
              by_cases heq : p = ℓ₂
              · have hfil0 : (S.filter fun j => p ≤ j ∧ j ≤ ℓ₂) = ∅ := by
                  ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hjS h1 h2
                  have hjp : j = p := by omega
                  rw [hjp] at hjS
                  exact hp_nmem hjS
                rw [hfil0, Finset.card_empty]
                exact ⟨0, rfl⟩
              · exact hS.2.2 p hp_icc ℓ₂ hℓ₂ (by omega) hp_nmem hn2_S
            rw [hT_split, Finset.card_union_of_disjoint hdisj, hcard_l, Nat.even_add]
            exact iff_of_true hleft1_ev hr_ev
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2
      have h1_b := Finset.mem_Icc.mp hℓ₁
      have h2_b := Finset.mem_Icc.mp hℓ₂
      by_cases h2_top : ℓ₂ = b + 1
      · have hfil_top : (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) =
            (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) := by
          ext j; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjT, h1, _⟩; have := hT_bounds j hjT; exact ⟨hjT, h1, by omega⟩
          · rintro ⟨hjT, h1, h2⟩; exact ⟨hjT, h1, by omega⟩
        rw [hfil_top]
        by_cases h1_bot : ℓ₁ = a - 1
        · have hfil : (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) = T := by
            ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hjT; have := hT_bounds j hjT; omega
          rwa [hfil]
        · by_cases h1_b_eq : ℓ₁ = b
          · have hfil : (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hjT h1 _; have := hT_bounds j hjT; omega
            rw [hfil, Finset.card_empty]
            exact ⟨0, rfl⟩
          · have h1_icc : ℓ₁ ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hT_split : T = (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₁) ∪
                (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · intro hjT
                have := hT_bounds j hjT
                by_cases hj1 : j ≤ ℓ₁
                · exact Or.inl ⟨hjT, by omega, hj1⟩
                · exact Or.inr ⟨hjT, by omega, by omega⟩
              · rintro (⟨hjT, _⟩ | ⟨hjT, _⟩) <;> exact hjT
            have hdisj : Disjoint (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₁)
                (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              simp only [Finset.mem_filter] at h1 h2
              have hjeq : j = ℓ₁ := by omega
              subst hjeq
              exact hn1 h1.1
            have htot := hT_ev
            rw [hT_split, Finset.card_union_of_disjoint hdisj, Nat.even_add] at htot
            exact htot.mp (hleft_right ℓ₁ h1_icc hn1)
      · have h2_icc : ℓ₂ ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        by_cases h1_le_a : ℓ₁ ≤ a
        · have hfil : (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) =
              (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₂) := by
            ext j; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjT, _, h2⟩; have := hT_bounds j hjT; exact ⟨hjT, by omega, h2⟩
            · rintro ⟨hjT, _, h2⟩; have := hT_bounds j hjT; exact ⟨hjT, by omega, h2⟩
          rw [hfil]
          exact hleft_right ℓ₂ h2_icc hn2
        · have h1_ge : a + 1 ≤ ℓ₁ := by omega
          have h1_icc : ℓ₁ ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hn1_S : ℓ₁ ∉ S := fun hmem =>
            hn1 (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
          by_cases h2b : ℓ₂ = b
          · rw [h2b]
            have hT_split : T = (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₁) ∪
                (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · intro hjT
                have := hT_bounds j hjT
                by_cases hj1 : j ≤ ℓ₁
                · exact Or.inl ⟨hjT, by omega, hj1⟩
                · exact Or.inr ⟨hjT, by omega, by omega⟩
              · rintro (⟨hjT, _⟩ | ⟨hjT, _⟩) <;> exact hjT
            have hdisj : Disjoint (T.filter fun j => a - 1 ≤ j ∧ j ≤ ℓ₁)
                (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ b) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              simp only [Finset.mem_filter] at h1 h2
              have hjeq : j = ℓ₁ := by omega
              subst hjeq
              exact hn1 h1.1
            have htot := hT_ev
            rw [hT_split, Finset.card_union_of_disjoint hdisj, Nat.even_add] at htot
            exact htot.mp (hleft_right ℓ₁ h1_icc hn1)
          · have hn2_S : ℓ₂ ∉ S := fun hmem =>
              hn2 (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hmem⟩⟩)
            have hfil : (T.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) =
                (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
              ext j
              simp only [Finset.mem_filter, T, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, _, hjS⟩, h1, h2⟩; exact ⟨hjS, h1, h2⟩
              · rintro ⟨hjS, h1, h2⟩; exact ⟨⟨by omega, by omega, hjS⟩, h1, h2⟩
            rw [hfil]
            exact hS.2.2 ℓ₁ h1_icc ℓ₂ h2_icc hlt hn1_S hn2_S
    obtain ⟨P', hP'_len, hP'_disj, hP'_fold, hP'_mem⟩ :=
      adjPairs_of_all_gaps_even a b T hT_sub hT_gaps
    have hq1 : 1 ≤ q := by
      have hScard : S.card = 2 * q := hS.2.1
      have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
      omega
    have hab_disj : Disjoint ({a, b} : Finset ℤ) T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      simp only [Finset.mem_insert, Finset.mem_singleton, T, Finset.mem_erase] at hx hxT
      rcases hx with rfl | rfl <;> omega
    refine ⟨{a, b} :: P', by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro U hU
      rcases List.mem_cons.mp hU with rfl | hUP'
      · exact hpair_ends_mem ha_lt_b
      · rcases hP'_mem U hUP' with ⟨m, hm1, hm2, rfl⟩
        exact hpair_adj_mem m hm1 hm2
    · intro f
      have hP_disj : ({a, b} :: P').Pairwise Disjoint := by
        rw [List.pairwise_cons]
        refine ⟨fun U hU => ?_, hP'_disj⟩
        rw [← hP'_fold] at hab_disj
        rw [Finset.disjoint_left]
        intro x hx hxU
        have hx_fold : x ∈ P'.foldr (· ∪ ·) ∅ := (mem_foldr_union_iff P' x).mpr ⟨U, hU, hxU⟩
        exact Finset.disjoint_left.mp hab_disj hx hx_fold
      have hS_eq : ({a, b} :: P').foldr (· ∪ ·) ∅ = S := by
        simp only [List.foldr_cons, hP'_fold]
        ext j
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, T, Finset.mem_erase]
        constructor
        · rintro ((rfl | rfl) | ⟨_, _, hjS⟩)
          · exact ha_mem
          · exact hb_mem
          · exact hjS
        · intro hjS
          by_cases hja : j = a
          · exact Or.inl (Or.inl hja)
          · by_cases hjb : j = b
            · exact Or.inl (Or.inr hjb)
            · exact Or.inr ⟨hjb, hja, hjS⟩
      conv_lhs => rw [← hS_eq]
      exact prod_foldr_union_of_pairwise_disjoint ({a, b} :: P') hP_disj f

-- Convert a `Fin q` product over list indexing into a `List.map` product.
private theorem fin_prod_getElem_eq_list_map_prod {α : Type*} (L : List α) {q : ℕ}
    (hlen : L.length = q) (g : α → ℚ) :
    (∏ t : Fin q, g (L[t.val]'(by omega))) = (L.map g).prod := by
  subst hlen
  rw [← Fin.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp

/-- **`Lemma 3` (Bogomolov–Fiorini–Maksimenko–Pashkovich):**
for `q ≥ 1` and `2q < n`, `xc(P_n^{2q}) ≤ xc(P_n^2)^q`. -/
theorem lemma3_evenDim_xcLe {n q r : ℕ} (hq : 1 ≤ q) (hd : 2 * q < n)
    (h2 : xcLe (cyclicPoly n 2) r) :
    xcLe (cyclicPoly n (2 * q)) (r ^ q) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hspan2 : (2 : ℕ) < ((n : ℤ) - 1 + 1).toNat := by omega
  have hspand : 2 * q < ((n : ℤ) - 1 + 1).toNat := by omega
  have hrank2 : HasNonnegFactRank (cyclicSlackMat 1 n 2) r :=
    hasNonnegFactRank_cyclicSlackMat_of_xcLe (by omega) (by omega) hspan2 h2
  let m := (galeList 1 n (2 * q)).length
  have hdecomp : ∀ k : Fin m, ∃ P : List (Finset ℤ), P.length = q ∧
      (∀ T ∈ P, T ∈ galeSets 1 n 2) ∧
      (∀ f : ℤ → ℚ, (∏ j ∈ (galeList 1 n (2 * q))[k], f j) =
        (P.map fun T => ∏ j ∈ T, f j).prod) := by
    intro k
    have hS := galeList_getElem_isGaleEven 1 n (2 * q) k
    exact galeEven_evenDim_pair_decomp hS (by omega)
  let PChoice : Fin m → List (Finset ℤ) := fun k => Classical.choose (hdecomp k)
  have hPChoice : ∀ k : Fin m, (PChoice k).length = q ∧
      (∀ T ∈ PChoice k, T ∈ galeSets 1 n 2) ∧
      (∀ f : ℤ → ℚ, (∏ j ∈ (galeList 1 n (2 * q))[k], f j) =
        ((PChoice k).map fun T => ∏ j ∈ T, f j).prod) :=
    fun k => Classical.choose_spec (hdecomp k)
  let pairCol : Fin q → Fin m → Fin (galeList 1 n 2).length := fun t k =>
    let T := (PChoice k)[t.val]'(by rw [(hPChoice k).1]; exact t.isLt)
    have hT_mem : T ∈ galeSets 1 n 2 := (hPChoice k).2.1 T (List.getElem_mem _)
    Classical.choose (exists_galeList_index hT_mem)
  have hpairCol_eq : ∀ (t : Fin q) (k : Fin m),
      (galeList 1 n 2)[pairCol t k] =
        (PChoice k)[t.val]'(by rw [(hPChoice k).1]; exact t.isLt) := fun t k =>
    Classical.choose_spec (exists_galeList_index ((hPChoice k).2.1 _ (List.getElem_mem _)))
  let M_t : Fin q → Matrix (Fin ((n : ℤ) - 1 + 1).toNat) (Fin m) ℚ := fun t =>
    Matrix.of fun i k => cyclicSlackMat 1 n 2 i (pairCol t k)
  have hM_t_rank : ∀ t : Fin q, HasNonnegFactRank (M_t t) r := fun t =>
    hasNonnegFactRank_colSelect (pairCol t) (fun _ _ => rfl) hrank2
  have hprod_rank := hasNonnegFactRank_prod_fin hq M_t hM_t_rank
  have hprod_eq : (Matrix.of fun i k => ∏ t : Fin q, M_t t i k) = cyclicSlackMat 1 n (2 * q) := by
    ext i k
    simp only [Matrix.of_apply, M_t, cyclicSlackMat, cyclicSlackFun]
    rw [(hPChoice k).2.2 (fun j => |(j : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|)]
    have hlen : (PChoice k).length = q := (hPChoice k).1
    have hmap_prod : (∏ t : Fin q, ∏ j ∈ (galeList 1 n 2)[pairCol t k],
        |(j : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|) =
        ((PChoice k).map fun T : Finset ℤ =>
          ∏ j ∈ T, |(j : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|).prod := by
      have hcongr : (fun t : Fin q => ∏ j ∈ (galeList 1 n 2)[pairCol t k],
          |(j : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|) =
          fun t : Fin q => ∏ j ∈ (PChoice k)[t.val]'(by omega),
            |(j : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| := by
        funext t; rw [hpairCol_eq t k]
      rw [hcongr]
      exact fin_prod_getElem_eq_list_map_prod (PChoice k) hlen
        (fun T : Finset ℤ => ∏ j ∈ T, |(j : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|)
    exact hmap_prod
  rw [hprod_eq] at hprod_rank
  exact cyclicPolyIcc_xcLe_of_hasNonnegFactRank (by omega) hspand hprod_rank

end EvenDimLemma3

/-! ## Section 3: Odd-Dimension Reduction (`[BFM14-E4]`), `Theorem 5`, and LP Corollary -/

section OddDimAndTheorem5

/-- **Boundary Endpoint Lemma (`Lemma 4`, `[BFM14-E4]`):** every `(2q + 1)`-element Gale-even
subset `S` of `[1, n]` (`1 ≤ q`, `2q + 1 < n`) contains `1` or `n`. -/
theorem lemma4_gale_endpoint_mem {n q : ℕ} (hq : 1 ≤ q) (hd : 2 * q + 1 < n)
    {S : Finset ℤ} (hS : IsGaleEven 1 n (2 * q + 1) S) :
    (1 : ℤ) ∈ S ∨ (n : ℤ) ∈ S := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hn1, hnn⟩
  have hfil : (S.filter fun j => (1 : ℤ) ≤ j ∧ j ≤ (n : ℤ)) = S := by
    ext j
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hjS
    exact Finset.mem_Icc.mp (hS.1 hjS)
  have hev := hS.2.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    (n : ℤ) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega) hn1 hnn
  rw [hfil, hS.2.1] at hev
  exact absurd hev (by
    rintro ⟨k, hk⟩
    omega)

/-- **Erasing `1` from a `(2q + 1)`-element Gale-even subset `S ⊆ [1, n]` containing `1`
yields a `2q`-element Gale-even subset of `[2, n]`.** -/
theorem lemma4_erase_one_mem_galeSets {n q : ℕ} {S : Finset ℤ}
    (hS : IsGaleEven 1 n (2 * q + 1) S) (h1 : (1 : ℤ) ∈ S) :
    S.erase 1 ∈ galeSets 2 n (2 * q) := by
  rw [mem_galeSets_iff]
  refine ⟨fun j hj => ?_, ?_, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2 => ?_⟩
  · simp only [Finset.mem_erase] at hj
    have := Finset.mem_Icc.mp (hS.1 hj.2)
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  · have hScard := hS.2.1
    have h := Finset.card_erase_add_one h1
    omega
  · have h1_b := Finset.mem_Icc.mp hℓ₁
    have h2_b := Finset.mem_Icc.mp hℓ₂
    have hn1_S : ℓ₁ ∉ S := fun h => hn1 (Finset.mem_erase.mpr ⟨by omega, h⟩)
    have hn2_S : ℓ₂ ∉ S := fun h => hn2 (Finset.mem_erase.mpr ⟨by omega, h⟩)
    have hfil : ((S.erase 1).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) =
        S.filter (fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hjS⟩, h1, h2⟩; exact ⟨hjS, h1, h2⟩
      · rintro ⟨hjS, h1, h2⟩; exact ⟨⟨by omega, hjS⟩, h1, h2⟩
    rw [hfil]
    exact hS.2.2 ℓ₁ (Finset.mem_Icc.mpr ⟨by omega, h1_b.2⟩)
      ℓ₂ (Finset.mem_Icc.mpr ⟨by omega, h2_b.2⟩) hlt hn1_S hn2_S

/-- **Erasing `n` from a `(2q + 1)`-element Gale-even subset `S ⊆ [1, n]` containing `n`
yields a `2q`-element Gale-even subset of `[1, n - 1]`.** -/
theorem lemma4_erase_n_mem_galeSets {n q : ℕ} {S : Finset ℤ}
    (hS : IsGaleEven 1 n (2 * q + 1) S) (hn_mem : (n : ℤ) ∈ S) :
    S.erase (n : ℤ) ∈ galeSets 1 ((n - 1 : ℕ) : ℤ) (2 * q) := by
  have hn1 : 1 ≤ n := by
    have := Finset.mem_Icc.mp (hS.1 hn_mem)
    omega
  rw [mem_galeSets_iff]
  refine ⟨fun j hj => ?_, ?_, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1' hn2' => ?_⟩
  · simp only [Finset.mem_erase] at hj
    have := Finset.mem_Icc.mp (hS.1 hj.2)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  · have hScard := hS.2.1
    have h := Finset.card_erase_add_one hn_mem
    omega
  · have h1_b := Finset.mem_Icc.mp hℓ₁
    have h2_b := Finset.mem_Icc.mp hℓ₂
    have hn1_S : ℓ₁ ∉ S := fun h => hn1' (Finset.mem_erase.mpr ⟨by omega, h⟩)
    have hn2_S : ℓ₂ ∉ S := fun h => hn2' (Finset.mem_erase.mpr ⟨by omega, h⟩)
    have hfil : ((S.erase (n : ℤ)).filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) =
        S.filter (fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hjS⟩, h1, h2⟩; exact ⟨hjS, h1, h2⟩
      · rintro ⟨hjS, h1, h2⟩; exact ⟨⟨by omega, hjS⟩, h1, h2⟩
    rw [hfil]
    exact hS.2.2 ℓ₁ (Finset.mem_Icc.mpr ⟨h1_b.1, by omega⟩)
      ℓ₂ (Finset.mem_Icc.mpr ⟨h2_b.1, by omega⟩) hlt hn1_S hn2_S

/-- **`Lemma 4` (Bogomolov–Fiorini–Maksimenko–Pashkovich, `[BFM14-E4]`):**
for `q ≥ 1` and `2q + 1 < n`, `xc(P_n^{2q+1}) ≤ 2 · xc(P_{n-1}^{2q})`. -/
theorem lemma4_oddDim_xcLe {n q r : ℕ} (hq : 1 ≤ q) (hd : 2 * q + 1 < n)
    (hprev : xcLe (cyclicPoly (n - 1) (2 * q)) r) :
    xcLe (cyclicPoly n (2 * q + 1)) (2 * r) := by
  classical
  have hspan_top : 2 * q + 1 < ((n : ℤ) - 1 + 1).toNat := by omega
  have hspan_shift : 2 * q < ((n : ℤ) - 2 + 1).toNat := by omega
  have hspan_sub : 2 * q < ((((n - 1 : ℕ) : ℤ) - 1 + 1).toNat) := by omega
  have haff_shift : AffEquivSet (cyclicPoly (n - 1) (2 * q)) (cyclicPolyIcc 2 n (2 * q)) := by
    apply eq2_cyclicPolyIcc_affEquiv
    omega
  have hxc_shift : xcLe (cyclicPolyIcc 2 n (2 * q)) r := xcLe_of_affEquiv haff_shift hprev
  have hrank_shift : HasNonnegFactRank (cyclicSlackMat 2 n (2 * q)) r :=
    hasNonnegFactRank_cyclicSlackMat_of_xcLe (by omega) (by omega) hspan_shift hxc_shift
  have hrank_sub : HasNonnegFactRank (cyclicSlackMat 1 (n - 1 : ℕ) (2 * q)) r :=
    hasNonnegFactRank_cyclicSlackMat_of_xcLe (by omega) (by omega) hspan_sub hprev
  let nrow : ℕ := ((n : ℤ) - 1 + 1).toNat
  have hnrow : nrow = n := by dsimp [nrow]; omega
  let m := (galeList 1 n (2 * q + 1)).length
  let m₁ := (galeList 2 n (2 * q)).length
  let m₂ := (galeList 1 (n - 1 : ℕ) (2 * q)).length
  let n₁ : ℕ := ((n : ℤ) - 2 + 1).toNat
  let n₂ : ℕ := (((n - 1 : ℕ) : ℤ) - 1 + 1).toNat
  let rowScale₁ : Fin nrow → ℚ := fun i => (i.val : ℚ)
  let M₁ : Matrix (Fin nrow) (Fin m₁) ℚ := Matrix.of fun i k =>
    if h0 : i.val = 0 then 0
    else rowScale₁ i * cyclicSlackMat 2 n (2 * q) ⟨i.val - 1, by omega⟩ k
  have hrank_M₁ : HasNonnegFactRank M₁ r := by
    refine hasNonnegFactRank_rowScaleColSelect (n := n₁) (n' := nrow) (m := m₁) (m' := m₁)
      id rowScale₁ (fun i => by dsimp only [rowScale₁]; exact Nat.cast_nonneg _) ?_ hrank_shift
    intro i
    by_cases h0 : i.val = 0
    · left
      intro j
      dsimp only [M₁, Matrix.of_apply]
      split_ifs
      rfl
    · right
      refine ⟨⟨i.val - 1, by omega⟩, fun j => ?_⟩
      dsimp only [M₁, Matrix.of_apply]
      split_ifs
      rfl
  let rowScale₂ : Fin nrow → ℚ := fun i => ((n - 1 - i.val : ℕ) : ℚ)
  let M₂ : Matrix (Fin nrow) (Fin m₂) ℚ := Matrix.of fun i k =>
    if htop : n - 1 ≤ i.val then 0
    else rowScale₂ i * cyclicSlackMat 1 (n - 1 : ℕ) (2 * q) ⟨i.val, by omega⟩ k
  have hrank_M₂ : HasNonnegFactRank M₂ r := by
    refine hasNonnegFactRank_rowScaleColSelect (n := n₂) (n' := nrow) (m := m₂) (m' := m₂)
      id rowScale₂ (fun i => by dsimp only [rowScale₂]; exact Nat.cast_nonneg _) ?_ hrank_sub
    intro i
    by_cases htop : n - 1 ≤ i.val
    · left
      intro j
      dsimp only [M₂, Matrix.of_apply]
      split_ifs
      rfl
    · right
      refine ⟨⟨i.val, by omega⟩, fun j => ?_⟩
      dsimp only [M₂, Matrix.of_apply]
      split_ifs
      rfl
  let pred : Fin m → Bool := fun j => decide ((1 : ℤ) ∈ (galeList 1 n (2 * q + 1))[j])
  have hbranch1 : ∀ j : Fin m, pred j = true →
      ∃ j₁ : Fin m₁, ∀ i : Fin nrow, cyclicSlackMat 1 n (2 * q + 1) i j = M₁ i j₁ := by
    intro j hp
    have h1_mem : (1 : ℤ) ∈ (galeList 1 n (2 * q + 1))[j] := of_decide_eq_true hp
    have hS := galeList_getElem_isGaleEven 1 n (2 * q + 1) j
    have hS₁ := lemma4_erase_one_mem_galeSets hS h1_mem
    obtain ⟨j₁, hj₁⟩ := exists_galeList_index hS₁
    refine ⟨j₁, fun i => ?_⟩
    simp only [cyclicSlackMat, cyclicSlackFun, M₁, Matrix.of_apply, hj₁]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      exact Finset.prod_eq_zero h1_mem (by simp)
    · simp only [h0, ↓reduceDIte, rowScale₁]
      have hsplit : (∏ x ∈ (galeList 1 n (2 * q + 1))[j],
          |(x : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|) =
          |(1 : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| *
            ∏ x ∈ (galeList 1 n (2 * q + 1))[j].erase 1,
              |(x : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| :=
        (Finset.mul_prod_erase _ _ h1_mem).symm
      rw [hsplit]
      have hfac : |(1 : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| = (i.val : ℚ) := by
        have hpos : (0 : ℚ) ≤ (i.val : ℚ) := Nat.cast_nonneg _
        have hneg : (1 : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ) = -(i.val : ℚ) := by
          push_cast; ring
        rw [hneg, abs_neg, abs_of_nonneg hpos]
      have hcoord : ((2 + ((⟨i.val - 1, by omega⟩ : Fin n₁).val : ℤ) : ℤ) : ℚ) =
          ((1 + (i.val : ℤ) : ℤ) : ℚ) := by
        dsimp
        have h1 : (i.val - 1 : ℕ) + 1 = i.val := Nat.sub_add_cancel (by omega)
        push_cast
        linarith [show ((i.val - 1 : ℕ) : ℚ) + 1 = (i.val : ℚ) by exact_mod_cast h1]
      rw [hfac, hcoord]
  have hbranch2 : ∀ j : Fin m, pred j = false →
      ∃ j₂ : Fin m₂, ∀ i : Fin nrow, cyclicSlackMat 1 n (2 * q + 1) i j = M₂ i j₂ := by
    intro j hp
    have h1_nmem : (1 : ℤ) ∉ (galeList 1 n (2 * q + 1))[j] := of_decide_eq_false hp
    have hS := galeList_getElem_isGaleEven 1 n (2 * q + 1) j
    have hn_mem : (n : ℤ) ∈ (galeList 1 n (2 * q + 1))[j] :=
      (lemma4_gale_endpoint_mem hq hd hS).resolve_left h1_nmem
    have hS₂ := lemma4_erase_n_mem_galeSets hS hn_mem
    obtain ⟨j₂, hj₂⟩ := exists_galeList_index hS₂
    refine ⟨j₂, fun i => ?_⟩
    simp only [cyclicSlackMat, cyclicSlackFun, M₂, Matrix.of_apply, hj₂]
    by_cases htop : n - 1 ≤ i.val
    · have hi_eq : i.val = n - 1 := by omega
      have h1i : (1 + (i.val : ℤ) : ℤ) = (n : ℤ) := by omega
      simp only [htop, ↓reduceDIte, h1i]
      exact Finset.prod_eq_zero hn_mem (by simp)
    · simp only [htop, ↓reduceDIte, rowScale₂]
      have hsplit : (∏ x ∈ (galeList 1 n (2 * q + 1))[j],
          |(x : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)|) =
          |((n : ℤ) : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| *
            ∏ x ∈ (galeList 1 n (2 * q + 1))[j].erase (n : ℤ),
              |(x : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| :=
        (Finset.mul_prod_erase _ _ hn_mem).symm
      rw [hsplit]
      have hfac : |((n : ℤ) : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ)| =
          ((n - 1 - i.val : ℕ) : ℚ) := by
        have hi_le : i.val ≤ n - 1 := by omega
        have hpos : (0 : ℚ) ≤ ((n - 1 - i.val : ℕ) : ℚ) := Nat.cast_nonneg _
        have heq : ((n : ℤ) : ℚ) - ((1 + (i.val : ℤ) : ℤ) : ℚ) = ((n - 1 - i.val : ℕ) : ℚ) := by
          have hadd : (n - 1 - i.val) + 1 + i.val = n := by omega
          have hadd_q : ((n - 1 - i.val : ℕ) : ℚ) + 1 + (i.val : ℚ) = (n : ℚ) := by
            exact_mod_cast hadd
          push_cast
          linarith
        rw [heq, abs_of_nonneg hpos]
      rw [hfac]
  have hpart := hasNonnegFactRank_colPartition pred hbranch1 hbranch2 hrank_M₁ hrank_M₂
  have h2r : r + r = 2 * r := by omega
  rw [h2r] at hpart
  exact cyclicPolyIcc_xcLe_of_hasNonnegFactRank (by omega) hspan_top hpart

/-- **Even-Dimension Case of `Theorem 5` (sharper bound without the leading factor of `2`):**
for `1 ≤ q` and `2q < n`, `xc(P_n^{2q}) ≤ (2 ⌊log₂(n - 1)⌋ + 2)^q`. -/
theorem thm5_cyclicPoly_evenDim_xcLe {n q : ℕ} (hq : 1 ≤ q) (hd : 2 * q < n) :
    xcLe (cyclicPoly n (2 * q)) ((2 * Nat.log 2 (n - 1) + 2) ^ q) :=
  lemma3_evenDim_xcLe hq hd (lemma1_cyclicPoly_dimTwo_xcLe n (by omega))

/-- **`Theorem 5` (Bogomolov–Fiorini–Maksimenko–Pashkovich, 2015, §4.3 pure-`ℚ`):**
for all integers `d ≥ 2` and `n > d`, the cyclic polytope `P_n^d` has extension complexity
`xc(P_n^d) ≤ 2 · (2 ⌊log₂(n - 1)⌋ + 2)^{⌊d/2⌋}`. -/
theorem thm5_cyclicPoly_xcLe {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) :
    xcLe (cyclicPoly n d) (2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2)) := by
  rcases Nat.even_or_odd d with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq : 1 ≤ q := by omega
    have h2q : q + q = 2 * q := by omega
    rw [h2q] at hdn ⊢
    have heven := thm5_cyclicPoly_evenDim_xcLe hq hdn
    have hdiv : (2 * q) / 2 = q := by omega
    rw [hdiv]
    exact xcLe_mono heven (by omega)
  · have hq : 1 ≤ q := by omega
    have hprev2 : xcLe (cyclicPoly (n - 1) 2) (2 * Nat.log 2 (n - 1) + 2) := by
      have h1 := lemma1_cyclicPoly_dimTwo_xcLe (n - 1) (by omega)
      have hlog : Nat.log 2 (n - 1 - 1) ≤ Nat.log 2 (n - 1) :=
        Nat.log_mono_right (by omega)
      exact xcLe_mono h1 (by omega)
    have hprev : xcLe (cyclicPoly (n - 1) (2 * q)) ((2 * Nat.log 2 (n - 1) + 2) ^ q) :=
      lemma3_evenDim_xcLe hq (by omega) hprev2
    have hodd := lemma4_oddDim_xcLe hq hdn hprev
    have hdiv : (2 * q + 1) / 2 = q := by omega
    rwa [hdiv]

/-- **Constructive Linear Optimization Corollary of `Theorem 5`:**
for every `2 ≤ d < n`, `cyclicPoly n d` admits a bounded rational extended formulation `E` with
`f ≤ 2 · (2 ⌊log₂(n - 1)⌋ + 2)^{⌊d/2⌋}` inequality constraints whose linear objective
lower-bounding condition over `E.poly` is equivalent to that over `cyclicPoly n d`. -/
theorem thm5_cyclicPoly_lp_ext {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n) :
    ∃ (f : ℕ) (_ : f ≤ 2 * (2 * Nat.log 2 (n - 1) + 2) ^ (d / 2))
      (E : RationalPolytopeExt (cyclicPoly n d) f),
      ∀ (c : Fin d → ℚ) (γ : ℚ),
        (∀ x ∈ cyclicPoly n d, γ ≤ c ⬝ᵥ x) ↔
          (∀ y ∈ E.poly,
            γ ≤ (fun j : Fin E.dimQ =>
              c ⬝ᵥ E.proj (fun i => if i.val = j.val then 1 else 0)) ⬝ᵥ y + c ⬝ᵥ E.shift) := by
  obtain ⟨f, hf, ⟨E⟩⟩ := thm5_cyclicPoly_xcLe hd2 hdn
  have hdot_adj : ∀ (c : Fin d → ℚ) (y : Fin E.dimQ → ℚ),
      c ⬝ᵥ E.proj y =
        (fun j : Fin E.dimQ => c ⬝ᵥ E.proj (fun i => if i.val = j.val then 1 else 0)) ⬝ᵥ y := by
    intro c y
    let basis : Fin E.dimQ → Fin E.dimQ → ℚ := fun j i => if i.val = j.val then 1 else 0
    have hy_sum : y = ∑ j : Fin E.dimQ, y j • basis j := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis]
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    have hpy : E.proj y = ∑ j : Fin E.dimQ, y j • E.proj (basis j) := by
      conv_lhs => rw [hy_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => LinearMap.map_smul E.proj (y j) _
    rw [hpy, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  refine ⟨f, hf, E, fun c γ => ?_⟩
  have hproj := E.proj_eq
  constructor
  · intro h y hy
    have hx : E.proj y + E.shift ∈ cyclicPoly n d :=
      (Set.ext_iff.mp hproj _).mp ⟨y, hy, rfl⟩
    have hle := h (E.proj y + E.shift) hx
    rw [dotProduct_add, hdot_adj] at hle
    exact hle
  · intro h x hx
    rw [← hproj] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hle := h y hy
    rw [dotProduct_add, hdot_adj]
    exact hle

/-- **Concrete `2D` base verification `[BFM14-E3]`:** `P_6^2` has `xc(P_6^2) ≤ 6`. -/
theorem cyclicPoly_six_dimTwo_xcLe : xcLe (cyclicPoly 6 2) 6 :=
  cyclicPoly_dimTwo_xcLe_n (by omega)

/-- **Concrete quasi-polynomial bound witness (`n = 1024, d = 6`):**
`Theorem 5` guarantees `xc(P_{1024}^6) ≤ 16000` (whereas Gale facets exceed `C(1021, 3) = 176851680`). -/
theorem thm5_cyclicPoly_1024_6_xcLe :
    xcLe (cyclicPoly 1024 6) 16000 := by
  have h := thm5_cyclicPoly_xcLe (n := 1024) (d := 6) (by omega) (by omega)
  have hval : 2 * (2 * Nat.log 2 (1024 - 1) + 2) ^ (6 / 2) = 16000 := by decide
  rwa [hval] at h

end OddDimAndTheorem5

end PNP.BogomolovFM14CyclicPolytopeTheorem
