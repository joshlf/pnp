/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CELS18SeriesParallelMultilinearCore

/-!
# `CELS '18` Parameter Contract, Segment Restrictions, and Base Case `Δ = 1`

This module formalizes the parameter contract, disjoint-segment random restriction spaces, and the
product-depth `Δ = 1` base case (`CELS '18` Lemmas 18–19 and Footnote 16) for Suryajith Chillara,
Christian Engels, Nutan Limaye, and Srikanth Srinivasan, *"A Near-Optimal Depth-Hierarchy Theorem
for Small-Depth Multilinear Circuits"*, *Proc. 59th IEEE Symposium on Foundations of Computer
Science (FOCS 2018)*, `https://doi.org/10.1109/focs.2018.00092` (OA `arXiv:1804.02520`):

1. **Inductive Parameter Contract & Segment Restrictions (`Section 1`):**
   - `CELSParams` (explicit finite parameter contract with positive exponent scale `q` representing
     `k^{+0.1}`), `SegSample`, `segProbSpace`, `multiSegProbSpace`, `SegFamily`, and `relrk`
     factorization lemmas (`relrk_blockProd_apply_le`).
2. **Base Case `Δ = 1` (`Section 2`, `CELS '18` Lemmas 18–19 & Footnote 16):**
   - `pi_disjoint_blocks_chernoff_lower`: disjoint coordinate-block Chernoff lower tail.
   - `seg0_unbias_ge` (`Lemma 18`), `seg0LinearGood_prob_ge` (`Lemma 19`), and `cels_thm16_base`
     closing both `t ≤ M / 500` and `t > M / 500` via the self-contained Footnote 16 Turán greedy
     independent-set bound (`read16_conflict_indep_set`).
-/

namespace PNP.CELS18BaseCase

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.ConstDepthMultilinearCircuitCore
open PNP.CELS18SeriesParallelMultilinearCore

private theorem mem_foldr_union_iff {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (x : α) :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      exact ⟨fun h => h.elim (fun ha => ⟨a, Or.inl rfl, ha⟩) (fun ⟨s, hs, hx⟩ => ⟨s, Or.inr hs, hx⟩),
        fun ⟨s, hs, hx⟩ => hs.elim (fun h => Or.inl (h ▸ hx)) (fun h => Or.inr ⟨s, h, hx⟩)⟩

/-!
## Section 1. Parameter Contract, Segment Restrictions, and Formula Relative-Rank Algebra
-/

/-- Explicit finite parameter contract for `CELS '18` Theorem 16, avoiding asymptotic `o(1)`
notation while witnessing all regimes up to `Δ = o(log n / log log n)`. Here `q : ℝ` plays the
positive role of `k^{+0.1}` (explicitly guarding against the `k^{-0.1}` sign typo in
`arXiv:1804.02520` Theorem 16). -/
structure CELSParams where
  -- Segment branching factor `m`.
  m : Nat
  -- Auxiliary scale parameter `k` (`k^20 ≤ m`).
  k : Nat
  -- Explicit positive exponent scale `q` (`1 ≤ q`, `q^10 ≤ k`).
  q : ℝ
  -- Upper bound `Δmax` on the ambient product-depth `Δ'`.
  Δmax : Nat
  -- Lower threshold on `k` ensuring all explicit numeric inequalities hold cleanly.
  hk_ge : 10 ^ 6 ≤ k
  -- Branching lower bound `k^20 ≤ m`.
  hm_ge : k ^ 20 ≤ m
  -- Lower bound `1 ≤ q`.
  hq_ge : 1 ≤ q
  -- Upper bound `q^10 ≤ k`.
  hq_le : q ^ 10 ≤ (k : ℝ)
  -- Positive depth bound `1 ≤ Δmax`.
  hΔmax_pos : 1 ≤ Δmax
  -- Growth cap bounding `log(n_{Δmax} + 1)` against `k / (20000 * q)` so Proposition 6
  -- absorbs `(t + 1)^{⌈3q⌉}` inside Case 1.
  hlog_cap : (3 * q + 2) * Real.log ((celsNumVars m Δmax + 1 : Nat) : ℝ) + 2 * q ≤ (k : ℝ) / 20000

/-- Every `CELSParams` satisfies `1 ≤ m`. -/
theorem CELSParams.hm_pos (P : CELSParams) : 1 ≤ P.m := by
  have hk1 : 1 ≤ P.k := by have := P.hk_ge; omega
  exact le_trans (one_le_pow₀ hk1) P.hm_ge

/-- Every `CELSParams` satisfies `q ≤ k`. -/
theorem CELSParams.hq_le_k (P : CELSParams) : P.q ≤ (P.k : ℝ) := by
  have h1 : P.q ≤ P.q ^ 10 := le_self_pow₀ P.hq_ge (by norm_num)
  linarith [P.hq_le]

/-- Single-segment sample type at sub-depth `d`: one coordinate of `CELSRestrSample m (d + 1)`,
representing an independent run of Sampling Algorithm `A` on a `2 * celsNumVars m d`-variable
segment (`E_1` on half `0`, `E_2` on half `1`, or `E_3` path-edge selection). -/
abbrev SegSample (m d : Nat) : Type :=
  CELSRestrSample m d ⊕ CELSRestrSample m d ⊕ (Fin (celsNumVars m d) × Fin (celsNumVars m d))

/-- Point probability of a single-segment sample `s : SegSample m d`. -/
noncomputable def segSampleProb (m d : Nat) : SegSample m d → ℝ
  | .inl ω₁ => (1 / 3 : ℝ) * celsSampleProb m d ω₁
  | .inr (.inl ω₂) => (1 / 3 : ℝ) * celsSampleProb m d ω₂
  | .inr (.inr _) => (1 / 3 : ℝ) / ((celsNumVars m d : ℝ) ^ 2)

/-- Nonnegativity of `segSampleProb`. -/
theorem segSampleProb_nonneg (m d : Nat) (s : SegSample m d) : 0 ≤ segSampleProb m d s := by
  rcases s with ω₁ | ω₂ | ⟨_, _⟩
  · exact mul_nonneg (by norm_num) (celsSampleProb_nonneg m d ω₁)
  · exact mul_nonneg (by norm_num) (celsSampleProb_nonneg m d ω₂)
  · unfold segSampleProb; positivity

/-- Total probability mass of `segSampleProb` equals `1`. -/
theorem segSampleProb_sum_one {m : Nat} (hm : 1 ≤ m) (d : Nat) :
    ∑ s : SegSample m d, segSampleProb m d s = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ ω : CELSRestrSample m d, segSampleProb m d (.inl ω) = 1 / 3 := by
    simp only [segSampleProb, ← Finset.mul_sum, celsSampleProb_sum_one hm d, mul_one]
  have h2 : ∑ ω : CELSRestrSample m d, segSampleProb m d (.inr (.inl ω)) = 1 / 3 := by
    simp only [segSampleProb, ← Finset.mul_sum, celsSampleProb_sum_one hm d, mul_one]
  have h3 : ∑ p : Fin (celsNumVars m d) × Fin (celsNumVars m d),
      segSampleProb m d (.inr (.inr p)) = 1 / 3 := by
    simp only [segSampleProb, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    have hpos : (celsNumVars m d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (celsNumVars_pos hm d))
    field_simp [hpos]
    push_cast; ring
  rw [h1, h2, h3]; ring

/-- Single-segment probability space for Sampling Algorithm `A`. -/
noncomputable def segProbSpace {m : Nat} (hm : 1 ≤ m) (d : Nat) :
    FinProbSpace (SegSample m d) where
  prob := segSampleProb m d
  nonneg := segSampleProb_nonneg m d
  sum_one := segSampleProb_sum_one hm d

/-- Product probability space over `M` independent `SegSample m d` restrictions. -/
noncomputable def multiSegProbSpace {m : Nat} (hm : 1 ≤ m) (d M : Nat) :
    FinProbSpace (Fin M → SegSample m d) :=
  FinProbSpace.pi (fun _ : Fin M => segProbSpace hm d)

/-- Exact identification between `celsProbSpace hm (d + 1)` and `multiSegProbSpace hm d m`. -/
theorem celsProbSpace_succ_eq_multiSeg {m : Nat} (hm : 1 ≤ m) (d : Nat)
    (ω : CELSRestrSample m (d + 1)) :
    (celsProbSpace hm (d + 1)).prob ω = (multiSegProbSpace hm d m).prob ω := by
  change celsSampleProb m (d + 1) ω = ∏ i : Fin m, segSampleProb m d (ω i)
  unfold celsSampleProb
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ω i with
  | inl _ => rfl
  | inr r => cases r <;> rfl

/-- Embed `(b, x) : Fin 2 × Fin (celsNumVars m d)` into a single segment `Fin (2 * celsNumVars m d)`. -/
def segHalfEmb (m d : Nat) (b : Fin 2) : Fin (celsNumVars m d) ↪ Fin (2 * celsNumVars m d) where
  toFun x := ⟨b.val * celsNumVars m d + x.val, by
    have hb : b.val ≤ 1 := by have := b.isLt; omega
    have hx : x.val < celsNumVars m d := x.isLt
    have h1 : b.val * celsNumVars m d ≤ 1 * celsNumVars m d := Nat.mul_le_mul_right _ hb
    omega⟩
  inj' x y h := by
    have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)

/-- The two half-segment embeddings `b = 0` and `b = 1` have disjoint images. -/
theorem segHalfEmb_disjoint {m d : Nat} {b₁ b₂ : Fin 2} (h : b₁ ≠ b₂) :
    Disjoint (Finset.univ.image (segHalfEmb m d b₁)) (Finset.univ.image (segHalfEmb m d b₂)) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hv₁
  obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp hv₂
  have hv : b₂.val * celsNumVars m d + x₂.val = b₁.val * celsNumVars m d + x₁.val :=
    congrArg Fin.val heq
  have hx₁ := x₁.isLt; have hx₂ := x₂.isLt
  fin_cases b₁ <;> fin_cases b₂
  · exact h rfl
  · simp at hv; omega
  · simp at hv; omega
  · exact h rfl

/-- Every index of a single segment `Fin (2 * celsNumVars m d)` lies in one of the two halves. -/
theorem segHalfEmb_cover {m : Nat} (hm : 1 ≤ m) (d : Nat) (u : Fin (2 * celsNumVars m d)) :
    ∃ (b : Fin 2) (x : Fin (celsNumVars m d)), segHalfEmb m d b x = u := by
  have hn := celsNumVars_pos hm d
  refine ⟨⟨u.val / celsNumVars m d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm _ _))⟩,
    ⟨u.val % celsNumVars m d, Nat.mod_lt _ hn⟩, Fin.ext ?_⟩
  change (u.val / celsNumVars m d) * celsNumVars m d + u.val % celsNumVars m d = u.val
  have := Nat.div_add_mod u.val (celsNumVars m d)
  linarith

/-- Single-segment variable restriction `VarRestr (2 * celsNumVars m d)` induced by `s : SegSample m d`. -/
def segSampleToRestr (m : Nat) (hm : 1 ≤ m) (d : Nat) (s : SegSample m d) :
    VarRestr (2 * celsNumVars m d) :=
  fun u =>
    let n := celsNumVars m d
    have hn : 0 < n := celsNumVars_pos hm d
    let b : Fin 2 := ⟨u.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm _ _))⟩
    let x : Fin n := ⟨u.val % n, Nat.mod_lt _ hn⟩
    match s with
    | .inl ω₁ => if b = 0 then celsSampleToRestr m hm d ω₁ x else .zero
    | .inr (.inl ω₂) => if b = 1 then celsSampleToRestr m hm d ω₂ x else .zero
    | .inr (.inr (x₁, x₂)) =>
        if b = 0 then
          if x = x₁ then .keepY else if x ∈ celsPathSet m hm d x₁ then .one else .zero
        else
          if x = x₂ then .keepZ else if x ∈ celsPathSet m hm d x₂ then .one else .zero

/-- Evaluation of `segSampleToRestr` on `segHalfEmb m d b x`. -/
theorem segSampleToRestr_halfEmb {m : Nat} (hm : 1 ≤ m) (d : Nat) (s : SegSample m d)
    (b : Fin 2) (x : Fin (celsNumVars m d)) :
    segSampleToRestr m hm d s (segHalfEmb m d b x) =
      match s with
      | .inl ω₁ => if b = 0 then celsSampleToRestr m hm d ω₁ x else .zero
      | .inr (.inl ω₂) => if b = 1 then celsSampleToRestr m hm d ω₂ x else .zero
      | .inr (.inr (x₁, x₂)) =>
          if b = 0 then
            if x = x₁ then .keepY else if x ∈ celsPathSet m hm d x₁ then .one else .zero
          else
            if x = x₂ then .keepZ else if x ∈ celsPathSet m hm d x₂ then .one else .zero := by
  have hn : 0 < celsNumVars m d := celsNumVars_pos hm d
  have hdiv : (b.val * celsNumVars m d + x.val) / celsNumVars m d = b.val := by
    have : b.val * celsNumVars m d + x.val = x.val + celsNumVars m d * b.val := by ring
    rw [this, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, zero_add]
  have hmod : (b.val * celsNumVars m d + x.val) % celsNumVars m d = x.val := by
    have : b.val * celsNumVars m d + x.val = x.val + celsNumVars m d * b.val := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
  have hb : (⟨(segHalfEmb m d b x).val / celsNumVars m d,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (segHalfEmb m d b x).isLt (Nat.mul_comm _ _))⟩ : Fin 2) = b :=
    Fin.ext hdiv
  have hx : (⟨(segHalfEmb m d b x).val % celsNumVars m d, Nat.mod_lt _ hn⟩ : Fin (celsNumVars m d)) = x :=
    Fin.ext hmod
  unfold segSampleToRestr
  dsimp only
  rw [hb, hx]

/-- Canonical segment embedding `Fin m → Fin (2 * celsNumVars m d) ↪ Fin (celsNumVars m (d + 1))`
for the top-level segments of `X^{(d + 1)}`. -/
def celsTopSegEmb (m d : Nat) (i : Fin m) :
    Fin (2 * celsNumVars m d) ↪ Fin (celsNumVars m (d + 1)) where
  toFun u := ⟨i.val * (2 * celsNumVars m d) + u.val, by
    rw [celsNumVars_succ]
    have hmul : (i.val + 1) * (2 * celsNumVars m d) ≤ m * (2 * celsNumVars m d) :=
      Nat.mul_le_mul_right _ i.isLt
    have h1 : (i.val + 1) * (2 * celsNumVars m d) =
        i.val * (2 * celsNumVars m d) + 2 * celsNumVars m d := by ring
    have h2 : 2 * m * celsNumVars m d = m * (2 * celsNumVars m d) := by ring
    omega⟩
  inj' x y h := by
    have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)

/-- `celsTopSegEmb` composed with `segHalfEmb` agrees with `celsHalfEmb`. -/
theorem celsTopSegEmb_segHalfEmb (m d : Nat) (i : Fin m) (b : Fin 2) (x : Fin (celsNumVars m d)) :
    celsTopSegEmb m d i (segHalfEmb m d b x) = celsHalfEmb m d i b x := by
  apply Fin.ext
  change i.val * (2 * celsNumVars m d) + (b.val * celsNumVars m d + x.val) =
    (2 * i.val + b.val) * celsNumVars m d + x.val
  ring

/-- Distinct top-level segments of `X^{(d + 1)}` are pairwise disjoint. -/
theorem celsTopSegEmb_disjoint {m d : Nat} {i j : Fin m} (hij : i ≠ j) :
    Disjoint (Finset.univ.image (celsTopSegEmb m d i)) (Finset.univ.image (celsTopSegEmb m d j)) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hvi
  obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hvj
  have hv : j.val * (2 * celsNumVars m d) + u₂.val = i.val * (2 * celsNumVars m d) + u₁.val :=
    congrArg Fin.val heq
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hu₁ := u₁.isLt; have hu₂ := u₂.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : (i.val + 1) * (2 * celsNumVars m d) ≤ j.val * (2 * celsNumVars m d) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, one_mul] at hmul; omega
  · have hmul : (j.val + 1) * (2 * celsNumVars m d) ≤ i.val * (2 * celsNumVars m d) :=
      Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at hmul; omega

/-- A `SegFamily m d M n` specifies `M` pairwise-disjoint `X^{(d+1)}`-segments inside `Fin n`,
each with an active subset `X'_j ⊆ X_j` of density at least `ε`, plus fixed ambient disjoint
variable sets `Y'` and `Z'` outside the segments. -/
structure SegFamily (m d M n : Nat) where
  -- Disjoint embeddings of the `M` segments into `Fin n`.
  emb : Fin M → Fin (2 * celsNumVars m d) ↪ Fin n
  -- Distinct segments have disjoint images.
  disjoint_segs : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ →
    Disjoint (Finset.univ.image (emb j₁)) (Finset.univ.image (emb j₂))
  -- Active subset `X'_j ⊆ Fin (2 * celsNumVars m d)` inside each segment `j`.
  activeLocal : Fin M → Finset (Fin (2 * celsNumVars m d))
  -- Ambient fixed `Y'` variables outside all `M` segments.
  yExt : Finset (Fin n)
  -- Ambient fixed `Z'` variables outside all `M` segments.
  zExt : Finset (Fin n)
  -- `Y'` and `Z'` are disjoint.
  disjoint_yzExt : Disjoint yExt zExt
  -- `Y'` is disjoint from every segment image.
  disjoint_yExt_segs : ∀ j : Fin M, Disjoint yExt (Finset.univ.image (emb j))
  -- `Z'` is disjoint from every segment image.
  disjoint_zExt_segs : ∀ j : Fin M, Disjoint zExt (Finset.univ.image (emb j))

/-- Full image `X_j ⊆ Fin n` of segment `j`. -/
def SegFamily.segSet {m d M n : Nat} (G : SegFamily m d M n) (j : Fin M) : Finset (Fin n) :=
  Finset.univ.image (G.emb j)

/-- Active image `X'_j ⊆ X_j ⊆ Fin n` of segment `j`. -/
def SegFamily.activeSet {m d M n : Nat} (G : SegFamily m d M n) (j : Fin M) : Finset (Fin n) :=
  (G.activeLocal j).image (G.emb j)

/-- Total active segment set `X' = ⋃_j X'_j`. -/
def SegFamily.allActive {m d M n : Nat} (G : SegFamily m d M n) : Finset (Fin n) :=
  Finset.univ.biUnion G.activeSet

/-- Total active domain `X' ∪ Y' ∪ Z'`. -/
def SegFamily.totalVars {m d M n : Nat} (G : SegFamily m d M n) : Finset (Fin n) :=
  G.allActive ∪ G.yExt ∪ G.zExt

/-- Combine a multi-segment sample `ω : Fin M → SegSample m d` with the ambient fixed sets `Y', Z'`
into a full `VarRestr n` (setting variables outside `⋃_j X_j ∪ Y' ∪ Z'` to `0`, preserving `Y'`
as `keepY` and `Z'` as `keepZ`, and applying `segSampleToRestr` on each segment `j`). -/
noncomputable def SegFamily.toVarRestr {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) : VarRestr n :=
  fun v =>
    if h : ∃ j : Fin M, ∃ u : Fin (2 * celsNumVars m d), G.emb j u = v then
      let j := Classical.choose h
      let u := Classical.choose (Classical.choose_spec h)
      segSampleToRestr m hm d (ω j) u
    else if v ∈ G.yExt then .keepY
    else if v ∈ G.zExt then .keepZ
    else .zero

/-- Evaluating `G.toVarRestr hm ω` on an embedded segment coordinate recovers `segSampleToRestr`. -/
theorem SegFamily.toVarRestr_emb {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) (j : Fin M) (u : Fin (2 * celsNumVars m d)) :
    G.toVarRestr hm ω (G.emb j u) = segSampleToRestr m hm d (ω j) u := by
  have hex : ∃ j' : Fin M, ∃ u' : Fin (2 * celsNumVars m d), G.emb j' u' = G.emb j u := ⟨j, u, rfl⟩
  unfold SegFamily.toVarRestr
  simp only [hex, ↓reduceDIte]
  set j' := Classical.choose hex
  set u' := Classical.choose (Classical.choose_spec hex)
  have heq : G.emb j' u' = G.emb j u := Classical.choose_spec (Classical.choose_spec hex)
  have hj : j' = j := by
    by_contra hne
    have hdisj := G.disjoint_segs hne
    have hm1 : G.emb j u ∈ Finset.univ.image (G.emb j') :=
      Finset.mem_image.mpr ⟨u', Finset.mem_univ _, heq⟩
    have hm2 : G.emb j u ∈ Finset.univ.image (G.emb j) :=
      Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  rw [hj] at heq
  have hu : u' = u := (G.emb j).injective heq
  exact congrArg₂ (fun j_ u_ => segSampleToRestr m hm d (ω j_) u_) hj hu

/-- Evaluating `G.toVarRestr hm ω` on `yExt` gives `.keepY`. -/
theorem SegFamily.toVarRestr_yExt {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) {v : Fin n} (hv : v ∈ G.yExt) :
    G.toVarRestr hm ω v = .keepY := by
  have hnex : ¬ ∃ j : Fin M, ∃ u : Fin (2 * celsNumVars m d), G.emb j u = v := by
    rintro ⟨j, u, rfl⟩
    exact Finset.disjoint_left.mp (G.disjoint_yExt_segs j) hv
      (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  unfold SegFamily.toVarRestr
  simp [hnex, hv]

/-- Evaluating `G.toVarRestr hm ω` on `zExt` gives `.keepZ`. -/
theorem SegFamily.toVarRestr_zExt {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) {v : Fin n} (hv : v ∈ G.zExt) :
    G.toVarRestr hm ω v = .keepZ := by
  have hnex : ¬ ∃ j : Fin M, ∃ u : Fin (2 * celsNumVars m d), G.emb j u = v := by
    rintro ⟨j, u, rfl⟩
    exact Finset.disjoint_left.mp (G.disjoint_zExt_segs j) hv
      (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  have hny : v ∉ G.yExt := fun hy => Finset.disjoint_left.mp G.disjoint_yzExt hy hv
  unfold SegFamily.toVarRestr
  simp [hnex, hny, hv]

/-- Active surviving `Y`-variables `Ỹ' ∪ Y'` under `ω`. -/
noncomputable def SegFamily.liveY {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) : Finset (Fin n) :=
  (G.toVarRestr hm ω).ySet ∩ G.totalVars

/-- Active surviving `Z`-variables `Z̃' ∪ Z'` under `ω`. -/
noncomputable def SegFamily.liveZ {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) : Finset (Fin n) :=
  (G.toVarRestr hm ω).zSet ∩ G.totalVars

/-- `G.liveY` and `G.liveZ` are disjoint. -/
theorem SegFamily.disjoint_liveYZ {m d M n : Nat} (hm : 1 ≤ m) (G : SegFamily m d M n)
    (ω : Fin M → SegSample m d) : Disjoint (G.liveY hm ω) (G.liveZ hm ω) :=
  (G.toVarRestr hm ω).disjoint_yz.mono Finset.inter_subset_left Finset.inter_subset_left

/-- Relative rank shrinks by `2^{-(|Y \ U| + |Z \ U|)/2}` when variables outside `U` do not appear
in `P`. -/
theorem relrk_le_inter_of_dependsOnlyOn {n : Nat} {F : Type} [Field F]
    {Y Z U : Finset (Fin n)} {P : MvPolynomial (Fin n) F}
    (hdep : DependsOnlyOn P U) :
    relrk Y Z P =
      relrk (Y ∩ U) (Z ∩ U) P /
        Real.sqrt ((2 : ℝ) ^ ((Y \ U).card + (Z \ U).card)) := by
  unfold relrk
  rw [partMatrix_rank_eq_inter Y Z U P hdep]
  have hY : Y.card = (Y ∩ U).card + (Y \ U).card := (Finset.card_inter_add_card_sdiff Y U).symm
  have hZ : Z.card = (Z ∩ U).card + (Z \ U).card := (Finset.card_inter_add_card_sdiff Z U).symm
  have hexp : Y.card + Z.card = ((Y ∩ U).card + (Z ∩ U).card) + ((Y \ U).card + (Z \ U).card) := by
    omega
  rw [hexp, pow_add, Real.sqrt_mul (by positivity), div_div]

/-- Corollary: `relrk Y Z P ≤ relrk (Y ∩ U) (Z ∩ U) P` whenever `DependsOnlyOn P U`. -/
theorem relrk_le_inter {n : Nat} {F : Type} [Field F]
    {Y Z U : Finset (Fin n)} {P : MvPolynomial (Fin n) F}
    (hdep : DependsOnlyOn P U) :
    relrk Y Z P ≤ relrk (Y ∩ U) (Z ∩ U) P := by
  rw [relrk_le_inter_of_dependsOnlyOn hdep]
  have hge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((Y \ U).card + (Z \ U).card)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  exact div_le_self (relrk_nonneg _ _ _) hge1

/-- Relative rank of a scalar multiple `C c * P` is at most `relrk P`. -/
theorem relrk_C_mul_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (c : F) (P : MvPolynomial (Fin n) F) :
    relrk Y Z (MvPolynomial.C c * P) ≤ relrk Y Z P := by
  unfold relrk
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hrk : (partMatrix Y Z (MvPolynomial.C c * P)).rank ≤ (partMatrix Y Z P).rank := by
    have hsmul : partMatrix Y Z (MvPolynomial.C c * P) = c • partMatrix Y Z P := by
      ext r col
      simp [partMatrix, MvPolynomial.coeff_C_mul]
    rw [hsmul]
    unfold Matrix.rank
    refine Submodule.finrank_mono ?_
    rintro y ⟨v, rfl⟩
    refine ⟨c • v, ?_⟩
    change (partMatrix Y Z P).mulVec (c • v) = (c • partMatrix Y Z P).mulVec v
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  exact Nat.cast_le.mpr hrk

/-- Multiplicative upper bound on `relrk Y Z (ρ.apply (ps.map Prod.snd).prod)` across disjoint
variable blocks, automatically absorbing uncovered variables in `Y \ U` and `Z \ U`. -/
theorem relrk_blockProd_apply_le {n : Nat} {F : Type} [Field F]
    (Y Z : Finset (Fin n)) (ρ : VarRestr n)
    (ps : List (Finset (Fin n) × MvPolynomial (Fin n) F))
    (hdisj : (ps.map Prod.fst).Pairwise Disjoint)
    (hdep : ∀ p ∈ ps, DependsOnlyOn p.2 p.1) :
    let U := (ps.map Prod.fst).foldr (· ∪ ·) ∅
    relrk Y Z (ρ.apply (ps.map Prod.snd).prod) ≤
      (ps.map fun p => relrk (Y ∩ p.1) (Z ∩ p.1) (ρ.apply p.2)).prod /
        Real.sqrt ((2 : ℝ) ^ ((Y \ U).card + (Z \ U).card)) := by
  intro U
  have hdepU : DependsOnlyOn (ρ.apply (ps.map Prod.snd).prod) U := by
    refine ρ.apply_dependsOnlyOn ?_
    have haux : ∀ qs : List (Finset (Fin n) × MvPolynomial (Fin n) F),
        (∀ q ∈ qs, DependsOnlyOn q.2 q.1) →
        DependsOnlyOn (qs.map Prod.snd).prod ((qs.map Prod.fst).foldr (· ∪ ·) ∅) := by
      intro qs
      induction qs with
      | nil => intro _; simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n))
      | cons q tl ih =>
          intro hq
          simp only [List.map_cons, List.prod_cons, List.foldr_cons]
          exact dependsOnlyOn_mul (hq q List.mem_cons_self)
            (ih fun r hr => hq r (List.mem_cons_of_mem q hr))
    exact haux ps hdep
  rw [relrk_le_inter_of_dependsOnlyOn hdepU]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hprod_apply : ρ.apply (ps.map Prod.snd).prod =
      ((ps.map fun p => (p.1, ρ.apply p.2)).map Prod.snd).prod := by
    rw [map_list_prod, List.map_map, List.map_map]; rfl
  rw [hprod_apply]
  have hmap_fst : (ps.map fun p => (p.1, ρ.apply p.2)).map Prod.fst = ps.map Prod.fst := by
    rw [List.map_map]; rfl
  have hmul := relrk_list_prod_eq (Y ∩ U) (Z ∩ U) (ps.map fun p => (p.1, ρ.apply p.2))
    (by rw [hmap_fst]; exact hdisj)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ρ.apply_dependsOnlyOn (hdep p hp))
    (fun v hv => by
      rw [hmap_fst]; exact (Finset.mem_inter.mp hv).2)
    (fun v hv => by
      rw [hmap_fst]; exact (Finset.mem_inter.mp hv).2)
  rw [hmul, List.map_map]
  refine le_of_eq (congrArg List.prod (List.map_congr_left fun p hp => ?_))
  have hpU : p.1 ⊆ U := fun v hv =>
    (mem_foldr_union_iff (ps.map Prod.fst) v).mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hv⟩
  have hYeq : (Y ∩ U) ∩ p.1 = Y ∩ p.1 := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hpU]
  have hZeq : (Z ∩ U) ∩ p.1 = Z ∩ p.1 := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hpU]
  simp only [Function.comp_apply, hYeq, hZeq]

/-!
## Section 2. Disjoint-Block Chernoff and Base Case `Δ = 1` (`CELS '18` Lemmas 18–19 & Footnote 16)
-/

/-- **Disjoint-Block Lower-Tail Chernoff Bound:**
given independent coordinates `P : ∀ j : Fin M, FinProbSpace (α j)`, a finite index set `I`,
pairwise-disjoint coordinate blocks `B : ι → Finset (Fin M)`, and block-local Boolean indicators
`W i`, the number of firing blocks satisfies the standard multiplicative lower-tail Chernoff
bound `Pr[∑_{i ∈ I} W_i ≤ (1 - ε) μ] ≤ exp(-(ε² / 2) μ)`. -/
theorem pi_disjoint_blocks_chernoff_lower {M : Nat} {ι : Type} [DecidableEq ι]
    {α : Fin M → Type} [∀ j, Fintype (α j)]
    (P : ∀ j : Fin M, FinProbSpace (α j))
    (I : Finset ι) (B : ι → Finset (Fin M))
    (hdisj : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (W : ∀ i : ι, (∀ j : {j : Fin M // j ∈ B i}, α j.1) → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let Q (i : {i : ι // i ∈ I}) : FinProbSpace (∀ j : {j : Fin M // j ∈ B i.1}, α j.1) :=
      FinProbSpace.pi (fun j => P j.1)
    let μ : ℝ := ∑ i : {i : ι // i ∈ I}, (Q i).probOfEvent (fun ωb => W i.1 ωb = true)
    (FinProbSpace.pi P).probOfEvent
      (fun ω => (∑ i : {i : ι // i ∈ I},
        if W i.1 (fun j => ω j.1) then (1 : ℝ) else 0) ≤ (1 - ε) * μ) ≤
      Real.exp (-(ε ^ 2 / 2) * μ) := by
  classical
  intro Q μ
  let Rest := {j : Fin M // ∀ i ∈ I, j ∉ B i}
  let Qrest : FinProbSpace (∀ j : Rest, α j.1) := FinProbSpace.pi (fun j => P j.1)
  let BlockTy (i : {i : ι // i ∈ I}) := ∀ j : {j : Fin M // j ∈ B i.1}, α j.1
  let e : (∀ j : Fin M, α j) ≃ (∀ i : {i : ι // i ∈ I}, BlockTy i) × (∀ j : Rest, α j.1) :=
    { toFun := fun ω => (fun i j => ω j.1, fun j => ω j.1)
      invFun := fun p j =>
        if h : ∃ i ∈ I, j ∈ B i then
          let i₀ := Classical.choose h
          have hi₀ : i₀ ∈ I ∧ j ∈ B i₀ := Classical.choose_spec h
          p.1 ⟨i₀, hi₀.1⟩ ⟨j, hi₀.2⟩
        else
          p.2 ⟨j, fun i hi hmem => h ⟨i, hi, hmem⟩⟩
      left_inv := fun ω => by
        funext j; dsimp only
        split_ifs with h
        · rfl
        · rfl
      right_inv := fun ⟨b, r⟩ => by
        ext i j
        · dsimp only
          have hex : ∃ i' ∈ I, j.1 ∈ B i' := ⟨i.1, i.2, j.2⟩
          simp only [hex, ↓reduceDIte]
          have hmem : Classical.choose hex ∈ I ∧ j.1 ∈ B (Classical.choose hex) := Classical.choose_spec hex
          have heq : Classical.choose hex = i.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj _ hmem.1 _ i.2 hne) hmem.2 j.2
          change b ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
            ⟨j.1, (Classical.choose_spec hex).2⟩ = b i j
          generalize_proofs hp1 hp2
          revert hp1 hp2
          rw [heq]
          intro _ _; rfl
        · dsimp only
          have hnex : ¬ ∃ i' ∈ I, i.1 ∈ B i' := by rintro ⟨i', hi', hmem⟩; exact i.2 i' hi' hmem
          simp only [hnex, ↓reduceDIte]; rfl }
  have hprob_eq : ∀ ω : ∀ j : Fin M, α j,
      (FinProbSpace.pi P).prob ω = (FinProbSpace.pi Q).prob (e ω).1 * Qrest.prob (e ω).2 := by
    intro ω
    change (∏ j : Fin M, (P j).prob (ω j)) =
      (∏ i : {i : ι // i ∈ I}, ∏ j : {j : Fin M // j ∈ B i.1}, (P j.1).prob (ω j.1)) *
      (∏ j : Rest, (P j.1).prob (ω j.1))
    let U : Finset (Fin M) := I.biUnion B
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin M => j ∈ U)]
    congr 1
    · have hfilt : Finset.univ.filter (fun j : Fin M => j ∈ U) = U := by
        ext j; simp
      rw [hfilt, Finset.prod_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj i₁ hi₁ i₂ hi₂ hne),
        ← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Finset.prod_coe_sort (B i.1) (fun j => (P j).prob (ω j))).symm
    · have hfilt : Finset.univ.filter (fun j : Fin M => j ∉ U) =
          Finset.univ.filter (fun j : Fin M => ∀ i ∈ I, j ∉ B i) := by
        ext j; simp [U]
      rw [hfilt]
      exact Finset.prod_subtype (Finset.univ.filter (fun j : Fin M => ∀ i ∈ I, j ∉ B i))
        (p := fun j => ∀ i ∈ I, j ∉ B i) (fun j => by simp) (fun j => (P j).prob (ω j))
  have hpeq : (FinProbSpace.pi P).probOfEvent
      (fun ω => (∑ i : {i : ι // i ∈ I},
        if W i.1 (fun j => ω j.1) then (1 : ℝ) else 0) ≤ (1 - ε) * μ) =
      (FinProbSpace.pi Q).probOfEvent
        (fun b => (∑ i : {i : ι // i ∈ I},
          if W i.1 (b i) then (1 : ℝ) else 0) ≤ (1 - ε) * μ) := by
    unfold FinProbSpace.probOfEvent
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← e.symm.sum_comp]
    simp_rw [hprob_eq, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b : ∀ i : {i : ι // i ∈ I}, BlockTy i,
        ∑ r : ∀ j : Rest, α j.1,
          (if (∑ i : {i : ι // i ∈ I}, if W i.1 (fun j => e.symm (b, r) j.1) then (1 : ℝ) else 0) ≤
              (1 - ε) * μ
           then (FinProbSpace.pi Q).prob b * Qrest.prob r else 0) =
          if (∑ i : {i : ι // i ∈ I}, if W i.1 (b i) then (1 : ℝ) else 0) ≤ (1 - ε) * μ
          then (FinProbSpace.pi Q).prob b else 0 := by
      intro b
      have harg : ∀ r : ∀ j : Rest, α j.1, ∀ i : {i : ι // i ∈ I},
          (fun j : {j : Fin M // j ∈ B i.1} => e.symm (b, r) j.1) = b i := by
        intro r i
        have h1 : (e (e.symm (b, r))).1 = b := congrArg Prod.fst (e.apply_symm_apply (b, r))
        exact congrFun h1 i
      simp_rw [harg]
      by_cases hcond : (∑ i : {i : ι // i ∈ I}, if W i.1 (b i) then (1 : ℝ) else 0) ≤ (1 - ε) * μ
      · simp only [hcond, ↓reduceIte, ← Finset.mul_sum, Qrest.sum_one, mul_one]
      · simp only [hcond, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hinner]
    rfl
  rw [hpeq]
  exact chernoff_lower_tail Q (fun i => W i.1) hε

/-- Surviving variable set `ySet ∪ zSet` of a single segment at `d = 0` under `s : SegSample m 0`. -/
def seg0LiveSet {m : Nat} (hm : 1 ≤ m) (s : SegSample m 0) :
    Finset (Fin (2 * celsNumVars m 0)) :=
  (segSampleToRestr m hm 0 s).ySet ∪ (segSampleToRestr m hm 0 s).zSet

/-- Exact description of `seg0LiveSet` under `E_3` (path-edge selection `.inr (.inr (x₁, x₂))`):
it equals the two-element set `{segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂}`. -/
theorem seg0LiveSet_e3 {m : Nat} (hm : 1 ≤ m) (x₁ x₂ : Fin (celsNumVars m 0)) :
    seg0LiveSet hm (.inr (.inr (x₁, x₂))) = {segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂} := by
  ext u
  obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm 0 u
  simp only [seg0LiveSet, Finset.mem_union, VarRestr.ySet, VarRestr.zSet, Finset.mem_filter,
    Finset.mem_univ, true_and, segSampleToRestr_halfEmb, Finset.mem_insert, Finset.mem_singleton]
  fin_cases b
  · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
    constructor
    · intro h
      by_cases hx : x = x₁
      · left; rw [hx]
      · simp only [hx, ↓reduceIte] at h
        rcases h with h | h
        · split_ifs at h
        · split_ifs at h
    · rintro (h | h)
      · have hx : x = x₁ := (segHalfEmb m 0 0).injective h
        left; simp [hx]
      · exfalso
        exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := m) (d := 0) (by decide : (0 : Fin 2) ≠ 1))
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, h.symm⟩)
  · simp only [Fin.isValue, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    constructor
    · intro h
      by_cases hx : x = x₂
      · right; rw [hx]
      · simp only [hx, ↓reduceIte] at h
        rcases h with h | h
        · split_ifs at h
        · split_ifs at h
    · rintro (h | h)
      · exfalso
        exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := m) (d := 0) (by decide : (1 : Fin 2) ≠ 0))
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, h.symm⟩)
      · have hx : x = x₂ := (segHalfEmb m 0 1).injective h
        right; simp [hx]

/-- Exact cardinality of `seg0LiveSet` under `E_1` (`.inl ω₁`): `4` surviving variables, all
inside half `0`. -/
theorem seg0LiveSet_e1 {m : Nat} (hm : 1 ≤ m) (ω₁ : CELSRestrSample m 0) :
    (seg0LiveSet hm (.inl ω₁)).card = 4 ∧
    seg0LiveSet hm (.inl ω₁) ⊆ Finset.univ.image (segHalfEmb m 0 0) := by
  have heq : seg0LiveSet hm (.inl ω₁) =
      {segHalfEmb m 0 0 ⟨0, by simp [celsNumVars]⟩,
       segHalfEmb m 0 0 ⟨2, by simp [celsNumVars]⟩,
       segHalfEmb m 0 0 ⟨4, by simp [celsNumVars]⟩,
       segHalfEmb m 0 0 ⟨6, by simp [celsNumVars]⟩} := by
    ext u
    obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm 0 u
    simp only [seg0LiveSet, Finset.mem_union, VarRestr.ySet, VarRestr.zSet, Finset.mem_filter,
      Finset.mem_univ, true_and, segSampleToRestr_halfEmb, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, celsSampleToRestr]
      have hx : x.val < 8 := by simpa [celsNumVars] using x.isLt
      constructor
      · intro h
        interval_cases hv : x.val <;>
          simp_all [Fin.ext_iff]
      · rintro (h | h | h | h) <;>
          (have := (segHalfEmb m 0 0).injective h; subst this; simp)
    · simp only [Fin.isValue, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
        reduceCtorEq, or_self, false_iff, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
        exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := m) (d := 0) (by decide : (1 : Fin 2) ≠ 0))
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
  rw [heq]
  refine ⟨?_, ?_⟩
  · have hinj := (segHalfEmb m 0 0).injective
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h; have := congrArg Fin.val (hinj h); simp at this
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> (have := congrArg Fin.val (hinj h); simp at this)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> (have := congrArg Fin.val (hinj h); simp at this)
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

/-- **Single-Variable Survival Probability at `d = 0`:**
every fixed coordinate `u` of a `16`-variable segment survives into `seg0LiveSet` with probability
at least `1 / 24`. -/
theorem seg0_var_survives_prob {m : Nat} (hm : 1 ≤ m) (u : Fin (2 * celsNumVars m 0)) :
    (1 / 24 : ℝ) ≤ (segProbSpace hm 0).probOfEvent (fun s => u ∈ seg0LiveSet hm s) := by
  classical
  obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm 0 u
  unfold FinProbSpace.probOfEvent segProbSpace
  dsimp only
  have h8 : celsNumVars m 0 = 8 := by simp [celsNumVars]
  fin_cases b
  · let T : Finset (SegSample m 0) :=
      Finset.univ.image (fun x₂ : Fin (celsNumVars m 0) => (Sum.inr (Sum.inr (x, x₂)) : SegSample m 0))
    have hsub : T ⊆ Finset.univ.filter (fun s => segHalfEmb m 0 0 x ∈ seg0LiveSet hm s) := by
      intro s hs
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [seg0LiveSet_e3]; simp⟩
    have hcard : T.card = 8 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin, h8]
    calc
      (1 / 24 : ℝ) = (T.card : ℝ) * ((1 / 3 : ℝ) / ((celsNumVars m 0 : ℝ) ^ 2)) := by
        rw [hcard, h8]; norm_num
      _ = ∑ s ∈ T, segSampleProb m 0 s := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hs; rfl
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s => segHalfEmb m 0 0 x ∈ seg0LiveSet hm s),
            segSampleProb m 0 s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => segSampleProb_nonneg m 0 s
  · let T : Finset (SegSample m 0) :=
      Finset.univ.image (fun x₁ : Fin (celsNumVars m 0) => (Sum.inr (Sum.inr (x₁, x)) : SegSample m 0))
    have hsub : T ⊆ Finset.univ.filter (fun s => segHalfEmb m 0 1 x ∈ seg0LiveSet hm s) := by
      intro s hs
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [seg0LiveSet_e3]; simp⟩
    have hcard : T.card = 8 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin, h8]
    calc
      (1 / 24 : ℝ) = (T.card : ℝ) * ((1 / 3 : ℝ) / ((celsNumVars m 0 : ℝ) ^ 2)) := by
        rw [hcard, h8]; norm_num
      _ = ∑ s ∈ T, segSampleProb m 0 s := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hs; rfl
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s => segHalfEmb m 0 1 x ∈ seg0LiveSet hm s),
            segSampleProb m 0 s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => segSampleProb_nonneg m 0 s

/-- **Segment Parity Unbias at `d = 0` (`CELS '18` Lemma 18):**
for every nonempty proper subset `A` of a `16`-variable segment (`A.Nonempty`, `A ≠ Finset.univ`),
the parity `|(seg0LiveSet hm s) ∩ A| mod 2` has unbias at least `1 / 24`. -/
theorem seg0_unbias_ge {m : Nat} (hm : 1 ≤ m) (A : Finset (Fin (2 * celsNumVars m 0)))
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) :
    (1 / 24 : ℝ) ≤ boolUnbias (segProbSpace hm 0)
      (fun s => decide ((seg0LiveSet hm s ∩ A).card % 2 = 1)) := by
  classical
  let W : SegSample m 0 → Bool := fun s => decide ((seg0LiveSet hm s ∩ A).card % 2 = 1)
  have h8 : celsNumVars m 0 = 8 := by simp [celsNumVars]
  let A₀ : Finset (Fin (celsNumVars m 0)) := Finset.univ.filter fun x => segHalfEmb m 0 0 x ∈ A
  let A₁ : Finset (Fin (celsNumVars m 0)) := Finset.univ.filter fun x => segHalfEmb m 0 1 x ∈ A
  have hparity_e3 : ∀ x₁ x₂ : Fin (celsNumVars m 0),
      W (.inr (.inr (x₁, x₂))) = xor (decide (x₁ ∈ A₀)) (decide (x₂ ∈ A₁)) := by
    intro x₁ x₂
    dsimp only [W]
    rw [seg0LiveSet_e3]
    have hne12 : segHalfEmb m 0 0 x₁ ≠ segHalfEmb m 0 1 x₂ := fun h =>
      Finset.disjoint_left.mp (segHalfEmb_disjoint (m := m) (d := 0) (by decide : (0 : Fin 2) ≠ 1))
        (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, h.symm⟩)
    by_cases h1 : x₁ ∈ A₀ <;> by_cases h2 : x₂ ∈ A₁
    · have h1' : segHalfEmb m 0 0 x₁ ∈ A := (Finset.mem_filter.mp h1).2
      have h2' : segHalfEmb m 0 1 x₂ ∈ A := (Finset.mem_filter.mp h2).2
      have hinter : ({segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂} : Finset _) ∩ A =
          {segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hv => hv.1, fun hv => ⟨hv, hv.elim (fun e => e ▸ h1') (fun e => e ▸ h2')⟩⟩
      rw [hinter, Finset.card_pair hne12]; simp [h1, h2]
    · have h1' : segHalfEmb m 0 0 x₁ ∈ A := (Finset.mem_filter.mp h1).2
      have h2' : segHalfEmb m 0 1 x₂ ∉ A := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hinter : ({segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂} : Finset _) ∩ A =
          {segHalfEmb m 0 0 x₁} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · rfl
          · exact absurd hv h2'
        · rintro rfl; exact ⟨Or.inl rfl, h1'⟩
      rw [hinter, Finset.card_singleton]; simp [h1, h2]
    · have h1' : segHalfEmb m 0 0 x₁ ∉ A := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2' : segHalfEmb m 0 1 x₂ ∈ A := (Finset.mem_filter.mp h2).2
      have hinter : ({segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂} : Finset _) ∩ A =
          {segHalfEmb m 0 1 x₂} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · exact absurd hv h1'
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2'⟩
      rw [hinter, Finset.card_singleton]; simp [h1, h2]
    · have h1' : segHalfEmb m 0 0 x₁ ∉ A := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2' : segHalfEmb m 0 1 x₂ ∉ A := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hinter : ({segHalfEmb m 0 0 x₁, segHalfEmb m 0 1 x₂} : Finset _) ∩ A = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl); exact h1'; exact h2'
      rw [hinter, Finset.card_empty]; simp [h1, h2]
  have hbound_e3 : ∀ (b : Bool) (T : Finset (Fin (celsNumVars m 0) × Fin (celsNumVars m 0))),
      8 ≤ T.card → (∀ p ∈ T, W (.inr (.inr p)) = b) →
      (1 / 24 : ℝ) ≤ (segProbSpace hm 0).probOfEvent (fun s => W s = b) := by
    intro b T hTcard hTW
    let Ts : Finset (SegSample m 0) := T.image (fun p => (Sum.inr (Sum.inr p) : SegSample m 0))
    have hsub : Ts ⊆ Finset.univ.filter (fun s => W s = b) := by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTW p hp⟩
    have hcard : Ts.card = T.card :=
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
    unfold FinProbSpace.probOfEvent segProbSpace; dsimp only
    calc
      (1 / 24 : ℝ) ≤ (Ts.card : ℝ) * ((1 / 3 : ℝ) / ((celsNumVars m 0 : ℝ) ^ 2)) := by
        have h8r : (celsNumVars m 0 : ℝ) = 8 := by rw [h8]; norm_num
        rw [hcard, h8r]
        have hT' : (8 : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hTcard
        nlinarith
      _ = ∑ s ∈ Ts, segSampleProb m 0 s := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs; rfl
      _ ≤ ∑ s ∈ Finset.univ.filter (fun s => W s = b), segSampleProb m 0 s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => segSampleProb_nonneg m 0 s
  unfold boolUnbias
  refine le_min ?_ ?_
  · -- Lower bound `Pr[W = false] ≥ 1/24`
    by_cases h0 : A₀.Nonempty ∧ A₀ ≠ Finset.univ
    · obtain ⟨x_in, hx_in⟩ := h0.1
      have hex_out : ∃ x_out, x_out ∉ A₀ := by
        by_contra hall; push Not at hall
        exact h0.2 (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨x_out, hx_out⟩ := hex_out
      let T : Finset (Fin (celsNumVars m 0) × Fin (celsNumVars m 0)) :=
        Finset.univ.image (fun x₂ => (if x₂ ∈ A₁ then x_in else x_out, x₂))
      refine hbound_e3 false T ?_ ?_
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin, h8]
      · intro p hp
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hp
        rw [hparity_e3]
        by_cases h2 : x₂ ∈ A₁ <;> simp [h2, hx_in, hx_out]
    · by_cases h1 : A₁.Nonempty ∧ A₁ ≠ Finset.univ
      · obtain ⟨y_in, hy_in⟩ := h1.1
        have hex_out : ∃ y_out, y_out ∉ A₁ := by
          by_contra hall; push Not at hall
          exact h1.2 (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨y_out, hy_out⟩ := hex_out
        let T : Finset (Fin (celsNumVars m 0) × Fin (celsNumVars m 0)) :=
          Finset.univ.image (fun x₁ => (x₁, if x₁ ∈ A₀ then y_in else y_out))
        refine hbound_e3 false T ?_ ?_
        · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin, h8]
        · intro p hp
          obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hp
          rw [hparity_e3]
          by_cases h0' : x₁ ∈ A₀ <;> simp [h0', hy_in, hy_out]
      · -- Both `A₀` and `A₁` are either `∅` or `Finset.univ`, so under `E_1` the intersection is
        -- either `seg0LiveSet` (card `4`) or `∅` (card `0`), giving `W = false` with prob `≥ 1/3`!
        have hA₀ : A₀ = ∅ ∨ A₀ = Finset.univ := by
          by_cases he : A₀.Nonempty
          · right; by_contra hne'; exact h0 ⟨he, hne'⟩
          · left; exact Finset.not_nonempty_iff_eq_empty.mp he
        let Ts : Finset (SegSample m 0) := Finset.univ.image (Sum.inl : CELSRestrSample m 0 → SegSample m 0)
        have hsub : Ts ⊆ Finset.univ.filter (fun s => W s = false) := by
          intro s hs
          obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp hs
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [W]
          obtain ⟨hcard4, hsub0⟩ := seg0LiveSet_e1 hm ω₁
          rcases hA₀ with hA0e | hA0u
          · have hinter : seg0LiveSet hm (.inl ω₁) ∩ A = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hu0 := hsub0 (Finset.mem_inter.mp hu).1
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu0
              have hxA0 : x ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hu).2⟩
              rw [hA0e] at hxA0; exact Finset.notMem_empty _ hxA0
            rw [hinter]; simp
          · have hinter : seg0LiveSet hm (.inl ω₁) ∩ A = seg0LiveSet hm (.inl ω₁) := by
              refine Finset.inter_eq_left.mpr fun u hu => ?_
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hsub0 hu)
              have hxA0 : x ∈ A₀ := by rw [hA0u]; exact Finset.mem_univ _
              exact (Finset.mem_filter.mp hxA0).2
            rw [hinter, hcard4]; simp
        unfold FinProbSpace.probOfEvent segProbSpace; dsimp only
        have hsumTs : ∑ s ∈ Ts, segSampleProb m 0 s = 1 / 3 := by
          rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
          simp only [segSampleProb, ← Finset.mul_sum, celsSampleProb_sum_one hm 0, mul_one]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => segSampleProb_nonneg m 0 s
        linarith
  · -- Lower bound `Pr[W = true] ≥ 1/24`
    by_cases h0 : A₀.Nonempty ∧ A₀ ≠ Finset.univ
    · obtain ⟨x_in, hx_in⟩ := h0.1
      have hex_out : ∃ x_out, x_out ∉ A₀ := by
        by_contra hall; push Not at hall
        exact h0.2 (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨x_out, hx_out⟩ := hex_out
      let T : Finset (Fin (celsNumVars m 0) × Fin (celsNumVars m 0)) :=
        Finset.univ.image (fun x₂ => (if x₂ ∈ A₁ then x_out else x_in, x₂))
      refine hbound_e3 true T ?_ ?_
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_univ, Fintype.card_fin, h8]
      · intro p hp
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hp
        rw [hparity_e3]
        by_cases h2 : x₂ ∈ A₁ <;> simp [h2, hx_in, hx_out]
    · by_cases h1 : A₁.Nonempty ∧ A₁ ≠ Finset.univ
      · obtain ⟨y_in, hy_in⟩ := h1.1
        have hex_out : ∃ y_out, y_out ∉ A₁ := by
          by_contra hall; push Not at hall
          exact h1.2 (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨y_out, hy_out⟩ := hex_out
        let T : Finset (Fin (celsNumVars m 0) × Fin (celsNumVars m 0)) :=
          Finset.univ.image (fun x₁ => (x₁, if x₁ ∈ A₀ then y_out else y_in))
        refine hbound_e3 true T ?_ ?_
        · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin, h8]
        · intro p hp
          obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hp
          rw [hparity_e3]
          by_cases h0' : x₁ ∈ A₀ <;> simp [h0', hy_in, hy_out]
      · -- Both `A₀` and `A₁` are `∅` or `univ`; since `A` is nonempty and proper, one is `univ`
        -- and the other is `∅`, so EVERY `E_3` pair `(x₁, x₂)` has `W = true` (64 pairs ≥ 8)!
        have hA₀ : A₀ = ∅ ∨ A₀ = Finset.univ := by
          by_cases he : A₀.Nonempty
          · right; by_contra hne'; exact h0 ⟨he, hne'⟩
          · left; exact Finset.not_nonempty_iff_eq_empty.mp he
        have hA₁ : A₁ = ∅ ∨ A₁ = Finset.univ := by
          by_cases he : A₁.Nonempty
          · right; by_contra hne'; exact h1 ⟨he, hne'⟩
          · left; exact Finset.not_nonempty_iff_eq_empty.mp he
        refine hbound_e3 true Finset.univ (by simp [h8]) fun p _ => ?_
        rw [hparity_e3]
        rcases hA₀ with h0e | h0u <;> rcases hA₁ with h1e | h1u
        · exfalso
          obtain ⟨u, huA⟩ := hne
          obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm 0 u
          fin_cases b
          · have hx : x ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩
            rw [h0e] at hx; exact Finset.notMem_empty _ hx
          · have hx : x ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩
            rw [h1e] at hx; exact Finset.notMem_empty _ hx
        · simp [h0e, h1u]
        · simp [h0u, h1e]
        · exfalso
          apply hproper
          ext u; simp only [Finset.mem_univ, iff_true]
          obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm 0 u
          fin_cases b
          · have hx : x ∈ A₀ := h0u ▸ Finset.mem_univ x
            exact (Finset.mem_filter.mp hx).2
          · have hx : x ∈ A₁ := h1u ▸ Finset.mem_univ x
            exact (Finset.mem_filter.mp hx).2

/-- Local rank-drop predicate on a block of segments `B ⊆ Fin M` for a single linear form `L`
with variable set `V` at `d = 0`: true if either some segment `j ∈ B` has full intersection
`V ∩ X'_j = X_j` and runs `E_1` (yielding `≥ 4` surviving variables), or the total number of
surviving variables in `V` is odd. -/
noncomputable def seg0LinearGood {m M n : Nat} (hm : 1 ≤ m) (G : SegFamily m 0 M n)
    (V : Finset (Fin n)) (B : Finset (Fin M))
    (ωB : {j : Fin M // j ∈ B} → SegSample m 0) : Bool :=
  let extCard : Nat := (G.yExt ∩ V).card + (G.zExt ∩ V).card
  let segCard : Nat := ∑ j : {j : Fin M // j ∈ B},
    (seg0LiveSet hm (ωB j) ∩ Finset.univ.filter (fun u => G.emb j.1 u ∈ V ∩ G.activeSet j.1)).card
  decide (4 ≤ segCard ∨ (extCard + segCard) % 2 = 1)

/-- If `seg0LinearGood` holds on `B = {j | (V ∩ X'_j).Nonempty}`, then the linear form `L`
(with `IsLinearPoly L`) has `relrk ≤ 1 / √2` under `G.toVarRestr hm ω`. -/
theorem seg0LinearGood_implies_relrk_le {m M n : Nat} {F : Type} [Field F] (hm : 1 ≤ m)
    (G : SegFamily m 0 M n) (V : Finset (Fin n)) (L : MvPolynomial (Fin n) F)
    (hlin : IsLinearPoly L)
    (ω : Fin M → SegSample m 0)
    (hgood : seg0LinearGood hm G V (Finset.univ.filter fun j : Fin M => (V ∩ G.activeSet j).Nonempty)
      (fun j => ω j.1) = true) :
    relrk (G.liveY hm ω ∩ V) (G.liveZ hm ω ∩ V) ((G.toVarRestr hm ω).apply L) ≤
      1 / Real.sqrt 2 := by
  let B := Finset.univ.filter fun j : Fin M => (V ∩ G.activeSet j).Nonempty
  have hcard_eq : (G.liveY hm ω ∩ V).card + (G.liveZ hm ω ∩ V).card =
      ((G.yExt ∩ V).card + (G.zExt ∩ V).card) +
      ∑ j : {j : Fin M // j ∈ B},
        (seg0LiveSet hm (ω j.1) ∩
          Finset.univ.filter (fun u => G.emb j.1 u ∈ V ∩ G.activeSet j.1)).card := by
    have hdisj : Disjoint (G.liveY hm ω ∩ V) (G.liveZ hm ω ∩ V) :=
      (G.disjoint_liveYZ hm ω).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj]
    let liveAll := (G.liveY hm ω ∩ V) ∪ (G.liveZ hm ω ∩ V)
    have hsplit : liveAll =
        ((G.yExt ∩ V) ∪ (G.zExt ∩ V)) ∪
        B.biUnion (fun j => (seg0LiveSet hm (ω j) ∩
          Finset.univ.filter (fun u => G.emb j u ∈ V ∩ G.activeSet j)).image (G.emb j)) := by
      ext v
      simp only [liveAll, SegFamily.liveY, SegFamily.liveZ, SegFamily.totalVars, SegFamily.allActive,
        VarRestr.ySet, VarRestr.zSet, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, seg0LiveSet, B]
      constructor
      · rintro (⟨⟨hρy, (⟨j, hj⟩ | hy) | hz⟩, hvV⟩ | ⟨⟨hρz, (⟨j, hj⟩ | hy) | hz⟩, hvV⟩)
        · right
          obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hj
          refine ⟨j, ⟨G.emb j u, Finset.mem_inter.mpr ⟨hvV, Finset.mem_image.mpr ⟨u, huA, rfl⟩⟩⟩,
            u, ⟨?_, hvV, Finset.mem_image.mpr ⟨u, huA, rfl⟩⟩, rfl⟩
          left; rw [← G.toVarRestr_emb hm ω j u]; exact hρy
        · left; left; exact ⟨hy, hvV⟩
        · rw [G.toVarRestr_zExt hm ω hz] at hρy; cases hρy
        · right
          obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hj
          refine ⟨j, ⟨G.emb j u, Finset.mem_inter.mpr ⟨hvV, Finset.mem_image.mpr ⟨u, huA, rfl⟩⟩⟩,
            u, ⟨?_, hvV, Finset.mem_image.mpr ⟨u, huA, rfl⟩⟩, rfl⟩
          right; rw [← G.toVarRestr_emb hm ω j u]; exact hρz
        · rw [G.toVarRestr_yExt hm ω hy] at hρz; cases hρz
        · left; right; exact ⟨hz, hvV⟩
      · rintro ((⟨hy, hvV⟩ | ⟨hz, hvV⟩) | ⟨j, _, u, ⟨hlu, hvV, huAct⟩, rfl⟩)
        · left; exact ⟨⟨G.toVarRestr_yExt hm ω hy, Or.inl (Or.inr hy)⟩, hvV⟩
        · right; exact ⟨⟨G.toVarRestr_zExt hm ω hz, Or.inr hz⟩, hvV⟩
        · rcases hlu with hly | hlz
          · left; exact ⟨⟨by rw [G.toVarRestr_emb]; exact hly, Or.inl (Or.inl ⟨j, huAct⟩)⟩, hvV⟩
          · right; exact ⟨⟨by rw [G.toVarRestr_emb]; exact hlz, Or.inl (Or.inl ⟨j, huAct⟩)⟩, hvV⟩
    change liveAll.card = _
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_biUnion, ← Finset.sum_coe_sort B]
    · congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (G.emb j.1).injective
    · intro j₁ _ j₂ _ hne
      exact (G.disjoint_segs hne).mono (Finset.image_subset_image (Finset.subset_univ _))
        (Finset.image_subset_image (Finset.subset_univ _))
    · exact G.disjoint_yzExt.mono Finset.inter_subset_left Finset.inter_subset_left
    · rw [Finset.disjoint_biUnion_right]
      intro j _
      exact Finset.disjoint_union_left.mpr
        ⟨(G.disjoint_yExt_segs j).mono Finset.inter_subset_left
          (Finset.image_subset_image (Finset.subset_univ _)),
         (G.disjoint_zExt_segs j).mono Finset.inter_subset_left
          (Finset.image_subset_image (Finset.subset_univ _))⟩
  have hdisj : Disjoint (G.liveY hm ω ∩ V) (G.liveZ hm ω ∩ V) :=
    (G.disjoint_liveYZ hm ω).mono Finset.inter_subset_left Finset.inter_subset_left
  have hlin' : IsLinearPoly ((G.toVarRestr hm ω).apply L) := by
    intro μ hμ
    rw [L.as_sum, map_sum] at hμ
    obtain ⟨ν, hνL, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
    have hν1 : ν.sum (fun _ k => k) ≤ 1 := hlin ν hνL
    have hmono : (G.toVarRestr hm ω).apply (MvPolynomial.monomial ν (L.coeff ν)) =
        MvPolynomial.C (L.coeff ν) * ∏ v ∈ ν.support,
          (match G.toVarRestr hm ω v with
            | .zero => (0 : MvPolynomial (Fin n) F)
            | .one => 1 | .keepY => MvPolynomial.X v | .keepZ => MvPolynomial.X v) ^ (ν v) := by
      unfold VarRestr.apply
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rfl
    rw [hmono] at hμν
    by_cases hν0 : ν = 0
    · subst hν0
      simp only [Finsupp.support_zero, Finset.prod_empty, mul_one] at hμν
      have hμ0 : μ = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hμν) (by simp [MvPolynomial.coeff_C, Ne.symm hne])
      subst hμ0; simp
    · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hν0
      have hv₀_pos : 1 ≤ ν v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀)
      have hsingle : ν.support = {v₀} ∧ ν v₀ = 1 := by
        have hsum_ge : ν v₀ ≤ ν.sum (fun _ k => k) :=
          Finset.single_le_sum (f := fun v => ν v) (fun _ _ => Nat.zero_le _) hv₀
        have hv1 : ν v₀ = 1 := by omega
        refine ⟨?_, hv1⟩
        ext w; simp only [Finset.mem_singleton]
        constructor
        · intro hw
          by_contra hne
          have hpair : ν v₀ + ν w ≤ ν.sum (fun _ k => k) := by
            have h2 := Finset.sum_le_sum_of_subset (f := fun v => ν v)
              (s := ({v₀, w} : Finset (Fin n)))
              (Finset.insert_subset hv₀ (Finset.singleton_subset_iff.mpr hw))
            rw [Finset.sum_pair (Ne.symm hne)] at h2; exact h2
          have hw_pos : 1 ≤ ν w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
          omega
        · rintro rfl; exact hv₀
      rw [hsingle.1, Finset.prod_singleton, hsingle.2, pow_one] at hμν
      cases hρv : G.toVarRestr hm ω v₀ <;> rw [hρv] at hμν
      · simp at hμν
      · simp only [mul_one] at hμν
        have hμ0 : μ = 0 := by
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp hμν) (by simp [MvPolynomial.coeff_C, Ne.symm hne])
        subst hμ0; simp
      · have hμ_eq : μ = Finsupp.single v₀ 1 := by
          rw [MvPolynomial.C_mul_X_eq_monomial] at hμν
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
        subst hμ_eq; simp
      · have hμ_eq : μ = Finsupp.single v₀ 1 := by
          rw [MvPolynomial.C_mul_X_eq_monomial] at hμν
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
        subst hμ_eq; simp
  unfold seg0LinearGood at hgood
  simp only [decide_eq_true_eq] at hgood
  rcases hgood with hge4 | hodd
  · have htot4 : 4 ≤ (G.liveY hm ω ∩ V).card + (G.liveZ hm ω ∩ V).card := by
      rw [hcard_eq]; dsimp only [B]; omega
    have hle := relrk_linear_le hdisj hlin'
    refine le_trans hle ?_
    have h2pow : (16 : ℝ) ≤ (2 : ℝ) ^ ((G.liveY hm ω ∩ V).card + (G.liveZ hm ω ∩ V).card) := by
      have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ ((G.liveY hm ω ∩ V).card + (G.liveZ hm ω ∩ V).card) :=
        pow_le_pow_right₀ (by norm_num) htot4
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hsqrt4 : (4 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((G.liveY hm ω ∩ V).card + (G.liveZ hm ω ∩ V).card)) := by
      rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h2pow
    have hhalf : (2 : ℝ) / Real.sqrt ((2 : ℝ) ^ ((G.liveY hm ω ∩ V).card + (G.liveZ hm ω ∩ V).card)) ≤
        1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hinv : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
      rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    exact le_trans hhalf hinv
  · rw [← hcard_eq] at hodd
    exact relrk_odd_le_inv_sqrt_two _ _ _ hodd

/-- **Linear-Form Rank-Drop Probability at `d = 0` (`CELS '18` Lemma 19):**
if `B = {j : Fin M | (V ∩ G.activeSet j).Nonempty}` is nonempty, then on the local block product
space over `B`, `seg0LinearGood` holds with probability at least `1 / 24`. -/
theorem seg0LinearGood_prob_ge {m M n : Nat} (hm : 1 ≤ m) (G : SegFamily m 0 M n)
    (V : Finset (Fin n))
    (hBne : (Finset.univ.filter fun j : Fin M => (V ∩ G.activeSet j).Nonempty).Nonempty) :
    let B := Finset.univ.filter fun j : Fin M => (V ∩ G.activeSet j).Nonempty
    (1 / 24 : ℝ) ≤
      (FinProbSpace.pi (fun _ : {j : Fin M // j ∈ B} => segProbSpace hm 0)).probOfEvent
        (fun ωB => seg0LinearGood hm G V B ωB = true) := by
  classical
  intro B
  obtain ⟨j₀, hj₀B⟩ := hBne
  let j₀' : {j : Fin M // j ∈ B} := ⟨j₀, hj₀B⟩
  let A₀ : Finset (Fin (2 * celsNumVars m 0)) :=
    Finset.univ.filter fun u => G.emb j₀ u ∈ V ∩ G.activeSet j₀
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hj₀B).2
    obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let Q := FinProbSpace.pi (fun _ : {j : Fin M // j ∈ B} => segProbSpace hm 0)
  let RestB := {j : {j : Fin M // j ∈ B} // j ≠ j₀'}
  let Qrest := FinProbSpace.pi (fun _ : RestB => segProbSpace hm 0)
  let e : (∀ j : {j : Fin M // j ∈ B}, SegSample m 0) ≃
      SegSample m 0 × (∀ j : RestB, SegSample m 0) :=
    { toFun := fun ω => (ω j₀', fun j => ω j.1)
      invFun := fun p j => if h : j = j₀' then p.1 else p.2 ⟨j, h⟩
      left_inv := fun ω => by funext j; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
      right_inv := fun ⟨s, r⟩ => by
        refine Prod.ext (by simp) (funext fun x => ?_)
        dsimp only
        simp [x.2] }
  have hprob_e : ∀ ω, Q.prob ω = (segProbSpace hm 0).prob (e ω).1 * Qrest.prob (e ω).2 := by
    intro ω
    change (∏ j : {j : Fin M // j ∈ B}, segSampleProb m 0 (ω j)) =
      segSampleProb m 0 (ω j₀') * ∏ j : RestB, segSampleProb m 0 (ω j.1)
    rw [← Finset.mul_prod_erase Finset.univ (fun j => segSampleProb m 0 (ω j)) (Finset.mem_univ j₀')]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase j₀') (p := fun j => j ≠ j₀') (fun j => by simp)
      (fun j => segSampleProb m 0 (ω j))
  -- Rewrite probability as expectation over `r : RestB → SegSample m 0` of conditional prob over `s`.
  have hcond : ∀ r : ∀ j : RestB, SegSample m 0,
      (1 / 24 : ℝ) ≤ (segProbSpace hm 0).probOfEvent
        (fun s => seg0LinearGood hm G V B (e.symm (s, r)) = true) := by
    intro r
    by_cases hfull : A₀ = Finset.univ
    · -- Full segment `A₀ = univ`: every `E_1` sample `s = .inl ω₁` gives `segCard ≥ 4`.
      let Ts : Finset (SegSample m 0) :=
        Finset.univ.image (Sum.inl : CELSRestrSample m 0 → SegSample m 0)
      have hsub : Ts ⊆ Finset.univ.filter
          (fun s => seg0LinearGood hm G V B (e.symm (s, r)) = true) := by
        intro s hs
        obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold seg0LinearGood
        simp only [decide_eq_true_eq]
        left
        have hsingle := Finset.single_le_sum
          (f := fun j : {j : Fin M // j ∈ B} =>
            (seg0LiveSet hm (e.symm (.inl ω₁, r) j) ∩
              Finset.univ.filter (fun u => G.emb j.1 u ∈ V ∩ G.activeSet j.1)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀')
        have heq0 : e.symm (.inl ω₁, r) j₀' = .inl ω₁ := by simp [e]
        rw [heq0] at hsingle
        have hAeq : Finset.univ.filter (fun u => G.emb j₀'.1 u ∈ V ∩ G.activeSet j₀'.1) = Finset.univ := hfull
        rw [hAeq, Finset.inter_univ, (seg0LiveSet_e1 hm ω₁).1] at hsingle
        exact hsingle
      unfold FinProbSpace.probOfEvent segProbSpace; dsimp only
      have hsumTs : ∑ s ∈ Ts, segSampleProb m 0 s = 1 / 3 := by
        rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
        simp only [segSampleProb, ← Finset.mul_sum, celsSampleProb_sum_one hm 0, mul_one]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => segSampleProb_nonneg m 0 s
      linarith
    · -- Proper nonempty `A₀`: parity at `j₀'` has unbias ≥ 1/24, so opposite parity to rest has prob ≥ 1/24!
      let s0 : SegSample m 0 := Sum.inl (show CELSRestrSample m 0 from ())
      let restSum : Nat :=
        ((G.yExt ∩ V).card + (G.zExt ∩ V).card) +
        ∑ j ∈ Finset.univ.erase j₀',
          (seg0LiveSet hm (e.symm (s0, r) j) ∩
            Finset.univ.filter (fun u => G.emb j.1 u ∈ V ∩ G.activeSet j.1)).card
      let target : Bool := decide (restSum % 2 = 0)
      have hunb := seg0_unbias_ge hm A₀ hA₀_ne hfull
      have htarget_ge : (1 / 24 : ℝ) ≤ (segProbSpace hm 0).probOfEvent
          (fun s => decide ((seg0LiveSet hm s ∩ A₀).card % 2 = 1) = target) := by
        cases htar : target
        · exact le_trans hunb (min_le_left _ _)
        · exact le_trans hunb (min_le_right _ _)
      refine le_trans htarget_ge ((segProbSpace hm 0).probOfEvent_mono fun s hs => ?_)
      unfold seg0LinearGood
      simp only [decide_eq_true_eq]
      right
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀')]
      have heq0 : e.symm (s, r) j₀' = s := by simp [e]
      have hrest : ∀ j ∈ Finset.univ.erase j₀',
          e.symm (s, r) j = e.symm (s0, r) j := by
        intro j hj
        have hne : j ≠ j₀' := (Finset.mem_erase.mp hj).1
        simp [e, hne]
      rw [heq0, Finset.sum_congr rfl fun j hj => by rw [hrest j hj]]
      have hpar : (seg0LiveSet hm s ∩ A₀).card % 2 = if target then 1 else 0 := by
        cases htar : target
        · rw [htar] at hs; simp only [decide_eq_false_iff_not] at hs
          rcases Nat.mod_two_eq_zero_or_one (seg0LiveSet hm s ∩ A₀).card with h | h <;> simp_all
        · rw [htar] at hs; simp only [decide_eq_true_eq] at hs; simp [hs]
      have hA₀_eq : (seg0LiveSet hm s ∩
          Finset.univ.filter (fun u => G.emb j₀'.1 u ∈ V ∩ G.activeSet j₀'.1)).card =
          (seg0LiveSet hm s ∩ A₀).card := rfl
      rw [hA₀_eq]
      dsimp only [target] at hpar
      rcases Nat.mod_two_eq_zero_or_one restSum with h0 | h1
      · simp only [h0, decide_true, ↓reduceIte] at hpar
        dsimp only [restSum] at h0; omega
      · simp only [h1, Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte] at hpar
        dsimp only [restSum] at h1; omega
  have htot : Q.probOfEvent (fun ωB => seg0LinearGood hm G V B ωB = true) =
      ∑ r : ∀ j : RestB, SegSample m 0,
        Qrest.prob r * (segProbSpace hm 0).probOfEvent
          (fun s => seg0LinearGood hm G V B (e.symm (s, r)) = true) := by
    unfold FinProbSpace.probOfEvent
    simp_rw [Finset.sum_filter]
    rw [← e.symm.sum_comp]
    simp_rw [hprob_e, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  rw [htot]
  calc
    (1 / 24 : ℝ) = ∑ r : ∀ j : RestB, SegSample m 0, Qrest.prob r * (1 / 24 : ℝ) := by
      rw [← Finset.sum_mul, Qrest.sum_one, one_mul]
    _ ≤ ∑ r : ∀ j : RestB, SegSample m 0,
          Qrest.prob r * (segProbSpace hm 0).probOfEvent
            (fun s => seg0LinearGood hm G V B (e.symm (s, r)) = true) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hcond r) (Qrest.nonneg r)

/-- Product monotonicity for nonnegative real-valued functions on a `Finset`. -/
theorem prod_le_prod_nn {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans hfa (hfg a (Finset.mem_insert_self _ _)))

/-- Identity `(2 : ℝ)⁻¹ ^ k = Real.exp (-(k : ℝ) * Real.log 2)`. -/
theorem inv_two_pow_eq_exp (k : Nat) :
    ((2 : ℝ) ^ k)⁻¹ = Real.exp (-((k : ℝ) * Real.log 2)) := by
  have h2 : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, ← Real.exp_neg]

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`. -/
theorem real_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hbd := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hbd
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hbd
    have habs := (abs_sub_le_iff.mp hbd).1
    have habs2 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs2] at habs
    linarith
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h1
  rwa [Real.log_exp] at hlog

private lemma cels_thm16_base_hM_huge {M : Nat} (P : CELSParams) (hM : P.m ≤ 10 * M) :
    (10 ^ 11 : ℝ) * P.q ≤ (M : ℝ) := by
  have hk : (10 ^ 6 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk_ge
  have hq : P.q ≤ (P.k : ℝ) := P.hq_le_k
  have hm_r : (P.k : ℝ) ^ 20 ≤ (P.m : ℝ) := by exact_mod_cast P.hm_ge
  have hM_r : (P.m : ℝ) ≤ 10 * (M : ℝ) := by exact_mod_cast hM
  have hk19 : (10 ^ 12 : ℝ) ≤ (P.k : ℝ) ^ 19 := by
    have h2 : (10 ^ 6 : ℝ) ^ 2 ≤ (P.k : ℝ) ^ 2 := by nlinarith
    have h2le : (P.k : ℝ) ^ 2 ≤ (P.k : ℝ) ^ 19 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [show (10 ^ 6 : ℝ) ^ 2 = 10 ^ 12 by norm_num]
  have h20 : (10 ^ 12 : ℝ) * P.q ≤ (P.k : ℝ) ^ 20 := by
    have : (P.k : ℝ) ^ 20 = (P.k : ℝ) ^ 19 * (P.k : ℝ) := by ring
    rw [this]
    exact mul_le_mul hk19 hq (by linarith [P.hq_ge]) (by positivity)
  linarith

private lemma cels_thm16_base_relrk_eval {n M : Nat} {F : Type} [Field F]
    (P : CELSParams) (G : SegFamily P.m 0 M n)
    (c : F) (fs : List (RawLinForm F n)) (ht : RawProdML.IsValid (d := 0) (c, fs))
    (ω : Fin M → SegSample P.m 0) :
    let ρ := G.toVarRestr P.hm_pos ω
    let Y := G.liveY P.hm_pos ω
    let Z := G.liveZ P.hm_pos ω
    let U := (fs.map RawLinForm.vars).foldr (· ∪ ·) ∅
    relrk Y Z (ρ.apply (RawProdML.eval (d := 0) (c, fs))) ≤
      (fs.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod /
        Real.sqrt ((2 : ℝ) ^ ((Y \ U).card + (Z \ U).card)) := by
  intro ρ Y Z U
  change relrk Y Z (ρ.apply (MvPolynomial.C c * (fs.map RawLinForm.eval).prod)) ≤ _
  rw [map_mul, show ρ.apply (MvPolynomial.C c) = MvPolynomial.C c by simp [VarRestr.apply]]
  refine le_trans (relrk_C_mul_le Y Z c _) ?_
  have hblk := relrk_blockProd_apply_le Y Z ρ (fs.map fun L => (L.vars, L.eval))
    (by rw [List.map_map]; exact ht.1)
    (fun p hp => by
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hp
      exact RawLinForm.eval_dependsOnlyOn (ht.2 L hL).1)
  simpa [List.map_map, Function.comp_def, U] using hblk

private theorem cels_thm16_base_term_small {n M : Nat} {F : Type} [Field F]
    (P : CELSParams) (hM : P.m ≤ 10 * M)
    (G : SegFamily P.m 0 M n) (hact : ∀ j : Fin M, (G.activeLocal j).Nonempty)
    (c : F) (fs : List (RawLinForm F n)) (ht : RawProdML.IsValid (d := 0) (c, fs))
    (hsmall : 500 * (fs.filter fun L => decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)).length ≤ M) :
    (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-(2 * P.q)) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := 0) (c, fs)))) ≤
      Real.exp (-(2 * P.q)) := by
  classical
  have hM_huge := cels_thm16_base_hM_huge P hM
  let fsAct : List (RawLinForm F n) :=
    fs.filter fun L => decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)
  have hpw_act : (fsAct.map RawLinForm.vars).Pairwise Disjoint :=
    ht.1.sublist (List.filter_sublist.map RawLinForm.vars)
  have hrelrk_eval := cels_thm16_base_relrk_eval P G c fs ht
  have hpick : ∀ j : Fin M, ∃ u : Fin (2 * celsNumVars P.m 0), u ∈ G.activeLocal j := fun j => hact j
  choose uPick huPick using hpick
  let W : Fin M → SegSample P.m 0 → Bool := fun j s => decide (uPick j ∈ seg0LiveSet P.hm_pos s)
  let μ : ℝ := ∑ j : Fin M, (segProbSpace P.hm_pos 0).probOfEvent (fun s => W j s = true)
  have hμ_ge : (M : ℝ) / 24 ≤ μ := by
    have hterm : ∀ j : Fin M, (1 / 24 : ℝ) ≤
        (segProbSpace P.hm_pos 0).probOfEvent (fun s => W j s = true) := fun j => by
      have h := seg0_var_survives_prob P.hm_pos (uPick j)
      refine le_trans h (le_of_eq ?_)
      unfold FinProbSpace.probOfEvent; congr 1; ext s; simp [W]
    calc
      (M : ℝ) / 24 = ∑ _j : Fin M, (1 / 24 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ μ := Finset.sum_le_sum fun j _ => hterm j
  have hch := chernoff_lower_tail (fun _ : Fin M => segProbSpace P.hm_pos 0) W
    (ε := 1 / 2) (by norm_num)
  have hgood_relrk : ∀ ω : Fin M → SegSample P.m 0,
      (M : ℝ) / 48 < (∑ j : Fin M, if W j (ω j) then (1 : ℝ) else 0) →
      relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
        ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := 0) (c, fs))) <
        Real.exp (-(2 * P.q)) := by
    intro ω hsurv
    let ρ := G.toVarRestr P.hm_pos ω
    let Y := G.liveY P.hm_pos ω
    let Z := G.liveZ P.hm_pos ω
    let U := (fs.map RawLinForm.vars).foldr (· ∪ ·) ∅
    let hitS : Finset (Fin M) := Finset.univ.filter fun j => W j (ω j) = true
    have hhit_card : (M : ℝ) / 48 < (hitS.card : ℝ) := by
      have hsum_eq : (∑ j : Fin M, if W j (ω j) then (1 : ℝ) else 0) = (hitS.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hprod_le : (fs.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod ≤
        (2 : ℝ) ^ fsAct.length /
          Real.sqrt ((2 : ℝ) ^ (fsAct.map fun L => (Y ∩ L.vars).card + (Z ∩ L.vars).card).sum) := by
      have haux : ∀ ls : List (RawLinForm F n),
          (ls.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod ≤
            (2 : ℝ) ^ (ls.filter fun L => decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)).length /
              Real.sqrt ((2 : ℝ) ^ ((ls.filter fun L =>
                decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)).map
                  fun L => (Y ∩ L.vars).card + (Z ∩ L.vars).card).sum) := by
        intro ls
        induction ls with
        | nil => simp
        | cons L tl ih =>
            simp only [List.map_cons, List.prod_cons, List.filter_cons]
            split_ifs with hL
            · simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ, pow_add]
              rw [Real.sqrt_mul (by positivity)]
              have hdisjL : Disjoint (Y ∩ L.vars) (Z ∩ L.vars) :=
                (G.disjoint_liveYZ P.hm_pos ω).mono Finset.inter_subset_left Finset.inter_subset_left
              have hlinL : IsLinearPoly (ρ.apply L.eval) := by
                have hlin0 := RawLinForm.eval_isLinearPoly L
                intro μ hμ
                rw [L.eval.as_sum, map_sum] at hμ
                obtain ⟨ν, hνL, hμν⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
                have hν1 : ∑ x ∈ ν.support, ν x ≤ 1 := hlin0 ν hνL
                have hmono : ρ.apply (MvPolynomial.monomial ν (L.eval.coeff ν)) =
                    MvPolynomial.C (L.eval.coeff ν) * ∏ v ∈ ν.support,
                      (match ρ v with
                        | .zero => (0 : MvPolynomial (Fin n) F)
                        | .one => 1 | .keepY => MvPolynomial.X v | .keepZ => MvPolynomial.X v) ^ (ν v) := by
                  unfold VarRestr.apply; rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]; rfl
                rw [hmono] at hμν
                by_cases hν0 : ν = 0
                · subst hν0; simp only [Finsupp.support_zero, Finset.prod_empty, mul_one] at hμν
                  have hμ0 : μ = 0 := by
                    by_contra hne
                    exact (MvPolynomial.mem_support_iff.mp hμν) (by simp [MvPolynomial.coeff_C, Ne.symm hne])
                  subst hμ0; simp
                · obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hν0
                  have hv₀_pos : 1 ≤ ν v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀)
                  have hsingle : ν.support = {v₀} ∧ ν v₀ = 1 := by
                    have hsum_ge : ν v₀ ≤ ∑ x ∈ ν.support, ν x :=
                      Finset.single_le_sum (f := fun v => ν v) (fun _ _ => Nat.zero_le _) hv₀
                    refine ⟨?_, by omega⟩
                    ext w; simp only [Finset.mem_singleton]
                    constructor
                    · intro hw; by_contra hne
                      have h2 := Finset.sum_le_sum_of_subset (f := fun v => ν v)
                        (s := ({v₀, w} : Finset (Fin n)))
                        (Finset.insert_subset hv₀ (Finset.singleton_subset_iff.mpr hw))
                      rw [Finset.sum_pair (Ne.symm hne)] at h2
                      have hw_pos : 1 ≤ ν w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
                      omega
                    · rintro rfl; exact hv₀
                  rw [hsingle.1, Finset.prod_singleton, hsingle.2, pow_one] at hμν
                  cases hρv : ρ v₀ <;> rw [hρv] at hμν
                  · simp at hμν
                  · simp only [mul_one] at hμν
                    have hμ0 : μ = 0 := by
                      by_contra hne
                      exact (MvPolynomial.mem_support_iff.mp hμν) (by simp [MvPolynomial.coeff_C, Ne.symm hne])
                    subst hμ0; simp
                  · rw [MvPolynomial.C_mul_X_eq_monomial] at hμν
                    have hμ_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
                    subst hμ_eq; simp
                  · rw [MvPolynomial.C_mul_X_eq_monomial] at hμν
                    have hμ_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμν)
                    subst hμ_eq; simp
              have hLle := relrk_linear_le hdisjL hlinL
              have hmul := mul_le_mul hLle ih
                (List.prod_nonneg fun x hx => by
                  obtain ⟨L', _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _)
                (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
              refine le_trans hmul (le_of_eq ?_)
              ring_nf
            · have h1 : relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval) ≤ 1 := relrk_le_one _ _ _
              have hnonneg : 0 ≤ (tl.map fun L' => relrk (Y ∩ L'.vars) (Z ∩ L'.vars) (ρ.apply L'.eval)).prod :=
                List.prod_nonneg fun x hx => by
                  obtain ⟨L', _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _
              calc
                relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval) *
                    (tl.map fun L' => relrk (Y ∩ L'.vars) (Z ∩ L'.vars) (ρ.apply L'.eval)).prod
                    ≤ 1 * (tl.map fun L' => relrk (Y ∩ L'.vars) (Z ∩ L'.vars) (ρ.apply L'.eval)).prod :=
                      mul_le_mul_of_nonneg_right h1 hnonneg
                _ = _ := one_mul _
                _ ≤ _ := ih
      exact haux fs
    have hhit_le : hitS.card ≤
        (fsAct.map fun L => (Y ∩ L.vars).card + (Z ∩ L.vars).card).sum +
        ((Y \ U).card + (Z \ U).card) := by
      let Uact := (fsAct.map RawLinForm.vars).foldr (· ∪ ·) ∅
      have hsum_eq : (fsAct.map fun L => (Y ∩ L.vars).card + (Z ∩ L.vars).card).sum =
          (Y ∩ Uact).card + (Z ∩ Uact).card := by
        have hcard_list : ∀ (S : Finset (Fin n)) (ls : List (RawLinForm F n)),
            (ls.map RawLinForm.vars).Pairwise Disjoint →
            (ls.map fun L => (S ∩ L.vars).card).sum =
              (S ∩ (ls.map RawLinForm.vars).foldr (· ∪ ·) ∅).card := by
          intro S ls
          induction ls with
          | nil => intro _; simp
          | cons L tl ih =>
              intro hpw
              obtain ⟨hLdisj, htl⟩ := List.pairwise_cons.mp hpw
              simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.inter_union_distrib_left]
              rw [Finset.card_union_of_disjoint, ih htl]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have hxL := (Finset.mem_inter.mp hx1).2
              obtain ⟨V', hV', hxV'⟩ := (mem_foldr_union_iff (tl.map RawLinForm.vars) x).mp
                (Finset.mem_inter.mp hx2).2
              exact Finset.disjoint_left.mp (hLdisj V' hV') hxL hxV'
        rw [← hcard_list Y fsAct hpw_act, ← hcard_list Z fsAct hpw_act]
        clear hcard_list
        induction fsAct with
        | nil => simp
        | cons L tl ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [hsum_eq]
      have hsub_hit : hitS.image (fun j => G.emb j (uPick j)) ⊆
          ((Y ∩ Uact) ∪ (Z ∩ Uact)) ∪ ((Y \ U) ∪ (Z \ U)) := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        have hlive : uPick j ∈ seg0LiveSet P.hm_pos (ω j) := by
          have := (Finset.mem_filter.mp hj).2; simpa [W] using this
        have hmemAct : G.emb j (uPick j) ∈ G.activeSet j :=
          Finset.mem_image.mpr ⟨uPick j, huPick j, rfl⟩
        have hmemTot : G.emb j (uPick j) ∈ G.totalVars :=
          Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmemAct⟩))
        have hYZ : G.emb j (uPick j) ∈ Y ∨ G.emb j (uPick j) ∈ Z := by
          rcases Finset.mem_union.mp hlive with hy | hz
          · left; exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [G.toVarRestr_emb]; exact (Finset.mem_filter.mp hy).2⟩, hmemTot⟩
          · right; exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [G.toVarRestr_emb]; exact (Finset.mem_filter.mp hz).2⟩, hmemTot⟩
        by_cases hU : G.emb j (uPick j) ∈ U
        · obtain ⟨V', hV', hvV'⟩ := (mem_foldr_union_iff (fs.map RawLinForm.vars) _).mp hU
          obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hV'
          have hLact : L ∈ fsAct := List.mem_filter.mpr
            ⟨hL, decide_eq_true ⟨j, ⟨G.emb j (uPick j), Finset.mem_inter.mpr ⟨hvV', hmemAct⟩⟩⟩⟩
          have hvUact : G.emb j (uPick j) ∈ Uact :=
            (mem_foldr_union_iff (fsAct.map RawLinForm.vars) _).mpr
              ⟨L.vars, List.mem_map.mpr ⟨L, hLact, rfl⟩, hvV'⟩
          rcases hYZ with hy | hz
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hvUact⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hvUact⟩))
        · rcases hYZ with hy | hz
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hU⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hU⟩))
      have hinj : Function.Injective (fun j : Fin M => G.emb j (uPick j)) := by
        intro j₁ j₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (G.disjoint_segs hne)
          (Finset.mem_image.mpr ⟨uPick j₁, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨uPick j₂, Finset.mem_univ _, heq.symm⟩)
      calc
        hitS.card = (hitS.image (fun j => G.emb j (uPick j))).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (((Y ∩ Uact) ∪ (Z ∩ Uact)) ∪ ((Y \ U) ∪ (Z \ U))).card := Finset.card_le_card hsub_hit
        _ ≤ ((Y ∩ Uact) ∪ (Z ∩ Uact)).card + ((Y \ U) ∪ (Z \ U)).card := Finset.card_union_le _ _
        _ ≤ ((Y ∩ Uact).card + (Z ∩ Uact).card) + ((Y \ U).card + (Z \ U).card) :=
              Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    have hrel_bound : relrk Y Z (ρ.apply (RawProdML.eval (d := 0) (c, fs))) ≤
        (2 : ℝ) ^ fsAct.length / Real.sqrt ((2 : ℝ) ^ hitS.card) := by
      have h1 := le_trans (hrelrk_eval ω) (div_le_div_of_nonneg_right hprod_le (Real.sqrt_nonneg _))
      rw [div_div, ← Real.sqrt_mul (by positivity), ← pow_add] at h1
      refine le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hhit_le)
    refine lt_of_le_of_lt hrel_bound ?_
    have h2le : 2 * fsAct.length ≤ hitS.card := by
      have hsm : (fsAct.length : ℝ) ≤ (M : ℝ) / 500 := by
        have : (500 : ℝ) * (fsAct.length : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsmall
        linarith
      have hreal : ((2 * fsAct.length : Nat) : ℝ) ≤ (hitS.card : ℝ) := by push_cast; linarith
      exact Nat.cast_le.mp hreal
    have hsq_lt : ((2 : ℝ) ^ fsAct.length / Real.sqrt ((2 : ℝ) ^ hitS.card)) ^ 2 <
        (Real.exp (-(2 * P.q))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm fsAct.length 2]
      have hsub_pow : (2 : ℝ) ^ (2 * fsAct.length) / (2 : ℝ) ^ hitS.card =
          ((2 : ℝ) ^ (hitS.card - 2 * fsAct.length))⁻¹ := by
        have hadd : 2 * fsAct.length + (hitS.card - 2 * fsAct.length) = hitS.card := by omega
        rw [eq_comm, inv_eq_iff_eq_inv, inv_div]
        have hne : (2 : ℝ) ^ (2 * fsAct.length) ≠ 0 := by positivity
        rw [eq_div_iff hne, ← pow_add, add_comm, hadd]
      rw [hsub_pow, inv_two_pow_eq_exp, ← Real.exp_nat_mul]
      apply Real.exp_lt_exp.mpr
      have hsm : (fsAct.length : ℝ) ≤ (M : ℝ) / 500 := by
        have : (500 : ℝ) * (fsAct.length : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsmall
        linarith
      have hdiff : ((hitS.card - 2 * fsAct.length : Nat) : ℝ) =
          (hitS.card : ℝ) - 2 * (fsAct.length : ℝ) := by
        rw [Nat.cast_sub h2le]; push_cast; ring
      rw [hdiff]
      have hlog2 := real_log_two_ge_half
      push_cast
      nlinarith [P.hq_ge]
    nlinarith [div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) fsAct.length)
      (Real.sqrt_nonneg ((2 : ℝ) ^ hitS.card)), Real.exp_pos (-(2 * P.q))]
  have hprob_le : (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-(2 * P.q)) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := 0) (c, fs)))) ≤
      (multiSegProbSpace P.hm_pos 0 M).probOfEvent
        (fun ω => (∑ j : Fin M, if W j (ω j) then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ) := by
    refine (multiSegProbSpace P.hm_pos 0 M).probOfEvent_mono fun ω hω => ?_
    by_contra hgt
    have hlt := hgood_relrk ω (by linarith)
    linarith
  refine le_trans hprob_le (le_trans hch (Real.exp_le_exp.mpr ?_))
  nlinarith [P.hq_ge]

private theorem cels_thm16_base_term_large {n M : Nat} {F : Type} [Field F]
    (P : CELSParams) (hM : P.m ≤ 10 * M)
    (G : SegFamily P.m 0 M n)
    (c : F) (fs : List (RawLinForm F n)) (ht : RawProdML.IsValid (d := 0) (c, fs))
    (hM_le : M ≤ 500 * (fs.filter fun L => decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)).length) :
    (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-(2 * P.q)) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := 0) (c, fs)))) ≤
      Real.exp (-(2 * P.q)) := by
  classical
  have hM_huge := cels_thm16_base_hM_huge P hM
  let fsAct : List (RawLinForm F n) :=
    fs.filter fun L => decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)
  have hpw_act : (fsAct.map RawLinForm.vars).Pairwise Disjoint :=
    ht.1.sublist (List.filter_sublist.map RawLinForm.vars)
  have hrelrk_eval := cels_thm16_base_relrk_eval P G c fs ht
  let segOf : Fin fsAct.length → Finset (Fin M) := fun i =>
    Finset.univ.filter fun j : Fin M => ((fsAct[i]).vars ∩ G.activeSet j).Nonempty
  have hread16 : ∀ j : Fin M, (Finset.univ.filter fun i : Fin fsAct.length => j ∈ segOf i).card ≤ 16 := by
    intro j
    let Cj := Finset.univ.filter fun i : Fin fsAct.length => j ∈ segOf i
    have hpick : ∀ i : {i : Fin fsAct.length // i ∈ Cj}, ∃ v : Fin n, v ∈ (fsAct[i.1]).vars ∩ G.activeSet j :=
      fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp i.2).2).2
    choose vPick hvPick using hpick
    have hinj : Function.Injective vPick := by
      intro i₁ i₂ heq
      by_contra hne
      have hne_val : i₁.1.val ≠ i₂.1.val := fun h => hne (Subtype.ext (Fin.ext h))
      have hdisj := List.pairwise_iff_getElem.mp hpw_act
      have h1 : vPick i₁ ∈ (fsAct[i₁.1.val]).vars := (Finset.mem_inter.mp (hvPick i₁)).1
      have h2 : vPick i₁ ∈ (fsAct[i₂.1.val]).vars := heq ▸ (Finset.mem_inter.mp (hvPick i₂)).1
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hd := hdisj i₁.1.val i₂.1.val (by simp) (by simp) hlt
        simp only [List.getElem_map] at hd
        exact Finset.disjoint_left.mp hd h1 h2
      · have hd := hdisj i₂.1.val i₁.1.val (by simp) (by simp) hgt
        simp only [List.getElem_map] at hd
        exact Finset.disjoint_left.mp hd h2 h1
    have hsub : Finset.univ.image vPick ⊆ G.segSet j := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have hmem := (Finset.mem_inter.mp (hvPick i)).2
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu_eq⟩
    have hseg16 : (G.segSet j).card = 16 := by
      unfold SegFamily.segSet
      rw [Finset.card_image_of_injective _ (G.emb j).injective, Finset.card_univ, Fintype.card_fin]
      simp [celsNumVars]
    calc
      Cj.card = (Finset.univ : Finset {i : Fin fsAct.length // i ∈ Cj}).card := by
        rw [Finset.card_univ, Fintype.card_coe]
      _ = (Finset.univ.image vPick).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (G.segSet j).card := Finset.card_le_card hsub
      _ = 16 := hseg16
  obtain ⟨I, hIdisj, hIcard⟩ := read16_conflict_indep_set segOf hread16 hM_le
  let W : ∀ i : Fin fsAct.length, ({j : Fin M // j ∈ segOf i} → SegSample P.m 0) → Bool :=
    fun i ωB => seg0LinearGood P.hm_pos G (fsAct[i]).vars (segOf i) ωB
  let Q (i : {i : Fin fsAct.length // i ∈ I}) :=
    FinProbSpace.pi (fun _ : {j : Fin M // j ∈ segOf i.1} => segProbSpace P.hm_pos 0)
  let μ : ℝ := ∑ i : {i : Fin fsAct.length // i ∈ I}, (Q i).probOfEvent (fun ωB => W i.1 ωB = true)
  have hμ_ge : (I.card : ℝ) / 24 ≤ μ := by
    have hterm : ∀ i : {i : Fin fsAct.length // i ∈ I}, (1 / 24 : ℝ) ≤
        (Q i).probOfEvent (fun ωB => W i.1 ωB = true) := fun i => by
      have hne : (segOf i.1).Nonempty := by
        have hmem : fsAct[i.1] ∈ fsAct := List.getElem_mem _
        have hcond := (List.mem_filter.mp hmem).2
        rw [decide_eq_true_eq] at hcond
        obtain ⟨j, hj⟩ := hcond
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      exact seg0LinearGood_prob_ge P.hm_pos G (fsAct[i.1]).vars hne
    calc
      (I.card : ℝ) / 24 = ∑ _i : {i : Fin fsAct.length // i ∈ I}, (1 / 24 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ μ := Finset.sum_le_sum fun i _ => hterm i
  have hch := pi_disjoint_blocks_chernoff_lower
    (fun _ : Fin M => segProbSpace P.hm_pos 0) I segOf hIdisj W (ε := 1 / 2) (by norm_num)
  have hI_huge : (10 ^ 3 : ℝ) * P.q ≤ (I.card : ℝ) := by
    have h1 : (M : ℝ) ≤ 500 * (fsAct.length : ℝ) := by exact_mod_cast hM_le
    have h2 : (fsAct.length : ℝ) ≤ 120001 * (I.card : ℝ) := by exact_mod_cast hIcard
    nlinarith [P.hq_ge]
  have hgood_relrk : ∀ ω : Fin M → SegSample P.m 0,
      (I.card : ℝ) / 48 <
        (∑ i : {i : Fin fsAct.length // i ∈ I},
          if W i.1 (fun j => ω j.1) then (1 : ℝ) else 0) →
      relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
        ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := 0) (c, fs))) <
        Real.exp (-(2 * P.q)) := by
    intro ω hcnt
    let ρ := G.toVarRestr P.hm_pos ω
    let Y := G.liveY P.hm_pos ω
    let Z := G.liveZ P.hm_pos ω
    let goodI : Finset {i : Fin fsAct.length // i ∈ I} :=
      Finset.univ.filter fun i => W i.1 (fun j => ω j.1) = true
    have hgood_card : (I.card : ℝ) / 48 < (goodI.card : ℝ) := by
      have hsum_eq : (∑ i : {i : Fin fsAct.length // i ∈ I},
          if W i.1 (fun j => ω j.1) then (1 : ℝ) else 0) = (goodI.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hprod_le : (fs.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod ≤
        (1 / Real.sqrt 2) ^ goodI.card := by
      have hsub_prod : ∀ {ls₁ ls₂ : List (RawLinForm F n)}, ls₁.Sublist ls₂ →
          (ls₂.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod ≤
          (ls₁.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod := by
        intro ls₁ ls₂ hsub
        induction hsub with
        | slnil => simp
        | @cons l₁ l₂ L _ ih =>
            simp only [List.map_cons, List.prod_cons]
            have hle1 : relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval) ≤ 1 := relrk_le_one _ _ _
            have hnn : 0 ≤ (l₂.map fun (L' : RawLinForm F n) =>
                relrk (Y ∩ L'.vars) (Z ∩ L'.vars) (ρ.apply L'.eval)).prod :=
              List.prod_nonneg fun x hx => by
                obtain ⟨L', _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _
            exact le_trans (mul_le_mul_of_nonneg_right hle1 hnn) (by simpa using ih)
        | cons_cons L _ ih =>
            simp only [List.map_cons, List.prod_cons]
            exact mul_le_mul_of_nonneg_left ih (relrk_nonneg _ _ _)
      have hact_le : (fs.map fun L => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod ≤
          ∏ i : Fin fsAct.length,
            relrk (Y ∩ (fsAct[i]).vars) (Z ∩ (fsAct[i]).vars) (ρ.apply (RawLinForm.eval (fsAct[i]))) := by
        refine le_trans (hsub_prod (ls₁ := fsAct) List.filter_sublist) (le_of_eq ?_)
        trans ((List.ofFn fun i : Fin fsAct.length => fsAct[i.1]).map
            fun (L : RawLinForm F n) => relrk (Y ∩ L.vars) (Z ∩ L.vars) (ρ.apply L.eval)).prod
        · rw [List.ofFn_getElem]
        · rw [List.map_ofFn, List.prod_ofFn]; rfl
      refine le_trans hact_le ?_
      let goodFin : Finset (Fin fsAct.length) := goodI.image Subtype.val
      have hgoodFin_card : goodFin.card = goodI.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [← hgoodFin_card, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ goodFin)]
      have hfilt : Finset.univ.filter (fun i : Fin fsAct.length => i ∈ goodFin) = goodFin := by
        ext i; simp
      rw [hfilt]
      have hrest_le : ∏ i ∈ Finset.univ.filter (fun i : Fin fsAct.length => i ∉ goodFin),
          relrk (Y ∩ (fsAct[i]).vars) (Z ∩ (fsAct[i]).vars) (ρ.apply (RawLinForm.eval (fsAct[i]))) ≤ 1 := by
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin fsAct.length => i ∉ goodFin),
            relrk (Y ∩ (fsAct[i]).vars) (Z ∩ (fsAct[i]).vars) (ρ.apply (RawLinForm.eval (fsAct[i]))) ≤
            ∏ _i ∈ Finset.univ.filter (fun i : Fin fsAct.length => i ∉ goodFin), (1 : ℝ) :=
          prod_le_prod_nn _ _ _ (fun i _ => relrk_nonneg _ _ _) (fun i _ => relrk_le_one _ _ _)
        simpa using h1
      have hgood_le : ∏ i ∈ goodFin,
          relrk (Y ∩ (fsAct[i]).vars) (Z ∩ (fsAct[i]).vars) (ρ.apply (RawLinForm.eval (fsAct[i]))) ≤
          (1 / Real.sqrt 2) ^ goodFin.card := by
        rw [← Finset.prod_const]
        refine prod_le_prod_nn _ _ _ (fun i _ => relrk_nonneg _ _ _) fun i hi => ?_
        obtain ⟨⟨i', hi'I⟩, hi'good, rfl⟩ := Finset.mem_image.mp hi
        have hWtrue : W i' (fun j => ω j.1) = true := (Finset.mem_filter.mp hi'good).2
        exact seg0LinearGood_implies_relrk_le P.hm_pos G (fsAct[i']).vars (RawLinForm.eval (fsAct[i']))
          (RawLinForm.eval_isLinearPoly _) ω hWtrue
      have hgood_nn : 0 ≤ ∏ i ∈ goodFin,
          relrk (Y ∩ (fsAct[i]).vars) (Z ∩ (fsAct[i]).vars) (ρ.apply (RawLinForm.eval (fsAct[i]))) :=
        Finset.prod_nonneg fun i _ => relrk_nonneg _ _ _
      calc
        (∏ i ∈ goodFin, _) * (∏ i ∈ Finset.univ.filter (fun i => i ∉ goodFin), _)
            ≤ (∏ i ∈ goodFin, _) * 1 := mul_le_mul_of_nonneg_left hrest_le hgood_nn
        _ = ∏ i ∈ goodFin, _ := mul_one _
        _ ≤ (1 / Real.sqrt 2) ^ goodFin.card := hgood_le
    have hrel_le : relrk Y Z (ρ.apply (RawProdML.eval (d := 0) (c, fs))) ≤
        (1 / Real.sqrt 2) ^ goodI.card := by
      refine le_trans (hrelrk_eval ω) ?_
      have hden : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((Y \ (fs.map RawLinForm.vars).foldr (· ∪ ·) ∅).card +
          (Z \ (fs.map RawLinForm.vars).foldr (· ∪ ·) ∅).card)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
      exact le_trans (div_le_self (List.prod_nonneg fun x hx => by
        obtain ⟨L, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _) hden) hprod_le
    refine lt_of_le_of_lt hrel_le ?_
    have hsq_lt : ((1 / Real.sqrt 2) ^ goodI.card) ^ 2 < (Real.exp (-(2 * P.q))) ^ 2 := by
      rw [← pow_mul, mul_comm goodI.card 2, pow_mul, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_pow,
        inv_two_pow_eq_exp, ← Real.exp_nat_mul]
      apply Real.exp_lt_exp.mpr
      have hlog2 := real_log_two_ge_half
      push_cast
      nlinarith [P.hq_ge]
    nlinarith [pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)) goodI.card,
      Real.exp_pos (-(2 * P.q))]
  have hprob_le : (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-(2 * P.q)) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := 0) (c, fs)))) ≤
      (multiSegProbSpace P.hm_pos 0 M).probOfEvent
        (fun ω => (∑ i : {i : Fin fsAct.length // i ∈ I},
          if W i.1 (fun j => ω j.1) then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ) := by
    refine (multiSegProbSpace P.hm_pos 0 M).probOfEvent_mono fun ω hω => ?_
    by_contra hgt
    have hlt := hgood_relrk ω (by linarith)
    linarith
  refine le_trans hprob_le (le_trans hch (Real.exp_le_exp.mpr ?_))
  nlinarith [P.hq_ge]

/-- **Single-Term Base Case `Δ = 1` (`CELS '18` Eq. (6)):**
for any valid `ΠΣ` product `t : RawProdML F n 0` and any `M ≥ P.m / 10` active `16`-variable
segments (`(G.activeLocal j).Nonempty`),
`Pr[relrk (liveY, liveZ) (t | ρ) ≥ exp(-2 * P.q)] ≤ exp(-2 * P.q)`.
Subcase `t_act ≤ M / 500` uses Chernoff survival concentration; subcase `t_act > M / 500` uses
the self-contained Turán greedy independent-set bound (`read16_conflict_indep_set`, Footnote 16)
followed by disjoint-block Chernoff (`pi_disjoint_blocks_chernoff_lower`). -/
theorem cels_thm16_base_term {n M : Nat} {F : Type} [Field F]
    (P : CELSParams) (hM : P.m ≤ 10 * M)
    (G : SegFamily P.m 0 M n) (hact : ∀ j : Fin M, (G.activeLocal j).Nonempty)
    (t : RawProdML F n 0) (ht : RawProdML.IsValid t) :
    (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-(2 * P.q)) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t))) ≤
      Real.exp (-(2 * P.q)) := by
  classical
  rcases t with ⟨c, fs⟩
  by_cases hsmall : 500 * (fs.filter fun L => decide (∃ j : Fin M, (L.vars ∩ G.activeSet j).Nonempty)).length ≤ M
  · exact cels_thm16_base_term_small P hM G hact c fs ht hsmall
  · exact cels_thm16_base_term_large P hM G c fs ht (by omega)

/-- **Base Case `Δ = 1` of `CELS '18` Theorem 16:**
for every `ΣΠΣ` syntactic multilinear formula `Φ : SumMLTree F n 0` with at most `exp(P.q)` top-level
summands over `M ≥ P.m / 10` active `16`-variable segments,
`Pr[relrk (liveY, liveZ) (Φ | ρ) ≥ exp(-P.q)] ≤ exp(-P.q)`. -/
theorem cels_thm16_base {n M : Nat} {F : Type} [Field F]
    (P : CELSParams) (hM : P.m ≤ 10 * M)
    (G : SegFamily P.m 0 M n) (hact : ∀ j : Fin M, (G.activeLocal j).Nonempty)
    (Φ : SumMLTree F n 0) (hsize : (Φ.terms.length : ℝ) ≤ Real.exp P.q) :
    (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-P.q) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply Φ.eval)) ≤
      Real.exp (-P.q) := by
  classical
  have hmono : (multiSegProbSpace P.hm_pos 0 M).probOfEvent
      (fun ω => Real.exp (-P.q) ≤
        relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
          ((G.toVarRestr P.hm_pos ω).apply Φ.eval)) ≤
      (multiSegProbSpace P.hm_pos 0 M).probOfEvent
        (fun ω => ∃ i ∈ (Finset.univ : Finset (Fin Φ.terms.length)),
          Real.exp (-(2 * P.q)) ≤
            relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
              ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i])))) := by
    refine (multiSegProbSpace P.hm_pos 0 M).probOfEvent_mono fun ω hω => ?_
    by_contra hnone
    push Not at hnone
    have hsum_le : relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
        ((G.toVarRestr P.hm_pos ω).apply Φ.eval) ≤
        ∑ i : Fin Φ.terms.length,
          relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
            ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i]))) := by
      unfold SumMLTree.eval
      rw [map_list_sum, List.map_map]
      refine le_trans (relrk_list_sum_le _ _ _) (le_of_eq ?_)
      trans ((List.ofFn fun i : Fin Φ.terms.length => Φ.terms[i]).map
          (fun t => relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
            ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t)))).sum
      · rw [List.map_map]; rw [show (List.ofFn fun i : Fin Φ.terms.length => Φ.terms[i]) = Φ.terms from
          List.ofFn_getElem (xs := Φ.terms)]; rfl
      · rw [List.map_ofFn, List.sum_ofFn]; rfl
    by_cases hlen : Φ.terms.length = 0
    · have h0 : Φ.eval = 0 := by
        unfold SumMLTree.eval; rw [List.eq_nil_of_length_eq_zero hlen]; simp
      rw [h0, map_zero] at hω
      have hr0 : relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω) (0 : MvPolynomial (Fin n) F) = 0 := by
        unfold relrk
        have hm0 : partMatrix (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω) (0 : MvPolynomial (Fin n) F) = 0 := by
          ext r col; simp [partMatrix]
        rw [hm0]; simp
      linarith [Real.exp_pos (-P.q)]
    · have hstrict : ∑ i : Fin Φ.terms.length,
          relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
            ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i]))) <
          (Φ.terms.length : ℝ) * Real.exp (-(2 * P.q)) := by
        have hne : (Finset.univ : Finset (Fin Φ.terms.length)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hlen⟩⟩
        calc
          ∑ i : Fin Φ.terms.length, _ < ∑ _i : Fin Φ.terms.length, Real.exp (-(2 * P.q)) :=
            Finset.sum_lt_sum_of_nonempty hne fun i _ => hnone i (Finset.mem_univ _)
          _ = (Φ.terms.length : ℝ) * Real.exp (-(2 * P.q)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprod_le : (Φ.terms.length : ℝ) * Real.exp (-(2 * P.q)) ≤ Real.exp (-P.q) := by
        calc
          (Φ.terms.length : ℝ) * Real.exp (-(2 * P.q))
              ≤ Real.exp P.q * Real.exp (-(2 * P.q)) :=
                mul_le_mul_of_nonneg_right hsize (Real.exp_nonneg _)
          _ = Real.exp (-P.q) := by rw [← Real.exp_add]; congr 1; ring
      linarith
  calc
    (multiSegProbSpace P.hm_pos 0 M).probOfEvent _
        ≤ (multiSegProbSpace P.hm_pos 0 M).probOfEvent _ := hmono
    _ ≤ ∑ i : Fin Φ.terms.length,
          (multiSegProbSpace P.hm_pos 0 M).probOfEvent
            (fun ω => Real.exp (-(2 * P.q)) ≤
              relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i])))) :=
          (multiSegProbSpace P.hm_pos 0 M).probOfEvent_biUnion_le Finset.univ _
    _ ≤ ∑ _i : Fin Φ.terms.length, Real.exp (-(2 * P.q)) :=
          Finset.sum_le_sum fun i _ =>
            cels_thm16_base_term P hM G hact (Φ.terms[i]) (Φ.valid _ (List.getElem_mem _))
    _ = (Φ.terms.length : ℝ) * Real.exp (-(2 * P.q)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Real.exp P.q * Real.exp (-(2 * P.q)) :=
          mul_le_mul_of_nonneg_right hsize (Real.exp_nonneg _)
    _ = Real.exp (-P.q) := by rw [← Real.exp_add]; congr 1; ring


end PNP.CELS18BaseCase
